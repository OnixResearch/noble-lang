//! Verus-verified `#![no_std]` Noble SSA Buffers-First ABI, Bitmask Definite-Assignment
//! Step, Branch Intersection Join, and Control-Flow Nesting-Depth Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum permitted Noble SSA control-flow nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_SSA_NESTING_DEPTH: u8 = 64u8;

/// Number of register/slot bits tracked by a single `u64` definite-assignment bitmask (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MASK_SLOTS: u8 = 64u8;

/// Closed fail-closed error enum for Noble SSA buffers-first ABI, definite-assignment
/// stepping, branch join intersection, and nesting-depth verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SsaDefInitCoreError {
    /// A buffer parameter appeared after a scalar parameter (`E_ABI_INTERLEAVED_PARAMS`).
    InterleavedAbiParams,
    /// One or more bits in `read_mask` were not set in `def_mask`.
    UninitializedRegisterRead,
    /// Target write slot index is `>= 64`.
    WriteSlotOutOfRange,
    /// Configured `max_nesting` exceeds `MAX_SSA_NESTING_DEPTH` (`64`).
    InvalidMaxNesting,
    /// Observed `nesting_depth` exceeds `max_nesting`.
    NestingDepthExceeded,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ssa_branch_definit_join`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ssa_definit_core::VerifiedSsaDefInitWitness;
/// let _forged = VerifiedSsaDefInitWitness {
///     joined_mask: 0x3,
///     then_mask: 0x7,
///     else_mask: 0x3,
///     nesting_depth: 1,
///     max_nesting: 64,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaDefInitWitness {
    joined_mask: u64,
    then_mask: u64,
    else_mask: u64,
    nesting_depth: u8,
    max_nesting: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaDefInitWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_witness_joined_mask(*self)))]
    pub const fn joined_mask(&self) -> u64 {
        self.joined_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_witness_then_mask(*self)))]
    pub const fn then_mask(&self) -> u64 {
        self.then_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_witness_else_mask(*self)))]
    pub const fn else_mask(&self) -> u64 {
        self.else_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_witness_nesting_depth(*self)))]
    pub const fn nesting_depth(&self) -> u8 {
        self.nesting_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ssa_witness_max_nesting(*self)))]
    pub const fn max_nesting(&self) -> u8 {
        self.max_nesting
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_ssa_witness_joined_mask(w: VerifiedSsaDefInitWitness) -> u64 {
    w.joined_mask
}

pub closed spec fn spec_ssa_witness_then_mask(w: VerifiedSsaDefInitWitness) -> u64 {
    w.then_mask
}

pub closed spec fn spec_ssa_witness_else_mask(w: VerifiedSsaDefInitWitness) -> u64 {
    w.else_mask
}

pub closed spec fn spec_ssa_witness_nesting_depth(w: VerifiedSsaDefInitWitness) -> u8 {
    w.nesting_depth
}

pub closed spec fn spec_ssa_witness_max_nesting(w: VerifiedSsaDefInitWitness) -> u8 {
    w.max_nesting
}

/// True iff register slot `slot` (`0 <= slot < 64`) is set in `mask`.
pub open spec fn spec_mask_has_slot(mask: u64, slot: u8) -> bool {
    slot < SSA_MASK_SLOTS && ((mask >> (slot as u64)) & 1u64) != 0u64
}

/// Exact buffers-first ABI predicate: no scalar parameter (`false`) ever precedes a
/// buffer parameter (`true`).
pub open spec fn spec_buffers_first_abi(param_is_buf: Seq<bool>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < param_is_buf.len() && !#[trigger] param_is_buf[i] ==> !#[trigger] param_is_buf[j]
}

/// Exact buffers-first prefix partition predicate: indices `[0, buf_count)` are all buffers
/// (`true`) and indices `[buf_count, len)` are all scalars (`false`).
pub open spec fn spec_buffers_first_prefix(param_is_buf: Seq<bool>, buf_count: int) -> bool {
    0 <= buf_count <= param_is_buf.len()
        && (forall|i: int| 0 <= i < buf_count ==> #[trigger] param_is_buf[i])
        && (forall|j: int| buf_count <= j < param_is_buf.len() ==> !#[trigger] param_is_buf[j])
}

/// Exact definite-assignment step validity: every read slot is already initialized
/// (`(read_mask & !def_mask) == 0`) and `write_slot < 64`.
pub open spec fn spec_ssa_definit_step_valid(def_mask: u64, read_mask: u64, write_slot: u8) -> bool {
    (read_mask & !def_mask) == 0u64 && write_slot < SSA_MASK_SLOTS
}

/// Exact branch-join nesting-depth validity: `nesting_depth <= max_nesting <= 64`.
pub open spec fn spec_ssa_branch_join_valid(nesting_depth: u8, max_nesting: u8) -> bool {
    max_nesting <= MAX_SSA_NESTING_DEPTH && nesting_depth <= max_nesting
}

proof fn lemma_and_not_zero_implies_slot_subset(def_mask: u64, read_mask: u64, slot: u8)
    requires
        slot < SSA_MASK_SLOTS,
        (read_mask & !def_mask) == 0u64,
        spec_mask_has_slot(read_mask, slot),
    ensures
        spec_mask_has_slot(def_mask, slot),
{
    let bit: u64 = slot as u64;
    assert(
        bit < 64u64
            && (read_mask & !def_mask) == 0u64
            && ((read_mask >> bit) & 1u64) != 0u64
            ==> ((def_mask >> bit) & 1u64) != 0u64
    ) by (bit_vector);
}

proof fn lemma_nonzero_shift_has_set_bit(diff: u64, k: u8) -> (slot: u8)
    requires
        k < SSA_MASK_SLOTS,
        (diff >> (k as u64)) != 0u64,
    ensures
        k <= slot < SSA_MASK_SLOTS,
        ((diff >> (slot as u64)) & 1u64) != 0u64,
    decreases (SSA_MASK_SLOTS as int) - (k as int),
{
    let bk: u64 = k as u64;
    if ((diff >> bk) & 1u64) != 0u64 {
        k
    } else {
        assert(
            bk < 64u64
                && (diff >> bk) != 0u64
                && ((diff >> bk) & 1u64) == 0u64
                ==> bk < 63u64 && (diff >> add(bk, 1u64)) != 0u64
        ) by (bit_vector);
        let next_k: u8 = (k + 1u8) as u8;
        assert(next_k as u64 == add(bk, 1u64));
        lemma_nonzero_shift_has_set_bit(diff, next_k)
    }
}

proof fn lemma_and_not_nonzero_exists_uninit_slot(def_mask: u64, read_mask: u64)
    requires
        (read_mask & !def_mask) != 0u64,
    ensures
        exists|s: u8|
            s < SSA_MASK_SLOTS
                && #[trigger] spec_mask_has_slot(read_mask, s)
                && !spec_mask_has_slot(def_mask, s),
{
    let diff: u64 = read_mask & !def_mask;
    assert(diff != 0u64 ==> (diff >> 0u64) != 0u64) by (bit_vector);
    let s: u8 = lemma_nonzero_shift_has_set_bit(diff, 0u8);
    let bs: u64 = s as u64;
    assert(
        bs < 64u64
            && diff == (read_mask & !def_mask)
            && ((diff >> bs) & 1u64) != 0u64
            ==> ((read_mask >> bs) & 1u64) != 0u64 && ((def_mask >> bs) & 1u64) == 0u64
    ) by (bit_vector);
    assert(spec_mask_has_slot(read_mask, s) && !spec_mask_has_slot(def_mask, s));
}

proof fn lemma_set_slot_bit_exact(def_mask: u64, write_slot: u8, other: u8)
    requires
        write_slot < SSA_MASK_SLOTS,
        other < SSA_MASK_SLOTS,
    ensures
        spec_mask_has_slot(def_mask | (1u64 << (write_slot as u64)), write_slot),
        other != write_slot ==> spec_mask_has_slot(
            def_mask | (1u64 << (write_slot as u64)),
            other,
        ) == spec_mask_has_slot(def_mask, other),
        spec_mask_has_slot(def_mask, other) ==> spec_mask_has_slot(
            def_mask | (1u64 << (write_slot as u64)),
            other,
        ),
{
    let wb: u64 = write_slot as u64;
    let ob: u64 = other as u64;
    assert(
        wb < 64u64 && ob < 64u64 ==> (
            ((((def_mask | (1u64 << wb)) >> wb) & 1u64) != 0u64)
                && (ob != wb ==> ((((def_mask | (1u64 << wb)) >> ob) & 1u64) != 0u64)
                    == (((def_mask >> ob) & 1u64) != 0u64))
                && ((((def_mask >> ob) & 1u64) != 0u64)
                    ==> ((((def_mask | (1u64 << wb)) >> ob) & 1u64) != 0u64))
        )
    ) by (bit_vector);
}

proof fn lemma_and_slot_bit_iff(then_mask: u64, else_mask: u64, slot: u8)
    requires
        slot < SSA_MASK_SLOTS,
    ensures
        spec_mask_has_slot(then_mask & else_mask, slot)
            <==> (spec_mask_has_slot(then_mask, slot) && spec_mask_has_slot(else_mask, slot)),
{
    let bit: u64 = slot as u64;
    assert(
        bit < 64u64 ==> (
            ((((then_mask & else_mask) >> bit) & 1u64) != 0u64)
                <==> ((((then_mask >> bit) & 1u64) != 0u64)
                    && (((else_mask >> bit) & 1u64) != 0u64))
        )
    ) by (bit_vector);
}

proof fn lemma_and_subset_both(then_mask: u64, else_mask: u64)
    ensures
        ((then_mask & else_mask) & !then_mask) == 0u64,
        ((then_mask & else_mask) & !else_mask) == 0u64,
{
    assert(
        ((then_mask & else_mask) & !then_mask) == 0u64
            && ((then_mask & else_mask) & !else_mask) == 0u64
    ) by (bit_vector);
}

/// Constructive refutation: any parameter signature with a scalar parameter at `scalar_idx`
/// strictly preceding a buffer parameter at `buf_idx` NEVER satisfies `spec_buffers_first_abi`
/// and NEVER admits any valid `spec_buffers_first_prefix` partition (`E_ABI_INTERLEAVED_PARAMS`).
pub proof fn lemma_ssa_interleaved_abi_rejected(
    param_is_buf: Seq<bool>,
    scalar_idx: int,
    buf_idx: int,
)
    requires
        0 <= scalar_idx < buf_idx < param_is_buf.len(),
        !param_is_buf[scalar_idx],
        param_is_buf[buf_idx],
    ensures
        !spec_buffers_first_abi(param_is_buf),
        forall|buf_count: int| !#[trigger] spec_buffers_first_prefix(param_is_buf, buf_count),
{
    if spec_buffers_first_abi(param_is_buf) {
        assert(!param_is_buf[buf_idx]);
        assert(false);
    }
    assert forall|buf_count: int| !#[trigger] spec_buffers_first_prefix(param_is_buf, buf_count) by {
        if spec_buffers_first_prefix(param_is_buf, buf_count) {
            if scalar_idx < buf_count {
                assert(param_is_buf[scalar_idx]);
                assert(false);
            } else {
                assert(buf_count <= scalar_idx < buf_idx < param_is_buf.len());
                assert(!param_is_buf[buf_idx]);
                assert(false);
            }
        }
    }
}

/// Constructive refutation: if any register `uninit_slot < 64` is read (`read_mask`) without
/// being definitely initialized (`def_mask`), then `(read_mask & !def_mask) != 0` and
/// `spec_ssa_definit_step_valid` is strictly false.
pub proof fn lemma_ssa_uninitialized_read_rejected(
    def_mask: u64,
    read_mask: u64,
    write_slot: u8,
    uninit_slot: u8,
)
    requires
        uninit_slot < SSA_MASK_SLOTS,
        spec_mask_has_slot(read_mask, uninit_slot),
        !spec_mask_has_slot(def_mask, uninit_slot),
    ensures
        (read_mask & !def_mask) != 0u64,
        !spec_ssa_definit_step_valid(def_mask, read_mask, write_slot),
{
    let bit: u64 = uninit_slot as u64;
    assert(
        bit < 64u64
            && ((read_mask >> bit) & 1u64) != 0u64
            && ((def_mask >> bit) & 1u64) == 0u64
            ==> (read_mask & !def_mask) != 0u64
    ) by (bit_vector);
}

/// Constructive refutation: any register `slot < 64` initialized in only one branch
/// (`then_mask` XOR `else_mask`) is NEVER marked definitely initialized in the joined
/// branch intersection `then_mask & else_mask`.
pub proof fn lemma_ssa_branch_only_init_not_in_join(
    then_mask: u64,
    else_mask: u64,
    slot: u8,
)
    requires
        slot < SSA_MASK_SLOTS,
        spec_mask_has_slot(then_mask, slot) != spec_mask_has_slot(else_mask, slot),
    ensures
        !spec_mask_has_slot(then_mask & else_mask, slot),
{
    lemma_and_slot_bit_iff(then_mask, else_mask, slot);
}

/// Constructive refutation: any nesting depth exceeding `max_nesting` or any `max_nesting > 64`
/// NEVER satisfies `spec_ssa_branch_join_valid` and can NEVER mint `VerifiedSsaDefInitWitness`.
pub proof fn lemma_ssa_nesting_overflow_rejected(
    nesting_depth: u8,
    max_nesting: u8,
)
    requires
        nesting_depth > max_nesting || max_nesting > MAX_SSA_NESTING_DEPTH,
    ensures
        !spec_ssa_branch_join_valid(nesting_depth, max_nesting),
{
}

} // verus!

/// Verus-verified Noble SSA buffers-first ABI validator (`E_ABI_INTERLEAVED_PARAMS`).
///
/// Proves bidirectionally that `Ok(buf_count)` is returned IFF every buffer parameter (`true`)
/// strictly precedes every scalar parameter (`false`), with exact buffer count
/// `buf_count <= param_is_buf.len()`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_buffers_first_abi(param_is_buf@),
            match res {
                Ok(buf_count) => {
                    buf_count <= param_is_buf@.len()
                        && spec_buffers_first_abi(param_is_buf@)
                        && spec_buffers_first_prefix(param_is_buf@, buf_count as int)
                },
                Err(SsaDefInitCoreError::InterleavedAbiParams) => {
                    !spec_buffers_first_abi(param_is_buf@)
                        && (exists|scalar_idx: int, buf_idx: int|
                            0 <= scalar_idx < buf_idx < param_is_buf@.len()
                                && !#[trigger] param_is_buf@[scalar_idx]
                                && #[trigger] param_is_buf@[buf_idx])
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_ssa_buffers_first_abi(param_is_buf: &[bool]) -> Result<usize, SsaDefInitCoreError> {
    let mut i: usize = 0usize;
    let mut buf_count: usize = 0usize;
    let mut seen_scalar: bool = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= param_is_buf@.len(),
            buf_count <= i,
            forall|k: int| 0 <= k < buf_count as int ==> #[trigger] param_is_buf@[k],
            forall|k: int| buf_count as int <= k < i as int ==> !#[trigger] param_is_buf@[k],
            !seen_scalar ==> buf_count == i,
            seen_scalar ==> buf_count < i,
        decreases param_is_buf@.len() - i,
    ))]
    while i < param_is_buf.len() {
        if param_is_buf[i] {
            if seen_scalar {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let s_idx: int = buf_count as int;
                    let b_idx: int = i as int;
                    assert(0 <= s_idx < b_idx < param_is_buf@.len());
                    assert(!param_is_buf@[s_idx]);
                    assert(param_is_buf@[b_idx]);
                    lemma_ssa_interleaved_abi_rejected(param_is_buf@, s_idx, b_idx);
                }
                return Err(SsaDefInitCoreError::InterleavedAbiParams);
            }
            buf_count = buf_count + 1usize;
        } else {
            seen_scalar = true;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_buffers_first_prefix(param_is_buf@, buf_count as int));
        assert forall|a: int, b: int|
            0 <= a < b < param_is_buf@.len() && !#[trigger] param_is_buf@[a]
            implies !#[trigger] param_is_buf@[b]
        by {
            if a < buf_count as int {
                assert(param_is_buf@[a]);
                assert(false);
            }
            assert(buf_count as int <= a < b < param_is_buf@.len());
            assert(!param_is_buf@[b]);
        }
    }
    Ok(buf_count)
}

/// Verus-verified Noble SSA single-step definite-assignment transition.
///
/// Proves bidirectionally that `Ok(next_mask)` is returned IFF every read register in
/// `read_mask` is already definitely initialized in `def_mask` (`(read_mask & !def_mask) == 0`)
/// and `write_slot < 64`, returning `def_mask | (1u64 << write_slot)` with exact monotonicity
/// and frame preservation across all other slots.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ssa_definit_step_valid(def_mask, read_mask, write_slot),
            match res {
                Ok(next_mask) => {
                    (read_mask & !def_mask) == 0u64
                        && write_slot < SSA_MASK_SLOTS
                        && next_mask == (def_mask | (1u64 << (write_slot as u64)))
                        && (forall|s: u8|
                            s < SSA_MASK_SLOTS && #[trigger] spec_mask_has_slot(read_mask, s)
                                ==> spec_mask_has_slot(def_mask, s))
                        && spec_mask_has_slot(next_mask, write_slot)
                        && (forall|s: u8|
                            s < SSA_MASK_SLOTS && #[trigger] spec_mask_has_slot(def_mask, s)
                                ==> spec_mask_has_slot(next_mask, s))
                        && (forall|s: u8|
                            s < SSA_MASK_SLOTS && s != write_slot
                                ==> #[trigger] spec_mask_has_slot(next_mask, s)
                                    == spec_mask_has_slot(def_mask, s))
                },
                Err(SsaDefInitCoreError::UninitializedRegisterRead) => {
                    (read_mask & !def_mask) != 0u64
                        && (exists|s: u8|
                            s < SSA_MASK_SLOTS
                                && #[trigger] spec_mask_has_slot(read_mask, s)
                                && !spec_mask_has_slot(def_mask, s))
                },
                Err(SsaDefInitCoreError::WriteSlotOutOfRange) => {
                    (read_mask & !def_mask) == 0u64 && write_slot >= SSA_MASK_SLOTS
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_ssa_definit_step(
    def_mask: u64,
    read_mask: u64,
    write_slot: u8,
) -> Result<u64, SsaDefInitCoreError> {
    if (read_mask & !def_mask) != 0u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_and_not_nonzero_exists_uninit_slot(def_mask, read_mask);
        }
        return Err(SsaDefInitCoreError::UninitializedRegisterRead);
    }
    if write_slot >= SSA_MASK_SLOTS {
        return Err(SsaDefInitCoreError::WriteSlotOutOfRange);
    }
    let next_mask: u64 = def_mask | (1u64 << (write_slot as u64));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: u8|
            s < SSA_MASK_SLOTS && #[trigger] spec_mask_has_slot(read_mask, s)
            implies spec_mask_has_slot(def_mask, s)
        by {
            lemma_and_not_zero_implies_slot_subset(def_mask, read_mask, s);
        }
        assert forall|s: u8| s < SSA_MASK_SLOTS implies (
            (s == write_slot ==> spec_mask_has_slot(next_mask, s))
                && (s != write_slot
                    ==> spec_mask_has_slot(next_mask, s) == spec_mask_has_slot(def_mask, s))
                && (spec_mask_has_slot(def_mask, s) ==> spec_mask_has_slot(next_mask, s))
        ) by {
            lemma_set_slot_bit_exact(def_mask, write_slot, s);
        }
        lemma_set_slot_bit_exact(def_mask, write_slot, write_slot);
    }
    Ok(next_mask)
}

/// Verus-verified Noble SSA `if`/`else` branch definite-assignment join and nesting-depth gate.
///
/// Proves bidirectionally that `Ok(VerifiedSsaDefInitWitness)` is minted IFF
/// `nesting_depth <= max_nesting && max_nesting <= 64`, with exact branch intersection
/// `joined_mask = then_mask & else_mask` (zero branch-only definitions survive the join).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ssa_branch_join_valid(nesting_depth, max_nesting),
            match res {
                Ok(w) => {
                    max_nesting <= MAX_SSA_NESTING_DEPTH
                        && nesting_depth <= max_nesting
                        && nesting_depth <= MAX_SSA_NESTING_DEPTH
                        && spec_ssa_witness_joined_mask(w) == (then_mask & else_mask)
                        && spec_ssa_witness_then_mask(w) == then_mask
                        && spec_ssa_witness_else_mask(w) == else_mask
                        && spec_ssa_witness_nesting_depth(w) == nesting_depth
                        && spec_ssa_witness_max_nesting(w) == max_nesting
                        && (spec_ssa_witness_joined_mask(w) & !then_mask) == 0u64
                        && (spec_ssa_witness_joined_mask(w) & !else_mask) == 0u64
                        && (forall|s: u8|
                            s < SSA_MASK_SLOTS ==> (
                                #[trigger] spec_mask_has_slot(spec_ssa_witness_joined_mask(w), s)
                                    <==> (spec_mask_has_slot(then_mask, s)
                                        && spec_mask_has_slot(else_mask, s))
                            ))
                },
                Err(SsaDefInitCoreError::InvalidMaxNesting) => {
                    max_nesting > MAX_SSA_NESTING_DEPTH
                },
                Err(SsaDefInitCoreError::NestingDepthExceeded) => {
                    max_nesting <= MAX_SSA_NESTING_DEPTH && nesting_depth > max_nesting
                },
                Err(_) => false,
            },
    )
)]
pub fn verify_ssa_branch_definit_join(
    then_mask: u64,
    else_mask: u64,
    nesting_depth: u8,
    max_nesting: u8,
) -> Result<VerifiedSsaDefInitWitness, SsaDefInitCoreError> {
    if max_nesting > MAX_SSA_NESTING_DEPTH {
        return Err(SsaDefInitCoreError::InvalidMaxNesting);
    }
    if nesting_depth > max_nesting {
        return Err(SsaDefInitCoreError::NestingDepthExceeded);
    }
    let joined_mask: u64 = then_mask & else_mask;
    let witness = VerifiedSsaDefInitWitness {
        joined_mask,
        then_mask,
        else_mask,
        nesting_depth,
        max_nesting,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_and_subset_both(then_mask, else_mask);
        assert forall|s: u8| s < SSA_MASK_SLOTS implies (
            #[trigger] spec_mask_has_slot(spec_ssa_witness_joined_mask(witness), s)
                <==> (spec_mask_has_slot(then_mask, s) && spec_mask_has_slot(else_mask, s))
        ) by {
            lemma_and_slot_bit_iff(then_mask, else_mask, s);
        }
    }
    Ok(witness)
}
