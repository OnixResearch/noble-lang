//! Verus-verified Pure `#![no_std]` Zero-Dependency `.nssa` Canonical Merkle
//! Framing, Nesting Depth Bound (`<= 64`), Definite-Assignment Monotonicity
//! (`if`/`else` Intersection & 0-Trip `for` Loop Preservation), and Injective
//! Canonical Header Framing Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` /
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]`, verified by Verus
//! (`--no-cheating`) and compiled by `rustc` with zero `std`, zero `alloc`,
//! zero `unsafe`, zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::text_early_cutoff::Blake3HasherNoStd;

/// Maximum `.nssa` control-flow nesting depth (`if`/`for` cap = 64).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MAX_NESTING_DEPTH: usize = 64;

/// Maximum `.nssa` StoreWorld slot count (`512` slots = `8 * 64` bitset words).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MAX_SLOTS: usize = 512;

/// Maximum System V ABI parameter arity for `.nssa` StoreWorld functions (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MAX_ARITY: usize = 4;

/// Number of `u64` words in [`NssaDefInitBitset`] (`8 * 64 == 512 == NSSA_MAX_SLOTS`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_DEF_INIT_WORDS: usize = 8;

/// Exact 20-byte canonical magic prefix `b"noble-merkle-ssa/v1\0"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MERKLE_MAGIC_HEADER: [u8; 20] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 109u8, 101u8, 114u8, 107u8, 108u8, 101u8, 45u8,
    115u8, 115u8, 97u8, 47u8, 118u8, 49u8, 0u8,
];

/// Canonical Merkle v2 node kind tag for `StoreWorldV2` (`0x57`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_TAG_NODE_STORE_WORLD_V2: u8 = 0x57;

/// Canonical Merkle v2 binary header format version (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MERKLE_FORMAT_VERSION: u16 = 2;

/// Canonical Merkle v2 callee edge tag: builtin callee (`0x01`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_TAG_EDGE_BUILTIN: u8 = 0x01;

/// Canonical Merkle v2 callee edge tag: v2 `SwImportId` (`0x02`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_TAG_EDGE_SW_IMPORT: u8 = 0x02;

/// Canonical Merkle v2 callee edge tag: v1 `SwCallee` (`0x03`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_TAG_EDGE_SW_CALLEE: u8 = 0x03;

/// Exact byte length of the fixed Merkle v2 header prefix:
/// `magic[20] || tag[1] || ver[2] || arity[4] || num_slots[4] || ret_slot[4] || entry_pre[32] || edge_count[4]` = `71` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_MERKLE_FIXED_HEADER_BYTES: usize = 71;

/// Exact encoded byte length of a `Builtin` callee edge (`1 + 4 + 1 + 32 = 38` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_EDGE_BUILTIN_BYTES: usize = 38;

/// Exact encoded byte length of a `SwImport` or `SwCallee` edge (`1 + 4 + 4 + 4 + 32 + 32 = 77` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_EDGE_SW_BYTES: usize = 77;

/// Closed fail-closed error enum for `.nssa` nesting, definite assignment, and Merkle framing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NssaMerkleCoreError {
    NestingDepthExceeded,
    InvalidArity,
    SlotOutOfRange,
    UnassignedSlotRead,
    TrailingSourceForbidden,
    UnreachableAfterRet,
    CountExceedsU32,
    TruncatedHeader,
    BadMagicHeader,
    BadNodeTag,
    BadFormatVersion,
    BadEdgeTag,
    HeaderPrefixMismatch,
    EmptyBodySlice,
}

/// Fixed 512-slot definite-assignment bitset (`8 * 64` bits) for `.nssa` StoreWorld analysis.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NssaDefInitBitset {
    pub words: [u64; NSSA_DEF_INIT_WORDS],
}

/// Canonical fixed header fields of a `noble-merkle-ssa/v1` `store_world_v2` node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NssaMerkleHeaderV2 {
    pub arity: u32,
    pub num_slots: u32,
    pub ret_slot: u32,
    pub entry_pre_blake3: [u8; 32],
    pub edge_count: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

/// True iff slot `s` (`0 <= s < 512`) is definitely assigned in bitset `bs`.
pub open spec fn spec_slot_defined(bs: NssaDefInitBitset, s: int) -> bool {
    0 <= s < NSSA_MAX_SLOTS as int
        && ((bs.words[s / 64] >> ((s % 64) as u64)) & 1u64) != 0u64
}

/// Subset relation on definite-assignment bitsets (`a ⊆ b`).
pub open spec fn spec_def_init_subset(a: NssaDefInitBitset, b: NssaDefInitBitset) -> bool {
    forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int && spec_slot_defined(a, s) ==> spec_slot_defined(b, s)
}

/// Pure spec intersection of two definite-assignment bitsets (used on `if`/`else` joins).
pub open spec fn spec_def_init_intersect(a: NssaDefInitBitset, b: NssaDefInitBitset) -> NssaDefInitBitset {
    NssaDefInitBitset {
        words: [
            a.words[0] & b.words[0],
            a.words[1] & b.words[1],
            a.words[2] & b.words[2],
            a.words[3] & b.words[3],
            a.words[4] & b.words[4],
            a.words[5] & b.words[5],
            a.words[6] & b.words[6],
            a.words[7] & b.words[7],
        ],
    }
}

/// Exact little-endian `u16` decoding of `b[off..off+2]`.
pub open spec fn spec_u16_le(b: Seq<u8>, off: int) -> u16 {
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

/// Exact little-endian `u32` decoding of `b[off..off+4]`.
pub open spec fn spec_u32_le(b: Seq<u8>, off: int) -> u32 {
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

/// Pure spec predicate matching the canonical 71-byte Merkle v2 header encoding of `hdr`.
pub open spec fn spec_header_v2_matches_bytes(hdr: NssaMerkleHeaderV2, bytes: Seq<u8>) -> bool {
    bytes.len() >= NSSA_MERKLE_FIXED_HEADER_BYTES
        && (forall|i: int| 0 <= i < 20 ==> #[trigger] bytes[i] == NSSA_MERKLE_MAGIC_HEADER@[i])
        && bytes[20] == NSSA_TAG_NODE_STORE_WORLD_V2
        && spec_u16_le(bytes, 21) == NSSA_MERKLE_FORMAT_VERSION
        && spec_u32_le(bytes, 23) == hdr.arity
        && spec_u32_le(bytes, 27) == hdr.num_slots
        && spec_u32_le(bytes, 31) == hdr.ret_slot
        && (forall|k: int| 0 <= k < 32 ==> #[trigger] bytes[35 + k] == hdr.entry_pre_blake3@[k])
        && spec_u32_le(bytes, 67) == hdr.edge_count
}

proof fn lemma_u16_le_roundtrip(v: u16)
    ensures
        ((v & 0xffu16) as u8 as u16) | ((((v >> 8u16) & 0xffu16) as u8 as u16) << 8u16) == v,
{
    assert((((v & 0xffu16) as u8 as u16) | ((((v >> 8u16) & 0xffu16) as u8 as u16) << 8u16)) == v)
        by (bit_vector);
}

proof fn lemma_u32_le_roundtrip(v: u32)
    ensures
        ((v & 0xffu32) as u8 as u32)
            | ((((v >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xffu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xffu32) as u8 as u32) << 24u32)
            == v,
{
    assert(
        ((v & 0xffu32) as u8 as u32)
            | ((((v >> 8u32) & 0xffu32) as u8 as u32) << 8u32)
            | ((((v >> 16u32) & 0xffu32) as u8 as u32) << 16u32)
            | ((((v >> 24u32) & 0xffu32) as u8 as u32) << 24u32)
            == v
    ) by (bit_vector);
}

proof fn lemma_set_bit_properties(w: u64, bit: u64, other: u64)
    requires
        bit < 64u64,
        other < 64u64,
    ensures
        (((w | (1u64 << bit)) >> bit) & 1u64) != 0u64,
        other != bit ==> ((((w | (1u64 << bit)) >> other) & 1u64) != 0u64)
            == (((w >> other) & 1u64) != 0u64),
        (((w >> other) & 1u64) != 0u64) ==> ((((w | (1u64 << bit)) >> other) & 1u64) != 0u64),
{
    assert(
        bit < 64u64 && other < 64u64 ==> (
            ((((w | (1u64 << bit)) >> bit) & 1u64) != 0u64)
                && (other != bit ==> ((((w | (1u64 << bit)) >> other) & 1u64) != 0u64)
                    == (((w >> other) & 1u64) != 0u64))
                && ((((w >> other) & 1u64) != 0u64)
                    ==> ((((w | (1u64 << bit)) >> other) & 1u64) != 0u64))
        )
    ) by (bit_vector);
}

proof fn lemma_and_bit_iff(x: u64, y: u64, bit: u64)
    requires
        bit < 64u64,
    ensures
        ((((x & y) >> bit) & 1u64) != 0u64)
            <==> ((((x >> bit) & 1u64) != 0u64) && (((y >> bit) & 1u64) != 0u64)),
{
    assert(
        bit < 64u64 ==> (
            ((((x & y) >> bit) & 1u64) != 0u64)
                <==> ((((x >> bit) & 1u64) != 0u64) && (((y >> bit) & 1u64) != 0u64))
        )
    ) by (bit_vector);
}

proof fn lemma_zero_word_no_bits(bit: u64)
    requires
        bit < 64u64,
    ensures
        ((0u64 >> bit) & 1u64) == 0u64,
{
    assert(bit < 64u64 ==> ((0u64 >> bit) & 1u64) == 0u64) by (bit_vector);
}

/// Proves that `if`/`else` definite-assignment intersection preserves every variable
/// defined before the branch (`pre ⊆ then && pre ⊆ else ==> pre ⊆ (then ∩ else)`)
/// and never invents a definition absent from either branch.
pub proof fn lemma_def_init_if_else_monotone(
    pre: NssaDefInitBitset,
    then_bs: NssaDefInitBitset,
    else_bs: NssaDefInitBitset,
)
    requires
        spec_def_init_subset(pre, then_bs),
        spec_def_init_subset(pre, else_bs),
    ensures
        spec_def_init_subset(pre, spec_def_init_intersect(then_bs, else_bs)),
        spec_def_init_subset(spec_def_init_intersect(then_bs, else_bs), then_bs),
        spec_def_init_subset(spec_def_init_intersect(then_bs, else_bs), else_bs),
{
    let inter = spec_def_init_intersect(then_bs, else_bs);
    assert forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int implies (
        spec_slot_defined(inter, s)
            <==> (spec_slot_defined(then_bs, s) && spec_slot_defined(else_bs, s))
    ) by {
        let w = s / 64;
        let bit = (s % 64) as u64;
        lemma_and_bit_iff(then_bs.words[w], else_bs.words[w], bit);
    }
}

/// Proves exact injectivity of canonical `noble-merkle-ssa/v1` fixed header framing:
/// if two [`NssaMerkleHeaderV2`] headers match the same encoded byte slice, every field
/// (`arity`, `num_slots`, `ret_slot`, `entry_pre_blake3`, `edge_count`) is identical.
pub proof fn lemma_merkle_v2_header_framing_injective(
    a: NssaMerkleHeaderV2,
    b: NssaMerkleHeaderV2,
    bytes: Seq<u8>,
)
    requires
        spec_header_v2_matches_bytes(a, bytes),
        spec_header_v2_matches_bytes(b, bytes),
    ensures
        a.arity == b.arity,
        a.num_slots == b.num_slots,
        a.ret_slot == b.ret_slot,
        a.edge_count == b.edge_count,
        a.entry_pre_blake3@ =~= b.entry_pre_blake3@,
        a == b,
{
    assert forall|k: int| 0 <= k < 32 implies a.entry_pre_blake3@[k] == b.entry_pre_blake3@[k] by {
        assert(bytes[35 + k] == a.entry_pre_blake3@[k]);
        assert(bytes[35 + k] == b.entry_pre_blake3@[k]);
    }
    assert(a.entry_pre_blake3@ =~= b.entry_pre_blake3@);
    assert(a.entry_pre_blake3 == b.entry_pre_blake3);
}

/// Proves that all three Merkle v2 callee edge tags are pairwise distinct and distinct
/// from the node tag `0x57`.
pub proof fn lemma_merkle_v2_tags_pairwise_distinct()
    ensures
        NSSA_TAG_EDGE_BUILTIN != NSSA_TAG_EDGE_SW_IMPORT,
        NSSA_TAG_EDGE_BUILTIN != NSSA_TAG_EDGE_SW_CALLEE,
        NSSA_TAG_EDGE_SW_IMPORT != NSSA_TAG_EDGE_SW_CALLEE,
        NSSA_TAG_NODE_STORE_WORLD_V2 != NSSA_TAG_EDGE_BUILTIN,
        NSSA_TAG_NODE_STORE_WORLD_V2 != NSSA_TAG_EDGE_SW_IMPORT,
        NSSA_TAG_NODE_STORE_WORLD_V2 != NSSA_TAG_EDGE_SW_CALLEE,
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@[0] == (v & 0xffu16) as u8,
        res@[1] == ((v >> 8u16) & 0xffu16) as u8,
))]
#[inline]
fn u16_to_le2(v: u16) -> [u8; 2] {
    [(v & 0xffu16) as u8, ((v >> 8u16) & 0xffu16) as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@[0] == (v & 0xffu32) as u8,
        res@[1] == ((v >> 8u32) & 0xffu32) as u8,
        res@[2] == ((v >> 16u32) & 0xffu32) as u8,
        res@[3] == ((v >> 24u32) & 0xffu32) as u8,
))]
#[inline]
fn u32_to_le4(v: u32) -> [u8; 4] {
    [
        (v & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        ((v >> 24u32) & 0xffu32) as u8,
    ]
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        (off as int) + 2 <= buf@.len(),
    ensures
        res == spec_u16_le(buf@, off as int),
))]
#[inline]
fn read_u16_le_unchecked(buf: &[u8], off: usize) -> u16 {
    (buf[off] as u16) | ((buf[off + 1] as u16) << 8u16)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        (off as int) + 4 <= buf@.len(),
    ensures
        res == spec_u32_le(buf@, off as int),
))]
#[inline]
fn read_u32_le_unchecked(buf: &[u8], off: usize) -> u32 {
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

/// Checked narrowing conversion `usize -> u32` for canonical Merkle encoding.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => (v as usize) == val && val <= u32::MAX as usize,
            Err(NssaMerkleCoreError::CountExceedsU32) => val > u32::MAX as usize,
            Err(_) => false,
        }
))]
pub fn checked_usize_to_u32(val: usize) -> Result<u32, NssaMerkleCoreError> {
    if val > u32::MAX as usize {
        return Err(NssaMerkleCoreError::CountExceedsU32);
    }
    Ok(val as u32)
}

/// Enter a nested `if` / `for` control-flow block, enforcing `depth <= NSSA_MAX_NESTING_DEPTH` (`64`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => {
                current_depth < NSSA_MAX_NESTING_DEPTH
                    && next == current_depth + 1
                    && next <= NSSA_MAX_NESTING_DEPTH
            },
            Err(NssaMerkleCoreError::NestingDepthExceeded) => {
                current_depth >= NSSA_MAX_NESTING_DEPTH
            },
            Err(_) => false,
        }
))]
pub fn check_enter_nesting_depth(current_depth: usize) -> Result<usize, NssaMerkleCoreError> {
    if current_depth >= NSSA_MAX_NESTING_DEPTH {
        return Err(NssaMerkleCoreError::NestingDepthExceeded);
    }
    Ok(current_depth + 1)
}

/// Leave a nested `if` / `for` control-flow block with saturating decrement.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        current_depth > 0 ==> res == current_depth - 1,
        current_depth == 0 ==> res == 0,
        res <= current_depth,
))]
pub fn exit_nesting_depth(current_depth: usize) -> usize {
    if current_depth > 0 {
        current_depth - 1
    } else {
        0
    }
}

/// Reject any statement appearing after terminal top-level `ret` (`E_SW_UNREACHABLE_AFTER_RET`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> !(is_top_level && has_ret),
        res.is_err() ==> res == Err(NssaMerkleCoreError::UnreachableAfterRet),
))]
pub fn check_stmt_after_ret(is_top_level: bool, has_ret: bool) -> Result<(), NssaMerkleCoreError> {
    if is_top_level && has_ret {
        return Err(NssaMerkleCoreError::UnreachableAfterRet);
    }
    Ok(())
}

/// Enforce whole-input parser exhaustion (`E_SW_TRAILING_SOURCE`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> pos == total_lines,
        res.is_err() ==> res == Err(NssaMerkleCoreError::TrailingSourceForbidden),
))]
pub fn check_whole_input_exhausted(pos: usize, total_lines: usize) -> Result<(), NssaMerkleCoreError> {
    if pos != total_lines {
        return Err(NssaMerkleCoreError::TrailingSourceForbidden);
    }
    Ok(())
}

/// Construct an empty definite-assignment bitset (zero slots defined).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int ==> !spec_slot_defined(res, s),
))]
pub fn def_init_empty() -> NssaDefInitBitset {
    let bs = NssaDefInitBitset {
        words: [0u64; NSSA_DEF_INIT_WORDS],
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int implies !spec_slot_defined(bs, s) by {
            lemma_zero_word_no_bits((s % 64) as u64);
        }
    }
    bs
}

/// Initialize a definite-assignment bitset for a function with `arity` (`1..=4`) parameters.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(bs) => {
                1 <= arity && arity <= NSSA_MAX_ARITY
                    && (forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int
                        ==> (spec_slot_defined(bs, s) <==> 0 <= s < arity as int))
            },
            Err(NssaMerkleCoreError::InvalidArity) => arity == 0 || arity > NSSA_MAX_ARITY,
            Err(_) => false,
        }
))]
pub fn def_init_from_arity(arity: usize) -> Result<NssaDefInitBitset, NssaMerkleCoreError> {
    if arity == 0 || arity > NSSA_MAX_ARITY {
        return Err(NssaMerkleCoreError::InvalidArity);
    }
    let mut bs = def_init_empty();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= arity <= NSSA_MAX_ARITY,
            0 <= i <= arity,
            forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int
                ==> (spec_slot_defined(bs, s) <==> 0 <= s < i as int),
        decreases arity - i,
    ))]
    while i < arity {
        bs = match def_init_define_slot(bs, i) {
            Ok(next) => next,
            Err(_) => return Err(NssaMerkleCoreError::InvalidArity),
        };
        i = i + 1;
    }
    Ok(bs)
}

/// Mark `slot` as definitely assigned, proving strict monotonicity (`bs ⊆ out`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => {
                slot < NSSA_MAX_SLOTS
                    && spec_slot_defined(out, slot as int)
                    && (forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int && s != slot as int
                        ==> spec_slot_defined(out, s) == spec_slot_defined(bs, s))
                    && spec_def_init_subset(bs, out)
            },
            Err(NssaMerkleCoreError::SlotOutOfRange) => slot >= NSSA_MAX_SLOTS,
            Err(_) => false,
        }
))]
pub fn def_init_define_slot(
    bs: NssaDefInitBitset,
    slot: usize,
) -> Result<NssaDefInitBitset, NssaMerkleCoreError> {
    if slot >= NSSA_MAX_SLOTS {
        return Err(NssaMerkleCoreError::SlotOutOfRange);
    }
    let word_idx = slot / 64;
    let bit = (slot % 64) as u64;
    let mut words = bs.words;
    let old_w = words[word_idx];
    let new_w = old_w | (1u64 << bit);
    words[word_idx] = new_w;
    let out = NssaDefInitBitset { words };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int implies (
            (s == slot as int ==> spec_slot_defined(out, s))
                && (s != slot as int ==> spec_slot_defined(out, s) == spec_slot_defined(bs, s))
                && (spec_slot_defined(bs, s) ==> spec_slot_defined(out, s))
        ) by {
            let sw = s / 64;
            let sb = (s % 64) as u64;
            if sw == word_idx as int {
                lemma_set_bit_properties(old_w, bit, sb);
            }
        }
    }
    Ok(out)
}

/// Verify that `slot` is in bounds and definitely assigned before reading (`E_SW_UNINIT_VAR`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => slot < NSSA_MAX_SLOTS && spec_slot_defined(bs, slot as int),
            Err(NssaMerkleCoreError::SlotOutOfRange) => slot >= NSSA_MAX_SLOTS,
            Err(NssaMerkleCoreError::UnassignedSlotRead) => {
                slot < NSSA_MAX_SLOTS && !spec_slot_defined(bs, slot as int)
            },
            Err(_) => false,
        }
))]
pub fn def_init_check_read(bs: NssaDefInitBitset, slot: usize) -> Result<(), NssaMerkleCoreError> {
    if slot >= NSSA_MAX_SLOTS {
        return Err(NssaMerkleCoreError::SlotOutOfRange);
    }
    let word_idx = slot / 64;
    let bit = (slot % 64) as u64;
    if ((bs.words[word_idx] >> bit) & 1u64) == 0u64 {
        return Err(NssaMerkleCoreError::UnassignedSlotRead);
    }
    Ok(())
}

/// Merge `if`/`else` branch definite-assignment sets by exact intersection (`then ∩ else`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_def_init_intersect(then_bs, else_bs),
        forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int ==> (
            spec_slot_defined(res, s)
                <==> (spec_slot_defined(then_bs, s) && spec_slot_defined(else_bs, s))
        ),
        spec_def_init_subset(res, then_bs),
        spec_def_init_subset(res, else_bs),
))]
pub fn def_init_merge_if_else(
    then_bs: NssaDefInitBitset,
    else_bs: NssaDefInitBitset,
) -> NssaDefInitBitset {
    let out = NssaDefInitBitset {
        words: [
            then_bs.words[0] & else_bs.words[0],
            then_bs.words[1] & else_bs.words[1],
            then_bs.words[2] & else_bs.words[2],
            then_bs.words[3] & else_bs.words[3],
            then_bs.words[4] & else_bs.words[4],
            then_bs.words[5] & else_bs.words[5],
            then_bs.words[6] & else_bs.words[6],
            then_bs.words[7] & else_bs.words[7],
        ],
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int implies (
            spec_slot_defined(out, s)
                <==> (spec_slot_defined(then_bs, s) && spec_slot_defined(else_bs, s))
        ) by {
            let w = s / 64;
            let bit = (s % 64) as u64;
            lemma_and_bit_iff(then_bs.words[w], else_bs.words[w], bit);
        }
    }
    out
}

/// Compute post-loop definite-assignment state for a possibly 0-trip `for` loop:
/// strictly preserves `pre_loop_bs` so loop-body-only definitions never escape.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == pre_loop_bs,
        forall|s: int| 0 <= s < NSSA_MAX_SLOTS as int
            ==> spec_slot_defined(res, s) == spec_slot_defined(pre_loop_bs, s),
))]
pub fn def_init_after_for_loop(
    pre_loop_bs: NssaDefInitBitset,
    _body_out_bs: NssaDefInitBitset,
) -> NssaDefInitBitset {
    pre_loop_bs
}

/// Encode the fixed 71-byte canonical `noble-merkle-ssa/v1` `store_world_v2` header prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_header_v2_matches_bytes(*hdr, res@),
))]
pub fn encode_merkle_v2_header(hdr: &NssaMerkleHeaderV2) -> [u8; NSSA_MERKLE_FIXED_HEADER_BYTES] {
    let NssaMerkleHeaderV2 {
        arity,
        num_slots,
        ret_slot,
        entry_pre_blake3,
        edge_count,
    } = *hdr;

    let mut out = [0u8; NSSA_MERKLE_FIXED_HEADER_BYTES];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 20,
            forall|k: int| 0 <= k < i as int ==> #[trigger] out@[k] == NSSA_MERKLE_MAGIC_HEADER@[k],
        decreases 20 - i,
    ))]
    while i < 20 {
        out[i] = NSSA_MERKLE_MAGIC_HEADER[i];
        i = i + 1;
    }
    out[20] = NSSA_TAG_NODE_STORE_WORLD_V2;
    let ver = u16_to_le2(NSSA_MERKLE_FORMAT_VERSION);
    out[21] = ver[0];
    out[22] = ver[1];
    let a_le = u32_to_le4(arity);
    out[23] = a_le[0];
    out[24] = a_le[1];
    out[25] = a_le[2];
    out[26] = a_le[3];
    let ns_le = u32_to_le4(num_slots);
    out[27] = ns_le[0];
    out[28] = ns_le[1];
    out[29] = ns_le[2];
    out[30] = ns_le[3];
    let rs_le = u32_to_le4(ret_slot);
    out[31] = rs_le[0];
    out[32] = rs_le[1];
    out[33] = rs_le[2];
    out[34] = rs_le[3];

    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= 32,
            forall|k: int| 0 <= k < 20 ==> #[trigger] out@[k] == NSSA_MERKLE_MAGIC_HEADER@[k],
            out@[20] == NSSA_TAG_NODE_STORE_WORLD_V2,
            out@[21] == ver@[0] && out@[22] == ver@[1],
            out@[23] == a_le@[0] && out@[24] == a_le@[1] && out@[25] == a_le@[2] && out@[26] == a_le@[3],
            out@[27] == ns_le@[0] && out@[28] == ns_le@[1] && out@[29] == ns_le@[2] && out@[30] == ns_le@[3],
            out@[31] == rs_le@[0] && out@[32] == rs_le@[1] && out@[33] == rs_le@[2] && out@[34] == rs_le@[3],
            forall|k: int| 0 <= k < j as int ==> #[trigger] out@[35 + k] == entry_pre_blake3@[k],
        decreases 32 - j,
    ))]
    while j < 32 {
        out[35 + j] = entry_pre_blake3[j];
        j = j + 1;
    }
    let ec_le = u32_to_le4(edge_count);
    out[67] = ec_le[0];
    out[68] = ec_le[1];
    out[69] = ec_le[2];
    out[70] = ec_le[3];

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u16_le_roundtrip(NSSA_MERKLE_FORMAT_VERSION);
        lemma_u32_le_roundtrip(arity);
        lemma_u32_le_roundtrip(num_slots);
        lemma_u32_le_roundtrip(ret_slot);
        lemma_u32_le_roundtrip(edge_count);
    }
    out
}

/// Decode and validate the fixed 71-byte canonical `noble-merkle-ssa/v1` `store_world_v2` header prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) => spec_header_v2_matches_bytes(hdr, bytes@),
            Err(_) => true,
        }
))]
pub fn decode_merkle_v2_header(bytes: &[u8]) -> Result<NssaMerkleHeaderV2, NssaMerkleCoreError> {
    if bytes.len() < NSSA_MERKLE_FIXED_HEADER_BYTES {
        return Err(NssaMerkleCoreError::TruncatedHeader);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() >= NSSA_MERKLE_FIXED_HEADER_BYTES,
            0 <= i <= 20,
            forall|k: int| 0 <= k < i as int ==> #[trigger] bytes@[k] == NSSA_MERKLE_MAGIC_HEADER@[k],
        decreases 20 - i,
    ))]
    while i < 20 {
        if bytes[i] != NSSA_MERKLE_MAGIC_HEADER[i] {
            return Err(NssaMerkleCoreError::BadMagicHeader);
        }
        i = i + 1;
    }
    if bytes[20] != NSSA_TAG_NODE_STORE_WORLD_V2 {
        return Err(NssaMerkleCoreError::BadNodeTag);
    }
    let version = read_u16_le_unchecked(bytes, 21);
    if version != NSSA_MERKLE_FORMAT_VERSION {
        return Err(NssaMerkleCoreError::BadFormatVersion);
    }
    let arity = read_u32_le_unchecked(bytes, 23);
    let num_slots = read_u32_le_unchecked(bytes, 27);
    let ret_slot = read_u32_le_unchecked(bytes, 31);
    let mut entry_pre_blake3 = [0u8; 32];
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() >= NSSA_MERKLE_FIXED_HEADER_BYTES,
            0 <= j <= 32,
            forall|k: int| 0 <= k < j as int ==> #[trigger] entry_pre_blake3@[k] == bytes@[35 + k],
        decreases 32 - j,
    ))]
    while j < 32 {
        entry_pre_blake3[j] = bytes[35 + j];
        j = j + 1;
    }
    let edge_count = read_u32_le_unchecked(bytes, 67);
    Ok(NssaMerkleHeaderV2 {
        arity,
        num_slots,
        ret_slot,
        entry_pre_blake3,
        edge_count,
    })
}

/// Encode a canonical `Builtin` Merkle v2 callee edge (`38` bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res@[0] == NSSA_TAG_EDGE_BUILTIN,
        spec_u32_le(res@, 1) == callee_idx,
        res@[5] == builtin_kind_tag,
        forall|k: int| 0 <= k < 32 ==> #[trigger] res@[6 + k] == callee_ssa_blake3@[k],
))]
pub fn encode_merkle_edge_builtin(
    callee_idx: u32,
    builtin_kind_tag: u8,
    callee_ssa_blake3: &[u8; 32],
) -> [u8; NSSA_EDGE_BUILTIN_BYTES] {
    let mut out = [0u8; NSSA_EDGE_BUILTIN_BYTES];
    out[0] = NSSA_TAG_EDGE_BUILTIN;
    let idx_le = u32_to_le4(callee_idx);
    out[1] = idx_le[0];
    out[2] = idx_le[1];
    out[3] = idx_le[2];
    out[4] = idx_le[3];
    out[5] = builtin_kind_tag;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= 32,
            out@[0] == NSSA_TAG_EDGE_BUILTIN,
            out@[1] == idx_le@[0] && out@[2] == idx_le@[1] && out@[3] == idx_le@[2] && out@[4] == idx_le@[3],
            out@[5] == builtin_kind_tag,
            forall|k: int| 0 <= k < j as int ==> #[trigger] out@[6 + k] == callee_ssa_blake3@[k],
        decreases 32 - j,
    ))]
    while j < 32 {
        out[6 + j] = callee_ssa_blake3[j];
        j = j + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32_le_roundtrip(callee_idx);
    }
    out
}

/// Encode a canonical `SwImport` (`0x02`) or `SwCallee` (`0x03`) Merkle v2 edge (`77` bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => {
                (tag == NSSA_TAG_EDGE_SW_IMPORT || tag == NSSA_TAG_EDGE_SW_CALLEE)
                    && out@[0] == tag
                    && spec_u32_le(out@, 1) == callee_idx
                    && spec_u32_le(out@, 5) == depth
                    && spec_u32_le(out@, 9) == arity
                    && (forall|k: int| 0 <= k < 32 ==> #[trigger] out@[13 + k] == hash_bytes@[k])
                    && (forall|k: int| 0 <= k < 32 ==> #[trigger] out@[45 + k] == entry_pre_blake3@[k])
            },
            Err(NssaMerkleCoreError::BadEdgeTag) => {
                tag != NSSA_TAG_EDGE_SW_IMPORT && tag != NSSA_TAG_EDGE_SW_CALLEE
            },
            Err(_) => false,
        }
))]
pub fn encode_merkle_edge_sw(
    tag: u8,
    callee_idx: u32,
    depth: u32,
    arity: u32,
    hash_bytes: &[u8; 32],
    entry_pre_blake3: &[u8; 32],
) -> Result<[u8; NSSA_EDGE_SW_BYTES], NssaMerkleCoreError> {
    if tag != NSSA_TAG_EDGE_SW_IMPORT && tag != NSSA_TAG_EDGE_SW_CALLEE {
        return Err(NssaMerkleCoreError::BadEdgeTag);
    }
    let mut out = [0u8; NSSA_EDGE_SW_BYTES];
    out[0] = tag;
    let idx_le = u32_to_le4(callee_idx);
    out[1] = idx_le[0];
    out[2] = idx_le[1];
    out[3] = idx_le[2];
    out[4] = idx_le[3];
    let dep_le = u32_to_le4(depth);
    out[5] = dep_le[0];
    out[6] = dep_le[1];
    out[7] = dep_le[2];
    out[8] = dep_le[3];
    let ar_le = u32_to_le4(arity);
    out[9] = ar_le[0];
    out[10] = ar_le[1];
    out[11] = ar_le[2];
    out[12] = ar_le[3];
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= 32,
            out@[0] == tag,
            out@[1] == idx_le@[0] && out@[2] == idx_le@[1] && out@[3] == idx_le@[2] && out@[4] == idx_le@[3],
            out@[5] == dep_le@[0] && out@[6] == dep_le@[1] && out@[7] == dep_le@[2] && out@[8] == dep_le@[3],
            out@[9] == ar_le@[0] && out@[10] == ar_le@[1] && out@[11] == ar_le@[2] && out@[12] == ar_le@[3],
            forall|k: int| 0 <= k < j as int ==> #[trigger] out@[13 + k] == hash_bytes@[k],
            forall|k: int| 0 <= k < j as int ==> #[trigger] out@[45 + k] == entry_pre_blake3@[k],
        decreases 32 - j,
    ))]
    while j < 32 {
        out[13 + j] = hash_bytes[j];
        out[45 + j] = entry_pre_blake3[j];
        j = j + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32_le_roundtrip(callee_idx);
        lemma_u32_le_roundtrip(depth);
        lemma_u32_le_roundtrip(arity);
    }
    Ok(out)
}

/// Verify that `raw` begins with exact byte prefix `expected_header` and retains a non-empty
/// body suffix (`raw.len() > expected_header.len()`), returning the verified body start offset.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(body_start) => {
                body_start == expected_header@.len()
                    && body_start < raw@.len()
                    && (forall|k: int| 0 <= k < body_start as int
                        ==> #[trigger] raw@[k] == expected_header@[k])
            },
            Err(NssaMerkleCoreError::HeaderPrefixMismatch) => {
                raw@.len() < expected_header@.len()
                    || (exists|k: int| 0 <= k < expected_header@.len() && raw@[k] != expected_header@[k])
            },
            Err(NssaMerkleCoreError::EmptyBodySlice) => {
                raw@.len() == expected_header@.len()
                    && (forall|k: int| 0 <= k < expected_header@.len()
                        ==> #[trigger] raw@[k] == expected_header@[k])
            },
            Err(_) => false,
        }
))]
pub fn verify_merkle_v2_header_prefix_and_body(
    raw: &[u8],
    expected_header: &[u8],
) -> Result<usize, NssaMerkleCoreError> {
    let hdr_len = expected_header.len();
    if raw.len() < hdr_len {
        return Err(NssaMerkleCoreError::HeaderPrefixMismatch);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hdr_len == expected_header@.len(),
            raw@.len() >= hdr_len,
            0 <= i <= hdr_len,
            forall|k: int| 0 <= k < i as int ==> #[trigger] raw@[k] == expected_header@[k],
        decreases hdr_len - i,
    ))]
    while i < hdr_len {
        if raw[i] != expected_header[i] {
            return Err(NssaMerkleCoreError::HeaderPrefixMismatch);
        }
        i = i + 1;
    }
    if raw.len() == hdr_len {
        return Err(NssaMerkleCoreError::EmptyBodySlice);
    }
    Ok(hdr_len)
}

/// Compute domain-separated BLAKE3-256 digest `BLAKE3(domain || 0x00 || data)` in pure
/// Verus-verified `#![no_std]` with zero external crate dependencies.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn blake3_domain_hash_nostd(domain: &[u8], data: &[u8]) -> [u8; 32] {
    let mut h = Blake3HasherNoStd::new();
    h.update(domain);
    let sep = [0u8; 1];
    h.update(&sep);
    h.update(data);
    h.finalize()
}
