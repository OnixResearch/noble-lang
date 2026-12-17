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

use crate::text_early_cutoff::{
    evaluate_floating_npkg_cutoff, Blake3HasherNoStd, FloatingNpkgEarlyCutoff,
    TextEarlyCutoffError, TextManifestDigestV1,
};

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

// ============================================================================
// First-Order Refinement Type Canonical Normalizer & `refine_type_id` Core
// (`r[NREF-CANON-01]` — bit-exact with `noble-ssa-ast::refinement_types`)
// ============================================================================

/// Exact 20-byte domain separator `b"noble-refine-type/v1"` for `refine_type_id`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_REFINE_TYPE_ID_DOMAIN: [u8; 20] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 114u8, 101u8, 102u8, 105u8, 110u8, 101u8, 45u8,
    116u8, 121u8, 112u8, 101u8, 47u8, 118u8, 49u8,
];

/// Exact 17-byte domain separator `b"noble-contract/v1"` for Layer-2 `contract_id`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_REFINE_CONTRACT_ID_DOMAIN: [u8; 17] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 99u8, 111u8, 110u8, 116u8, 114u8, 97u8, 99u8, 116u8,
    47u8, 118u8, 49u8,
];

/// Canonical wire format version byte for `refine_type_id` payloads (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_REFINE_CANON_VERSION: u8 = 1;

/// Maximum conjunct clauses accepted by the zero-alloc `#![no_std]` refinement normalizer (`32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_REFINE_MAX_CONJUNCTS: usize = 32;

/// Closed enum of first-order scalar primitive types (`canonical_tag` matches `noble-ssa-ast`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreRefinePrimType {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    Bool,
}

/// Surface first-order comparison operator (`Gt`/`Ge` are canonicalized away).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreRefineCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Canonical comparison operator — `Gt` and `Ge` are statically unrepresentable.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreCanonCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
}

/// Alpha-normalized De Bruijn scalar atom (binder names & alias names are erased to `#k`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreRefineAtom {
    DeBruijn(u32),
    Imm(u64),
}

/// Surface atomic refinement predicate clause before normalization.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreRefineSurfaceClause {
    BoolLit(bool),
    Cmp {
        op: CoreRefineCmpOp,
        lhs: CoreRefineAtom,
        rhs: CoreRefineAtom,
    },
}

/// Canonical atomic refinement predicate clause after orientation & constant folding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreCanonClause {
    BoolLit(bool),
    Cmp {
        op: CoreCanonCmpOp,
        lhs: CoreRefineAtom,
        rhs: CoreRefineAtom,
    },
}

/// Canonical normalized conjunction over `CoreCanonClause` (sorted & deduplicated).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreCanonConjunction {
    pub clauses: [CoreCanonClause; NSSA_REFINE_MAX_CONJUNCTS],
    pub len: usize,
    pub is_false: bool,
}

/// Closed fail-closed error enum for refinement canonicalization.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NssaRefineCanonError {
    TooManyConjuncts,
    TooManyParams,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Canonical tag byte for [`CoreRefinePrimType`].
pub open spec fn spec_refine_prim_tag(p: CoreRefinePrimType) -> u8 {
    match p {
        CoreRefinePrimType::U8 => 1u8,
        CoreRefinePrimType::U16 => 2u8,
        CoreRefinePrimType::U32 => 3u8,
        CoreRefinePrimType::U64 => 4u8,
        CoreRefinePrimType::I8 => 5u8,
        CoreRefinePrimType::I16 => 6u8,
        CoreRefinePrimType::I32 => 7u8,
        CoreRefinePrimType::I64 => 8u8,
        CoreRefinePrimType::Bool => 9u8,
    }
}

/// Canonical tag byte for [`CoreCanonCmpOp`].
pub open spec fn spec_canon_cmp_tag(op: CoreCanonCmpOp) -> u8 {
    match op {
        CoreCanonCmpOp::Eq => 1u8,
        CoreCanonCmpOp::Ne => 2u8,
        CoreCanonCmpOp::Lt => 3u8,
        CoreCanonCmpOp::Le => 4u8,
    }
}

/// Canonical byte sequence of a [`CoreRefineAtom`] (bit-exact with `encode_canon_expr`).
pub open spec fn spec_atom_bytes(a: CoreRefineAtom) -> Seq<u8> {
    match a {
        CoreRefineAtom::DeBruijn(idx) => seq![
            0x01u8,
            (idx & 0xffu32) as u8,
            ((idx >> 8u32) & 0xffu32) as u8,
            ((idx >> 16u32) & 0xffu32) as u8,
            ((idx >> 24u32) & 0xffu32) as u8,
        ],
        CoreRefineAtom::Imm(v) => seq![
            0x02u8,
            (v & 0xffu64) as u8,
            ((v >> 8u64) & 0xffu64) as u8,
            ((v >> 16u64) & 0xffu64) as u8,
            ((v >> 24u64) & 0xffu64) as u8,
            ((v >> 32u64) & 0xffu64) as u8,
            ((v >> 40u64) & 0xffu64) as u8,
            ((v >> 48u64) & 0xffu64) as u8,
            ((v >> 56u64) & 0xffu64) as u8,
        ],
    }
}

/// Lexicographical comparison (`-1` = lt, `0` = eq, `1` = gt) on byte sequences.
pub open spec fn spec_bytes_cmp_at(a: Seq<u8>, b: Seq<u8>, idx: int) -> int
    decreases a.len() - idx,
{
    if idx >= a.len() && idx >= b.len() {
        0int
    } else if idx >= a.len() {
        -1int
    } else if idx >= b.len() {
        1int
    } else if a[idx] < b[idx] {
        -1int
    } else if a[idx] > b[idx] {
        1int
    } else {
        spec_bytes_cmp_at(a, b, idx + 1)
    }
}

pub open spec fn spec_bytes_cmp(a: Seq<u8>, b: Seq<u8>) -> int {
    spec_bytes_cmp_at(a, b, 0)
}

/// Canonical byte sequence of a [`CoreCanonClause`] (bit-exact with `encode_canon_pred`).
pub open spec fn spec_clause_bytes(c: CoreCanonClause) -> Seq<u8> {
    match c {
        CoreCanonClause::BoolLit(b) => seq![0x10u8, if b { 0x01u8 } else { 0x00u8 }],
        CoreCanonClause::Cmp { op, lhs, rhs } => {
            seq![0x11u8, spec_canon_cmp_tag(op)] + spec_atom_bytes(lhs) + spec_atom_bytes(rhs)
        }
    }
}

/// Pure spec normalization of a single surface refinement clause.
pub open spec fn spec_normalize_clause(c: CoreRefineSurfaceClause) -> CoreCanonClause {
    match c {
        CoreRefineSurfaceClause::BoolLit(b) => CoreCanonClause::BoolLit(b),
        CoreRefineSurfaceClause::Cmp { op, lhs, rhs } => {
            let (cop, l, r) = match op {
                CoreRefineCmpOp::Eq => (CoreCanonCmpOp::Eq, lhs, rhs),
                CoreRefineCmpOp::Ne => (CoreCanonCmpOp::Ne, lhs, rhs),
                CoreRefineCmpOp::Lt => (CoreCanonCmpOp::Lt, lhs, rhs),
                CoreRefineCmpOp::Le => (CoreCanonCmpOp::Le, lhs, rhs),
                CoreRefineCmpOp::Gt => (CoreCanonCmpOp::Lt, rhs, lhs),
                CoreRefineCmpOp::Ge => (CoreCanonCmpOp::Le, rhs, lhs),
            };
            match (l, r) {
                (CoreRefineAtom::Imm(a), CoreRefineAtom::Imm(b)) => {
                    let res = match cop {
                        CoreCanonCmpOp::Eq => a == b,
                        CoreCanonCmpOp::Ne => a != b,
                        CoreCanonCmpOp::Lt => a < b,
                        CoreCanonCmpOp::Le => a <= b,
                    };
                    CoreCanonClause::BoolLit(res)
                }
                _ => {
                    if (cop == CoreCanonCmpOp::Eq || cop == CoreCanonCmpOp::Ne)
                        && spec_bytes_cmp(spec_atom_bytes(l), spec_atom_bytes(r)) > 0
                    {
                        CoreCanonClause::Cmp { op: cop, lhs: r, rhs: l }
                    } else {
                        CoreCanonClause::Cmp { op: cop, lhs: l, rhs: r }
                    }
                }
            }
        }
    }
}

proof fn lemma_bytes_cmp_at_antisym(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        0 <= idx,
    ensures
        spec_bytes_cmp_at(a, b, idx) == -spec_bytes_cmp_at(b, a, idx),
    decreases a.len() + b.len() - idx,
{
    if idx >= a.len() && idx >= b.len() {
    } else if idx >= a.len() || idx >= b.len() {
    } else if a[idx] < b[idx] || a[idx] > b[idx] {
    } else {
        lemma_bytes_cmp_at_antisym(a, b, idx + 1);
    }
}

proof fn lemma_bytes_cmp_at_eq_iff(a: Seq<u8>, b: Seq<u8>, idx: int)
    requires
        0 <= idx <= a.len(),
        idx <= b.len(),
    ensures
        spec_bytes_cmp_at(a, b, idx) == 0int <==> (
            a.len() == b.len()
                && (forall|k: int| idx <= k < a.len() ==> a[k] == b[k])
        ),
    decreases a.len() + b.len() - idx,
{
    if idx >= a.len() && idx >= b.len() {
    } else if idx >= a.len() || idx >= b.len() {
    } else if a[idx] != b[idx] {
    } else {
        lemma_bytes_cmp_at_eq_iff(a, b, idx + 1);
    }
}

proof fn lemma_bytes_cmp_at_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, idx: int)
    requires
        0 <= idx,
        spec_bytes_cmp_at(a, b, idx) <= 0int,
        spec_bytes_cmp_at(b, c, idx) <= 0int,
    ensures
        spec_bytes_cmp_at(a, c, idx) <= 0int,
    decreases a.len() + b.len() + c.len() - idx,
{
    if idx >= a.len() {
    } else if idx >= b.len() {
    } else if idx >= c.len() {
    } else if a[idx] < b[idx] {
    } else if a[idx] == b[idx] {
        if b[idx] < c[idx] {
        } else if b[idx] == c[idx] {
            lemma_bytes_cmp_at_trans(a, b, c, idx + 1);
        }
    }
}

proof fn lemma_bytes_cmp_at_strict_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, idx: int)
    requires
        0 <= idx,
        spec_bytes_cmp_at(a, b, idx) < 0int,
        spec_bytes_cmp_at(b, c, idx) < 0int,
    ensures
        spec_bytes_cmp_at(a, c, idx) < 0int,
    decreases a.len() + b.len() + c.len() - idx,
{
    if idx >= a.len() {
    } else if idx >= b.len() {
    } else if idx >= c.len() {
    } else if a[idx] < b[idx] {
    } else if a[idx] == b[idx] {
        if b[idx] < c[idx] {
        } else if b[idx] == c[idx] {
            lemma_bytes_cmp_at_strict_trans(a, b, c, idx + 1);
        }
    }
}

proof fn lemma_u32_le_bytes_inj(x: u32, y: u32)
    requires
        (x & 0xffu32) as u8 == (y & 0xffu32) as u8,
        ((x >> 8u32) & 0xffu32) as u8 == ((y >> 8u32) & 0xffu32) as u8,
        ((x >> 16u32) & 0xffu32) as u8 == ((y >> 16u32) & 0xffu32) as u8,
        ((x >> 24u32) & 0xffu32) as u8 == ((y >> 24u32) & 0xffu32) as u8,
    ensures
        x == y,
{
    lemma_u32_le_roundtrip(x);
    lemma_u32_le_roundtrip(y);
}

proof fn lemma_u64_le_bytes_inj(x: u64, y: u64)
    requires
        (x & 0xffu64) as u8 == (y & 0xffu64) as u8,
        ((x >> 8u64) & 0xffu64) as u8 == ((y >> 8u64) & 0xffu64) as u8,
        ((x >> 16u64) & 0xffu64) as u8 == ((y >> 16u64) & 0xffu64) as u8,
        ((x >> 24u64) & 0xffu64) as u8 == ((y >> 24u64) & 0xffu64) as u8,
        ((x >> 32u64) & 0xffu64) as u8 == ((y >> 32u64) & 0xffu64) as u8,
        ((x >> 40u64) & 0xffu64) as u8 == ((y >> 40u64) & 0xffu64) as u8,
        ((x >> 48u64) & 0xffu64) as u8 == ((y >> 48u64) & 0xffu64) as u8,
        ((x >> 56u64) & 0xffu64) as u8 == ((y >> 56u64) & 0xffu64) as u8,
    ensures
        x == y,
{
    assert(
        (
            (x & 0xffu64) as u8 == (y & 0xffu64) as u8
                && ((x >> 8u64) & 0xffu64) as u8 == ((y >> 8u64) & 0xffu64) as u8
                && ((x >> 16u64) & 0xffu64) as u8 == ((y >> 16u64) & 0xffu64) as u8
                && ((x >> 24u64) & 0xffu64) as u8 == ((y >> 24u64) & 0xffu64) as u8
                && ((x >> 32u64) & 0xffu64) as u8 == ((y >> 32u64) & 0xffu64) as u8
                && ((x >> 40u64) & 0xffu64) as u8 == ((y >> 40u64) & 0xffu64) as u8
                && ((x >> 48u64) & 0xffu64) as u8 == ((y >> 48u64) & 0xffu64) as u8
                && ((x >> 56u64) & 0xffu64) as u8 == ((y >> 56u64) & 0xffu64) as u8
        ) ==> x == y
    ) by (bit_vector);
}

proof fn lemma_atom_bytes_injective(a: CoreRefineAtom, b: CoreRefineAtom)
    requires
        spec_bytes_cmp(spec_atom_bytes(a), spec_atom_bytes(b)) == 0int,
    ensures
        a == b,
{
    let sa = spec_atom_bytes(a);
    let sb = spec_atom_bytes(b);
    lemma_bytes_cmp_at_eq_iff(sa, sb, 0);
    assert(sa[0] == sb[0]);
    match (a, b) {
        (CoreRefineAtom::DeBruijn(x), CoreRefineAtom::DeBruijn(y)) => {
            assert(sa[1] == sb[1] && sa[2] == sb[2] && sa[3] == sb[3] && sa[4] == sb[4]);
            lemma_u32_le_bytes_inj(x, y);
        }
        (CoreRefineAtom::Imm(x), CoreRefineAtom::Imm(y)) => {
            assert(
                sa[1] == sb[1] && sa[2] == sb[2] && sa[3] == sb[3] && sa[4] == sb[4]
                    && sa[5] == sb[5] && sa[6] == sb[6] && sa[7] == sb[7] && sa[8] == sb[8]
            );
            lemma_u64_le_bytes_inj(x, y);
        }
        _ => {}
    }
}

/// Proves that `a >= b` normalizes identically to `b <= a`, `a > b` to `b < a`,
/// `a == b` to `b == a`, and `a != b` to `b != a` (operator orientation & symmetry).
pub proof fn lemma_normalize_clause_orientation_and_symmetry(
    a: CoreRefineAtom,
    b: CoreRefineAtom,
)
    ensures
        spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Ge, lhs: a, rhs: b })
            == spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: b, rhs: a }),
        spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Gt, lhs: a, rhs: b })
            == spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Lt, lhs: b, rhs: a }),
        spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Eq, lhs: a, rhs: b })
            == spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Eq, lhs: b, rhs: a }),
        spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Ne, lhs: a, rhs: b })
            == spec_normalize_clause(CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Ne, lhs: b, rhs: a }),
{
    lemma_bytes_cmp_at_antisym(spec_atom_bytes(a), spec_atom_bytes(b), 0);
    if spec_bytes_cmp(spec_atom_bytes(a), spec_atom_bytes(b)) == 0int {
        lemma_atom_bytes_injective(a, b);
    }
}

/// Proves that canonicalizing a strictly sorted, deduplicated conjunction is order-invariant
/// for any swapped pair `(c1, c2)` vs `(c2, c1)` (used for `Port` vs `TcpPort` early-cutoff).
pub proof fn lemma_canonical_pair_commutes(c1: CoreCanonClause, c2: CoreCanonClause)
    ensures
        (spec_bytes_cmp(spec_clause_bytes(c1), spec_clause_bytes(c2)) < 0int
            ==> spec_bytes_cmp(spec_clause_bytes(c2), spec_clause_bytes(c1)) > 0int),
        (spec_bytes_cmp(spec_clause_bytes(c1), spec_clause_bytes(c2)) > 0int
            ==> spec_bytes_cmp(spec_clause_bytes(c2), spec_clause_bytes(c1)) < 0int),
        (spec_bytes_cmp(spec_clause_bytes(c1), spec_clause_bytes(c2)) == 0int
            ==> spec_clause_bytes(c1) =~= spec_clause_bytes(c2)),
{
    lemma_bytes_cmp_at_antisym(spec_clause_bytes(c1), spec_clause_bytes(c2), 0);
    lemma_bytes_cmp_at_eq_iff(spec_clause_bytes(c1), spec_clause_bytes(c2), 0);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_refine_prim_tag(p),
))]
#[inline]
pub fn refine_prim_canonical_tag(p: CoreRefinePrimType) -> u8 {
    match p {
        CoreRefinePrimType::U8 => 1u8,
        CoreRefinePrimType::U16 => 2u8,
        CoreRefinePrimType::U32 => 3u8,
        CoreRefinePrimType::U64 => 4u8,
        CoreRefinePrimType::I8 => 5u8,
        CoreRefinePrimType::I16 => 6u8,
        CoreRefinePrimType::I32 => 7u8,
        CoreRefinePrimType::I64 => 8u8,
        CoreRefinePrimType::Bool => 9u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_canon_cmp_tag(op),
))]
#[inline]
pub fn canon_cmp_canonical_tag(op: CoreCanonCmpOp) -> u8 {
    match op {
        CoreCanonCmpOp::Eq => 1u8,
        CoreCanonCmpOp::Ne => 2u8,
        CoreCanonCmpOp::Lt => 3u8,
        CoreCanonCmpOp::Le => 4u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 == spec_atom_bytes(a).len(),
        res.1 <= 9,
        forall|k: int| 0 <= k < res.1 as int ==> #[trigger] res.0@[k] == spec_atom_bytes(a)[k],
))]
fn encode_refine_atom_buf(a: CoreRefineAtom) -> ([u8; 9], usize) {
    let mut buf = [0u8; 9];
    match a {
        CoreRefineAtom::DeBruijn(idx) => {
            buf[0] = 0x01u8;
            buf[1] = (idx & 0xffu32) as u8;
            buf[2] = ((idx >> 8u32) & 0xffu32) as u8;
            buf[3] = ((idx >> 16u32) & 0xffu32) as u8;
            buf[4] = ((idx >> 24u32) & 0xffu32) as u8;
            (buf, 5)
        }
        CoreRefineAtom::Imm(v) => {
            buf[0] = 0x02u8;
            buf[1] = (v & 0xffu64) as u8;
            buf[2] = ((v >> 8u64) & 0xffu64) as u8;
            buf[3] = ((v >> 16u64) & 0xffu64) as u8;
            buf[4] = ((v >> 24u64) & 0xffu64) as u8;
            buf[5] = ((v >> 32u64) & 0xffu64) as u8;
            buf[6] = ((v >> 40u64) & 0xffu64) as u8;
            buf[7] = ((v >> 48u64) & 0xffu64) as u8;
            buf[8] = ((v >> 56u64) & 0xffu64) as u8;
            (buf, 9)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 == spec_clause_bytes(c).len(),
        res.1 <= 20,
        forall|k: int| 0 <= k < res.1 as int ==> #[trigger] res.0@[k] == spec_clause_bytes(c)[k],
))]
fn encode_canon_clause_buf(c: CoreCanonClause) -> ([u8; 20], usize) {
    let mut buf = [0u8; 20];
    match c {
        CoreCanonClause::BoolLit(b) => {
            buf[0] = 0x10u8;
            buf[1] = if b { 0x01u8 } else { 0x00u8 };
            #[cfg(verus_keep_ghost)]
            proof! {
                let sc = spec_clause_bytes(c);
                assert(sc.len() == 2);
                assert(buf@[0] == sc[0]);
                assert(buf@[1] == sc[1]);
            }
            (buf, 2)
        }
        CoreCanonClause::Cmp { op, lhs, rhs } => {
            buf[0] = 0x11u8;
            buf[1] = canon_cmp_canonical_tag(op);
            let (lb, ll) = encode_refine_atom_buf(lhs);
            let (rb, rl) = encode_refine_atom_buf(rhs);
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ll == spec_atom_bytes(lhs).len() && ll <= 9,
                    rl == spec_atom_bytes(rhs).len() && rl <= 9,
                    forall|k: int| 0 <= k < ll as int ==> #[trigger] lb@[k] == spec_atom_bytes(lhs)[k],
                    forall|k: int| 0 <= k < rl as int ==> #[trigger] rb@[k] == spec_atom_bytes(rhs)[k],
                    0 <= i <= ll,
                    buf@[0] == 0x11u8,
                    buf@[1] == spec_canon_cmp_tag(op),
                    forall|k: int| 0 <= k < i as int ==> #[trigger] buf@[2 + k] == spec_atom_bytes(lhs)[k],
                decreases ll - i,
            ))]
            while i < ll {
                buf[2 + i] = lb[i];
                i = i + 1;
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ll == spec_atom_bytes(lhs).len() && ll <= 9,
                    rl == spec_atom_bytes(rhs).len() && rl <= 9,
                    forall|k: int| 0 <= k < rl as int ==> #[trigger] rb@[k] == spec_atom_bytes(rhs)[k],
                    0 <= j <= rl,
                    buf@[0] == 0x11u8,
                    buf@[1] == spec_canon_cmp_tag(op),
                    forall|k: int| 0 <= k < ll as int ==> #[trigger] buf@[2 + k] == spec_atom_bytes(lhs)[k],
                    forall|k: int| 0 <= k < j as int ==> #[trigger] buf@[2 + ll as int + k] == spec_atom_bytes(rhs)[k],
                decreases rl - j,
            ))]
            while j < rl {
                buf[2 + ll + j] = rb[j];
                j = j + 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let sc = spec_clause_bytes(c);
                assert forall|k: int| 0 <= k < (2 + ll + rl) as int implies #[trigger] buf@[k] == sc[k] by {
                    if k == 0 {
                        assert(buf@[0] == sc[0]);
                    } else if k == 1 {
                        assert(buf@[1] == sc[1]);
                    } else if k < 2 + ll as int {
                        let m = k - 2;
                        assert(buf@[2 + m] == spec_atom_bytes(lhs)[m]);
                    } else {
                        let m = k - 2 - ll as int;
                        assert(buf@[2 + ll as int + m] == spec_atom_bytes(rhs)[m]);
                    }
                }
            }
            (buf, 2 + ll + rl)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        len_a <= a@.len(),
        len_b <= b@.len(),
    ensures
        res == spec_bytes_cmp(a@.subrange(0, len_a as int), b@.subrange(0, len_b as int)),
))]
fn cmp_byte_prefixes(a: &[u8], len_a: usize, b: &[u8], len_b: usize) -> i8 {
    let min_len = if len_a < len_b { len_a } else { len_b };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len_a <= a@.len(),
            len_b <= b@.len(),
            min_len == (if len_a < len_b { len_a } else { len_b }),
            0 <= i <= min_len,
            spec_bytes_cmp(a@.subrange(0, len_a as int), b@.subrange(0, len_b as int))
                == spec_bytes_cmp_at(a@.subrange(0, len_a as int), b@.subrange(0, len_b as int), i as int),
        decreases min_len - i,
    ))]
    while i < min_len {
        if a[i] < b[i] {
            return -1i8;
        }
        if a[i] > b[i] {
            return 1i8;
        }
        i = i + 1;
    }
    if len_a < len_b {
        -1i8
    } else if len_a > len_b {
        1i8
    } else {
        0i8
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_bytes_cmp(spec_clause_bytes(a), spec_clause_bytes(b)),
))]
fn cmp_canon_clauses(a: CoreCanonClause, b: CoreCanonClause) -> i8 {
    let (ba, la) = encode_canon_clause_buf(a);
    let (bb, lb) = encode_canon_clause_buf(b);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ba@.subrange(0, la as int) =~= spec_clause_bytes(a));
        assert(bb@.subrange(0, lb as int) =~= spec_clause_bytes(b));
    }
    cmp_byte_prefixes(&ba, la, &bb, lb)
}

/// Normalize a single surface refinement clause (`>` -> `<`, `>=` -> `<=`, constant folding,
/// symmetric `==`/`!=` operand ordering by canonical bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_normalize_clause(c),
))]
pub fn normalize_refine_clause(c: CoreRefineSurfaceClause) -> CoreCanonClause {
    match c {
        CoreRefineSurfaceClause::BoolLit(b) => CoreCanonClause::BoolLit(b),
        CoreRefineSurfaceClause::Cmp { op, lhs, rhs } => {
            let (cop, l, r) = match op {
                CoreRefineCmpOp::Eq => (CoreCanonCmpOp::Eq, lhs, rhs),
                CoreRefineCmpOp::Ne => (CoreCanonCmpOp::Ne, lhs, rhs),
                CoreRefineCmpOp::Lt => (CoreCanonCmpOp::Lt, lhs, rhs),
                CoreRefineCmpOp::Le => (CoreCanonCmpOp::Le, lhs, rhs),
                CoreRefineCmpOp::Gt => (CoreCanonCmpOp::Lt, rhs, lhs),
                CoreRefineCmpOp::Ge => (CoreCanonCmpOp::Le, rhs, lhs),
            };
            match (l, r) {
                (CoreRefineAtom::Imm(a), CoreRefineAtom::Imm(b)) => {
                    let folded = match cop {
                        CoreCanonCmpOp::Eq => a == b,
                        CoreCanonCmpOp::Ne => a != b,
                        CoreCanonCmpOp::Lt => a < b,
                        CoreCanonCmpOp::Le => a <= b,
                    };
                    CoreCanonClause::BoolLit(folded)
                }
                _ => {
                    let is_sym = match cop {
                        CoreCanonCmpOp::Eq | CoreCanonCmpOp::Ne => true,
                        CoreCanonCmpOp::Lt | CoreCanonCmpOp::Le => false,
                    };
                    if is_sym {
                        let (lb, ll) = encode_refine_atom_buf(l);
                        let (rb, rl) = encode_refine_atom_buf(r);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(lb@.subrange(0, ll as int) =~= spec_atom_bytes(l));
                            assert(rb@.subrange(0, rl as int) =~= spec_atom_bytes(r));
                        }
                        if cmp_byte_prefixes(&lb, ll, &rb, rl) > 0i8 {
                            CoreCanonClause::Cmp { op: cop, lhs: r, rhs: l }
                        } else {
                            CoreCanonClause::Cmp { op: cop, lhs: l, rhs: r }
                        }
                    } else {
                        CoreCanonClause::Cmp { op: cop, lhs: l, rhs: r }
                    }
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        len < NSSA_REFINE_MAX_CONJUNCTS,
        forall|a: int, b: int| 0 <= a < b && b < len as int ==>
            spec_bytes_cmp(
                spec_clause_bytes(old(sorted)@[a]),
                spec_clause_bytes(old(sorted)@[b]),
            ) < 0int,
    ensures
        res <= len + 1,
        res <= NSSA_REFINE_MAX_CONJUNCTS,
        forall|a: int, b: int| 0 <= a < b && b < res as int ==>
            spec_bytes_cmp(
                spec_clause_bytes(final(sorted)@[a]),
                spec_clause_bytes(final(sorted)@[b]),
            ) < 0int,
))]
fn insert_sorted_unique_clause(
    sorted: &mut [CoreCanonClause; NSSA_REFINE_MAX_CONJUNCTS],
    len: usize,
    norm: CoreCanonClause,
) -> usize {
    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len < NSSA_REFINE_MAX_CONJUNCTS,
            0 <= pos <= len,
            sorted@ == old(sorted)@,
            forall|a: int, b: int| 0 <= a < b && b < len as int ==>
                spec_bytes_cmp(
                    spec_clause_bytes(sorted@[a]),
                    spec_clause_bytes(sorted@[b]),
                ) < 0int,
            forall|k: int| 0 <= k < pos as int ==>
                spec_bytes_cmp(
                    spec_clause_bytes(sorted@[k]),
                    spec_clause_bytes(norm),
                ) < 0int,
        ensures
            pos == len || spec_bytes_cmp(spec_clause_bytes(sorted@[pos as int]), spec_clause_bytes(norm)) > 0int,
        decreases len - pos,
    ))]
    while pos < len {
        let ord = cmp_canon_clauses(sorted[pos], norm);
        if ord == 0i8 {
            return len;
        }
        if ord > 0i8 {
            break;
        }
        pos = pos + 1;
    }

    let mut sh: usize = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len < NSSA_REFINE_MAX_CONJUNCTS,
            0 <= pos <= sh <= len,
            forall|k: int| 0 <= k < sh as int ==> #[trigger] sorted@[k] == old(sorted)@[k],
            forall|k: int| sh as int + 1 <= k && k < len as int + 1 ==> #[trigger] sorted@[k] == old(sorted)@[k - 1],
        decreases sh - pos,
    ))]
    while sh > pos {
        sorted[sh] = sorted[sh - 1];
        sh = sh - 1;
    }
    sorted[pos] = norm;

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int, b: int| 0 <= a < b && b < (len + 1) as int implies
            spec_bytes_cmp(
                spec_clause_bytes(sorted@[a]),
                spec_clause_bytes(sorted@[b]),
            ) < 0int by {
            if b < pos as int {
                assert(sorted@[a] == old(sorted)@[a]);
                assert(sorted@[b] == old(sorted)@[b]);
            } else if b == pos as int {
                assert(sorted@[a] == old(sorted)@[a]);
                assert(sorted@[b] == norm);
            } else if a == pos as int {
                assert(sorted@[a] == norm);
                assert(sorted@[b] == old(sorted)@[b - 1]);
                lemma_bytes_cmp_at_antisym(
                    spec_clause_bytes(old(sorted)@[pos as int]),
                    spec_clause_bytes(norm),
                    0,
                );
                if b - 1 > pos as int {
                    assert(0 <= pos as int && (pos as int) < b - 1 && b - 1 < len as int);
                    assert(spec_bytes_cmp(
                        spec_clause_bytes(old(sorted)@[pos as int]),
                        spec_clause_bytes(old(sorted)@[b - 1]),
                    ) < 0int);
                    lemma_bytes_cmp_at_strict_trans(
                        spec_clause_bytes(norm),
                        spec_clause_bytes(old(sorted)@[pos as int]),
                        spec_clause_bytes(old(sorted)@[b - 1]),
                        0,
                    );
                }
            } else if a > pos as int {
                assert(sorted@[a] == old(sorted)@[a - 1]);
                assert(sorted@[b] == old(sorted)@[b - 1]);
            } else {
                // a < pos < b
                assert(sorted@[a] == old(sorted)@[a]);
                assert(sorted@[b] == old(sorted)@[b - 1]);
            }
        }
    }
    len + 1
}

/// Normalize, simplify (`true` identity / `false` annihilator), sort strictly in canonical
/// byte order, and deduplicate a slice of surface refinement conjuncts.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(conj) => {
                conj.len <= NSSA_REFINE_MAX_CONJUNCTS
                    && (conj.is_false ==> conj.len == 0)
                    && (forall|a: int, b: int| 0 <= a < b && b < conj.len as int ==>
                        spec_bytes_cmp(
                            spec_clause_bytes(conj.clauses@[a]),
                            spec_clause_bytes(conj.clauses@[b]),
                        ) < 0int)
            },
            Err(NssaRefineCanonError::TooManyConjuncts) => clauses@.len() > NSSA_REFINE_MAX_CONJUNCTS,
            Err(_) => false,
        }
))]
pub fn canonicalize_refine_conjuncts(
    clauses: &[CoreRefineSurfaceClause],
) -> Result<CoreCanonConjunction, NssaRefineCanonError> {
    if clauses.len() > NSSA_REFINE_MAX_CONJUNCTS {
        return Err(NssaRefineCanonError::TooManyConjuncts);
    }
    let mut sorted = [CoreCanonClause::BoolLit(true); NSSA_REFINE_MAX_CONJUNCTS];
    let mut len: usize = 0;

    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            clauses@.len() <= NSSA_REFINE_MAX_CONJUNCTS,
            0 <= idx <= clauses@.len(),
            0 <= len <= idx,
            forall|a: int, b: int| 0 <= a < b && b < len as int ==>
                spec_bytes_cmp(
                    spec_clause_bytes(sorted@[a]),
                    spec_clause_bytes(sorted@[b]),
                ) < 0int,
        decreases clauses@.len() - idx,
    ))]
    while idx < clauses.len() {
        let norm = normalize_refine_clause(clauses[idx]);
        match norm {
            CoreCanonClause::BoolLit(true) => {}
            CoreCanonClause::BoolLit(false) => {
                return Ok(CoreCanonConjunction {
                    clauses: [CoreCanonClause::BoolLit(false); NSSA_REFINE_MAX_CONJUNCTS],
                    len: 0,
                    is_false: true,
                });
            }
            CoreCanonClause::Cmp { op: _, lhs: _, rhs: _ } => {
                len = insert_sorted_unique_clause(&mut sorted, len, norm);
            }
        }
        idx = idx + 1;
    }

    Ok(CoreCanonConjunction {
        clauses: sorted,
        len,
        is_false: false,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        len <= buf@.len(),
))]
fn hash_buf_prefix(h: &mut Blake3HasherNoStd, buf: &[u8; 20], len: usize) {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len <= buf@.len(),
            0 <= k <= len,
        decreases len - k,
    ))]
    while k < len {
        let single = [buf[k]];
        h.update(&single);
        k = k + 1;
    }
}

/// Compute canonical `refine_type_id = BLAKE3("noble-refine-type/v1" || 0x00 || canon_bytes)`
/// in pure Verus-verified `#![no_std]` (bit-exact with `noble-ssa-ast::compute_refine_type_id`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_refine_type_id_nostd(
    base_prim: CoreRefinePrimType,
    clauses: &[CoreRefineSurfaceClause],
) -> Result<[u8; 32], NssaRefineCanonError> {
    let conj = canonicalize_refine_conjuncts(clauses)?;
    let mut h = Blake3HasherNoStd::new();
    h.update(&NSSA_REFINE_TYPE_ID_DOMAIN);
    let nul = [0u8; 1];
    h.update(&nul);
    let hdr = [NSSA_REFINE_CANON_VERSION, refine_prim_canonical_tag(base_prim)];
    h.update(&hdr);

    if conj.is_false {
        let fb = [0x10u8, 0x00u8];
        h.update(&fb);
    } else if conj.len == 0 {
        let tb = [0x10u8, 0x01u8];
        h.update(&tb);
    } else if conj.len == 1 {
        let (buf, blen) = encode_canon_clause_buf(conj.clauses[0]);
        hash_buf_prefix(&mut h, &buf, blen);
    } else {
        let and_tag = [0x13u8];
        h.update(&and_tag);
        let cnt_le = u32_to_le4(conj.len as u32);
        h.update(&cnt_le);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                conj.len <= NSSA_REFINE_MAX_CONJUNCTS,
                0 <= i <= conj.len,
            decreases conj.len - i,
        ))]
        while i < conj.len {
            let (buf, blen) = encode_canon_clause_buf(conj.clauses[i]);
            hash_buf_prefix(&mut h, &buf, blen);
            i = i + 1;
        }
    }
    Ok(h.finalize())
}

/// Fold `spec_digest`, canonical parameter `refine_type_id`s, and canonical return
/// `refine_type_id` into Layer-2 `contract_id = BLAKE3("noble-contract/v1" || 0x00 || ...)`
/// (bit-exact with `RefinementTypeEnv::compute_signature_contract_id`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn fold_refine_type_ids_into_contract_id_nostd(
    spec_digest: &[u8; 32],
    param_refine_ids: &[[u8; 32]],
    ret_refine_id: &[u8; 32],
) -> Result<[u8; 32], NssaRefineCanonError> {
    if param_refine_ids.len() > u32::MAX as usize {
        return Err(NssaRefineCanonError::TooManyParams);
    }
    let mut h = Blake3HasherNoStd::new();
    h.update(&NSSA_REFINE_CONTRACT_ID_DOMAIN);
    let nul = [0u8; 1];
    h.update(&nul);
    h.update(spec_digest);
    let plen_le = u32_to_le4(param_refine_ids.len() as u32);
    h.update(&plen_le);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= param_refine_ids@.len(),
        decreases param_refine_ids@.len() - i,
    ))]
    while i < param_refine_ids.len() {
        h.update(&param_refine_ids[i]);
        i = i + 1;
    }
    h.update(ret_refine_id);
    Ok(h.finalize())
}

/// Evaluate floating `.npkg` early cutoff (`ReuseSignedNpkgEarlyCutoff` / `SKIP_ALL_CALLERS`)
/// for a candidate function whose refinement contract was folded into `contract_id`.
/// Alias renames and reordered conjuncts preserve `contract_id` bit-exact, hitting early cutoff!
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn evaluate_refine_contract_early_cutoff(
    prior_text_bytes: &[u8],
    prior_contract_id: [u8; 32],
    prior_signed_npkg_digest: [u8; 32],
    prior_proof_attestation_digest: [u8; 32],
    candidate_text_bytes: &[u8],
    candidate_contract_id: [u8; 32],
    candidate_proof_attestation_digest: [u8; 32],
) -> Result<FloatingNpkgEarlyCutoff, TextEarlyCutoffError> {
    let prior = TextManifestDigestV1::from_text_and_manifest_digest(
        prior_text_bytes,
        prior_contract_id,
    )?;
    let candidate = TextManifestDigestV1::from_text_and_manifest_digest(
        candidate_text_bytes,
        candidate_contract_id,
    )?;
    evaluate_floating_npkg_cutoff(
        &prior,
        prior_signed_npkg_digest,
        prior_proof_attestation_digest,
        &candidate,
        candidate_proof_attestation_digest,
    )
}
