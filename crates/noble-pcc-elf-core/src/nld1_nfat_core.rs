//! Verus-verified `#![no_std]` `NLD1` Binary Merkle-Delta & `NFAT` Multi-ISA
//! Directory Framing Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{read_u16_le, read_u32_le, read_u64_le};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{spec_u16_le, spec_u32_le, spec_u64_le};

/// Exact 4-byte `NLD1` magic (`b"NLD1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_MAGIC: [u8; 4] = [0x4e, 0x4c, 0x44, 0x31];
/// Supported `NLD1` wire version (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_VERSION: u16 = 1;
/// Byte length of the BLAKE3-covered `NLD1` header prefix `[0..64)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_HEADER_PREFIX_BYTES: usize = 64;
/// Byte length of the embedded `delta_payload_blake3` digest `[64..96)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_DIGEST_BYTES: usize = 32;
/// Exact fixed byte length of the `NLD1` header (`96` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_HEADER_BYTES: usize = 96;
/// Hard upper bound on total `NLD1` wire buffer length (16 MiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_WIRE_BYTES: usize = 16 * 1024 * 1024;
/// Hard upper bound on `NLD1` base checkpoint declaration count (`500_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_BASE_DECLS: u32 = 500_000;
/// Hard upper bound on `NLD1` declaration count (`50_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_DECLS: u32 = 50_000;
/// Hard upper bound on `NLD1` interned string table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_STRINGS: u32 = 250_000;
/// Hard upper bound on `NLD1` interned name table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_NAMES: u32 = 250_000;
/// Hard upper bound on `NLD1` universe level table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_LEVELS: u32 = 250_000;
/// Hard upper bound on `NLD1` expression table entries (`500_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NLD1_EXPRS: u32 = 500_000;

/// Exact 8-byte `NFAT` multi-ISA directory magic (`b"NFAT\x01\x00\x00\x00"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_MAGIC: [u8; 8] = [0x4e, 0x46, 0x41, 0x54, 0x01, 0x00, 0x00, 0x00];
/// Exact byte length of the `NFAT` directory header (`16` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_HEADER_BYTES: usize = 16;
/// Exact byte length of each `NFAT` slice directory record (`64` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_RECORD_BYTES: usize = 64;
/// Hard upper bound on `NFAT` slice count (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NFAT_SLICES: u32 = 16;
/// Minimum 8-byte slice offset alignment supported by `noble-pack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_SLICE_ALIGN_8: u64 = 8;
/// Canonical strict 16-byte slice offset alignment.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_SLICE_ALIGN_16: u64 = 16;
/// Maximum alignment zero-padding gap under strict 16-byte alignment (`15` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_MAX_ALIGN16_GAP: u64 = 15;

/// Fail-closed error codes returned by `NLD1` framing geometry validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nld1CoreError {
    WireTooLarge,
    TruncatedHeader,
    BadMagic,
    UnsupportedVersion,
    NonZeroFlags,
    DeclCountExceedsMax,
    StringTableExceedsMax,
    NameTableExceedsMax,
    LevelTableExceedsMax,
    ExprTableExceedsMax,
    SectionOverflow,
    SectionOutOfBounds,
    SectionNotContiguous,
    LengthNotExhausted,
    TruncatedPayload,
    TrailingBytes,
}

/// Validated `NLD1` fixed 96-byte header envelope and payload partition.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNld1HeaderEnvelope {
    pub version: u16,
    pub flags: u16,
    pub base_decl_count: u32,
    pub delta_decl_count: u32,
    pub string_table_len: u32,
    pub name_table_len: u32,
    pub level_table_len: u32,
    pub expr_table_len: u32,
    pub payload_off: usize,
    pub payload_len: usize,
    pub total_len: usize,
}

/// Validated contiguous `NLD1` section layout across header, base-pin, decl-table,
/// and proof-payload sections with exact total-length exhaustion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNld1SectionLayout {
    pub header_end: u64,
    pub base_pin_end: u64,
    pub decl_table_end: u64,
    pub proof_payload_end: u64,
    pub decl_count: u32,
}

/// Fail-closed error codes returned by `NFAT` multi-ISA directory geometry validators.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NfatCoreError {
    TruncatedHeader,
    BadMagic,
    NonZeroReserved,
    ZeroSlices,
    SliceCountExceedsMax,
    DirectoryExceedsPayload,
    RecordOutOfBounds,
    InvalidAlignment,
    EmptySlice,
    SliceOverflow,
    SliceExceedsPayload,
    SliceOverlapsDirectory,
    SliceMisaligned,
    SliceOrderOrOverlap,
    DuplicateIsaWireId,
    PaddingGapExceedsMax,
    NonZeroPaddingByte,
}

/// Validated `NFAT` 16-byte directory header and directory byte extent.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNfatHeader {
    pub slice_count: u32,
    pub dir_end: usize,
    pub payload_len: usize,
}

/// Decoded `NFAT` directory slice geometry entry (wire ID + offset + length).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NfatSliceEntry {
    pub isa_wire_id: u32,
    pub offset: u64,
    pub len: u64,
}

/// Validated `NFAT` slice directory summary with exact byte accounting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNfatSliceTable {
    pub slice_count: usize,
    pub dir_end: u64,
    pub last_slice_end: u64,
    pub total_slice_bytes: u64,
    pub total_gap_bytes: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Half-open mathematical byte span membership `lo <= addr < hi`.
pub open spec fn spec_in_span(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Effective `NLD1` wire-size cap `min(max_wire_bytes, MAX_NLD1_WIRE_BYTES)`.
pub open spec fn spec_nld1_effective_cap(max_wire_bytes: usize) -> int {
    if max_wire_bytes <= MAX_NLD1_WIRE_BYTES {
        max_wire_bytes as int
    } else {
        MAX_NLD1_WIRE_BYTES as int
    }
}

/// Exact 4-byte `NLD1` magic predicate on `bytes[0..4]`.
pub open spec fn spec_nld1_magic_matches(bytes: Seq<u8>) -> bool {
    bytes.len() >= 4
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x4cu8
        && bytes[2] == 0x44u8
        && bytes[3] == 0x31u8
}

/// Exact validity predicate for an `NLD1` 96-byte header envelope.
pub open spec fn spec_nld1_header_envelope_valid(bytes: Seq<u8>, max_wire_bytes: usize) -> bool {
    bytes.len() <= spec_nld1_effective_cap(max_wire_bytes)
        && bytes.len() >= NLD1_HEADER_BYTES as int
        && spec_nld1_magic_matches(bytes)
        && spec_u16_le(bytes, 4) == NLD1_VERSION as int
        && spec_u16_le(bytes, 6) == 0
}

/// Exact base declaration count bound predicate for `NLD1` headers.
pub open spec fn spec_nld1_base_decl_count_valid(
    base_decl_count: u32,
    delta_decl_count: u32,
) -> bool {
    base_decl_count <= MAX_NLD1_BASE_DECLS
        && delta_decl_count <= MAX_NLD1_DECLS
        && (base_decl_count as int) + (delta_decl_count as int)
            <= (MAX_NLD1_BASE_DECLS as int) + (MAX_NLD1_DECLS as int)
}

/// Exact table-count cap predicate for `NLD1` headers.
pub open spec fn spec_nld1_table_bounds_valid(
    delta_decl_count: u32,
    string_table_len: u32,
    name_table_len: u32,
    level_table_len: u32,
    expr_table_len: u32,
) -> bool {
    delta_decl_count <= MAX_NLD1_DECLS
        && string_table_len <= MAX_NLD1_STRINGS
        && name_table_len <= MAX_NLD1_NAMES
        && level_table_len <= MAX_NLD1_LEVELS
        && expr_table_len <= MAX_NLD1_EXPRS
}

/// Exact contiguous non-overlapping section layout predicate for `NLD1`:
/// - header `[0, 96)`
/// - base-pin `[base_pin_off, base_pin_off + base_pin_len)` contiguous with header
/// - decl-table `[decl_table_off, decl_table_off + decl_table_len)` contiguous with base-pin
/// - proof-payload `[proof_payload_off, proof_payload_off + proof_payload_len)` contiguous with decl-table
/// - exact byte-length exhaustion (`proof_payload_end == total_len`)
/// - bounded declaration count (`decl_count <= MAX_NLD1_DECLS`)
pub open spec fn spec_nld1_section_layout_valid(
    total_len: u64,
    base_pin_off: u64,
    base_pin_len: u64,
    decl_table_off: u64,
    decl_table_len: u64,
    proof_payload_off: u64,
    proof_payload_len: u64,
    decl_count: u32,
) -> bool {
    let hdr_end: int = NLD1_HEADER_BYTES as int;
    let bp_end: int = (base_pin_off as int) + (base_pin_len as int);
    let dt_end: int = (decl_table_off as int) + (decl_table_len as int);
    let pp_end: int = (proof_payload_off as int) + (proof_payload_len as int);
    decl_count <= MAX_NLD1_DECLS
        && total_len as int >= hdr_end
        && base_pin_off as int == hdr_end
        && bp_end <= u64::MAX as int
        && bp_end <= total_len as int
        && decl_table_off as int == bp_end
        && dt_end <= u64::MAX as int
        && dt_end <= total_len as int
        && proof_payload_off as int == dt_end
        && pp_end <= u64::MAX as int
        && pp_end == total_len as int
}

/// Monotonic non-overlapping contiguous section endpoints from `start` exhausting `total_len`.
pub open spec fn spec_nld1_contiguous_ends_valid(
    start: int,
    total_len: int,
    ends: Seq<usize>,
) -> bool {
    0 <= start <= total_len
        && ends.len() > 0
        && start <= ends[0] as int
        && (forall|i: int, j: int|
            0 <= i && j == i + 1 && j < ends.len() ==> (
                (#[trigger] ends[i]) as int <= (#[trigger] ends[j]) as int
            ))
        && ends.last() as int == total_len
}

/// Left endpoint of section `idx` in a contiguous section partition starting at `start`.
pub open spec fn spec_section_start(start: int, ends: Seq<usize>, idx: int) -> int {
    if idx == 0 {
        start
    } else {
        ends[idx - 1] as int
    }
}

/// Exact 8-byte `NFAT` magic predicate (`b"NFAT\x01\x00\x00\x00"`).
pub open spec fn spec_nfat_magic_matches(bytes: Seq<u8>) -> bool {
    bytes.len() >= 8
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x46u8
        && bytes[2] == 0x41u8
        && bytes[3] == 0x54u8
        && bytes[4] == 0x01u8
        && bytes[5] == 0x00u8
        && bytes[6] == 0x00u8
        && bytes[7] == 0x00u8
}

/// Exact byte end of an `NFAT` directory with `slice_count` records: `16 + slice_count * 64`.
pub open spec fn spec_nfat_dir_end(slice_count: int) -> int {
    (NFAT_HEADER_BYTES as int) + slice_count * (NFAT_RECORD_BYTES as int)
}

/// Exact validity predicate for an `NFAT` directory header.
pub open spec fn spec_nfat_header_valid(bytes: Seq<u8>) -> bool {
    bytes.len() >= NFAT_HEADER_BYTES as int
        && spec_nfat_magic_matches(bytes)
        && spec_u32_le(bytes, 12) == 0
        && 1 <= spec_u32_le(bytes, 8)
        && spec_u32_le(bytes, 8) <= MAX_NFAT_SLICES as int
        && spec_nfat_dir_end(spec_u32_le(bytes, 8)) <= bytes.len()
}

/// Exact validity predicate for a single `NFAT` slice directory record entry.
pub open spec fn spec_nfat_entry_valid(
    e: NfatSliceEntry,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
) -> bool {
    required_align > 0u64
        && e.len > 0u64
        && e.offset >= dir_end
        && (e.offset as int) % (required_align as int) == 0
        && (e.offset as int) + (e.len as int) <= u64::MAX as int
        && (e.offset as int) + (e.len as int) <= payload_len as int
}

/// Adjacent strictly increasing non-overlapping slice ordering (`end[i] <= offset[i+1]`).
pub open spec fn spec_nfat_slices_strictly_increasing(entries: Seq<NfatSliceEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i && j == i + 1 && j < entries.len() ==> (
            ((#[trigger] entries[i]).offset as int) + (entries[i].len as int)
                <= (#[trigger] entries[j]).offset as int
        )
}

/// Pairwise disjointness across ALL distinct slice pairs `i < j`.
pub open spec fn spec_nfat_slices_pairwise_disjoint(entries: Seq<NfatSliceEntry>) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> (
            (entries[i].offset as int) + (entries[i].len as int) <= entries[j].offset as int
        )
}

/// Pairwise uniqueness of ISA wire IDs across all slices.
pub open spec fn spec_nfat_isa_ids_unique(entries: Seq<NfatSliceEntry>) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> entries[i].isa_wire_id != entries[j].isa_wire_id
}

/// Bounded zero-padding gap predicate across leading, inter-slice, and trailing gaps.
pub open spec fn spec_nfat_gaps_bounded(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    max_gap: u64,
) -> bool {
    entries.len() > 0
        && (entries[0].offset as int) - (dir_end as int) <= max_gap as int
        && (forall|i: int, j: int|
            0 <= i && j == i + 1 && j < entries.len() ==> (
                ((#[trigger] entries[j]).offset as int)
                    - (((#[trigger] entries[i]).offset as int) + (entries[i].len as int))
                    <= max_gap as int
            ))
        && (payload_len as int)
            - ((entries.last().offset as int) + (entries.last().len as int))
            <= max_gap as int
}

/// Exact total slice-table validity predicate for an `NFAT` multi-ISA directory.
pub open spec fn spec_nfat_slice_table_valid(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
    max_gap: u64,
) -> bool {
    required_align > 0u64
        && 1 <= entries.len()
        && entries.len() <= MAX_NFAT_SLICES as int
        && dir_end <= payload_len
        && (forall|i: int|
            0 <= i < entries.len() ==> spec_nfat_entry_valid(
                #[trigger] entries[i],
                dir_end,
                payload_len,
                required_align,
            ))
        && spec_nfat_slices_strictly_increasing(entries)
        && spec_nfat_isa_ids_unique(entries)
        && spec_nfat_gaps_bounded(entries, dir_end, payload_len, max_gap)
}

/// Sum of slice byte lengths across `entries`.
pub open spec fn spec_sum_nfat_slice_lens(entries: Seq<NfatSliceEntry>) -> int
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        spec_sum_nfat_slice_lens(entries.drop_last()) + (entries.last().len as int)
    }
}

/// Whether byte offset `addr` belongs to some slice interval in `entries`.
pub open spec fn spec_byte_in_any_nfat_slice(addr: int, entries: Seq<NfatSliceEntry>) -> bool {
    exists|i: int|
        0 <= i < entries.len()
            && spec_in_span(
                addr,
                (#[trigger] entries[i]).offset as int,
                (entries[i].offset as int) + (entries[i].len as int),
            )
}

/// Every byte in `[dir_end, payload.len())` outside all slices equals `0u8`.
pub open spec fn spec_nfat_padding_all_zero(
    payload: Seq<u8>,
    dir_end: int,
    entries: Seq<NfatSliceEntry>,
) -> bool {
    forall|addr: int|
        dir_end <= addr < payload.len() && !spec_byte_in_any_nfat_slice(addr, entries)
            ==> payload[addr] == 0u8
}

/// Proof lemma: the `NLD1` header prefix `[0, 64)`, digest `[64, 96)`, and
/// payload `[96, total_len)` are pairwise disjoint and partition `[0, total_len)`.
pub proof fn lemma_nld1_envelope_partition_disjoint(total_len: int)
    requires
        total_len >= NLD1_HEADER_BYTES as int,
    ensures
        forall|addr: int|
            spec_in_span(addr, 0, total_len) <==> (
                spec_in_span(addr, 0, NLD1_HEADER_PREFIX_BYTES as int)
                    || spec_in_span(
                        addr,
                        NLD1_HEADER_PREFIX_BYTES as int,
                        NLD1_HEADER_BYTES as int,
                    )
                    || spec_in_span(addr, NLD1_HEADER_BYTES as int, total_len)
            ),
        forall|addr: int|
            !(spec_in_span(addr, 0, NLD1_HEADER_PREFIX_BYTES as int)
                && spec_in_span(
                    addr,
                    NLD1_HEADER_PREFIX_BYTES as int,
                    NLD1_HEADER_BYTES as int,
                ))
                && !(spec_in_span(addr, 0, NLD1_HEADER_PREFIX_BYTES as int)
                    && spec_in_span(addr, NLD1_HEADER_BYTES as int, total_len))
                && !(spec_in_span(
                    addr,
                    NLD1_HEADER_PREFIX_BYTES as int,
                    NLD1_HEADER_BYTES as int,
                ) && spec_in_span(addr, NLD1_HEADER_BYTES as int, total_len)),
{
}

/// Proof lemma: a valid `NLD1` section layout partitions `[0, total_len)` into
/// four pairwise-disjoint, contained, exhaustive regions: header, base-pin,
/// decl-table, and proof-payload.
pub proof fn lemma_nld1_section_layout_disjoint_and_exhaustive(
    total_len: u64,
    base_pin_off: u64,
    base_pin_len: u64,
    decl_table_off: u64,
    decl_table_len: u64,
    proof_payload_off: u64,
    proof_payload_len: u64,
    decl_count: u32,
)
    requires
        spec_nld1_section_layout_valid(
            total_len,
            base_pin_off,
            base_pin_len,
            decl_table_off,
            decl_table_len,
            proof_payload_off,
            proof_payload_len,
            decl_count,
        ),
    ensures
        forall|addr: int|
            spec_in_span(addr, 0, total_len as int) <==> (
                spec_in_span(addr, 0, NLD1_HEADER_BYTES as int)
                    || spec_in_span(
                        addr,
                        base_pin_off as int,
                        (base_pin_off as int) + (base_pin_len as int),
                    )
                    || spec_in_span(
                        addr,
                        decl_table_off as int,
                        (decl_table_off as int) + (decl_table_len as int),
                    )
                    || spec_in_span(
                        addr,
                        proof_payload_off as int,
                        (proof_payload_off as int) + (proof_payload_len as int),
                    )
            ),
        forall|addr: int|
            !(spec_in_span(addr, 0, NLD1_HEADER_BYTES as int)
                && spec_in_span(
                    addr,
                    base_pin_off as int,
                    (base_pin_off as int) + (base_pin_len as int),
                ))
                && !(spec_in_span(
                    addr,
                    base_pin_off as int,
                    (base_pin_off as int) + (base_pin_len as int),
                ) && spec_in_span(
                    addr,
                    decl_table_off as int,
                    (decl_table_off as int) + (decl_table_len as int),
                ))
                && !(spec_in_span(
                    addr,
                    decl_table_off as int,
                    (decl_table_off as int) + (decl_table_len as int),
                ) && spec_in_span(
                    addr,
                    proof_payload_off as int,
                    (proof_payload_off as int) + (proof_payload_len as int),
                ))
                && !(spec_in_span(addr, 0, NLD1_HEADER_BYTES as int)
                    && spec_in_span(
                        addr,
                        decl_table_off as int,
                        (decl_table_off as int) + (decl_table_len as int),
                    ))
                && !(spec_in_span(addr, 0, NLD1_HEADER_BYTES as int)
                    && spec_in_span(
                        addr,
                        proof_payload_off as int,
                        (proof_payload_off as int) + (proof_payload_len as int),
                    ))
                && !(spec_in_span(
                    addr,
                    base_pin_off as int,
                    (base_pin_off as int) + (base_pin_len as int),
                ) && spec_in_span(
                    addr,
                    proof_payload_off as int,
                    (proof_payload_off as int) + (proof_payload_len as int),
                )),
{
}

/// Inductive lemma: adjacent monotonicity in `ends` implies `ends[i] <= ends[j]` for all `i <= j`.
pub proof fn lemma_nld1_contiguous_ends_monotone_pair(
    start: int,
    total_len: int,
    ends: Seq<usize>,
    i: int,
    j: int,
)
    requires
        spec_nld1_contiguous_ends_valid(start, total_len, ends),
        0 <= i <= j < ends.len(),
    ensures
        ends[i] as int <= ends[j] as int,
    decreases j - i,
{
    if i < j {
        lemma_nld1_contiguous_ends_monotone_pair(start, total_len, ends, i, j - 1);
        assert(ends[j - 1] as int <= ends[j] as int);
    }
}

/// Proof lemma: valid contiguous section endpoints induce pairwise-disjoint
/// half-open intervals `[spec_section_start(i), ends[i])` all contained in `[start, total_len)`.
pub proof fn lemma_nld1_contiguous_sections_pairwise_disjoint(
    start: int,
    total_len: int,
    ends: Seq<usize>,
)
    requires
        spec_nld1_contiguous_ends_valid(start, total_len, ends),
    ensures
        forall|i: int|
            0 <= i < ends.len() ==> (
                start <= spec_section_start(start, ends, i)
                    && spec_section_start(start, ends, i) <= (#[trigger] ends[i]) as int
                    && (ends[i] as int) <= total_len
            ),
        forall|i: int, j: int|
            #![trigger ends[i], spec_section_start(start, ends, j)]
            0 <= i < j < ends.len() ==> (
                (ends[i] as int) <= spec_section_start(start, ends, j)
            ),
{
    assert forall|i: int| 0 <= i < ends.len() implies (
        start <= spec_section_start(start, ends, i)
            && spec_section_start(start, ends, i) <= (#[trigger] ends[i]) as int
            && (ends[i] as int) <= total_len
    ) by {
        lemma_nld1_contiguous_ends_monotone_pair(start, total_len, ends, i, ends.len() - 1);
        if i == 0 {
            assert(start <= ends[0] as int);
        } else {
            lemma_nld1_contiguous_ends_monotone_pair(start, total_len, ends, 0, i - 1);
            assert(ends[i - 1] as int <= ends[i] as int);
        }
    };
    assert forall|i: int, j: int| 0 <= i < j < ends.len() implies (
        (#[trigger] ends[i]) as int <= #[trigger] spec_section_start(start, ends, j)
    ) by {
        lemma_nld1_contiguous_ends_monotone_pair(start, total_len, ends, i, j - 1);
    };
}

/// Proof lemma: the `NFAT` directory end `16 + slice_count * 64` is always both
/// 16-byte aligned and 8-byte aligned.
pub proof fn lemma_nfat_dir_end_aligned16(slice_count: int)
    requires
        0 <= slice_count <= MAX_NFAT_SLICES as int,
    ensures
        spec_nfat_dir_end(slice_count) % (NFAT_SLICE_ALIGN_16 as int) == 0,
        spec_nfat_dir_end(slice_count) % (NFAT_SLICE_ALIGN_8 as int) == 0,
        spec_nfat_dir_end(slice_count) <= 1040,
{
    let d = spec_nfat_dir_end(slice_count);
    assert(d == 16 * (1 + 4 * slice_count));
    assert(d == 8 * (2 + 8 * slice_count));
}

/// Inductive lemma: adjacent `offset + len <= next.offset` with positive slice lengths
/// implies `entries[i].offset + entries[i].len <= entries[j].offset` for all `i < j`.
pub proof fn lemma_nfat_increasing_pair_disjoint(
    entries: Seq<NfatSliceEntry>,
    i: int,
    j: int,
)
    requires
        forall|k: int| 0 <= k < entries.len() ==> (#[trigger] entries[k]).len > 0u64,
        spec_nfat_slices_strictly_increasing(entries),
        0 <= i < j < entries.len(),
    ensures
        (entries[i].offset as int) + (entries[i].len as int) <= entries[j].offset as int,
    decreases j - i,
{
    if j == i + 1 {
        assert((entries[i].offset as int) + (entries[i].len as int) <= entries[i + 1].offset as int);
    } else {
        lemma_nfat_increasing_pair_disjoint(entries, i, j - 1);
        assert(entries[j - 1].len > 0u64);
        assert((entries[j - 1].offset as int) + (entries[j - 1].len as int) <= entries[j].offset as int);
    }
}

/// Proof lemma: a valid `NFAT` slice table guarantees pairwise disjointness between
/// all distinct slices AND disjointness of every slice from the directory `[0, dir_end)`.
pub proof fn lemma_nfat_slices_pairwise_disjoint(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
    max_gap: u64,
)
    requires
        spec_nfat_slice_table_valid(entries, dir_end, payload_len, required_align, max_gap),
    ensures
        spec_nfat_slices_pairwise_disjoint(entries),
        forall|addr: int, i: int, j: int|
            0 <= i < entries.len() && 0 <= j < entries.len() && i != j ==> !(
                #[trigger] spec_in_span(
                    addr,
                    entries[i].offset as int,
                    (entries[i].offset as int) + (entries[i].len as int),
                )
                    && #[trigger] spec_in_span(
                        addr,
                        entries[j].offset as int,
                        (entries[j].offset as int) + (entries[j].len as int),
                    )
            ),
        forall|addr: int, i: int|
            0 <= i < entries.len() ==> !(
                #[trigger] spec_in_span(addr, 0, dir_end as int)
                    && #[trigger] spec_in_span(
                        addr,
                        entries[i].offset as int,
                        (entries[i].offset as int) + (entries[i].len as int),
                    )
            ),
{
    assert forall|i: int, j: int| 0 <= i < j < entries.len() implies (
        ((#[trigger] entries[i]).offset as int) + (entries[i].len as int)
            <= (#[trigger] entries[j]).offset as int
    ) by {
        lemma_nfat_increasing_pair_disjoint(entries, i, j);
    };
    assert forall|addr: int, i: int, j: int|
        0 <= i < entries.len() && 0 <= j < entries.len() && i != j implies !(
        #[trigger] spec_in_span(
            addr,
            entries[i].offset as int,
            (entries[i].offset as int) + (entries[i].len as int),
        )
            && #[trigger] spec_in_span(
                addr,
                entries[j].offset as int,
                (entries[j].offset as int) + (entries[j].len as int),
            )
    ) by {
        if i < j {
            lemma_nfat_increasing_pair_disjoint(entries, i, j);
        } else {
            lemma_nfat_increasing_pair_disjoint(entries, j, i);
        }
    };
}

/// Proof lemma: the sum of all valid `NFAT` slice byte lengths never exceeds
/// `last_end - dir_end <= payload_len - dir_end` (guaranteed overflow-free in `u64`).
pub proof fn lemma_nfat_slice_sum_bounded(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
)
    requires
        required_align > 0u64,
        dir_end <= payload_len,
        forall|i: int|
            0 <= i < entries.len() ==> spec_nfat_entry_valid(
                #[trigger] entries[i],
                dir_end,
                payload_len,
                required_align,
            ),
        spec_nfat_slices_strictly_increasing(entries),
    ensures
        0 <= spec_sum_nfat_slice_lens(entries),
        entries.len() == 0 ==> spec_sum_nfat_slice_lens(entries) == 0,
        entries.len() > 0 ==> spec_sum_nfat_slice_lens(entries)
            <= (entries.last().offset as int) + (entries.last().len as int) - (dir_end as int),
        spec_sum_nfat_slice_lens(entries) <= (payload_len as int) - (dir_end as int),
    decreases entries.len(),
{
    if entries.len() == 0 {
    } else if entries.len() == 1 {
        let p = entries.drop_last();
        assert(p.len() == 0);
        assert(spec_sum_nfat_slice_lens(p) == 0);
        assert(entries.last() == entries[0]);
        assert(spec_nfat_entry_valid(entries[0], dir_end, payload_len, required_align));
    } else {
        let p = entries.drop_last();
        let last_idx = entries.len() - 1;
        assert forall|i: int| 0 <= i < p.len() implies spec_nfat_entry_valid(
            #[trigger] p[i],
            dir_end,
            payload_len,
            required_align,
        ) by {
            assert(p[i] == entries[i]);
        };
        assert(spec_nfat_slices_strictly_increasing(p)) by {
            assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < p.len() implies (
                ((#[trigger] p[i]).offset as int) + (p[i].len as int) <= (#[trigger] p[j]).offset as int
            ) by {
                assert(p[i] == entries[i]);
                assert(p[j] == entries[j]);
            };
        };
        lemma_nfat_slice_sum_bounded(p, dir_end, payload_len, required_align);
        assert(p.last() == entries[last_idx - 1]);
        assert(entries.last() == entries[last_idx]);
        assert((entries[last_idx - 1].offset as int) + (entries[last_idx - 1].len as int)
            <= entries[last_idx].offset as int);
        assert(spec_nfat_entry_valid(entries[last_idx], dir_end, payload_len, required_align));
    }
}

/// Proof lemma: any byte in `[dir_end, payload_len)` that lies outside all slices
/// lies in the leading gap, an inter-slice gap, or the trailing gap.
pub proof fn lemma_nfat_outside_slices_in_some_gap(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
    max_gap: u64,
    addr: int,
)
    requires
        spec_nfat_slice_table_valid(entries, dir_end, payload_len, required_align, max_gap),
        dir_end as int <= addr < payload_len as int,
        !spec_byte_in_any_nfat_slice(addr, entries),
    ensures
        spec_in_span(addr, dir_end as int, entries[0].offset as int)
            || spec_in_span(
                addr,
                (entries.last().offset as int) + (entries.last().len as int),
                payload_len as int,
            )
            || (exists|k: int|
                0 <= k && k + 1 < entries.len()
                    && spec_in_span(
                        addr,
                        ((#[trigger] entries[k]).offset as int) + (entries[k].len as int),
                        entries[k + 1].offset as int,
                    )),
{
    lemma_nfat_outside_slices_in_prefix_gap(entries, dir_end, payload_len, required_align, max_gap, addr, entries.len() as int);
}

proof fn lemma_nfat_outside_slices_in_prefix_gap(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
    max_gap: u64,
    addr: int,
    n: int,
)
    requires
        spec_nfat_slice_table_valid(entries, dir_end, payload_len, required_align, max_gap),
        1 <= n <= entries.len(),
        dir_end as int <= addr < payload_len as int,
        !spec_byte_in_any_nfat_slice(addr, entries),
    ensures
        addr >= (entries[n - 1].offset as int) + (entries[n - 1].len as int)
            || spec_in_span(addr, dir_end as int, entries[0].offset as int)
            || (exists|k: int|
                0 <= k && k + 1 < n
                    && spec_in_span(
                        addr,
                        ((#[trigger] entries[k]).offset as int) + (entries[k].len as int),
                        entries[k + 1].offset as int,
                    )),
    decreases n,
{
    if n == 1 {
        assert(!spec_in_span(
            addr,
            entries[0].offset as int,
            (entries[0].offset as int) + (entries[0].len as int),
        ));
    } else {
        lemma_nfat_outside_slices_in_prefix_gap(
            entries,
            dir_end,
            payload_len,
            required_align,
            max_gap,
            addr,
            n - 1,
        );
        if addr >= (entries[n - 2].offset as int) + (entries[n - 2].len as int) {
            assert(!spec_in_span(
                addr,
                entries[n - 1].offset as int,
                (entries[n - 1].offset as int) + (entries[n - 1].len as int),
            ));
            if addr < entries[n - 1].offset as int {
                let k = n - 2;
                assert(0 <= k && k + 1 < n);
                assert(spec_in_span(
                    addr,
                    (entries[k].offset as int) + (entries[k].len as int),
                    entries[k + 1].offset as int,
                ));
            }
        }
    }
}

/// Proof lemma: strict 16-byte alignment implies 8-byte alignment for every slice entry.
pub proof fn lemma_nfat_strict16_implies_align8(
    entries: Seq<NfatSliceEntry>,
    dir_end: u64,
    payload_len: u64,
)
    requires
        spec_nfat_slice_table_valid(
            entries,
            dir_end,
            payload_len,
            NFAT_SLICE_ALIGN_16,
            NFAT_MAX_ALIGN16_GAP,
        ),
    ensures
        spec_nfat_slice_table_valid(
            entries,
            dir_end,
            payload_len,
            NFAT_SLICE_ALIGN_8,
            NFAT_MAX_ALIGN16_GAP,
        ),
{
    assert forall|i: int| 0 <= i < entries.len() implies spec_nfat_entry_valid(
        #[trigger] entries[i],
        dir_end,
        payload_len,
        NFAT_SLICE_ALIGN_8,
    ) by {
        assert(spec_nfat_entry_valid(
            entries[i],
            dir_end,
            payload_len,
            NFAT_SLICE_ALIGN_16,
        ));
        let off = entries[i].offset as int;
        assert(off % 16 == 0);
        assert(off == 16 * (off / 16));
        assert(off == 8 * (2 * (off / 16)));
        assert(off % 8 == 0);
    };
}

} // verus!

/// Compute the clamped effective `NLD1` wire-size cap `min(max_wire_bytes, MAX_NLD1_WIRE_BYTES)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res as int == spec_nld1_effective_cap(max_wire_bytes),
            res <= MAX_NLD1_WIRE_BYTES,
            res <= max_wire_bytes,
    )
)]
pub fn nld1_effective_wire_cap(max_wire_bytes: usize) -> usize {
    if max_wire_bytes <= MAX_NLD1_WIRE_BYTES {
        max_wire_bytes
    } else {
        MAX_NLD1_WIRE_BYTES
    }
}

/// Verus-verified `NLD1` 96-byte fixed header envelope parser and partition validator.
///
/// Proves exact wire-size cap, `>= 96` header length, `b"NLD1"` magic, version `1`,
/// zero flags, exact little-endian extraction of all 6 table/declaration counts,
/// and exact non-overlapping partition `[0, 64) ⊔ [64, 96) ⊔ [96, total_len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_header_envelope_valid(bytes@, max_wire_bytes),
            match res {
                Ok(env) => {
                    spec_nld1_header_envelope_valid(bytes@, max_wire_bytes)
                        && env.version == NLD1_VERSION
                        && env.flags == 0u16
                        && env.base_decl_count as int == spec_u32_le(bytes@, 40)
                        && env.delta_decl_count as int == spec_u32_le(bytes@, 44)
                        && env.string_table_len as int == spec_u32_le(bytes@, 48)
                        && env.name_table_len as int == spec_u32_le(bytes@, 52)
                        && env.level_table_len as int == spec_u32_le(bytes@, 56)
                        && env.expr_table_len as int == spec_u32_le(bytes@, 60)
                        && env.payload_off == NLD1_HEADER_BYTES
                        && env.total_len == bytes@.len()
                        && (env.payload_off as int) + (env.payload_len as int) == env.total_len as int
                },
                Err(Nld1CoreError::WireTooLarge) => {
                    bytes@.len() > spec_nld1_effective_cap(max_wire_bytes)
                },
                Err(Nld1CoreError::TruncatedHeader) => {
                    bytes@.len() < NLD1_HEADER_BYTES as int
                },
                Err(Nld1CoreError::BadMagic) => {
                    bytes@.len() >= NLD1_HEADER_BYTES as int && !spec_nld1_magic_matches(bytes@)
                },
                Err(Nld1CoreError::UnsupportedVersion) => {
                    bytes@.len() >= NLD1_HEADER_BYTES as int
                        && spec_u16_le(bytes@, 4) != NLD1_VERSION as int
                },
                Err(Nld1CoreError::NonZeroFlags) => {
                    bytes@.len() >= NLD1_HEADER_BYTES as int && spec_u16_le(bytes@, 6) != 0
                },
                Err(_) => false,
            },
    )
)]
pub fn parse_nld1_header_envelope(
    bytes: &[u8],
    max_wire_bytes: usize,
) -> Result<ValidatedNld1HeaderEnvelope, Nld1CoreError> {
    let cap = nld1_effective_wire_cap(max_wire_bytes);
    if bytes.len() > cap {
        return Err(Nld1CoreError::WireTooLarge);
    }
    if bytes.len() < NLD1_HEADER_BYTES {
        return Err(Nld1CoreError::TruncatedHeader);
    }
    if bytes[0] != 0x4eu8 || bytes[1] != 0x4cu8 || bytes[2] != 0x44u8 || bytes[3] != 0x31u8 {
        return Err(Nld1CoreError::BadMagic);
    }
    let version = match read_u16_le(bytes, 4) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    if version != NLD1_VERSION {
        return Err(Nld1CoreError::UnsupportedVersion);
    }
    let flags = match read_u16_le(bytes, 6) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    if flags != 0u16 {
        return Err(Nld1CoreError::NonZeroFlags);
    }
    let base_decl_count = match read_u32_le(bytes, 40) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let delta_decl_count = match read_u32_le(bytes, 44) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let string_table_len = match read_u32_le(bytes, 48) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let name_table_len = match read_u32_le(bytes, 52) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let level_table_len = match read_u32_le(bytes, 56) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let expr_table_len = match read_u32_le(bytes, 60) {
        Some(v) => v,
        None => return Err(Nld1CoreError::TruncatedHeader),
    };
    let payload_len = bytes.len() - NLD1_HEADER_BYTES;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nld1_envelope_partition_disjoint(bytes@.len() as int);
    }
    Ok(ValidatedNld1HeaderEnvelope {
        version,
        flags,
        base_decl_count,
        delta_decl_count,
        string_table_len,
        name_table_len,
        level_table_len,
        expr_table_len,
        payload_off: NLD1_HEADER_BYTES,
        payload_len,
        total_len: bytes.len(),
    })
}

/// Verus-verified `NLD1` table & declaration count bounds validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_table_bounds_valid(
                envelope.delta_decl_count,
                envelope.string_table_len,
                envelope.name_table_len,
                envelope.level_table_len,
                envelope.expr_table_len,
            ),
            match res {
                Ok(()) => spec_nld1_table_bounds_valid(
                    envelope.delta_decl_count,
                    envelope.string_table_len,
                    envelope.name_table_len,
                    envelope.level_table_len,
                    envelope.expr_table_len,
                ),
                Err(Nld1CoreError::DeclCountExceedsMax) => {
                    envelope.delta_decl_count > MAX_NLD1_DECLS
                },
                Err(Nld1CoreError::StringTableExceedsMax) => {
                    envelope.string_table_len > MAX_NLD1_STRINGS
                },
                Err(Nld1CoreError::NameTableExceedsMax) => {
                    envelope.name_table_len > MAX_NLD1_NAMES
                },
                Err(Nld1CoreError::LevelTableExceedsMax) => {
                    envelope.level_table_len > MAX_NLD1_LEVELS
                },
                Err(Nld1CoreError::ExprTableExceedsMax) => {
                    envelope.expr_table_len > MAX_NLD1_EXPRS
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_nld1_table_bounds(
    envelope: ValidatedNld1HeaderEnvelope,
) -> Result<(), Nld1CoreError> {
    if envelope.delta_decl_count > MAX_NLD1_DECLS {
        return Err(Nld1CoreError::DeclCountExceedsMax);
    }
    if envelope.string_table_len > MAX_NLD1_STRINGS {
        return Err(Nld1CoreError::StringTableExceedsMax);
    }
    if envelope.name_table_len > MAX_NLD1_NAMES {
        return Err(Nld1CoreError::NameTableExceedsMax);
    }
    if envelope.level_table_len > MAX_NLD1_LEVELS {
        return Err(Nld1CoreError::LevelTableExceedsMax);
    }
    if envelope.expr_table_len > MAX_NLD1_EXPRS {
        return Err(Nld1CoreError::ExprTableExceedsMax);
    }
    Ok(())
}

/// Verus-verified `NLD1` base declaration count bound validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_base_decl_count_valid(
                envelope.base_decl_count,
                envelope.delta_decl_count,
            ),
            match res {
                Ok(total_decls) => {
                    spec_nld1_base_decl_count_valid(
                        envelope.base_decl_count,
                        envelope.delta_decl_count,
                    )
                        && total_decls as int
                            == (envelope.base_decl_count as int) + (envelope.delta_decl_count as int)
                },
                Err(Nld1CoreError::DeclCountExceedsMax) => {
                    !spec_nld1_base_decl_count_valid(
                        envelope.base_decl_count,
                        envelope.delta_decl_count,
                    )
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_nld1_base_decl_count(
    envelope: ValidatedNld1HeaderEnvelope,
) -> Result<u32, Nld1CoreError> {
    if envelope.base_decl_count > MAX_NLD1_BASE_DECLS
        || envelope.delta_decl_count > MAX_NLD1_DECLS
    {
        return Err(Nld1CoreError::DeclCountExceedsMax);
    }
    match envelope.base_decl_count.checked_add(envelope.delta_decl_count) {
        Some(total) => Ok(total),
        None => Err(Nld1CoreError::DeclCountExceedsMax),
    }
}

/// Verus-verified `NLD1` combined header envelope + base/delta/table-count cap validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_nld1_header_envelope_valid(bytes@, max_wire_bytes)
                    && spec_nld1_base_decl_count_valid(
                        spec_u32_le(bytes@, 40) as u32,
                        spec_u32_le(bytes@, 44) as u32,
                    )
                    && spec_nld1_table_bounds_valid(
                        spec_u32_le(bytes@, 44) as u32,
                        spec_u32_le(bytes@, 48) as u32,
                        spec_u32_le(bytes@, 52) as u32,
                        spec_u32_le(bytes@, 56) as u32,
                        spec_u32_le(bytes@, 60) as u32,
                    )
            ),
            match res {
                Ok(env) => {
                    spec_nld1_header_envelope_valid(bytes@, max_wire_bytes)
                        && spec_nld1_base_decl_count_valid(
                            env.base_decl_count,
                            env.delta_decl_count,
                        )
                        && spec_nld1_table_bounds_valid(
                            env.delta_decl_count,
                            env.string_table_len,
                            env.name_table_len,
                            env.level_table_len,
                            env.expr_table_len,
                        )
                        && env.payload_off == NLD1_HEADER_BYTES
                        && env.total_len == bytes@.len()
                        && (env.payload_off as int) + (env.payload_len as int) == env.total_len as int
                },
                Err(_) => true,
            },
    )
)]
pub fn parse_and_validate_nld1_header(
    bytes: &[u8],
    max_wire_bytes: usize,
) -> Result<ValidatedNld1HeaderEnvelope, Nld1CoreError> {
    let env = parse_nld1_header_envelope(bytes, max_wire_bytes)?;
    let _ = validate_nld1_base_decl_count(env)?;
    validate_nld1_table_bounds(env)?;
    Ok(env)
}

/// Verus-verified `NLD1` contiguous section layout validator across header, base-pin,
/// decl-table, and proof-payload sections with overflow-free `u64` arithmetic, strict
/// contiguity, exact `end == total_len` exhaustion, and bounded `decl_count <= MAX_NLD1_DECLS`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_section_layout_valid(
                total_len,
                base_pin_off,
                base_pin_len,
                decl_table_off,
                decl_table_len,
                proof_payload_off,
                proof_payload_len,
                decl_count,
            ),
            match res {
                Ok(layout) => {
                    spec_nld1_section_layout_valid(
                        total_len,
                        base_pin_off,
                        base_pin_len,
                        decl_table_off,
                        decl_table_len,
                        proof_payload_off,
                        proof_payload_len,
                        decl_count,
                    )
                        && layout.header_end == NLD1_HEADER_BYTES as u64
                        && layout.base_pin_end as int == (base_pin_off as int) + (base_pin_len as int)
                        && layout.decl_table_end as int == (decl_table_off as int) + (decl_table_len as int)
                        && layout.proof_payload_end == total_len
                        && layout.decl_count == decl_count
                },
                Err(_) => !spec_nld1_section_layout_valid(
                    total_len,
                    base_pin_off,
                    base_pin_len,
                    decl_table_off,
                    decl_table_len,
                    proof_payload_off,
                    proof_payload_len,
                    decl_count,
                ),
            },
    )
)]
pub fn validate_nld1_section_layout(
    total_len: u64,
    base_pin_off: u64,
    base_pin_len: u64,
    decl_table_off: u64,
    decl_table_len: u64,
    proof_payload_off: u64,
    proof_payload_len: u64,
    decl_count: u32,
) -> Result<ValidatedNld1SectionLayout, Nld1CoreError> {
    if decl_count > MAX_NLD1_DECLS {
        return Err(Nld1CoreError::DeclCountExceedsMax);
    }
    let header_end: u64 = NLD1_HEADER_BYTES as u64;
    if total_len < header_end {
        return Err(Nld1CoreError::TruncatedHeader);
    }
    if base_pin_off != header_end {
        return Err(Nld1CoreError::SectionNotContiguous);
    }
    let base_pin_end = match base_pin_off.checked_add(base_pin_len) {
        Some(v) => v,
        None => return Err(Nld1CoreError::SectionOverflow),
    };
    if base_pin_end > total_len {
        return Err(Nld1CoreError::SectionOutOfBounds);
    }
    if decl_table_off != base_pin_end {
        return Err(Nld1CoreError::SectionNotContiguous);
    }
    let decl_table_end = match decl_table_off.checked_add(decl_table_len) {
        Some(v) => v,
        None => return Err(Nld1CoreError::SectionOverflow),
    };
    if decl_table_end > total_len {
        return Err(Nld1CoreError::SectionOutOfBounds);
    }
    if proof_payload_off != decl_table_end {
        return Err(Nld1CoreError::SectionNotContiguous);
    }
    let proof_payload_end = match proof_payload_off.checked_add(proof_payload_len) {
        Some(v) => v,
        None => return Err(Nld1CoreError::SectionOverflow),
    };
    if proof_payload_end > total_len {
        return Err(Nld1CoreError::SectionOutOfBounds);
    }
    if proof_payload_end != total_len {
        return Err(Nld1CoreError::LengthNotExhausted);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nld1_section_layout_disjoint_and_exhaustive(
            total_len,
            base_pin_off,
            base_pin_len,
            decl_table_off,
            decl_table_len,
            proof_payload_off,
            proof_payload_len,
            decl_count,
        );
    }
    Ok(ValidatedNld1SectionLayout {
        header_end,
        base_pin_end,
        decl_table_end,
        proof_payload_end,
        decl_count,
    })
}

/// Verus-verified overflow-free `usize` cursor advance `pos + len <= total_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(end) => {
                    (pos as int) + (len as int) <= usize::MAX as int
                        && (pos as int) + (len as int) <= total_len as int
                        && end as int == (pos as int) + (len as int)
                        && pos <= end
                        && end <= total_len
                },
                Err(Nld1CoreError::SectionOverflow) => {
                    (pos as int) + (len as int) > usize::MAX as int
                },
                Err(Nld1CoreError::TruncatedPayload) => {
                    (pos as int) + (len as int) <= usize::MAX as int
                        && (pos as int) + (len as int) > total_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_nld1_cursor_advance(
    pos: usize,
    len: usize,
    total_len: usize,
) -> Result<usize, Nld1CoreError> {
    let end = match pos.checked_add(len) {
        Some(v) => v,
        None => return Err(Nld1CoreError::SectionOverflow),
    };
    if end > total_len {
        return Err(Nld1CoreError::TruncatedPayload);
    }
    Ok(end)
}

/// Verus-verified exact byte-length exhaustion check (`pos == total_len`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> pos == total_len,
            match res {
                Ok(()) => pos == total_len,
                Err(Nld1CoreError::TrailingBytes) => pos < total_len,
                Err(Nld1CoreError::TruncatedPayload) => pos > total_len,
                Err(_) => false,
            },
    )
)]
pub fn validate_nld1_stream_exhaustion(pos: usize, total_len: usize) -> Result<(), Nld1CoreError> {
    if pos < total_len {
        return Err(Nld1CoreError::TrailingBytes);
    }
    if pos > total_len {
        return Err(Nld1CoreError::TruncatedPayload);
    }
    Ok(())
}

/// Verus-verified contiguous multi-section partition validator from `start` through
/// `section_ends`, proving pairwise non-overlap and exact exhaustion `ends.last() == total_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_contiguous_ends_valid(
                start as int,
                total_len as int,
                section_ends@,
            ),
            match res {
                Ok(()) => {
                    spec_nld1_contiguous_ends_valid(
                        start as int,
                        total_len as int,
                        section_ends@,
                    )
                        && (forall|i: int, j: int|
                            #![trigger section_ends@[i], spec_section_start(start as int, section_ends@, j)]
                            0 <= i < j < section_ends@.len() ==> (
                                (section_ends@[i] as int)
                                    <= spec_section_start(start as int, section_ends@, j)
                            ))
                },
                Err(_) => !spec_nld1_contiguous_ends_valid(
                    start as int,
                    total_len as int,
                    section_ends@,
                ),
            },
    )
)]
pub fn validate_nld1_contiguous_sections(
    start: usize,
    total_len: usize,
    section_ends: &[usize],
) -> Result<(), Nld1CoreError> {
    if start > total_len {
        return Err(Nld1CoreError::SectionOutOfBounds);
    }
    if section_ends.is_empty() {
        return Err(Nld1CoreError::LengthNotExhausted);
    }
    let mut prev: usize = start;
    let mut idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            idx <= section_ends.len(),
            start <= total_len,
            prev <= total_len,
            idx == 0 ==> prev == start,
            idx > 0 ==> prev == section_ends@[(idx - 1) as int],
            idx > 0 ==> start <= section_ends@[0] as int,
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < idx as int ==> (
                    (#[trigger] section_ends@[k]) as int <= (#[trigger] section_ends@[k1]) as int
                ),
        decreases section_ends.len() - idx,
    ))]
    while idx < section_ends.len() {
        let cur = section_ends[idx];
        if cur < prev {
            return Err(Nld1CoreError::SectionNotContiguous);
        }
        if cur > total_len {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_nld1_contiguous_ends_valid(
                    start as int,
                    total_len as int,
                    section_ends@,
                ) {
                    lemma_nld1_contiguous_ends_monotone_pair(
                        start as int,
                        total_len as int,
                        section_ends@,
                        idx as int,
                        (section_ends.len() - 1) as int,
                    );
                }
            }
            return Err(Nld1CoreError::SectionOutOfBounds);
        }
        prev = cur;
        idx = idx + 1;
    }

    if prev != total_len {
        if prev < total_len {
            return Err(Nld1CoreError::TrailingBytes);
        }
        return Err(Nld1CoreError::LengthNotExhausted);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(section_ends@.last() == prev);
        lemma_nld1_contiguous_sections_pairwise_disjoint(
            start as int,
            total_len as int,
            section_ends@,
        );
    }
    Ok(())
}

/// Verus-verified `NFAT` multi-ISA directory header validator.
///
/// Proves exact `b"NFAT\x01\x00\x00\x00"` magic, zero reserved word,
/// `1 <= slice_count <= MAX_NFAT_SLICES`, and exact overflow-free directory extent
/// `dir_end == 16 + slice_count * 64 <= payload.len()`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nfat_header_valid(payload@),
            match res {
                Ok(hdr) => {
                    spec_nfat_header_valid(payload@)
                        && hdr.slice_count as int == spec_u32_le(payload@, 8)
                        && 1 <= hdr.slice_count
                        && hdr.slice_count <= MAX_NFAT_SLICES
                        && hdr.dir_end as int == spec_nfat_dir_end(hdr.slice_count as int)
                        && hdr.dir_end <= payload@.len()
                        && hdr.payload_len == payload@.len()
                        && (hdr.dir_end as int) % (NFAT_SLICE_ALIGN_16 as int) == 0
                },
                Err(NfatCoreError::TruncatedHeader) => payload@.len() < NFAT_HEADER_BYTES as int,
                Err(NfatCoreError::BadMagic) => {
                    payload@.len() >= NFAT_HEADER_BYTES as int && !spec_nfat_magic_matches(payload@)
                },
                Err(NfatCoreError::NonZeroReserved) => {
                    payload@.len() >= NFAT_HEADER_BYTES as int && spec_u32_le(payload@, 12) != 0
                },
                Err(NfatCoreError::ZeroSlices) => {
                    payload@.len() >= NFAT_HEADER_BYTES as int && spec_u32_le(payload@, 8) == 0
                },
                Err(NfatCoreError::SliceCountExceedsMax) => {
                    payload@.len() >= NFAT_HEADER_BYTES as int
                        && spec_u32_le(payload@, 8) > MAX_NFAT_SLICES as int
                },
                Err(NfatCoreError::DirectoryExceedsPayload) => {
                    payload@.len() >= NFAT_HEADER_BYTES as int
                        && 1 <= spec_u32_le(payload@, 8)
                        && spec_u32_le(payload@, 8) <= MAX_NFAT_SLICES as int
                        && spec_nfat_dir_end(spec_u32_le(payload@, 8)) > payload@.len()
                },
                Err(_) => false,
            },
    )
)]
pub fn parse_nfat_header(payload: &[u8]) -> Result<ValidatedNfatHeader, NfatCoreError> {
    if payload.len() < NFAT_HEADER_BYTES {
        return Err(NfatCoreError::TruncatedHeader);
    }
    if payload[0] != 0x4eu8
        || payload[1] != 0x46u8
        || payload[2] != 0x41u8
        || payload[3] != 0x54u8
        || payload[4] != 0x01u8
        || payload[5] != 0x00u8
        || payload[6] != 0x00u8
        || payload[7] != 0x00u8
    {
        return Err(NfatCoreError::BadMagic);
    }
    let slice_count = match read_u32_le(payload, 8) {
        Some(v) => v,
        None => return Err(NfatCoreError::TruncatedHeader),
    };
    let reserved = match read_u32_le(payload, 12) {
        Some(v) => v,
        None => return Err(NfatCoreError::TruncatedHeader),
    };
    if reserved != 0u32 {
        return Err(NfatCoreError::NonZeroReserved);
    }
    if slice_count == 0u32 {
        return Err(NfatCoreError::ZeroSlices);
    }
    if slice_count > MAX_NFAT_SLICES {
        return Err(NfatCoreError::SliceCountExceedsMax);
    }
    let dir_end = NFAT_HEADER_BYTES + (slice_count as usize) * NFAT_RECORD_BYTES;
    if dir_end > payload.len() {
        return Err(NfatCoreError::DirectoryExceedsPayload);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nfat_dir_end_aligned16(slice_count as int);
    }
    Ok(ValidatedNfatHeader {
        slice_count,
        dir_end,
        payload_len: payload.len(),
    })
}

/// Verus-verified `NFAT` 64-byte slice directory record parser (`idx < slice_count`).
///
/// Proves record span `[16 + idx * 64, 16 + (idx + 1) * 64) ⊆ [16, dir_end) ⊆ [0, payload.len())`,
/// zero reserved words (`rsv0 == 0 && rsv1 == 0`), and exact little-endian field decoding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(entry) => {
                    let rec_off = (NFAT_HEADER_BYTES as int) + (idx as int) * (NFAT_RECORD_BYTES as int);
                    1 <= slice_count
                        && slice_count <= MAX_NFAT_SLICES
                        && (idx as int) < (slice_count as int)
                        && rec_off + (NFAT_RECORD_BYTES as int) <= payload@.len()
                        && entry.isa_wire_id as int == spec_u32_le(payload@, rec_off)
                        && spec_u32_le(payload@, rec_off + 4) == 0
                        && entry.offset as int == spec_u64_le(payload@, rec_off + 8)
                        && entry.len as int == spec_u64_le(payload@, rec_off + 16)
                        && spec_u64_le(payload@, rec_off + 24) == 0
                },
                Err(NfatCoreError::SliceCountExceedsMax) => {
                    slice_count == 0u32 || slice_count > MAX_NFAT_SLICES
                },
                Err(NfatCoreError::RecordOutOfBounds) => {
                    (idx as int) >= (slice_count as int)
                        || (NFAT_HEADER_BYTES as int) + (idx as int) * (NFAT_RECORD_BYTES as int)
                            + (NFAT_RECORD_BYTES as int)
                            > payload@.len()
                },
                Err(NfatCoreError::NonZeroReserved) => {
                    let rec_off = (NFAT_HEADER_BYTES as int) + (idx as int) * (NFAT_RECORD_BYTES as int);
                    rec_off + (NFAT_RECORD_BYTES as int) <= payload@.len()
                        && (spec_u32_le(payload@, rec_off + 4) != 0
                            || spec_u64_le(payload@, rec_off + 24) != 0)
                },
                Err(_) => false,
            },
    )
)]
pub fn parse_nfat_slice_record(
    payload: &[u8],
    idx: usize,
    slice_count: u32,
) -> Result<NfatSliceEntry, NfatCoreError> {
    if slice_count == 0u32 || slice_count > MAX_NFAT_SLICES {
        return Err(NfatCoreError::SliceCountExceedsMax);
    }
    if idx >= slice_count as usize {
        return Err(NfatCoreError::RecordOutOfBounds);
    }
    let rec_off = NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES;
    if rec_off + NFAT_RECORD_BYTES > payload.len() {
        return Err(NfatCoreError::RecordOutOfBounds);
    }
    let isa_wire_id = match read_u32_le(payload, rec_off) {
        Some(v) => v,
        None => return Err(NfatCoreError::RecordOutOfBounds),
    };
    let rsv0 = match read_u32_le(payload, rec_off + 4) {
        Some(v) => v,
        None => return Err(NfatCoreError::RecordOutOfBounds),
    };
    let offset = match read_u64_le(payload, rec_off + 8) {
        Some(v) => v,
        None => return Err(NfatCoreError::RecordOutOfBounds),
    };
    let len = match read_u64_le(payload, rec_off + 16) {
        Some(v) => v,
        None => return Err(NfatCoreError::RecordOutOfBounds),
    };
    let rsv1 = match read_u64_le(payload, rec_off + 24) {
        Some(v) => v,
        None => return Err(NfatCoreError::RecordOutOfBounds),
    };
    if rsv0 != 0u32 || rsv1 != 0u64 {
        return Err(NfatCoreError::NonZeroReserved);
    }
    Ok(NfatSliceEntry {
        isa_wire_id,
        offset,
        len,
    })
}

/// Verus-verified `NFAT` multi-ISA slice table geometry validator.
///
/// Proves exact `1..=MAX_NFAT_SLICES`, alignment (`offset % required_align == 0`),
/// directory separation (`offset >= dir_end`), overflow-free `offset + len <= payload_len`,
/// strictly increasing pairwise-disjoint slice intervals, unique ISA wire IDs,
/// bounded zero-padding gaps (`<= max_gap_bytes`), and exact slice+gap byte conservation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nfat_slice_table_valid(
                entries@,
                dir_end,
                payload_len,
                required_align,
                max_gap_bytes,
            ),
            match res {
                Ok(tbl) => {
                    spec_nfat_slice_table_valid(
                        entries@,
                        dir_end,
                        payload_len,
                        required_align,
                        max_gap_bytes,
                    )
                        && spec_nfat_slices_pairwise_disjoint(entries@)
                        && spec_nfat_isa_ids_unique(entries@)
                        && tbl.slice_count == entries@.len()
                        && tbl.dir_end == dir_end
                        && tbl.last_slice_end as int
                            == (entries@.last().offset as int) + (entries@.last().len as int)
                        && tbl.total_slice_bytes as int == spec_sum_nfat_slice_lens(entries@)
                        && (tbl.total_slice_bytes as int) + (tbl.total_gap_bytes as int)
                            == (payload_len as int) - (dir_end as int)
                },
                Err(_) => !spec_nfat_slice_table_valid(
                    entries@,
                    dir_end,
                    payload_len,
                    required_align,
                    max_gap_bytes,
                ),
            },
    )
)]
pub fn validate_nfat_slice_table(
    entries: &[NfatSliceEntry],
    dir_end: u64,
    payload_len: u64,
    required_align: u64,
    max_gap_bytes: u64,
) -> Result<ValidatedNfatSliceTable, NfatCoreError> {
    if required_align == 0u64 {
        return Err(NfatCoreError::InvalidAlignment);
    }
    if entries.is_empty() {
        return Err(NfatCoreError::ZeroSlices);
    }
    if entries.len() > MAX_NFAT_SLICES as usize {
        return Err(NfatCoreError::SliceCountExceedsMax);
    }
    if dir_end > payload_len {
        return Err(NfatCoreError::DirectoryExceedsPayload);
    }

    let mut prev_end: u64 = dir_end;
    let mut total_slice_bytes: u64 = 0u64;
    let mut total_gap_bytes: u64 = 0u64;
    let mut idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            required_align > 0u64,
            1 <= entries.len() <= MAX_NFAT_SLICES as int,
            dir_end <= payload_len,
            idx <= entries.len(),
            dir_end <= prev_end <= payload_len,
            idx == 0 ==> prev_end == dir_end,
            idx > 0 ==> prev_end as int
                == (entries@[(idx - 1) as int].offset as int)
                    + (entries@[(idx - 1) as int].len as int),
            total_slice_bytes as int == spec_sum_nfat_slice_lens(entries@.subrange(0, idx as int)),
            (total_slice_bytes as int) + (total_gap_bytes as int)
                == (prev_end as int) - (dir_end as int),
            forall|k: int|
                0 <= k < idx as int ==> spec_nfat_entry_valid(
                    #[trigger] entries@[k],
                    dir_end,
                    payload_len,
                    required_align,
                ),
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < idx as int ==> (
                    ((#[trigger] entries@[k]).offset as int) + (entries@[k].len as int)
                        <= (#[trigger] entries@[k1]).offset as int
                ),
            idx > 0 ==> (entries@[0].offset as int) - (dir_end as int) <= max_gap_bytes as int,
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < idx as int ==> (
                    ((#[trigger] entries@[k1]).offset as int)
                        - (((#[trigger] entries@[k]).offset as int) + (entries@[k].len as int))
                        <= max_gap_bytes as int
                ),
            forall|a: int, b: int|
                #![trigger entries@[a], entries@[b]]
                0 <= a < b < idx as int ==> entries@[a].isa_wire_id != entries@[b].isa_wire_id,
        decreases entries.len() - idx,
    ))]
    while idx < entries.len() {
        let e = entries[idx];
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= idx,
                idx < entries.len(),
                e == entries@[idx as int],
                forall|a: int| 0 <= a < j as int ==> (#[trigger] entries@[a]).isa_wire_id != e.isa_wire_id,
            decreases idx - j,
        ))]
        while j < idx {
            if entries[j].isa_wire_id == e.isa_wire_id {
                return Err(NfatCoreError::DuplicateIsaWireId);
            }
            j = j + 1;
        }
        if e.len == 0u64 {
            return Err(NfatCoreError::EmptySlice);
        }
        let end = match e.offset.checked_add(e.len) {
            Some(v) => v,
            None => return Err(NfatCoreError::SliceOverflow),
        };
        if end > payload_len {
            return Err(NfatCoreError::SliceExceedsPayload);
        }
        if e.offset < dir_end {
            return Err(NfatCoreError::SliceOverlapsDirectory);
        }
        if e.offset % required_align != 0u64 {
            return Err(NfatCoreError::SliceMisaligned);
        }
        if e.offset < prev_end {
            return Err(NfatCoreError::SliceOrderOrOverlap);
        }
        let gap = e.offset - prev_end;
        if gap > max_gap_bytes {
            return Err(NfatCoreError::PaddingGapExceedsMax);
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            let next_prefix = entries@.subrange(0, (idx + 1) as int);
            assert(next_prefix.drop_last() =~= entries@.subrange(0, idx as int));
            assert(next_prefix.last() == e);
            assert(spec_sum_nfat_slice_lens(next_prefix) == (total_slice_bytes as int) + (e.len as int));
            assert((total_slice_bytes as int) + (total_gap_bytes as int) + (gap as int) + (e.len as int)
                == (end as int) - (dir_end as int));
        }

        total_gap_bytes = total_gap_bytes + gap;
        total_slice_bytes = total_slice_bytes + e.len;
        prev_end = end;
        idx = idx + 1;
    }

    let trailing_gap = payload_len - prev_end;
    if trailing_gap > max_gap_bytes {
        return Err(NfatCoreError::PaddingGapExceedsMax);
    }
    total_gap_bytes = total_gap_bytes + trailing_gap;

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entries@.subrange(0, entries.len() as int) =~= entries@);
        lemma_nfat_slices_pairwise_disjoint(
            entries@,
            dir_end,
            payload_len,
            required_align,
            max_gap_bytes,
        );
    }

    Ok(ValidatedNfatSliceTable {
        slice_count: entries.len(),
        dir_end,
        last_slice_end: prev_end,
        total_slice_bytes,
        total_gap_bytes,
    })
}

/// Verus-verified canonical strict 16-byte aligned `NFAT` directory slice validator.
///
/// Explicitly enforces `offset % 16 == 0`, `offset >= dir_end`, strictly increasing
/// pairwise-disjoint slices, unique ISA wire IDs, and bounded zero-padding gaps `<= 15`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nfat_slice_table_valid(
                entries@,
                dir_end,
                payload_len,
                NFAT_SLICE_ALIGN_16,
                NFAT_MAX_ALIGN16_GAP,
            ),
            match res {
                Ok(tbl) => {
                    spec_nfat_slice_table_valid(
                        entries@,
                        dir_end,
                        payload_len,
                        NFAT_SLICE_ALIGN_16,
                        NFAT_MAX_ALIGN16_GAP,
                    )
                        && spec_nfat_slices_pairwise_disjoint(entries@)
                        && spec_nfat_isa_ids_unique(entries@)
                        && (forall|i: int|
                            0 <= i < entries@.len() ==> (
                                ((#[trigger] entries@[i]).offset as int) % 16 == 0
                                    && entries@[i].offset >= dir_end
                            ))
                        && tbl.total_slice_bytes as int == spec_sum_nfat_slice_lens(entries@)
                },
                Err(_) => !spec_nfat_slice_table_valid(
                    entries@,
                    dir_end,
                    payload_len,
                    NFAT_SLICE_ALIGN_16,
                    NFAT_MAX_ALIGN16_GAP,
                ),
            },
    )
)]
pub fn validate_nfat_directory_strict_16(
    entries: &[NfatSliceEntry],
    dir_end: u64,
    payload_len: u64,
) -> Result<ValidatedNfatSliceTable, NfatCoreError> {
    let tbl = validate_nfat_slice_table(
        entries,
        dir_end,
        payload_len,
        NFAT_SLICE_ALIGN_16,
        NFAT_MAX_ALIGN16_GAP,
    )?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nfat_strict16_implies_align8(entries@, dir_end, payload_len);
    }
    Ok(tbl)
}

/// Verus-verified zero-byte span scanner proving `forall k in [lo, hi): buf[k] == 0u8`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                lo <= hi
                    && hi <= buf@.len()
                    && (forall|k: int| lo as int <= k < hi as int ==> buf@[k] == 0u8)
            ),
            match res {
                Ok(()) => lo <= hi
                    && hi <= buf@.len()
                    && (forall|k: int| lo as int <= k < hi as int ==> buf@[k] == 0u8),
                Err(NfatCoreError::RecordOutOfBounds) => lo > hi || hi > buf@.len(),
                Err(NfatCoreError::NonZeroPaddingByte) => {
                    lo <= hi
                        && hi <= buf@.len()
                        && (exists|k: int| lo as int <= k < hi as int && buf@[k] != 0u8)
                },
                Err(_) => false,
            },
    )
)]
pub fn check_zero_byte_span(buf: &[u8], lo: usize, hi: usize) -> Result<(), NfatCoreError> {
    if lo > hi || hi > buf.len() {
        return Err(NfatCoreError::RecordOutOfBounds);
    }
    let mut k: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= buf.len(),
            forall|p: int| lo as int <= p < k as int ==> buf@[p] == 0u8,
        decreases hi - k,
    ))]
    while k < hi {
        if buf[k] != 0u8 {
            return Err(NfatCoreError::NonZeroPaddingByte);
        }
        k = k + 1;
    }
    Ok(())
}

/// Verus-verified atomic `NFAT` slice-table AND zero-padding gap verifier.
///
/// Validates both `spec_nfat_slice_table_valid` (disjoint strictly increasing aligned
/// slices, unique ISA wire IDs, bounded gaps) AND proves that EVERY byte in
/// `[dir_end, payload.len())` outside the union of slice spans equals `0u8`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_nfat_slice_table_valid(
                    entries@,
                    dir_end as u64,
                    payload@.len() as u64,
                    required_align,
                    max_gap_bytes,
                )
                    && spec_nfat_padding_all_zero(payload@, dir_end as int, entries@)
            ),
            match res {
                Ok(tbl) => {
                    spec_nfat_slice_table_valid(
                        entries@,
                        dir_end as u64,
                        payload@.len() as u64,
                        required_align,
                        max_gap_bytes,
                    )
                        && spec_nfat_slices_pairwise_disjoint(entries@)
                        && spec_nfat_isa_ids_unique(entries@)
                        && spec_nfat_padding_all_zero(payload@, dir_end as int, entries@)
                        && tbl.slice_count == entries@.len()
                        && tbl.dir_end == dir_end as u64
                        && tbl.total_slice_bytes as int == spec_sum_nfat_slice_lens(entries@)
                        && (tbl.total_slice_bytes as int) + (tbl.total_gap_bytes as int)
                            == (payload@.len() as int) - (dir_end as int)
                },
                Err(_) => !(
                    spec_nfat_slice_table_valid(
                        entries@,
                        dir_end as u64,
                        payload@.len() as u64,
                        required_align,
                        max_gap_bytes,
                    )
                        && spec_nfat_padding_all_zero(payload@, dir_end as int, entries@)
                ),
            },
    )
)]
pub fn verify_nfat_slice_table_and_zero_gaps(
    payload: &[u8],
    dir_end: usize,
    entries: &[NfatSliceEntry],
    required_align: u64,
    max_gap_bytes: u64,
) -> Result<ValidatedNfatSliceTable, NfatCoreError> {
    let tbl = validate_nfat_slice_table(
        entries,
        dir_end as u64,
        payload.len() as u64,
        required_align,
        max_gap_bytes,
    )?;
    let mut cursor: usize = dir_end;
    let mut idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_nfat_slice_table_valid(
                entries@,
                dir_end as u64,
                payload@.len() as u64,
                required_align,
                max_gap_bytes,
            ),
            idx <= entries.len(),
            dir_end <= cursor <= payload.len(),
            idx == 0 ==> cursor == dir_end,
            idx > 0 ==> cursor as int
                == (entries@[(idx - 1) as int].offset as int)
                    + (entries@[(idx - 1) as int].len as int),
            idx > 0 ==> (forall|p: int|
                dir_end as int <= p < entries@[0].offset as int ==> payload@[p] == 0u8),
            forall|k: int, k1: int, p: int|
                #![trigger entries@[k], entries@[k1], payload@[p]]
                0 <= k && k1 == k + 1 && k1 < idx as int
                    && (entries@[k].offset as int) + (entries@[k].len as int) <= p
                    && p < entries@[k1].offset as int
                    ==> payload@[p] == 0u8,
        decreases entries.len() - idx,
    ))]
    while idx < entries.len() {
        let e = entries[idx];
        let start = e.offset as usize;
        let end = (e.offset + e.len) as usize;
        match check_zero_byte_span(payload, cursor, start) {
            Ok(()) => {}
            Err(err) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_nfat_slices_pairwise_disjoint(
                        entries@,
                        dir_end as u64,
                        payload@.len() as u64,
                        required_align,
                        max_gap_bytes,
                    );
                    let bad_addr: int = choose|p: int|
                        cursor as int <= p < start as int && payload@[p] != 0u8;
                    assert(!spec_byte_in_any_nfat_slice(bad_addr, entries@)) by {
                        if exists|m: int|
                            0 <= m < entries@.len()
                                && spec_in_span(
                                    bad_addr,
                                    (#[trigger] entries@[m]).offset as int,
                                    (entries@[m].offset as int) + (entries@[m].len as int),
                                )
                        {
                            let m: int = choose|m: int|
                                0 <= m < entries@.len()
                                    && spec_in_span(
                                        bad_addr,
                                        (#[trigger] entries@[m]).offset as int,
                                        (entries@[m].offset as int) + (entries@[m].len as int),
                                    );
                            if m < idx as int {
                                if m == (idx - 1) as int {
                                    assert((entries@[m].offset as int) + (entries@[m].len as int)
                                        == cursor as int);
                                } else {
                                    lemma_nfat_increasing_pair_disjoint(entries@, m, (idx - 1) as int);
                                }
                            } else if m == idx as int {
                                assert(entries@[m].offset as int == start as int);
                            } else {
                                lemma_nfat_increasing_pair_disjoint(entries@, idx as int, m);
                            }
                        }
                    };
                }
                return Err(err);
            }
        }
        cursor = end;
        idx = idx + 1;
    }

    match check_zero_byte_span(payload, cursor, payload.len()) {
        Ok(()) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|addr: int|
                    dir_end as int <= addr < payload@.len()
                        && !spec_byte_in_any_nfat_slice(addr, entries@)
                    implies payload@[addr] == 0u8 by {
                    lemma_nfat_outside_slices_in_some_gap(
                        entries@,
                        dir_end as u64,
                        payload@.len() as u64,
                        required_align,
                        max_gap_bytes,
                        addr,
                    );
                    if spec_in_span(addr, dir_end as int, entries@[0].offset as int) {
                    } else if spec_in_span(
                        addr,
                        (entries@.last().offset as int) + (entries@.last().len as int),
                        payload@.len() as int,
                    ) {
                        assert(cursor as int
                            == (entries@.last().offset as int) + (entries@.last().len as int));
                    } else {
                        let k: int = choose|k: int|
                            0 <= k && k + 1 < entries@.len()
                                && spec_in_span(
                                    addr,
                                    ((#[trigger] entries@[k]).offset as int) + (entries@[k].len as int),
                                    entries@[k + 1].offset as int,
                                );
                        assert(payload@[addr] == 0u8);
                    }
                };
            }
            Ok(tbl)
        }
        Err(err) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_nfat_slices_pairwise_disjoint(
                    entries@,
                    dir_end as u64,
                    payload@.len() as u64,
                    required_align,
                    max_gap_bytes,
                );
                let bad_addr: int = choose|p: int|
                    cursor as int <= p < payload@.len() && payload@[p] != 0u8;
                assert(!spec_byte_in_any_nfat_slice(bad_addr, entries@)) by {
                    if exists|m: int|
                        0 <= m < entries@.len()
                            && spec_in_span(
                                bad_addr,
                                (#[trigger] entries@[m]).offset as int,
                                (entries@[m].offset as int) + (entries@[m].len as int),
                            )
                    {
                        let m: int = choose|m: int|
                            0 <= m < entries@.len()
                                && spec_in_span(
                                    bad_addr,
                                    (#[trigger] entries@[m]).offset as int,
                                    (entries@[m].offset as int) + (entries@[m].len as int),
                                );
                        let last_idx = entries@.len() - 1;
                        if m < last_idx {
                            lemma_nfat_increasing_pair_disjoint(entries@, m, last_idx);
                        }
                        assert((entries@[last_idx].offset as int) + (entries@[last_idx].len as int)
                            == cursor as int);
                    }
                };
            }
            Err(err)
        }
    }
}
