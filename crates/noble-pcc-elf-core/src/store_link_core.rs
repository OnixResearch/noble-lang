//! Verus-verified `#![no_std]` `NSTO` v1 Proof-Carrying Store-Linked Binary
//! Framing, W^X Entry Trampoline, `O(artifacts)` `ArtifactBaseTable` Disjointness,
//! and Monotone Hot-Swap Subsumption (`c_new ⊑ c_old`) Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`, `riscv64gc-unknown-none-elf`) with zero code
//! duplication, zero raw pointers, zero `unsafe`, zero proof bypasses,
//! zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{read_u32_le, read_u64_le};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{spec_u32_le, spec_u64_le};

/// Exact 8-byte `NSTO` v1 magic (`b"NSTO\x01\x00\x00\x00"`).
pub const NSTO_MAGIC: [u8; 8] = [0x4e, 0x53, 0x54, 0x4f, 0x01, 0x00, 0x00, 0x00];
/// Supported `NSTO` wire version (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_VERSION: u32 = 1u32;
/// Fixed `NSTO` v1 header byte length (`48` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_HEADER_BYTES: usize = 48usize;
/// Fixed `NSTO` v1 dependency table record length (`64` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_DEP_RECORD_BYTES: usize = 64usize;
/// Fixed `NSTO` v1 entry table record length (`64` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_ENTRY_RECORD_BYTES: usize = 64usize;
/// Fixed 8-byte W^X entry trampoline stride (`slot_idx * 8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_TRAMPOLINE_STRIDE: u32 = 8u32;
/// Required 16-byte alignment for `code_offset`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_CODE_ALIGN: u64 = 16u64;
/// Hardware 4 KiB W^X page granularity for `ArtifactBaseTable` RX mappings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_WX_PAGE_SIZE_4K: u64 = 4096u64;
/// Maximum number of exported entries per `NSTO` artifact (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_MAX_ENTRIES: u32 = 4096u32;
/// Maximum number of imported store artifact dependencies (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_MAX_DEPS: u32 = 64u32;
/// Maximum number of active `ArtifactBaseTable` W^X RX regions (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_MAX_BASE_SLOTS: usize = 64usize;
/// Maximum permitted inter-body / leading / trailing code gap (`15` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_MAX_GAP_BYTES: u64 = 15u64;
/// Maximum permitted `NSTO` v1 artifact byte length (`64 MiB`, strictly `<= i32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_MAX_FILE_BYTES: u64 = 64u64 * 1024u64 * 1024u64;
/// Canonical wire ISA ID for `x86_64-baseline` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_ISA_X86_64_BASELINE: u32 = 3u32;
/// Canonical wire ISA ID for `aarch64-neon` (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_ISA_AARCH64_NEON: u32 = 4u32;
/// Direct x86-64 near jump opcode (`jmp rel32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_X86_JMP_REL32_OPCODE: u8 = 0xE9u8;
/// Forbidden x86-64 indirect branch opcode prefix (`0xFF`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_X86_INDIRECT_OPCODE: u8 = 0xFFu8;
/// x86-64 `INT3` trap padding byte (`0xCC`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_X86_INT3: u8 = 0xCCu8;
/// x86-64 `NOP` padding byte (`0x90`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_X86_NOP: u8 = 0x90u8;
/// Maximum positive signed 32-bit `jmp rel32` displacement (`i32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_X86_MAX_FWD_REL32: u64 = 0x7FFF_FFFFu64;
/// AArch64 unconditional branch `B <imm26>` top-6-bit mask.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_B_OPCODE_MASK: u32 = 0xFC00_0000u32;
/// AArch64 unconditional branch `B <imm26>` opcode bits (`000101`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_B_OPCODE_VAL: u32 = 0x1400_0000u32;
/// AArch64 `imm26` bitfield mask (`26` low bits).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_IMM26_MASK: u32 = 0x03FF_FFFFu32;
/// Maximum positive forward 26-bit signed instruction offset (`2^25 - 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_IMM26_MAX_FWD: u32 = 0x01FF_FFFFu32;
/// AArch64 `BRK #0` instruction word (`0xD420_0000`, LE `[0x00, 0x00, 0x20, 0xD4]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_BRK0: u32 = 0xD420_0000u32;
/// AArch64 `NOP` instruction word (`0xD503_201F`, LE `[0x1F, 0x20, 0x03, 0xD5]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSTO_A64_NOP: u32 = 0xD503_201Fu32;

/// 256-bit content-addressed `contract_id` stored as four little-endian `u64` limbs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractId256 {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

/// Validated `NSTO` v1 48-byte fixed header fields and derived table/trampoline bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNstoHeader {
    pub version: u32,
    pub flags: u32,
    pub isa_wire_id: u32,
    pub entry_count: u32,
    pub dep_count: u32,
    pub trampoline_stride: u32,
    pub code_offset: u64,
    pub code_len: u64,
    pub table_end: u64,
    pub trampoline_end: u64,
}

/// Validated contiguous `NSTO` v1 file layout partitioning header, dep table,
/// entry table, zero-padding gap, and W^X RX code image.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNstoLayout {
    pub dep_table_offset: u64,
    pub dep_table_end: u64,
    pub entry_table_offset: u64,
    pub table_end: u64,
    pub code_offset: u64,
    pub code_len: u64,
    pub trampoline_end: u64,
    pub total_len: u64,
}

/// Decoded 64-byte `NSTO` v1 entry table record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoEntryRecord {
    pub contract_id: ContractId256,
    pub slot_index: u32,
    pub body_offset: u32,
    pub body_len: u32,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
    pub reserved: u64,
}

/// Mapped W^X RX artifact descriptor held in an `ArtifactBaseTable`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoBaseRegion {
    pub base_addr: u64,
    pub code_len: u64,
    pub entry_count: u32,
}

/// Decoded 64-byte `NSTO` v1 dependency table record (`[P2-8]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoDepRecordCore {
    pub dep_artifact_blake3: ContractId256,
    pub dep_abi_id: ContractId256,
}

/// Narrow closed error enum for `NSTO` dependency parsing, hot-swap non-self-eviction,
/// and transitive dependency-graph acyclicity checks (`[P2-8]`, `[P3-9]`, `[P3-14]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoDepCoreError {
    DepRecordOutOfBounds,
    InvalidHotswapSlot,
    HotswapOldKeyMismatch,
    HotswapDepEvicted,
    HotswapDepNotAdmitted,
    DepGraphEdgeSliceMismatch,
    DepGraphRankBufTooShort,
    DepGraphNodeOutOfBounds,
    DepGraphCycle,
}

/// Fail-closed error codes returned by `NSTO` store-linked verification core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoCoreError {
    TruncatedHeader,
    BadMagic,
    UnsupportedVersion,
    NonZeroFlags,
    UnsupportedIsa,
    ZeroEntries,
    EntryCountExceedsMax,
    DepCountExceedsMax,
    BadTrampolineStride,
    LayoutOverflow,
    CodeOffsetMismatch,
    CodeTooShortForTrampolines,
    TotalLenMismatch,
    FileTooLarge,
    BadCodeAlignment,
    NonZeroPaddingByte,
    EntryOutOfBounds,
    SlotIndexMismatch,
    BodyBeforeTrampolines,
    EmptyBody,
    BodyOutOfBounds,
    BodyOrderOrOverlap,
    BodyGapExceedsMax,
    NonZeroEntryReserved,
    BadBodyAlignment,
    DuplicateContractId,
    TrampolineOutOfBounds,
    BadTrampolineOpcode,
    TrampolineTargetMismatch,
    BadTrampolinePadding,
    TrampolineDisplacementOverflow,
    UnverifiedGapByte,
    BaseTableExceedsMax,
    NullOrEmptyBaseRegion,
    UnalignedBaseAddress,
    BaseRegionOverflow,
    BaseRegionsOverlap,
    InvalidBaseSlotIndex,
    InvalidEntrySlotIndex,
    SlotAddressOverflow,
    HotswapEntryCountShrank,
    HotswapContractMismatch,
    HotswapCapEscalation,
    HotswapStackWidened,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Half-open mathematical byte span membership `lo <= addr < hi`.
pub open spec fn spec_in_span_u64(addr: int, lo: int, hi: int) -> bool {
    lo <= addr && addr < hi
}

/// Mathematical 16-byte align-up `ceil(v / 16) * 16`.
pub open spec fn spec_align_up_16(v: int) -> int {
    ((v + 15) / 16) * 16
}

/// Mathematical 4 KiB hardware W^X page align-up `ceil(v / 4096) * 4096`.
pub open spec fn spec_align_up_4k(v: int) -> int {
    ((v + 4095) / 4096) * 4096
}

/// Exact 8-byte `NSTO` v1 magic predicate (`b"NSTO\x01\x00\x00\x00"`).
pub open spec fn spec_nsto_magic_matches(bytes: Seq<u8>) -> bool {
    bytes.len() >= 8
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x53u8
        && bytes[2] == 0x54u8
        && bytes[3] == 0x4fu8
        && bytes[4] == 0x01u8
        && bytes[5] == 0x00u8
        && bytes[6] == 0x00u8
        && bytes[7] == 0x00u8
}

/// Closed `NSTO` v1 supported ISA wire ID predicate (`3` = x86-64, `4` = AArch64).
pub open spec fn spec_nsto_isa_valid(isa_wire_id: u32) -> bool {
    isa_wire_id == NSTO_ISA_X86_64_BASELINE || isa_wire_id == NSTO_ISA_AARCH64_NEON
}

/// Exact byte end of the dependency table (`48 + dep_count * 64`).
pub open spec fn spec_nsto_dep_table_end(dep_count: int) -> int {
    (NSTO_HEADER_BYTES as int) + dep_count * (NSTO_DEP_RECORD_BYTES as int)
}

/// Exact byte end of header + dep table + entry table.
pub open spec fn spec_nsto_table_end(dep_count: int, entry_count: int) -> int {
    spec_nsto_dep_table_end(dep_count) + entry_count * (NSTO_ENTRY_RECORD_BYTES as int)
}

/// Exact byte length of the fixed-stride 8-byte entry trampoline vector.
pub open spec fn spec_nsto_trampoline_end(entry_count: int) -> int {
    entry_count * (NSTO_TRAMPOLINE_STRIDE as int)
}

/// Exact layout-bounds validity predicate for an `NSTO` v1 binary.
pub open spec fn spec_nsto_layout_valid(
    entry_count: u32,
    dep_count: u32,
    code_offset: u64,
    code_len: u64,
    total_len: u64,
) -> bool {
    let table_end = spec_nsto_table_end(dep_count as int, entry_count as int);
    let tramp_end = spec_nsto_trampoline_end(entry_count as int);
    1 <= entry_count
        && entry_count <= NSTO_MAX_ENTRIES
        && dep_count <= NSTO_MAX_DEPS
        && total_len <= NSTO_MAX_FILE_BYTES
        && (code_offset as int) == spec_align_up_16(table_end)
        && (code_len as int) >= tramp_end
        && (code_offset as int) + (code_len as int) <= u64::MAX as int
        && (code_offset as int) + (code_len as int) == total_len as int
}

/// Exact validity predicate for an `NSTO` v1 48-byte header within `bytes`.
pub open spec fn spec_nsto_header_valid(bytes: Seq<u8>) -> bool {
    bytes.len() >= NSTO_HEADER_BYTES as int
        && bytes.len() <= NSTO_MAX_FILE_BYTES as int
        && spec_nsto_magic_matches(bytes)
        && spec_u32_le(bytes, 8) == NSTO_VERSION as int
        && spec_u32_le(bytes, 12) == 0
        && spec_nsto_isa_valid(spec_u32_le(bytes, 16) as u32)
        && spec_u32_le(bytes, 28) == NSTO_TRAMPOLINE_STRIDE as int
        && (spec_u32_le(bytes, 16) as u32 != NSTO_ISA_AARCH64_NEON
            || spec_u64_le(bytes, 40) % 4 == 0)
        && spec_nsto_layout_valid(
            spec_u32_le(bytes, 20) as u32,
            spec_u32_le(bytes, 24) as u32,
            spec_u64_le(bytes, 32) as u64,
            spec_u64_le(bytes, 40) as u64,
            bytes.len() as u64,
        )
}

/// Exact structural equality for two 256-bit contract IDs.
pub open spec fn spec_contract_id_eq(a: ContractId256, b: ContractId256) -> bool {
    a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3
}

/// Exact decoded 256-bit contract ID at byte offset `off`.
pub open spec fn spec_contract_id_at(bytes: Seq<u8>, off: int) -> ContractId256 {
    ContractId256 {
        w0: spec_u64_le(bytes, off) as u64,
        w1: spec_u64_le(bytes, off + 8) as u64,
        w2: spec_u64_le(bytes, off + 16) as u64,
        w3: spec_u64_le(bytes, off + 24) as u64,
    }
}

/// Exact validity predicate for a single `NSTO` v1 entry record at slot `idx`.
pub open spec fn spec_nsto_entry_valid(
    entry: NstoEntryRecord,
    idx: u32,
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
    prev_end: u64,
) -> bool {
    entry.reserved == 0u64
        && entry.slot_index == idx
        && entry.body_len > 0u32
        && (entry.body_offset as u64) >= tramp_end
        && (entry.body_offset as u64) >= prev_end
        && (entry.body_offset as int) - (prev_end as int) <= NSTO_MAX_GAP_BYTES as int
        && (isa_wire_id != NSTO_ISA_AARCH64_NEON
            || ((entry.body_offset as int) % 4 == 0 && (entry.body_len as int) % 4 == 0))
        && (entry.body_offset as int) + (entry.body_len as int) <= code_len as int
}

/// Single-entry standalone validity predicate (without referencing `entries[i - 1]`,
/// preventing Z3 quantifier matching loops).
pub open spec fn spec_nsto_entry_standalone_valid(
    entry: NstoEntryRecord,
    idx: u32,
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
) -> bool {
    entry.reserved == 0u64
        && entry.slot_index == idx
        && entry.body_len > 0u32
        && (entry.body_offset as u64) >= tramp_end
        && (isa_wire_id != NSTO_ISA_AARCH64_NEON
            || ((entry.body_offset as int) % 4 == 0 && (entry.body_len as int) % 4 == 0))
        && (entry.body_offset as int) + (entry.body_len as int) <= code_len as int
}

/// Adjacent strictly ascending non-overlapping entry bodies (`end[i] <= offset[i+1]`).
pub open spec fn spec_nsto_entries_strictly_increasing(entries: Seq<NstoEntryRecord>) -> bool {
    forall|i: int, j: int|
        0 <= i && j == i + 1 && j < entries.len() ==> (
            ((#[trigger] entries[i]).body_offset as int) + (entries[i].body_len as int)
                <= (#[trigger] entries[j]).body_offset as int
        )
}

/// Bounded code gaps across leading, inter-body, and trailing spans (`<= 15 B`).
pub open spec fn spec_nsto_entry_gaps_bounded(
    entries: Seq<NstoEntryRecord>,
    tramp_end: u64,
    code_len: u64,
) -> bool {
    entries.len() > 0
        && (entries[0].body_offset as int) - (tramp_end as int) <= NSTO_MAX_GAP_BYTES as int
        && (forall|i: int, j: int|
            0 <= i && j == i + 1 && j < entries.len() ==> (
                ((#[trigger] entries[j]).body_offset as int)
                    - (((#[trigger] entries[i]).body_offset as int) + (entries[i].body_len as int))
                    <= NSTO_MAX_GAP_BYTES as int
            ))
        && (code_len as int)
            - ((entries.last().body_offset as int) + (entries.last().body_len as int))
            <= NSTO_MAX_GAP_BYTES as int
}

/// Pairwise disjointness across ALL distinct entry body intervals `i < j`.
pub open spec fn spec_nsto_entries_pairwise_disjoint(entries: Seq<NstoEntryRecord>) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> (
            (entries[i].body_offset as int) + (entries[i].body_len as int)
                <= entries[j].body_offset as int
        )
}

/// Pairwise uniqueness of `contract_id` across all entries.
pub open spec fn spec_nsto_contract_ids_unique(entries: Seq<NstoEntryRecord>) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> !spec_contract_id_eq(entries[i].contract_id, entries[j].contract_id)
}

/// Complete entry table structural validity predicate.
pub open spec fn spec_nsto_entry_table_valid(
    entries: Seq<NstoEntryRecord>,
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
) -> bool {
    1 <= entries.len()
        && entries.len() <= NSTO_MAX_ENTRIES as int
        && tramp_end as int == spec_nsto_trampoline_end(entries.len() as int)
        && tramp_end <= code_len
        && spec_nsto_isa_valid(isa_wire_id)
        && (isa_wire_id != NSTO_ISA_AARCH64_NEON || (code_len as int) % 4 == 0)
        && (forall|i: int|
            0 <= i < entries.len() ==> spec_nsto_entry_standalone_valid(
                #[trigger] entries[i],
                i as u32,
                tramp_end,
                code_len,
                isa_wire_id,
            ))
        && spec_nsto_entries_strictly_increasing(entries)
        && spec_nsto_entry_gaps_bounded(entries, tramp_end, code_len)
}

/// Exact validity predicate for an x86-64 8-byte entry trampoline at `slot_idx`:
/// `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]` landing directly at `body_offset`.
pub open spec fn spec_x86_trampoline_valid(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> bool {
    let slot_off = (slot_idx as int) * (NSTO_TRAMPOLINE_STRIDE as int);
    let tramp_end = (entry_count as int) * (NSTO_TRAMPOLINE_STRIDE as int);
    let next_rip = slot_off + 5;
    let delta = (body_offset as int) - next_rip;
    1 <= entry_count
        && entry_count <= NSTO_MAX_ENTRIES
        && slot_idx < entry_count
        && tramp_end <= code.len()
        && (body_offset as int) >= tramp_end
        && (body_offset as int) < code.len()
        && delta <= NSTO_X86_MAX_FWD_REL32 as int
        && code[slot_off] == NSTO_X86_JMP_REL32_OPCODE
        && spec_u32_le(code, slot_off + 1) == delta
        && code[slot_off + 5] == NSTO_X86_INT3
        && code[slot_off + 6] == NSTO_X86_INT3
        && code[slot_off + 7] == NSTO_X86_INT3
}

/// Exact validity predicate for an AArch64 8-byte entry trampoline at `slot_idx`:
/// `[B <body_offset - slot_off>, BRK #0]` with 4-byte-aligned `body_offset`.
pub open spec fn spec_a64_trampoline_valid(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> bool {
    let slot_off = (slot_idx as int) * (NSTO_TRAMPOLINE_STRIDE as int);
    let tramp_end = (entry_count as int) * (NSTO_TRAMPOLINE_STRIDE as int);
    let delta = (body_offset as int) - slot_off;
    let imm26 = delta / 4;
    let insn0 = spec_u32_le(code, slot_off) as u32;
    let insn1 = spec_u32_le(code, slot_off + 4) as u32;
    1 <= entry_count
        && entry_count <= NSTO_MAX_ENTRIES
        && slot_idx < entry_count
        && tramp_end <= code.len()
        && (body_offset as int) >= tramp_end
        && (body_offset as int) < code.len()
        && (body_offset as int) % 4 == 0
        && imm26 <= NSTO_A64_IMM26_MAX_FWD as int
        && (insn0 & NSTO_A64_B_OPCODE_MASK) == NSTO_A64_B_OPCODE_VAL
        && ((insn0 & NSTO_A64_IMM26_MASK) as int) == imm26
        && insn1 == NSTO_A64_BRK0
}

/// Valid x86-64 inter-body gap byte (`0xCC` INT3 or `0x90` NOP; both are permitted by NSTO v1 conformance).
pub open spec fn spec_x86_gap_byte_valid(b: u8) -> bool {
    b == NSTO_X86_INT3 || b == NSTO_X86_NOP
}

/// Valid AArch64 4-byte inter-body gap instruction (`NOP` or `BRK #0`; both are permitted by NSTO v1 conformance).
pub open spec fn spec_a64_gap_word_valid(code: Seq<u8>, off: int) -> bool {
    let w = spec_u32_le(code, off);
    w == NSTO_A64_NOP as int || w == NSTO_A64_BRK0 as int
}

/// Valid bounded x86-64 code gap `[start, end)` (`end - start <= 15`, all `0xCC`/`0x90`).
pub open spec fn spec_x86_code_gap_valid(code: Seq<u8>, start: int, end: int) -> bool {
    0 <= start <= end <= code.len()
        && end - start <= NSTO_MAX_GAP_BYTES as int
        && (forall|k: int| start <= k < end ==> spec_x86_gap_byte_valid(#[trigger] code[k]))
}

/// Valid bounded AArch64 code gap `[start, end)` (`end - start <= 15`, 4B-aligned, all `NOP`/`BRK #0`).
pub open spec fn spec_a64_code_gap_valid(code: Seq<u8>, start: int, end: int) -> bool {
    0 <= start <= end <= code.len()
        && end - start <= NSTO_MAX_GAP_BYTES as int
        && (end - start) % 4 == 0
        && (forall|w: int|
            0 <= w < (end - start) / 4 ==> #[trigger] spec_a64_gap_word_valid(code, start + w * 4))
}

/// Exact validity predicate for a single 4 KiB-aligned W^X RX artifact base region,
/// including overflow-free 4 KiB hardware W^X page rounding (`base + align_up_4k(code_len) <= u64::MAX`).
pub open spec fn spec_base_region_valid(r: NstoBaseRegion) -> bool {
    r.base_addr > 0u64
        && (r.base_addr as int) % (NSTO_WX_PAGE_SIZE_4K as int) == 0
        && r.code_len > 0u64
        && 1 <= r.entry_count
        && r.entry_count <= NSTO_MAX_ENTRIES
        && spec_nsto_trampoline_end(r.entry_count as int) <= r.code_len as int
        && (r.base_addr as int) + (r.code_len as int) <= u64::MAX as int
        && (r.base_addr as int) + spec_align_up_4k(r.code_len as int) <= u64::MAX as int
}

/// Exact byte-range disjointness between two W^X artifact regions.
pub open spec fn spec_base_regions_disjoint(a: NstoBaseRegion, b: NstoBaseRegion) -> bool {
    (a.base_addr as int) + (a.code_len as int) <= b.base_addr as int
        || (b.base_addr as int) + (b.code_len as int) <= a.base_addr as int
}

/// Complete `ArtifactBaseTable` W^X disjointness predicate for `K <= 64` regions.
pub open spec fn spec_base_table_disjoint_wx(regions: Seq<NstoBaseRegion>) -> bool {
    regions.len() <= NSTO_MAX_BASE_SLOTS as int
        && (forall|i: int| 0 <= i < regions.len() ==> spec_base_region_valid(#[trigger] regions[i]))
        && (forall|i: int, j: int|
            #![trigger regions[i], regions[j]]
            0 <= i < j < regions.len() ==> spec_base_regions_disjoint(regions[i], regions[j]))
}

/// Monotone contract subsumption for a single entry slot (`new_e ⊑ old_e`):
/// exact `contract_id` preservation, non-escalating `cap_mask`, non-widening `stack_bound_bytes`
/// (independent of `body_offset` and `body_len`).
pub open spec fn spec_entry_subsumes(new_e: NstoEntryRecord, old_e: NstoEntryRecord) -> bool {
    spec_contract_id_eq(new_e.contract_id, old_e.contract_id)
        && (new_e.cap_mask & !old_e.cap_mask) == 0u64
        && new_e.stack_bound_bytes <= old_e.stack_bound_bytes
}

/// Complete hot-swap monotone subsumption predicate (`c_new ⊑ c_old`):
/// `new_entries.len() >= old_entries.len()` and every pre-existing slot `i < old_entries.len()`
/// satisfies `spec_entry_subsumes(new_entries[i], old_entries[i])`.
pub open spec fn spec_nsto_hotswap_subsumes(
    new_entries: Seq<NstoEntryRecord>,
    old_entries: Seq<NstoEntryRecord>,
) -> bool {
    new_entries.len() >= old_entries.len()
        && (forall|i: int|
            0 <= i < old_entries.len() ==> spec_entry_subsumes(
                #[trigger] new_entries[i],
                #[trigger] old_entries[i],
            ))
}

/// Bit-vector lemma: `(a & !a) == 0` for all `u64` capability masks.
proof fn lemma_cap_mask_subsumption_reflexive_bv(a: u64)
    ensures
        (a & !a) == 0u64,
{
    assert((a & !a) == 0u64) by (bit_vector);
}

/// Bit-vector lemma: monotone capability attenuation `(c & !b) == 0 && (b & !a) == 0 ==> (c & !a) == 0`.
proof fn lemma_cap_mask_subsumption_transitive_bv(a: u64, b: u64, c: u64)
    requires
        (c & !b) == 0u64,
        (b & !a) == 0u64,
    ensures
        (c & !a) == 0u64,
{
    assert(((c & !b) == 0u64 && (b & !a) == 0u64) ==> (c & !a) == 0u64) by (bit_vector);
}

/// Bit-vector lemma: AArch64 `B <imm26>` instruction encoding roundtrips its opcode and `imm26`.
pub proof fn lemma_a64_b_encoding_roundtrip(imm26: u32)
    requires
        imm26 <= NSTO_A64_IMM26_MAX_FWD,
    ensures
        ((NSTO_A64_B_OPCODE_VAL | imm26) & NSTO_A64_B_OPCODE_MASK) == NSTO_A64_B_OPCODE_VAL,
        ((NSTO_A64_B_OPCODE_VAL | imm26) & NSTO_A64_IMM26_MASK) == imm26,
{
    assert(imm26 <= 0x01FF_FFFFu32 ==> (
        (((0x1400_0000u32 | imm26) & 0xFC00_0000u32) == 0x1400_0000u32)
            && (((0x1400_0000u32 | imm26) & 0x03FF_FFFFu32) == imm26)
    )) by (bit_vector);
}

/// Proof lemma: `NSTO` table end `48 + dep_count * 64 + entry_count * 64` is always
/// 16-byte aligned, equals `align_up_16(table_end)`, and is bounded by `266_288` bytes.
pub proof fn lemma_nsto_table_end_aligned16(dep_count: int, entry_count: int)
    requires
        0 <= dep_count <= NSTO_MAX_DEPS as int,
        1 <= entry_count <= NSTO_MAX_ENTRIES as int,
    ensures
        spec_nsto_table_end(dep_count, entry_count) % 16 == 0,
        spec_align_up_16(spec_nsto_table_end(dep_count, entry_count))
            == spec_nsto_table_end(dep_count, entry_count),
        spec_nsto_table_end(dep_count, entry_count) <= 266_288,
{
    let t = spec_nsto_table_end(dep_count, entry_count);
    let q = 3 + 4 * dep_count + 4 * entry_count;
    assert(t == 16 * q);
    assert(t % 16 == 0);
    assert((t + 15) / 16 == q);
    assert(spec_align_up_16(t) == t);
}

/// Proof lemma: a valid `NSTO` layout partitions `[0, total_len)` into five pairwise-disjoint
/// contiguous spans: header, dep table, entry table, alignment gap, and W^X RX code image.
pub proof fn lemma_nsto_layout_partition_disjoint(
    entry_count: u32,
    dep_count: u32,
    code_offset: u64,
    code_len: u64,
    total_len: u64,
)
    requires
        spec_nsto_layout_valid(entry_count, dep_count, code_offset, code_len, total_len),
    ensures
        forall|addr: int|
            #[trigger] spec_in_span_u64(addr, 0, total_len as int) <==> (
                spec_in_span_u64(addr, 0, NSTO_HEADER_BYTES as int)
                    || spec_in_span_u64(
                        addr,
                        NSTO_HEADER_BYTES as int,
                        spec_nsto_dep_table_end(dep_count as int),
                    )
                    || spec_in_span_u64(
                        addr,
                        spec_nsto_dep_table_end(dep_count as int),
                        spec_nsto_table_end(dep_count as int, entry_count as int),
                    )
                    || spec_in_span_u64(
                        addr,
                        spec_nsto_table_end(dep_count as int, entry_count as int),
                        code_offset as int,
                    )
                    || spec_in_span_u64(addr, code_offset as int, total_len as int)
            ),
        forall|addr: int|
            !(spec_in_span_u64(addr, 0, spec_nsto_table_end(dep_count as int, entry_count as int))
                && #[trigger] spec_in_span_u64(addr, code_offset as int, total_len as int)),
{
    lemma_nsto_table_end_aligned16(dep_count as int, entry_count as int);
}

/// Inductive lemma: adjacent `end[k] <= offset[k+1]` with positive body lengths implies
/// `end[i] <= offset[j]` for ALL `0 <= i < j < entries.len()`.
pub proof fn lemma_nsto_entries_increasing_pair_disjoint(
    entries: Seq<NstoEntryRecord>,
    i: int,
    j: int,
)
    requires
        forall|k: int| 0 <= k < entries.len() ==> (#[trigger] entries[k]).body_len > 0u32,
        spec_nsto_entries_strictly_increasing(entries),
        0 <= i < j < entries.len(),
    ensures
        (entries[i].body_offset as int) + (entries[i].body_len as int)
            <= entries[j].body_offset as int,
    decreases j - i,
{
    if j == i + 1 {
        assert((entries[i].body_offset as int) + (entries[i].body_len as int)
            <= entries[i + 1].body_offset as int);
    } else {
        lemma_nsto_entries_increasing_pair_disjoint(entries, i, j - 1);
        assert(entries[j - 1].body_len > 0u32);
        assert((entries[j - 1].body_offset as int) + (entries[j - 1].body_len as int)
            <= entries[j].body_offset as int);
    }
}

/// Proof lemma: a valid `NSTO` entry table guarantees pairwise disjointness between all
/// distinct function bodies AND disjointness of every function body from the trampoline vector.
pub proof fn lemma_nsto_trampolines_and_bodies_disjoint(
    entries: Seq<NstoEntryRecord>,
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
)
    requires
        spec_nsto_entry_table_valid(entries, tramp_end, code_len, isa_wire_id),
    ensures
        spec_nsto_entries_pairwise_disjoint(entries),
        forall|addr: int, i: int|
            0 <= i < entries.len() ==> !(
                #[trigger] spec_in_span_u64(addr, 0, tramp_end as int)
                    && #[trigger] spec_in_span_u64(
                        addr,
                        entries[i].body_offset as int,
                        (entries[i].body_offset as int) + (entries[i].body_len as int),
                    )
            ),
        forall|addr: int, i: int, j: int|
            0 <= i < entries.len() && 0 <= j < entries.len() && i != j ==> !(
                #[trigger] spec_in_span_u64(
                    addr,
                    entries[i].body_offset as int,
                    (entries[i].body_offset as int) + (entries[i].body_len as int),
                )
                    && #[trigger] spec_in_span_u64(
                        addr,
                        entries[j].body_offset as int,
                        (entries[j].body_offset as int) + (entries[j].body_len as int),
                    )
            ),
{
    assert forall|k: int| 0 <= k < entries.len() implies (#[trigger] entries[k]).body_len > 0u32 by {
        assert(spec_nsto_entry_standalone_valid(entries[k], k as u32, tramp_end, code_len, isa_wire_id));
    };
    assert forall|i: int, j: int| 0 <= i < j < entries.len() implies (
        ((#[trigger] entries[i]).body_offset as int) + (entries[i].body_len as int)
            <= (#[trigger] entries[j]).body_offset as int
    ) by {
        lemma_nsto_entries_increasing_pair_disjoint(entries, i, j);
    };
    assert forall|addr: int, i: int, j: int|
        0 <= i < entries.len() && 0 <= j < entries.len() && i != j implies !(
        #[trigger] spec_in_span_u64(
            addr,
            entries[i].body_offset as int,
            (entries[i].body_offset as int) + (entries[i].body_len as int),
        )
            && #[trigger] spec_in_span_u64(
                addr,
                entries[j].body_offset as int,
                (entries[j].body_offset as int) + (entries[j].body_len as int),
            )
    ) by {
        if i < j {
            lemma_nsto_entries_increasing_pair_disjoint(entries, i, j);
        } else {
            lemma_nsto_entries_increasing_pair_disjoint(entries, j, i);
        }
    };
}

/// Proof lemma: a valid x86-64 trampoline begins strictly with direct `0xE9` (never `0xFF`
/// indirect gadget), its signed `rel32` lands strictly at `body_offset < code.len()`,
/// and its trailing 3 bytes are all `0xCC` (`INT3`).
pub proof fn lemma_x86_trampoline_direct_target_and_no_indirect_gadget(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
)
    requires
        spec_x86_trampoline_valid(code, slot_idx, body_offset, entry_count),
    ensures
        code[(slot_idx as int) * 8] == NSTO_X86_JMP_REL32_OPCODE,
        code[(slot_idx as int) * 8] != NSTO_X86_INDIRECT_OPCODE,
        (slot_idx as int) * 8 + 5 + spec_u32_le(code, (slot_idx as int) * 8 + 1)
            == body_offset as int,
        0 < spec_u32_le(code, (slot_idx as int) * 8 + 1),
        spec_u32_le(code, (slot_idx as int) * 8 + 1) <= NSTO_X86_MAX_FWD_REL32 as int,
        (body_offset as int) < code.len(),
{
}

/// Proof lemma: a valid AArch64 trampoline decodes `B <imm26>` landing at 4-byte-aligned
/// `body_offset < code.len()` followed immediately by `BRK #0`.
pub proof fn lemma_a64_trampoline_direct_target_and_brk_guard(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
)
    requires
        spec_a64_trampoline_valid(code, slot_idx, body_offset, entry_count),
    ensures
        (body_offset as int) % 4 == 0,
        (slot_idx as int) * 8
            + (((spec_u32_le(code, (slot_idx as int) * 8) as u32) & NSTO_A64_IMM26_MASK) as int) * 4
            == body_offset as int,
        spec_u32_le(code, (slot_idx as int) * 8 + 4) == NSTO_A64_BRK0 as int,
        (body_offset as int) < code.len(),
{
    let slot_off = (slot_idx as int) * 8;
    let delta = (body_offset as int) - slot_off;
    assert(slot_off % 4 == 0);
    assert((body_offset as int) % 4 == 0);
    assert(delta % 4 == 0);
    assert((delta / 4) * 4 == delta);
}

/// Proof lemma: 4 KiB-aligned byte-disjoint base regions are ALSO disjoint after rounding
/// each region's exclusive end up to 4 KiB hardware W^X page boundaries.
pub proof fn lemma_base_table_4k_page_disjoint(a: NstoBaseRegion, b: NstoBaseRegion)
    requires
        spec_base_region_valid(a),
        spec_base_region_valid(b),
        spec_base_regions_disjoint(a, b),
    ensures
        spec_align_up_4k((a.base_addr as int) + (a.code_len as int)) <= b.base_addr as int
            || spec_align_up_4k((b.base_addr as int) + (b.code_len as int)) <= a.base_addr as int,
{
    if (a.base_addr as int) + (a.code_len as int) <= b.base_addr as int {
        let end_a = (a.base_addr as int) + (a.code_len as int);
        let qb = (b.base_addr as int) / 4096;
        assert(b.base_addr as int == qb * 4096);
        assert(end_a + 4095 <= qb * 4096 + 4095);
        assert((end_a + 4095) / 4096 <= qb);
        assert(spec_align_up_4k(end_a) <= b.base_addr as int);
    } else {
        let end_b = (b.base_addr as int) + (b.code_len as int);
        let qa = (a.base_addr as int) / 4096;
        assert(a.base_addr as int == qa * 4096);
        assert(end_b + 4095 <= qa * 4096 + 4095);
        assert((end_b + 4095) / 4096 <= qa);
        assert(spec_align_up_4k(end_b) <= a.base_addr as int);
    }
}

/// Proof lemma: for any valid base region `r` and slot `slot_idx < r.entry_count`, the
/// 8-byte trampoline address `[r.base_addr + slot_idx * 8, r.base_addr + slot_idx * 8 + 8)`
/// lies strictly within `[r.base_addr, r.base_addr + r.code_len)` without `u64` overflow.
pub proof fn lemma_base_slot_addr_in_region(r: NstoBaseRegion, slot_idx: u32)
    requires
        spec_base_region_valid(r),
        slot_idx < r.entry_count,
    ensures
        (r.base_addr as int) + (slot_idx as int) * 8 + 8 <= (r.base_addr as int) + (r.code_len as int),
        (r.base_addr as int) + (slot_idx as int) * 8 + 8 <= u64::MAX as int,
        forall|addr: int|
            #[trigger] spec_in_span_u64(
                addr,
                (r.base_addr as int) + (slot_idx as int) * 8,
                (r.base_addr as int) + (slot_idx as int) * 8 + 8,
            ) ==> spec_in_span_u64(
                addr,
                r.base_addr as int,
                (r.base_addr as int) + (r.code_len as int),
            ),
{
}

/// Proof lemma: hot-swap monotone subsumption is reflexive (`c ⊑ c`).
pub proof fn lemma_hotswap_subsumption_reflexive(entries: Seq<NstoEntryRecord>)
    ensures
        spec_nsto_hotswap_subsumes(entries, entries),
{
    assert forall|i: int| 0 <= i < entries.len() implies spec_entry_subsumes(
        #[trigger] entries[i],
        #[trigger] entries[i],
    ) by {
        lemma_cap_mask_subsumption_reflexive_bv(entries[i].cap_mask);
    };
}

/// Proof lemma: hot-swap monotone subsumption is transitive (`c ⊑ b && b ⊑ a ==> c ⊑ a`).
pub proof fn lemma_hotswap_subsumption_transitive(
    c_entries: Seq<NstoEntryRecord>,
    b_entries: Seq<NstoEntryRecord>,
    a_entries: Seq<NstoEntryRecord>,
)
    requires
        spec_nsto_hotswap_subsumes(c_entries, b_entries),
        spec_nsto_hotswap_subsumes(b_entries, a_entries),
    ensures
        spec_nsto_hotswap_subsumes(c_entries, a_entries),
{
    assert forall|i: int| 0 <= i < a_entries.len() implies spec_entry_subsumes(
        #[trigger] c_entries[i],
        #[trigger] a_entries[i],
    ) by {
        assert(spec_entry_subsumes(b_entries[i], a_entries[i]));
        assert(spec_entry_subsumes(c_entries[i], b_entries[i]));
        lemma_cap_mask_subsumption_transitive_bv(
            a_entries[i].cap_mask,
            b_entries[i].cap_mask,
            c_entries[i].cap_mask,
        );
    };
}

/// Exact decoded 64-byte `NSTO` v1 dependency table record at byte offset `off`.
pub open spec fn spec_nsto_dep_record_at(bytes: Seq<u8>, off: int) -> NstoDepRecordCore {
    NstoDepRecordCore {
        dep_artifact_blake3: spec_contract_id_at(bytes, off),
        dep_abi_id: spec_contract_id_at(bytes, off + 32),
    }
}

/// Exact predicate asserting `dep` remains admitted in `table_slots` after `slot_idx`
/// is atomically overwritten from `old_key` to `new_key` (`[P3-14]`).
pub open spec fn spec_dep_present_after_hotswap(
    dep: ContractId256,
    slot_idx: int,
    old_key: ContractId256,
    new_key: ContractId256,
    table_slots: Seq<ContractId256>,
) -> bool {
    exists|s: int| #![trigger table_slots[s]]
        0 <= s < table_slots.len()
        && spec_contract_id_eq(table_slots[s], dep)
        && (s != slot_idx || spec_contract_id_eq(old_key, new_key))
}

/// Complete hot-swap non-self-eviction predicate across all `new_deps` (`[P3-14]`).
pub open spec fn spec_hotswap_deps_not_evicted(
    slot_idx: int,
    old_key: ContractId256,
    new_key: ContractId256,
    new_deps: Seq<ContractId256>,
    table_slots: Seq<ContractId256>,
) -> bool {
    0 <= slot_idx < table_slots.len()
        && spec_contract_id_eq(table_slots[slot_idx], old_key)
        && forall|d: int| #![trigger new_deps[d]]
            0 <= d < new_deps.len() ==>
                spec_dep_present_after_hotswap(
                    new_deps[d],
                    slot_idx,
                    old_key,
                    new_key,
                    table_slots,
                )
}

/// Directed edge membership predicate `(u -> v)` in `(edge_from, edge_to)`.
pub open spec fn spec_is_directed_edge(
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    u: usize,
    v: usize,
) -> bool {
    edge_from.len() == edge_to.len()
        && exists|e: int| #![trigger edge_from[e], edge_to[e]]
            0 <= e < edge_from.len() && edge_from[e] == u && edge_to[e] == v
}

/// Valid directed path of `path.len() >= 2` vertices in `(edge_from, edge_to)`.
pub open spec fn spec_is_directed_path(
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    path: Seq<usize>,
) -> bool {
    path.len() >= 2
        && forall|k: int| #![trigger path[k]]
            0 <= k < path.len() - 1 ==>
                spec_is_directed_edge(edge_from, edge_to, path[k], path[k + 1])
}

/// Strict topological rank witness predicate proving acyclicity of `(edge_from, edge_to)`:
/// every edge `(u -> v)` satisfies `u < num_nodes`, `v < num_nodes`, and `ranks[u] < ranks[v]`.
pub open spec fn spec_topological_rank_valid(
    num_nodes: int,
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    ranks: Seq<usize>,
) -> bool {
    edge_from.len() == edge_to.len()
        && ranks.len() >= num_nodes
        && forall|e: int| #![trigger edge_from[e], edge_to[e]]
            0 <= e < edge_from.len() ==>
                (edge_from[e] as int) < num_nodes
                && (edge_to[e] as int) < num_nodes
                && ranks[edge_from[e] as int] < ranks[edge_to[e] as int]
}

/// Proof lemma: any strict topological rank assignment proves that NO directed cycle
/// of any length `>= 1` (including self-loops) can exist in `(edge_from, edge_to)` (`[P2-8]`, `[P3-9]`).
pub proof fn lemma_topological_rank_implies_no_directed_cycle(
    num_nodes: int,
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    ranks: Seq<usize>,
    path: Seq<usize>,
)
    requires
        spec_topological_rank_valid(num_nodes, edge_from, edge_to, ranks),
        spec_is_directed_path(edge_from, edge_to, path),
    ensures
        (path[0] as int) < num_nodes,
        (path.last() as int) < num_nodes,
        ranks[path[0] as int] < ranks[path.last() as int],
        path[0] != path.last(),
    decreases path.len(),
{
    assert(spec_is_directed_edge(edge_from, edge_to, path[0], path[1]));
    let e0 = choose|e: int| 0 <= e < edge_from.len() && edge_from[e] == path[0] && edge_to[e] == path[1];
    assert((edge_from[e0] as int) < num_nodes);
    assert((edge_to[e0] as int) < num_nodes);
    assert(ranks[path[0] as int] < ranks[path[1] as int]);
    if path.len() > 2 {
        let tail = path.skip(1);
        assert(tail.len() == path.len() - 1);
        assert(tail[0] == path[1]);
        assert(tail.last() == path.last());
        assert forall|k: int| 0 <= k < tail.len() - 1 implies
            spec_is_directed_edge(edge_from, edge_to, #[trigger] tail[k], tail[k + 1])
        by {
            assert(tail[k] == path[k + 1]);
            assert(tail[k + 1] == path[k + 2]);
            assert(spec_is_directed_edge(edge_from, edge_to, path[k + 1], path[k + 2]));
        };
        lemma_topological_rank_implies_no_directed_cycle(num_nodes, edge_from, edge_to, ranks, tail);
    }
}

} // verus!

/// Overflow-free 16-byte align-up for `u64` offsets.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(aligned) => {
                    (v as int) + 15 <= u64::MAX as int
                        && aligned as int == spec_align_up_16(v as int)
                        && (aligned as int) % 16 == 0
                        && v <= aligned
                        && (aligned as int) - (v as int) <= 15
                },
                Err(NstoCoreError::LayoutOverflow) => (v as int) + 15 > u64::MAX as int,
                Err(_) => false,
            },
    )
)]
pub fn align_up_16_u64(v: u64) -> Result<u64, NstoCoreError> {
    let bumped = match v.checked_add(15u64) {
        Some(x) => x,
        None => return Err(NstoCoreError::LayoutOverflow),
    };
    let q = bumped / 16u64;
    Ok(q * 16u64)
}

/// Verus-verified little-endian 256-bit `contract_id` reader at `bytes[off..off + 32]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(cid) => {
                    (off as int) + 32 <= bytes@.len()
                        && cid == spec_contract_id_at(bytes@, off as int)
                },
                None => (off as int) + 32 > bytes@.len(),
            },
    )
)]
pub fn parse_contract_id256(bytes: &[u8], off: usize) -> Option<ContractId256> {
    if bytes.len() < 32usize || off > bytes.len() - 32usize {
        return None;
    }
    let w0 = read_u64_le(bytes, off)?;
    let w1 = read_u64_le(bytes, off + 8)?;
    let w2 = read_u64_le(bytes, off + 16)?;
    let w3 = read_u64_le(bytes, off + 24)?;
    Some(ContractId256 { w0, w1, w2, w3 })
}

/// Verus-verified exact equality predicate for two 256-bit `ContractId256` values.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_contract_id_eq(a, b),
    )
)]
pub fn contract_id256_eq(a: ContractId256, b: ContractId256) -> bool {
    a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3
}

/// Verus-verified `NSTO` v1 layout-bounds validator proving overflow-free table end,
/// exact 16-byte alignment (`code_offset == align_up(48 + dep_count * 64 + entry_count * 64, 16)`),
/// trampoline capacity (`code_len >= entry_count * 8`), and exact total-length exhaustion
/// (`code_offset + code_len == total_len`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nsto_layout_valid(
                entry_count,
                dep_count,
                code_offset,
                code_len,
                total_len,
            ),
            match res {
                Ok(layout) => {
                    spec_nsto_layout_valid(entry_count, dep_count, code_offset, code_len, total_len)
                        && layout.dep_table_offset == NSTO_HEADER_BYTES as u64
                        && layout.dep_table_end as int == spec_nsto_dep_table_end(dep_count as int)
                        && layout.entry_table_offset == layout.dep_table_end
                        && layout.table_end as int
                            == spec_nsto_table_end(dep_count as int, entry_count as int)
                        && layout.code_offset == code_offset
                        && (layout.code_offset as int) % (NSTO_CODE_ALIGN as int) == 0
                        && layout.code_len == code_len
                        && layout.trampoline_end as int
                            == spec_nsto_trampoline_end(entry_count as int)
                        && layout.total_len == total_len
                        && layout.total_len <= NSTO_MAX_FILE_BYTES
                },
                Err(NstoCoreError::ZeroEntries) => entry_count == 0u32,
                Err(NstoCoreError::EntryCountExceedsMax) => entry_count > NSTO_MAX_ENTRIES,
                Err(NstoCoreError::DepCountExceedsMax) => dep_count > NSTO_MAX_DEPS,
                Err(NstoCoreError::FileTooLarge) => total_len > NSTO_MAX_FILE_BYTES,
                Err(NstoCoreError::CodeOffsetMismatch) => {
                    1 <= entry_count
                        && entry_count <= NSTO_MAX_ENTRIES
                        && dep_count <= NSTO_MAX_DEPS
                        && total_len <= NSTO_MAX_FILE_BYTES
                        && (code_offset as int)
                            != spec_align_up_16(spec_nsto_table_end(dep_count as int, entry_count as int))
                },
                Err(NstoCoreError::CodeTooShortForTrampolines) => {
                    (code_len as int) < spec_nsto_trampoline_end(entry_count as int)
                },
                Err(NstoCoreError::LayoutOverflow) => {
                    (code_offset as int) + (code_len as int) > u64::MAX as int
                },
                Err(NstoCoreError::TotalLenMismatch) => {
                    (code_offset as int) + (code_len as int) <= u64::MAX as int
                        && (code_offset as int) + (code_len as int) != total_len as int
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_nsto_layout_bounds(
    entry_count: u32,
    dep_count: u32,
    code_offset: u64,
    code_len: u64,
    total_len: u64,
) -> Result<ValidatedNstoLayout, NstoCoreError> {
    if entry_count == 0u32 {
        return Err(NstoCoreError::ZeroEntries);
    }
    if entry_count > NSTO_MAX_ENTRIES {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    if dep_count > NSTO_MAX_DEPS {
        return Err(NstoCoreError::DepCountExceedsMax);
    }
    if total_len > NSTO_MAX_FILE_BYTES {
        return Err(NstoCoreError::FileTooLarge);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(NSTO_HEADER_BYTES == 48usize);
        assert(NSTO_DEP_RECORD_BYTES == 64usize);
        assert(NSTO_ENTRY_RECORD_BYTES == 64usize);
        assert(NSTO_TRAMPOLINE_STRIDE == 8u32);
    }
    let dep_table_offset: u64 = NSTO_HEADER_BYTES as u64;
    let dep_table_end: u64 = dep_table_offset + (dep_count as u64) * 64u64;
    let table_end: u64 = dep_table_end + (entry_count as u64) * 64u64;
    let expected_code_offset = align_up_16_u64(table_end)?;
    if code_offset != expected_code_offset {
        return Err(NstoCoreError::CodeOffsetMismatch);
    }
    let trampoline_end: u64 = (entry_count as u64) * 8u64;
    if code_len < trampoline_end {
        return Err(NstoCoreError::CodeTooShortForTrampolines);
    }
    let computed_total = match code_offset.checked_add(code_len) {
        Some(v) => v,
        None => return Err(NstoCoreError::LayoutOverflow),
    };
    if computed_total != total_len {
        return Err(NstoCoreError::TotalLenMismatch);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nsto_table_end_aligned16(dep_count as int, entry_count as int);
        lemma_nsto_layout_partition_disjoint(
            entry_count,
            dep_count,
            code_offset,
            code_len,
            total_len,
        );
    }
    Ok(ValidatedNstoLayout {
        dep_table_offset,
        dep_table_end,
        entry_table_offset: dep_table_end,
        table_end,
        code_offset,
        code_len,
        trampoline_end,
        total_len,
    })
}

/// Verus-verified `NSTO` v1 48-byte fixed header parser and layout validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nsto_header_valid(bytes@),
            match res {
                Ok(hdr) => {
                    spec_nsto_header_valid(bytes@)
                        && hdr.version == NSTO_VERSION
                        && hdr.flags == 0u32
                        && spec_nsto_isa_valid(hdr.isa_wire_id)
                        && hdr.isa_wire_id as int == spec_u32_le(bytes@, 16)
                        && hdr.entry_count as int == spec_u32_le(bytes@, 20)
                        && hdr.dep_count as int == spec_u32_le(bytes@, 24)
                        && hdr.trampoline_stride == NSTO_TRAMPOLINE_STRIDE
                        && hdr.code_offset as int == spec_u64_le(bytes@, 32)
                        && hdr.code_len as int == spec_u64_le(bytes@, 40)
                        && hdr.table_end as int
                            == spec_nsto_table_end(hdr.dep_count as int, hdr.entry_count as int)
                        && hdr.trampoline_end as int
                            == spec_nsto_trampoline_end(hdr.entry_count as int)
                        && (hdr.code_offset as int) + (hdr.code_len as int) == bytes@.len()
                        && bytes@.len() <= NSTO_MAX_FILE_BYTES as int
                        && (hdr.isa_wire_id != NSTO_ISA_AARCH64_NEON
                            || (hdr.code_len as int) % 4 == 0)
                },
                Err(_) => !spec_nsto_header_valid(bytes@),
            },
    )
)]
pub fn parse_nsto_header(bytes: &[u8]) -> Result<ValidatedNstoHeader, NstoCoreError> {
    if bytes.len() < NSTO_HEADER_BYTES {
        return Err(NstoCoreError::TruncatedHeader);
    }
    if (bytes.len() as u64) > NSTO_MAX_FILE_BYTES {
        return Err(NstoCoreError::FileTooLarge);
    }
    if bytes[0] != 0x4eu8
        || bytes[1] != 0x53u8
        || bytes[2] != 0x54u8
        || bytes[3] != 0x4fu8
        || bytes[4] != 0x01u8
        || bytes[5] != 0x00u8
        || bytes[6] != 0x00u8
        || bytes[7] != 0x00u8
    {
        return Err(NstoCoreError::BadMagic);
    }
    let version = match read_u32_le(bytes, 8) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    if version != NSTO_VERSION {
        return Err(NstoCoreError::UnsupportedVersion);
    }
    let flags = match read_u32_le(bytes, 12) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    if flags != 0u32 {
        return Err(NstoCoreError::NonZeroFlags);
    }
    let isa_wire_id = match read_u32_le(bytes, 16) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    if isa_wire_id != NSTO_ISA_X86_64_BASELINE && isa_wire_id != NSTO_ISA_AARCH64_NEON {
        return Err(NstoCoreError::UnsupportedIsa);
    }
    let entry_count = match read_u32_le(bytes, 20) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    let dep_count = match read_u32_le(bytes, 24) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    let trampoline_stride = match read_u32_le(bytes, 28) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    if trampoline_stride != NSTO_TRAMPOLINE_STRIDE {
        return Err(NstoCoreError::BadTrampolineStride);
    }
    let code_offset = match read_u64_le(bytes, 32) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    let code_len = match read_u64_le(bytes, 40) {
        Some(v) => v,
        None => return Err(NstoCoreError::TruncatedHeader),
    };
    if isa_wire_id == NSTO_ISA_AARCH64_NEON && (code_len % 4u64 != 0u64) {
        return Err(NstoCoreError::BadCodeAlignment);
    }
    let layout = validate_nsto_layout_bounds(
        entry_count,
        dep_count,
        code_offset,
        code_len,
        bytes.len() as u64,
    )?;
    Ok(ValidatedNstoHeader {
        version,
        flags,
        isa_wire_id,
        entry_count,
        dep_count,
        trampoline_stride,
        code_offset,
        code_len,
        table_end: layout.table_end,
        trampoline_end: layout.trampoline_end,
    })
}

/// Verus-verified 64-byte `NSTO` v1 entry table record parser at byte offset `off`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(rec) => {
                    (off as int) + (NSTO_ENTRY_RECORD_BYTES as int) <= bytes@.len()
                        && rec.contract_id == spec_contract_id_at(bytes@, off as int)
                        && rec.slot_index as int == spec_u32_le(bytes@, (off as int) + 32)
                        && rec.body_offset as int == spec_u32_le(bytes@, (off as int) + 36)
                        && rec.body_len as int == spec_u32_le(bytes@, (off as int) + 40)
                        && rec.stack_bound_bytes as int == spec_u32_le(bytes@, (off as int) + 44)
                        && rec.cap_mask as int == spec_u64_le(bytes@, (off as int) + 48)
                        && rec.reserved as int == spec_u64_le(bytes@, (off as int) + 56)
                },
                Err(NstoCoreError::EntryOutOfBounds) => {
                    (off as int) + (NSTO_ENTRY_RECORD_BYTES as int) > bytes@.len()
                },
                Err(_) => false,
            },
    )
)]
pub fn parse_nsto_entry_record(bytes: &[u8], off: usize) -> Result<NstoEntryRecord, NstoCoreError> {
    if bytes.len() < NSTO_ENTRY_RECORD_BYTES || off > bytes.len() - NSTO_ENTRY_RECORD_BYTES {
        return Err(NstoCoreError::EntryOutOfBounds);
    }
    let contract_id = match parse_contract_id256(bytes, off) {
        Some(c) => c,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let slot_index = match read_u32_le(bytes, off + 32) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let body_offset = match read_u32_le(bytes, off + 36) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let body_len = match read_u32_le(bytes, off + 40) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let stack_bound_bytes = match read_u32_le(bytes, off + 44) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let cap_mask = match read_u64_le(bytes, off + 48) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    let reserved = match read_u64_le(bytes, off + 56) {
        Some(v) => v,
        None => return Err(NstoCoreError::EntryOutOfBounds),
    };
    Ok(NstoEntryRecord {
        contract_id,
        slot_index,
        body_offset,
        body_len,
        stack_bound_bytes,
        cap_mask,
        reserved,
    })
}

/// Verus-verified single `NSTO` v1 entry record validator proving `reserved == 0`,
/// `slot_index == idx`, `body_offset >= tramp_end`, strictly ascending disjointness
/// (`body_offset >= prev_end`), bounded inter-body gap (`<= 15 B`), AArch64 4-byte
/// alignment, and overflow-free `body_offset + body_len <= code_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nsto_entry_valid(
                entry,
                idx,
                tramp_end,
                code_len,
                isa_wire_id,
                prev_end,
            ),
            match res {
                Ok(body_end) => {
                    spec_nsto_entry_valid(entry, idx, tramp_end, code_len, isa_wire_id, prev_end)
                        && body_end as int == (entry.body_offset as int) + (entry.body_len as int)
                        && body_end <= code_len
                },
                Err(_) => !spec_nsto_entry_valid(
                    entry,
                    idx,
                    tramp_end,
                    code_len,
                    isa_wire_id,
                    prev_end,
                ),
            },
    )
)]
pub fn validate_nsto_entry_record(
    entry: NstoEntryRecord,
    idx: u32,
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
    prev_end: u64,
) -> Result<u64, NstoCoreError> {
    if entry.reserved != 0u64 {
        return Err(NstoCoreError::NonZeroEntryReserved);
    }
    if entry.slot_index != idx {
        return Err(NstoCoreError::SlotIndexMismatch);
    }
    if entry.body_len == 0u32 {
        return Err(NstoCoreError::EmptyBody);
    }
    let body_off: u64 = entry.body_offset as u64;
    if body_off < tramp_end {
        return Err(NstoCoreError::BodyBeforeTrampolines);
    }
    if body_off < prev_end {
        return Err(NstoCoreError::BodyOrderOrOverlap);
    }
    if body_off - prev_end > NSTO_MAX_GAP_BYTES {
        return Err(NstoCoreError::BodyGapExceedsMax);
    }
    if isa_wire_id == NSTO_ISA_AARCH64_NEON
        && (entry.body_offset % 4u32 != 0u32 || entry.body_len % 4u32 != 0u32)
    {
        return Err(NstoCoreError::BadBodyAlignment);
    }
    let body_end: u64 = body_off + (entry.body_len as u64);
    if body_end > code_len {
        return Err(NstoCoreError::BodyOutOfBounds);
    }
    Ok(body_end)
}

/// Verus-verified `NSTO` v1 entry table validator proving every entry record satisfies
/// `spec_nsto_entry_valid`, all function bodies are pairwise disjoint and disjoint from
/// the trampoline vector, and the trailing gap `code_len - last_end <= 15`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nsto_entry_table_valid(entries@, tramp_end, code_len, isa_wire_id),
            match res {
                Ok(last_end) => {
                    spec_nsto_entry_table_valid(entries@, tramp_end, code_len, isa_wire_id)
                        && spec_nsto_entries_pairwise_disjoint(entries@)
                        && last_end as int
                            == (entries@.last().body_offset as int)
                                + (entries@.last().body_len as int)
                        && last_end <= code_len
                        && (code_len as int) - (last_end as int) <= NSTO_MAX_GAP_BYTES as int
                },
                Err(_) => !spec_nsto_entry_table_valid(entries@, tramp_end, code_len, isa_wire_id),
            },
    )
)]
pub fn validate_nsto_entry_table(
    entries: &[NstoEntryRecord],
    tramp_end: u64,
    code_len: u64,
    isa_wire_id: u32,
) -> Result<u64, NstoCoreError> {
    if entries.is_empty() {
        return Err(NstoCoreError::ZeroEntries);
    }
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    if isa_wire_id != NSTO_ISA_X86_64_BASELINE && isa_wire_id != NSTO_ISA_AARCH64_NEON {
        return Err(NstoCoreError::UnsupportedIsa);
    }
    if isa_wire_id == NSTO_ISA_AARCH64_NEON && (code_len % 4u64 != 0u64) {
        return Err(NstoCoreError::BadCodeAlignment);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(NSTO_TRAMPOLINE_STRIDE == 8u32);
    }
    let expected_tramp_end: u64 = (entries.len() as u64) * 8u64;
    if tramp_end != expected_tramp_end {
        return Err(NstoCoreError::BadTrampolineStride);
    }
    if tramp_end > code_len {
        return Err(NstoCoreError::CodeTooShortForTrampolines);
    }
    let mut prev_end: u64 = tramp_end;
    let mut idx: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= entries.len() <= NSTO_MAX_ENTRIES as int,
            spec_nsto_isa_valid(isa_wire_id),
            isa_wire_id != NSTO_ISA_AARCH64_NEON || (code_len as int) % 4 == 0,
            tramp_end as int == spec_nsto_trampoline_end(entries.len() as int),
            tramp_end <= code_len,
            idx <= entries.len(),
            tramp_end <= prev_end <= code_len,
            idx == 0 ==> prev_end == tramp_end,
            idx > 0 ==> prev_end as int
                == (entries@[(idx - 1) as int].body_offset as int)
                    + (entries@[(idx - 1) as int].body_len as int),
            idx > 0 ==> (entries@[0].body_offset as int) - (tramp_end as int)
                <= NSTO_MAX_GAP_BYTES as int,
            forall|k: int|
                0 <= k < idx as int ==> spec_nsto_entry_standalone_valid(
                    #[trigger] entries@[k],
                    k as u32,
                    tramp_end,
                    code_len,
                    isa_wire_id,
                ),
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < idx as int ==> (
                    ((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int)
                        <= (#[trigger] entries@[k1]).body_offset as int
                ),
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < idx as int ==> (
                    ((#[trigger] entries@[k1]).body_offset as int)
                        - (((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int))
                        <= NSTO_MAX_GAP_BYTES as int
                ),
        decreases entries.len() - idx,
    ))]
    while idx < entries.len() {
        let end = match validate_nsto_entry_record(
            entries[idx],
            idx as u32,
            tramp_end,
            code_len,
            isa_wire_id,
            prev_end,
        ) {
            Ok(v) => v,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if idx > 0 {
                        assert((entries@[(idx - 1) as int].body_offset as int)
                            + (entries@[(idx - 1) as int].body_len as int)
                            == prev_end as int);
                    }
                    assert(!spec_nsto_entry_table_valid(entries@, tramp_end, code_len, isa_wire_id));
                }
                return Err(e);
            }
        };
        prev_end = end;
        idx = idx + 1;
    }

    if code_len - prev_end > NSTO_MAX_GAP_BYTES {
        return Err(NstoCoreError::BodyGapExceedsMax);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_nsto_trampolines_and_bodies_disjoint(entries@, tramp_end, code_len, isa_wire_id);
    }
    Ok(prev_end)
}

/// Verus-verified pairwise uniqueness checker for `NSTO` entry `contract_id`s
/// across all valid entry counts up to `NSTO_MAX_ENTRIES` (`4096`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                entries@.len() <= NSTO_MAX_ENTRIES as int
                    && spec_nsto_contract_ids_unique(entries@)
            ),
            match res {
                Ok(()) => {
                    entries@.len() <= NSTO_MAX_ENTRIES as int
                        && spec_nsto_contract_ids_unique(entries@)
                },
                Err(NstoCoreError::EntryCountExceedsMax) => {
                    entries@.len() > NSTO_MAX_ENTRIES as int
                },
                Err(NstoCoreError::DuplicateContractId) => {
                    entries@.len() <= NSTO_MAX_ENTRIES as int
                        && !spec_nsto_contract_ids_unique(entries@)
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_nsto_contract_ids_unique(
    entries: &[NstoEntryRecord],
) -> Result<(), NstoCoreError> {
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entries.len() <= NSTO_MAX_ENTRIES as int,
            i <= entries.len(),
            forall|a: int, b: int|
                #![trigger entries@[a], entries@[b]]
                0 <= a < b < i as int ==> !spec_contract_id_eq(entries@[a].contract_id, entries@[b].contract_id),
        decreases entries.len() - i,
    ))]
    while i < entries.len() {
        let cur = entries[i].contract_id;
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entries.len() <= NSTO_MAX_ENTRIES as int,
                j <= i,
                i < entries.len(),
                cur == entries@[i as int].contract_id,
                forall|a: int|
                    0 <= a < j as int ==> !spec_contract_id_eq((#[trigger] entries@[a]).contract_id, cur),
            decreases i - j,
        ))]
        while j < i {
            if contract_id256_eq(entries[j].contract_id, cur) {
                return Err(NstoCoreError::DuplicateContractId);
            }
            j = j + 1;
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified x86-64 8-byte entry trampoline validator:
/// proves `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]` at `slot_idx * 8` jumps directly
/// to `body_offset` (`(slot_idx * 8 + 5) + rel32 == body_offset`) with zero indirect gadgets.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_x86_trampoline_valid(code@, slot_idx, body_offset, entry_count),
            match res {
                Ok(rel32) => {
                    spec_x86_trampoline_valid(code@, slot_idx, body_offset, entry_count)
                        && (slot_idx as int) * 8 + 5 + (rel32 as int) == body_offset as int
                        && code@[(slot_idx as int) * 8] == NSTO_X86_JMP_REL32_OPCODE
                        && code@[(slot_idx as int) * 8] != NSTO_X86_INDIRECT_OPCODE
                },
                Err(_) => !spec_x86_trampoline_valid(code@, slot_idx, body_offset, entry_count),
            },
    )
)]
pub fn validate_x86_trampoline_jmp_rel32(
    code: &[u8],
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> Result<u32, NstoCoreError> {
    if entry_count == 0u32 || entry_count > NSTO_MAX_ENTRIES || slot_idx >= entry_count {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(NSTO_MAX_ENTRIES == 4096u32);
        assert(NSTO_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end_u64: u64 = (entry_count as u64) * 8u64;
    let slot_off_u64: u64 = (slot_idx as u64) * 8u64;
    if tramp_end_u64 > code.len() as u64 {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    let body_off_u64: u64 = body_offset as u64;
    if body_off_u64 < tramp_end_u64 {
        return Err(NstoCoreError::BodyBeforeTrampolines);
    }
    if body_off_u64 >= code.len() as u64 {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    let next_rip: u64 = slot_off_u64 + 5u64;
    let delta: u64 = body_off_u64 - next_rip;
    if delta > NSTO_X86_MAX_FWD_REL32 {
        return Err(NstoCoreError::TrampolineDisplacementOverflow);
    }
    let slot_off: usize = slot_off_u64 as usize;
    if code[slot_off] != NSTO_X86_JMP_REL32_OPCODE {
        return Err(NstoCoreError::BadTrampolineOpcode);
    }
    let rel32 = match read_u32_le(code, slot_off + 1) {
        Some(v) => v,
        None => return Err(NstoCoreError::TrampolineOutOfBounds),
    };
    if rel32 != delta as u32 {
        return Err(NstoCoreError::TrampolineTargetMismatch);
    }
    if code[slot_off + 5] != NSTO_X86_INT3
        || code[slot_off + 6] != NSTO_X86_INT3
        || code[slot_off + 7] != NSTO_X86_INT3
    {
        return Err(NstoCoreError::BadTrampolinePadding);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_x86_trampoline_direct_target_and_no_indirect_gadget(
            code@,
            slot_idx,
            body_offset,
            entry_count,
        );
    }
    Ok(rel32)
}

/// Verus-verified AArch64 8-byte entry trampoline validator:
/// proves `[B <body_offset - slot_off>, BRK #0]` at `slot_idx * 8` branches directly to
/// 4-byte-aligned `body_offset` and traps any fall-through with `BRK #0`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_a64_trampoline_valid(code@, slot_idx, body_offset, entry_count),
            match res {
                Ok(imm26) => {
                    spec_a64_trampoline_valid(code@, slot_idx, body_offset, entry_count)
                        && (slot_idx as int) * 8 + (imm26 as int) * 4 == body_offset as int
                        && imm26 <= NSTO_A64_IMM26_MAX_FWD
                },
                Err(_) => !spec_a64_trampoline_valid(code@, slot_idx, body_offset, entry_count),
            },
    )
)]
pub fn validate_a64_trampoline_b_imm26(
    code: &[u8],
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> Result<u32, NstoCoreError> {
    if entry_count == 0u32 || entry_count > NSTO_MAX_ENTRIES || slot_idx >= entry_count {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(NSTO_MAX_ENTRIES == 4096u32);
        assert(NSTO_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end_u64: u64 = (entry_count as u64) * 8u64;
    let slot_off_u64: u64 = (slot_idx as u64) * 8u64;
    if tramp_end_u64 > code.len() as u64 {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    let body_off_u64: u64 = body_offset as u64;
    if body_off_u64 < tramp_end_u64 {
        return Err(NstoCoreError::BodyBeforeTrampolines);
    }
    if body_off_u64 >= code.len() as u64 {
        return Err(NstoCoreError::TrampolineOutOfBounds);
    }
    if body_offset % 4u32 != 0u32 {
        return Err(NstoCoreError::BadBodyAlignment);
    }
    let delta: u64 = body_off_u64 - slot_off_u64;
    let imm26_expected: u64 = delta / 4u64;
    if imm26_expected > NSTO_A64_IMM26_MAX_FWD as u64 {
        return Err(NstoCoreError::TrampolineDisplacementOverflow);
    }
    let slot_off: usize = slot_off_u64 as usize;
    let insn0 = match read_u32_le(code, slot_off) {
        Some(v) => v,
        None => return Err(NstoCoreError::TrampolineOutOfBounds),
    };
    if (insn0 & NSTO_A64_B_OPCODE_MASK) != NSTO_A64_B_OPCODE_VAL {
        return Err(NstoCoreError::BadTrampolineOpcode);
    }
    let imm26: u32 = insn0 & NSTO_A64_IMM26_MASK;
    if imm26 != imm26_expected as u32 {
        return Err(NstoCoreError::TrampolineTargetMismatch);
    }
    let insn1 = match read_u32_le(code, slot_off + 4) {
        Some(v) => v,
        None => return Err(NstoCoreError::TrampolineOutOfBounds),
    };
    if insn1 != NSTO_A64_BRK0 {
        return Err(NstoCoreError::BadTrampolinePadding);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_a64_trampoline_direct_target_and_brk_guard(
            code@,
            slot_idx,
            body_offset,
            entry_count,
        );
    }
    Ok(imm26)
}

/// Verus-verified validator across the entire `NSTO` v1 trampoline vector (`0..entries.len()`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                1 <= entries@.len()
                    && entries@.len() <= NSTO_MAX_ENTRIES as int
                    && spec_nsto_isa_valid(isa_wire_id)
                    && (forall|i: int|
                        0 <= i < entries@.len() ==> (
                            if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
                                spec_x86_trampoline_valid(
                                    code@,
                                    i as u32,
                                    (#[trigger] entries@[i]).body_offset,
                                    entries@.len() as u32,
                                )
                            } else {
                                spec_a64_trampoline_valid(
                                    code@,
                                    i as u32,
                                    (#[trigger] entries@[i]).body_offset,
                                    entries@.len() as u32,
                                )
                            }
                        ))
            ),
    )
)]
pub fn validate_nsto_trampolines(
    code: &[u8],
    entries: &[NstoEntryRecord],
    isa_wire_id: u32,
) -> Result<(), NstoCoreError> {
    if entries.is_empty() {
        return Err(NstoCoreError::ZeroEntries);
    }
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    if isa_wire_id != NSTO_ISA_X86_64_BASELINE && isa_wire_id != NSTO_ISA_AARCH64_NEON {
        return Err(NstoCoreError::UnsupportedIsa);
    }
    let entry_count = entries.len() as u32;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= entries.len() <= NSTO_MAX_ENTRIES as int,
            entry_count as int == entries.len(),
            spec_nsto_isa_valid(isa_wire_id),
            i <= entries.len(),
            forall|k: int|
                0 <= k < i as int ==> (
                    if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
                        spec_x86_trampoline_valid(
                            code@,
                            k as u32,
                            (#[trigger] entries@[k]).body_offset,
                            entry_count,
                        )
                    } else {
                        spec_a64_trampoline_valid(
                            code@,
                            k as u32,
                            (#[trigger] entries@[k]).body_offset,
                            entry_count,
                        )
                    }
                ),
        decreases entries.len() - i,
    ))]
    while i < entries.len() {
        if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
            let _ = validate_x86_trampoline_jmp_rel32(
                code,
                i as u32,
                entries[i].body_offset,
                entry_count,
            )?;
        } else {
            let _ = validate_a64_trampoline_b_imm26(
                code,
                i as u32,
                entries[i].body_offset,
                entry_count,
            )?;
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified zero-padding gap validator (`bytes[start..end]` all `0x00`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                start <= end
                    && end <= bytes@.len()
                    && (forall|k: int| start as int <= k < end as int ==> bytes@[k] == 0u8)
            ),
    )
)]
pub fn validate_nsto_zero_padding_gap(
    bytes: &[u8],
    start: usize,
    end: usize,
) -> Result<(), NstoCoreError> {
    if start > end || end > bytes.len() {
        return Err(NstoCoreError::TotalLenMismatch);
    }
    let mut i: usize = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= end <= bytes.len(),
            forall|k: int| start as int <= k < i as int ==> bytes@[k] == 0u8,
        decreases end - i,
    ))]
    while i < end {
        if bytes[i] != 0u8 {
            return Err(NstoCoreError::NonZeroPaddingByte);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified bounded x86-64 inter-body / tail gap validator (`<= 15 B`, all `0xCC`/`0x90`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_x86_code_gap_valid(code@, start as int, end as int),
    )
)]
pub fn validate_x86_code_gap(
    code: &[u8],
    start: usize,
    end: usize,
) -> Result<(), NstoCoreError> {
    if start > end || end > code.len() {
        return Err(NstoCoreError::BodyOutOfBounds);
    }
    if (end - start) as u64 > NSTO_MAX_GAP_BYTES {
        return Err(NstoCoreError::BodyGapExceedsMax);
    }
    let mut i: usize = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= end <= code.len(),
            (end - start) <= NSTO_MAX_GAP_BYTES as int,
            forall|k: int| start as int <= k < i as int ==> spec_x86_gap_byte_valid(#[trigger] code@[k]),
        decreases end - i,
    ))]
    while i < end {
        let b = code[i];
        if b != NSTO_X86_INT3 && b != NSTO_X86_NOP {
            return Err(NstoCoreError::UnverifiedGapByte);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified bounded AArch64 inter-body / tail gap validator
/// (`<= 15 B`, 4-byte-aligned, every 32-bit word is `NOP` or `BRK #0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_a64_code_gap_valid(code@, start as int, end as int),
    )
)]
pub fn validate_a64_code_gap(
    code: &[u8],
    start: usize,
    end: usize,
) -> Result<(), NstoCoreError> {
    if start > end || end > code.len() {
        return Err(NstoCoreError::BodyOutOfBounds);
    }
    let len = end - start;
    if (len as u64) > NSTO_MAX_GAP_BYTES {
        return Err(NstoCoreError::BodyGapExceedsMax);
    }
    if len % 4usize != 0usize {
        return Err(NstoCoreError::UnverifiedGapByte);
    }
    let word_count = len / 4usize;
    let mut w: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= code.len(),
            len == end - start,
            len <= NSTO_MAX_GAP_BYTES as int,
            len % 4 == 0,
            word_count == len / 4,
            w <= word_count,
            forall|k: int|
                0 <= k < w as int ==> #[trigger] spec_a64_gap_word_valid(code@, (start as int) + k * 4),
        decreases word_count - w,
    ))]
    while w < word_count {
        let off = start + w * 4usize;
        let insn = match read_u32_le(code, off) {
            Some(v) => v,
            None => return Err(NstoCoreError::BodyOutOfBounds),
        };
        if insn != NSTO_A64_NOP && insn != NSTO_A64_BRK0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_a64_gap_word_valid(code@, (start as int) + (w as int) * 4));
            }
            return Err(NstoCoreError::UnverifiedGapByte);
        }
        w = w + 1;
    }
    Ok(())
}

/// Verus-verified validator across ALL code gaps in `[tramp_end, code.len())`:
/// leading gap, every inter-body gap, and trailing gap (zero unverified code bytes).
///
/// Fully fail-closed at runtime with checked arithmetic and bounds validation so
/// safety never relies on erased Verus `requires`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> ({
                let tramp_end = entries@.len() * (NSTO_TRAMPOLINE_STRIDE as int);
                let last_end = (entries@.last().body_offset as int) + (entries@.last().body_len as int);
                spec_nsto_isa_valid(isa_wire_id)
                    && 1 <= entries@.len()
                    && entries@.len() <= NSTO_MAX_ENTRIES as int
                    && tramp_end <= code@.len()
                    && last_end <= code@.len()
                    && if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
                        spec_x86_code_gap_valid(code@, tramp_end, entries@[0].body_offset as int)
                            && spec_x86_code_gap_valid(code@, last_end, code@.len() as int)
                            && (forall|k: int, k1: int|
                                0 <= k && k1 == k + 1 && k1 < entries@.len() ==> spec_x86_code_gap_valid(
                                    code@,
                                    ((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int),
                                    (#[trigger] entries@[k1]).body_offset as int,
                                ))
                    } else {
                        spec_a64_code_gap_valid(code@, tramp_end, entries@[0].body_offset as int)
                            && spec_a64_code_gap_valid(code@, last_end, code@.len() as int)
                            && (forall|k: int, k1: int|
                                0 <= k && k1 == k + 1 && k1 < entries@.len() ==> spec_a64_code_gap_valid(
                                    code@,
                                    ((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int),
                                    (#[trigger] entries@[k1]).body_offset as int,
                                ))
                    }
            }),
    )
)]
pub fn validate_nsto_code_gaps(
    code: &[u8],
    entries: &[NstoEntryRecord],
    isa_wire_id: u32,
) -> Result<(), NstoCoreError> {
    if isa_wire_id != NSTO_ISA_X86_64_BASELINE && isa_wire_id != NSTO_ISA_AARCH64_NEON {
        return Err(NstoCoreError::UnsupportedIsa);
    }
    if entries.len() == 0usize {
        return Err(NstoCoreError::ZeroEntries);
    }
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    let tramp_end = match entries.len().checked_mul(NSTO_TRAMPOLINE_STRIDE as usize) {
        Some(v) => v,
        None => return Err(NstoCoreError::LayoutOverflow),
    };
    if tramp_end > code.len() {
        return Err(NstoCoreError::CodeTooShortForTrampolines);
    }
    let mut prev_end: usize = tramp_end;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_nsto_isa_valid(isa_wire_id),
            1 <= entries.len() <= NSTO_MAX_ENTRIES as int,
            tramp_end == entries.len() * (NSTO_TRAMPOLINE_STRIDE as int),
            tramp_end <= code.len(),
            i <= entries.len(),
            prev_end <= code.len(),
            i == 0 ==> prev_end == tramp_end,
            i > 0 ==> prev_end as int
                == (entries@[(i - 1) as int].body_offset as int)
                    + (entries@[(i - 1) as int].body_len as int),
            i > 0 ==> (
                if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
                    spec_x86_code_gap_valid(code@, tramp_end as int, entries@[0].body_offset as int)
                } else {
                    spec_a64_code_gap_valid(code@, tramp_end as int, entries@[0].body_offset as int)
                }
            ),
            forall|k: int, k1: int|
                0 <= k && k1 == k + 1 && k1 < i as int ==> (
                    if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
                        spec_x86_code_gap_valid(
                            code@,
                            ((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int),
                            (#[trigger] entries@[k1]).body_offset as int,
                        )
                    } else {
                        spec_a64_code_gap_valid(
                            code@,
                            ((#[trigger] entries@[k]).body_offset as int) + (entries@[k].body_len as int),
                            (#[trigger] entries@[k1]).body_offset as int,
                        )
                    }
                ),
        decreases entries.len() - i,
    ))]
    while i < entries.len() {
        let e = entries[i];
        let body_off = e.body_offset as usize;
        if body_off < prev_end {
            return Err(NstoCoreError::BodyOrderOrOverlap);
        }
        let body_end = match body_off.checked_add(e.body_len as usize) {
            Some(v) => v,
            None => return Err(NstoCoreError::BodyOutOfBounds),
        };
        if body_end > code.len() {
            return Err(NstoCoreError::BodyOutOfBounds);
        }
        if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
            validate_x86_code_gap(code, prev_end, body_off)?;
        } else {
            validate_a64_code_gap(code, prev_end, body_off)?;
        }
        prev_end = body_end;
        i = i + 1;
    }

    if isa_wire_id == NSTO_ISA_X86_64_BASELINE {
        validate_x86_code_gap(code, prev_end, code.len())?;
    } else {
        validate_a64_code_gap(code, prev_end, code.len())?;
    }
    Ok(())
}

/// Checked 4 KiB hardware W^X page align-up helper for `validate_base_region`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(a) => a as int == spec_align_up_4k(v as int) && a >= v && a % 4096 == 0,
                Err(NstoCoreError::BaseRegionOverflow) => spec_align_up_4k(v as int) > u64::MAX as int,
                Err(_) => false,
            },
    )
)]
fn align_up_4k_u64(v: u64) -> Result<u64, NstoCoreError> {
    let added = match v.checked_add(NSTO_WX_PAGE_SIZE_4K - 1u64) {
        Some(x) => x,
        None => return Err(NstoCoreError::BaseRegionOverflow),
    };
    let q = added / NSTO_WX_PAGE_SIZE_4K;
    Ok(q * NSTO_WX_PAGE_SIZE_4K)
}

/// Verus-verified single W^X RX artifact base region geometry validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_base_region_valid(region),
            match res {
                Ok(end_addr) => {
                    spec_base_region_valid(region)
                        && end_addr as int == (region.base_addr as int) + (region.code_len as int)
                },
                Err(_) => !spec_base_region_valid(region),
            },
    )
)]
pub fn validate_base_region(region: NstoBaseRegion) -> Result<u64, NstoCoreError> {
    if region.base_addr == 0u64 || region.code_len == 0u64 {
        return Err(NstoCoreError::NullOrEmptyBaseRegion);
    }
    if region.base_addr % NSTO_WX_PAGE_SIZE_4K != 0u64 {
        return Err(NstoCoreError::UnalignedBaseAddress);
    }
    if region.entry_count == 0u32 {
        return Err(NstoCoreError::ZeroEntries);
    }
    if region.entry_count > NSTO_MAX_ENTRIES {
        return Err(NstoCoreError::EntryCountExceedsMax);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(NSTO_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end: u64 = (region.entry_count as u64) * 8u64;
    if region.code_len < tramp_end {
        return Err(NstoCoreError::CodeTooShortForTrampolines);
    }
    let aligned_len = align_up_4k_u64(region.code_len)?;
    if region.base_addr.checked_add(aligned_len).is_none() {
        return Err(NstoCoreError::BaseRegionOverflow);
    }
    match region.base_addr.checked_add(region.code_len) {
        Some(end) => Ok(end),
        None => Err(NstoCoreError::BaseRegionOverflow),
    }
}

/// Verus-verified `ArtifactBaseTable` pairwise W^X disjointness validator for `K <= 64`.
///
/// Proves every region is 4 KiB-aligned, non-null, non-empty, overflow-free, covers its
/// trampoline vector, and that ALL distinct pairs `(i, j)` have disjoint `[base, base + len)`
/// ranges (and hence disjoint 4 KiB hardware W^X page spans).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_base_table_disjoint_wx(regions@),
            match res {
                Ok(()) => {
                    spec_base_table_disjoint_wx(regions@)
                        && (forall|i: int, j: int|
                            #![trigger regions@[i], regions@[j]]
                            0 <= i < j < regions@.len() ==> (
                                spec_align_up_4k((regions@[i].base_addr as int) + (regions@[i].code_len as int))
                                    <= regions@[j].base_addr as int
                                    || spec_align_up_4k((regions@[j].base_addr as int) + (regions@[j].code_len as int))
                                        <= regions@[i].base_addr as int
                            ))
                },
                Err(_) => !spec_base_table_disjoint_wx(regions@),
            },
    )
)]
pub fn validate_base_table_disjoint_wx(
    regions: &[NstoBaseRegion],
) -> Result<(), NstoCoreError> {
    if regions.len() > NSTO_MAX_BASE_SLOTS {
        return Err(NstoCoreError::BaseTableExceedsMax);
    }
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            regions.len() <= NSTO_MAX_BASE_SLOTS as int,
            i <= regions.len(),
            forall|k: int| 0 <= k < i as int ==> spec_base_region_valid(#[trigger] regions@[k]),
            forall|a: int, b: int|
                #![trigger regions@[a], regions@[b]]
                0 <= a < b < i as int ==> spec_base_regions_disjoint(regions@[a], regions@[b]),
        decreases regions.len() - i,
    ))]
    while i < regions.len() {
        let cur = regions[i];
        let cur_end = validate_base_region(cur)?;
        let mut j: usize = 0;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < regions.len(),
                j <= i,
                cur == regions@[i as int],
                spec_base_region_valid(cur),
                cur_end as int == (cur.base_addr as int) + (cur.code_len as int),
                forall|k: int| 0 <= k < i as int ==> spec_base_region_valid(#[trigger] regions@[k]),
                forall|a: int|
                    0 <= a < j as int ==> spec_base_regions_disjoint(#[trigger] regions@[a], cur),
            decreases i - j,
        ))]
        while j < i {
            let prev = regions[j];
            let prev_end = prev.base_addr + prev.code_len;
            if !(prev_end <= cur.base_addr || cur_end <= prev.base_addr) {
                return Err(NstoCoreError::BaseRegionsOverlap);
            }
            j = j + 1;
        }
        i = i + 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int, b: int| 0 <= a < b < regions@.len() implies (
            spec_align_up_4k(((#[trigger] regions@[a]).base_addr as int) + (regions@[a].code_len as int))
                <= (#[trigger] regions@[b]).base_addr as int
                || spec_align_up_4k((regions@[b].base_addr as int) + (regions@[b].code_len as int))
                    <= regions@[a].base_addr as int
        ) by {
            lemma_base_table_4k_page_disjoint(regions@[a], regions@[b]);
        };
    }
    Ok(())
}

/// Verus-verified `O(1)` slot address resolver `base[dep_idx] + slot_idx * 8`.
///
/// Fully fail-closed at runtime with checked arithmetic and region bounds validation
/// so runtime safety never relies on erased Verus `requires`.
/// Proves the resolved 8-byte trampoline slot `[addr, addr + 8)` lies strictly inside
/// `[regions[dep_idx].base_addr, regions[dep_idx].base_addr + regions[dep_idx].code_len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(addr) => {
                    dep_idx < regions@.len()
                        && slot_idx < regions@[dep_idx as int].entry_count
                        && addr as int == (regions@[dep_idx as int].base_addr as int) + (slot_idx as int) * 8
                        && (addr as int) + 8 <= u64::MAX as int
                        && (addr as int) + 8
                            <= (regions@[dep_idx as int].base_addr as int)
                                + (regions@[dep_idx as int].code_len as int)
                },
                Err(NstoCoreError::InvalidBaseSlotIndex) => dep_idx >= regions@.len(),
                Err(NstoCoreError::InvalidEntrySlotIndex) => {
                    dep_idx < regions@.len() && slot_idx >= regions@[dep_idx as int].entry_count
                },
                Err(NstoCoreError::SlotAddressOverflow) => {
                    dep_idx < regions@.len()
                        && slot_idx < regions@[dep_idx as int].entry_count
                        && !spec_base_region_valid(regions@[dep_idx as int])
                },
                Err(_) => false,
            },
    )
)]
pub fn resolve_base_table_slot_addr(
    regions: &[NstoBaseRegion],
    dep_idx: usize,
    slot_idx: u32,
) -> Result<u64, NstoCoreError> {
    if dep_idx >= regions.len() {
        return Err(NstoCoreError::InvalidBaseSlotIndex);
    }
    let r = regions[dep_idx];
    if slot_idx >= r.entry_count {
        return Err(NstoCoreError::InvalidEntrySlotIndex);
    }
    let slot_off = match (slot_idx as u64).checked_mul(NSTO_TRAMPOLINE_STRIDE as u64) {
        Some(v) => v,
        None => return Err(NstoCoreError::SlotAddressOverflow),
    };
    let slot_end_off = match slot_off.checked_add(NSTO_TRAMPOLINE_STRIDE as u64) {
        Some(v) => v,
        None => return Err(NstoCoreError::SlotAddressOverflow),
    };
    if slot_end_off > r.code_len {
        return Err(NstoCoreError::SlotAddressOverflow);
    }
    let addr = match r.base_addr.checked_add(slot_off) {
        Some(v) => v,
        None => return Err(NstoCoreError::SlotAddressOverflow),
    };
    if addr.checked_add(NSTO_TRAMPOLINE_STRIDE as u64).is_none() {
        return Err(NstoCoreError::SlotAddressOverflow);
    }
    Ok(addr)
}

/// Verus-verified single-slot hot-swap monotone subsumption checker (`new_entry ⊑ old_entry`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_entry_subsumes(new_entry, old_entry),
            match res {
                Ok(()) => spec_entry_subsumes(new_entry, old_entry),
                Err(NstoCoreError::HotswapContractMismatch) => {
                    !spec_contract_id_eq(new_entry.contract_id, old_entry.contract_id)
                },
                Err(NstoCoreError::HotswapCapEscalation) => {
                    (new_entry.cap_mask & !old_entry.cap_mask) != 0u64
                },
                Err(NstoCoreError::HotswapStackWidened) => {
                    new_entry.stack_bound_bytes > old_entry.stack_bound_bytes
                },
                Err(_) => false,
            },
    )
)]
pub fn check_entry_hotswap_subsumption(
    new_entry: NstoEntryRecord,
    old_entry: NstoEntryRecord,
) -> Result<(), NstoCoreError> {
    if !contract_id256_eq(new_entry.contract_id, old_entry.contract_id) {
        return Err(NstoCoreError::HotswapContractMismatch);
    }
    if (new_entry.cap_mask & !old_entry.cap_mask) != 0u64 {
        return Err(NstoCoreError::HotswapCapEscalation);
    }
    if new_entry.stack_bound_bytes > old_entry.stack_bound_bytes {
        return Err(NstoCoreError::HotswapStackWidened);
    }
    Ok(())
}

/// Verus-verified `NSTO` artifact hot-swap monotone subsumption checker (`c_new ⊑ c_old`):
/// proves `new_entries.len() >= old_entries.len()` and for every existing slot `i < old_entries.len()`:
/// `new.contract_id == old.contract_id`, `(new.cap_mask & !old.cap_mask) == 0`, and
/// `new.stack_bound_bytes <= old.stack_bound_bytes` — even when `new.body_offset != old.body_offset`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nsto_hotswap_subsumes(new_entries@, old_entries@),
            match res {
                Ok(()) => spec_nsto_hotswap_subsumes(new_entries@, old_entries@),
                Err(_) => !spec_nsto_hotswap_subsumes(new_entries@, old_entries@),
            },
    )
)]
pub fn check_nsto_hotswap_subsumption(
    new_entries: &[NstoEntryRecord],
    old_entries: &[NstoEntryRecord],
) -> Result<(), NstoCoreError> {
    if new_entries.len() < old_entries.len() {
        return Err(NstoCoreError::HotswapEntryCountShrank);
    }
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            new_entries.len() >= old_entries.len(),
            i <= old_entries.len(),
            forall|k: int|
                0 <= k < i as int ==> spec_entry_subsumes(
                    #[trigger] new_entries@[k],
                    #[trigger] old_entries@[k],
                ),
        decreases old_entries.len() - i,
    ))]
    while i < old_entries.len() {
        check_entry_hotswap_subsumption(new_entries[i], old_entries[i])?;
        i = i + 1;
    }
    Ok(())
}

/// Verus-verified `NSTO` v1 64-byte dependency table record parser (`[P2-8]`).
///
/// Proves exact bounds (`off + 64 <= bytes.len()`) and byte-for-byte correspondence
/// with `dep_artifact_blake3` at `[off..off+32)` and `dep_abi_id` at `[off+32..off+64)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(rec) => {
                (off as int) + (NSTO_DEP_RECORD_BYTES as int) <= bytes@.len()
                    && rec == spec_nsto_dep_record_at(bytes@, off as int)
            },
            Err(NstoDepCoreError::DepRecordOutOfBounds) => {
                (off as int) + (NSTO_DEP_RECORD_BYTES as int) > bytes@.len()
            },
            Err(_) => false,
        },
))]
pub fn parse_nsto_dep_record(
    bytes: &[u8],
    off: usize,
) -> Result<NstoDepRecordCore, NstoDepCoreError> {
    if bytes.len() < NSTO_DEP_RECORD_BYTES || off > bytes.len() - NSTO_DEP_RECORD_BYTES {
        return Err(NstoDepCoreError::DepRecordOutOfBounds);
    }
    let dep_artifact_blake3 = match parse_contract_id256(bytes, off) {
        Some(v) => v,
        None => return Err(NstoDepCoreError::DepRecordOutOfBounds),
    };
    let dep_abi_id = match parse_contract_id256(bytes, off + 32usize) {
        Some(v) => v,
        None => return Err(NstoDepCoreError::DepRecordOutOfBounds),
    };
    Ok(NstoDepRecordCore {
        dep_artifact_blake3,
        dep_abi_id,
    })
}

/// Verus-verified hot-swap non-self-eviction check (`[P3-14]`):
/// proves that every dependency in `new_deps` remains present in `table_slots`
/// AFTER `slot_idx` is atomically overwritten from `old_key` to `new_key`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_hotswap_deps_not_evicted(
            slot_idx as int,
            old_key,
            new_key,
            new_deps@,
            table_slots@,
        ),
))]
pub fn check_hotswap_dep_not_evicted(
    slot_idx: usize,
    old_key: ContractId256,
    new_key: ContractId256,
    new_deps: &[ContractId256],
    table_slots: &[ContractId256],
) -> Result<(), NstoDepCoreError> {
    if slot_idx >= table_slots.len() {
        return Err(NstoDepCoreError::InvalidHotswapSlot);
    }
    if !contract_id256_eq(table_slots[slot_idx], old_key) {
        return Err(NstoDepCoreError::HotswapOldKeyMismatch);
    }

    let is_evicting_old = !contract_id256_eq(old_key, new_key);

    let mut d: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            slot_idx < table_slots@.len(),
            spec_contract_id_eq(table_slots@[slot_idx as int], old_key),
            is_evicting_old == !spec_contract_id_eq(old_key, new_key),
            0 <= d <= new_deps@.len(),
            forall|k: int| #![trigger new_deps@[k]]
                0 <= k < d ==>
                    spec_dep_present_after_hotswap(
                        new_deps@[k],
                        slot_idx as int,
                        old_key,
                        new_key,
                        table_slots@,
                    ),
        decreases new_deps@.len() - d,
    ))]
    while d < new_deps.len() {
        let dep = new_deps[d];
        let mut found_surviving = false;
        let mut s: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                slot_idx < table_slots@.len(),
                spec_contract_id_eq(table_slots@[slot_idx as int], old_key),
                is_evicting_old == !spec_contract_id_eq(old_key, new_key),
                0 <= s <= table_slots@.len(),
                found_surviving ==> spec_dep_present_after_hotswap(
                    dep,
                    slot_idx as int,
                    old_key,
                    new_key,
                    table_slots@,
                ),
                !found_surviving ==> forall|j: int| #![trigger table_slots@[j]]
                    0 <= j < s ==>
                        !(spec_contract_id_eq(table_slots@[j], dep)
                            && (j != slot_idx as int || spec_contract_id_eq(old_key, new_key))),
            decreases table_slots@.len() - s,
        ))]
        while s < table_slots.len() {
            if contract_id256_eq(table_slots[s], dep) && (s != slot_idx || !is_evicting_old) {
                found_surviving = true;
            }
            s = s.saturating_add(1);
        }

        if !found_surviving {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_dep_present_after_hotswap(
                    new_deps@[d as int],
                    slot_idx as int,
                    old_key,
                    new_key,
                    table_slots@,
                ));
            }
            if is_evicting_old && contract_id256_eq(dep, old_key) {
                return Err(NstoDepCoreError::HotswapDepEvicted);
            }
            return Err(NstoDepCoreError::HotswapDepNotAdmitted);
        }
        d = d.saturating_add(1);
    }

    Ok(())
}

/// Verus-verified bounded topological cycle-freedom validator for `NSTO` dependency graphs (`[P2-8]`, `[P3-9]`).
///
/// Computes a longest-path topological rank assignment into `rank_buf[0..num_nodes]` using
/// bounded relaxation (`<= num_nodes` passes) and verifies `rank_buf[u] < rank_buf[v]` for
/// every edge `(u -> v)`. By [`lemma_topological_rank_implies_no_directed_cycle`], returning
/// `Ok(())` proves that NO directed cycle of any length (including self-loops) exists.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(rank_buf)@.len() == old(rank_buf)@.len(),
        res.is_ok() ==> spec_topological_rank_valid(
            num_nodes as int,
            edge_from@,
            edge_to@,
            final(rank_buf)@,
        ),
))]
pub fn validate_nsto_dep_graph_acyclic(
    num_nodes: usize,
    edge_from: &[usize],
    edge_to: &[usize],
    rank_buf: &mut [usize],
) -> Result<(), NstoDepCoreError> {
    let m = edge_from.len();
    if edge_to.len() != m {
        return Err(NstoDepCoreError::DepGraphEdgeSliceMismatch);
    }
    if rank_buf.len() < num_nodes {
        return Err(NstoDepCoreError::DepGraphRankBufTooShort);
    }

    // 1. Validate every edge endpoint lies in `0..num_nodes`.
    let mut e_chk: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= e_chk <= m,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < e_chk ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases m - e_chk,
    ))]
    while e_chk < m {
        if edge_from[e_chk] >= num_nodes || edge_to[e_chk] >= num_nodes {
            return Err(NstoDepCoreError::DepGraphNodeOutOfBounds);
        }
        e_chk = e_chk + 1;
    }

    // 2. Zero-initialize `rank_buf[0..num_nodes]`.
    let mut z: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= z <= num_nodes,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases num_nodes - z,
    ))]
    while z < num_nodes {
        rank_buf[z] = 0usize;
        z = z + 1;
    }

    // 3. Bounded topological longest-path relaxation (at most `num_nodes` rounds).
    let mut round: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= round <= num_nodes,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases num_nodes - round,
    ))]
    while round < num_nodes {
        let mut changed = false;
        let mut e: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                m == edge_from@.len(),
                edge_to@.len() == m,
                rank_buf@.len() == old(rank_buf)@.len(),
                rank_buf@.len() >= num_nodes,
                0 <= round < num_nodes,
                0 <= e <= m,
                forall|k: int| #![trigger edge_from@[k]]
                    0 <= k < m ==>
                        (edge_from@[k] as int) < (num_nodes as int)
                        && (edge_to@[k] as int) < (num_nodes as int),
            decreases m - e,
        ))]
        while e < m {
            let u = edge_from[e];
            let v = edge_to[e];
            let ru = rank_buf[u];
            let rv = rank_buf[v];
            if rv <= ru {
                let next_rank = match ru.checked_add(1usize) {
                    Some(nr) => nr,
                    None => return Err(NstoDepCoreError::DepGraphCycle),
                };
                if next_rank >= num_nodes {
                    return Err(NstoDepCoreError::DepGraphCycle);
                }
                rank_buf[v] = next_rank;
                changed = true;
            }
            e = e + 1;
        }
        if !changed {
            break;
        }
        round = round + 1;
    }

    // 4. Exhaustive witness verification: EVERY edge `(u -> v)` satisfies `rank_buf[u] < rank_buf[v]`.
    let mut e_ver: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= e_ver <= m,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < e_ver ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int)
                    && rank_buf@[edge_from@[k] as int] < rank_buf@[edge_to@[k] as int],
        decreases m - e_ver,
    ))]
    while e_ver < m {
        let u = edge_from[e_ver];
        let v = edge_to[e_ver];
        if rank_buf[u] >= rank_buf[v] {
            return Err(NstoDepCoreError::DepGraphCycle);
        }
        e_ver = e_ver + 1;
    }

    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    extern crate std;
    use std::vec::Vec;

    use super::{
        parse_nsto_header, validate_nsto_contract_ids_unique, validate_nsto_entry_record,
        validate_nsto_entry_table, validate_nsto_layout_bounds, ContractId256, NstoCoreError,
        NstoEntryRecord, NSTO_A64_BRK0, NSTO_A64_B_OPCODE_VAL, NSTO_A64_NOP, NSTO_HEADER_BYTES,
        NSTO_ISA_AARCH64_NEON, NSTO_MAGIC, NSTO_MAX_ENTRIES, NSTO_MAX_FILE_BYTES,
        NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION,
    };

    fn make_a64_single_entry_nsto(body_offset: u32, body_len: u32, code_len: u64) -> Vec<u8> {
        let table_end: u64 = (NSTO_HEADER_BYTES as u64) + 64u64;
        let code_offset: u64 = table_end;
        let total_len: usize = (code_offset + code_len) as usize;
        let mut buf = std::vec![0u8; total_len];
        buf[0..8].copy_from_slice(&NSTO_MAGIC);
        buf[8..12].copy_from_slice(&NSTO_VERSION.to_le_bytes());
        buf[12..16].copy_from_slice(&0u32.to_le_bytes());
        buf[16..20].copy_from_slice(&NSTO_ISA_AARCH64_NEON.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..28].copy_from_slice(&0u32.to_le_bytes());
        buf[28..32].copy_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
        buf[32..40].copy_from_slice(&code_offset.to_le_bytes());
        buf[40..48].copy_from_slice(&code_len.to_le_bytes());

        // Entry 0 at byte 48
        buf[48..56].copy_from_slice(&1u64.to_le_bytes());
        buf[48 + 32..48 + 36].copy_from_slice(&0u32.to_le_bytes());
        buf[48 + 36..48 + 40].copy_from_slice(&body_offset.to_le_bytes());
        buf[48 + 40..48 + 44].copy_from_slice(&body_len.to_le_bytes());
        buf[48 + 44..48 + 48].copy_from_slice(&32u32.to_le_bytes());
        buf[48 + 48..48 + 56].copy_from_slice(&1u64.to_le_bytes());

        // Valid AArch64 trampoline slot 0 -> body_offset (if >= 8 and % 4 == 0) + NOP leading gap
        let co = code_offset as usize;
        if code_len >= 16 && body_offset >= 8 && body_offset % 4 == 0 {
            let imm26 = body_offset / 4;
            buf[co..co + 4].copy_from_slice(&(NSTO_A64_B_OPCODE_VAL | imm26).to_le_bytes());
            buf[co + 4..co + 8].copy_from_slice(&NSTO_A64_BRK0.to_le_bytes());
            buf[co + 8..co + 12].copy_from_slice(&NSTO_A64_NOP.to_le_bytes());
            buf[co + 12..co + 16].copy_from_slice(&NSTO_A64_NOP.to_le_bytes());
        }
        buf
    }

    #[test]
    fn aarch64_rejects_unaligned_body_len_and_code_len() {
        // Negative 1: truncated AArch64 body (body_offset = 16, body_len = 5, code_len = 21)
        let truncated_buf = make_a64_single_entry_nsto(16, 5, 21);
        assert_eq!(parse_nsto_header(&truncated_buf), Err(NstoCoreError::BadCodeAlignment));

        let truncated_entry = NstoEntryRecord {
            contract_id: ContractId256 { w0: 1, w1: 0, w2: 0, w3: 0 },
            slot_index: 0,
            body_offset: 16,
            body_len: 5,
            stack_bound_bytes: 32,
            cap_mask: 1,
            reserved: 0,
        };
        assert_eq!(
            validate_nsto_entry_record(truncated_entry, 0, 8, 21, NSTO_ISA_AARCH64_NEON, 8),
            Err(NstoCoreError::BadBodyAlignment)
        );
        assert_eq!(
            validate_nsto_entry_table(&[truncated_entry], 8, 21, NSTO_ISA_AARCH64_NEON),
            Err(NstoCoreError::BadCodeAlignment)
        );
        // Even with 4-byte-aligned code_len = 24, unaligned body_len = 5 MUST still fail.
        assert_eq!(
            validate_nsto_entry_record(truncated_entry, 0, 8, 24, NSTO_ISA_AARCH64_NEON, 8),
            Err(NstoCoreError::BadBodyAlignment)
        );
        assert_eq!(
            validate_nsto_entry_table(&[truncated_entry], 8, 24, NSTO_ISA_AARCH64_NEON),
            Err(NstoCoreError::BadBodyAlignment)
        );

        // Negative 2: valid 4B body_len = 4, but unaligned code_len = 22
        let unaligned_code_buf = make_a64_single_entry_nsto(16, 4, 22);
        assert_eq!(parse_nsto_header(&unaligned_code_buf), Err(NstoCoreError::BadCodeAlignment));

        let aligned_body_entry = NstoEntryRecord {
            contract_id: ContractId256 { w0: 2, w1: 0, w2: 0, w3: 0 },
            slot_index: 0,
            body_offset: 16,
            body_len: 4,
            stack_bound_bytes: 32,
            cap_mask: 1,
            reserved: 0,
        };
        assert_eq!(
            validate_nsto_entry_table(&[aligned_body_entry], 8, 22, NSTO_ISA_AARCH64_NEON),
            Err(NstoCoreError::BadCodeAlignment)
        );

        // Positive control: body_offset = 16, body_len = 4, code_len = 20
        let valid_buf = make_a64_single_entry_nsto(16, 4, 20);
        assert!(parse_nsto_header(&valid_buf).is_ok());
        assert_eq!(
            validate_nsto_entry_table(&[aligned_body_entry], 8, 20, NSTO_ISA_AARCH64_NEON),
            Ok(20)
        );
    }

    #[test]
    fn enforces_64_mib_max_file_bytes_and_gt_256_contract_id_uniqueness() {
        assert_eq!(NSTO_MAX_FILE_BYTES, 64u64 * 1024u64 * 1024u64);
        assert!(NSTO_MAX_FILE_BYTES <= i32::MAX as u64);

        // Exact 64 MiB cap accepted; 64 MiB + 1 rejected with FileTooLarge.
        assert!(
            validate_nsto_layout_bounds(
                1,
                0,
                112,
                NSTO_MAX_FILE_BYTES - 112,
                NSTO_MAX_FILE_BYTES
            )
            .is_ok()
        );
        assert_eq!(
            validate_nsto_layout_bounds(
                1,
                0,
                112,
                NSTO_MAX_FILE_BYTES - 111,
                NSTO_MAX_FILE_BYTES + 1
            ),
            Err(NstoCoreError::FileTooLarge)
        );

        // > 256 entries (300 entries): unique succeeds, duplicate between slot 0 and 299 fails.
        let mut entries: Vec<NstoEntryRecord> = Vec::with_capacity(300);
        for i in 0..300u32 {
            entries.push(NstoEntryRecord {
                contract_id: ContractId256 {
                    w0: (i as u64) + 1u64,
                    w1: 0,
                    w2: 0,
                    w3: 0,
                },
                slot_index: i,
                body_offset: 300 * 8 + i * 16,
                body_len: 4,
                stack_bound_bytes: 32,
                cap_mask: 1,
                reserved: 0,
            });
        }
        assert_eq!(validate_nsto_contract_ids_unique(&entries), Ok(()));

        entries[299].contract_id = entries[0].contract_id;
        assert_eq!(
            validate_nsto_contract_ids_unique(&entries),
            Err(NstoCoreError::DuplicateContractId)
        );

        // > NSTO_MAX_ENTRIES rejected fail-closed.
        let mut too_many: Vec<NstoEntryRecord> = Vec::with_capacity((NSTO_MAX_ENTRIES as usize) + 1);
        for i in 0..=(NSTO_MAX_ENTRIES) {
            too_many.push(NstoEntryRecord {
                contract_id: ContractId256 {
                    w0: (i as u64) + 1u64,
                    w1: 0,
                    w2: 0,
                    w3: 0,
                },
                slot_index: i,
                body_offset: 0,
                body_len: 4,
                stack_bound_bytes: 0,
                cap_mask: 0,
                reserved: 0,
            });
        }
        assert_eq!(
            validate_nsto_contract_ids_unique(&too_many),
            Err(NstoCoreError::EntryCountExceedsMax)
        );
    }
}
