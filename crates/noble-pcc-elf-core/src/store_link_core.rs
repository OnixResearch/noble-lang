//! Verus-verified `#![no_std]` Store-Native `.npkg` v3 CAS DAG Core:
//! W^X Entry Trampolines, `O(artifacts)` `ArtifactBaseTable` 4 KiB Disjointness,
//! Monotone Hot-Swap Subsumption (`c_new ⊑ c_old`), Non-Self-Eviction, and
//! Topological Dependency-Graph Acyclicity.
//!
//! Single-container invariant:
//! - Executable bundles use `.npkg` v3 (`NPKG\x03\x00\x00\x00`, verified in
//!   [`crate::npkg_header_core::v3`]) ONLY — ZERO secondary `.nsto` binary container
//!   framing, headers, or duplicate ISA tables exist anywhere in this module.
//! - Inside the World Store, composition operates directly on content-addressed
//!   `.npkg` v3 CAS nodes (`StoreCasEntryRecord`, `StoreDepRecordCore`, `StoreBaseRegion`).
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

/// Fixed `NDEP` dependency record length (`64` bytes: 32 B dep_artifact_blake3 + 32 B dep_abi_id).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_DEP_RECORD_BYTES: usize = 64usize;
/// Fixed 8-byte W^X entry trampoline stride (`slot_idx * 8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_TRAMPOLINE_STRIDE: u32 = 8u32;
/// Hardware 4 KiB W^X page granularity for `ArtifactBaseTable` RX mappings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_WX_PAGE_SIZE_4K: u64 = 4096u64;
/// Maximum number of exported entries per Store-Native CAS DAG node (`4096`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_MAX_ENTRIES: u32 = 4096u32;
/// Maximum number of imported store artifact dependencies (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_MAX_DEPS: u32 = 64u32;
/// Maximum number of active `ArtifactBaseTable` W^X RX regions (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_MAX_BASE_SLOTS: usize = 64usize;
/// Direct x86-64 near jump opcode (`jmp rel32`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_X86_JMP_REL32_OPCODE: u8 = 0xE9u8;
/// Forbidden x86-64 indirect branch opcode prefix (`0xFF`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_X86_INDIRECT_OPCODE: u8 = 0xFFu8;
/// x86-64 `INT3` trap padding byte (`0xCC`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_X86_INT3: u8 = 0xCCu8;
/// Maximum positive signed 32-bit `jmp rel32` displacement (`i32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_X86_MAX_FWD_REL32: u64 = 0x7FFF_FFFFu64;
/// AArch64 unconditional branch `B <imm26>` top-6-bit mask.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_A64_B_OPCODE_MASK: u32 = 0xFC00_0000u32;
/// AArch64 unconditional branch `B <imm26>` opcode bits (`000101`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_A64_B_OPCODE_VAL: u32 = 0x1400_0000u32;
/// AArch64 `imm26` bitfield mask (`26` low bits).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_A64_IMM26_MASK: u32 = 0x03FF_FFFFu32;
/// Maximum positive forward 26-bit signed instruction offset (`2^25 - 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_A64_IMM26_MAX_FWD: u32 = 0x01FF_FFFFu32;
/// AArch64 `BRK #0` instruction word (`0xD420_0000`, LE `[0x00, 0x00, 0x20, 0xD4]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_A64_BRK0: u32 = 0xD420_0000u32;

/// 256-bit content-addressed `contract_id` stored as four little-endian `u64` limbs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractId256 {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

/// Store-Native CAS DAG entry contract descriptor (minted from `.npkg` v3 symbol metadata).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryRecord {
    pub contract_id: ContractId256,
    pub slot_index: u32,
    pub body_offset: u32,
    pub body_len: u32,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
}

/// Mapped W^X RX artifact descriptor held in an `ArtifactBaseTable`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreBaseRegion {
    pub base_addr: u64,
    pub code_len: u64,
    pub entry_count: u32,
}

/// Decoded 64-byte `NDEP` dependency table record (`[P2-8]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecordCore {
    pub dep_artifact_blake3: ContractId256,
    pub dep_abi_id: ContractId256,
}

/// Narrow closed error enum for dependency parsing, hot-swap non-self-eviction,
/// and transitive dependency-graph acyclicity checks (`[P2-8]`, `[P3-9]`, `[P3-14]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreDepCoreError {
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

/// Fail-closed error codes returned by the Store-Native CAS DAG verification core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreDagCoreError {
    ZeroEntries,
    EntryCountExceedsMax,
    CodeTooShortForTrampolines,
    BodyBeforeTrampolines,
    BadBodyAlignment,
    DuplicateContractId,
    TrampolineOutOfBounds,
    BadTrampolineOpcode,
    TrampolineTargetMismatch,
    BadTrampolinePadding,
    TrampolineDisplacementOverflow,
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

/// Mathematical 4 KiB hardware W^X page align-up `ceil(v / 4096) * 4096`.
pub open spec fn spec_align_up_4k(v: int) -> int {
    ((v + 4095) / 4096) * 4096
}

/// Exact byte length of the fixed-stride 8-byte entry trampoline vector.
pub open spec fn spec_store_trampoline_end(entry_count: int) -> int {
    entry_count * (STORE_TRAMPOLINE_STRIDE as int)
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

/// Pairwise uniqueness of `contract_id` across all exported entries.
pub open spec fn spec_store_contract_ids_unique(entries: Seq<StoreCasEntryRecord>) -> bool {
    forall|a: int, b: int|
        #![trigger entries[a], entries[b]]
        0 <= a < b < entries.len() ==> !spec_contract_id_eq(entries[a].contract_id, entries[b].contract_id)
}

/// Exact validity predicate for an x86-64 8-byte direct-branch entry trampoline at `slot_idx`:
/// `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]` landing directly at `body_offset`.
pub open spec fn spec_x86_trampoline_valid(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> bool {
    let slot_off = (slot_idx as int) * (STORE_TRAMPOLINE_STRIDE as int);
    let tramp_end = (entry_count as int) * (STORE_TRAMPOLINE_STRIDE as int);
    let next_rip = slot_off + 5;
    let delta = (body_offset as int) - next_rip;
    1 <= entry_count
        && entry_count <= STORE_MAX_ENTRIES
        && slot_idx < entry_count
        && tramp_end <= code.len()
        && (body_offset as int) >= tramp_end
        && (body_offset as int) < code.len()
        && delta <= STORE_X86_MAX_FWD_REL32 as int
        && code[slot_off] == STORE_X86_JMP_REL32_OPCODE
        && spec_u32_le(code, slot_off + 1) == delta
        && code[slot_off + 5] == STORE_X86_INT3
        && code[slot_off + 6] == STORE_X86_INT3
        && code[slot_off + 7] == STORE_X86_INT3
}

/// Exact validity predicate for an AArch64 8-byte direct-branch entry trampoline at `slot_idx`:
/// `[B <body_offset - slot_off>, BRK #0]` with 4-byte-aligned `body_offset`.
pub open spec fn spec_a64_trampoline_valid(
    code: Seq<u8>,
    slot_idx: u32,
    body_offset: u32,
    entry_count: u32,
) -> bool {
    let slot_off = (slot_idx as int) * (STORE_TRAMPOLINE_STRIDE as int);
    let tramp_end = (entry_count as int) * (STORE_TRAMPOLINE_STRIDE as int);
    let delta = (body_offset as int) - slot_off;
    let imm26 = delta / 4;
    let insn0 = spec_u32_le(code, slot_off) as u32;
    let insn1 = spec_u32_le(code, slot_off + 4) as u32;
    1 <= entry_count
        && entry_count <= STORE_MAX_ENTRIES
        && slot_idx < entry_count
        && tramp_end <= code.len()
        && (body_offset as int) >= tramp_end
        && (body_offset as int) < code.len()
        && (body_offset as int) % 4 == 0
        && imm26 <= STORE_A64_IMM26_MAX_FWD as int
        && (insn0 & STORE_A64_B_OPCODE_MASK) == STORE_A64_B_OPCODE_VAL
        && ((insn0 & STORE_A64_IMM26_MASK) as int) == imm26
        && insn1 == STORE_A64_BRK0
}

/// Exact validity predicate for a single 4 KiB-aligned W^X RX artifact base region,
/// including overflow-free 4 KiB hardware W^X page rounding (`base + align_up_4k(code_len) <= u64::MAX`).
pub open spec fn spec_base_region_valid(r: StoreBaseRegion) -> bool {
    r.base_addr > 0u64
        && (r.base_addr as int) % (STORE_WX_PAGE_SIZE_4K as int) == 0
        && r.code_len > 0u64
        && 1 <= r.entry_count
        && r.entry_count <= STORE_MAX_ENTRIES
        && spec_store_trampoline_end(r.entry_count as int) <= r.code_len as int
        && (r.base_addr as int) + (r.code_len as int) <= u64::MAX as int
        && (r.base_addr as int) + spec_align_up_4k(r.code_len as int) <= u64::MAX as int
}

/// Exact byte-range disjointness between two W^X artifact regions.
pub open spec fn spec_base_regions_disjoint(a: StoreBaseRegion, b: StoreBaseRegion) -> bool {
    (a.base_addr as int) + (a.code_len as int) <= b.base_addr as int
        || (b.base_addr as int) + (b.code_len as int) <= a.base_addr as int
}

/// Complete `ArtifactBaseTable` W^X disjointness predicate for `K <= 64` regions.
pub open spec fn spec_base_table_disjoint_wx(regions: Seq<StoreBaseRegion>) -> bool {
    regions.len() <= STORE_MAX_BASE_SLOTS as int
        && (forall|i: int| 0 <= i < regions.len() ==> spec_base_region_valid(#[trigger] regions[i]))
        && (forall|i: int, j: int|
            #![trigger regions[i], regions[j]]
            0 <= i < j < regions.len() ==> spec_base_regions_disjoint(regions[i], regions[j]))
}

/// Monotone contract subsumption for a single entry slot (`new_e ⊑ old_e`):
/// exact `contract_id` preservation, non-escalating `cap_mask`, non-widening `stack_bound_bytes`
/// (independent of `body_offset` and `body_len`).
pub open spec fn spec_entry_subsumes(new_e: StoreCasEntryRecord, old_e: StoreCasEntryRecord) -> bool {
    spec_contract_id_eq(new_e.contract_id, old_e.contract_id)
        && (new_e.cap_mask & !old_e.cap_mask) == 0u64
        && new_e.stack_bound_bytes <= old_e.stack_bound_bytes
}

/// Complete hot-swap monotone subsumption predicate (`c_new ⊑ c_old`):
/// `new_entries.len() >= old_entries.len()` and every pre-existing slot `i < old_entries.len()`
/// satisfies `spec_entry_subsumes(new_entries[i], old_entries[i])`.
pub open spec fn spec_store_hotswap_subsumes(
    new_entries: Seq<StoreCasEntryRecord>,
    old_entries: Seq<StoreCasEntryRecord>,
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
        imm26 <= STORE_A64_IMM26_MAX_FWD,
    ensures
        ((STORE_A64_B_OPCODE_VAL | imm26) & STORE_A64_B_OPCODE_MASK) == STORE_A64_B_OPCODE_VAL,
        ((STORE_A64_B_OPCODE_VAL | imm26) & STORE_A64_IMM26_MASK) == imm26,
{
    assert(imm26 <= 0x01FF_FFFFu32 ==> (
        (((0x1400_0000u32 | imm26) & 0xFC00_0000u32) == 0x1400_0000u32)
            && (((0x1400_0000u32 | imm26) & 0x03FF_FFFFu32) == imm26)
    )) by (bit_vector);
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
        code[(slot_idx as int) * 8] == STORE_X86_JMP_REL32_OPCODE,
        code[(slot_idx as int) * 8] != STORE_X86_INDIRECT_OPCODE,
        (slot_idx as int) * 8 + 5 + spec_u32_le(code, (slot_idx as int) * 8 + 1)
            == body_offset as int,
        0 < spec_u32_le(code, (slot_idx as int) * 8 + 1),
        spec_u32_le(code, (slot_idx as int) * 8 + 1) <= STORE_X86_MAX_FWD_REL32 as int,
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
            + (((spec_u32_le(code, (slot_idx as int) * 8) as u32) & STORE_A64_IMM26_MASK) as int) * 4
            == body_offset as int,
        spec_u32_le(code, (slot_idx as int) * 8 + 4) == STORE_A64_BRK0 as int,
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
pub proof fn lemma_base_table_4k_page_disjoint(a: StoreBaseRegion, b: StoreBaseRegion)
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
pub proof fn lemma_base_slot_addr_in_region(r: StoreBaseRegion, slot_idx: u32)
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
pub proof fn lemma_hotswap_subsumption_reflexive(entries: Seq<StoreCasEntryRecord>)
    ensures
        spec_store_hotswap_subsumes(entries, entries),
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
    c_entries: Seq<StoreCasEntryRecord>,
    b_entries: Seq<StoreCasEntryRecord>,
    a_entries: Seq<StoreCasEntryRecord>,
)
    requires
        spec_store_hotswap_subsumes(c_entries, b_entries),
        spec_store_hotswap_subsumes(b_entries, a_entries),
    ensures
        spec_store_hotswap_subsumes(c_entries, a_entries),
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

/// Exact decoded 64-byte `NDEP` dependency table record at byte offset `off`.
pub open spec fn spec_store_dep_record_at(bytes: Seq<u8>, off: int) -> StoreDepRecordCore {
    StoreDepRecordCore {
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

/// Reads a 256-bit little-endian `ContractId256` at `off..off+32`.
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

/// Exact structural equality for two 256-bit contract IDs.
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

/// Verus-verified pairwise uniqueness checker for Store-Native CAS entry `contract_id`s
/// across all valid entry counts up to `STORE_MAX_ENTRIES` (`4096`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                entries@.len() <= STORE_MAX_ENTRIES as int
                    && spec_store_contract_ids_unique(entries@)
            ),
            match res {
                Ok(()) => {
                    entries@.len() <= STORE_MAX_ENTRIES as int
                        && spec_store_contract_ids_unique(entries@)
                },
                Err(StoreDagCoreError::EntryCountExceedsMax) => {
                    entries@.len() > STORE_MAX_ENTRIES as int
                },
                Err(StoreDagCoreError::DuplicateContractId) => {
                    entries@.len() <= STORE_MAX_ENTRIES as int
                        && !spec_store_contract_ids_unique(entries@)
                },
                Err(_) => false,
            },
    )
)]
pub fn validate_store_contract_ids_unique(
    entries: &[StoreCasEntryRecord],
) -> Result<(), StoreDagCoreError> {
    if entries.len() > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagCoreError::EntryCountExceedsMax);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entries.len() <= STORE_MAX_ENTRIES as int,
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
                entries.len() <= STORE_MAX_ENTRIES as int,
                j <= i,
                i < entries.len(),
                cur == entries@[i as int].contract_id,
                forall|a: int|
                    0 <= a < j as int ==> !spec_contract_id_eq((#[trigger] entries@[a]).contract_id, cur),
            decreases i - j,
        ))]
        while j < i {
            if contract_id256_eq(entries[j].contract_id, cur) {
                return Err(StoreDagCoreError::DuplicateContractId);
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
                        && code@[(slot_idx as int) * 8] == STORE_X86_JMP_REL32_OPCODE
                        && code@[(slot_idx as int) * 8] != STORE_X86_INDIRECT_OPCODE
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
) -> Result<u32, StoreDagCoreError> {
    if entry_count == 0u32 || entry_count > STORE_MAX_ENTRIES || slot_idx >= entry_count {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(STORE_MAX_ENTRIES == 4096u32);
        assert(STORE_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end_u64: u64 = (entry_count as u64) * 8u64;
    let slot_off_u64: u64 = (slot_idx as u64) * 8u64;
    if tramp_end_u64 > code.len() as u64 {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    let body_off_u64: u64 = body_offset as u64;
    if body_off_u64 < tramp_end_u64 {
        return Err(StoreDagCoreError::BodyBeforeTrampolines);
    }
    if body_off_u64 >= code.len() as u64 {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    let next_rip: u64 = slot_off_u64 + 5u64;
    let delta: u64 = body_off_u64 - next_rip;
    if delta > STORE_X86_MAX_FWD_REL32 {
        return Err(StoreDagCoreError::TrampolineDisplacementOverflow);
    }
    let slot_off: usize = slot_off_u64 as usize;
    if code[slot_off] != STORE_X86_JMP_REL32_OPCODE {
        return Err(StoreDagCoreError::BadTrampolineOpcode);
    }
    let rel32 = match read_u32_le(code, slot_off + 1) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::TrampolineOutOfBounds),
    };
    if rel32 != delta as u32 {
        return Err(StoreDagCoreError::TrampolineTargetMismatch);
    }
    if code[slot_off + 5] != STORE_X86_INT3
        || code[slot_off + 6] != STORE_X86_INT3
        || code[slot_off + 7] != STORE_X86_INT3
    {
        return Err(StoreDagCoreError::BadTrampolinePadding);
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
                        && imm26 <= STORE_A64_IMM26_MAX_FWD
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
) -> Result<u32, StoreDagCoreError> {
    if entry_count == 0u32 || entry_count > STORE_MAX_ENTRIES || slot_idx >= entry_count {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(STORE_MAX_ENTRIES == 4096u32);
        assert(STORE_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end_u64: u64 = (entry_count as u64) * 8u64;
    let slot_off_u64: u64 = (slot_idx as u64) * 8u64;
    if tramp_end_u64 > code.len() as u64 {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    let body_off_u64: u64 = body_offset as u64;
    if body_off_u64 < tramp_end_u64 {
        return Err(StoreDagCoreError::BodyBeforeTrampolines);
    }
    if body_off_u64 >= code.len() as u64 {
        return Err(StoreDagCoreError::TrampolineOutOfBounds);
    }
    if body_offset % 4u32 != 0u32 {
        return Err(StoreDagCoreError::BadBodyAlignment);
    }
    let delta: u64 = body_off_u64 - slot_off_u64;
    let imm26_expected: u64 = delta / 4u64;
    if imm26_expected > STORE_A64_IMM26_MAX_FWD as u64 {
        return Err(StoreDagCoreError::TrampolineDisplacementOverflow);
    }
    let slot_off: usize = slot_off_u64 as usize;
    let insn0 = match read_u32_le(code, slot_off) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::TrampolineOutOfBounds),
    };
    if (insn0 & STORE_A64_B_OPCODE_MASK) != STORE_A64_B_OPCODE_VAL {
        return Err(StoreDagCoreError::BadTrampolineOpcode);
    }
    let imm26: u32 = insn0 & STORE_A64_IMM26_MASK;
    if imm26 != imm26_expected as u32 {
        return Err(StoreDagCoreError::TrampolineTargetMismatch);
    }
    let insn1 = match read_u32_le(code, slot_off + 4) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::TrampolineOutOfBounds),
    };
    if insn1 != STORE_A64_BRK0 {
        return Err(StoreDagCoreError::BadTrampolinePadding);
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

/// Checked 4 KiB hardware W^X page align-up helper for `validate_base_region`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(a) => a as int == spec_align_up_4k(v as int) && a >= v && a % 4096 == 0,
                Err(StoreDagCoreError::BaseRegionOverflow) => spec_align_up_4k(v as int) > u64::MAX as int,
                Err(_) => false,
            },
    )
)]
fn align_up_4k_u64(v: u64) -> Result<u64, StoreDagCoreError> {
    let added = match v.checked_add(STORE_WX_PAGE_SIZE_4K - 1u64) {
        Some(x) => x,
        None => return Err(StoreDagCoreError::BaseRegionOverflow),
    };
    let q = added / STORE_WX_PAGE_SIZE_4K;
    Ok(q * STORE_WX_PAGE_SIZE_4K)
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
pub fn validate_base_region(region: StoreBaseRegion) -> Result<u64, StoreDagCoreError> {
    if region.base_addr == 0u64 || region.code_len == 0u64 {
        return Err(StoreDagCoreError::NullOrEmptyBaseRegion);
    }
    if region.base_addr % STORE_WX_PAGE_SIZE_4K != 0u64 {
        return Err(StoreDagCoreError::UnalignedBaseAddress);
    }
    if region.entry_count == 0u32 {
        return Err(StoreDagCoreError::ZeroEntries);
    }
    if region.entry_count > STORE_MAX_ENTRIES {
        return Err(StoreDagCoreError::EntryCountExceedsMax);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(STORE_TRAMPOLINE_STRIDE == 8u32);
    }
    let tramp_end: u64 = (region.entry_count as u64) * 8u64;
    if region.code_len < tramp_end {
        return Err(StoreDagCoreError::CodeTooShortForTrampolines);
    }
    let aligned_len = align_up_4k_u64(region.code_len)?;
    if region.base_addr.checked_add(aligned_len).is_none() {
        return Err(StoreDagCoreError::BaseRegionOverflow);
    }
    match region.base_addr.checked_add(region.code_len) {
        Some(end) => Ok(end),
        None => Err(StoreDagCoreError::BaseRegionOverflow),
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
    regions: &[StoreBaseRegion],
) -> Result<(), StoreDagCoreError> {
    if regions.len() > STORE_MAX_BASE_SLOTS {
        return Err(StoreDagCoreError::BaseTableExceedsMax);
    }
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            regions.len() <= STORE_MAX_BASE_SLOTS as int,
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
                return Err(StoreDagCoreError::BaseRegionsOverlap);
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
                Err(StoreDagCoreError::InvalidBaseSlotIndex) => dep_idx >= regions@.len(),
                Err(StoreDagCoreError::InvalidEntrySlotIndex) => {
                    dep_idx < regions@.len() && slot_idx >= regions@[dep_idx as int].entry_count
                },
                Err(StoreDagCoreError::SlotAddressOverflow) => {
                    dep_idx < regions@.len()
                        && slot_idx < regions@[dep_idx as int].entry_count
                        && !spec_base_region_valid(regions@[dep_idx as int])
                },
                Err(_) => false,
            },
    )
)]
pub fn resolve_base_table_slot_addr(
    regions: &[StoreBaseRegion],
    dep_idx: usize,
    slot_idx: u32,
) -> Result<u64, StoreDagCoreError> {
    if dep_idx >= regions.len() {
        return Err(StoreDagCoreError::InvalidBaseSlotIndex);
    }
    let r = regions[dep_idx];
    if slot_idx >= r.entry_count {
        return Err(StoreDagCoreError::InvalidEntrySlotIndex);
    }
    let slot_off = match (slot_idx as u64).checked_mul(STORE_TRAMPOLINE_STRIDE as u64) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::SlotAddressOverflow),
    };
    let slot_end_off = match slot_off.checked_add(STORE_TRAMPOLINE_STRIDE as u64) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::SlotAddressOverflow),
    };
    if slot_end_off > r.code_len {
        return Err(StoreDagCoreError::SlotAddressOverflow);
    }
    let addr = match r.base_addr.checked_add(slot_off) {
        Some(v) => v,
        None => return Err(StoreDagCoreError::SlotAddressOverflow),
    };
    if addr.checked_add(STORE_TRAMPOLINE_STRIDE as u64).is_none() {
        return Err(StoreDagCoreError::SlotAddressOverflow);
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
                Err(StoreDagCoreError::HotswapContractMismatch) => {
                    !spec_contract_id_eq(new_entry.contract_id, old_entry.contract_id)
                },
                Err(StoreDagCoreError::HotswapCapEscalation) => {
                    (new_entry.cap_mask & !old_entry.cap_mask) != 0u64
                },
                Err(StoreDagCoreError::HotswapStackWidened) => {
                    new_entry.stack_bound_bytes > old_entry.stack_bound_bytes
                },
                Err(_) => false,
            },
    )
)]
pub fn check_entry_hotswap_subsumption(
    new_entry: StoreCasEntryRecord,
    old_entry: StoreCasEntryRecord,
) -> Result<(), StoreDagCoreError> {
    if !contract_id256_eq(new_entry.contract_id, old_entry.contract_id) {
        return Err(StoreDagCoreError::HotswapContractMismatch);
    }
    if (new_entry.cap_mask & !old_entry.cap_mask) != 0u64 {
        return Err(StoreDagCoreError::HotswapCapEscalation);
    }
    if new_entry.stack_bound_bytes > old_entry.stack_bound_bytes {
        return Err(StoreDagCoreError::HotswapStackWidened);
    }
    Ok(())
}

/// Verus-verified Store-Native CAS node hot-swap monotone subsumption checker (`c_new ⊑ c_old`):
/// proves `new_entries.len() >= old_entries.len()` and for every existing slot `i < old_entries.len()`:
/// `new.contract_id == old.contract_id`, `(new.cap_mask & !old.cap_mask) == 0`, and
/// `new.stack_bound_bytes <= old.stack_bound_bytes` — even when `new.body_offset != old.body_offset`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_store_hotswap_subsumes(new_entries@, old_entries@),
            match res {
                Ok(()) => spec_store_hotswap_subsumes(new_entries@, old_entries@),
                Err(_) => !spec_store_hotswap_subsumes(new_entries@, old_entries@),
            },
    )
)]
pub fn check_store_hotswap_subsumption(
    new_entries: &[StoreCasEntryRecord],
    old_entries: &[StoreCasEntryRecord],
) -> Result<(), StoreDagCoreError> {
    if new_entries.len() < old_entries.len() {
        return Err(StoreDagCoreError::HotswapEntryCountShrank);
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

/// Verus-verified 64-byte `NDEP` dependency table record parser (`[P2-8]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(rec) => {
                (off as int) + (STORE_DEP_RECORD_BYTES as int) <= bytes@.len()
                    && rec == spec_store_dep_record_at(bytes@, off as int)
            },
            Err(StoreDepCoreError::DepRecordOutOfBounds) => {
                (off as int) + (STORE_DEP_RECORD_BYTES as int) > bytes@.len()
            },
            Err(_) => false,
        },
))]
pub fn parse_store_dep_record(
    bytes: &[u8],
    off: usize,
) -> Result<StoreDepRecordCore, StoreDepCoreError> {
    if bytes.len() < STORE_DEP_RECORD_BYTES || off > bytes.len() - STORE_DEP_RECORD_BYTES {
        return Err(StoreDepCoreError::DepRecordOutOfBounds);
    }
    let dep_artifact_blake3 = match parse_contract_id256(bytes, off) {
        Some(v) => v,
        None => return Err(StoreDepCoreError::DepRecordOutOfBounds),
    };
    let dep_abi_id = match parse_contract_id256(bytes, off + 32usize) {
        Some(v) => v,
        None => return Err(StoreDepCoreError::DepRecordOutOfBounds),
    };
    Ok(StoreDepRecordCore {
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
) -> Result<(), StoreDepCoreError> {
    if slot_idx >= table_slots.len() {
        return Err(StoreDepCoreError::InvalidHotswapSlot);
    }
    if !contract_id256_eq(table_slots[slot_idx], old_key) {
        return Err(StoreDepCoreError::HotswapOldKeyMismatch);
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
                return Err(StoreDepCoreError::HotswapDepEvicted);
            }
            return Err(StoreDepCoreError::HotswapDepNotAdmitted);
        }
        d = d.saturating_add(1);
    }

    Ok(())
}

/// Verus-verified bounded topological cycle-freedom validator for Store-Native CAS DAGs (`[P2-8]`, `[P3-9]`).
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
pub fn validate_store_dep_graph_acyclic(
    num_nodes: usize,
    edge_from: &[usize],
    edge_to: &[usize],
    rank_buf: &mut [usize],
) -> Result<(), StoreDepCoreError> {
    let m = edge_from.len();
    if edge_to.len() != m {
        return Err(StoreDepCoreError::DepGraphEdgeSliceMismatch);
    }
    if rank_buf.len() < num_nodes {
        return Err(StoreDepCoreError::DepGraphRankBufTooShort);
    }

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
            return Err(StoreDepCoreError::DepGraphNodeOutOfBounds);
        }
        e_chk = e_chk + 1;
    }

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
                    None => return Err(StoreDepCoreError::DepGraphCycle),
                };
                if next_rank >= num_nodes {
                    return Err(StoreDepCoreError::DepGraphCycle);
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
            return Err(StoreDepCoreError::DepGraphCycle);
        }
        e_ver = e_ver + 1;
    }

    Ok(())
}
