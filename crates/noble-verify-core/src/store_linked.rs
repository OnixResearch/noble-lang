#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX `NSTO` v1 Store-Linked Artifact
//! Parser, Deterministic Builder, and `O(artifacts)` `ArtifactBaseTableCore`
//! State Machine.
//!
//! Delegates all framing, trampoline, gap, W^X base-region disjointness, and
//! monotone hot-swap subsumption (`c_new ⊑ c_old`) checks directly to the
//! Verus-verified `#![no_std]` core in `noble_pcc_elf_core::store_link_core`.
//!
//! TCB Invariants:
//! - `#![no_std]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` wildcards,
//!   ZERO `unwrap()`/`expect()`/`panic!()` in production code, ZERO `Deserialize`.
//! - Sealed private-field [`NstoArtifact`] minted solely by [`parse_and_verify_nsto`].

use alloc::{
    collections::BTreeSet,
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::store_link_core::{
    align_up_16_u64, check_hotswap_dep_not_evicted, check_nsto_hotswap_subsumption,
    parse_nsto_dep_record, parse_nsto_entry_record, parse_nsto_header,
    resolve_base_table_slot_addr, validate_base_table_disjoint_wx, validate_nsto_code_gaps,
    validate_nsto_contract_ids_unique, validate_nsto_entry_table, validate_nsto_trampolines,
    validate_nsto_zero_padding_gap, ContractId256, NstoBaseRegion, NstoCoreError, NstoEntryRecord,
    NSTO_A64_B_OPCODE_VAL, NSTO_A64_BRK0, NSTO_A64_IMM26_MAX_FWD, NSTO_A64_NOP, NSTO_CODE_ALIGN,
    NSTO_DEP_RECORD_BYTES, NSTO_ENTRY_RECORD_BYTES, NSTO_HEADER_BYTES, NSTO_ISA_AARCH64_NEON,
    NSTO_ISA_X86_64_BASELINE, NSTO_MAGIC, NSTO_MAX_BASE_SLOTS, NSTO_MAX_DEPS, NSTO_MAX_ENTRIES,
    NSTO_MAX_FILE_BYTES as CORE_NSTO_MAX_FILE_BYTES, NSTO_MAX_GAP_BYTES, NSTO_TRAMPOLINE_STRIDE,
    NSTO_VERSION, NSTO_WX_PAGE_SIZE_4K, NSTO_X86_INT3, NSTO_X86_JMP_REL32_OPCODE,
    NSTO_X86_MAX_FWD_REL32,
};
pub use noble_pcc_elf_core::store_link_core::{validate_nsto_dep_graph_acyclic, NstoDepCoreError};

use crate::pqc_lms::ct_root_eq;

/// Maximum permitted `NSTO` v1 artifact byte length (`64 MiB`, shared with Verus `store_link_core`).
pub const NSTO_MAX_FILE_BYTES: u64 = CORE_NSTO_MAX_FILE_BYTES;
/// Domain separation prefix for `NSTO` v1 W^X RX code-image BLAKE3 digest.
pub const NSTO_CODE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-code/v1\0";
/// Domain separation prefix for `ArtifactBaseTableCore` state digest.
pub const NSTO_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-base-table/v1\0";

const _: () = assert!(NSTO_HEADER_BYTES == 48);
const _: () = assert!(NSTO_DEP_RECORD_BYTES == 64);
const _: () = assert!(NSTO_ENTRY_RECORD_BYTES == 64);
const _: () = assert!(NSTO_TRAMPOLINE_STRIDE == 8);
const _: () = assert!(NSTO_CODE_ALIGN == 16);
const _: () = assert!(NSTO_MAX_ENTRIES == 4096);
const _: () = assert!(NSTO_MAX_DEPS == 64);
const _: () = assert!(NSTO_MAX_BASE_SLOTS == 64);
const _: () = assert!(NSTO_MAX_GAP_BYTES == 15);
const _: () = assert!(NSTO_MAX_FILE_BYTES == 64 * 1024 * 1024);
const _: () = assert!(NSTO_MAX_FILE_BYTES <= i32::MAX as u64);
const _: () = assert!(NSTO_WX_PAGE_SIZE_4K == 4096);

/// Closed ISA profile enum supported by `NSTO` v1 binaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Baseline => NSTO_ISA_X86_64_BASELINE,
            Self::Aarch64Neon => NSTO_ISA_AARCH64_NEON,
        }
    }

    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id {
            NSTO_ISA_X86_64_BASELINE => Some(Self::X86_64Baseline),
            NSTO_ISA_AARCH64_NEON => Some(Self::Aarch64Neon),
            _ => None,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64-baseline",
            Self::Aarch64Neon => "aarch64-neon",
        }
    }
}

/// Exhaustive machine-readable error kind for `NSTO` v1 parsing, building, and base-table ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoErrorKind {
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
    HotswapIsaMismatch,
    ArtifactPinMismatch,
    CodePinMismatch,
    IsaPinMismatch,
    BuildInvalid,
}

impl NstoErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::TruncatedHeader => "E_NSTO_TRUNCATED_HEADER",
            Self::BadMagic => "E_NSTO_BAD_MAGIC",
            Self::UnsupportedVersion => "E_NSTO_UNSUPPORTED_VERSION",
            Self::NonZeroFlags => "E_NSTO_NONZERO_FLAGS",
            Self::UnsupportedIsa => "E_NSTO_UNSUPPORTED_ISA",
            Self::ZeroEntries => "E_NSTO_ZERO_ENTRIES",
            Self::EntryCountExceedsMax => "E_NSTO_ENTRY_COUNT_EXCEEDS_MAX",
            Self::DepCountExceedsMax => "E_NSTO_DEP_COUNT_EXCEEDS_MAX",
            Self::BadTrampolineStride => "E_NSTO_BAD_TRAMPOLINE_STRIDE",
            Self::LayoutOverflow => "E_NSTO_LAYOUT_OVERFLOW",
            Self::CodeOffsetMismatch => "E_NSTO_CODE_OFFSET_MISMATCH",
            Self::CodeTooShortForTrampolines => "E_NSTO_CODE_TOO_SHORT",
            Self::TotalLenMismatch => "E_NSTO_TOTAL_LEN_MISMATCH",
            Self::FileTooLarge => "E_NSTO_FILE_TOO_LARGE",
            Self::BadCodeAlignment => "E_NSTO_BAD_CODE_ALIGNMENT",
            Self::NonZeroPaddingByte => "E_NSTO_NONZERO_PADDING",
            Self::EntryOutOfBounds => "E_NSTO_ENTRY_OOB",
            Self::SlotIndexMismatch => "E_NSTO_SLOT_INDEX_MISMATCH",
            Self::BodyBeforeTrampolines => "E_NSTO_BODY_BEFORE_TRAMPOLINES",
            Self::EmptyBody => "E_NSTO_EMPTY_BODY",
            Self::BodyOutOfBounds => "E_NSTO_BODY_OOB",
            Self::BodyOrderOrOverlap => "E_NSTO_BODY_OVERLAP",
            Self::BodyGapExceedsMax => "E_NSTO_GAP_EXCEEDS_MAX",
            Self::NonZeroEntryReserved => "E_NSTO_NONZERO_ENTRY_RESERVED",
            Self::BadBodyAlignment => "E_NSTO_BAD_BODY_ALIGNMENT",
            Self::DuplicateContractId => "E_NSTO_DUPLICATE_CONTRACT_ID",
            Self::TrampolineOutOfBounds => "E_NSTO_TRAMPOLINE_OOB",
            Self::BadTrampolineOpcode => "E_NSTO_BAD_TRAMPOLINE_OPCODE",
            Self::TrampolineTargetMismatch => "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
            Self::BadTrampolinePadding => "E_NSTO_BAD_TRAMPOLINE_PADDING",
            Self::TrampolineDisplacementOverflow => "E_NSTO_TRAMPOLINE_DISP_OVERFLOW",
            Self::UnverifiedGapByte => "E_NSTO_UNVERIFIED_GAP_BYTE",
            Self::BaseTableExceedsMax => "E_NSTO_BASE_TABLE_FULL",
            Self::NullOrEmptyBaseRegion => "E_NSTO_NULL_OR_EMPTY_BASE",
            Self::UnalignedBaseAddress => "E_NSTO_UNALIGNED_BASE",
            Self::BaseRegionOverflow => "E_NSTO_BASE_OVERFLOW",
            Self::BaseRegionsOverlap => "E_NSTO_BASE_OVERLAP",
            Self::InvalidBaseSlotIndex => "E_NSTO_INVALID_BASE_SLOT",
            Self::InvalidEntrySlotIndex => "E_NSTO_INVALID_ENTRY_SLOT",
            Self::SlotAddressOverflow => "E_NSTO_SLOT_ADDR_OVERFLOW",
            Self::HotswapEntryCountShrank => "E_NSTO_HOTSWAP_ENTRY_COUNT_SHRANK",
            Self::HotswapContractMismatch => "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
            Self::HotswapCapEscalation => "E_NSTO_HOTSWAP_CAP_ESCALATION",
            Self::HotswapStackWidened => "E_NSTO_HOTSWAP_STACK_WIDENED",
            Self::HotswapIsaMismatch => "E_NSTO_HOTSWAP_ISA_MISMATCH",
            Self::ArtifactPinMismatch => "E_NSTO_ARTIFACT_PIN_MISMATCH",
            Self::CodePinMismatch => "E_NSTO_CODE_PIN_MISMATCH",
            Self::IsaPinMismatch => "E_NSTO_ISA_PIN_MISMATCH",
            Self::BuildInvalid => "E_NSTO_BUILD_INVALID",
        }
    }

    pub const fn from_core(err: NstoCoreError) -> Self {
        match err {
            NstoCoreError::TruncatedHeader => Self::TruncatedHeader,
            NstoCoreError::BadMagic => Self::BadMagic,
            NstoCoreError::UnsupportedVersion => Self::UnsupportedVersion,
            NstoCoreError::NonZeroFlags => Self::NonZeroFlags,
            NstoCoreError::UnsupportedIsa => Self::UnsupportedIsa,
            NstoCoreError::ZeroEntries => Self::ZeroEntries,
            NstoCoreError::EntryCountExceedsMax => Self::EntryCountExceedsMax,
            NstoCoreError::DepCountExceedsMax => Self::DepCountExceedsMax,
            NstoCoreError::BadTrampolineStride => Self::BadTrampolineStride,
            NstoCoreError::LayoutOverflow => Self::LayoutOverflow,
            NstoCoreError::CodeOffsetMismatch => Self::CodeOffsetMismatch,
            NstoCoreError::CodeTooShortForTrampolines => Self::CodeTooShortForTrampolines,
            NstoCoreError::TotalLenMismatch => Self::TotalLenMismatch,
            NstoCoreError::FileTooLarge => Self::FileTooLarge,
            NstoCoreError::BadCodeAlignment => Self::BadCodeAlignment,
            NstoCoreError::NonZeroPaddingByte => Self::NonZeroPaddingByte,
            NstoCoreError::EntryOutOfBounds => Self::EntryOutOfBounds,
            NstoCoreError::SlotIndexMismatch => Self::SlotIndexMismatch,
            NstoCoreError::BodyBeforeTrampolines => Self::BodyBeforeTrampolines,
            NstoCoreError::EmptyBody => Self::EmptyBody,
            NstoCoreError::BodyOutOfBounds => Self::BodyOutOfBounds,
            NstoCoreError::BodyOrderOrOverlap => Self::BodyOrderOrOverlap,
            NstoCoreError::BodyGapExceedsMax => Self::BodyGapExceedsMax,
            NstoCoreError::NonZeroEntryReserved => Self::NonZeroEntryReserved,
            NstoCoreError::BadBodyAlignment => Self::BadBodyAlignment,
            NstoCoreError::DuplicateContractId => Self::DuplicateContractId,
            NstoCoreError::TrampolineOutOfBounds => Self::TrampolineOutOfBounds,
            NstoCoreError::BadTrampolineOpcode => Self::BadTrampolineOpcode,
            NstoCoreError::TrampolineTargetMismatch => Self::TrampolineTargetMismatch,
            NstoCoreError::BadTrampolinePadding => Self::BadTrampolinePadding,
            NstoCoreError::TrampolineDisplacementOverflow => Self::TrampolineDisplacementOverflow,
            NstoCoreError::UnverifiedGapByte => Self::UnverifiedGapByte,
            NstoCoreError::BaseTableExceedsMax => Self::BaseTableExceedsMax,
            NstoCoreError::NullOrEmptyBaseRegion => Self::NullOrEmptyBaseRegion,
            NstoCoreError::UnalignedBaseAddress => Self::UnalignedBaseAddress,
            NstoCoreError::BaseRegionOverflow => Self::BaseRegionOverflow,
            NstoCoreError::BaseRegionsOverlap => Self::BaseRegionsOverlap,
            NstoCoreError::InvalidBaseSlotIndex => Self::InvalidBaseSlotIndex,
            NstoCoreError::InvalidEntrySlotIndex => Self::InvalidEntrySlotIndex,
            NstoCoreError::SlotAddressOverflow => Self::SlotAddressOverflow,
            NstoCoreError::HotswapEntryCountShrank => Self::HotswapEntryCountShrank,
            NstoCoreError::HotswapContractMismatch => Self::HotswapContractMismatch,
            NstoCoreError::HotswapCapEscalation => Self::HotswapCapEscalation,
            NstoCoreError::HotswapStackWidened => Self::HotswapStackWidened,
        }
    }
}

/// Structured fail-closed error returned by the `#![no_std]` `NSTO` verifier and base table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoError {
    pub kind: NstoErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NstoError {
    pub fn new(kind: NstoErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }

    pub fn from_core(err: NstoCoreError, context: &str) -> Self {
        let kind = NstoErrorKind::from_core(err);
        Self::new(kind, format!("{context}: {err:?}"))
    }
}

impl fmt::Display for NstoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NstoError {}

/// Imported immutable store artifact dependency record (`64` bytes on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoDepRecord {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Input specification for one exported entry when constructing an `NSTO` v1 binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoEntrySpec {
    pub contract_id: [u8; 32],
    pub body: Vec<u8>,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
}

/// Sealed verified view of a single exported `NSTO` v1 entry record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NstoEntryView {
    contract_id: [u8; 32],
    core_record: NstoEntryRecord,
}

impl NstoEntryView {
    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn slot_index(&self) -> u32 {
        self.core_record.slot_index
    }

    pub const fn body_offset(&self) -> u32 {
        self.core_record.body_offset
    }

    pub const fn body_len(&self) -> u32 {
        self.core_record.body_len
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.core_record.stack_bound_bytes
    }

    pub const fn cap_mask(&self) -> u64 {
        self.core_record.cap_mask
    }

    pub const fn core_record(&self) -> NstoEntryRecord {
        self.core_record
    }
}

/// Sealed, structurally & trampoline-verified `NSTO` v1 artifact minted solely by
/// [`parse_and_verify_nsto`], [`parse_and_verify_nsto_pinned`], or
/// [`parse_and_verify_nsto_with_pins`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoArtifact {
    version: u32,
    isa: NstoIsa,
    entry_count: u32,
    dep_count: u32,
    trampoline_stride: u32,
    code_offset: u64,
    code_len: u64,
    trampoline_end: u64,
    deps: Vec<NstoDepRecord>,
    entries: Vec<NstoEntryView>,
    code_bytes: Vec<u8>,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
}

impl NstoArtifact {
    pub const fn version(&self) -> u32 {
        self.version
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    pub const fn trampoline_stride(&self) -> u32 {
        self.trampoline_stride
    }

    pub const fn code_offset(&self) -> u64 {
        self.code_offset
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn trampoline_end(&self) -> u64 {
        self.trampoline_end
    }

    pub fn deps(&self) -> &[NstoDepRecord] {
        &self.deps
    }

    pub fn entries(&self) -> &[NstoEntryView] {
        &self.entries
    }

    pub fn code_bytes(&self) -> &[u8] {
        &self.code_bytes
    }

    pub fn entry_body_bytes(&self, slot_idx: u32) -> Option<&[u8]> {
        let entry = self.entries.get(slot_idx as usize)?;
        let start = entry.body_offset() as usize;
        let end = start.checked_add(entry.body_len() as usize)?;
        self.code_bytes.get(start..end)
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> [u8; 32] {
        self.code_blake3
    }

    /// Every byte in the W^X RX image is either a verified 8-byte entry trampoline,
    /// a declared verified function body, or a bounded ISA-legal trap/NOP gap byte.
    pub const fn unverified_code_bytes(&self) -> u64 {
        0u64
    }
}

/// Computes the domain-separated BLAKE3 digest of an `NSTO` W^X RX code image.
pub fn compute_nsto_code_blake3(code_bytes: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_CODE_DIGEST_DOMAIN);
    hasher.update(code_bytes);
    *hasher.finalize().as_bytes()
}

/// Computes the raw whole-artifact BLAKE3 digest of an `NSTO` v1 binary.
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(nsto_bytes).as_bytes()
}

fn contract_id256_to_bytes(cid: ContractId256) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&cid.w0.to_le_bytes());
    out[8..16].copy_from_slice(&cid.w1.to_le_bytes());
    out[16..24].copy_from_slice(&cid.w2.to_le_bytes());
    out[24..32].copy_from_slice(&cid.w3.to_le_bytes());
    out
}

fn bytes_to_contract_id256(b: [u8; 32]) -> ContractId256 {
    let w = |o: usize| u64::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3], b[o + 4], b[o + 5], b[o + 6], b[o + 7]]);
    ContractId256 { w0: w(0), w1: w(8), w2: w(16), w3: w(24) }
}

/// Delegates hot-swap non-self-eviction dependency verification to Verus `check_hotswap_dep_not_evicted`.
pub fn check_hotswap_deps_survive(
    slot_idx: usize, old_key: [u8; 32], new_key: [u8; 32],
    new_deps: &[NstoDepRecord], table_slots: &[[u8; 32]],
) -> Result<(), NstoDepCoreError> {
    let dep_ids: Vec<ContractId256> = new_deps.iter().map(|d| bytes_to_contract_id256(d.dep_artifact_blake3)).collect();
    let slot_ids: Vec<ContractId256> = table_slots.iter().copied().map(bytes_to_contract_id256).collect();
    check_hotswap_dep_not_evicted(slot_idx, bytes_to_contract_id256(old_key), bytes_to_contract_id256(new_key), &dep_ids, &slot_ids)
}

/// Parses and completely verifies an `NSTO` v1 binary in `#![no_std]` + `alloc`.
///
/// Enforces:
/// 1. 48-byte fixed header, magic, version `1`, `flags == 0`, closed ISA (`3`/`4`),
///    `bytes.len() <= NSTO_MAX_FILE_BYTES` (`64 MiB`), `entry_count ∈ 1..=4096`,
///    `dep_count ∈ 0..=64`, `trampoline_stride == 8`, exact 16B-aligned `code_offset`,
///    AArch64 `code_len % 4 == 0`, and exact `code_offset + code_len == bytes.len()`.
/// 2. Zero-padding gap `[table_end..code_offset)` strictly all `0x00`.
/// 3. Entry table records (`slot_index == idx`, `reserved == 0`, `body_offset >= tramp_end`,
///    strictly ascending disjoint bodies, unique `contract_id` via Verus up to `4096`,
///    gaps `<= 15 B`, AArch64 4-byte `body_offset` and `body_len` alignment).
/// 4. Every 8-byte entry trampoline (`0xE9 rel32; 0xCC×3` on x86-64; `B imm26; BRK #0` on AArch64).
/// 5. Every leading, inter-body, and trailing code gap (`0xCC`/`0x90` on x86-64;
///    4B-aligned `NOP`/`BRK #0` on AArch64 — zero unverified bytes).
pub fn parse_and_verify_nsto(bytes: &[u8]) -> Result<NstoArtifact, NstoError> {
    let hdr = parse_nsto_header(bytes)
        .map_err(|e| NstoError::from_core(e, "NSTO header validation failed"))?;
    let isa = NstoIsa::from_wire_id(hdr.isa_wire_id).ok_or_else(|| {
        NstoError::new(
            NstoErrorKind::UnsupportedIsa,
            format!("unsupported NSTO ISA wire id {}", hdr.isa_wire_id),
        )
    })?;

    let dep_count_usize = hdr.dep_count as usize;
    let entry_count_usize = hdr.entry_count as usize;
    let table_end_usize = usize::try_from(hdr.table_end).map_err(|_| {
        NstoError::new(NstoErrorKind::LayoutOverflow, "table_end exceeds usize")
    })?;
    let code_offset_usize = usize::try_from(hdr.code_offset).map_err(|_| {
        NstoError::new(NstoErrorKind::LayoutOverflow, "code_offset exceeds usize")
    })?;
    let code_len_usize = usize::try_from(hdr.code_len).map_err(|_| {
        NstoError::new(NstoErrorKind::LayoutOverflow, "code_len exceeds usize")
    })?;
    let code_end_usize = code_offset_usize
        .checked_add(code_len_usize)
        .ok_or_else(|| NstoError::new(NstoErrorKind::LayoutOverflow, "code_offset + code_len overflow"))?;
    if code_end_usize != bytes.len() {
        return Err(NstoError::new(
            NstoErrorKind::TotalLenMismatch,
            format!(
                "code_offset ({code_offset_usize}) + code_len ({code_len_usize}) != total len ({})",
                bytes.len()
            ),
        ));
    }

    let mut deps = Vec::with_capacity(dep_count_usize);
    for idx in 0..dep_count_usize {
        let rec_off = NSTO_HEADER_BYTES + idx * NSTO_DEP_RECORD_BYTES;
        let dep_core = parse_nsto_dep_record(bytes, rec_off).map_err(|_| {
            NstoError::new(NstoErrorKind::TotalLenMismatch, "NSTO dep record OOB")
        })?;
        deps.push(NstoDepRecord {
            dep_artifact_blake3: contract_id256_to_bytes(dep_core.dep_artifact_blake3),
            dep_abi_id: contract_id256_to_bytes(dep_core.dep_abi_id),
        });
    }

    let entry_table_start = NSTO_HEADER_BYTES + dep_count_usize * NSTO_DEP_RECORD_BYTES;
    let mut core_entries = Vec::with_capacity(entry_count_usize);
    let mut entry_views = Vec::with_capacity(entry_count_usize);

    for idx in 0..entry_count_usize {
        let rec_off = entry_table_start + idx * NSTO_ENTRY_RECORD_BYTES;
        let rec = parse_nsto_entry_record(bytes, rec_off)
            .map_err(|e| NstoError::from_core(e, "NSTO entry record parse failed"))?;
        let cid_bytes = contract_id256_to_bytes(rec.contract_id);
        core_entries.push(rec);
        entry_views.push(NstoEntryView {
            contract_id: cid_bytes,
            core_record: rec,
        });
    }

    validate_nsto_zero_padding_gap(bytes, table_end_usize, code_offset_usize)
        .map_err(|e| NstoError::from_core(e, "NSTO header-to-code zero padding failed"))?;

    let _last_end = validate_nsto_entry_table(&core_entries, hdr.trampoline_end, hdr.code_len, hdr.isa_wire_id)
        .map_err(|e| NstoError::from_core(e, "NSTO entry table geometry validation failed"))?;

    validate_nsto_contract_ids_unique(&core_entries)
        .map_err(|e| NstoError::from_core(e, "NSTO contract_id uniqueness check failed"))?;

    let code_slice = bytes.get(code_offset_usize..code_end_usize).ok_or_else(|| {
        NstoError::new(NstoErrorKind::TotalLenMismatch, "NSTO code slice OOB")
    })?;

    validate_nsto_trampolines(code_slice, &core_entries, hdr.isa_wire_id)
        .map_err(|e| NstoError::from_core(e, "NSTO trampoline verification failed"))?;

    validate_nsto_code_gaps(code_slice, &core_entries, hdr.isa_wire_id)
        .map_err(|e| NstoError::from_core(e, "NSTO code gap verification failed"))?;

    let artifact_blake3 = compute_nsto_artifact_blake3(bytes);
    let code_blake3 = compute_nsto_code_blake3(code_slice);

    Ok(NstoArtifact {
        version: hdr.version,
        isa,
        entry_count: hdr.entry_count,
        dep_count: hdr.dep_count,
        trampoline_stride: hdr.trampoline_stride,
        code_offset: hdr.code_offset,
        code_len: hdr.code_len,
        trampoline_end: hdr.trampoline_end,
        deps,
        entries: entry_views,
        code_bytes: code_slice.to_vec(),
        artifact_blake3,
        code_blake3,
    })
}

/// Parses, structurally & trampoline-verifies an `NSTO` v1 artifact via Verus-verified
/// `store_link_core`, and checks optional constant-time artifact digest, code digest,
/// and wire ISA pins.
pub fn parse_and_verify_nsto_with_pins(
    bytes: &[u8],
    expected_artifact: Option<&[u8; 32]>,
    expected_code: Option<&[u8; 32]>,
    expected_isa: Option<u32>,
) -> Result<NstoArtifact, NstoError> {
    let artifact = parse_and_verify_nsto(bytes)?;
    if let Some(expected_artifact_blake3) = expected_artifact {
        if !ct_root_eq(&artifact.artifact_blake3, expected_artifact_blake3) {
            return Err(NstoError::new(
                NstoErrorKind::ArtifactPinMismatch,
                "NSTO artifact BLAKE3 digest does not match consumer pin",
            ));
        }
    }
    if let Some(expected_code_blake3) = expected_code {
        if !ct_root_eq(&artifact.code_blake3, expected_code_blake3) {
            return Err(NstoError::new(
                NstoErrorKind::CodePinMismatch,
                "NSTO code BLAKE3 digest does not match consumer pin",
            ));
        }
    }
    if let Some(expected_isa_wire_id) = expected_isa {
        if artifact.isa.wire_id() != expected_isa_wire_id {
            return Err(NstoError::new(
                NstoErrorKind::IsaPinMismatch,
                format!(
                    "NSTO ISA wire id {} does not match pinned ISA {}",
                    artifact.isa.wire_id(),
                    expected_isa_wire_id
                ),
            ));
        }
    }
    Ok(artifact)
}

/// Parses, verifies, and checks constant-time equality against a pinned `artifact_blake3`.
pub fn parse_and_verify_nsto_pinned(
    bytes: &[u8],
    expected_artifact_blake3: &[u8; 32],
) -> Result<NstoArtifact, NstoError> {
    parse_and_verify_nsto_with_pins(bytes, Some(expected_artifact_blake3), None, None)
}

/// Deterministically builds a canonical `NSTO` v1 binary with 8-byte W^X entry
/// trampolines and 16-byte-aligned verified function bodies (zero unverified bytes).
pub fn build_nsto_bytes(
    isa: NstoIsa,
    deps: &[NstoDepRecord],
    entries: &[NstoEntrySpec],
) -> Result<Vec<u8>, NstoError> {
    if entries.is_empty() {
        return Err(NstoError::new(
            NstoErrorKind::ZeroEntries,
            "NSTO artifact must export at least 1 entry",
        ));
    }
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoError::new(
            NstoErrorKind::EntryCountExceedsMax,
            format!("entry count {} exceeds max {}", entries.len(), NSTO_MAX_ENTRIES),
        ));
    }
    if deps.len() > NSTO_MAX_DEPS as usize {
        return Err(NstoError::new(
            NstoErrorKind::DepCountExceedsMax,
            format!("dep count {} exceeds max {}", deps.len(), NSTO_MAX_DEPS),
        ));
    }

    let mut seen = BTreeSet::new();
    for (idx, e) in entries.iter().enumerate() {
        if !seen.insert(e.contract_id) {
            return Err(NstoError::new(
                NstoErrorKind::DuplicateContractId,
                format!("duplicate contract_id at input entry {idx}"),
            ));
        }
        if e.body.is_empty() {
            return Err(NstoError::new(
                NstoErrorKind::EmptyBody,
                format!("empty function body at input entry {idx}"),
            ));
        }
        if matches!(isa, NstoIsa::Aarch64Neon) && (e.body.len() % 4 != 0) {
            return Err(NstoError::new(
                NstoErrorKind::BadBodyAlignment,
                format!("AArch64 body at entry {idx} length {} is not 4-byte aligned", e.body.len()),
            ));
        }
    }

    let entry_count = entries.len() as u32;
    let dep_count = deps.len() as u32;
    let table_end_u64 = (NSTO_HEADER_BYTES as u64)
        + (dep_count as u64) * (NSTO_DEP_RECORD_BYTES as u64)
        + (entry_count as u64) * (NSTO_ENTRY_RECORD_BYTES as u64);
    let code_offset_u64 = align_up_16_u64(table_end_u64)
        .map_err(|e| NstoError::from_core(e, "code_offset align_up_16 failed"))?;
    let tramp_end_usize = (entry_count as usize) * (NSTO_TRAMPOLINE_STRIDE as usize);

    let mut code: Vec<u8> = vec![0u8; tramp_end_usize];
    let mut body_offsets: Vec<u32> = Vec::with_capacity(entries.len());

    for (idx, e) in entries.iter().enumerate() {
        let aligned_off = align_up_16_u64(code.len() as u64)
            .map_err(|err| NstoError::from_core(err, "body offset alignment overflow"))?;
        let aligned_usize = usize::try_from(aligned_off).map_err(|_| {
            NstoError::new(NstoErrorKind::LayoutOverflow, "aligned body offset exceeds usize")
        })?;
        let pad_len = aligned_usize - code.len();
        append_isa_padding(&mut code, isa, pad_len)?;

        let body_offset_u32 = u32::try_from(code.len()).map_err(|_| {
            NstoError::new(
                NstoErrorKind::TrampolineDisplacementOverflow,
                format!("body offset for entry {idx} exceeds u32"),
            )
        })?;
        let _body_len_u32 = u32::try_from(e.body.len()).map_err(|_| {
            NstoError::new(
                NstoErrorKind::BodyOutOfBounds,
                format!("body length for entry {idx} exceeds u32"),
            )
        })?;
        body_offsets.push(body_offset_u32);
        code.extend_from_slice(&e.body);
    }

    for (idx, &body_offset) in body_offsets.iter().enumerate() {
        let slot_off = idx * (NSTO_TRAMPOLINE_STRIDE as usize);
        match isa {
            NstoIsa::X86_64Baseline => {
                let next_rip = (slot_off as u64) + 5u64;
                let delta = (body_offset as u64)
                    .checked_sub(next_rip)
                    .ok_or_else(|| NstoError::new(NstoErrorKind::BuildInvalid, "x86 rel32 underflow"))?;
                if delta > NSTO_X86_MAX_FWD_REL32 {
                    return Err(NstoError::new(
                        NstoErrorKind::TrampolineDisplacementOverflow,
                        "x86 jmp rel32 exceeds i32::MAX",
                    ));
                }
                let rel32_bytes = (delta as u32).to_le_bytes();
                let tramp = [
                    NSTO_X86_JMP_REL32_OPCODE,
                    rel32_bytes[0],
                    rel32_bytes[1],
                    rel32_bytes[2],
                    rel32_bytes[3],
                    NSTO_X86_INT3,
                    NSTO_X86_INT3,
                    NSTO_X86_INT3,
                ];
                let dst = code.get_mut(slot_off..slot_off + 8).ok_or_else(|| {
                    NstoError::new(NstoErrorKind::TrampolineOutOfBounds, "trampoline slice OOB")
                })?;
                dst.copy_from_slice(&tramp);
            }
            NstoIsa::Aarch64Neon => {
                let delta = (body_offset as u64)
                    .checked_sub(slot_off as u64)
                    .ok_or_else(|| NstoError::new(NstoErrorKind::BuildInvalid, "a64 delta underflow"))?;
                if delta % 4 != 0 {
                    return Err(NstoError::new(
                        NstoErrorKind::BadBodyAlignment,
                        "AArch64 trampoline target not 4-byte aligned",
                    ));
                }
                let imm26 = delta / 4;
                if imm26 > NSTO_A64_IMM26_MAX_FWD as u64 {
                    return Err(NstoError::new(
                        NstoErrorKind::TrampolineDisplacementOverflow,
                        "AArch64 B imm26 exceeds max forward displacement",
                    ));
                }
                let b_word = (NSTO_A64_B_OPCODE_VAL | (imm26 as u32)).to_le_bytes();
                let brk_word = NSTO_A64_BRK0.to_le_bytes();
                let tramp = [
                    b_word[0], b_word[1], b_word[2], b_word[3],
                    brk_word[0], brk_word[1], brk_word[2], brk_word[3],
                ];
                let dst = code.get_mut(slot_off..slot_off + 8).ok_or_else(|| {
                    NstoError::new(NstoErrorKind::TrampolineOutOfBounds, "trampoline slice OOB")
                })?;
                dst.copy_from_slice(&tramp);
            }
        }
    }

    let code_len_u64 = code.len() as u64;
    let total_len_u64 = code_offset_u64
        .checked_add(code_len_u64)
        .ok_or_else(|| NstoError::new(NstoErrorKind::LayoutOverflow, "total_len overflow"))?;
    if total_len_u64 > NSTO_MAX_FILE_BYTES {
        return Err(NstoError::new(
            NstoErrorKind::FileTooLarge,
            format!("NSTO artifact length {total_len_u64} exceeds max {NSTO_MAX_FILE_BYTES}"),
        ));
    }
    let total_len_usize = usize::try_from(total_len_u64)
        .map_err(|_| NstoError::new(NstoErrorKind::LayoutOverflow, "total_len exceeds usize"))?;

    let mut out = Vec::with_capacity(total_len_usize);
    out.extend_from_slice(&NSTO_MAGIC);
    out.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&isa.wire_id().to_le_bytes());
    out.extend_from_slice(&entry_count.to_le_bytes());
    out.extend_from_slice(&dep_count.to_le_bytes());
    out.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    out.extend_from_slice(&code_offset_u64.to_le_bytes());
    out.extend_from_slice(&code_len_u64.to_le_bytes());

    for dep in deps {
        out.extend_from_slice(&dep.dep_artifact_blake3);
        out.extend_from_slice(&dep.dep_abi_id);
    }

    for (idx, e) in entries.iter().enumerate() {
        let body_off = *body_offsets.get(idx).ok_or_else(|| {
            NstoError::new(NstoErrorKind::BuildInvalid, "missing computed body_offset")
        })?;
        let body_len = e.body.len() as u32;
        out.extend_from_slice(&e.contract_id);
        out.extend_from_slice(&(idx as u32).to_le_bytes());
        out.extend_from_slice(&body_off.to_le_bytes());
        out.extend_from_slice(&body_len.to_le_bytes());
        out.extend_from_slice(&e.stack_bound_bytes.to_le_bytes());
        out.extend_from_slice(&e.cap_mask.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }

    let pad_bytes = (code_offset_u64 - table_end_u64) as usize;
    out.resize(out.len() + pad_bytes, 0u8);
    out.extend_from_slice(&code);

    let _verified = parse_and_verify_nsto(&out)?;
    Ok(out)
}

fn append_isa_padding(buf: &mut Vec<u8>, isa: NstoIsa, count: usize) -> Result<(), NstoError> {
    if count == 0 {
        return Ok(());
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            buf.resize(buf.len() + count, NSTO_X86_INT3);
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if count % 4 != 0 {
                return Err(NstoError::new(
                    NstoErrorKind::BadBodyAlignment,
                    "AArch64 padding length must be a multiple of 4 bytes",
                ));
            }
            let nop_bytes = NSTO_A64_NOP.to_le_bytes();
            for _ in 0..(count / 4) {
                buf.extend_from_slice(&nop_bytes);
            }
            Ok(())
        }
    }
}

/// Active immutable store-artifact slot inside [`ArtifactBaseTableCore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseTableSlot {
    dep_idx: usize,
    base_addr: u64,
    generation: u64,
    artifact: NstoArtifact,
    region: NstoBaseRegion,
}

impl BaseTableSlot {
    pub const fn dep_idx(&self) -> usize {
        self.dep_idx
    }

    pub const fn base_addr(&self) -> u64 {
        self.base_addr
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }

    pub const fn artifact(&self) -> &NstoArtifact {
        &self.artifact
    }

    pub const fn region(&self) -> NstoBaseRegion {
        self.region
    }
}

/// Pure `#![no_std]` `O(artifacts)` base-pointer table (`<= 64` W^X RX artifact slots)
/// supporting atomic zero-rebuild hot-swap under Verus-verified `c_new ⊑ c_old` subsumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactBaseTableCore {
    slots: Vec<BaseTableSlot>,
}

impl Default for ArtifactBaseTableCore {
    fn default() -> Self {
        Self::new()
    }
}

impl ArtifactBaseTableCore {
    pub fn new() -> Self {
        Self { slots: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn slot(&self, dep_idx: usize) -> Option<&BaseTableSlot> {
        self.slots.get(dep_idx)
    }

    pub fn slots(&self) -> &[BaseTableSlot] {
        &self.slots
    }

    /// Registers a verified `NstoArtifact` at 4 KiB-aligned `base_addr`, enforcing
    /// pairwise W^X disjointness via Verus-verified [`validate_base_table_disjoint_wx`].
    pub fn register_artifact(
        &mut self,
        base_addr: u64,
        artifact: NstoArtifact,
    ) -> Result<usize, NstoError> {
        let candidate = NstoBaseRegion {
            base_addr,
            code_len: artifact.code_len(),
            entry_count: artifact.entry_count(),
        };
        let mut regions = Vec::with_capacity(self.slots.len() + 1);
        for s in &self.slots {
            regions.push(s.region);
        }
        regions.push(candidate);
        validate_base_table_disjoint_wx(&regions)
            .map_err(|e| NstoError::from_core(e, "base table W^X disjointness failed"))?;

        let dep_idx = self.slots.len();
        self.slots.push(BaseTableSlot {
            dep_idx,
            base_addr,
            generation: 1u64,
            artifact,
            region: candidate,
        });
        Ok(dep_idx)
    }

    /// Resolves `(dep_idx, slot_idx)` to the exact 8-byte W^X entry trampoline address
    /// `base[dep_idx] + slot_idx * 8` via Verus-verified [`resolve_base_table_slot_addr`].
    pub fn resolve_slot_address(&self, dep_idx: usize, slot_idx: u32) -> Result<u64, NstoError> {
        let mut regions = Vec::with_capacity(self.slots.len());
        for s in &self.slots {
            regions.push(s.region);
        }
        resolve_base_table_slot_addr(&regions, dep_idx, slot_idx)
            .map_err(|e| NstoError::from_core(e, "base table slot address resolution failed"))
    }

    /// Atomically replaces `base[dep_idx]` with `(new_base_addr, new_artifact)` under:
    /// 1. Matching ISA profile (`new_artifact.isa() == old_artifact.isa()`).
    /// 2. Verus-verified monotone subsumption `c_new ⊑ c_old` ([`check_nsto_hotswap_subsumption`]):
    ///    `new_entry_count >= old_entry_count`, exact `contract_id` on `0..old_entry_count`,
    ///    `(new.cap_mask & !old.cap_mask) == 0`, `new.stack_bound_bytes <= old.stack_bound_bytes`,
    ///    independent of `body_offset` shifts.
    /// 3. Pairwise W^X disjointness against ALL active slots (including the retiring old region
    ///    to guarantee zero aliasing during the atomic base-pointer swap).
    /// 4. Strict generation monotonicity (`gen' = gen + 1`).
    ///
    /// On ANY error, the table state is completely unmodified.
    pub fn hot_swap_artifact(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_artifact: NstoArtifact,
    ) -> Result<u64, NstoError> {
        let old_slot = self.slots.get(dep_idx).ok_or_else(|| {
            NstoError::new(
                NstoErrorKind::InvalidBaseSlotIndex,
                format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len()),
            )
        })?;
        if new_artifact.isa() != old_slot.artifact.isa() {
            return Err(NstoError::new(
                NstoErrorKind::HotswapIsaMismatch,
                format!(
                    "cannot hot-swap {} artifact into {} slot",
                    new_artifact.isa().label(),
                    old_slot.artifact.isa().label()
                ),
            ));
        }
        let next_gen = old_slot.generation.checked_add(1u64).ok_or_else(|| {
            NstoError::new(NstoErrorKind::LayoutOverflow, "slot generation overflow")
        })?;

        let old_core: Vec<NstoEntryRecord> = old_slot
            .artifact
            .entries()
            .iter()
            .map(NstoEntryView::core_record)
            .collect();
        let new_core: Vec<NstoEntryRecord> = new_artifact
            .entries()
            .iter()
            .map(NstoEntryView::core_record)
            .collect();
        check_nsto_hotswap_subsumption(&new_core, &old_core)
            .map_err(|e| NstoError::from_core(e, "NSTO hot-swap subsumption c_new <= c_old failed"))?;

        let new_region = NstoBaseRegion {
            base_addr: new_base_addr,
            code_len: new_artifact.code_len(),
            entry_count: new_artifact.entry_count(),
        };

        // Validate disjointness against every active slot, including the retiring slot so
        // old and new RX pages never alias during the atomic base-pointer swap.
        let mut transition_regions = Vec::with_capacity(self.slots.len());
        for (i, s) in self.slots.iter().enumerate() {
            if i != dep_idx {
                transition_regions.push(s.region);
            }
        }
        transition_regions.push(new_region);
        validate_base_table_disjoint_wx(&transition_regions)
            .map_err(|e| NstoError::from_core(e, "hot-swap post-state W^X disjointness failed"))?;

        // Also enforce disjointness between retiring old_slot.region and new_region.
        validate_base_table_disjoint_wx(&[old_slot.region, new_region]).map_err(|e| {
            NstoError::from_core(e, "hot-swap retiring/staged W^X non-aliasing failed")
        })?;

        let slot_mut = self.slots.get_mut(dep_idx).ok_or_else(|| {
            NstoError::new(NstoErrorKind::InvalidBaseSlotIndex, "dep_idx vanished")
        })?;
        *slot_mut = BaseTableSlot {
            dep_idx,
            base_addr: new_base_addr,
            generation: next_gen,
            artifact: new_artifact,
            region: new_region,
        };
        Ok(next_gen)
    }

    /// Computes a deterministic domain-separated BLAKE3 digest binding every active
    /// base pointer, length, ISA, generation, and artifact/code hash in the table.
    pub fn table_blake3(&self) -> [u8; 32] {
        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_TABLE_DIGEST_DOMAIN);
        hasher.update(&(self.slots.len() as u32).to_le_bytes());
        for slot in &self.slots {
            let BaseTableSlot {
                dep_idx,
                base_addr,
                generation,
                artifact,
                region,
            } = slot;
            hasher.update(&(*dep_idx as u32).to_le_bytes());
            hasher.update(&base_addr.to_le_bytes());
            hasher.update(&region.code_len.to_le_bytes());
            hasher.update(&region.entry_count.to_le_bytes());
            hasher.update(&artifact.isa().wire_id().to_le_bytes());
            hasher.update(&generation.to_le_bytes());
            hasher.update(&artifact.artifact_blake3());
            hasher.update(&artifact.code_blake3());
        }
        *hasher.finalize().as_bytes()
    }
}
mod subtype_hotswap;

