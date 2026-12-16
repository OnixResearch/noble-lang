#![forbid(unsafe_code)]
//! Wave 54 Track 3: Untrusted `NSTO` v1 Store-Linked Artifact Emitter, Two-Level
//! `ArtifactBaseTable` Planner, Zero-Rebuild Atomic Hot-Swap Subsumption Planner,
//! and Cross-Artifact Caller Stub Code Generator (`noble-lower`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - This module is 100% **UNTRUSTED** (`compiler_trust_role: "untrusted"`,
//!   `execution_admitted: false`, `independent_kernel_verified: false`).
//! - It emits **ZERO** Lean source code, **ZERO** proof tactics, and **ZERO**
//!   ELF64 `ET_DYN` / `PT_DYNAMIC` / `DT_HASH` / `ld.so` structures.
//! - Every emitted x86-64 and AArch64 trampoline, alignment pad, and cross-artifact
//!   caller stub is encoded strictly through Noble's bidirectional typed LAP encoders
//!   ([`crate::x86_typed`] and [`crate::aarch64_typed`]) and roundtrip self-checked.
//!
//! **Canonical `NSTO` v1 Wire Layout (48-byte LE header):**
//! - `[0..8]`: `b"NSTO\x01\x00\x00\x00"`
//! - `[8..12]`: `version = 1`
//! - `[12..16]`: `flags = 0`
//! - `[16..20]`: `isa_wire_id` (`3` = x86_64-baseline, `4` = aarch64-neon)
//! - `[20..24]`: `entry_count` (`1..=4096`)
//! - `[24..28]`: `dep_count` (`0..=64`)
//! - `[28..32]`: `trampoline_stride = 8`
//! - `[32..40]`: `code_offset = align_up(48 + dep_count * 64 + entry_count * 64, 16)`
//! - `[40..48]`: `code_len` (`>= entry_count * 8`, `code_offset + code_len == total_len`)
//! - `[48..48 + dep_count * 64]`: Dependency table (`dep_artifact_blake3[32] || dep_abi_id[32]`)
//! - `[48 + dep_count * 64..table_end]`: Entry table (`contract_id[32] || slot_index[4] || body_offset[4] || body_len[4] || stack_bound_bytes[4] || cap_mask[8] || reserved[8]`)
//! - `[table_end..code_offset]`: Zero-padding gap (`0x00` bytes)
//! - `[code_offset..code_offset + code_len]`: W^X `RX` code image:
//!   * `[0..entry_count * 8]`: Fixed 8-byte trampolines (`E9 rel32 CC CC CC` on x86-64,
//!     `B <delta>; BRK #0` on AArch64) — ZERO `0xFF` indirect gadgets!
//!   * `[entry_count * 8..code_len]`: 16-byte-aligned contiguous verified function bodies
//!     (`0xCC` on x86-64 / `NOP` on AArch64 in `<= 15 B` alignment gaps).

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

use serde::Serialize;

use crate::aarch64_lower::{emit_builtin_aarch64_kernel, Aarch64LoweredKernel, BuiltinAarch64Kernel};
use crate::aarch64_typed::{decode_stream as decode_a64_stream, encode_stream as encode_a64_stream, A64Inst, A64Reg};
use crate::native_refine_bridge::emit_proof_carrying_rewrite_opt_bytes;
use crate::store_world_regalloc::{compile_store_world_ssa_regalloc, RegallocStoreWorldArtifact};
use crate::x86_typed::{
    decode_stream_os_bridge, AluOp, BridgeMem, Gpr, MemWidth, OsBridgeInst, RegAllocInst,
    WordWidth,
};

/// Canonical 8-byte `NSTO` v1 magic header.
pub const NSTO_MAGIC: [u8; 8] = *b"NSTO\x01\x00\x00\x00";
/// Canonical `NSTO` v1 format version.
pub const NSTO_VERSION: u32 = 1;
/// Canonical `NSTO` v1 header flags (must be `0`).
pub const NSTO_FLAGS_NONE: u32 = 0;
/// Fixed `NSTO` v1 header size in bytes.
pub const NSTO_HEADER_SIZE: usize = 48;
/// Fixed `NSTO` v1 dependency table record size in bytes.
pub const NSTO_DEP_RECORD_SIZE: usize = 64;
/// Fixed `NSTO` v1 entry table record size in bytes.
pub const NSTO_ENTRY_RECORD_SIZE: usize = 64;
/// Fixed `NSTO` v1 trampoline slot stride in bytes.
pub const NSTO_TRAMPOLINE_STRIDE: u32 = 8;
/// Required alignment for `code_offset` and emitted function body starts.
pub const NSTO_CODE_ALIGN: usize = 16;
/// Maximum allowed alignment gap between trampoline table / bodies / image tail.
pub const NSTO_MAX_ALIGN_GAP: usize = 15;
/// Maximum exported entries per `NSTO` v1 artifact.
pub const NSTO_MAX_ENTRIES: usize = 4096;
/// Maximum dependencies / `ArtifactBaseTable` slots per artifact.
pub const NSTO_MAX_DEPS: usize = 64;
/// Wire ISA identifier for `x86_64-baseline`.
pub const NSTO_ISA_WIRE_X86_64_BASELINE: u32 = 3;
/// Wire ISA identifier for `aarch64-neon`.
pub const NSTO_ISA_WIRE_AARCH64_NEON: u32 = 4;
/// Standard 4 KiB page size used to align `ArtifactBaseTable` virtual base addresses.
pub const NSTO_PAGE_SIZE: u64 = 4096;

/// Canonical domain prefix for `NSTO` RX code-image BLAKE3 digests.
pub const NSTO_CODE_HASH_DOMAIN: &[u8] = b"noble-nsto-code/v1\0";
/// Canonical domain prefix for `ArtifactBaseTable` BLAKE3 digests.
pub const NSTO_BASE_TABLE_HASH_DOMAIN: &[u8] = b"noble-nsto-base-table/v1\0";
/// Canonical domain prefix for deterministic contract digests in emitter helpers.
pub const NSTO_CONTRACT_HASH_DOMAIN: &[u8] = b"noble-contract/v1\0";
/// Canonical domain prefix for deterministic ABI digests in emitter helpers.
pub const NSTO_ABI_HASH_DOMAIN: &[u8] = b"noble-abi/v1\0";
/// Schema tag for untrusted emitted `NSTO` bundles.
pub const NSTO_BUNDLE_SCHEMA: &str = "noble-nsto-store-linked-bundle/v1";
/// Honest trust-role label for untrusted `noble-lower` output.
pub const COMPILER_TRUST_ROLE_UNTRUSTED: &str = "untrusted";

const _: () = assert!(NSTO_HEADER_SIZE == 48);
const _: () = assert!(NSTO_DEP_RECORD_SIZE == 64);
const _: () = assert!(NSTO_ENTRY_RECORD_SIZE == 64);
const _: () = assert!(NSTO_TRAMPOLINE_STRIDE == 8);
const _: () = assert!(NSTO_CODE_ALIGN == 16);
const _: () = assert!(NSTO_MAX_ALIGN_GAP == 15);
const _: () = assert!(NSTO_MAX_ENTRIES == 4096);
const _: () = assert!(NSTO_MAX_DEPS == 64);
const _: () = assert!(NSTO_ISA_WIRE_X86_64_BASELINE == 3);
const _: () = assert!(NSTO_ISA_WIRE_AARCH64_NEON == 4);

/// Strongly-typed 32-byte BLAKE3 digest newtype for `NSTO` artifacts, contracts, ABIs, and tables.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NstoDigest([u8; 32]);

impl NstoDigest {
    /// Construct from raw 32-byte digest bytes.
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Access raw 32-byte digest array.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Compute an un-prefixed BLAKE3-256 digest.
    pub fn blake3_raw(data: &[u8]) -> Self {
        Self(*blake3::hash(data).as_bytes())
    }

    /// Compute a domain-separated BLAKE3-256 digest `BLAKE3(domain || payload)`.
    pub fn blake3_domain(domain: &[u8], payload: &[u8]) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(domain);
        hasher.update(payload);
        Self(*hasher.finalize().as_bytes())
    }

    /// Compute a canonical deterministic contract digest for a named symbol and contract tag.
    pub fn derive_contract_id(symbol_name: &str, contract_tag: &str) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_CONTRACT_HASH_DOMAIN);
        hasher.update(symbol_name.as_bytes());
        hasher.update(b"\0");
        hasher.update(contract_tag.as_bytes());
        Self(*hasher.finalize().as_bytes())
    }

    /// Compute a canonical deterministic ABI digest for an ISA and ABI label.
    pub fn derive_abi_id(isa: NstoIsa, abi_label: &str) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_ABI_HASH_DOMAIN);
        hasher.update(&isa.wire_id().to_le_bytes());
        hasher.update(abi_label.as_bytes());
        Self(*hasher.finalize().as_bytes())
    }

    /// Format as lowercase 64-character hex string.
    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(64);
        for b in self.0 {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "{b:02x}");
        }
        out
    }
}

impl fmt::Debug for NstoDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NstoDigest({})", self.to_hex())
    }
}

impl fmt::Display for NstoDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

impl Serialize for NstoDigest {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_hex())
    }
}

/// Closed enumeration of supported canonical `NSTO` v1 target ISAs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    /// Canonical wire ISA identifier stored in `NSTO` header `[16..20]`.
    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Baseline => NSTO_ISA_WIRE_X86_64_BASELINE,
            Self::Aarch64Neon => NSTO_ISA_WIRE_AARCH64_NEON,
        }
    }

    /// Decode wire ISA identifier fail-closed.
    pub const fn from_wire_id(raw: u32) -> Result<Self, NstoEmitError> {
        match raw {
            NSTO_ISA_WIRE_X86_64_BASELINE => Ok(Self::X86_64Baseline),
            NSTO_ISA_WIRE_AARCH64_NEON => Ok(Self::Aarch64Neon),
            other => Err(NstoEmitError::UnsupportedIsaWireId { wire_id: other }),
        }
    }

    /// Canonical lowercase ISA string.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64-baseline",
            Self::Aarch64Neon => "aarch64-neon",
        }
    }
}

/// Closed fail-closed error taxonomy for `NSTO` emission, base-table planning, and hot-swap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NstoEmitError {
    EmptyEntries,
    TooManyEntries {
        count: usize,
        max: usize,
    },
    TooManyDeps {
        count: usize,
        max: usize,
    },
    EmptyBody {
        slot_index: u32,
    },
    UnalignedAarch64Body {
        slot_index: u32,
        body_len: usize,
    },
    DuplicateContractId {
        slot_index: u32,
        contract_id: NstoDigest,
    },
    TrampolineRangeOverflow {
        slot_index: u32,
        body_offset: u32,
    },
    CodeSizeOverflow,
    UnsupportedIsaWireId {
        wire_id: u32,
    },
    EncodeFailed {
        detail: String,
    },
    SelfCheckFailed {
        code: &'static str,
        detail: String,
    },
    BaseTableFull {
        max_slots: usize,
    },
    DepSlotOutOfBounds {
        dep_slot: u32,
        len: usize,
    },
    EntrySlotOutOfBounds {
        slot_index: u32,
        entry_count: u32,
    },
    BaseAddressZero,
    BaseAddressUnaligned {
        base_addr: u64,
    },
    BaseRegionEmpty {
        base_addr: u64,
    },
    BaseRegionOverflow {
        base_addr: u64,
        code_len: u64,
    },
    BaseRegionOverlap {
        candidate_base: u64,
        candidate_len: u64,
        conflicting_dep_slot: u32,
        conflicting_base: u64,
        conflicting_len: u64,
    },
    CallerCodeOverlapsBaseTable {
        code_len: u64,
        base_table_page_offset: i32,
    },
    InvalidStubRegister {
        reg: Gpr,
    },
    RipDispOutOfRange {
        detail: String,
    },
    HotSwapIsaMismatch {
        old_isa: NstoIsa,
        new_isa: NstoIsa,
    },
    HotSwapEntryShrink {
        old_entries: usize,
        new_entries: usize,
    },
    HotSwapContractMismatch {
        slot_index: u32,
        old_contract: NstoDigest,
        new_contract: NstoDigest,
    },
    HotSwapCapEscalation {
        slot_index: u32,
        old_cap_mask: u64,
        new_cap_mask: u64,
        escalated_bits: u64,
    },
    HotSwapStackWidened {
        slot_index: u32,
        old_stack_bytes: u32,
        new_stack_bytes: u32,
    },
    HotSwapPlanMismatch {
        detail: String,
    },
    LowerFailed {
        detail: String,
    },
}

impl NstoEmitError {
    /// Stable machine-readable error code.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::EmptyEntries => "E_NSTO_EMPTY_ENTRIES",
            Self::TooManyEntries { count: _, max: _ } => "E_NSTO_TOO_MANY_ENTRIES",
            Self::TooManyDeps { count: _, max: _ } => "E_NSTO_TOO_MANY_DEPS",
            Self::EmptyBody { slot_index: _ } => "E_NSTO_EMPTY_BODY",
            Self::UnalignedAarch64Body {
                slot_index: _,
                body_len: _,
            } => "E_NSTO_AARCH64_BODY_UNALIGNED",
            Self::DuplicateContractId {
                slot_index: _,
                contract_id: _,
            } => "E_NSTO_DUPLICATE_CONTRACT_ID",
            Self::TrampolineRangeOverflow {
                slot_index: _,
                body_offset: _,
            } => "E_NSTO_TRAMPOLINE_RANGE_OVERFLOW",
            Self::CodeSizeOverflow => "E_NSTO_CODE_SIZE_OVERFLOW",
            Self::UnsupportedIsaWireId { wire_id: _ } => "E_NSTO_UNSUPPORTED_ISA",
            Self::EncodeFailed { detail: _ } => "E_NSTO_ENCODE_FAILED",
            Self::SelfCheckFailed { code, detail: _ } => code,
            Self::BaseTableFull { max_slots: _ } => "E_NSTO_BASE_TABLE_FULL",
            Self::DepSlotOutOfBounds {
                dep_slot: _,
                len: _,
            } => "E_NSTO_DEP_SLOT_OOB",
            Self::EntrySlotOutOfBounds {
                slot_index: _,
                entry_count: _,
            } => "E_NSTO_ENTRY_SLOT_OOB",
            Self::BaseAddressZero => "E_NSTO_BASE_ADDR_ZERO",
            Self::BaseAddressUnaligned { base_addr: _ } => "E_NSTO_BASE_ADDR_UNALIGNED",
            Self::BaseRegionEmpty { base_addr: _ } => "E_NSTO_BASE_REGION_EMPTY",
            Self::BaseRegionOverflow {
                base_addr: _,
                code_len: _,
            } => "E_NSTO_BASE_OVERFLOW",
            Self::BaseRegionOverlap {
                candidate_base: _,
                candidate_len: _,
                conflicting_dep_slot: _,
                conflicting_base: _,
                conflicting_len: _,
            } => "E_NSTO_BASE_OVERLAP",
            Self::CallerCodeOverlapsBaseTable {
                code_len: _,
                base_table_page_offset: _,
            } => "E_NSTO_CALLER_CODE_OVERLAPS_BASE_TABLE",
            Self::InvalidStubRegister { reg: _ } => "E_NSTO_INVALID_STUB_REG",
            Self::RipDispOutOfRange { detail: _ } => "E_NSTO_RIP_DISP_OVERFLOW",
            Self::HotSwapIsaMismatch {
                old_isa: _,
                new_isa: _,
            } => "E_NSTO_HOTSWAP_ISA_MISMATCH",
            Self::HotSwapEntryShrink {
                old_entries: _,
                new_entries: _,
            } => "E_NSTO_HOTSWAP_ENTRY_SHRINK",
            Self::HotSwapContractMismatch {
                slot_index: _,
                old_contract: _,
                new_contract: _,
            } => "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
            Self::HotSwapCapEscalation {
                slot_index: _,
                old_cap_mask: _,
                new_cap_mask: _,
                escalated_bits: _,
            } => "E_NSTO_HOTSWAP_CAP_ESCALATION",
            Self::HotSwapStackWidened {
                slot_index: _,
                old_stack_bytes: _,
                new_stack_bytes: _,
            } => "E_NSTO_HOTSWAP_STACK_WIDENED",
            Self::HotSwapPlanMismatch { detail: _ } => "E_NSTO_HOTSWAP_PLAN_MISMATCH",
            Self::LowerFailed { detail: _ } => "E_NSTO_LOWER_FAILED",
        }
    }
}

impl fmt::Display for NstoEmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyEntries => write!(f, "{}: NSTO artifact requires at least 1 entry", self.code()),
            Self::TooManyEntries { count, max } => {
                write!(f, "{}: entry_count {count} exceeds max {max}", self.code())
            }
            Self::TooManyDeps { count, max } => {
                write!(f, "{}: dep_count {count} exceeds max {max}", self.code())
            }
            Self::EmptyBody { slot_index } => {
                write!(f, "{}: entry slot {slot_index} has empty body", self.code())
            }
            Self::UnalignedAarch64Body {
                slot_index,
                body_len,
            } => write!(
                f,
                "{}: AArch64 entry slot {slot_index} body_len {body_len} is not 4-byte aligned",
                self.code()
            ),
            Self::DuplicateContractId {
                slot_index,
                contract_id,
            } => write!(
                f,
                "{}: duplicate contract_id {contract_id} at slot {slot_index}",
                self.code()
            ),
            Self::TrampolineRangeOverflow {
                slot_index,
                body_offset,
            } => write!(
                f,
                "{}: trampoline branch displacement overflow for slot {slot_index} -> body_offset {body_offset}",
                self.code()
            ),
            Self::CodeSizeOverflow => write!(f, "{}: code image size overflow", self.code()),
            Self::UnsupportedIsaWireId { wire_id } => {
                write!(f, "{}: unsupported ISA wire_id {wire_id}", self.code())
            }
            Self::EncodeFailed { detail } => write!(f, "{}: {detail}", self.code()),
            Self::SelfCheckFailed { code, detail } => write!(f, "{code}: {detail}"),
            Self::BaseTableFull { max_slots } => {
                write!(f, "{}: ArtifactBaseTable full (max {max_slots} slots)", self.code())
            }
            Self::DepSlotOutOfBounds { dep_slot, len } => {
                write!(f, "{}: dep_slot {dep_slot} out of bounds (len={len})", self.code())
            }
            Self::EntrySlotOutOfBounds {
                slot_index,
                entry_count,
            } => write!(
                f,
                "{}: slot_index {slot_index} out of bounds (entry_count={entry_count})",
                self.code()
            ),
            Self::BaseAddressZero => {
                write!(f, "{}: base_addr must be non-zero", self.code())
            }
            Self::BaseAddressUnaligned { base_addr } => write!(
                f,
                "{}: base_addr 0x{base_addr:x} is not {NSTO_PAGE_SIZE}-byte aligned",
                self.code()
            ),
            Self::BaseRegionEmpty { base_addr } => write!(
                f,
                "{}: base region at 0x{base_addr:x} has zero code_len",
                self.code()
            ),
            Self::BaseRegionOverflow {
                base_addr,
                code_len,
            } => write!(
                f,
                "{}: base region [0x{base_addr:x} + {code_len}) overflows u64 address space",
                self.code()
            ),
            Self::BaseRegionOverlap {
                candidate_base,
                candidate_len,
                conflicting_dep_slot,
                conflicting_base,
                conflicting_len,
            } => write!(
                f,
                "{}: candidate VA range [0x{candidate_base:x}, +0x{candidate_len:x}) overlaps slot {conflicting_dep_slot} [0x{conflicting_base:x}, +0x{conflicting_len:x})",
                self.code()
            ),
            Self::CallerCodeOverlapsBaseTable {
                code_len,
                base_table_page_offset,
            } => write!(
                f,
                "{}: caller RX code_len {code_len} exceeds base_table_page_offset {base_table_page_offset}",
                self.code()
            ),
            Self::InvalidStubRegister { reg } => write!(
                f,
                "{}: invalid base-table register {} (cannot be rax or rsp)",
                self.code(),
                reg.name()
            ),
            Self::RipDispOutOfRange { detail } => write!(f, "{}: {detail}", self.code()),
            Self::HotSwapIsaMismatch { old_isa, new_isa } => write!(
                f,
                "{}: hot-swap ISA mismatch ({} -> {})",
                self.code(),
                old_isa.as_str(),
                new_isa.as_str()
            ),
            Self::HotSwapEntryShrink {
                old_entries,
                new_entries,
            } => write!(
                f,
                "{}: hot-swap entry_count shrank ({old_entries} -> {new_entries})",
                self.code()
            ),
            Self::HotSwapContractMismatch {
                slot_index,
                old_contract,
                new_contract,
            } => write!(
                f,
                "{}: slot {slot_index} contract_id mismatch ({old_contract} != {new_contract})",
                self.code()
            ),
            Self::HotSwapCapEscalation {
                slot_index,
                old_cap_mask,
                new_cap_mask,
                escalated_bits,
            } => write!(
                f,
                "{}: slot {slot_index} capability escalation (old=0x{old_cap_mask:x}, new=0x{new_cap_mask:x}, extra=0x{escalated_bits:x})",
                self.code()
            ),
            Self::HotSwapStackWidened {
                slot_index,
                old_stack_bytes,
                new_stack_bytes,
            } => write!(
                f,
                "{}: slot {slot_index} stack bound widened ({old_stack_bytes} -> {new_stack_bytes} B)",
                self.code()
            ),
            Self::HotSwapPlanMismatch { detail } => write!(f, "{}: {detail}", self.code()),
            Self::LowerFailed { detail } => write!(f, "{}: {detail}", self.code()),
        }
    }
}

impl std::error::Error for NstoEmitError {}

/// Canonical dependency entry written into the `NSTO` v1 Dependency Table (`64 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct NstoDepSpec {
    pub dep_artifact_blake3: NstoDigest,
    pub dep_abi_id: NstoDigest,
}

/// Input specification for a single exported function body inside an `NSTO` v1 artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoEntryInput {
    pub symbol_name: String,
    pub contract_id: NstoDigest,
    pub body_bytes: Vec<u8>,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
}

/// Concrete laid-out entry record stored in the `NSTO` v1 Entry Table (`64 B`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NstoEntryRecord {
    pub symbol_name: String,
    pub contract_id: NstoDigest,
    pub slot_index: u32,
    pub body_offset: u32,
    pub body_len: u32,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
    pub reserved: u64,
}

/// Complete untrusted `NSTO` v1 artifact produced by `noble-lower`.
///
/// Honest trust labels: `compiler_trust_role = "untrusted"`, `execution_admitted = false`,
/// `independent_kernel_verified = false`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EmittedNstoArtifact {
    pub schema: &'static str,
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub independent_kernel_verified: bool,
    pub isa: NstoIsa,
    pub code_offset: u64,
    pub code_len: u64,
    /// Whole-binary `NSTO` v1 file digest: `BLAKE3(nsto_bytes)`.
    pub artifact_blake3: NstoDigest,
    /// Canonical `NSTO` RX code digest: `BLAKE3("noble-nsto-code/v1\0" || rx_code)`.
    pub code_blake3: NstoDigest,
    pub deps: Vec<NstoDepSpec>,
    pub entries: Vec<NstoEntryRecord>,
    #[serde(skip)]
    entry_snapshot: Arc<[NstoEntryRecord]>,
    #[serde(skip)]
    pub nsto_bytes: Vec<u8>,
    #[serde(skip)]
    pub rx_code_bytes: Vec<u8>,
}

/// Parsed structural header & table view from [`parse_and_check_nsto_v1`] (untrusted self-check).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedNstoLayout {
    pub isa: NstoIsa,
    pub entry_count: u32,
    pub dep_count: u32,
    pub trampoline_stride: u32,
    pub code_offset: u64,
    pub code_len: u64,
    pub deps: Vec<NstoDepSpec>,
    pub entries: Vec<NstoEntryRecord>,
    /// Whole-binary `NSTO` v1 file digest: `BLAKE3(nsto_bytes)`.
    pub artifact_blake3: NstoDigest,
    /// Canonical `NSTO` RX code digest: `BLAKE3("noble-nsto-code/v1\0" || rx_code)`.
    pub code_blake3: NstoDigest,
    pub unverified_rx_bytes: usize,
}

/// Alignment helper rounding `value` up to a multiple of `align` (power of 2).
pub const fn align_up_usize(value: usize, align: usize) -> Option<usize> {
    if align == 0 || (align & (align - 1)) != 0 {
        return None;
    }
    match value.checked_add(align - 1) {
        Some(v) => Some(v & !(align - 1)),
        None => None,
    }
}

/// Compute canonical whole-file `NSTO` artifact digest `BLAKE3(nsto_bytes)`.
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> NstoDigest {
    NstoDigest::blake3_raw(nsto_bytes)
}

/// Compute canonical `NSTO` code digest `BLAKE3("noble-nsto-code/v1\0" || rx_code)`.
pub fn compute_nsto_code_blake3(rx_code: &[u8]) -> NstoDigest {
    NstoDigest::blake3_domain(NSTO_CODE_HASH_DOMAIN, rx_code)
}

/// Encode one canonical 8-byte `NSTO` v1 trampoline slot through typed LAP encoders.
///
/// - x86-64: `[0xE9, rel32_le[0..4], 0xCC, 0xCC, 0xCC]` (ZERO `0xFF` indirect gadgets!)
/// - AArch64: `[b_imm26_le[0..4], 0x00, 0x00, 0x20, 0xD4]` (`B <delta>; BRK #0`)
pub fn encode_nsto_trampoline_slot(
    isa: NstoIsa,
    slot_index: u32,
    body_offset: u32,
) -> Result<[u8; 8], NstoEmitError> {
    let slot_off = slot_index
        .checked_mul(NSTO_TRAMPOLINE_STRIDE)
        .ok_or(NstoEmitError::TrampolineRangeOverflow {
            slot_index,
            body_offset,
        })?;
    if body_offset <= slot_off {
        return Err(NstoEmitError::TrampolineRangeOverflow {
            slot_index,
            body_offset,
        });
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            let next_ip = slot_off
                .checked_add(5)
                .ok_or(NstoEmitError::TrampolineRangeOverflow {
                    slot_index,
                    body_offset,
                })?;
            let rel_u64 = u64::from(body_offset)
                .checked_sub(u64::from(next_ip))
                .ok_or(NstoEmitError::TrampolineRangeOverflow {
                    slot_index,
                    body_offset,
                })?;
            let rel32 = i32::try_from(rel_u64).map_err(|_| NstoEmitError::TrampolineRangeOverflow {
                slot_index,
                body_offset,
            })?;
            let mut buf = Vec::with_capacity(8);
            RegAllocInst::JmpRel32 { rel32 }
                .encode(&mut buf)
                .map_err(|e| NstoEmitError::EncodeFailed {
                    detail: format!("x86-64 trampoline JmpRel32 encode failed: {e}"),
                })?;
            for _ in 0..3 {
                RegAllocInst::Int3
                    .encode(&mut buf)
                    .map_err(|e| NstoEmitError::EncodeFailed {
                        detail: format!("x86-64 trampoline Int3 encode failed: {e}"),
                    })?;
            }
            if buf.len() != 8 || buf[0] != 0xE9 || buf[5] != 0xCC || buf[6] != 0xCC || buf[7] != 0xCC {
                return Err(NstoEmitError::EncodeFailed {
                    detail: format!("unexpected x86-64 trampoline encoding length={}", buf.len()),
                });
            }
            let mut out = [0u8; 8];
            out.copy_from_slice(&buf);
            Ok(out)
        }
        NstoIsa::Aarch64Neon => {
            let delta_u32 = body_offset
                .checked_sub(slot_off)
                .ok_or(NstoEmitError::TrampolineRangeOverflow {
                    slot_index,
                    body_offset,
                })?;
            if delta_u32 % 4 != 0 {
                return Err(NstoEmitError::TrampolineRangeOverflow {
                    slot_index,
                    body_offset,
                });
            }
            let byte_offset =
                i32::try_from(delta_u32).map_err(|_| NstoEmitError::TrampolineRangeOverflow {
                    slot_index,
                    body_offset,
                })?;
            let insts = [A64Inst::B { byte_offset }, A64Inst::Brk { imm16: 0 }];
            let encoded = encode_a64_stream(&insts).map_err(|e| NstoEmitError::EncodeFailed {
                detail: format!("AArch64 trampoline B+BRK encode failed: {e}"),
            })?;
            let decoded = decode_a64_stream(&encoded).map_err(|e| NstoEmitError::EncodeFailed {
                detail: format!("AArch64 trampoline LAP roundtrip decode failed: {e}"),
            })?;
            if encoded.len() != 8
                || decoded.as_slice() != insts.as_slice()
                || encoded[4..8] != [0x00, 0x00, 0x20, 0xD4]
            {
                return Err(NstoEmitError::EncodeFailed {
                    detail: "AArch64 trampoline roundtrip mismatch".to_string(),
                });
            }
            let mut out = [0u8; 8];
            out.copy_from_slice(&encoded);
            Ok(out)
        }
    }
}

fn push_alignment_padding(isa: NstoIsa, out: &mut Vec<u8>, pad_bytes: usize) -> Result<(), NstoEmitError> {
    if pad_bytes == 0 {
        return Ok(());
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            for _ in 0..pad_bytes {
                RegAllocInst::Int3
                    .encode(out)
                    .map_err(|e| NstoEmitError::EncodeFailed {
                        detail: format!("x86-64 Int3 pad encode failed: {e}"),
                    })?;
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if pad_bytes % 4 != 0 {
                return Err(NstoEmitError::EncodeFailed {
                    detail: format!("AArch64 alignment pad {pad_bytes} is not a multiple of 4"),
                });
            }
            let nop_count = pad_bytes / 4;
            let nops = vec![A64Inst::Nop; nop_count];
            let encoded = encode_a64_stream(&nops).map_err(|e| NstoEmitError::EncodeFailed {
                detail: format!("AArch64 NOP pad encode failed: {e}"),
            })?;
            out.extend_from_slice(&encoded);
            Ok(())
        }
    }
}

/// Emit a canonical, byte-exact `NSTO` v1 artifact for x86-64 or AArch64.
///
/// Enforces all structural invariants fail-closed and runs [`parse_and_check_nsto_v1`]
/// over the serialized bytes before returning.
pub fn emit_nsto_v1(
    isa: NstoIsa,
    deps: Vec<NstoDepSpec>,
    entries: Vec<NstoEntryInput>,
) -> Result<EmittedNstoArtifact, NstoEmitError> {
    if entries.is_empty() {
        return Err(NstoEmitError::EmptyEntries);
    }
    if entries.len() > NSTO_MAX_ENTRIES {
        return Err(NstoEmitError::TooManyEntries {
            count: entries.len(),
            max: NSTO_MAX_ENTRIES,
        });
    }
    if deps.len() > NSTO_MAX_DEPS {
        return Err(NstoEmitError::TooManyDeps {
            count: deps.len(),
            max: NSTO_MAX_DEPS,
        });
    }

    let entry_count = entries.len();
    let tramp_table_len = entry_count
        .checked_mul(NSTO_TRAMPOLINE_STRIDE as usize)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    let mut cursor = align_up_usize(tramp_table_len, NSTO_CODE_ALIGN)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;

    let mut seen_contracts: BTreeSet<NstoDigest> = BTreeSet::new();
    let mut laid_out: Vec<NstoEntryRecord> = Vec::with_capacity(entry_count);

    for (idx, entry) in entries.iter().enumerate() {
        let slot_index = u32::try_from(idx).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        if entry.body_bytes.is_empty() {
            return Err(NstoEmitError::EmptyBody { slot_index });
        }
        if isa == NstoIsa::Aarch64Neon && entry.body_bytes.len() % 4 != 0 {
            return Err(NstoEmitError::UnalignedAarch64Body {
                slot_index,
                body_len: entry.body_bytes.len(),
            });
        }
        if !seen_contracts.insert(entry.contract_id) {
            return Err(NstoEmitError::DuplicateContractId {
                slot_index,
                contract_id: entry.contract_id,
            });
        }
        let body_offset = u32::try_from(cursor).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        let body_len =
            u32::try_from(entry.body_bytes.len()).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        let body_end = cursor
            .checked_add(entry.body_bytes.len())
            .ok_or(NstoEmitError::CodeSizeOverflow)?;
        cursor = align_up_usize(body_end, NSTO_CODE_ALIGN).ok_or(NstoEmitError::CodeSizeOverflow)?;

        laid_out.push(NstoEntryRecord {
            symbol_name: entry.symbol_name.clone(),
            contract_id: entry.contract_id,
            slot_index,
            body_offset,
            body_len,
            stack_bound_bytes: entry.stack_bound_bytes,
            cap_mask: entry.cap_mask,
            reserved: 0,
        });
    }

    let code_len_usize = cursor;
    let mut rx_code_bytes = Vec::with_capacity(code_len_usize);

    // 1. Emit fixed 8-byte trampolines [0..entry_count * 8].
    for rec in &laid_out {
        let slot_bytes = encode_nsto_trampoline_slot(isa, rec.slot_index, rec.body_offset)?;
        rx_code_bytes.extend_from_slice(&slot_bytes);
    }

    // 2. Emit 16B-aligned contiguous bodies with verified alignment padding.
    for (rec, input) in laid_out.iter().zip(entries.iter()) {
        let target_off = rec.body_offset as usize;
        if target_off < rx_code_bytes.len() {
            return Err(NstoEmitError::CodeSizeOverflow);
        }
        let gap = target_off - rx_code_bytes.len();
        push_alignment_padding(isa, &mut rx_code_bytes, gap)?;
        rx_code_bytes.extend_from_slice(&input.body_bytes);
    }
    if code_len_usize < rx_code_bytes.len() {
        return Err(NstoEmitError::CodeSizeOverflow);
    }
    let tail_pad = code_len_usize - rx_code_bytes.len();
    push_alignment_padding(isa, &mut rx_code_bytes, tail_pad)?;

    // 3. Serialize 48-byte LE header + dep table + entry table + zero-pad + RX code.
    let deps_bytes_len = deps
        .len()
        .checked_mul(NSTO_DEP_RECORD_SIZE)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    let entries_bytes_len = laid_out
        .len()
        .checked_mul(NSTO_ENTRY_RECORD_SIZE)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    let table_end = NSTO_HEADER_SIZE
        .checked_add(deps_bytes_len)
        .and_then(|v| v.checked_add(entries_bytes_len))
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    let code_offset_usize =
        align_up_usize(table_end, NSTO_CODE_ALIGN).ok_or(NstoEmitError::CodeSizeOverflow)?;
    let total_len = code_offset_usize
        .checked_add(rx_code_bytes.len())
        .ok_or(NstoEmitError::CodeSizeOverflow)?;

    let code_offset = u64::try_from(code_offset_usize).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
    let code_len = u64::try_from(rx_code_bytes.len()).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
    let entry_count_u32 = u32::try_from(laid_out.len()).map_err(|_| NstoEmitError::CodeSizeOverflow)?;
    let dep_count_u32 = u32::try_from(deps.len()).map_err(|_| NstoEmitError::CodeSizeOverflow)?;

    let mut nsto_bytes = Vec::with_capacity(total_len);
    nsto_bytes.extend_from_slice(&NSTO_MAGIC);
    nsto_bytes.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    nsto_bytes.extend_from_slice(&NSTO_FLAGS_NONE.to_le_bytes());
    nsto_bytes.extend_from_slice(&isa.wire_id().to_le_bytes());
    nsto_bytes.extend_from_slice(&entry_count_u32.to_le_bytes());
    nsto_bytes.extend_from_slice(&dep_count_u32.to_le_bytes());
    nsto_bytes.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    nsto_bytes.extend_from_slice(&code_offset.to_le_bytes());
    nsto_bytes.extend_from_slice(&code_len.to_le_bytes());

    for dep in &deps {
        nsto_bytes.extend_from_slice(dep.dep_artifact_blake3.as_bytes());
        nsto_bytes.extend_from_slice(dep.dep_abi_id.as_bytes());
    }

    for rec in &laid_out {
        nsto_bytes.extend_from_slice(rec.contract_id.as_bytes());
        nsto_bytes.extend_from_slice(&rec.slot_index.to_le_bytes());
        nsto_bytes.extend_from_slice(&rec.body_offset.to_le_bytes());
        nsto_bytes.extend_from_slice(&rec.body_len.to_le_bytes());
        nsto_bytes.extend_from_slice(&rec.stack_bound_bytes.to_le_bytes());
        nsto_bytes.extend_from_slice(&rec.cap_mask.to_le_bytes());
        nsto_bytes.extend_from_slice(&rec.reserved.to_le_bytes());
    }

    let zero_gap = code_offset_usize - nsto_bytes.len();
    nsto_bytes.resize(nsto_bytes.len() + zero_gap, 0x00);
    nsto_bytes.extend_from_slice(&rx_code_bytes);

    // 4. Fail-closed wire self-check.
    let checked = parse_and_check_nsto_v1(&nsto_bytes)?;
    if checked.unverified_rx_bytes != 0 {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_UNVERIFIED_RX_BYTES",
            detail: format!("non-zero unverified RX bytes: {}", checked.unverified_rx_bytes),
        });
    }

    let entry_snapshot: Arc<[NstoEntryRecord]> = Arc::from(laid_out.as_slice());

    Ok(EmittedNstoArtifact {
        schema: NSTO_BUNDLE_SCHEMA,
        compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
        execution_admitted: false,
        independent_kernel_verified: false,
        isa,
        code_offset,
        code_len,
        artifact_blake3: checked.artifact_blake3,
        code_blake3: checked.code_blake3,
        deps,
        entries: laid_out,
        entry_snapshot,
        nsto_bytes,
        rx_code_bytes,
    })
}

fn read_u32_le_slice(buf: &[u8], off: usize) -> Result<u32, NstoEmitError> {
    let end = off.checked_add(4).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: "u32 offset overflow".to_string(),
    })?;
    let bytes = buf.get(off..end).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: format!("truncated u32 at offset {off}"),
    })?;
    let arr: [u8; 4] = [bytes[0], bytes[1], bytes[2], bytes[3]];
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le_slice(buf: &[u8], off: usize) -> Result<u64, NstoEmitError> {
    let end = off.checked_add(8).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: "u64 offset overflow".to_string(),
    })?;
    let bytes = buf.get(off..end).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: format!("truncated u64 at offset {off}"),
    })?;
    let arr: [u8; 8] = [
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ];
    Ok(u64::from_le_bytes(arr))
}

fn read_digest32_slice(buf: &[u8], off: usize) -> Result<NstoDigest, NstoEmitError> {
    let end = off.checked_add(32).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: "digest32 offset overflow".to_string(),
    })?;
    let bytes = buf.get(off..end).ok_or(NstoEmitError::SelfCheckFailed {
        code: "E_NSTO_TRUNCATED",
        detail: format!("truncated 32-byte digest at offset {off}"),
    })?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(bytes);
    Ok(NstoDigest::from_bytes(arr))
}

fn check_rx_gap_bytes(isa: NstoIsa, gap: &[u8]) -> Result<(), NstoEmitError> {
    if gap.len() > NSTO_MAX_ALIGN_GAP {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_GAP_TOO_LARGE",
            detail: format!("RX gap {} B exceeds max {NSTO_MAX_ALIGN_GAP} B", gap.len()),
        });
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            if gap.iter().any(|&b| b != 0xCC && b != 0x90) {
                return Err(NstoEmitError::SelfCheckFailed {
                    code: "E_NSTO_DIRTY_RX_GAP",
                    detail: "x86-64 RX gap contains byte outside {0xCC, 0x90}".to_string(),
                });
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if gap.len() % 4 != 0 {
                return Err(NstoEmitError::SelfCheckFailed {
                    code: "E_NSTO_DIRTY_RX_GAP",
                    detail: "AArch64 RX gap is not 4-byte aligned".to_string(),
                });
            }
            for chunk in gap.chunks_exact(4) {
                if chunk != [0x1F, 0x20, 0x03, 0xD5] && chunk != [0x00, 0x00, 0x20, 0xD4] {
                    return Err(NstoEmitError::SelfCheckFailed {
                        code: "E_NSTO_DIRTY_RX_GAP",
                        detail: "AArch64 RX gap contains instruction outside {NOP, BRK #0}".to_string(),
                    });
                }
            }
            Ok(())
        }
    }
}

/// Fail-closed structural wire parser & validator matching the canonical `NSTO` v1 spec.
///
/// NOTE: This is an untrusted emitter self-check helper inside `noble-lower`; authoritative
/// verification lives in `noble-pcc-core` (Verus) and `noble-witness-check`.
pub fn parse_and_check_nsto_v1(bytes: &[u8]) -> Result<CheckedNstoLayout, NstoEmitError> {
    if bytes.len() < NSTO_HEADER_SIZE {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_TOO_SHORT",
            detail: format!("length {} < header size {NSTO_HEADER_SIZE}", bytes.len()),
        });
    }
    if bytes[0..8] != NSTO_MAGIC {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_MAGIC",
            detail: "invalid NSTO v1 magic".to_string(),
        });
    }
    let version = read_u32_le_slice(bytes, 8)?;
    if version != NSTO_VERSION {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_VERSION",
            detail: format!("unsupported NSTO version {version}"),
        });
    }
    let flags = read_u32_le_slice(bytes, 12)?;
    if flags != NSTO_FLAGS_NONE {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_NONZERO_FLAGS",
            detail: format!("unsupported NSTO flags 0x{flags:x}"),
        });
    }
    let isa = NstoIsa::from_wire_id(read_u32_le_slice(bytes, 16)?)?;
    let entry_count = read_u32_le_slice(bytes, 20)?;
    if entry_count == 0 || (entry_count as usize) > NSTO_MAX_ENTRIES {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_ENTRY_COUNT",
            detail: format!("entry_count {entry_count} outside 1..={NSTO_MAX_ENTRIES}"),
        });
    }
    let dep_count = read_u32_le_slice(bytes, 24)?;
    if (dep_count as usize) > NSTO_MAX_DEPS {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_DEP_COUNT",
            detail: format!("dep_count {dep_count} exceeds {NSTO_MAX_DEPS}"),
        });
    }
    let trampoline_stride = read_u32_le_slice(bytes, 28)?;
    if trampoline_stride != NSTO_TRAMPOLINE_STRIDE {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_STRIDE",
            detail: format!("trampoline_stride {trampoline_stride} != {NSTO_TRAMPOLINE_STRIDE}"),
        });
    }
    let code_offset = read_u64_le_slice(bytes, 32)?;
    let code_len = read_u64_le_slice(bytes, 40)?;

    let deps_bytes = (dep_count as usize) * NSTO_DEP_RECORD_SIZE;
    let entries_bytes = (entry_count as usize) * NSTO_ENTRY_RECORD_SIZE;
    let table_end = NSTO_HEADER_SIZE + deps_bytes + entries_bytes;
    let expected_code_offset = align_up_usize(table_end, NSTO_CODE_ALIGN)
        .ok_or(NstoEmitError::CodeSizeOverflow)? as u64;
    if code_offset != expected_code_offset {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_BAD_CODE_OFFSET",
            detail: format!("code_offset {code_offset} != expected {expected_code_offset}"),
        });
    }
    let min_code_len = u64::from(entry_count) * u64::from(NSTO_TRAMPOLINE_STRIDE);
    if code_len < min_code_len {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_CODE_TOO_SHORT",
            detail: format!("code_len {code_len} < trampoline table {min_code_len}"),
        });
    }
    if isa == NstoIsa::Aarch64Neon && code_len % 4 != 0 {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_AARCH64_CODE_UNALIGNED",
            detail: format!("AArch64 code_len {code_len} is not 4-byte aligned"),
        });
    }
    let expected_total = code_offset
        .checked_add(code_len)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    if expected_total != bytes.len() as u64 {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_LENGTH_MISMATCH",
            detail: format!(
                "code_offset + code_len ({expected_total}) != total_len ({})",
                bytes.len()
            ),
        });
    }

    let mut deps = Vec::with_capacity(dep_count as usize);
    let mut off = NSTO_HEADER_SIZE;
    for _ in 0..dep_count {
        let dep_artifact_blake3 = read_digest32_slice(bytes, off)?;
        let dep_abi_id = read_digest32_slice(bytes, off + 32)?;
        deps.push(NstoDepSpec {
            dep_artifact_blake3,
            dep_abi_id,
        });
        off += NSTO_DEP_RECORD_SIZE;
    }

    let mut entries = Vec::with_capacity(entry_count as usize);
    let mut seen_contracts: BTreeSet<NstoDigest> = BTreeSet::new();
    let mut prev_end = min_code_len as usize;
    let code_start = code_offset as usize;
    let rx_code = &bytes[code_start..];

    for idx in 0..entry_count {
        let contract_id = read_digest32_slice(bytes, off)?;
        let slot_index = read_u32_le_slice(bytes, off + 32)?;
        let body_offset = read_u32_le_slice(bytes, off + 36)?;
        let body_len = read_u32_le_slice(bytes, off + 40)?;
        let stack_bound_bytes = read_u32_le_slice(bytes, off + 44)?;
        let cap_mask = read_u64_le_slice(bytes, off + 48)?;
        let reserved = read_u64_le_slice(bytes, off + 56)?;

        if slot_index != idx {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_BAD_SLOT_INDEX",
                detail: format!("entry {idx} has slot_index {slot_index}"),
            });
        }
        if reserved != 0 {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_NONZERO_RESERVED",
                detail: format!("entry {idx} has non-zero reserved=0x{reserved:x}"),
            });
        }
        if !seen_contracts.insert(contract_id) {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_DUPLICATE_CONTRACT_ID",
                detail: format!("duplicate contract_id {contract_id} at slot {idx}"),
            });
        }
        if body_len == 0 {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_EMPTY_BODY",
                detail: format!("entry {idx} has body_len=0"),
            });
        }
        if isa == NstoIsa::Aarch64Neon && (body_offset % 4 != 0 || body_len % 4 != 0) {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_AARCH64_BODY_UNALIGNED",
                detail: format!(
                    "AArch64 entry {idx} body_offset={body_offset}, body_len={body_len} must be 4-byte aligned"
                ),
            });
        }
        let body_start_usize = body_offset as usize;
        let body_end_usize = body_start_usize
            .checked_add(body_len as usize)
            .ok_or(NstoEmitError::CodeSizeOverflow)?;
        if body_start_usize < prev_end || body_end_usize > rx_code.len() {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_BODY_OVERLAP_OR_OOB",
                detail: format!(
                    "entry {idx} span {body_start_usize}..{body_end_usize} violates prev_end={prev_end} / code_len={}",
                    rx_code.len()
                ),
            });
        }
        check_rx_gap_bytes(isa, &rx_code[prev_end..body_start_usize])?;

        let expected_tramp = encode_nsto_trampoline_slot(isa, idx, body_offset)?;
        let tramp_off = (idx as usize) * (NSTO_TRAMPOLINE_STRIDE as usize);
        let actual_tramp = &rx_code[tramp_off..tramp_off + 8];
        if actual_tramp != expected_tramp {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_FORGED_TRAMPOLINE",
                detail: format!("trampoline slot {idx} byte mismatch"),
            });
        }

        prev_end = body_end_usize;
        entries.push(NstoEntryRecord {
            symbol_name: format!("slot_{idx}"),
            contract_id,
            slot_index,
            body_offset,
            body_len,
            stack_bound_bytes,
            cap_mask,
            reserved,
        });
        off += NSTO_ENTRY_RECORD_SIZE;
    }

    if bytes[table_end..code_start].iter().any(|&b| b != 0) {
        return Err(NstoEmitError::SelfCheckFailed {
            code: "E_NSTO_DIRTY_ZERO_GAP",
            detail: "non-zero byte in table_end..code_offset padding gap".to_string(),
        });
    }
    check_rx_gap_bytes(isa, &rx_code[prev_end..])?;

    let artifact_blake3 = compute_nsto_artifact_blake3(bytes);
    let code_blake3 = compute_nsto_code_blake3(rx_code);

    Ok(CheckedNstoLayout {
        isa,
        entry_count,
        dep_count,
        trampoline_stride,
        code_offset,
        code_len,
        deps,
        entries,
        artifact_blake3,
        code_blake3,
        unverified_rx_bytes: 0,
    })
}

/// Addressing mode for emitted x86-64 cross-artifact caller stubs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum X86CallerStubMode {
    /// Load `base[dep_k]` from a caller-provided base-table pointer register (`mov rax, [reg + dep_k*8]`).
    BaseTableRegister { base_table_reg_enc: u8 },
    /// Load `base[dep_k]` via RIP-relative addressing into an adjacent read-only `ArtifactBaseTable` page
    /// (`mov rax, [rip + disp32]`).
    RipRelativeBaseSlot {
        base_table_page_offset: i32,
        stub_code_offset: usize,
    },
}

/// Emitted cross-artifact caller stub metadata + exact typed LAP bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CrossArtifactCallStub {
    pub isa: NstoIsa,
    pub dep_slot: u32,
    pub target_slot_index: u32,
    pub stub_byte_len: usize,
    pub lap_roundtrip_verified: bool,
    #[serde(skip)]
    pub stub_bytes: Vec<u8>,
}

/// Emit a typed LAP x86-64 cross-artifact caller stub that loads `base[dep_k]`,
/// adds `slot_i * 8`, preserves 16-byte System V stack alignment (`sub rsp, 8`),
/// calls the immutable dependency's fixed-stride trampoline (`call rax`), and returns.
///
/// Preserves all 4 System V scalar/pointer arguments (`rdi, rsi, rdx, rcx`) and all
/// callee-saved registers (`rbx, rbp, r12..r15`).
pub fn emit_x86_caller_stub(
    mode: X86CallerStubMode,
    dep_slot: u32,
    target_slot_index: u32,
) -> Result<CrossArtifactCallStub, NstoEmitError> {
    if (dep_slot as usize) >= NSTO_MAX_DEPS {
        return Err(NstoEmitError::DepSlotOutOfBounds {
            dep_slot,
            len: NSTO_MAX_DEPS,
        });
    }
    if (target_slot_index as usize) >= NSTO_MAX_ENTRIES {
        return Err(NstoEmitError::EntrySlotOutOfBounds {
            slot_index: target_slot_index,
            entry_count: NSTO_MAX_ENTRIES as u32,
        });
    }

    let dep_byte_off = i32::try_from(dep_slot.saturating_mul(8)).map_err(|_| {
        NstoEmitError::RipDispOutOfRange {
            detail: "dep_slot byte offset overflow".to_string(),
        }
    })?;
    let slot_byte_off = i32::try_from(target_slot_index.saturating_mul(8)).map_err(|_| {
        NstoEmitError::RipDispOutOfRange {
            detail: "target_slot_index byte offset overflow".to_string(),
        }
    })?;

    let mut insts: Vec<OsBridgeInst> = Vec::with_capacity(6);
    // Align stack to 16 bytes before `call rax` (entry rsp % 16 == 8 -> after sub 8, rsp % 16 == 0).
    insts.push(OsBridgeInst::AluRI8 {
        width: WordWidth::W64,
        op: AluOp::Sub,
        dst: Gpr::Rsp,
        imm8: 8,
    });

    match mode {
        X86CallerStubMode::BaseTableRegister { base_table_reg_enc } => {
            let base_reg = Gpr::from_enc(base_table_reg_enc).map_err(|e| {
                NstoEmitError::EncodeFailed {
                    detail: format!("invalid GPR encoding {base_table_reg_enc}: {e}"),
                }
            })?;
            if base_reg == Gpr::Rax || base_reg == Gpr::Rsp {
                return Err(NstoEmitError::InvalidStubRegister { reg: base_reg });
            }
            insts.push(OsBridgeInst::LoadMem {
                width: MemWidth::U64,
                dst: Gpr::Rax,
                mem: BridgeMem::base_disp(base_reg, dep_byte_off),
            });
        }
        X86CallerStubMode::RipRelativeBaseSlot {
            base_table_page_offset,
            stub_code_offset,
        } => {
            // Instruction 0 (`sub rsp, 8`) is 4 bytes; Instruction 1 (`mov rax, [rip + disp32]`)
            // is 7 bytes (`48 8B 05 disp32`), so RIP at end of Instruction 1 is `stub_code_offset + 11`.
            let next_rip = i64::try_from(stub_code_offset)
                .ok()
                .and_then(|v| v.checked_add(11))
                .ok_or_else(|| NstoEmitError::RipDispOutOfRange {
                    detail: "stub_code_offset overflow".to_string(),
                })?;
            let target_rel = i64::from(base_table_page_offset)
                .checked_add(i64::from(dep_byte_off))
                .ok_or_else(|| NstoEmitError::RipDispOutOfRange {
                    detail: "base_table_page_offset + dep_byte_off overflow".to_string(),
                })?;
            let disp64 = target_rel
                .checked_sub(next_rip)
                .ok_or_else(|| NstoEmitError::RipDispOutOfRange {
                    detail: "RIP-relative displacement underflow".to_string(),
                })?;
            let disp32 = i32::try_from(disp64).map_err(|_| NstoEmitError::RipDispOutOfRange {
                detail: format!("RIP-relative displacement {disp64} does not fit i32"),
            })?;
            insts.push(OsBridgeInst::LoadMem {
                width: MemWidth::U64,
                dst: Gpr::Rax,
                mem: BridgeMem::RipRel { disp32 },
            });
        }
    }

    if slot_byte_off > 0 {
        if let Ok(imm8) = i8::try_from(slot_byte_off) {
            insts.push(OsBridgeInst::AluRI8 {
                width: WordWidth::W64,
                op: AluOp::Add,
                dst: Gpr::Rax,
                imm8,
            });
        } else {
            insts.push(OsBridgeInst::AluRaxImm32 {
                op: AluOp::Add,
                imm32: slot_byte_off,
            });
        }
    }
    insts.push(OsBridgeInst::CallReg64(Gpr::Rax));
    insts.push(OsBridgeInst::AluRI8 {
        width: WordWidth::W64,
        op: AluOp::Add,
        dst: Gpr::Rsp,
        imm8: 8,
    });
    insts.push(OsBridgeInst::Ret);

    let mut stub_bytes = Vec::with_capacity(32);
    for (idx, inst) in insts.iter().enumerate() {
        let before = stub_bytes.len();
        inst.encode(&mut stub_bytes)
            .map_err(|e| NstoEmitError::EncodeFailed {
                detail: format!("OsBridgeInst encode failed at idx {idx}: {e}"),
            })?;
        // Double-check RIP-relative instruction layout invariant (4B sub + 7B mov).
        if matches!(
            mode,
            X86CallerStubMode::RipRelativeBaseSlot {
                base_table_page_offset: _,
                stub_code_offset: _,
            }
        ) {
            if idx == 0 && stub_bytes.len() - before != 4 {
                return Err(NstoEmitError::EncodeFailed {
                    detail: "expected 4-byte `sub rsp, 8` before RIP-relative load".to_string(),
                });
            }
            if idx == 1 && stub_bytes.len() - before != 7 {
                return Err(NstoEmitError::EncodeFailed {
                    detail: "expected 7-byte RIP-relative `mov rax, [rip + disp32]`".to_string(),
                });
            }
        }
    }

    let decoded = decode_stream_os_bridge(&stub_bytes).map_err(|e| NstoEmitError::EncodeFailed {
        detail: format!("x86-64 caller stub LAP roundtrip decode failed: {e}"),
    })?;
    if decoded != insts {
        return Err(NstoEmitError::EncodeFailed {
            detail: "x86-64 caller stub LAP roundtrip mismatch".to_string(),
        });
    }

    Ok(CrossArtifactCallStub {
        isa: NstoIsa::X86_64Baseline,
        dep_slot,
        target_slot_index,
        stub_byte_len: stub_bytes.len(),
        lap_roundtrip_verified: true,
        stub_bytes,
    })
}

/// Emit a typed LAP AArch64 cross-artifact caller stub (`ldr x16, [x17, #dep_k*8]; add x16, x16, #slot_i*8; br x16`).
///
/// Uses AAPCS64 IP0/IP1 (`x16`/`x17`) inter-procedural scratch registers, preserving all 8 argument
/// registers (`x0..=x7`), link register (`x30`), `sp`, and all callee-saved registers (`x19..=x29`).
pub fn emit_aarch64_caller_stub(
    dep_slot: u32,
    target_slot_index: u32,
) -> Result<CrossArtifactCallStub, NstoEmitError> {
    if (dep_slot as usize) >= NSTO_MAX_DEPS {
        return Err(NstoEmitError::DepSlotOutOfBounds {
            dep_slot,
            len: NSTO_MAX_DEPS,
        });
    }
    if (target_slot_index as usize) >= NSTO_MAX_ENTRIES {
        return Err(NstoEmitError::EntrySlotOutOfBounds {
            slot_index: target_slot_index,
            entry_count: NSTO_MAX_ENTRIES as u32,
        });
    }
    let dep_byte_off = u16::try_from(dep_slot.saturating_mul(8)).map_err(|_| {
        NstoEmitError::EncodeFailed {
            detail: "AArch64 dep_slot offset overflow".to_string(),
        }
    })?;
    let slot_byte_off = target_slot_index.saturating_mul(8);
    let mut insts: Vec<A64Inst> = Vec::with_capacity(4);
    insts.push(A64Inst::LdrU64 {
        rt: A64Reg::X16,
        rn: A64Reg::X17,
        byte_offset: dep_byte_off,
    });
    if slot_byte_off > 0 {
        if slot_byte_off <= 4095 {
            insts.push(A64Inst::AddImm {
                rd: A64Reg::X16,
                rn: A64Reg::X16,
                imm12: slot_byte_off as u16,
            });
        } else {
            let imm16 = u16::try_from(slot_byte_off).map_err(|_| NstoEmitError::EncodeFailed {
                detail: "AArch64 slot_byte_off exceeds u16".to_string(),
            })?;
            insts.push(A64Inst::Movz {
                rd: A64Reg::X15,
                imm16,
                hw: 0,
            });
            insts.push(A64Inst::AddReg {
                rd: A64Reg::X16,
                rn: A64Reg::X16,
                rm: A64Reg::X15,
            });
        }
    }
    insts.push(A64Inst::Br { rn: A64Reg::X16 });

    let stub_bytes = encode_a64_stream(&insts).map_err(|e| NstoEmitError::EncodeFailed {
        detail: format!("AArch64 caller stub encode failed: {e}"),
    })?;
    let decoded = decode_a64_stream(&stub_bytes).map_err(|e| NstoEmitError::EncodeFailed {
        detail: format!("AArch64 caller stub LAP roundtrip decode failed: {e}"),
    })?;
    if decoded != insts {
        return Err(NstoEmitError::EncodeFailed {
            detail: "AArch64 caller stub LAP roundtrip mismatch".to_string(),
        });
    }

    Ok(CrossArtifactCallStub {
        isa: NstoIsa::Aarch64Neon,
        dep_slot,
        target_slot_index,
        stub_byte_len: stub_bytes.len(),
        lap_roundtrip_verified: true,
        stub_bytes,
    })
}

/// Request describing one cross-artifact caller stub entry inside a caller `NSTO` artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerStubSpec {
    pub symbol_name: String,
    pub contract_id: NstoDigest,
    pub dep_slot: u32,
    pub target_slot_index: u32,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
}

/// Emit a complete x86-64 caller `NSTO` v1 artifact whose entries are RIP-relative stubs
/// reading `ArtifactBaseTable` from an adjacent read-only page at `base_table_page_offset`
/// (typically `+4096` bytes from the start of the caller's RX mapping).
pub fn emit_x86_rip_caller_nsto_artifact(
    deps: Vec<NstoDepSpec>,
    stubs: &[CallerStubSpec],
    base_table_page_offset: i32,
) -> Result<(EmittedNstoArtifact, Vec<CrossArtifactCallStub>), NstoEmitError> {
    if stubs.is_empty() {
        return Err(NstoEmitError::EmptyEntries);
    }
    let tramp_table_len = stubs
        .len()
        .checked_mul(NSTO_TRAMPOLINE_STRIDE as usize)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    let mut cursor = align_up_usize(tramp_table_len, NSTO_CODE_ALIGN)
        .ok_or(NstoEmitError::CodeSizeOverflow)?;

    let mut entries = Vec::with_capacity(stubs.len());
    let mut emitted_stubs = Vec::with_capacity(stubs.len());
    let mut expected_offsets = Vec::with_capacity(stubs.len());

    for spec in stubs {
        if (spec.dep_slot as usize) >= deps.len() {
            return Err(NstoEmitError::DepSlotOutOfBounds {
                dep_slot: spec.dep_slot,
                len: deps.len(),
            });
        }
        let stub = emit_x86_caller_stub(
            X86CallerStubMode::RipRelativeBaseSlot {
                base_table_page_offset,
                stub_code_offset: cursor,
            },
            spec.dep_slot,
            spec.target_slot_index,
        )?;
        expected_offsets.push(cursor as u32);
        let next_end = cursor
            .checked_add(stub.stub_bytes.len())
            .ok_or(NstoEmitError::CodeSizeOverflow)?;
        cursor = align_up_usize(next_end, NSTO_CODE_ALIGN).ok_or(NstoEmitError::CodeSizeOverflow)?;

        entries.push(NstoEntryInput {
            symbol_name: spec.symbol_name.clone(),
            contract_id: spec.contract_id,
            body_bytes: stub.stub_bytes.clone(),
            stack_bound_bytes: spec.stack_bound_bytes,
            cap_mask: spec.cap_mask,
        });
        emitted_stubs.push(stub);
    }

    if base_table_page_offset >= 0 && (cursor as u64) > (base_table_page_offset as u64) {
        return Err(NstoEmitError::CallerCodeOverlapsBaseTable {
            code_len: cursor as u64,
            base_table_page_offset,
        });
    }

    let artifact = emit_nsto_v1(NstoIsa::X86_64Baseline, deps, entries)?;
    if base_table_page_offset >= 0 && artifact.code_len > (base_table_page_offset as u64) {
        return Err(NstoEmitError::CallerCodeOverlapsBaseTable {
            code_len: artifact.code_len,
            base_table_page_offset,
        });
    }
    for (idx, (rec, expected_off)) in artifact
        .entries
        .iter()
        .zip(expected_offsets.iter())
        .enumerate()
    {
        if rec.body_offset != *expected_off {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_CALLER_STUB_OFFSET_MISMATCH",
                detail: format!(
                    "caller stub {idx} laid out at {} != planned {expected_off}",
                    rec.body_offset
                ),
            });
        }
    }
    Ok((artifact, emitted_stubs))
}

fn serialize_arc_entries<S: serde::Serializer>(
    entries: &Arc<[NstoEntryRecord]>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    entries.as_ref().serialize(serializer)
}

/// Registered artifact slot in the two-level `O(artifacts)` [`ArtifactBaseTable`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ArtifactBaseTableSlot {
    pub dep_slot: u32,
    pub artifact_blake3: NstoDigest,
    pub code_blake3: NstoDigest,
    pub abi_id: NstoDigest,
    pub isa: NstoIsa,
    pub base_addr: u64,
    pub entry_count: u32,
    pub code_len: u64,
    pub generation: u64,
    #[serde(serialize_with = "serialize_arc_entries")]
    pub entries: Arc<[NstoEntryRecord]>,
}

/// Per-entry body-offset shift recorded by [`ArtifactBaseTable::plan_zero_rebuild_hotswap`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HotSwapEntryDelta {
    pub slot_index: u32,
    pub contract_id: NstoDigest,
    pub old_body_offset: u32,
    pub new_body_offset: u32,
    pub old_body_len: u32,
    pub new_body_len: u32,
    pub old_stack_bound_bytes: u32,
    pub new_stack_bound_bytes: u32,
    pub old_cap_mask: u64,
    pub new_cap_mask: u64,
}

/// Verified zero-rebuild atomic hot-swap plan (`c_new ⊑ c_old`), updating ONLY `base[dep_k]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HotSwapPlan {
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub independent_kernel_verified: bool,
    pub dep_slot: u32,
    pub isa: NstoIsa,
    pub old_artifact_blake3: NstoDigest,
    pub new_artifact_blake3: NstoDigest,
    pub old_base_addr: u64,
    pub new_base_addr: u64,
    pub old_generation: u64,
    pub new_generation: u64,
    pub caller_bytes_changed: usize,
    pub relocation_writes_required: usize,
    pub old_entry_count: u32,
    pub new_entry_count: u32,
    pub table_blake3_before: NstoDigest,
    pub table_blake3_after: NstoDigest,
    pub entry_deltas: Vec<HotSwapEntryDelta>,
}

fn validate_va_region(
    base_addr: u64,
    code_len: u64,
    entry_count: u32,
) -> Result<u64, NstoEmitError> {
    if base_addr == 0 {
        return Err(NstoEmitError::BaseAddressZero);
    }
    if base_addr % NSTO_PAGE_SIZE != 0 {
        return Err(NstoEmitError::BaseAddressUnaligned { base_addr });
    }
    if code_len == 0 {
        return Err(NstoEmitError::BaseRegionEmpty { base_addr });
    }
    if entry_count == 0 {
        return Err(NstoEmitError::EmptyEntries);
    }
    let tramp_end = u64::from(entry_count)
        .checked_mul(u64::from(NSTO_TRAMPOLINE_STRIDE))
        .ok_or(NstoEmitError::CodeSizeOverflow)?;
    if code_len < tramp_end {
        return Err(NstoEmitError::CodeSizeOverflow);
    }
    base_addr
        .checked_add(code_len)
        .ok_or(NstoEmitError::BaseRegionOverflow {
            base_addr,
            code_len,
        })
}

const fn va_ranges_disjoint(a_base: u64, a_end: u64, b_base: u64, b_end: u64) -> bool {
    a_end <= b_base || b_end <= a_base
}

/// Two-level `O(artifacts)` `ArtifactBaseTable` planner (`<= 64` immutable artifact base pointers).
///
/// Replaces `O(symbols)` writable GOT patching with a single 4 KiB read-only page containing
/// at most `64` base pointers (`base[0..K]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactBaseTable {
    slots: Vec<ArtifactBaseTableSlot>,
}

impl ArtifactBaseTable {
    /// Construct an empty `ArtifactBaseTable`.
    pub fn new() -> Self {
        Self { slots: Vec::new() }
    }

    /// Number of registered artifacts (`K`).
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` when no artifacts are registered.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Read-only view of all registered artifact slots.
    pub fn slots(&self) -> &[ArtifactBaseTableSlot] {
        &self.slots
    }

    fn ensure_disjoint_from_all_slots(
        &self,
        candidate_base: u64,
        candidate_len: u64,
        candidate_end: u64,
    ) -> Result<(), NstoEmitError> {
        for existing in &self.slots {
            let existing_end = existing.base_addr.checked_add(existing.code_len).ok_or(
                NstoEmitError::BaseRegionOverflow {
                    base_addr: existing.base_addr,
                    code_len: existing.code_len,
                },
            )?;
            if !va_ranges_disjoint(
                candidate_base,
                candidate_end,
                existing.base_addr,
                existing_end,
            ) {
                return Err(NstoEmitError::BaseRegionOverlap {
                    candidate_base,
                    candidate_len,
                    conflicting_dep_slot: existing.dep_slot,
                    conflicting_base: existing.base_addr,
                    conflicting_len: existing.code_len,
                });
            }
        }
        Ok(())
    }

    /// Register an immutable `NSTO` artifact at 4 KiB-aligned `base_addr` (`O(artifacts)`),
    /// enforcing non-zero 4 KiB alignment, checked `base_addr + code_len`, and pairwise VA
    /// disjointness `[base_addr, base_addr + code_len)` against all active slots.
    pub fn register_artifact(
        &mut self,
        artifact: &EmittedNstoArtifact,
        abi_id: NstoDigest,
        base_addr: u64,
    ) -> Result<u32, NstoEmitError> {
        if self.slots.len() >= NSTO_MAX_DEPS {
            return Err(NstoEmitError::BaseTableFull {
                max_slots: NSTO_MAX_DEPS,
            });
        }
        let entry_count = u32::try_from(artifact.entries.len())
            .map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        let candidate_end = validate_va_region(base_addr, artifact.code_len, entry_count)?;
        self.ensure_disjoint_from_all_slots(base_addr, artifact.code_len, candidate_end)?;

        let dep_slot = u32::try_from(self.slots.len()).map_err(|_| NstoEmitError::BaseTableFull {
            max_slots: NSTO_MAX_DEPS,
        })?;
        self.slots.push(ArtifactBaseTableSlot {
            dep_slot,
            artifact_blake3: artifact.artifact_blake3,
            code_blake3: artifact.code_blake3,
            abi_id,
            isa: artifact.isa,
            base_addr,
            entry_count,
            code_len: artifact.code_len,
            generation: 1u64,
            entries: Arc::clone(&artifact.entry_snapshot),
        });
        Ok(dep_slot)
    }

    /// Resolve the fixed-stride trampoline address `base[dep_slot] + slot_index * 8`.
    pub fn resolve_trampoline_addr(
        &self,
        dep_slot: u32,
        slot_index: u32,
    ) -> Result<u64, NstoEmitError> {
        let slot = self
            .slots
            .get(dep_slot as usize)
            .ok_or(NstoEmitError::DepSlotOutOfBounds {
                dep_slot,
                len: self.slots.len(),
            })?;
        if slot_index >= slot.entry_count {
            return Err(NstoEmitError::EntrySlotOutOfBounds {
                slot_index,
                entry_count: slot.entry_count,
            });
        }
        slot.base_addr
            .checked_add(u64::from(slot_index) * u64::from(NSTO_TRAMPOLINE_STRIDE))
            .ok_or(NstoEmitError::CodeSizeOverflow)
    }

    /// Materialize the fixed 64-entry (`512 B`) raw base-pointer array mapped into 1 read-only 4 KiB page.
    pub fn to_raw_u64_table(&self) -> [u64; NSTO_MAX_DEPS] {
        let mut raw = [0u64; NSTO_MAX_DEPS];
        for (idx, slot) in self.slots.iter().enumerate() {
            raw[idx] = slot.base_addr;
        }
        raw
    }

    /// Compute canonical domain-separated `table_blake3` digest over the entire `ArtifactBaseTable`,
    /// bit-for-bit identical to `noble_verify_core::store_linked::ArtifactBaseTableCore::table_blake3`.
    pub fn table_blake3(&self) -> NstoDigest {
        Self::compute_slots_digest(&self.slots)
    }

    fn compute_slots_digest(slots: &[ArtifactBaseTableSlot]) -> NstoDigest {
        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_BASE_TABLE_HASH_DOMAIN);
        hasher.update(&(slots.len() as u32).to_le_bytes());
        for slot in slots {
            let ArtifactBaseTableSlot {
                dep_slot,
                artifact_blake3,
                code_blake3,
                abi_id: _,
                isa,
                base_addr,
                entry_count,
                code_len,
                generation,
                entries: _,
            } = slot;
            hasher.update(&dep_slot.to_le_bytes());
            hasher.update(&base_addr.to_le_bytes());
            hasher.update(&code_len.to_le_bytes());
            hasher.update(&entry_count.to_le_bytes());
            hasher.update(&isa.wire_id().to_le_bytes());
            hasher.update(&generation.to_le_bytes());
            hasher.update(artifact_blake3.as_bytes());
            hasher.update(code_blake3.as_bytes());
        }
        NstoDigest::from_bytes(*hasher.finalize().as_bytes())
    }

    /// Plan a zero-rebuild atomic hot-swap of `dep_slot` from `old` to `new_artifact`,
    /// enforcing non-zero 4 KiB alignment, checked `new_base_addr + code_len`, pairwise VA
    /// disjointness against ALL active slots AND the retiring slot, and monotone contract
    /// subsumption `c_new ⊑ c_old`:
    /// - `new_artifact.isa == old.isa`
    /// - `new_entry_count >= old_entry_count`
    /// - For every `i < old_entry_count`:
    ///   * `new[i].contract_id == old[i].contract_id` (`E_NSTO_HOTSWAP_CONTRACT_MISMATCH`)
    ///   * `(new[i].cap_mask & !old[i].cap_mask) == 0` (`E_NSTO_HOTSWAP_CAP_ESCALATION`)
    ///   * `new[i].stack_bound_bytes <= old[i].stack_bound_bytes` (`E_NSTO_HOTSWAP_STACK_WIDENED`)
    ///
    /// Succeeds even when every `body_offset` shifts arbitrarily because callers jump strictly
    /// through the fixed-stride `slot_i * 8` trampoline table!
    pub fn plan_zero_rebuild_hotswap(
        &self,
        dep_slot: u32,
        new_artifact: &EmittedNstoArtifact,
        new_base_addr: u64,
    ) -> Result<HotSwapPlan, NstoEmitError> {
        let old = self
            .slots
            .get(dep_slot as usize)
            .ok_or(NstoEmitError::DepSlotOutOfBounds {
                dep_slot,
                len: self.slots.len(),
            })?;
        let new_entry_count = u32::try_from(new_artifact.entries.len())
            .map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        let new_end = validate_va_region(new_base_addr, new_artifact.code_len, new_entry_count)?;
        self.ensure_disjoint_from_all_slots(new_base_addr, new_artifact.code_len, new_end)?;

        if new_artifact.isa != old.isa {
            return Err(NstoEmitError::HotSwapIsaMismatch {
                old_isa: old.isa,
                new_isa: new_artifact.isa,
            });
        }
        if new_artifact.entries.len() < old.entries.len() {
            return Err(NstoEmitError::HotSwapEntryShrink {
                old_entries: old.entries.len(),
                new_entries: new_artifact.entries.len(),
            });
        }

        let mut entry_deltas = Vec::with_capacity(old.entries.len());
        for (idx, old_e) in old.entries.iter().enumerate() {
            let slot_index = idx as u32;
            let new_e = &new_artifact.entries[idx];
            if new_e.contract_id != old_e.contract_id {
                return Err(NstoEmitError::HotSwapContractMismatch {
                    slot_index,
                    old_contract: old_e.contract_id,
                    new_contract: new_e.contract_id,
                });
            }
            let escalated_bits = new_e.cap_mask & !old_e.cap_mask;
            if escalated_bits != 0 {
                return Err(NstoEmitError::HotSwapCapEscalation {
                    slot_index,
                    old_cap_mask: old_e.cap_mask,
                    new_cap_mask: new_e.cap_mask,
                    escalated_bits,
                });
            }
            if new_e.stack_bound_bytes > old_e.stack_bound_bytes {
                return Err(NstoEmitError::HotSwapStackWidened {
                    slot_index,
                    old_stack_bytes: old_e.stack_bound_bytes,
                    new_stack_bytes: new_e.stack_bound_bytes,
                });
            }
            entry_deltas.push(HotSwapEntryDelta {
                slot_index,
                contract_id: old_e.contract_id,
                old_body_offset: old_e.body_offset,
                new_body_offset: new_e.body_offset,
                old_body_len: old_e.body_len,
                new_body_len: new_e.body_len,
                old_stack_bound_bytes: old_e.stack_bound_bytes,
                new_stack_bound_bytes: new_e.stack_bound_bytes,
                old_cap_mask: old_e.cap_mask,
                new_cap_mask: new_e.cap_mask,
            });
        }

        let next_generation = old
            .generation
            .checked_add(1u64)
            .ok_or(NstoEmitError::CodeSizeOverflow)?;
        let table_blake3_before = self.table_blake3();
        let mut simulated_slots = self.slots.clone();
        simulated_slots[dep_slot as usize] = ArtifactBaseTableSlot {
            dep_slot,
            artifact_blake3: new_artifact.artifact_blake3,
            code_blake3: new_artifact.code_blake3,
            abi_id: old.abi_id,
            isa: new_artifact.isa,
            base_addr: new_base_addr,
            entry_count: new_entry_count,
            code_len: new_artifact.code_len,
            generation: next_generation,
            entries: Arc::clone(&new_artifact.entry_snapshot),
        };
        let table_blake3_after = Self::compute_slots_digest(&simulated_slots);

        Ok(HotSwapPlan {
            compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
            execution_admitted: false,
            independent_kernel_verified: false,
            dep_slot,
            isa: old.isa,
            old_artifact_blake3: old.artifact_blake3,
            new_artifact_blake3: new_artifact.artifact_blake3,
            old_base_addr: old.base_addr,
            new_base_addr,
            old_generation: old.generation,
            new_generation: next_generation,
            caller_bytes_changed: 0,
            relocation_writes_required: 1,
            old_entry_count: old.entry_count,
            new_entry_count,
            table_blake3_before,
            table_blake3_after,
            entry_deltas,
        })
    }

    /// Apply a planned zero-rebuild hot-swap atomically to slot `plan.dep_slot`, re-verifying
    /// all subsumption invariants and digest continuity against `plan`.
    pub fn apply_zero_rebuild_hotswap(
        &mut self,
        plan: &HotSwapPlan,
        new_artifact: &EmittedNstoArtifact,
    ) -> Result<NstoDigest, NstoEmitError> {
        let rechecked =
            self.plan_zero_rebuild_hotswap(plan.dep_slot, new_artifact, plan.new_base_addr)?;
        if rechecked.table_blake3_before != plan.table_blake3_before
            || rechecked.new_artifact_blake3 != plan.new_artifact_blake3
            || rechecked.table_blake3_after != plan.table_blake3_after
            || rechecked.new_generation != plan.new_generation
        {
            return Err(NstoEmitError::HotSwapPlanMismatch {
                detail: "table state or target artifact changed since plan creation".to_string(),
            });
        }
        let slot = &mut self.slots[plan.dep_slot as usize];
        slot.artifact_blake3 = new_artifact.artifact_blake3;
        slot.code_blake3 = new_artifact.code_blake3;
        slot.base_addr = plan.new_base_addr;
        slot.entry_count = rechecked.new_entry_count;
        slot.code_len = new_artifact.code_len;
        slot.generation = rechecked.new_generation;
        slot.entries = Arc::clone(&new_artifact.entry_snapshot);
        Ok(self.table_blake3())
    }
}

impl Default for ArtifactBaseTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Complete untrusted store-linked bundle tying together a caller `NSTO`, dependency `NSTO`s,
/// cross-artifact call stubs, and the `O(artifacts)` `ArtifactBaseTable`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StoreLinkedBundle {
    pub schema: &'static str,
    pub compiler_trust_role: &'static str,
    pub execution_admitted: bool,
    pub independent_kernel_verified: bool,
    pub isa: NstoIsa,
    pub caller_artifact_blake3: NstoDigest,
    pub table_blake3: NstoDigest,
    pub dep_count: usize,
    pub total_dep_exported_entries: usize,
    pub relocation_writes: usize,
    pub base_table_used_bytes: usize,
    pub caller: EmittedNstoArtifact,
    pub dependencies: Vec<EmittedNstoArtifact>,
    pub caller_stubs: Vec<CrossArtifactCallStub>,
    pub base_table_slots: Vec<ArtifactBaseTableSlot>,
}

impl StoreLinkedBundle {
    /// Construct a [`StoreLinkedBundle`] snapshot from a caller `NSTO`, its dependencies,
    /// emitted stubs, and the current [`ArtifactBaseTable`].
    pub fn assemble(
        caller: EmittedNstoArtifact,
        dependencies: Vec<EmittedNstoArtifact>,
        caller_stubs: Vec<CrossArtifactCallStub>,
        base_table: &ArtifactBaseTable,
    ) -> Result<Self, NstoEmitError> {
        if dependencies.len() != caller.deps.len() {
            return Err(NstoEmitError::SelfCheckFailed {
                code: "E_NSTO_BUNDLE_DEP_COUNT_MISMATCH",
                detail: format!(
                    "caller declares {} deps but bundle supplied {}",
                    caller.deps.len(),
                    dependencies.len()
                ),
            });
        }
        let mut total_dep_exported_entries = 0usize;
        for (idx, (dep_pin, dep_art)) in caller.deps.iter().zip(dependencies.iter()).enumerate() {
            if dep_art.isa != caller.isa {
                return Err(NstoEmitError::HotSwapIsaMismatch {
                    old_isa: caller.isa,
                    new_isa: dep_art.isa,
                });
            }
            if dep_pin.dep_artifact_blake3 != dep_art.artifact_blake3 {
                return Err(NstoEmitError::SelfCheckFailed {
                    code: "E_NSTO_BUNDLE_DEP_PIN_MISMATCH",
                    detail: format!("dependency {idx} digest does not match caller dep table"),
                });
            }
            total_dep_exported_entries =
                total_dep_exported_entries.saturating_add(dep_art.entries.len());
        }
        let dep_count = dependencies.len();
        Ok(Self {
            schema: NSTO_BUNDLE_SCHEMA,
            compiler_trust_role: COMPILER_TRUST_ROLE_UNTRUSTED,
            execution_admitted: false,
            independent_kernel_verified: false,
            isa: caller.isa,
            caller_artifact_blake3: caller.artifact_blake3,
            table_blake3: base_table.table_blake3(),
            dep_count,
            total_dep_exported_entries,
            relocation_writes: base_table.len(),
            base_table_used_bytes: base_table.len().saturating_mul(8),
            caller,
            dependencies,
            caller_stubs,
            base_table_slots: base_table.slots().to_vec(),
        })
    }
}

/// Optimization mode when compiling real `.nssa` `StoreWorld` kernels into an x86-64 `NSTO` v1 artifact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum X86NstoKernelBuildMode {
    /// Baseline register-allocated machine code (`compile_store_world_ssa_regalloc`).
    RegallocBaseline,
    /// Proof-carrying fixed-point rewrite-trace optimized machine code (`emit_proof_carrying_rewrite_opt_bytes`).
    RewriteOptimized,
}

/// Input `.nssa` kernel specification for [`emit_x86_nsto_from_store_world_sources`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct X86StoreWorldNstoInput<'a> {
    pub symbol_name: &'a str,
    pub contract_id: NstoDigest,
    pub ssa_source: &'a str,
    pub cap_mask: u64,
    pub build_mode: X86NstoKernelBuildMode,
}

/// Compile real `.nssa` `StoreWorld` programs via `noble-lower`'s `store_world_regalloc`
/// (optionally post-processed with `rewrite_opt`) into a genuine x86-64 `NSTO` v1 artifact.
pub fn emit_x86_nsto_from_store_world_sources(
    deps: Vec<NstoDepSpec>,
    inputs: &[X86StoreWorldNstoInput<'_>],
) -> Result<(EmittedNstoArtifact, Vec<RegallocStoreWorldArtifact>), NstoEmitError> {
    if inputs.is_empty() {
        return Err(NstoEmitError::EmptyEntries);
    }
    let mut compiled_arts = Vec::with_capacity(inputs.len());
    let mut entries = Vec::with_capacity(inputs.len());

    for input in inputs {
        let art = compile_store_world_ssa_regalloc(input.ssa_source, Some(input.symbol_name))
            .map_err(|e| NstoEmitError::LowerFailed {
                detail: format!("regalloc compile `{}` failed: {}", input.symbol_name, e.message),
            })?;
        let body_bytes = match input.build_mode {
            X86NstoKernelBuildMode::RegallocBaseline => art.text_bytes.clone(),
            X86NstoKernelBuildMode::RewriteOptimized => {
                let opt = emit_proof_carrying_rewrite_opt_bytes(&art.locations, &art.text_bytes, None)
                    .map_err(|e| NstoEmitError::LowerFailed {
                        detail: format!("rewrite_opt `{}` failed: {e}", input.symbol_name),
                    })?;
                opt.optimized_bytes
            }
        };
        let stack_bound_bytes = u32::try_from(art.static_stack_bound_bytes)
            .map_err(|_| NstoEmitError::CodeSizeOverflow)?;
        entries.push(NstoEntryInput {
            symbol_name: input.symbol_name.to_string(),
            contract_id: input.contract_id,
            body_bytes,
            stack_bound_bytes,
            cap_mask: input.cap_mask,
        });
        compiled_arts.push(art);
    }

    let nsto = emit_nsto_v1(NstoIsa::X86_64Baseline, deps, entries)?;
    Ok((nsto, compiled_arts))
}

/// Compile real built-in production AArch64 LAP kernels via [`emit_builtin_aarch64_kernel`]
/// into a genuine AArch64 `NSTO` v1 artifact (`isa_wire_id = 4`).
pub fn emit_aarch64_nsto_from_builtins(
    deps: Vec<NstoDepSpec>,
    kernels: &[BuiltinAarch64Kernel],
    cap_mask: u64,
) -> Result<(EmittedNstoArtifact, Vec<Aarch64LoweredKernel>), NstoEmitError> {
    if kernels.is_empty() {
        return Err(NstoEmitError::EmptyEntries);
    }
    let mut lowered = Vec::with_capacity(kernels.len());
    let mut entries = Vec::with_capacity(kernels.len());

    for kernel in kernels {
        let k = emit_builtin_aarch64_kernel(*kernel).map_err(|e| NstoEmitError::LowerFailed {
            detail: format!("AArch64 lower `{}` failed: {e}", kernel.as_str()),
        })?;
        let contract_id = NstoDigest::derive_contract_id(k.kernel_name.as_str(), "aarch64-builtin/v1");
        entries.push(NstoEntryInput {
            symbol_name: k.kernel_name.clone(),
            contract_id,
            body_bytes: k.bytes.clone(),
            stack_bound_bytes: k.static_stack_bound_bytes,
            cap_mask,
        });
        lowered.push(k);
    }

    let nsto = emit_nsto_v1(NstoIsa::Aarch64Neon, deps, entries)?;
    Ok((nsto, lowered))
}

/// Emit a deterministic minimal valid x86-64 `NSTO` v1 artifact exporting `entry_count` distinct
/// leaf LAP kernels (`mov eax, imm32; ret`), used for deterministic `O(artifacts)` vs `O(symbols)`
/// scaling benchmarks up to `4,096` exported symbols.
pub fn emit_x86_scaling_nsto_artifact(
    artifact_tag: &str,
    entry_count: usize,
    cap_mask: u64,
) -> Result<EmittedNstoArtifact, NstoEmitError> {
    if entry_count == 0 {
        return Err(NstoEmitError::EmptyEntries);
    }
    if entry_count > NSTO_MAX_ENTRIES {
        return Err(NstoEmitError::TooManyEntries {
            count: entry_count,
            max: NSTO_MAX_ENTRIES,
        });
    }
    let mut entries = Vec::with_capacity(entry_count);
    for idx in 0..entry_count {
        let symbol_name = format!("{artifact_tag}_fn_{idx}");
        let contract_id = NstoDigest::derive_contract_id(&symbol_name, "scaling-bench/v1");
        let mut body = Vec::with_capacity(8);
        RegAllocInst::MovImm32Z {
            dst: Gpr::Rax,
            imm: idx as u32,
        }
        .encode(&mut body)
        .map_err(|e| NstoEmitError::EncodeFailed {
            detail: format!("scaling body MovImm32Z encode failed: {e}"),
        })?;
        RegAllocInst::Ret
            .encode(&mut body)
            .map_err(|e| NstoEmitError::EncodeFailed {
                detail: format!("scaling body Ret encode failed: {e}"),
            })?;
        entries.push(NstoEntryInput {
            symbol_name,
            contract_id,
            body_bytes: body,
            stack_bound_bytes: 0,
            cap_mask,
        });
    }
    emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::store_linked::{
        compute_nsto_artifact_blake3 as core_artifact_blake3,
        compute_nsto_code_blake3 as core_code_blake3, parse_and_verify_nsto,
        ArtifactBaseTableCore,
    };

    fn test_x86_body(imm: u32) -> Vec<u8> {
        let mut body = Vec::with_capacity(8);
        RegAllocInst::MovImm32Z { dst: Gpr::Rax, imm }
            .encode(&mut body)
            .expect("encode mov");
        RegAllocInst::Ret.encode(&mut body).expect("encode ret");
        body
    }

    fn test_a64_body() -> Vec<u8> {
        // add w0, w0, w1; ret
        vec![0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6]
    }

    fn make_x86_artifact(tag: &str, entry_count: usize, cap_mask: u64, stack: u32) -> EmittedNstoArtifact {
        let entries = (0..entry_count)
            .map(|i| NstoEntryInput {
                symbol_name: format!("{tag}_fn_{i}"),
                contract_id: NstoDigest::derive_contract_id(&format!("fn_{i}"), "unit-test/v1"),
                body_bytes: test_x86_body(i as u32),
                stack_bound_bytes: stack,
                cap_mask,
            })
            .collect();
        emit_nsto_v1(NstoIsa::X86_64Baseline, Vec::new(), entries).expect("emit x86 test NSTO")
    }

    fn make_large_x86_artifact(tag: &str, body_len: usize) -> EmittedNstoArtifact {
        assert!(body_len >= 1);
        let mut body = vec![0x90u8; body_len];
        body[body_len - 1] = 0xC3; // ret
        emit_nsto_v1(
            NstoIsa::X86_64Baseline,
            Vec::new(),
            vec![NstoEntryInput {
                symbol_name: format!("{tag}_big"),
                contract_id: NstoDigest::derive_contract_id(&format!("{tag}_big"), "unit-big/v1"),
                body_bytes: body,
                stack_bound_bytes: 64,
                cap_mask: 0x000F,
            }],
        )
        .expect("emit large x86 NSTO")
    }

    #[test]
    fn p1_1_artifact_blake3_is_whole_file_and_aarch64_validator_enforces_4b_alignment() {
        let x86_art = make_x86_artifact("p11_x86", 2, 0x000F, 64);
        assert_eq!(
            x86_art.artifact_blake3,
            compute_nsto_artifact_blake3(&x86_art.nsto_bytes)
        );
        assert_eq!(
            *x86_art.artifact_blake3.as_bytes(),
            core_artifact_blake3(&x86_art.nsto_bytes)
        );
        assert_eq!(
            x86_art.code_blake3,
            compute_nsto_code_blake3(&x86_art.rx_code_bytes)
        );
        assert_eq!(
            *x86_art.code_blake3.as_bytes(),
            core_code_blake3(&x86_art.rx_code_bytes)
        );
        assert_ne!(x86_art.artifact_blake3, x86_art.code_blake3);

        let core_x86 = parse_and_verify_nsto(&x86_art.nsto_bytes).expect("core verify x86");
        assert_eq!(core_x86.artifact_blake3(), *x86_art.artifact_blake3.as_bytes());
        assert_eq!(core_x86.code_blake3(), *x86_art.code_blake3.as_bytes());

        // Emit valid AArch64 NSTO artifact.
        let a64_art = emit_nsto_v1(
            NstoIsa::Aarch64Neon,
            Vec::new(),
            vec![NstoEntryInput {
                symbol_name: "a64_add".to_string(),
                contract_id: NstoDigest::derive_contract_id("a64_add", "a64-unit/v1"),
                body_bytes: test_a64_body(),
                stack_bound_bytes: 32,
                cap_mask: 0x0007,
            }],
        )
        .expect("emit a64 NSTO");
        let core_a64 = parse_and_verify_nsto(&a64_art.nsto_bytes).expect("core verify a64");
        assert_eq!(core_a64.artifact_blake3(), *a64_art.artifact_blake3.as_bytes());
        assert_eq!(core_a64.code_blake3(), *a64_art.code_blake3.as_bytes());

        // Negative control 1: AArch64 code_len % 4 != 0 rejected fail-closed.
        let mut bad_code_len = a64_art.nsto_bytes.clone();
        bad_code_len.push(0x00); // code_len becomes 32 + 1 = 33 (not 4-byte aligned)
        let new_code_len = a64_art.code_len + 1;
        bad_code_len[40..48].copy_from_slice(&new_code_len.to_le_bytes());
        let err_code = parse_and_check_nsto_v1(&bad_code_len)
            .expect_err("must reject AArch64 code_len % 4 != 0");
        assert_eq!(err_code.code(), "E_NSTO_AARCH64_CODE_UNALIGNED");

        // Negative control 2: AArch64 body_len % 4 != 0 rejected fail-closed even when code_len % 4 == 0.
        let mut bad_body_len = a64_art.nsto_bytes.clone();
        let entry0_off = NSTO_HEADER_SIZE;
        bad_body_len[entry0_off + 40..entry0_off + 44].copy_from_slice(&5u32.to_le_bytes());
        let err_body = parse_and_check_nsto_v1(&bad_body_len)
            .expect_err("must reject AArch64 body_len % 4 != 0");
        assert_eq!(err_body.code(), "E_NSTO_AARCH64_BODY_UNALIGNED");

        // Negative control 3: AArch64 body_offset % 4 != 0 rejected fail-closed.
        let mut bad_body_off = a64_art.nsto_bytes.clone();
        bad_body_off[entry0_off + 36..entry0_off + 40].copy_from_slice(&18u32.to_le_bytes());
        let err_off = parse_and_check_nsto_v1(&bad_body_off)
            .expect_err("must reject AArch64 body_offset % 4 != 0");
        assert_eq!(err_off.code(), "E_NSTO_AARCH64_BODY_UNALIGNED");
    }

    #[test]
    fn p1_3_base_table_rejects_unaligned_overflow_and_va_overlaps_on_register_and_hotswap() {
        let abi_id = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "unit-abi/v1");
        let big_a = make_large_x86_artifact("big_a", 5000); // code_len > 4096 (spans 2 pages: 0x2000)
        assert!(big_a.code_len > NSTO_PAGE_SIZE);
        let big_b = make_large_x86_artifact("big_b", 5000);
        let small_v1 = make_x86_artifact("small_v1", 2, 0x00FF, 64);
        let small_v2 = make_x86_artifact("small_v2", 4, 0x003F, 32);

        let mut table = ArtifactBaseTable::new();

        // Zero base_addr rejected.
        assert_eq!(
            table
                .register_artifact(&big_a, abi_id, 0)
                .expect_err("zero base")
                .code(),
            "E_NSTO_BASE_ADDR_ZERO"
        );

        // Unaligned base_addr rejected.
        assert_eq!(
            table
                .register_artifact(&big_a, abi_id, 0x1000_0010)
                .expect_err("unaligned base")
                .code(),
            "E_NSTO_BASE_ADDR_UNALIGNED"
        );
        assert_eq!(
            table
                .register_artifact(&big_a, abi_id, 0x1000_0FFF)
                .expect_err("unaligned base 0xFFF")
                .code(),
            "E_NSTO_BASE_ADDR_UNALIGNED"
        );

        // Overflowing base_addr + code_len rejected.
        assert_eq!(
            table
                .register_artifact(&big_a, abi_id, u64::MAX - (NSTO_PAGE_SIZE - 1))
                .expect_err("u64 overflow")
                .code(),
            "E_NSTO_BASE_OVERFLOW"
        );

        // Register slot 0 at 0x1000_0000 (code_len > 4096, extends into 0x1000_1xxx).
        let slot0 = table
            .register_artifact(&big_a, abi_id, 0x1000_0000)
            .expect("register big_a");
        assert_eq!(slot0, 0);

        // Exact same VA overlap rejected (even for same artifact!).
        assert_eq!(
            table
                .register_artifact(&big_a, abi_id, 0x1000_0000)
                .expect_err("exact overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );

        // Partial tail overlap at 0x1000_1000 rejected (big_a extends past 0x1000_1000).
        assert_eq!(
            table
                .register_artifact(&small_v1, abi_id, 0x1000_1000)
                .expect_err("partial tail overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );

        // Partial head overlap from below: big_b at 0x0FFF_F000 extends into 0x1000_0xxx.
        assert_eq!(
            table
                .register_artifact(&big_b, abi_id, 0x0FFF_F000)
                .expect_err("partial head overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );

        // Disjoint registration at 0x1000_2000 succeeds!
        let slot1 = table
            .register_artifact(&small_v1, abi_id, 0x1000_2000)
            .expect("register disjoint small_v1");
        assert_eq!(slot1, 1);

        // Hot-swap negative controls on slot 1:
        // 1. Zero address rejected.
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(1, &small_v2, 0)
                .expect_err("hotswap zero base")
                .code(),
            "E_NSTO_BASE_ADDR_ZERO"
        );
        // 2. Unaligned address rejected.
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(1, &small_v2, 0x2000_0080)
                .expect_err("hotswap unaligned")
                .code(),
            "E_NSTO_BASE_ADDR_UNALIGNED"
        );
        // 3. Overflow rejected (`code_len > 4096` at last 4 KiB page overflows `u64`).
        let big_a_v2 = make_large_x86_artifact("big_a", 5000);
        assert!(big_a_v2.code_len > NSTO_PAGE_SIZE);
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(0, &big_a_v2, u64::MAX - (NSTO_PAGE_SIZE - 1))
                .expect_err("hotswap overflow")
                .code(),
            "E_NSTO_BASE_OVERFLOW"
        );
        // 4. Aliasing retiring slot 1's own VA (0x1000_2000) rejected!
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(1, &small_v2, 0x1000_2000)
                .expect_err("hotswap retiring slot overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );
        // 5. Overlapping another active slot (slot 0 at 0x1000_0000 and 0x1000_1000) rejected!
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(1, &small_v2, 0x1000_0000)
                .expect_err("hotswap other active slot exact overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );
        assert_eq!(
            table
                .plan_zero_rebuild_hotswap(1, &small_v2, 0x1000_1000)
                .expect_err("hotswap other active slot partial overlap")
                .code(),
            "E_NSTO_BASE_OVERLAP"
        );

        // Positive: disjoint hot-swap to 0x1000_3000 succeeds and bumps generation 1 -> 2!
        let plan = table
            .plan_zero_rebuild_hotswap(1, &small_v2, 0x1000_3000)
            .expect("disjoint hotswap plan");
        assert_eq!(plan.old_generation, 1);
        assert_eq!(plan.new_generation, 2);
        let after = table
            .apply_zero_rebuild_hotswap(&plan, &small_v2)
            .expect("apply disjoint hotswap");
        assert_eq!(after, plan.table_blake3_after);
        assert_eq!(table.slots()[1].generation, 2);
    }

    #[test]
    fn p2_2_table_blake3_matches_noble_verify_core_bit_for_bit() {
        let abi_id = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "parity/v1");
        let v1 = make_x86_artifact("parity_v1", 2, 0x00FF, 64);
        let v2 = make_x86_artifact("parity_v2", 4, 0x003F, 32);
        let other = make_x86_artifact("parity_other", 1, 0x0007, 16);

        let core_v1 = parse_and_verify_nsto(&v1.nsto_bytes).expect("core v1");
        let core_v2 = parse_and_verify_nsto(&v2.nsto_bytes).expect("core v2");
        let core_other = parse_and_verify_nsto(&other.nsto_bytes).expect("core other");

        let mut lower_table = ArtifactBaseTable::new();
        let mut core_table = ArtifactBaseTableCore::new();

        // Empty table parity.
        assert_eq!(
            *lower_table.table_blake3().as_bytes(),
            core_table.table_blake3()
        );

        // 1-slot parity.
        let l0 = lower_table
            .register_artifact(&v1, abi_id, 0x1000_0000)
            .expect("lower reg 0");
        let c0 = core_table
            .register_artifact(0x1000_0000, core_v1)
            .expect("core reg 0");
        assert_eq!(l0 as usize, c0);
        assert_eq!(
            *lower_table.table_blake3().as_bytes(),
            core_table.table_blake3()
        );

        // 2-slot parity.
        let l1 = lower_table
            .register_artifact(&other, abi_id, 0x2000_0000)
            .expect("lower reg 1");
        let c1 = core_table
            .register_artifact(0x2000_0000, core_other)
            .expect("core reg 1");
        assert_eq!(l1 as usize, c1);
        assert_eq!(
            *lower_table.table_blake3().as_bytes(),
            core_table.table_blake3()
        );

        // Post-hotswap (generation = 2) parity.
        let plan = lower_table
            .plan_zero_rebuild_hotswap(0, &v2, 0x3000_0000)
            .expect("lower plan");
        let lower_after = lower_table
            .apply_zero_rebuild_hotswap(&plan, &v2)
            .expect("lower apply");
        let core_gen = core_table
            .hot_swap_artifact(0, 0x3000_0000, core_v2)
            .expect("core hotswap");
        assert_eq!(core_gen, 2);
        assert_eq!(plan.new_generation, core_gen);
        assert_eq!(*plan.table_blake3_after.as_bytes(), core_table.table_blake3());
        assert_eq!(*lower_after.as_bytes(), core_table.table_blake3());
    }

    #[test]
    fn p3_2_rip_caller_rejects_code_len_exceeding_positive_base_table_offset() {
        let dep = make_x86_artifact("p32_dep", 4, 0x00FF, 64);
        let dep_abi = NstoDigest::derive_abi_id(NstoIsa::X86_64Baseline, "p32/v1");
        let deps = vec![NstoDepSpec {
            dep_artifact_blake3: dep.artifact_blake3,
            dep_abi_id: dep_abi,
        }];
        let stubs: Vec<CallerStubSpec> = (0..3)
            .map(|i| CallerStubSpec {
                symbol_name: format!("call_slot_{i}"),
                contract_id: NstoDigest::derive_contract_id(&format!("call_slot_{i}"), "p32/v1"),
                dep_slot: 0,
                target_slot_index: i,
                stack_bound_bytes: 80,
                cap_mask: 0x00FF,
            })
            .collect();

        // Positive: base_table_page_offset = 4096 comfortably exceeds code_len (~128 B).
        let (ok_art, _) = emit_x86_rip_caller_nsto_artifact(deps.clone(), &stubs, 4096)
            .expect("caller fits within 4096 B");
        assert!(ok_art.code_len <= 4096);
        assert!(ok_art.code_len > 64);

        // Positive: negative base_table_page_offset = -4096 (table mapped before caller RX) allowed.
        let (neg_art, _) = emit_x86_rip_caller_nsto_artifact(deps.clone(), &stubs, -4096)
            .expect("negative base_table_page_offset allowed");
        assert_eq!(neg_art.entries.len(), 3);

        // Negative control 1: positive base_table_page_offset < code_len rejected fail-closed!
        let err_overlap = emit_x86_rip_caller_nsto_artifact(deps.clone(), &stubs, 64)
            .expect_err("must reject code_len > base_table_page_offset");
        assert_eq!(err_overlap.code(), "E_NSTO_CALLER_CODE_OVERLAPS_BASE_TABLE");

        // Negative control 2: exact boundary base_table_page_offset = code_len - 1 rejected fail-closed!
        let boundary_err = emit_x86_rip_caller_nsto_artifact(
            deps.clone(),
            &stubs,
            (ok_art.code_len - 1) as i32,
        )
        .expect_err("must reject code_len == base_table_page_offset + 1");
        assert_eq!(boundary_err.code(), "E_NSTO_CALLER_CODE_OVERLAPS_BASE_TABLE");

        // Positive boundary: exact base_table_page_offset == code_len succeeds!
        let (exact_art, _) =
            emit_x86_rip_caller_nsto_artifact(deps.clone(), &stubs, ok_art.code_len as i32)
                .expect("exact code_len == base_table_page_offset succeeds");
        assert_eq!(exact_art.code_len, ok_art.code_len);

        // Negative control 3: base_table_page_offset == 0 rejected fail-closed!
        let err_zero = emit_x86_rip_caller_nsto_artifact(deps, &stubs, 0)
            .expect_err("must reject base_table_page_offset == 0");
        assert_eq!(err_zero.code(), "E_NSTO_CALLER_CODE_OVERLAPS_BASE_TABLE");
    }
}
