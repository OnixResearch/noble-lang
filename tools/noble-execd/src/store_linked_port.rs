#![forbid(unsafe_code)]
//! Pure `#![no_std] + alloc`, zero-POSIX `O(artifacts)` `ArtifactBaseTable` Hexagonal Port
//! and framed RPC state machine for `NSTO` v1 store-linked admission & atomic hot-swap.
//!
//! Compiles offline for bare-metal targets (`x86_64-unknown-none`, `aarch64-unknown-none`)
//! with ZERO `std`, ZERO `libc`, ZERO filesystem, and ZERO socket dependencies.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};

use crate::error::Failure;
use crate::ports::{MonotonicClockPort, MonotonicNanos};
use crate::rpc::protocol::{
    decode_frame, encode_frame, MAX_REQUEST_FRAME_BYTES, MAX_RESPONSE_FRAME_BYTES,
};

pub const MAX_BASE_SLOTS: usize = 64;
pub const NSTO_MAGIC: [u8; 8] = *b"NSTO\x01\x00\x00\x00";
pub const NSTO_VERSION: u32 = 1;
pub const NSTO_HEADER_SIZE: usize = 48;
pub const NSTO_DEP_RECORD_SIZE: usize = 64;
pub const NSTO_ENTRY_RECORD_SIZE: usize = 64;
pub const NSTO_TRAMPOLINE_STRIDE: u32 = 8;
pub const NSTO_CODE_ALIGN: usize = 16;
pub const NSTO_PAGE_SIZE: u64 = 4096;
pub const NSTO_MAX_ENTRIES: u32 = 4096;
pub const NSTO_MAX_DEPS: u32 = 64;
pub const NSTO_MAX_CODE_GAP_BYTES: usize = 15;
pub const NSTO_MAX_FILE_BYTES: usize = 64 * 1024 * 1024;

pub const NSTO_ISA_WIRE_X86_64_BASELINE: u32 = 3;
pub const NSTO_ISA_WIRE_AARCH64_NEON: u32 = 4;

pub const NSTO_CODE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-code/v1\0";
pub const NSTO_BASE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-nsto-base-table/v1\0";
pub const STORE_LINKED_RPC_SCHEMA: &str = "noble-execd-store-linked/v1";
pub const STORE_LINKED_AUTHENTICATED_STATUS: &str = "authenticated_store_linked_code";

const X86_JMP_REL32_OPCODE: u8 = 0xE9;
const X86_INT3_BYTE: u8 = 0xCC;
const X86_NOP_BYTE: u8 = 0x90;
const X86_INDIRECT_GROUP_OPCODE: u8 = 0xFF;

const A64_B_OPCODE_MASK: u32 = 0xFC00_0000;
const A64_B_OPCODE_BITS: u32 = 0x1400_0000;
const A64_INDIRECT_BRANCH_MASK: u32 = 0xFE00_0000;
const A64_INDIRECT_BRANCH_BITS: u32 = 0xD600_0000;
const A64_IMM26_MAX_POS_WORDS: u32 = 0x01FF_FFFF;
const A64_BRK0_BYTES: [u8; 4] = [0x00, 0x00, 0x20, 0xD4];
const A64_NOP_BYTES: [u8; 4] = [0x1F, 0x20, 0x03, 0xD5];

/// Closed ISA enum for `NSTO` v1 artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    pub fn from_wire_id(wire_id: u32) -> Result<Self, Failure> {
        match wire_id {
            NSTO_ISA_WIRE_X86_64_BASELINE => Ok(Self::X86_64Baseline),
            NSTO_ISA_WIRE_AARCH64_NEON => Ok(Self::Aarch64Neon),
            other => Err(Failure::new(
                "E_NSTO_UNSUPPORTED_ISA",
                format!("unsupported NSTO isa_wire_id `{other}` (expected 3 or 4)"),
            )),
        }
    }

    pub const fn wire_id(self) -> u32 {
        match self {
            Self::X86_64Baseline => NSTO_ISA_WIRE_X86_64_BASELINE,
            Self::Aarch64Neon => NSTO_ISA_WIRE_AARCH64_NEON,
        }
    }
}

/// Closed policy controlling whether declared `NSTO` dependencies must already be admitted in the
/// `ArtifactBaseTable` before admitting a dependent artifact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepAdmissionPolicy {
    AllowUnresolvedDeps,
    RequireDepsAdmitted,
}

/// Domain newtype representing a non-zero, 4 KiB page-aligned W^X RX base address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BaseAddr(u64);

impl BaseAddr {
    pub fn new(addr: u64) -> Result<Self, Failure> {
        if addr == 0 || addr % NSTO_PAGE_SIZE != 0 {
            return Err(Failure::new(
                "E_NSTO_BAD_BASE_ADDR",
                format!("RX base address 0x{addr:016x} must be non-zero and 4 KiB aligned"),
            ));
        }
        Ok(Self(addr))
    }

    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Verified dependency entry inside an `NSTO` v1 artifact (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoDep {
    dep_artifact_blake3: [u8; 32],
    dep_abi_id: [u8; 32],
}

impl VerifiedNstoDep {
    pub const fn dep_artifact_blake3(&self) -> &[u8; 32] {
        &self.dep_artifact_blake3
    }

    pub const fn dep_abi_id(&self) -> &[u8; 32] {
        &self.dep_abi_id
    }
}

/// Verified entry record inside an `NSTO` v1 artifact (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoEntry {
    contract_id: [u8; 32],
    slot_index: u32,
    body_offset: u32,
    body_len: u32,
    stack_bound_bytes: u32,
    cap_mask: u64,
}

impl VerifiedNstoEntry {
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn slot_index(&self) -> u32 {
        self.slot_index
    }

    pub const fn body_offset(&self) -> u32 {
        self.body_offset
    }

    pub const fn body_len(&self) -> u32 {
        self.body_len
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub const fn cap_mask(&self) -> u64 {
        self.cap_mask
    }
}

/// Sealed `#![no_std]` verified `NSTO` v1 artifact image minted SOLELY by [`verify_nsto_v1_bytes`]
/// (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoImage {
    isa: NstoIsa,
    entry_count: u32,
    dep_count: u32,
    code_offset: u64,
    code_len: u64,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    deps: Vec<VerifiedNstoDep>,
    entries: Vec<VerifiedNstoEntry>,
}

impl VerifiedNstoImage {
    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    pub const fn code_offset(&self) -> u64 {
        self.code_offset
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> &[u8; 32] {
        &self.code_blake3
    }

    pub fn deps(&self) -> &[VerifiedNstoDep] {
        &self.deps
    }

    pub fn entries(&self) -> &[VerifiedNstoEntry] {
        &self.entries
    }
}

/// Read-only view of an admitted `ArtifactBaseTable` slot (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct BaseSlotView {
    dep_slot_index: u32,
    base_addr: u64,
    code_len: u64,
    entry_count: u32,
    dep_count: u32,
    isa_wire_id: u32,
    artifact_blake3: String,
    code_blake3: String,
    admitted_at_nanos: u64,
}

impl BaseSlotView {
    pub const fn dep_slot_index(&self) -> u32 {
        self.dep_slot_index
    }

    pub const fn base_addr(&self) -> u64 {
        self.base_addr
    }

    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    pub const fn isa_wire_id(&self) -> u32 {
        self.isa_wire_id
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    pub const fn admitted_at_nanos(&self) -> u64 {
        self.admitted_at_nanos
    }
}

/// Counters tracking `O(artifacts)` admission, warm hits, atomic hot swaps, and denials.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct StoreLinkedTableStats {
    pub cold_admissions: u64,
    pub warm_hits: u64,
    pub hot_swaps: u64,
    pub denials: u64,
}

/// Wire DTO requesting `O(artifacts)` admission of an immutable `NSTO` v1 artifact.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreLinkedAdmitRequest {
    pub expected_artifact_blake3: String,
    pub nsto_bytes: Vec<u8>,
}

/// Wire DTO requesting atomic zero-rebuild hot-swap of an admitted `ArtifactBaseTable` slot
/// enforcing monotone contract subsumption (`c_new ⊑ c_old`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreLinkedHotSwapRequest {
    pub dep_slot_index: u32,
    pub expected_old_artifact_blake3: String,
    pub expected_new_artifact_blake3: String,
    pub new_nsto_bytes: Vec<u8>,
}

/// Wire DTO returned on successful `O(artifacts)` admission or atomic hot-swap.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreLinkedAdmitResponse {
    pub schema: String,
    pub status: String,
    pub authenticated: bool,
    pub admitted: bool,
    pub verified: bool,
    pub independent_kernel_verified: bool,
    pub wx_clean: bool,
    pub unverified_text_bytes: u64,
    pub cache_hit: bool,
    pub hot_swapped: bool,
    pub dep_slot_index: u32,
    pub base_addr: u64,
    pub code_len: u64,
    pub entry_count: u32,
    pub dep_count: u32,
    pub isa_wire_id: u32,
    pub artifact_blake3: String,
    pub code_blake3: String,
    pub table_blake3: String,
    pub slot_count: u32,
    pub admitted_at_nanos: u64,
}

/// Closed `#![no_std]` RPC request enum for `NSTO` store-linked admission & hot-swap.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
pub enum StoreLinkedRpcRequest {
    AdmitArtifact(StoreLinkedAdmitRequest),
    HotSwapArtifact(StoreLinkedHotSwapRequest),
    ResolveSlot {
        dep_slot_index: u32,
        entry_slot_index: u32,
    },
    TableStatus,
}

/// Closed `#![no_std]` RPC response enum for `NSTO` store-linked admission & hot-swap.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum StoreLinkedRpcResponse {
    Admitted(StoreLinkedAdmitResponse),
    SlotResolved {
        schema: String,
        dep_slot_index: u32,
        entry_slot_index: u32,
        trampoline_addr: u64,
        artifact_blake3: String,
        table_blake3: String,
    },
    TableStatus {
        schema: String,
        slot_count: u32,
        max_slots: u32,
        table_blake3: String,
        cold_admissions: u64,
        warm_hits: u64,
        hot_swaps: u64,
        denials: u64,
    },
    Denied {
        schema: String,
        error_code: String,
        message: String,
    },
}

/// Hexagonal port abstracting immutable W^X RX page allocation (`mmap(RW->RX)` on host,
/// static page-table allocator on bare metal, deterministic arena in `#![no_std]` tests).
pub trait StoreLinkedRxMapperPort {
    fn map_immutable_rx(
        &mut self,
        artifact_blake3: &[u8; 32],
        rx_code: &[u8],
    ) -> Result<BaseAddr, Failure>;
}

/// Deterministic zero-POSIX `#![no_std]` virtual-address arena mapper for bare-metal / unit harnesses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeterministicArenaRxMapper {
    next_addr: u64,
    limit_addr: u64,
    map_invocations: u64,
}

impl DeterministicArenaRxMapper {
    pub fn new(base_start: u64, arena_bytes: u64) -> Result<Self, Failure> {
        let base = BaseAddr::new(base_start)?;
        if arena_bytes == 0 || arena_bytes % NSTO_PAGE_SIZE != 0 {
            return Err(Failure::new(
                "E_NSTO_BAD_ARENA_SIZE",
                "RX arena size must be non-zero and 4 KiB page aligned",
            ));
        }
        let limit_addr = base.as_u64().checked_add(arena_bytes).ok_or_else(|| {
            Failure::new("E_NSTO_ARENA_OVERFLOW", "RX arena base + size overflow")
        })?;
        Ok(Self {
            next_addr: base.as_u64(),
            limit_addr,
            map_invocations: 0,
        })
    }

    pub const fn map_invocations(&self) -> u64 {
        self.map_invocations
    }
}

impl StoreLinkedRxMapperPort for DeterministicArenaRxMapper {
    fn map_immutable_rx(
        &mut self,
        _artifact_blake3: &[u8; 32],
        rx_code: &[u8],
    ) -> Result<BaseAddr, Failure> {
        if rx_code.is_empty() {
            return Err(Failure::new(
                "E_NSTO_BAD_CODE_LEN",
                "cannot map empty RX code image",
            ));
        }
        let code_len_u64 = u64::try_from(rx_code.len())
            .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "rx_code len u64 overflow"))?;
        let aligned_span = code_len_u64
            .checked_add(NSTO_PAGE_SIZE - 1)
            .map(|v| v & !(NSTO_PAGE_SIZE - 1))
            .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "page align overflow"))?;
        let assigned = self.next_addr;
        let next = assigned
            .checked_add(aligned_span)
            .ok_or_else(|| Failure::new("E_NSTO_ARENA_EXHAUSTED", "RX arena address overflow"))?;
        if next > self.limit_addr {
            return Err(Failure::new(
                "E_NSTO_ARENA_EXHAUSTED",
                "RX arena has insufficient space for artifact mapping",
            ));
        }
        let base = BaseAddr::new(assigned)?;
        self.next_addr = next;
        self.map_invocations = self.map_invocations.saturating_add(1);
        Ok(base)
    }
}

/// Hexagonal port for bounded `O(artifacts)` `ArtifactBaseTable` admission and atomic hot-swap.
pub trait StoreLinkedBaseTablePort {
    fn admit_artifact(
        &mut self,
        req: &StoreLinkedAdmitRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure>;

    fn hot_swap_artifact(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure>;

    fn lookup_slot(&self, dep_slot_index: u32) -> Option<BaseSlotView>;
    fn lookup_by_artifact(&self, artifact_blake3: &[u8; 32]) -> Option<BaseSlotView>;
    fn resolve_trampoline_addr(
        &self,
        dep_slot_index: u32,
        entry_slot_index: u32,
    ) -> Result<u64, Failure>;
    fn table_blake3(&self) -> [u8; 32];
    fn slot_count(&self) -> usize;
    fn stats(&self) -> StoreLinkedTableStats;
}

/// Compute whole-artifact BLAKE3 digest over complete `NSTO` v1 bytes.
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(nsto_bytes).as_bytes()
}

/// Compute domain-separated BLAKE3 digest over the `NSTO` v1 RX code image.
pub fn compute_nsto_code_blake3(rx_code: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(NSTO_CODE_DIGEST_DOMAIN);
    hasher.update(rx_code);
    *hasher.finalize().as_bytes()
}

/// Encode 32 bytes as lowercase 64-character hex string (`#![no_std]`).
pub fn encode_hex_32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

/// Strictly decode 64 lowercase hex characters into 32 bytes (`#![no_std]`).
pub fn decode_hex_32(raw: &str, field: &str) -> Result<[u8; 32], Failure> {
    let bytes = raw.as_bytes();
    if bytes.len() != 64 {
        return Err(Failure::new(
            "E_NSTO_INVALID_HEX",
            format!("field `{field}` must be 64 lowercase hex chars, got {}", bytes.len()),
        ));
    }
    let mut out = [0u8; 32];
    for (idx, chunk) in bytes.chunks_exact(2).enumerate() {
        let hi = decode_nibble(chunk[0], field)?;
        let lo = decode_nibble(chunk[1], field)?;
        out[idx] = (hi << 4) | lo;
    }
    Ok(out)
}

fn decode_nibble(b: u8, field: &str) -> Result<u8, Failure> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => Err(Failure::new(
            "E_NSTO_INVALID_HEX",
            format!("field `{field}` contains non-lowercase-hex byte 0x{b:02x}"),
        )),
    }
}

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, Failure> {
    let end = off
        .checked_add(4)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "u32 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| Failure::new("E_NSTO_TOO_SHORT", "truncated u32 field in NSTO artifact"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, Failure> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "u64 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| Failure::new("E_NSTO_TOO_SHORT", "truncated u64 field in NSTO artifact"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_bytes_32(bytes: &[u8], off: usize) -> Result<[u8; 32], Failure> {
    let end = off
        .checked_add(32)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "32-byte offset overflow"))?;
    let slice = bytes.get(off..end).ok_or_else(|| {
        Failure::new("E_NSTO_TOO_SHORT", "truncated 32-byte field in NSTO artifact")
    })?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Ok(out)
}

fn align_up_16(val: usize) -> Result<usize, Failure> {
    let added = val
        .checked_add(NSTO_CODE_ALIGN - 1)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "align_up_16 overflow"))?;
    Ok(added & !(NSTO_CODE_ALIGN - 1))
}

fn verify_code_gap(gap: &[u8], isa: NstoIsa, label: &str) -> Result<(), Failure> {
    if gap.len() > NSTO_MAX_CODE_GAP_BYTES {
        return Err(Failure::new(
            "E_NSTO_UNVERIFIED_CODE_GAP",
            format!(
                "{label} gap length {} exceeds max {NSTO_MAX_CODE_GAP_BYTES} B",
                gap.len()
            ),
        ));
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            for (idx, &b) in gap.iter().enumerate() {
                if b != X86_INT3_BYTE && b != X86_NOP_BYTE {
                    return Err(Failure::new(
                        "E_NSTO_UNVERIFIED_CODE_GAP",
                        format!("unverified x86-64 byte 0x{b:02x} in {label} gap at +{idx}"),
                    ));
                }
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if gap.len() % 4 != 0 {
                return Err(Failure::new(
                    "E_NSTO_UNVERIFIED_CODE_GAP",
                    format!("AArch64 {label} gap length {} not 4-byte aligned", gap.len()),
                ));
            }
            for (chunk_idx, chunk) in gap.chunks_exact(4).enumerate() {
                if chunk != A64_NOP_BYTES && chunk != A64_BRK0_BYTES {
                    return Err(Failure::new(
                        "E_NSTO_UNVERIFIED_CODE_GAP",
                        format!("unverified AArch64 word in {label} gap at index {chunk_idx}"),
                    ));
                }
            }
            Ok(())
        }
    }
}

fn verify_trampoline_slot(
    rx_code: &[u8],
    isa: NstoIsa,
    slot_idx: u32,
    body_offset: u32,
) -> Result<(), Failure> {
    let slot_off_u32 = slot_idx
        .checked_mul(NSTO_TRAMPOLINE_STRIDE)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "trampoline offset overflow"))?;
    let slot_off = usize::try_from(slot_off_u32)
        .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "trampoline offset usize overflow"))?;
    let slot_end = slot_off
        .checked_add(8)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "trampoline end overflow"))?;
    let slot = rx_code
        .get(slot_off..slot_end)
        .ok_or_else(|| Failure::new("E_NSTO_BAD_CODE_LEN", "RX code truncated in trampoline"))?;

    match isa {
        NstoIsa::X86_64Baseline => {
            if slot[0] == X86_INDIRECT_GROUP_OPCODE
                || slot[5] == X86_INDIRECT_GROUP_OPCODE
                || slot[6] == X86_INDIRECT_GROUP_OPCODE
                || slot[7] == X86_INDIRECT_GROUP_OPCODE
            {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_INDIRECT_GADGET",
                    format!("forbidden 0xFF indirect gadget in x86-64 trampoline slot {slot_idx}"),
                ));
            }
            if slot[0] != X86_JMP_REL32_OPCODE {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_BAD_OPCODE",
                    format!("x86-64 trampoline slot {slot_idx} opcode 0x{:02x} != 0xE9", slot[0]),
                ));
            }
            let jmp_end = slot_off_u32
                .checked_add(5)
                .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "jmp_end overflow"))?;
            let delta_u32 = body_offset.checked_sub(jmp_end).ok_or_else(|| {
                Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("x86-64 trampoline slot {slot_idx} target before jmp_end"),
                )
            })?;
            let expected_rel32 = i32::try_from(delta_u32).map_err(|_| {
                Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("x86-64 trampoline slot {slot_idx} displacement exceeds i32::MAX"),
                )
            })?;
            let actual_rel32 = i32::from_le_bytes([slot[1], slot[2], slot[3], slot[4]]);
            if actual_rel32 != expected_rel32 {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!(
                        "x86-64 trampoline slot {slot_idx} rel32 {actual_rel32} != expected {expected_rel32}"
                    ),
                ));
            }
            if slot[5] != X86_INT3_BYTE || slot[6] != X86_INT3_BYTE || slot[7] != X86_INT3_BYTE {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_BAD_PADDING",
                    format!("x86-64 trampoline slot {slot_idx} trailing padding != 0xCC*3"),
                ));
            }
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            let insn = u32::from_le_bytes([slot[0], slot[1], slot[2], slot[3]]);
            if (insn & A64_INDIRECT_BRANCH_MASK) == A64_INDIRECT_BRANCH_BITS {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_INDIRECT_GADGET",
                    format!("forbidden AArch64 indirect branch in trampoline slot {slot_idx}"),
                ));
            }
            if (insn & A64_B_OPCODE_MASK) != A64_B_OPCODE_BITS {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_BAD_OPCODE",
                    format!("AArch64 trampoline slot {slot_idx} is not direct B imm26"),
                ));
            }
            let delta = body_offset.checked_sub(slot_off_u32).ok_or_else(|| {
                Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} target before slot"),
                )
            })?;
            if delta == 0 || delta % 4 != 0 {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} delta misaligned"),
                ));
            }
            let imm26 = delta / 4;
            if imm26 > A64_IMM26_MAX_POS_WORDS {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!("AArch64 trampoline slot {slot_idx} imm26 out of range"),
                ));
            }
            let expected = A64_B_OPCODE_BITS | imm26;
            if insn != expected {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_TARGET_MISMATCH",
                    format!(
                        "AArch64 trampoline slot {slot_idx} insn 0x{insn:08x} != 0x{expected:08x}"
                    ),
                ));
            }
            if slot[4..8] != A64_BRK0_BYTES {
                return Err(Failure::new(
                    "E_NSTO_TRAMPOLINE_BAD_PADDING",
                    format!("AArch64 trampoline slot {slot_idx} trailing word != BRK #0"),
                ));
            }
            Ok(())
        }
    }
}

/// Fail-closed `#![no_std]` structural verifier for canonical `NSTO` v1 binary artifacts.
pub fn verify_nsto_v1_bytes(nsto_bytes: &[u8]) -> Result<VerifiedNstoImage, Failure> {
    if nsto_bytes.len() < NSTO_HEADER_SIZE {
        return Err(Failure::new(
            "E_NSTO_TOO_SHORT",
            format!("NSTO length {} < {NSTO_HEADER_SIZE}", nsto_bytes.len()),
        ));
    }
    if nsto_bytes.len() > NSTO_MAX_FILE_BYTES {
        return Err(Failure::new(
            "E_NSTO_TOO_LARGE",
            format!("NSTO length {} > {NSTO_MAX_FILE_BYTES}", nsto_bytes.len()),
        ));
    }
    if nsto_bytes[0..8] != NSTO_MAGIC {
        return Err(Failure::new("E_NSTO_BAD_MAGIC", "invalid NSTO v1 magic"));
    }
    let version = read_u32_le(nsto_bytes, 8)?;
    if version != NSTO_VERSION {
        return Err(Failure::new(
            "E_NSTO_BAD_VERSION",
            format!("unsupported NSTO version {version}"),
        ));
    }
    let flags = read_u32_le(nsto_bytes, 12)?;
    if flags != 0 {
        return Err(Failure::new(
            "E_NSTO_NONZERO_FLAGS",
            format!("NSTO flags must be 0, got 0x{flags:08x}"),
        ));
    }
    let isa = NstoIsa::from_wire_id(read_u32_le(nsto_bytes, 16)?)?;
    let entry_count = read_u32_le(nsto_bytes, 20)?;
    if entry_count == 0 || entry_count > NSTO_MAX_ENTRIES {
        return Err(Failure::new(
            "E_NSTO_INVALID_ENTRY_COUNT",
            format!("entry_count {entry_count} outside [1..={NSTO_MAX_ENTRIES}]"),
        ));
    }
    let dep_count = read_u32_le(nsto_bytes, 24)?;
    if dep_count > NSTO_MAX_DEPS {
        return Err(Failure::new(
            "E_NSTO_INVALID_DEP_COUNT",
            format!("dep_count {dep_count} exceeds {NSTO_MAX_DEPS}"),
        ));
    }
    let trampoline_stride = read_u32_le(nsto_bytes, 28)?;
    if trampoline_stride != NSTO_TRAMPOLINE_STRIDE {
        return Err(Failure::new(
            "E_NSTO_BAD_TRAMPOLINE_STRIDE",
            format!("trampoline_stride {trampoline_stride} != {NSTO_TRAMPOLINE_STRIDE}"),
        ));
    }
    let code_offset_u64 = read_u64_le(nsto_bytes, 32)?;
    let code_len_u64 = read_u64_le(nsto_bytes, 40)?;

    let dep_count_usize = usize::try_from(dep_count)
        .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "dep_count usize overflow"))?;
    let entry_count_usize = usize::try_from(entry_count)
        .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "entry_count usize overflow"))?;
    let deps_bytes = dep_count_usize
        .checked_mul(NSTO_DEP_RECORD_SIZE)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "deps size overflow"))?;
    let entries_bytes = entry_count_usize
        .checked_mul(NSTO_ENTRY_RECORD_SIZE)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "entries size overflow"))?;
    let entry_table_offset = NSTO_HEADER_SIZE
        .checked_add(deps_bytes)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "entry table offset overflow"))?;
    let table_end = entry_table_offset
        .checked_add(entries_bytes)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "table_end overflow"))?;
    let expected_code_offset = align_up_16(table_end)?;

    let code_offset = usize::try_from(code_offset_u64)
        .map_err(|_| Failure::new("E_NSTO_BAD_CODE_OFFSET", "code_offset exceeds usize"))?;
    if code_offset < table_end || code_offset > nsto_bytes.len() {
        return Err(Failure::new(
            "E_NSTO_BAD_CODE_OFFSET",
            format!("code_offset {code_offset} out of bounds"),
        ));
    }
    if code_offset % NSTO_CODE_ALIGN != 0 {
        return Err(Failure::new(
            "E_NSTO_MISALIGNED_CODE_OFFSET",
            format!("code_offset {code_offset} is not 16-byte aligned"),
        ));
    }
    for (idx, &b) in nsto_bytes[table_end..code_offset].iter().enumerate() {
        if b != 0 {
            return Err(Failure::new(
                "E_NSTO_DIRTY_PADDING_GAP",
                format!("non-zero padding byte 0x{b:02x} at +{}", table_end.saturating_add(idx)),
            ));
        }
    }
    if code_offset != expected_code_offset {
        return Err(Failure::new(
            "E_NSTO_BAD_CODE_OFFSET",
            format!("code_offset {code_offset} != canonical {expected_code_offset}"),
        ));
    }

    let code_len = usize::try_from(code_len_u64)
        .map_err(|_| Failure::new("E_NSTO_BAD_CODE_LEN", "code_len exceeds usize"))?;
    let tramp_end_u64 = u64::from(entry_count)
        .checked_mul(u64::from(NSTO_TRAMPOLINE_STRIDE))
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "tramp_end overflow"))?;
    let tramp_end = usize::try_from(tramp_end_u64)
        .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "tramp_end usize overflow"))?;
    if code_len < tramp_end {
        return Err(Failure::new(
            "E_NSTO_BAD_CODE_LEN",
            format!("code_len {code_len} < trampoline zone {tramp_end}"),
        ));
    }
    let expected_total = code_offset
        .checked_add(code_len)
        .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "code_offset + code_len overflow"))?;
    if expected_total != nsto_bytes.len() {
        return Err(Failure::new(
            "E_NSTO_LENGTH_MISMATCH",
            format!(
                "code_offset + code_len ({expected_total}) != total length ({})",
                nsto_bytes.len()
            ),
        ));
    }
    if isa == NstoIsa::Aarch64Neon && code_len % 4 != 0 {
        return Err(Failure::new(
            "E_NSTO_UNALIGNED_A64_CODE",
            format!("AArch64 code_len {code_len} not 4-byte aligned"),
        ));
    }

    let rx_code = &nsto_bytes[code_offset..expected_total];

    let mut deps = Vec::with_capacity(dep_count_usize);
    for dep_idx in 0..dep_count_usize {
        let rec_off = NSTO_HEADER_SIZE
            .checked_add(
                dep_idx
                    .checked_mul(NSTO_DEP_RECORD_SIZE)
                    .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "dep offset overflow"))?,
            )
            .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "dep offset overflow"))?;
        deps.push(VerifiedNstoDep {
            dep_artifact_blake3: read_bytes_32(nsto_bytes, rec_off)?,
            dep_abi_id: read_bytes_32(nsto_bytes, rec_off + 32)?,
        });
    }

    let mut entries = Vec::with_capacity(entry_count_usize);
    let mut seen_contracts: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut prev_end = tramp_end;

    for idx_usize in 0..entry_count_usize {
        let idx = u32::try_from(idx_usize)
            .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "entry index overflow"))?;
        let rec_off = entry_table_offset
            .checked_add(idx_usize.checked_mul(NSTO_ENTRY_RECORD_SIZE).ok_or_else(|| {
                Failure::new("E_NSTO_OFFSET_OVERFLOW", "entry offset overflow")
            })?)
            .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "entry offset overflow"))?;
        let contract_id = read_bytes_32(nsto_bytes, rec_off)?;
        if !seen_contracts.insert(contract_id) {
            return Err(Failure::new(
                "E_NSTO_DUPLICATE_CONTRACT_ID",
                format!("duplicate contract_id at entry {idx}"),
            ));
        }
        let slot_index = read_u32_le(nsto_bytes, rec_off + 32)?;
        if slot_index != idx {
            return Err(Failure::new(
                "E_NSTO_BAD_SLOT_INDEX",
                format!("entry {idx} slot_index {slot_index} != {idx}"),
            ));
        }
        let body_offset = read_u32_le(nsto_bytes, rec_off + 36)?;
        let body_len = read_u32_le(nsto_bytes, rec_off + 40)?;
        let stack_bound_bytes = read_u32_le(nsto_bytes, rec_off + 44)?;
        let cap_mask = read_u64_le(nsto_bytes, rec_off + 48)?;
        let reserved = read_u64_le(nsto_bytes, rec_off + 56)?;
        if reserved != 0 {
            return Err(Failure::new(
                "E_NSTO_NONZERO_ENTRY_RESERVED",
                format!("entry {idx} reserved field must be 0"),
            ));
        }
        if body_len == 0 {
            return Err(Failure::new(
                "E_NSTO_EMPTY_BODY",
                format!("entry {idx} body_len must be > 0"),
            ));
        }

        let body_offset_usize = usize::try_from(body_offset)
            .map_err(|_| Failure::new("E_NSTO_BODY_OOB", "body_offset exceeds usize"))?;
        let body_len_usize = usize::try_from(body_len)
            .map_err(|_| Failure::new("E_NSTO_BODY_OOB", "body_len exceeds usize"))?;
        if body_offset_usize < tramp_end {
            return Err(Failure::new(
                "E_NSTO_BODY_IN_TRAMPOLINE_ZONE",
                format!("entry {idx} body overlaps trampoline zone"),
            ));
        }
        if body_offset_usize < prev_end {
            return Err(Failure::new(
                "E_NSTO_BODY_OVERLAP_OR_UNSORTED",
                format!("entry {idx} body overlaps or precedes previous body"),
            ));
        }
        let body_end = body_offset_usize
            .checked_add(body_len_usize)
            .ok_or_else(|| Failure::new("E_NSTO_BODY_OOB", "body end overflow"))?;
        if body_end > code_len {
            return Err(Failure::new(
                "E_NSTO_BODY_OOB",
                format!("entry {idx} body end {body_end} exceeds code_len {code_len}"),
            ));
        }
        if isa == NstoIsa::Aarch64Neon && (body_offset % 4 != 0 || body_len % 4 != 0) {
            return Err(Failure::new(
                "E_NSTO_UNALIGNED_A64_BODY",
                format!("AArch64 entry {idx} body not 4-byte aligned"),
            ));
        }

        verify_code_gap(&rx_code[prev_end..body_offset_usize], isa, "inter-body")?;
        verify_trampoline_slot(rx_code, isa, idx, body_offset)?;

        prev_end = body_end;
        entries.push(VerifiedNstoEntry {
            contract_id,
            slot_index,
            body_offset,
            body_len,
            stack_bound_bytes,
            cap_mask,
        });
    }

    verify_code_gap(&rx_code[prev_end..code_len], isa, "tail")?;

    Ok(VerifiedNstoImage {
        isa,
        entry_count,
        dep_count,
        code_offset: code_offset_u64,
        code_len: code_len_u64,
        artifact_blake3: compute_nsto_artifact_blake3(nsto_bytes),
        code_blake3: compute_nsto_code_blake3(rx_code),
        deps,
        entries,
    })
}

fn check_hotswap_subsumption(
    old: &VerifiedNstoImage,
    new: &VerifiedNstoImage,
) -> Result<(), Failure> {
    if new.isa() != old.isa() {
        return Err(Failure::new(
            "E_NSTO_HOTSWAP_ISA_MISMATCH",
            "hot-swap artifact ISA differs from existing slot ISA",
        ));
    }
    if new.entry_count() < old.entry_count() {
        return Err(Failure::new(
            "E_NSTO_HOTSWAP_ENTRY_SHRINK",
            format!(
                "hot-swap entry_count {} < existing {}",
                new.entry_count(),
                old.entry_count()
            ),
        ));
    }
    for (idx, old_e) in old.entries().iter().enumerate() {
        let new_e = new.entries().get(idx).ok_or_else(|| {
            Failure::new(
                "E_NSTO_HOTSWAP_ENTRY_SHRINK",
                format!("hot-swap missing entry {idx}"),
            )
        })?;
        if !ct_eq_32(new_e.contract_id(), old_e.contract_id()) {
            return Err(Failure::new(
                "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
                format!("hot-swap slot {idx} contract_id mismatch"),
            ));
        }
        let escalated = new_e.cap_mask() & !old_e.cap_mask();
        if escalated != 0 {
            return Err(Failure::new(
                "E_NSTO_HOTSWAP_CAP_ESCALATION",
                format!("hot-swap slot {idx} escalates capability mask by 0x{escalated:016x}"),
            ));
        }
        if new_e.stack_bound_bytes() > old_e.stack_bound_bytes() {
            return Err(Failure::new(
                "E_NSTO_HOTSWAP_STACK_WIDENED",
                format!(
                    "hot-swap slot {idx} widens stack {} > {}",
                    new_e.stack_bound_bytes(),
                    old_e.stack_bound_bytes()
                ),
            ));
        }
    }
    Ok(())
}

fn ranges_overlap(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> Result<bool, Failure> {
    let a_end = a_start
        .checked_add(a_len)
        .ok_or_else(|| Failure::new("E_NSTO_RX_RANGE_OVERFLOW", "RX range A overflow"))?;
    let b_end = b_start
        .checked_add(b_len)
        .ok_or_else(|| Failure::new("E_NSTO_RX_RANGE_OVERFLOW", "RX range B overflow"))?;
    Ok(a_start < b_end && b_start < a_end)
}

#[derive(Clone, Debug)]
struct AdmittedBaseSlot {
    dep_slot_index: u32,
    base_addr: BaseAddr,
    image: VerifiedNstoImage,
    admitted_at: MonotonicNanos,
}

impl AdmittedBaseSlot {
    fn view(&self) -> BaseSlotView {
        BaseSlotView {
            dep_slot_index: self.dep_slot_index,
            base_addr: self.base_addr.as_u64(),
            code_len: self.image.code_len(),
            entry_count: self.image.entry_count(),
            dep_count: self.image.dep_count(),
            isa_wire_id: self.image.isa().wire_id(),
            artifact_blake3: encode_hex_32(self.image.artifact_blake3()),
            code_blake3: encode_hex_32(self.image.code_blake3()),
            admitted_at_nanos: self.admitted_at.as_u64(),
        }
    }
}

/// Pure `#![no_std]` deterministic `O(artifacts)` `ArtifactBaseTable` admission & hot-swap engine.
#[derive(Clone, Debug)]
pub struct StoreLinkedBaseTableEngine<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> {
    mapper: M,
    clock: C,
    dep_policy: DepAdmissionPolicy,
    max_slots: usize,
    slots: Vec<AdmittedBaseSlot>,
    digest_to_slot: BTreeMap<[u8; 32], u32>,
    table_blake3: [u8; 32],
    stats: StoreLinkedTableStats,
}

impl<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> StoreLinkedBaseTableEngine<M, C> {
    pub fn new(mapper: M, clock: C, dep_policy: DepAdmissionPolicy) -> Self {
        let mut engine = Self {
            mapper,
            clock,
            dep_policy,
            max_slots: MAX_BASE_SLOTS,
            slots: Vec::new(),
            digest_to_slot: BTreeMap::new(),
            table_blake3: [0u8; 32],
            stats: StoreLinkedTableStats {
                cold_admissions: 0,
                warm_hits: 0,
                hot_swaps: 0,
                denials: 0,
            },
        };
        engine.recompute_table_blake3();
        engine
    }

    pub fn with_max_slots(
        mapper: M,
        clock: C,
        dep_policy: DepAdmissionPolicy,
        max_slots: usize,
    ) -> Result<Self, Failure> {
        if max_slots == 0 || max_slots > MAX_BASE_SLOTS {
            return Err(Failure::new(
                "E_NSTO_BAD_TABLE_CAPACITY",
                format!("max_slots {max_slots} outside [1..={MAX_BASE_SLOTS}]"),
            ));
        }
        let mut engine = Self::new(mapper, clock, dep_policy);
        engine.max_slots = max_slots;
        Ok(engine)
    }

    pub fn mapper(&self) -> &M {
        &self.mapper
    }

    pub fn clock_mut(&mut self) -> &mut C {
        &mut self.clock
    }

    pub const fn max_slots(&self) -> usize {
        self.max_slots
    }

    fn slot_count_u32(&self) -> u32 {
        // Invariant: self.slots.len() <= self.max_slots <= MAX_BASE_SLOTS (64).
        match u32::try_from(self.slots.len()) {
            Ok(v) => v,
            Err(_) => MAX_BASE_SLOTS as u32,
        }
    }

    fn max_slots_u32(&self) -> u32 {
        match u32::try_from(self.max_slots) {
            Ok(v) => v,
            Err(_) => MAX_BASE_SLOTS as u32,
        }
    }

    fn recompute_table_blake3(&mut self) {
        let mut hasher = blake3::Hasher::new();
        hasher.update(NSTO_BASE_TABLE_DIGEST_DOMAIN);
        let slot_count_u32 = self.slot_count_u32();
        hasher.update(&slot_count_u32.to_le_bytes());
        for slot in &self.slots {
            hasher.update(&slot.dep_slot_index.to_le_bytes());
            hasher.update(&slot.base_addr.as_u64().to_le_bytes());
            hasher.update(&slot.image.code_len().to_le_bytes());
            hasher.update(&slot.image.entry_count().to_le_bytes());
            hasher.update(&slot.image.isa().wire_id().to_le_bytes());
            hasher.update(slot.image.artifact_blake3());
            hasher.update(slot.image.code_blake3());
        }
        self.table_blake3 = *hasher.finalize().as_bytes();
    }

    fn ensure_disjoint_mapping(&self, base: BaseAddr, code_len: u64) -> Result<(), Failure> {
        let base_u64 = base.as_u64();
        let _end = base_u64
            .checked_add(code_len)
            .ok_or_else(|| Failure::new("E_NSTO_RX_RANGE_OVERFLOW", "base + code_len overflow"))?;
        for existing in &self.slots {
            if ranges_overlap(
                base_u64,
                code_len,
                existing.base_addr.as_u64(),
                existing.image.code_len(),
            )? {
                return Err(Failure::new(
                    "E_NSTO_RX_RANGE_OVERLAP",
                    format!(
                        "mapped RX range [0x{base_u64:016x}, +0x{code_len:x}) overlaps slot {}",
                        existing.dep_slot_index
                    ),
                ));
            }
        }
        Ok(())
    }

    fn build_admit_response(
        &self,
        slot: &AdmittedBaseSlot,
        cache_hit: bool,
        hot_swapped: bool,
    ) -> StoreLinkedAdmitResponse {
        StoreLinkedAdmitResponse {
            schema: STORE_LINKED_RPC_SCHEMA.to_string(),
            status: STORE_LINKED_AUTHENTICATED_STATUS.to_string(),
            authenticated: true,
            admitted: false,
            verified: false,
            independent_kernel_verified: false,
            wx_clean: true,
            unverified_text_bytes: 0,
            cache_hit,
            hot_swapped,
            dep_slot_index: slot.dep_slot_index,
            base_addr: slot.base_addr.as_u64(),
            code_len: slot.image.code_len(),
            entry_count: slot.image.entry_count(),
            dep_count: slot.image.dep_count(),
            isa_wire_id: slot.image.isa().wire_id(),
            artifact_blake3: encode_hex_32(slot.image.artifact_blake3()),
            code_blake3: encode_hex_32(slot.image.code_blake3()),
            table_blake3: encode_hex_32(&self.table_blake3),
            slot_count: self.slot_count_u32(),
            admitted_at_nanos: slot.admitted_at.as_u64(),
        }
    }

    /// Dispatch a decoded [`StoreLinkedRpcRequest`] into a fail-closed [`StoreLinkedRpcResponse`].
    pub fn handle_rpc_request(&mut self, req: StoreLinkedRpcRequest) -> StoreLinkedRpcResponse {
        match req {
            StoreLinkedRpcRequest::AdmitArtifact(admit_req) => match self.admit_artifact(&admit_req) {
                Ok(resp) => StoreLinkedRpcResponse::Admitted(resp),
                Err(err) => StoreLinkedRpcResponse::Denied {
                    schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                    error_code: err.code().to_string(),
                    message: err.message().to_string(),
                },
            },
            StoreLinkedRpcRequest::HotSwapArtifact(swap_req) => {
                match self.hot_swap_artifact(&swap_req) {
                    Ok(resp) => StoreLinkedRpcResponse::Admitted(resp),
                    Err(err) => StoreLinkedRpcResponse::Denied {
                        schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                        error_code: err.code().to_string(),
                        message: err.message().to_string(),
                    },
                }
            }
            StoreLinkedRpcRequest::ResolveSlot {
                dep_slot_index,
                entry_slot_index,
            } => match self.resolve_trampoline_addr(dep_slot_index, entry_slot_index) {
                Ok(trampoline_addr) => match self.lookup_slot(dep_slot_index) {
                    Some(slot_view) => StoreLinkedRpcResponse::SlotResolved {
                        schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                        dep_slot_index,
                        entry_slot_index,
                        trampoline_addr,
                        artifact_blake3: slot_view.artifact_blake3().to_string(),
                        table_blake3: encode_hex_32(&self.table_blake3),
                    },
                    None => {
                        self.stats.denials = self.stats.denials.saturating_add(1);
                        StoreLinkedRpcResponse::Denied {
                            schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                            error_code: "E_NSTO_SLOT_NOT_FOUND".to_string(),
                            message: format!("slot {dep_slot_index} missing after resolve"),
                        }
                    }
                },
                Err(err) => {
                    self.stats.denials = self.stats.denials.saturating_add(1);
                    StoreLinkedRpcResponse::Denied {
                        schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                        error_code: err.code().to_string(),
                        message: err.message().to_string(),
                    }
                }
            },
            StoreLinkedRpcRequest::TableStatus => StoreLinkedRpcResponse::TableStatus {
                schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                slot_count: self.slot_count_u32(),
                max_slots: self.max_slots_u32(),
                table_blake3: encode_hex_32(&self.table_blake3),
                cold_admissions: self.stats.cold_admissions,
                warm_hits: self.stats.warm_hits,
                hot_swaps: self.stats.hot_swaps,
                denials: self.stats.denials,
            },
        }
    }

    /// Decode a 4-byte length-prefixed JSON request frame, dispatch, and encode response frame.
    pub fn handle_rpc_frame(&mut self, request_frame: &[u8]) -> Result<Vec<u8>, Failure> {
        let req: StoreLinkedRpcRequest = decode_frame(request_frame, MAX_REQUEST_FRAME_BYTES)?;
        let resp = self.handle_rpc_request(req);
        encode_frame(&resp, MAX_RESPONSE_FRAME_BYTES)
    }

    fn admit_artifact_inner(
        &mut self,
        req: &StoreLinkedAdmitRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let StoreLinkedAdmitRequest {
            expected_artifact_blake3,
            nsto_bytes,
        } = req;
        let expected_hash = decode_hex_32(expected_artifact_blake3, "expected_artifact_blake3")?;
        let actual_hash = compute_nsto_artifact_blake3(nsto_bytes);
        if !ct_eq_32(&actual_hash, &expected_hash) {
            return Err(Failure::new(
                "E_NSTO_ARTIFACT_PIN_MISMATCH",
                format!(
                    "NSTO artifact digest {} != pinned {}",
                    encode_hex_32(&actual_hash),
                    expected_artifact_blake3
                ),
            ));
        }

        // O(1) / O(log K) warm cache hit after cryptographic digest authentication.
        if let Some(&existing_slot_idx) = self.digest_to_slot.get(&actual_hash) {
            let slot_usize = usize::try_from(existing_slot_idx)
                .map_err(|_| Failure::new("E_NSTO_SLOT_NOT_FOUND", "slot index overflow"))?;
            if let Some(slot) = self.slots.get(slot_usize) {
                self.stats.warm_hits = self.stats.warm_hits.saturating_add(1);
                return Ok(self.build_admit_response(slot, true, false));
            }
        }

        // Cold miss: verify structure, enforce dependency policy & capacity, map immutable RX.
        let image = verify_nsto_v1_bytes(nsto_bytes)?;
        match self.dep_policy {
            DepAdmissionPolicy::AllowUnresolvedDeps => {}
            DepAdmissionPolicy::RequireDepsAdmitted => {
                for (idx, dep) in image.deps().iter().enumerate() {
                    if !self.digest_to_slot.contains_key(dep.dep_artifact_blake3()) {
                        return Err(Failure::new(
                            "E_NSTO_DEP_NOT_ADMITTED",
                            format!(
                                "dependency slot {idx} ({}) is not admitted in ArtifactBaseTable",
                                encode_hex_32(dep.dep_artifact_blake3())
                            ),
                        ));
                    }
                }
            }
        }

        if self.slots.len() >= self.max_slots {
            return Err(Failure::new(
                "E_NSTO_BASE_TABLE_FULL",
                format!(
                    "ArtifactBaseTable is full ({} / {} slots)",
                    self.slots.len(),
                    self.max_slots
                ),
            ));
        }

        let code_off = usize::try_from(image.code_offset())
            .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "code_offset usize overflow"))?;
        let rx_code = nsto_bytes
            .get(code_off..)
            .ok_or_else(|| Failure::new("E_NSTO_BAD_CODE_OFFSET", "code slice out of bounds"))?;

        let base_addr = self.mapper.map_immutable_rx(image.artifact_blake3(), rx_code)?;
        self.ensure_disjoint_mapping(base_addr, image.code_len())?;

        let dep_slot_index = u32::try_from(self.slots.len())
            .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "slot index overflow"))?;
        let admitted_at = self.clock.now_nanos();
        let artifact_key = *image.artifact_blake3();
        self.slots.push(AdmittedBaseSlot {
            dep_slot_index,
            base_addr,
            image,
            admitted_at,
        });
        self.digest_to_slot.insert(artifact_key, dep_slot_index);
        self.recompute_table_blake3();
        self.stats.cold_admissions = self.stats.cold_admissions.saturating_add(1);

        let slot_usize = usize::try_from(dep_slot_index)
            .map_err(|_| Failure::new("E_NSTO_SLOT_NOT_FOUND", "slot index overflow"))?;
        let slot = self
            .slots
            .get(slot_usize)
            .ok_or_else(|| Failure::new("E_NSTO_SLOT_NOT_FOUND", "inserted slot missing"))?;
        Ok(self.build_admit_response(slot, false, false))
    }

    fn hot_swap_artifact_inner(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let StoreLinkedHotSwapRequest {
            dep_slot_index,
            expected_old_artifact_blake3,
            expected_new_artifact_blake3,
            new_nsto_bytes,
        } = req;
        let expected_old =
            decode_hex_32(expected_old_artifact_blake3, "expected_old_artifact_blake3")?;
        let expected_new =
            decode_hex_32(expected_new_artifact_blake3, "expected_new_artifact_blake3")?;

        let slot_usize = usize::try_from(*dep_slot_index)
            .map_err(|_| Failure::new("E_NSTO_SLOT_NOT_FOUND", "dep_slot_index overflow"))?;
        let old_slot = self.slots.get(slot_usize).ok_or_else(|| {
            Failure::new(
                "E_NSTO_SLOT_NOT_FOUND",
                format!("ArtifactBaseTable slot {dep_slot_index} does not exist"),
            )
        })?;
        if !ct_eq_32(old_slot.image.artifact_blake3(), &expected_old) {
            return Err(Failure::new(
                "E_NSTO_HOTSWAP_OLD_PIN_MISMATCH",
                format!(
                    "slot {dep_slot_index} holds {} != expected old {}",
                    encode_hex_32(old_slot.image.artifact_blake3()),
                    expected_old_artifact_blake3
                ),
            ));
        }

        let actual_new = compute_nsto_artifact_blake3(new_nsto_bytes);
        if !ct_eq_32(&actual_new, &expected_new) {
            return Err(Failure::new(
                "E_NSTO_ARTIFACT_PIN_MISMATCH",
                format!(
                    "hot-swap artifact digest {} != pinned {}",
                    encode_hex_32(&actual_new),
                    expected_new_artifact_blake3
                ),
            ));
        }

        let new_image = verify_nsto_v1_bytes(new_nsto_bytes)?;
        check_hotswap_subsumption(&old_slot.image, &new_image)?;

        if let Some(&existing_slot) = self.digest_to_slot.get(new_image.artifact_blake3()) {
            if existing_slot != *dep_slot_index {
                return Err(Failure::new(
                    "E_NSTO_HOTSWAP_DUPLICATE_ARTIFACT",
                    format!(
                        "hot-swap target artifact is already admitted at distinct slot {existing_slot}"
                    ),
                ));
            }
        }

        match self.dep_policy {
            DepAdmissionPolicy::AllowUnresolvedDeps => {}
            DepAdmissionPolicy::RequireDepsAdmitted => {
                for (idx, dep) in new_image.deps().iter().enumerate() {
                    if !self.digest_to_slot.contains_key(dep.dep_artifact_blake3()) {
                        return Err(Failure::new(
                            "E_NSTO_DEP_NOT_ADMITTED",
                            format!(
                                "hot-swap dependency slot {idx} ({}) is not admitted in ArtifactBaseTable",
                                encode_hex_32(dep.dep_artifact_blake3())
                            ),
                        ));
                    }
                }
            }
        }

        let code_off = usize::try_from(new_image.code_offset())
            .map_err(|_| Failure::new("E_NSTO_OFFSET_OVERFLOW", "code_offset usize overflow"))?;
        let rx_code = new_nsto_bytes
            .get(code_off..)
            .ok_or_else(|| Failure::new("E_NSTO_BAD_CODE_OFFSET", "code slice out of bounds"))?;

        let new_base = self
            .mapper
            .map_immutable_rx(new_image.artifact_blake3(), rx_code)?;
        self.ensure_disjoint_mapping(new_base, new_image.code_len())?;

        let old_key = *old_slot.image.artifact_blake3();
        let new_key = *new_image.artifact_blake3();
        let admitted_at = self.clock.now_nanos();

        if let Some(slot_mut) = self.slots.get_mut(slot_usize) {
            slot_mut.base_addr = new_base;
            slot_mut.image = new_image;
            slot_mut.admitted_at = admitted_at;
        } else {
            return Err(Failure::new(
                "E_NSTO_SLOT_NOT_FOUND",
                format!("slot {dep_slot_index} vanished during hot-swap"),
            ));
        }

        if !ct_eq_32(&old_key, &new_key) {
            let _ = self.digest_to_slot.remove(&old_key);
        }
        self.digest_to_slot.insert(new_key, *dep_slot_index);
        self.recompute_table_blake3();
        self.stats.hot_swaps = self.stats.hot_swaps.saturating_add(1);

        let updated = self
            .slots
            .get(slot_usize)
            .ok_or_else(|| Failure::new("E_NSTO_SLOT_NOT_FOUND", "swapped slot missing"))?;
        Ok(self.build_admit_response(updated, false, true))
    }
}

impl<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> StoreLinkedBaseTablePort
    for StoreLinkedBaseTableEngine<M, C>
{
    fn admit_artifact(
        &mut self,
        req: &StoreLinkedAdmitRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let res = self.admit_artifact_inner(req);
        if res.is_err() {
            self.stats.denials = self.stats.denials.saturating_add(1);
        }
        res
    }

    fn hot_swap_artifact(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let res = self.hot_swap_artifact_inner(req);
        if res.is_err() {
            self.stats.denials = self.stats.denials.saturating_add(1);
        }
        res
    }

    fn lookup_slot(&self, dep_slot_index: u32) -> Option<BaseSlotView> {
        let idx = usize::try_from(dep_slot_index).ok()?;
        self.slots.get(idx).map(AdmittedBaseSlot::view)
    }

    fn lookup_by_artifact(&self, artifact_blake3: &[u8; 32]) -> Option<BaseSlotView> {
        let &slot_idx = self.digest_to_slot.get(artifact_blake3)?;
        self.lookup_slot(slot_idx)
    }

    fn resolve_trampoline_addr(
        &self,
        dep_slot_index: u32,
        entry_slot_index: u32,
    ) -> Result<u64, Failure> {
        let slot_usize = usize::try_from(dep_slot_index)
            .map_err(|_| Failure::new("E_NSTO_SLOT_NOT_FOUND", "dep_slot_index overflow"))?;
        let slot = self.slots.get(slot_usize).ok_or_else(|| {
            Failure::new(
                "E_NSTO_SLOT_NOT_FOUND",
                format!("ArtifactBaseTable slot {dep_slot_index} not found"),
            )
        })?;
        if entry_slot_index >= slot.image.entry_count() {
            return Err(Failure::new(
                "E_NSTO_ENTRY_SLOT_OOB",
                format!(
                    "entry slot {entry_slot_index} >= entry_count {}",
                    slot.image.entry_count()
                ),
            ));
        }
        let offset = u64::from(entry_slot_index)
            .checked_mul(u64::from(NSTO_TRAMPOLINE_STRIDE))
            .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "trampoline offset overflow"))?;
        slot.base_addr
            .as_u64()
            .checked_add(offset)
            .ok_or_else(|| Failure::new("E_NSTO_OFFSET_OVERFLOW", "trampoline address overflow"))
    }

    fn table_blake3(&self) -> [u8; 32] {
        self.table_blake3
    }

    fn slot_count(&self) -> usize {
        self.slots.len()
    }

    fn stats(&self) -> StoreLinkedTableStats {
        self.stats
    }
}
