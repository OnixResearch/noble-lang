#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Generation-Preserving `SpecHandle(FrozenSpecId)` Live W^X
//! Hot-Swap Controller with Incremental 4 KiB `bao-tree` Verification & Embedded `NLD1` Replay.
//!
//! Pillar #5 of Noble v2.0:
//! - Applications hold a [`SpecHandle`] pinned immutably to a 32-byte [`FrozenSpecId`]
//!   (plus `contract_id` and `abi_id`) — NEVER a mutable package name or version string.
//! - Incoming superoptimized `.npkg` v3 upgrades arrive over a 4 KiB BLAKE3 `bao-tree`
//!   verified stream (matching `noble-iroh-store::bao_stream_verify` bit-for-bit):
//!   1. Any 1-bit tamper in chunk #0 (or chunk `k`) fails IMMEDIATELY on packet #1 with
//!      `E_BAO_ROOT_MISMATCH` before buffering remaining packets or touching the kernel.
//!   2. Embedded per-symbol `NLD1` proofs are unconditionally replayed by `#![no_std]`
//!      `NoStdLeanKernel` against consumer-owned `expected_statements` (rejecting unbound
//!      replays, forged proofs, wrong `spec_id`, and `DEV_CI_LMS_PUBKEY_BLAKE3`).
//!   3. Verified executable bytes are staged into a fresh disjoint 4 KiB-aligned W^X page
//!      slot via Verus-verified `wx_hotswap_core` (`RwNx -> RxClean -> TLB flushed`) and
//!      sealed via `ExecMemoryPort` BEFORE atomic commit (`wx_commit_hotswap`).
//!   4. Old active slots transition atomically to `PagePermState::Revoked` (`P=0` guard page)
//!      and their underlying RX regions are immediately unmapped via [`RevocableExecMemoryPort`]
//!      (`RxClean -> GuardUnmapped`, zero leaked RX pages); atomic rollback re-stages the previous
//!      verified artifact into a fresh disjoint W^X page range with strictly monotonic logical
//!      generation (`2 -> 3`, never backwards `2 -> 1`) and strictly monotonic hardware `wx_epoch`.
//!
//! Security & TCB Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//!   ZERO `..` struct wildcards, ZERO `Deserialize` on verified receipts/handles.

use alloc::{collections::BTreeMap, format, string::String, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, WxHotswapError, WxPageSlot, WX_MAX_PAGES,
    WX_PAGE_SIZE_4K,
};
use noble_verify_core::npkg_v3_core::{
    wx_seal_rx_with_permit, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth,
    NpkgV3SpecVerifiedView, SealPermit,
};
use noble_verify_core::ports::{
    wx_mark_tlb_flushed_with_witness, ExecMemoryError, ExecMemoryPort, ExecRegionId,
    SealedExecRegion, SimulatedWxMemoryPort, WxPageState, E_EXEC_MEM_UNKNOWN_REGION,
};
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    check_refinement_subtyping_variance, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

use crate::baremetal_hotswap::{MAX_BAREMETAL_CODE_BYTES, MAX_REVOKED_SLOT_HISTORY};
use crate::npkg_v3::{verify_npkg_v3_embed_admitted, VerifiedNpkgV3EmbedBinding};

/// 4 KiB chunk-group granularity (bit-identical with `noble-iroh-store::bao_stream_verify`).
pub const SPEC_BAO_CHUNK_GROUP_BYTES: usize = 4096;

/// Domain separators (bit-identical with `noble-iroh-store::bao_stream_verify`).
pub const SPEC_BAO_LEAF_DOMAIN: &[u8] = b"noble-bao-4k-leaf/v1\0";
pub const SPEC_BAO_PARENT_DOMAIN: &[u8] = b"noble-bao-4k-parent/v1\0";
pub const SPEC_BAO_ROOT_DOMAIN: &[u8] = b"noble-bao-4k-root/v1\0";

/// Hard upper bound on a Bao-streamed `.npkg` v3 payload in `noble-embed` (32 MiB).
pub const MAX_SPEC_BAO_STREAM_BYTES: u64 = 32 * 1024 * 1024;

/// Hard upper bound on rollback history entries retained by a [`SpecHandle`].
pub const MAX_SPEC_HANDLE_ROLLBACK_DEPTH: usize = 16;

/// Default initial 4 KiB-aligned virtual base address for W^X slot allocation.
pub const DEFAULT_SPEC_WX_BASE_VADDR: u64 = 0x1000_0000;

/// Fail-closed error codes matching `noble-iroh-store::bao_stream_verify` and W^X hot-swap.
pub const E_BAO_ROOT_MISMATCH: &str = "E_BAO_ROOT_MISMATCH";
pub const E_BAO_CHUNK_OOB: &str = "E_BAO_CHUNK_OOB";
pub const E_BAO_PROOF_TRUNCATED: &str = "E_BAO_PROOF_TRUNCATED";
pub const E_BAO_LENGTH_MISMATCH: &str = "E_BAO_LENGTH_MISMATCH";
pub const E_BAO_DUPLICATE_CHUNK: &str = "E_BAO_DUPLICATE_CHUNK";
pub const E_BAO_CAPACITY_EXCEEDED: &str = "E_BAO_CAPACITY_EXCEEDED";
pub const E_SPEC_HOTSWAP_SPEC_ID_MISMATCH: &str = "E_SPEC_HOTSWAP_SPEC_ID_MISMATCH";
pub const E_SPEC_HOTSWAP_CONTRACT_MISMATCH: &str = "E_SPEC_HOTSWAP_CONTRACT_MISMATCH";
pub const E_SPEC_HOTSWAP_ABI_MISMATCH: &str = "E_SPEC_HOTSWAP_ABI_MISMATCH";
pub const E_SPEC_HOTSWAP_EMPTY_CODE: &str = "E_SPEC_HOTSWAP_EMPTY_CODE";
pub const E_SPEC_HOTSWAP_CODE_TOO_LARGE: &str = "E_SPEC_HOTSWAP_CODE_TOO_LARGE";
pub const E_SPEC_HOTSWAP_VADDR_OVERFLOW: &str = "E_SPEC_HOTSWAP_VADDR_OVERFLOW";
pub const E_SPEC_HOTSWAP_REVOKED_HISTORY_FULL: &str = "E_SPEC_HOTSWAP_REVOKED_HISTORY_FULL";
pub const E_SPEC_HOTSWAP_REVOKED_RANGE_REUSE: &str = "E_SPEC_HOTSWAP_REVOKED_RANGE_REUSE";
pub const E_SPEC_HOTSWAP_GENERATION_OVERFLOW: &str = "E_SPEC_HOTSWAP_GENERATION_OVERFLOW";
pub const E_SPEC_HOTSWAP_NO_ROLLBACK_HISTORY: &str = "E_SPEC_HOTSWAP_NO_ROLLBACK_HISTORY";
pub const E_SPEC_HOTSWAP_NOT_EXECUTABLE: &str = "E_SPEC_HOTSWAP_NOT_EXECUTABLE";
pub const E_SPEC_HOTSWAP_STACK_BELOW_PROVEN: &str = "E_SPEC_HOTSWAP_STACK_BELOW_PROVEN";
pub const E_SPEC_HOTSWAP_STACK_WIDENED: &str = "E_SPEC_HOTSWAP_STACK_WIDENED";
pub const E_SPEC_HOTSWAP_FUEL_WIDENED: &str = "E_SPEC_HOTSWAP_FUEL_WIDENED";
pub const E_SPEC_HOTSWAP_SUBTYPE_VARIANCE_VIOLATION: &str = E_NSTO_SUBTYPE_VARIANCE_VIOLATION;
pub const E_SPEC_HOTSWAP_EXEC_MEM_REVOKE_FAILED: &str = "E_SPEC_HOTSWAP_EXEC_MEM_REVOKE_FAILED";
pub const E_EXEC_MEM_ALREADY_REVOKED: &str = "E_EXEC_MEM_ALREADY_REVOKED";
pub const E_EXEC_MEM_NOT_SEALED: &str = "E_EXEC_MEM_NOT_SEALED";
pub const E_EXEC_MEM_SEAL_MISMATCH: &str = "E_EXEC_MEM_SEAL_MISMATCH";

/// Lifecycle state tracked by [`RevocableInMemoryExecPort`] for W^X RX regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RevocableRxState {
    RwNx,
    RxClean,
    GuardUnmapped,
}

/// Hardware/simulator RX revocation extension port for [`ExecMemoryPort`].
///
/// Defined directly in `noble-embed::spec_hotswap` (leaving bedrock `noble_verify_core::ports`
/// untouched) so [`SpecHandle`] can immediately revoke replaced and failed-commit RX regions
/// (`RxClean -> GuardUnmapped`), guaranteeing at most ONE live `RxClean` region per handle.
pub trait RevocableExecMemoryPort: ExecMemoryPort {
    /// Permanently revoke / unmap a sealed `RxClean` region (`RxClean -> GuardUnmapped`).
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError>;

    /// Number of currently live, unrevoked `RxClean` executable regions.
    fn active_rx_region_count(&self) -> usize;
}

/// Safe `#![no_std]` + `alloc` revocable W^X executable memory port wrapping
/// [`SimulatedWxMemoryPort`] with explicit `RwNx -> RxClean -> GuardUnmapped` state transitions.
#[derive(Debug)]
pub struct RevocableInMemoryExecPort {
    inner: SimulatedWxMemoryPort,
    states: BTreeMap<ExecRegionId, RevocableRxState>,
    active_rx_regions: BTreeMap<ExecRegionId, SealedExecRegion>,
    revoked_regions: BTreeMap<ExecRegionId, SealedExecRegion>,
    active_rx_bytes: usize,
}

impl RevocableInMemoryExecPort {
    pub const fn new(max_total_bytes: usize) -> Self {
        Self {
            inner: SimulatedWxMemoryPort::new(max_total_bytes),
            states: BTreeMap::new(),
            active_rx_regions: BTreeMap::new(),
            revoked_regions: BTreeMap::new(),
            active_rx_bytes: 0,
        }
    }

    pub const fn allocated_bytes(&self) -> usize {
        self.inner.allocated_bytes()
    }

    pub const fn active_rx_bytes(&self) -> usize {
        self.active_rx_bytes
    }

    pub fn active_rx_region_count(&self) -> usize {
        self.active_rx_regions.len()
    }

    pub fn revoked_rx_region_count(&self) -> usize {
        self.revoked_regions.len()
    }

    pub fn revocable_state(&self, region: ExecRegionId) -> Option<RevocableRxState> {
        self.states.get(&region).copied()
    }

    /// Inspect immutable bytes of a currently active (non-revoked) `RxClean` region.
    pub fn read_sealed_bytes(&self, region: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        match self.states.get(&region) {
            Some(RevocableRxState::GuardUnmapped) => Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} was revoked to GuardUnmapped", region.raw()),
            )),
            _ => self.inner.read_sealed_bytes(region),
        }
    }
}

impl ExecMemoryPort for RevocableInMemoryExecPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        let id = self.inner.alloc_rw_pages(byte_len)?;
        self.states.insert(id, RevocableRxState::RwNx);
        Ok(id)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        if matches!(self.states.get(&region), Some(RevocableRxState::GuardUnmapped)) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("write rejected on revoked GuardUnmapped region {}", region.raw()),
            ));
        }
        self.inner.write_code(region, offset, bytes)
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        if matches!(self.states.get(&region), Some(RevocableRxState::GuardUnmapped)) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("seal rejected on revoked GuardUnmapped region {}", region.raw()),
            ));
        }
        let sealed = self.inner.seal_rx_and_flush(region)?;
        self.states.insert(region, RevocableRxState::RxClean);
        self.active_rx_regions.insert(region, sealed);
        self.active_rx_bytes = self
            .active_rx_bytes
            .saturating_add(sealed.page_aligned_len());
        Ok(sealed)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        if matches!(self.states.get(&region), Some(RevocableRxState::GuardUnmapped)) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} is GuardUnmapped (revoked)", region.raw()),
            ));
        }
        self.inner.region_state(region)
    }
}

impl RevocableExecMemoryPort for RevocableInMemoryExecPort {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        let id = region.region_id();
        match self.states.get(&id).copied() {
            Some(RevocableRxState::RxClean) => {
                let recorded = self.active_rx_regions.get(&id).copied().ok_or_else(|| {
                    ExecMemoryError::new(
                        E_EXEC_MEM_UNKNOWN_REGION,
                        format!("active RX table missing region {}", id.raw()),
                    )
                })?;
                if recorded != region {
                    return Err(ExecMemoryError::new(
                        E_EXEC_MEM_SEAL_MISMATCH,
                        format!(
                            "revoke_rx_region witness mismatch for region {}",
                            id.raw()
                        ),
                    ));
                }
                let _removed = self.active_rx_regions.remove(&id);
                self.states.insert(id, RevocableRxState::GuardUnmapped);
                self.revoked_regions.insert(id, region);
                self.active_rx_bytes = self
                    .active_rx_bytes
                    .saturating_sub(region.page_aligned_len());
                Ok(())
            }
            Some(RevocableRxState::GuardUnmapped) => Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} is already revoked (GuardUnmapped)", id.raw()),
            )),
            Some(RevocableRxState::RwNx) => Err(ExecMemoryError::new(
                E_EXEC_MEM_NOT_SEALED,
                format!("cannot revoke unsealed RwNx region {}", id.raw()),
            )),
            None => Err(ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown executable region id {}", id.raw()),
            )),
        }
    }

    fn active_rx_region_count(&self) -> usize {
        self.active_rx_regions.len()
    }
}

/// Immutable content-addressed Layer-1 specification identity (`spec_id`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FrozenSpecId([u8; 32]);

impl FrozenSpecId {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        encode_hex(&self.0)
    }
}

impl fmt::Debug for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FrozenSpecId({})", self.to_hex())
    }
}

impl fmt::Display for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Exhaustive closed error kind for [`SpecHandle`] Bao verification and W^X hot-swap operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecHotSwapErrorKind {
    BaoRootMismatch,
    BaoChunkOob,
    BaoProofTruncated,
    BaoLengthMismatch,
    BaoDuplicateChunk,
    BaoCapacityExceeded,
    EmbedVerify(&'static str),
    SpecIdMismatch,
    ContractIdMismatch,
    AbiIdMismatch,
    EmptyCode,
    CodeTooLarge,
    VaddrOverflow,
    RevokedHistoryFull,
    RevokedRangeReuse,
    GenerationOverflow,
    NoRollbackHistory,
    NotExecutable,
    StackBelowProven,
    StackWidened,
    FuelWidened,
    SubtypeVarianceViolation,
    ExecMemRevokeFailed,
    WxCore(WxHotswapError),
}

impl SpecHotSwapErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::BaoRootMismatch => E_BAO_ROOT_MISMATCH,
            Self::BaoChunkOob => E_BAO_CHUNK_OOB,
            Self::BaoProofTruncated => E_BAO_PROOF_TRUNCATED,
            Self::BaoLengthMismatch => E_BAO_LENGTH_MISMATCH,
            Self::BaoDuplicateChunk => E_BAO_DUPLICATE_CHUNK,
            Self::BaoCapacityExceeded => E_BAO_CAPACITY_EXCEEDED,
            Self::EmbedVerify(code) => code,
            Self::SpecIdMismatch => E_SPEC_HOTSWAP_SPEC_ID_MISMATCH,
            Self::ContractIdMismatch => E_SPEC_HOTSWAP_CONTRACT_MISMATCH,
            Self::AbiIdMismatch => E_SPEC_HOTSWAP_ABI_MISMATCH,
            Self::EmptyCode => E_SPEC_HOTSWAP_EMPTY_CODE,
            Self::CodeTooLarge => E_SPEC_HOTSWAP_CODE_TOO_LARGE,
            Self::VaddrOverflow => E_SPEC_HOTSWAP_VADDR_OVERFLOW,
            Self::RevokedHistoryFull => E_SPEC_HOTSWAP_REVOKED_HISTORY_FULL,
            Self::RevokedRangeReuse => E_SPEC_HOTSWAP_REVOKED_RANGE_REUSE,
            Self::GenerationOverflow => E_SPEC_HOTSWAP_GENERATION_OVERFLOW,
            Self::NoRollbackHistory => E_SPEC_HOTSWAP_NO_ROLLBACK_HISTORY,
            Self::NotExecutable => E_SPEC_HOTSWAP_NOT_EXECUTABLE,
            Self::StackBelowProven => E_SPEC_HOTSWAP_STACK_BELOW_PROVEN,
            Self::StackWidened => E_SPEC_HOTSWAP_STACK_WIDENED,
            Self::FuelWidened => E_SPEC_HOTSWAP_FUEL_WIDENED,
            Self::SubtypeVarianceViolation => E_SPEC_HOTSWAP_SUBTYPE_VARIANCE_VIOLATION,
            Self::ExecMemRevokeFailed => E_SPEC_HOTSWAP_EXEC_MEM_REVOKE_FAILED,
            Self::WxCore(err) => match err {
                WxHotswapError::NullBaseVaddr => "E_BM_WX_NULL_BASE_VADDR",
                WxHotswapError::UnalignedBaseVaddr => "E_BM_WX_UNALIGNED_BASE_VADDR",
                WxHotswapError::ZeroPages => "E_BM_WX_ZERO_PAGES",
                WxHotswapError::EmptyCode => "E_BM_WX_EMPTY_CODE",
                WxHotswapError::RangeSizeOverflow => "E_BM_WX_RANGE_SIZE_OVERFLOW",
                WxHotswapError::RangeEndOverflow => "E_BM_WX_RANGE_END_OVERFLOW",
                WxHotswapError::CodeExceedsPages => "E_BM_WX_CODE_EXCEEDS_PAGES",
                WxHotswapError::InvalidPermissionState => "E_BM_WX_INVALID_PERM_STATE",
                WxHotswapError::AdmissionNotVerified => "E_BM_WX_ADMISSION_NOT_VERIFIED",
                WxHotswapError::BytesHashMismatch => "E_BM_WX_BYTES_HASH_MISMATCH",
                WxHotswapError::TlbNotFlushed => "E_BM_WX_TLB_NOT_FLUSHED",
                WxHotswapError::GenerationOverflow => "E_BM_WX_GENERATION_OVERFLOW",
                WxHotswapError::GenerationNotMonotone => "E_BM_WX_GENERATION_NOT_MONOTONE",
                WxHotswapError::SlotsNotDisjoint => "E_BM_WX_SLOTS_NOT_DISJOINT",
                WxHotswapError::SlotRevoked => "E_BM_WX_SLOT_REVOKED",
            },
        }
    }
}

/// Fail-closed structured error returned by [`SpecHandle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecHotSwapError {
    pub kind: SpecHotSwapErrorKind,
    pub code: &'static str,
    pub message: String,
    pub packets_processed: usize,
}

impl SpecHotSwapError {
    pub fn new(kind: SpecHotSwapErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
            packets_processed: 0,
        }
    }

    pub fn with_packets(
        kind: SpecHotSwapErrorKind,
        message: impl Into<String>,
        packets_processed: usize,
    ) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
            packets_processed,
        }
    }
}

impl fmt::Display for SpecHotSwapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: {} (packets_processed={})",
            self.code, self.message, self.packets_processed
        )
    }
}

impl core::error::Error for SpecHotSwapError {}

/// Single 4 KiB Bao chunk packet (wire-compatible with `noble-iroh-store::bao_stream_verify`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecBaoChunkPacket {
    pub chunk_index: u64,
    pub data: Vec<u8>,
    pub auth_path: Vec<[u8; 32]>,
}

/// Complete 4 KiB Bao-encoded stream delivered to [`SpecHandle::hotswap_from_bao_stream`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecBaoStream {
    pub root_hash: [u8; 32],
    pub total_len: u64,
    pub chunk_count: u64,
    pub packets: Vec<SpecBaoChunkPacket>,
}

#[inline]
const fn largest_power_of_two_less_than(n: u64) -> u64 {
    let shift = 63u32.saturating_sub((n - 1).leading_zeros());
    1u64 << shift
}

#[inline]
const fn chunk_count_for_len(total_len: u64) -> u64 {
    if total_len == 0 {
        1
    } else {
        ((total_len - 1) / (SPEC_BAO_CHUNK_GROUP_BYTES as u64)) + 1
    }
}

fn spec_bao_leaf_cv(chunk_index: u64, data: &[u8]) -> Result<[u8; 32], SpecHotSwapError> {
    let len_u32 = u32::try_from(data.len()).map_err(|_| {
        SpecHotSwapError::new(
            SpecHotSwapErrorKind::BaoLengthMismatch,
            format!("Bao leaf chunk length {} exceeds u32::MAX", data.len()),
        )
    })?;
    let mut h = blake3::Hasher::new();
    h.update(SPEC_BAO_LEAF_DOMAIN);
    h.update(&chunk_index.to_le_bytes());
    h.update(&len_u32.to_le_bytes());
    h.update(data);
    Ok(*h.finalize().as_bytes())
}

fn spec_bao_parent_cv(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SPEC_BAO_PARENT_DOMAIN);
    h.update(left);
    h.update(right);
    *h.finalize().as_bytes()
}

fn spec_bao_finalize_root(total_len: u64, top_cv: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SPEC_BAO_ROOT_DOMAIN);
    h.update(&total_len.to_le_bytes());
    h.update(top_cv);
    *h.finalize().as_bytes()
}

fn spec_expected_chunk_len(total_len: u64, chunk_index: u64) -> Result<usize, SpecHotSwapError> {
    let total_chunks = chunk_count_for_len(total_len);
    if chunk_index >= total_chunks {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::BaoChunkOob,
            format!("chunk_index {chunk_index} >= total_chunks {total_chunks}"),
        ));
    }
    if total_len == 0 {
        return Ok(0);
    }
    if chunk_index + 1 < total_chunks {
        Ok(SPEC_BAO_CHUNK_GROUP_BYTES)
    } else {
        let start = chunk_index
            .checked_mul(SPEC_BAO_CHUNK_GROUP_BYTES as u64)
            .ok_or_else(|| {
                SpecHotSwapError::new(SpecHotSwapErrorKind::BaoChunkOob, "chunk offset overflow")
            })?;
        let rem = total_len.checked_sub(start).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::BaoLengthMismatch,
                "final chunk length underflow",
            )
        })?;
        Ok(rem as usize)
    }
}

fn spec_expected_path_turns(chunk_index: u64, total_chunks: u64) -> Vec<bool> {
    let mut turns = Vec::with_capacity(32);
    let mut lo = 0u64;
    let mut count = total_chunks;
    while count > 1 {
        let left = largest_power_of_two_less_than(count);
        if chunk_index < lo + left {
            turns.push(false);
            count = left;
        } else {
            turns.push(true);
            lo += left;
            count -= left;
        }
    }
    turns.reverse();
    turns
}

enum MiniBaoNode {
    Leaf {
        cv: [u8; 32],
    },
    Parent {
        cv: [u8; 32],
        left_chunks: u64,
        left: alloc::boxed::Box<MiniBaoNode>,
        right: alloc::boxed::Box<MiniBaoNode>,
    },
}

impl MiniBaoNode {
    const fn cv(&self) -> &[u8; 32] {
        match self {
            Self::Leaf { cv } => cv,
            Self::Parent {
                cv,
                left_chunks: _,
                left: _,
                right: _,
            } => cv,
        }
    }

    fn build(leaf_cvs: &[[u8; 32]], lo: u64, count: u64) -> Self {
        if count == 1 {
            return Self::Leaf {
                cv: leaf_cvs[lo as usize],
            };
        }
        let left_chunks = largest_power_of_two_less_than(count);
        let left = Self::build(leaf_cvs, lo, left_chunks);
        let right = Self::build(leaf_cvs, lo + left_chunks, count - left_chunks);
        let cv = spec_bao_parent_cv(left.cv(), right.cv());
        Self::Parent {
            cv,
            left_chunks,
            left: alloc::boxed::Box::new(left),
            right: alloc::boxed::Box::new(right),
        }
    }

    fn auth_path_for_chunk(&self, chunk_index: u64, lo: u64) -> Vec<[u8; 32]> {
        let mut path = Vec::with_capacity(32);
        let mut cur = self;
        let mut cur_lo = lo;
        while let Self::Parent {
            cv: _,
            left_chunks,
            left,
            right,
        } = cur
        {
            if chunk_index < cur_lo + *left_chunks {
                path.push(*right.cv());
                cur = left;
            } else {
                path.push(*left.cv());
                cur_lo += *left_chunks;
                cur = right;
            }
        }
        path.reverse();
        path
    }
}

/// Encode bytes into a 4 KiB [`SpecBaoStream`] (bit-identical with
/// `noble-iroh-store::bao_stream_verify::encode_bao_stream`).
pub fn encode_spec_bao_stream(data: &[u8]) -> Result<SpecBaoStream, SpecHotSwapError> {
    let total_len = data.len() as u64;
    if total_len > MAX_SPEC_BAO_STREAM_BYTES {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::BaoCapacityExceeded,
            format!("stream length {total_len} exceeds MAX_SPEC_BAO_STREAM_BYTES"),
        ));
    }
    let chunk_count = chunk_count_for_len(total_len);
    let mut leaf_cvs = Vec::with_capacity(chunk_count as usize);
    if data.is_empty() {
        leaf_cvs.push(spec_bao_leaf_cv(0, &[])?);
    } else {
        for (idx, chunk) in data.chunks(SPEC_BAO_CHUNK_GROUP_BYTES).enumerate() {
            leaf_cvs.push(spec_bao_leaf_cv(idx as u64, chunk)?);
        }
    }
    let tree = MiniBaoNode::build(&leaf_cvs, 0, chunk_count);
    let root_hash = spec_bao_finalize_root(total_len, tree.cv());

    let mut packets = Vec::with_capacity(chunk_count as usize);
    if data.is_empty() {
        packets.push(SpecBaoChunkPacket {
            chunk_index: 0,
            data: Vec::new(),
            auth_path: tree.auth_path_for_chunk(0, 0),
        });
    } else {
        for (idx, chunk) in data.chunks(SPEC_BAO_CHUNK_GROUP_BYTES).enumerate() {
            let chunk_index = idx as u64;
            packets.push(SpecBaoChunkPacket {
                chunk_index,
                data: chunk.to_vec(),
                auth_path: tree.auth_path_for_chunk(chunk_index, 0),
            });
        }
    }
    Ok(SpecBaoStream {
        root_hash,
        total_len,
        chunk_count,
        packets,
    })
}

/// Fail-closed incremental 4 KiB Bao stream verifier. Rejects any 1-bit chunk-0 tamper
/// immediately on packet #1 with `E_BAO_ROOT_MISMATCH` and `packets_processed == 1` BEFORE
/// buffering any remaining chunks.
pub fn verify_bao_stream_4k_incremental(
    expected_root: &[u8; 32],
    stream: &SpecBaoStream,
) -> Result<Vec<u8>, SpecHotSwapError> {
    let SpecBaoStream {
        root_hash: _wire_root,
        total_len,
        chunk_count: wire_chunk_count,
        packets,
    } = stream;

    if *total_len > MAX_SPEC_BAO_STREAM_BYTES {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::BaoCapacityExceeded,
            format!("stream length {total_len} exceeds MAX_SPEC_BAO_STREAM_BYTES"),
        ));
    }
    let expected_chunks = chunk_count_for_len(*total_len);
    if *wire_chunk_count != expected_chunks {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::BaoLengthMismatch,
            format!(
                "stream chunk_count {wire_chunk_count} != expected {expected_chunks} for total_len={total_len}"
            ),
        ));
    }

    // Lazy allocation: zero slot pre-allocation prior to chunk #0 passing verification!
    let mut verified_slots: BTreeMap<u64, Vec<u8>> = BTreeMap::new();
    let mut verified_count = 0u64;
    let mut packets_processed = 0usize;

    for packet in packets {
        packets_processed = packets_processed.saturating_add(1);
        let SpecBaoChunkPacket {
            chunk_index,
            data,
            auth_path,
        } = packet;
        if *chunk_index >= expected_chunks {
            return Err(SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoChunkOob,
                format!("chunk_index {chunk_index} out of bounds for {expected_chunks}"),
                packets_processed,
            ));
        }
        if verified_slots.contains_key(chunk_index) {
            return Err(SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoDuplicateChunk,
                format!("duplicate chunk_index {chunk_index}"),
                packets_processed,
            ));
        }
        let expected_len = spec_expected_chunk_len(*total_len, *chunk_index)?;
        if data.len() != expected_len {
            return Err(SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoLengthMismatch,
                format!("chunk {chunk_index} length {} != expected {expected_len}", data.len()),
                packets_processed,
            ));
        }
        let turns = spec_expected_path_turns(*chunk_index, expected_chunks);
        if auth_path.len() != turns.len() {
            return Err(SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoProofTruncated,
                format!(
                    "chunk {chunk_index} auth_path len {} != required depth {}",
                    auth_path.len(),
                    turns.len()
                ),
                packets_processed,
            ));
        }
        let mut cv = spec_bao_leaf_cv(*chunk_index, data).map_err(|err| {
            SpecHotSwapError::with_packets(err.kind, err.message, packets_processed)
        })?;
        for (sib, is_right) in auth_path.iter().zip(turns.iter()) {
            cv = if *is_right {
                spec_bao_parent_cv(sib, &cv)
            } else {
                spec_bao_parent_cv(&cv, sib)
            };
        }
        let computed_root = spec_bao_finalize_root(*total_len, &cv);
        if !ct_root_eq(&computed_root, expected_root) {
            return Err(SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoRootMismatch,
                format!("chunk {chunk_index} failed Bao root verification immediately"),
                packets_processed,
            ));
        }
        verified_slots.insert(*chunk_index, data.clone());
        verified_count = verified_count.saturating_add(1);
    }

    if verified_count != expected_chunks {
        return Err(SpecHotSwapError::with_packets(
            SpecHotSwapErrorKind::BaoProofTruncated,
            format!("incomplete Bao stream: verified {verified_count} of {expected_chunks} chunks"),
            packets_processed,
        ));
    }

    let total_len_usize = usize::try_from(*total_len).map_err(|_| {
        SpecHotSwapError::with_packets(
            SpecHotSwapErrorKind::BaoCapacityExceeded,
            "stream total_len exceeds usize::MAX",
            packets_processed,
        )
    })?;
    let mut out = Vec::with_capacity(total_len_usize);
    for expected_idx in 0..expected_chunks {
        let chunk = verified_slots.get(&expected_idx).ok_or_else(|| {
            SpecHotSwapError::with_packets(
                SpecHotSwapErrorKind::BaoProofTruncated,
                format!("missing chunk {expected_idx} during Bao reassembly"),
                packets_processed,
            )
        })?;
        out.extend_from_slice(chunk);
    }
    if (out.len() as u64) != *total_len {
        return Err(SpecHotSwapError::with_packets(
            SpecHotSwapErrorKind::BaoLengthMismatch,
            format!("reassembled len {} != total_len {total_len}", out.len()),
            packets_processed,
        ));
    }
    Ok(out)
}

/// Read-only view exposed inside [`SpecHandle::execute`] after checking Verus `wx_can_execute`.
#[derive(Clone, Copy, Debug)]
pub struct ActiveSpecExecView<'a> {
    pub spec_id: FrozenSpecId,
    pub logical_generation: u64,
    pub wx_epoch: u64,
    pub code_bytes: &'a [u8],
    pub exec_text_blake3: &'a [u8; 32],
    pub artifact_blake3: &'a [u8; 32],
    pub wx_slot: WxPageSlot,
    pub sealed_region: SealedExecRegion,
}

/// Receipt emitted after an atomic `SpecHandle` W^X hot-swap (`gen -> gen + 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecHotSwapReceipt {
    pub spec_id: FrozenSpecId,
    pub old_generation: u64,
    pub new_generation: u64,
    pub wx_epoch: u64,
    pub old_artifact_blake3: [u8; 32],
    pub new_artifact_blake3: [u8; 32],
    pub new_exec_text_blake3: [u8; 32],
    pub bao_root: [u8; 32],
    pub replayed_symbol_count: usize,
    pub revoked_old_slot: WxPageSlot,
    pub active_new_slot: WxPageSlot,
}

/// Receipt emitted after an atomic `SpecHandle` rollback with strictly monotonic logical
/// generation (`from_generation -> new_generation = from_generation + 1`, NEVER backwards).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecRollbackReceipt {
    pub spec_id: FrozenSpecId,
    pub from_generation: u64,
    pub restored_from_generation: u64,
    pub new_generation: u64,
    pub wx_epoch: u64,
    pub restored_artifact_blake3: [u8; 32],
    pub revoked_slot: WxPageSlot,
    pub active_restored_slot: WxPageSlot,
}

#[derive(Clone, Debug)]
struct ActiveSpecGeneration {
    logical_generation: u64,
    wx_epoch: u64,
    wx_slot: WxPageSlot,
    sealed_region: SealedExecRegion,
    binding: VerifiedNpkgV3EmbedBinding,
    max_symbol_stack_bound: u32,
    callee_contract: RefinementCalleeContract,
    npkg_bytes: Vec<u8>,
    exec_code: Vec<u8>,
}

#[derive(Clone, Debug)]
struct RollbackGenerationRecord {
    logical_generation: u64,
    npkg_bytes: Vec<u8>,
    expected_artifact_blake3: [u8; 32],
    max_symbol_stack_bound: u32,
    callee_contract: RefinementCalleeContract,
}

fn extract_max_symbol_stack_bound(view: &NpkgV3SpecVerifiedView<'_>) -> u32 {
    let mut max_stack = 0u32;
    for entry in view.structure().proof_entries() {
        if entry.stack_bound_bytes() > max_stack {
            max_stack = entry.stack_bound_bytes();
        }
    }
    max_stack
}

/// Stage and seal an ADMITTED package's `exec_text` into `mem` (`RwNx -> RxClean`) using its
/// linear [`SealPermit`] and verify the sealed digest matches `expected_image_blake3` and the
/// permit's committed digest, immediately revoking on any mismatch.
/// It takes [`NpkgV3Admitted`] AND [`SealPermit`], so only code that passed statement binding,
/// code binding and authentication can be mapped RX here (xtask gate 17 keeps this signature).
fn seal_verified_code_rx<M: RevocableExecMemoryPort>(
    mem: &mut M,
    admitted: &NpkgV3Admitted<'_>,
    expected_image_blake3: &[u8; 32],
    permit: &SealPermit,
) -> Result<SealedExecRegion, SpecHotSwapError> {
    // Only this host architecture's code becomes executable (audit F5).
    let exec_code = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
    if !permit.is_admitted()
        || !permit.matches_staged_bytes(&exec_code)
        || !ct_root_eq(permit.exec_image_blake3(), expected_image_blake3)
    {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::NotExecutable,
            "SealPermit provenance, length, or BLAKE3 disagrees with admitted native exec image",
        ));
    }
    let region = mem
        .alloc_rw_pages(exec_code.len())
        .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
    mem.write_code(region, 0, &exec_code)
        .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
    let sealed = mem
        .seal_rx_and_flush(region)
        .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
    if noble_verified_cores::embed_core::check_icache_witness_matches_seal(
        true,
        ct_root_eq(&sealed.code_blake3(), expected_image_blake3)
            && ct_root_eq(&sealed.code_blake3(), permit.exec_image_blake3()),
        permit.exec_len() as u64,
        sealed.byte_len() as u64,
    )
    .is_err()
        || noble_verified_cores::embed_core::check_embed_wx_hotswap_transition(
            permit.is_admitted(),
            ct_root_eq(&sealed.code_blake3(), expected_image_blake3),
            true,
            true,
            0,
            1,
            false,
        )
        .is_err()
    {
        let _cleanup = mem.revoke_rx_region(sealed);
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::NotExecutable,
            "sealed RX region BLAKE3 diverged from the verified native exec image / SealPermit (region revoked)",
        ));
    }
    Ok(sealed)
}

/// The admitted package's native-architecture exec image (audit F5) and its BLAKE3. When the
/// package holds only this architecture's code the image is `exec_text` itself.
fn native_exec_image_and_digest(
    admitted: &NpkgV3Admitted<'_>,
) -> Result<(Vec<u8>, [u8; 32]), SpecHotSwapError> {
    let image = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?
        .into_owned();
    let image_blake3 = *blake3::hash(&image).as_bytes();
    Ok((image, image_blake3))
}

/// Atomically commit `wx_commit_hotswap` and guarantee ZERO leaked RX regions:
/// - If `wx_commit_hotswap` fails AFTER `staged_region` was sealed, immediately calls
///   `mem.revoke_rx_region(staged_region)` before returning `Err`.
/// - On successful commit, immediately calls `mem.revoke_rx_region(old_active_region)` so at most
///   ONE active `RxClean` region exists per `SpecHandle` at any point in time.
fn commit_wx_and_revoke_old<M: RevocableExecMemoryPort>(
    mem: &mut M,
    old_active_slot: WxPageSlot,
    old_active_region: SealedExecRegion,
    staged_flushed_slot: WxPageSlot,
    staged_region: SealedExecRegion,
) -> Result<(WxPageSlot, WxPageSlot), SpecHotSwapError> {
    let (active_new_slot, revoked_old_slot) =
        match wx_commit_hotswap(old_active_slot, staged_flushed_slot) {
            Ok(pair) => pair,
            Err(wx_err) => {
                if let Err(rev_err) = mem.revoke_rx_region(staged_region) {
                    return Err(SpecHotSwapError::new(
                        SpecHotSwapErrorKind::ExecMemRevokeFailed,
                        format!(
                            "wx_commit_hotswap failed ({wx_err:?}) AND failed to revoke staged RX region: {rev_err}"
                        ),
                    ));
                }
                return Err(SpecHotSwapError::new(
                    SpecHotSwapErrorKind::WxCore(wx_err),
                    format!("{wx_err:?}"),
                ));
            }
        };

    if let Err(rev_err) = mem.revoke_rx_region(old_active_region) {
        let _cleanup_staged = mem.revoke_rx_region(staged_region);
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::ExecMemRevokeFailed,
            format!(
                "failed to revoke replaced active RX region {}: {rev_err}",
                old_active_region.region_id().raw()
            ),
        ));
    }

    Ok((active_new_slot, revoked_old_slot))
}

fn required_pages_4k(code_len: usize) -> Result<u64, SpecHotSwapError> {
    if code_len == 0 {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::EmptyCode,
            "executable code image must be non-empty",
        ));
    }
    if code_len > MAX_BAREMETAL_CODE_BYTES {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::CodeTooLarge,
            format!("code image length {code_len} exceeds MAX_BAREMETAL_CODE_BYTES"),
        ));
    }
    let len_u64 = code_len as u64;
    let pages = len_u64
        .saturating_sub(1u64)
        .checked_div(WX_PAGE_SIZE_4K)
        .and_then(|q| q.checked_add(1u64))
        .ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::VaddrOverflow,
                "4 KiB page count overflow",
            )
        })?;
    if pages > WX_MAX_PAGES {
        return Err(SpecHotSwapError::new(
            SpecHotSwapErrorKind::VaddrOverflow,
            "4 KiB page count exceeds WX_MAX_PAGES",
        ));
    }
    Ok(pages)
}

fn ranges_overlap(a_start: u64, a_pages: u64, b_start: u64, b_pages: u64) -> Option<bool> {
    let a_bytes = a_pages.checked_mul(WX_PAGE_SIZE_4K)?;
    let b_bytes = b_pages.checked_mul(WX_PAGE_SIZE_4K)?;
    let a_end = a_start.checked_add(a_bytes)?;
    let b_end = b_start.checked_add(b_bytes)?;
    Some(a_start < b_end && b_start < a_end)
}

/// Generation-preserving live W^X handle pinned immutably to a [`FrozenSpecId`].
///
/// Applications call [`SpecHandle::execute`] without knowing which superoptimized implementation
/// is currently active. Verified upgrades stream in over 4 KiB Bao chunks, pass a SINGLE live
/// `#![no_std]` `NoStdLeanKernel` CIC replay against consumer `expected_statements`, pass
/// non-widening stack/fuel/subtype checks against the incumbent, and atomically swap hardware
/// W^X slots while revoking replaced RX regions via [`RevocableExecMemoryPort`].
#[derive(Clone, Debug)]
pub struct SpecHandle {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    active: ActiveSpecGeneration,
    rollback_stack: Vec<RollbackGenerationRecord>,
    revoked_slots: Vec<WxPageSlot>,
    next_vaddr: u64,
    rejected_upgrades: u64,
    cic_replay_count: u64,
}

impl SpecHandle {
    /// Bind a new [`SpecHandle`] to a frozen `(spec_id, contract_id, abi_id)` using an initial
    /// `.npkg` v3 baseline artifact and initial [`RefinementCalleeContract`] at `logical_generation = 1`.
    pub fn bind_initial<M: RevocableExecMemoryPort>(
        mem: &mut M,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        initial_npkg_v3: &[u8],
        callee_contract: RefinementCalleeContract,
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
    ) -> Result<Self, SpecHotSwapError> {
        // Single `#![no_std]` NoStdLeanKernel CIC replay with consumer statements AND code
        // bindings plus authentication; only an admitted package gets past this line.
        let (binding, admitted) = verify_npkg_v3_embed_admitted(initial_npkg_v3, auth, policy)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
        let view = admitted.view();
        Self::check_identity_pins(&binding, spec_id, &contract_id, &abi_id)?;

        let max_symbol_stack_bound = extract_max_symbol_stack_bound(view);
        if callee_contract.max_stack_bytes < max_symbol_stack_bound as u64 {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::StackBelowProven,
                format!(
                    "initial callee_contract.max_stack_bytes ({}) < proven symbol stack bound ({max_symbol_stack_bound})",
                    callee_contract.max_stack_bytes
                ),
            ));
        }

        let (exec_code, exec_image_blake3) = native_exec_image_and_digest(&admitted)?;
        let permit = admitted
            .mint_seal_permit()
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
        let num_pages = required_pages_4k(exec_code.len())?;

        // Stage & verify Verus W^X slot (RwNx -> anti-TOCTOU image check -> RxClean -> TLB
        // flush). The seal takes the linear SealPermit minted from NpkgV3Admitted (audit F4).
        let base_vaddr = DEFAULT_SPEC_WX_BASE_VADDR;
        let staged_slot = wx_begin_stage(base_vaddr, num_pages, exec_code.len() as u64, 1)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;
        let rx_slot = wx_seal_rx_with_permit(staged_slot, &permit, &exec_code)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;

        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::VaddrOverflow,
                "W^X mapped byte size overflow",
            )
        })?;
        // Leave one 4 KiB unmapped P=0 guard page between allocations
        let next_vaddr = base_vaddr
            .checked_add(mapped_bytes)
            .and_then(|v| v.checked_add(WX_PAGE_SIZE_4K))
            .ok_or_else(|| {
                SpecHotSwapError::new(
                    SpecHotSwapErrorKind::VaddrOverflow,
                    "W^X next_vaddr overflow",
                )
            })?;

        // Seal RX & flush I-cache through RevocableExecMemoryPort BEFORE marking TLB flushed
        // (the witnessed transition needs the seal's IcacheFlushWitness).
        let sealed_region = seal_verified_code_rx(mem, &admitted, &exec_image_blake3, &permit)?;
        let flushed_slot = match wx_mark_tlb_flushed_with_witness(
            rx_slot,
            sealed_region.icache_flush_witness(),
            &exec_image_blake3,
        ) {
            Ok(slot) => slot,
            Err(e) => {
                let _ = mem.revoke_rx_region(sealed_region);
                return Err(SpecHotSwapError::new(
                    SpecHotSwapErrorKind::WxCore(e),
                    format!("{e:?}"),
                ));
            }
        };
        if let Err(e) = wx_can_execute(flushed_slot) {
            let _ = mem.revoke_rx_region(sealed_region);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::WxCore(e),
                format!("{e:?}"),
            ));
        }

        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
            active: ActiveSpecGeneration {
                logical_generation: 1,
                wx_epoch: 1,
                wx_slot: flushed_slot,
                sealed_region,
                binding,
                max_symbol_stack_bound,
                callee_contract,
                npkg_bytes: initial_npkg_v3.to_vec(),
                exec_code,
            },
            rollback_stack: Vec::new(),
            revoked_slots: Vec::new(),
            next_vaddr,
            rejected_upgrades: 0,
            cic_replay_count: 1,
        })
    }

    fn check_identity_pins(
        binding: &VerifiedNpkgV3EmbedBinding,
        expected_spec_id: FrozenSpecId,
        expected_contract_id: &[u8; 32],
        expected_abi_id: &[u8; 32],
    ) -> Result<(), SpecHotSwapError> {
        if !ct_root_eq(binding.spec_id(), expected_spec_id.as_bytes()) {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::SpecIdMismatch,
                format!(
                    "candidate spec_id {} != pinned SpecHandle spec_id {}",
                    encode_hex(binding.spec_id()),
                    expected_spec_id.to_hex()
                ),
            ));
        }
        if !ct_root_eq(binding.contract_id(), expected_contract_id) {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::ContractIdMismatch,
                "candidate contract_id disagrees with pinned SpecHandle contract_id",
            ));
        }
        if !ct_root_eq(binding.abi_id(), expected_abi_id) {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::AbiIdMismatch,
                "candidate abi_id disagrees with pinned SpecHandle abi_id",
            ));
        }
        Ok(())
    }

    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn generation(&self) -> u64 {
        self.active.logical_generation
    }

    pub const fn wx_epoch(&self) -> u64 {
        self.active.wx_epoch
    }

    pub const fn active_wx_slot(&self) -> WxPageSlot {
        self.active.wx_slot
    }

    pub const fn active_binding(&self) -> &VerifiedNpkgV3EmbedBinding {
        &self.active.binding
    }

    pub fn revoked_slots(&self) -> &[WxPageSlot] {
        &self.revoked_slots
    }

    pub fn rollback_depth(&self) -> usize {
        self.rollback_stack.len()
    }

    pub const fn rejected_upgrades(&self) -> u64 {
        self.rejected_upgrades
    }

    pub const fn cic_replay_count(&self) -> u64 {
        self.cic_replay_count
    }

    pub fn active_callee_contract(&self) -> &RefinementCalleeContract {
        &self.active.callee_contract
    }

    pub const fn active_max_symbol_stack_bound(&self) -> u32 {
        self.active.max_symbol_stack_bound
    }

    /// Execute against the currently active verified RX generation.
    ///
    /// Enforces Verus-verified `wx_can_execute(&self.active.wx_slot)` and `admitted() == true`
    /// on every invocation.
    pub fn execute<F, R>(&self, invoke: F) -> Result<R, SpecHotSwapError>
    where
        F: FnOnce(&ActiveSpecExecView<'_>) -> R,
    {
        wx_can_execute(self.active.wx_slot).map_err(|e| {
            SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}"))
        })?;
        if !self.active.binding.admitted() || !self.active.binding.spec_verified() {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::NotExecutable,
                "active SpecHandle binding is not spec_verified/admitted",
            ));
        }
        let view = ActiveSpecExecView {
            spec_id: self.spec_id,
            logical_generation: self.active.logical_generation,
            wx_epoch: self.active.wx_epoch,
            code_bytes: &self.active.exec_code,
            exec_text_blake3: self.active.binding.exec_text_blake3(),
            artifact_blake3: self.active.binding.artifact_blake3(),
            wx_slot: self.active.wx_slot,
            sealed_region: self.active.sealed_region,
        };
        Ok(invoke(&view))
    }

    fn allocate_disjoint_vaddr(&self, num_pages: u64) -> Result<(u64, u64), SpecHotSwapError> {
        let base_vaddr = self.next_vaddr;
        for rev in &self.revoked_slots {
            let overlaps =
                ranges_overlap(base_vaddr, num_pages, rev.base_vaddr(), rev.num_pages())
                    .ok_or_else(|| {
                        SpecHotSwapError::new(
                            SpecHotSwapErrorKind::VaddrOverflow,
                            "W^X overlap range arithmetic overflow",
                        )
                    })?;
            if overlaps {
                return Err(SpecHotSwapError::new(
                    SpecHotSwapErrorKind::RevokedRangeReuse,
                    "refusing to reuse a revoked W^X guard-page virtual address range",
                ));
            }
        }
        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::VaddrOverflow,
                "W^X mapped byte size overflow",
            )
        })?;
        let next_vaddr = base_vaddr
            .checked_add(mapped_bytes)
            .and_then(|v| v.checked_add(WX_PAGE_SIZE_4K))
            .ok_or_else(|| {
                SpecHotSwapError::new(
                    SpecHotSwapErrorKind::VaddrOverflow,
                    "W^X next_vaddr overflow",
                )
            })?;
        Ok((base_vaddr, next_vaddr))
    }

    /// Receive an untrusted `.npkg` v3 upgrade over a 4 KiB Bao stream, verify chunks
    /// incrementally, run a SINGLE `#![no_std]` `NoStdLeanKernel` CIC replay against consumer
    /// `expected_statements`, enforce non-widening stack/fuel/subtype checks against the
    /// incumbent, seal the new RX region, atomically W^X hot-swap `gen -> gen + 1`, and
    /// immediately revoke the replaced RX region via [`RevocableExecMemoryPort`].
    ///
    /// Any failure leaves `self.active`, `self.generation()`, `self.active_wx_slot()`, and
    /// `mem.active_rx_region_count() == 1` 100% intact with zero leaked RX pages!
    pub fn hotswap_from_bao_stream<M: RevocableExecMemoryPort>(
        &mut self,
        mem: &mut M,
        expected_bao_root: &[u8; 32],
        stream: &SpecBaoStream,
        candidate_contract: RefinementCalleeContract,
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
    ) -> Result<SpecHotSwapReceipt, SpecHotSwapError> {
        // 1. Fail-closed 4 KiB Bao stream verification (rejects chunk-0 tamper on packet #1!)
        let npkg_bytes = match verify_bao_stream_4k_incremental(expected_bao_root, stream) {
            Ok(bytes) => bytes,
            Err(err) => {
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(err);
            }
        };

        // 2. Consumer-owned statements AND code bindings are required by the
        //    `NpkgV3AdmissionPolicy` type; authentication is checked first inside admission,
        //    before any replay or allocation (audit C1/C2/H1).

        if self.revoked_slots.len() >= MAX_REVOKED_SLOT_HISTORY {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::RevokedHistoryFull,
                "revoked W^X slot history reached MAX_REVOKED_SLOT_HISTORY",
            ));
        }

        // 3. SINGLE unconditional `#![no_std]` NoStdLeanKernel CIC replay + dev-key firewall
        self.cic_replay_count = self.cic_replay_count.saturating_add(1);
        let (binding, admitted) =
            match verify_npkg_v3_embed_admitted(&npkg_bytes, auth, policy) {
                Ok(pair) => pair,
                Err(e) => {
                    self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                    return Err(SpecHotSwapError::new(
                        SpecHotSwapErrorKind::EmbedVerify(e.code),
                        e.message,
                    ));
                }
            };
        let view = admitted.view();

        if let Err(err) = Self::check_identity_pins(
            &binding,
            self.spec_id,
            &self.contract_id,
            &self.abi_id,
        ) {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(err);
        }

        // 4. Enforce non-widening stack / fuel / subtype variance against incumbent BEFORE sealing RX!
        let candidate_max_symbol_stack = extract_max_symbol_stack_bound(view);
        if candidate_contract.max_stack_bytes < candidate_max_symbol_stack as u64 {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::StackBelowProven,
                format!(
                    "candidate callee_contract.max_stack_bytes ({}) < proven symbol stack bound ({candidate_max_symbol_stack})",
                    candidate_contract.max_stack_bytes
                ),
            ));
        }
        if candidate_max_symbol_stack > self.active.max_symbol_stack_bound
            || candidate_contract.max_stack_bytes > self.active.callee_contract.max_stack_bytes
        {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::StackWidened,
                format!(
                    "non-widening stack bound violated: candidate (sym={}, contract={}) > incumbent (sym={}, contract={})",
                    candidate_max_symbol_stack,
                    candidate_contract.max_stack_bytes,
                    self.active.max_symbol_stack_bound,
                    self.active.callee_contract.max_stack_bytes
                ),
            ));
        }
        if candidate_contract.max_insn_bound > self.active.callee_contract.max_insn_bound {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::FuelWidened,
                format!(
                    "non-widening fuel bound violated: candidate max_insn_bound ({}) > incumbent ({})",
                    candidate_contract.max_insn_bound,
                    self.active.callee_contract.max_insn_bound
                ),
            ));
        }
        if let Err(sub_err) =
            check_refinement_subtyping_variance(&self.active.callee_contract, &candidate_contract)
        {
            self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::SubtypeVarianceViolation,
                format!("non-widening subtype variance check failed: {sub_err}"),
            ));
        }

        let (exec_code, exec_image_blake3) = match native_exec_image_and_digest(&admitted) {
            Ok(image) => image,
            Err(err) => {
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(err);
            }
        };
        let num_pages = match required_pages_4k(exec_code.len()) {
            Ok(p) => p,
            Err(err) => {
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(err);
            }
        };

        let new_generation = self.active.logical_generation.checked_add(1).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::GenerationOverflow,
                "logical generation overflow",
            )
        })?;
        let new_wx_epoch = self.active.wx_epoch.checked_add(1).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::GenerationOverflow,
                "W^X epoch overflow",
            )
        })?;

        let (base_vaddr, next_vaddr) = self.allocate_disjoint_vaddr(num_pages)?;

        // 5. Verus W^X transition: RwNx -> anti-TOCTOU hash -> RxClean -> TLB flush
        let permit = admitted
            .mint_seal_permit()
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
        let staged_slot = wx_begin_stage(base_vaddr, num_pages, exec_code.len() as u64, new_wx_epoch)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;
        let rx_slot = wx_seal_rx_with_permit(staged_slot, &permit, &exec_code)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;

        // 6. Seal RX & execute I-cache coherency barrier through RevocableExecMemoryPort
        //    BEFORE marking TLB flushed (the witnessed transition needs the seal's witness).
        let sealed_region = match seal_verified_code_rx(mem, &admitted, &exec_image_blake3, &permit) {
            Ok(region) => region,
            Err(err) => {
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(err);
            }
        };
        let flushed_slot = match wx_mark_tlb_flushed_with_witness(
            rx_slot,
            sealed_region.icache_flush_witness(),
            &exec_image_blake3,
        ) {
            Ok(slot) => slot,
            Err(e) => {
                let _ = mem.revoke_rx_region(sealed_region);
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(SpecHotSwapError::new(
                    SpecHotSwapErrorKind::WxCore(e),
                    format!("{e:?}"),
                ));
            }
        };

        // 7. Atomic Verus W^X commit + immediate RX revocation of replaced (or failed-commit) region!
        let (active_new_slot, revoked_old_slot) = match commit_wx_and_revoke_old(
            mem,
            self.active.wx_slot,
            self.active.sealed_region,
            flushed_slot,
            sealed_region,
        ) {
            Ok(pair) => pair,
            Err(err) => {
                self.rejected_upgrades = self.rejected_upgrades.saturating_add(1);
                return Err(err);
            }
        };

        let old_generation = self.active.logical_generation;
        let old_artifact_blake3 = *self.active.binding.artifact_blake3();
        let new_artifact_blake3 = *binding.artifact_blake3();
        let new_exec_text_blake3 = *binding.exec_text_blake3();
        let replayed_symbol_count = binding.replayed_symbol_count();

        if self.rollback_stack.len() >= MAX_SPEC_HANDLE_ROLLBACK_DEPTH {
            self.rollback_stack.remove(0);
        }
        self.rollback_stack.push(RollbackGenerationRecord {
            logical_generation: old_generation,
            npkg_bytes: self.active.npkg_bytes.clone(),
            expected_artifact_blake3: old_artifact_blake3,
            max_symbol_stack_bound: self.active.max_symbol_stack_bound,
            callee_contract: self.active.callee_contract.clone(),
        });
        self.revoked_slots.push(revoked_old_slot);
        self.next_vaddr = next_vaddr;
        self.active = ActiveSpecGeneration {
            logical_generation: new_generation,
            wx_epoch: new_wx_epoch,
            wx_slot: active_new_slot,
            sealed_region,
            binding,
            max_symbol_stack_bound: candidate_max_symbol_stack,
            callee_contract: candidate_contract,
            npkg_bytes,
            exec_code,
        };

        Ok(SpecHotSwapReceipt {
            spec_id: self.spec_id,
            old_generation,
            new_generation,
            wx_epoch: new_wx_epoch,
            old_artifact_blake3,
            new_artifact_blake3,
            new_exec_text_blake3,
            bao_root: *expected_bao_root,
            replayed_symbol_count,
            revoked_old_slot,
            active_new_slot,
        })
    }

    /// Atomically roll back to the previous verified artifact with strictly monotonic logical
    /// generation (`2 -> 3`, NEVER backwards `2 -> 1`), staging into a fresh disjoint W^X page
    /// slot via a SINGLE CIC replay and immediately revoking the replaced RX region!
    pub fn rollback<M: RevocableExecMemoryPort>(
        &mut self,
        mem: &mut M,
        auth: &NpkgV3Auth<'_>,
        policy: &NpkgV3AdmissionPolicy<'_>,
    ) -> Result<SpecRollbackReceipt, SpecHotSwapError> {
        let prior = self.rollback_stack.last().ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::NoRollbackHistory,
                "cannot rollback SpecHandle: rollback history is empty",
            )
        })?;
        if self.revoked_slots.len() >= MAX_REVOKED_SLOT_HISTORY {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::RevokedHistoryFull,
                "revoked W^X slot history reached MAX_REVOKED_SLOT_HISTORY",
            ));
        }

        // SINGLE CIC replay for rollback verification (zero duplicate replay!)
        self.cic_replay_count = self.cic_replay_count.saturating_add(1);
        let (binding, admitted) =
            verify_npkg_v3_embed_admitted(&prior.npkg_bytes, auth, policy).map_err(|e| {
                SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message)
            })?;
        Self::check_identity_pins(&binding, self.spec_id, &self.contract_id, &self.abi_id)?;
        if !ct_root_eq(binding.artifact_blake3(), &prior.expected_artifact_blake3) {
            return Err(SpecHotSwapError::new(
                SpecHotSwapErrorKind::NotExecutable,
                "rollback snapshot artifact_blake3 mismatch",
            ));
        }

        let (exec_code, exec_image_blake3) = native_exec_image_and_digest(&admitted)?;
        let num_pages = required_pages_4k(exec_code.len())?;
        // Strictly monotonic logical generation on rollback (`2 -> 3`, NEVER backwards!)
        let new_generation = self.active.logical_generation.checked_add(1).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::GenerationOverflow,
                "logical generation overflow during rollback",
            )
        })?;
        let new_wx_epoch = self.active.wx_epoch.checked_add(1).ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::GenerationOverflow,
                "W^X epoch overflow during rollback",
            )
        })?;
        let (base_vaddr, next_vaddr) = self.allocate_disjoint_vaddr(num_pages)?;

        let permit = admitted
            .mint_seal_permit()
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::EmbedVerify(e.code), e.message))?;
        let staged_slot = wx_begin_stage(base_vaddr, num_pages, exec_code.len() as u64, new_wx_epoch)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;
        let rx_slot = wx_seal_rx_with_permit(staged_slot, &permit, &exec_code)
            .map_err(|e| SpecHotSwapError::new(SpecHotSwapErrorKind::WxCore(e), format!("{e:?}")))?;

        let sealed_region = seal_verified_code_rx(mem, &admitted, &exec_image_blake3, &permit)?;
        let flushed_slot = match wx_mark_tlb_flushed_with_witness(
            rx_slot,
            sealed_region.icache_flush_witness(),
            &exec_image_blake3,
        ) {
            Ok(slot) => slot,
            Err(e) => {
                let _ = mem.revoke_rx_region(sealed_region);
                return Err(SpecHotSwapError::new(
                    SpecHotSwapErrorKind::WxCore(e),
                    format!("{e:?}"),
                ));
            }
        };

        // Atomic Verus W^X commit + immediate RX revocation of replaced (or failed-commit) region!
        let (active_restored_slot, revoked_slot) = commit_wx_and_revoke_old(
            mem,
            self.active.wx_slot,
            self.active.sealed_region,
            flushed_slot,
            sealed_region,
        )?;

        let popped = self.rollback_stack.pop().ok_or_else(|| {
            SpecHotSwapError::new(
                SpecHotSwapErrorKind::NoRollbackHistory,
                "rollback stack unexpectedly empty",
            )
        })?;
        let from_generation = self.active.logical_generation;
        let restored_from_generation = popped.logical_generation;
        let restored_artifact_blake3 = *binding.artifact_blake3();

        self.revoked_slots.push(revoked_slot);
        self.next_vaddr = next_vaddr;
        self.active = ActiveSpecGeneration {
            logical_generation: new_generation,
            wx_epoch: new_wx_epoch,
            wx_slot: active_restored_slot,
            sealed_region,
            binding,
            max_symbol_stack_bound: popped.max_symbol_stack_bound,
            callee_contract: popped.callee_contract,
            npkg_bytes: popped.npkg_bytes,
            exec_code,
        };

        Ok(SpecRollbackReceipt {
            spec_id: self.spec_id,
            from_generation,
            restored_from_generation,
            new_generation,
            wx_epoch: new_wx_epoch,
            restored_artifact_blake3,
            revoked_slot,
            active_restored_slot,
        })
    }
}

