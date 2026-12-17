#![forbid(unsafe_code)]
//! Pure `#![no_std] + alloc`, zero-POSIX `O(artifacts)` `ArtifactBaseTable` Hexagonal Port
//! and framed RPC state machine for `NSTO` v1 store-linked admission & atomic hot-swap.
//!
//! Delegates 100% of `NSTO` v1 header, layout, zero-padding, entry-table, unique-`contract_id`,
//! 8-byte W^X trampoline, bounded (`<= 15 B`) trap/NOP gap, BLAKE3 pin, W^X base-table
//! disjointness, slot address resolution, monotone hot-swap subsumption (`c_new ⊑ c_old`),
//! and canonical `table_blake3` computation directly to Verus-backed
//! `noble_verify_core::store_linked`.
//!
//! Compiles offline for bare-metal targets (`x86_64-unknown-none`, `aarch64-unknown-none`)
//! with ZERO `std`, ZERO `libc`, ZERO filesystem, and ZERO socket dependencies.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_pcc_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_mark_tlb_flushed,
    wx_seal_rx_after_verify, WxHotswapError, WxPageSlot, WX_MAX_PAGES, WX_PAGE_SIZE_4K,
};
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::store_linked::{
    check_hotswap_deps_survive, compute_nsto_artifact_blake3 as core_compute_artifact_blake3,
    compute_nsto_code_blake3 as core_compute_code_blake3, parse_and_verify_nsto,
    parse_and_verify_nsto_with_pins, validate_nsto_dep_graph_acyclic, ArtifactBaseTableCore,
    BaseTableSlot, NstoArtifact, NstoDepCoreError, NstoError, NstoErrorKind,
    NstoIsa as CoreNstoIsa, NSTO_CODE_DIGEST_DOMAIN as CORE_CODE_DIGEST_DOMAIN,
    NSTO_MAX_FILE_BYTES as CORE_MAX_FILE_BYTES,
    NSTO_TABLE_DIGEST_DOMAIN as CORE_TABLE_DIGEST_DOMAIN,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    check_refinement_subtyping_variance, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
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
pub const NSTO_MAX_FILE_BYTES: usize = CORE_MAX_FILE_BYTES as usize;

pub const NSTO_ISA_WIRE_X86_64_BASELINE: u32 = CoreNstoIsa::X86_64Baseline.wire_id();
pub const NSTO_ISA_WIRE_AARCH64_NEON: u32 = CoreNstoIsa::Aarch64Neon.wire_id();

pub const NSTO_CODE_DIGEST_DOMAIN: &[u8] = CORE_CODE_DIGEST_DOMAIN;
pub const NSTO_BASE_TABLE_DIGEST_DOMAIN: &[u8] = CORE_TABLE_DIGEST_DOMAIN;
pub const STORE_LINKED_RPC_SCHEMA: &str = "noble-execd-store-linked/v1";
pub const STORE_LINKED_AUTHENTICATED_STATUS: &str = "authenticated_store_linked_code";
pub const EXECD_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE: &str =
    "caller_admitted_under_tighter_callee";
pub const MAX_EXECD_REVOKED_WX_HISTORY: usize = 256;

/// Disjoint 4 KiB-aligned synthetic probe addresses used exclusively for pre-mapping
/// Verus hot-swap subsumption validation (`0x0400_0000` == `64 MiB` max artifact size).
const PROBE_OLD_BASE_ADDR: u64 = 0x1000_0000;
const PROBE_NEW_BASE_ADDR: u64 = 0x2000_0000;

const _: () = assert!(NSTO_MAX_FILE_BYTES == 64 * 1024 * 1024);
const _: () = assert!(PROBE_OLD_BASE_ADDR.is_multiple_of(NSTO_PAGE_SIZE));
const _: () = assert!(PROBE_NEW_BASE_ADDR.is_multiple_of(NSTO_PAGE_SIZE));
const _: () = assert!(PROBE_OLD_BASE_ADDR + (NSTO_MAX_FILE_BYTES as u64) < PROBE_NEW_BASE_ADDR);

/// Closed ISA enum for `NSTO` v1 artifacts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum NstoIsa {
    X86_64Baseline,
    Aarch64Neon,
}

impl NstoIsa {
    pub fn from_wire_id(wire_id: u32) -> Result<Self, Failure> {
        match CoreNstoIsa::from_wire_id(wire_id) {
            Some(core_isa) => Ok(Self::from_core(core_isa)),
            None => Err(Failure::new(
                NstoErrorKind::UnsupportedIsa.code(),
                format!("unsupported NSTO isa_wire_id `{wire_id}` (expected 3 or 4)"),
            )),
        }
    }

    pub const fn from_core(core_isa: CoreNstoIsa) -> Self {
        match core_isa {
            CoreNstoIsa::X86_64Baseline => Self::X86_64Baseline,
            CoreNstoIsa::Aarch64Neon => Self::Aarch64Neon,
        }
    }

    pub const fn to_core(self) -> CoreNstoIsa {
        match self {
            Self::X86_64Baseline => CoreNstoIsa::X86_64Baseline,
            Self::Aarch64Neon => CoreNstoIsa::Aarch64Neon,
        }
    }

    pub const fn wire_id(self) -> u32 {
        self.to_core().wire_id()
    }

    pub const fn label(self) -> &'static str {
        self.to_core().label()
    }
}

/// Closed typed enum for port-level `NSTO` admission, arena, W^X, subtyping, and dependency-graph error codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreLinkedPortError {
    BadArenaSize,
    ArenaOverflow,
    ArenaExhausted,
    InvalidHex,
    BadTableCapacity,
    DepNotAdmitted,
    DepGraphCycle,
    HotswapOldPinMismatch,
    HotswapDuplicateArtifact,
    WxTransitionFailed,
    WxTlbNotFlushed,
    WxBytesHashMismatch,
    WxSlotRevoked,
    WxRevokedRangeReuse,
    WxRevokedHistoryFull,
    WxCrashRollback,
    WxTailPaddingTampered,
    SubtypeVarianceViolation,
    SubtypeAbiIncompatible,
    RefinementContractMissing,
    CalleeContractOverwriteForbidden,
}

impl StoreLinkedPortError {
    pub const fn code(self) -> &'static str {
        match self {
            Self::BadArenaSize => "E_NSTO_BAD_ARENA_SIZE",
            Self::ArenaOverflow => "E_NSTO_ARENA_OVERFLOW",
            Self::ArenaExhausted => "E_NSTO_ARENA_EXHAUSTED",
            Self::InvalidHex => "E_NSTO_INVALID_HEX",
            Self::BadTableCapacity => "E_NSTO_BAD_TABLE_CAPACITY",
            Self::DepNotAdmitted => "E_NSTO_DEP_NOT_ADMITTED",
            Self::DepGraphCycle => "E_NSTO_DEP_GRAPH_CYCLE",
            Self::HotswapOldPinMismatch => "E_NSTO_HOTSWAP_OLD_PIN_MISMATCH",
            Self::HotswapDuplicateArtifact => "E_NSTO_HOTSWAP_DUPLICATE_ARTIFACT",
            Self::WxTransitionFailed => "E_EXECD_WX_TRANSITION_FAILED",
            Self::WxTlbNotFlushed => "E_EXECD_WX_TLB_NOT_FLUSHED",
            Self::WxBytesHashMismatch => "E_EXECD_WX_BYTES_HASH_MISMATCH",
            Self::WxSlotRevoked => "E_EXECD_WX_SLOT_REVOKED",
            Self::WxRevokedRangeReuse => "E_EXECD_WX_REVOKED_RANGE_REUSE",
            Self::WxRevokedHistoryFull => "E_EXECD_WX_REVOKED_HISTORY_FULL",
            Self::WxCrashRollback => "E_EXECD_WX_CRASH_ROLLBACK",
            Self::WxTailPaddingTampered => "E_EXECD_WX_TAIL_PADDING_TAMPERED",
            Self::SubtypeVarianceViolation => E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            Self::SubtypeAbiIncompatible => "E_NSTO_SUBTYPE_ABI_INCOMPATIBLE",
            Self::RefinementContractMissing => "E_NSTO_REFINEMENT_CONTRACT_MISSING",
            Self::CalleeContractOverwriteForbidden => "E_NSTO_CALLEE_CONTRACT_OVERWRITE_FORBIDDEN",
        }
    }
}

fn map_wx_error(err: WxHotswapError, ctx: &str) -> Failure {
    let code = match err {
        WxHotswapError::TlbNotFlushed => StoreLinkedPortError::WxTlbNotFlushed.code(),
        WxHotswapError::BytesHashMismatch => StoreLinkedPortError::WxBytesHashMismatch.code(),
        WxHotswapError::SlotRevoked => StoreLinkedPortError::WxSlotRevoked.code(),
        WxHotswapError::SlotsNotDisjoint => NstoErrorKind::BaseRegionsOverlap.code(),
        WxHotswapError::NullBaseVaddr => NstoErrorKind::NullOrEmptyBaseRegion.code(),
        WxHotswapError::UnalignedBaseVaddr => NstoErrorKind::UnalignedBaseAddress.code(),
        WxHotswapError::ZeroPages
        | WxHotswapError::EmptyCode
        | WxHotswapError::RangeSizeOverflow
        | WxHotswapError::RangeEndOverflow
        | WxHotswapError::CodeExceedsPages
        | WxHotswapError::InvalidPermissionState
        | WxHotswapError::AdmissionNotVerified
        | WxHotswapError::GenerationOverflow
        | WxHotswapError::GenerationNotMonotone => StoreLinkedPortError::WxTransitionFailed.code(),
    };
    Failure::new(code, format!("{ctx}: {err:?}"))
}

/// Hexagonal port abstracting W^X page staging, TLB shootdown, and pre-commit synchronization
/// for `noble-execd` `ArtifactBaseTable` hot-swap transitions.
pub trait ExecdWxTransitionPort {
    fn on_stage_copy(
        &mut self,
        _slot: WxPageSlot,
        _staged_code: &mut Vec<u8>,
    ) -> Result<(), Failure> {
        Ok(())
    }

    fn on_before_seal(&mut self, _slot: WxPageSlot) -> Result<(), Failure> {
        Ok(())
    }

    fn on_flush_tlb(&mut self, sealed: WxPageSlot) -> Result<WxPageSlot, Failure> {
        wx_mark_tlb_flushed(sealed).map_err(|e| map_wx_error(e, "wx_mark_tlb_flushed failed"))
    }

    fn on_before_commit(
        &mut self,
        _active: WxPageSlot,
        _staged: WxPageSlot,
    ) -> Result<(), Failure> {
        Ok(())
    }
}

/// Production zero-POSIX W^X transition port executing the exact Verus-verified
/// `wx_mark_tlb_flushed` transition with zero faults.
#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultExecdWxTransitionPort;

impl ExecdWxTransitionPort for DefaultExecdWxTransitionPort {}

/// Request for zero-reproof live callee hot-swap authorized by contravariant-input /
/// covariant-output refinement subtyping (`check_refinement_subtyping_variance`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreLinkedSubtypeHotSwapRequest {
    pub dep_slot_index: u32,
    pub expected_old_artifact_blake3: String,
    pub expected_new_artifact_blake3: String,
    pub new_nsto_bytes: Vec<u8>,
    pub new_callee_contract: RefinementCalleeContract,
}

/// Sealed receipt returned on successful zero-reproof hot-swap with Verus `wx_hotswap_core`
/// evidence (`new_active`, `revoked_old`, `early_cutoff`, optional `upgrade_cert_blake3`).
///
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreLinkedWxHotSwapReceipt {
    response: StoreLinkedAdmitResponse,
    new_active_wx: WxPageSlot,
    revoked_old_wx: WxPageSlot,
    early_cutoff: &'static str,
    preserved_caller_slots: Vec<u32>,
    upgrade_cert_blake3: Option<[u8; 32]>,
}

impl StoreLinkedWxHotSwapReceipt {
    pub fn response(&self) -> &StoreLinkedAdmitResponse {
        &self.response
    }

    pub const fn new_active_wx(&self) -> WxPageSlot {
        self.new_active_wx
    }

    pub const fn revoked_old_wx(&self) -> WxPageSlot {
        self.revoked_old_wx
    }

    pub const fn early_cutoff(&self) -> &'static str {
        self.early_cutoff
    }

    pub fn preserved_caller_slots(&self) -> &[u32] {
        &self.preserved_caller_slots
    }

    pub const fn upgrade_cert_blake3(&self) -> Option<[u8; 32]> {
        self.upgrade_cert_blake3
    }
}

fn map_nsto_error(err: NstoError) -> Failure {
    let NstoError {
        kind,
        code: _,
        message,
    } = err;
    Failure::new(kind.code(), message)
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
        if addr == 0 {
            return Err(Failure::new(
                NstoErrorKind::NullOrEmptyBaseRegion.code(),
                "RX base address must be non-zero",
            ));
        }
        if !addr.is_multiple_of(NSTO_PAGE_SIZE) {
            return Err(Failure::new(
                NstoErrorKind::UnalignedBaseAddress.code(),
                format!("RX base address 0x{addr:016x} must be 4 KiB aligned"),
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
/// or [`verify_nsto_v1_with_pins`] (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoImage {
    core_artifact: NstoArtifact,
    isa: NstoIsa,
    artifact_blake3: [u8; 32],
    code_blake3: [u8; 32],
    deps: Vec<VerifiedNstoDep>,
    entries: Vec<VerifiedNstoEntry>,
}

impl VerifiedNstoImage {
    fn from_core(core_artifact: NstoArtifact) -> Self {
        let isa = NstoIsa::from_core(core_artifact.isa());
        let artifact_blake3 = core_artifact.artifact_blake3();
        let code_blake3 = core_artifact.code_blake3();
        let deps = core_artifact
            .deps()
            .iter()
            .map(|d| VerifiedNstoDep {
                dep_artifact_blake3: d.dep_artifact_blake3,
                dep_abi_id: d.dep_abi_id,
            })
            .collect();
        let entries = core_artifact
            .entries()
            .iter()
            .map(|e| VerifiedNstoEntry {
                contract_id: e.contract_id(),
                slot_index: e.slot_index(),
                body_offset: e.body_offset(),
                body_len: e.body_len(),
                stack_bound_bytes: e.stack_bound_bytes(),
                cap_mask: e.cap_mask(),
            })
            .collect();
        Self {
            core_artifact,
            isa,
            artifact_blake3,
            code_blake3,
            deps,
            entries,
        }
    }

    pub const fn isa(&self) -> NstoIsa {
        self.isa
    }

    pub const fn entry_count(&self) -> u32 {
        self.core_artifact.entry_count()
    }

    pub const fn dep_count(&self) -> u32 {
        self.core_artifact.dep_count()
    }

    pub const fn code_offset(&self) -> u64 {
        self.core_artifact.code_offset()
    }

    pub const fn code_len(&self) -> u64 {
        self.core_artifact.code_len()
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn code_blake3(&self) -> &[u8; 32] {
        &self.code_blake3
    }

    pub const fn unverified_text_bytes(&self) -> u64 {
        self.core_artifact.unverified_code_bytes()
    }

    pub fn deps(&self) -> &[VerifiedNstoDep] {
        &self.deps
    }

    pub fn entries(&self) -> &[VerifiedNstoEntry] {
        &self.entries
    }
}

/// Read-only view of an admitted `ArtifactBaseTable` slot (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct BaseSlotView {
    dep_slot_index: u32,
    base_addr: u64,
    generation: u64,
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

    pub const fn generation(&self) -> u64 {
        self.generation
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
    pub execution_admitted: bool,
    pub admitted: bool,
    pub verified: bool,
    pub independent_kernel_verified: bool,
    pub wx_clean: bool,
    pub unverified_text_bytes: u64,
    pub cache_hit: bool,
    pub hot_swapped: bool,
    pub dep_slot_index: u32,
    pub base_addr: u64,
    pub generation: u64,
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

    /// Unmap / reclaim a previously mapped RX region on post-map validation or commit rollback.
    fn unmap_rx(&mut self, _base_addr: BaseAddr) {}
}

/// Deterministic zero-POSIX `#![no_std]` virtual-address arena mapper for bare-metal / unit harnesses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeterministicArenaRxMapper {
    next_addr: u64,
    limit_addr: u64,
    map_invocations: u64,
    unmap_invocations: u64,
    last_mapped: Option<(u64, u64)>,
}

impl DeterministicArenaRxMapper {
    pub fn new(base_start: u64, arena_bytes: u64) -> Result<Self, Failure> {
        let base = BaseAddr::new(base_start)?;
        if arena_bytes == 0 || !arena_bytes.is_multiple_of(NSTO_PAGE_SIZE) {
            return Err(Failure::new(
                StoreLinkedPortError::BadArenaSize.code(),
                "RX arena size must be non-zero and 4 KiB page aligned",
            ));
        }
        let limit_addr = base.as_u64().checked_add(arena_bytes).ok_or_else(|| {
            Failure::new(
                StoreLinkedPortError::ArenaOverflow.code(),
                "RX arena base + size overflow",
            )
        })?;
        Ok(Self {
            next_addr: base.as_u64(),
            limit_addr,
            map_invocations: 0,
            unmap_invocations: 0,
            last_mapped: None,
        })
    }

    pub const fn map_invocations(&self) -> u64 {
        self.map_invocations
    }

    pub const fn unmap_invocations(&self) -> u64 {
        self.unmap_invocations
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
                NstoErrorKind::NullOrEmptyBaseRegion.code(),
                "cannot map empty RX code image",
            ));
        }
        let code_len_u64 = u64::try_from(rx_code.len())
            .map_err(|_| Failure::new(NstoErrorKind::LayoutOverflow.code(), "rx_code len u64 overflow"))?;
        let aligned_span = code_len_u64
            .checked_add(NSTO_PAGE_SIZE - 1)
            .map(|v| v & !(NSTO_PAGE_SIZE - 1))
            .ok_or_else(|| Failure::new(NstoErrorKind::LayoutOverflow.code(), "page align overflow"))?;
        let assigned = self.next_addr;
        let next = assigned.checked_add(aligned_span).ok_or_else(|| {
            Failure::new(
                StoreLinkedPortError::ArenaExhausted.code(),
                "RX arena address overflow",
            )
        })?;
        if next > self.limit_addr {
            return Err(Failure::new(
                StoreLinkedPortError::ArenaExhausted.code(),
                "RX arena has insufficient space for artifact mapping",
            ));
        }
        let base = BaseAddr::new(assigned)?;
        self.next_addr = next;
        self.last_mapped = Some((assigned, aligned_span));
        self.map_invocations = self.map_invocations.saturating_add(1);
        Ok(base)
    }

    fn unmap_rx(&mut self, base_addr: BaseAddr) {
        self.unmap_invocations = self.unmap_invocations.saturating_add(1);
        if let Some((last_base, last_span)) = self.last_mapped {
            if last_base == base_addr.as_u64() && self.next_addr == last_base.saturating_add(last_span) {
                self.next_addr = last_base;
                self.last_mapped = None;
            }
        }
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

/// Compute whole-artifact BLAKE3 digest over complete `NSTO` v1 bytes (delegated to Verus core).
pub fn compute_nsto_artifact_blake3(nsto_bytes: &[u8]) -> [u8; 32] {
    core_compute_artifact_blake3(nsto_bytes)
}

/// Compute domain-separated BLAKE3 digest over the `NSTO` v1 RX code image (delegated to Verus core).
pub fn compute_nsto_code_blake3(rx_code: &[u8]) -> [u8; 32] {
    core_compute_code_blake3(rx_code)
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
            StoreLinkedPortError::InvalidHex.code(),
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
            StoreLinkedPortError::InvalidHex.code(),
            format!("field `{field}` contains non-lowercase-hex byte 0x{b:02x}"),
        )),
    }
}

/// Fail-closed `#![no_std]` structural verifier for canonical `NSTO` v1 binary artifacts.
///
/// Delegates 100% of parsing, layout, trampoline, and gap validation to Verus-backed
/// [`noble_verify_core::store_linked::parse_and_verify_nsto`].
pub fn verify_nsto_v1_bytes(nsto_bytes: &[u8]) -> Result<VerifiedNstoImage, Failure> {
    let artifact = parse_and_verify_nsto(nsto_bytes).map_err(map_nsto_error)?;
    Ok(VerifiedNstoImage::from_core(artifact))
}

/// Fail-closed `#![no_std]` pinned verifier for canonical `NSTO` v1 binary artifacts.
///
/// Delegates 100% to Verus-backed
/// [`noble_verify_core::store_linked::parse_and_verify_nsto_with_pins`].
pub fn verify_nsto_v1_with_pins(
    nsto_bytes: &[u8],
    expected_artifact_blake3: Option<&[u8; 32]>,
    expected_code_blake3: Option<&[u8; 32]>,
    expected_isa_wire_id: Option<u32>,
) -> Result<VerifiedNstoImage, Failure> {
    let artifact = parse_and_verify_nsto_with_pins(
        nsto_bytes,
        expected_artifact_blake3,
        expected_code_blake3,
        expected_isa_wire_id,
    )
    .map_err(map_nsto_error)?;
    Ok(VerifiedNstoImage::from_core(artifact))
}

fn verify_hotswap_subsumption_artifacts(
    old_artifact: &NstoArtifact,
    new_artifact: &NstoArtifact,
) -> Result<(), Failure> {
    let mut probe = ArtifactBaseTableCore::new();
    let dep_idx = probe
        .register_artifact(PROBE_OLD_BASE_ADDR, old_artifact.clone())
        .map_err(map_nsto_error)?;
    let _next_gen = probe
        .hot_swap_artifact(dep_idx, PROBE_NEW_BASE_ADDR, new_artifact.clone())
        .map_err(map_nsto_error)?;
    Ok(())
}

/// Fail-closed `#![no_std]` monotone hot-swap contract subsumption check (`c_new ⊑ c_old`),
/// delegating directly to Verus-backed [`ArtifactBaseTableCore::hot_swap_artifact`].
pub fn verify_nsto_hotswap_subsumption(
    old: &VerifiedNstoImage,
    new: &VerifiedNstoImage,
) -> Result<(), Failure> {
    verify_hotswap_subsumption_artifacts(&old.core_artifact, &new.core_artifact)
}

fn slot_to_view(slot: &BaseTableSlot, admitted_at: MonotonicNanos) -> Result<BaseSlotView, Failure> {
    let dep_slot_index = u32::try_from(slot.dep_idx()).map_err(|_| {
        Failure::new(NstoErrorKind::LayoutOverflow.code(), "dep_slot_index u32 overflow")
    })?;
    let art = slot.artifact();
    Ok(BaseSlotView {
        dep_slot_index,
        base_addr: slot.base_addr(),
        generation: slot.generation(),
        code_len: art.code_len(),
        entry_count: art.entry_count(),
        dep_count: art.dep_count(),
        isa_wire_id: art.isa().wire_id(),
        artifact_blake3: encode_hex_32(&art.artifact_blake3()),
        code_blake3: encode_hex_32(&art.code_blake3()),
        admitted_at_nanos: admitted_at.as_u64(),
    })
}

/// Pure `#![no_std]` deterministic `O(artifacts)` `ArtifactBaseTable` admission & hot-swap engine
/// backed directly by Verus-verified [`ArtifactBaseTableCore`] and Verus-verified
/// [`noble_pcc_core::wx_hotswap_core`] (`RwNx -> RxClean -> TLB flushed -> Active / Revoked`).
#[derive(Clone, Debug)]
pub struct StoreLinkedBaseTableEngine<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> {
    mapper: M,
    clock: C,
    dep_policy: DepAdmissionPolicy,
    max_slots: usize,
    core_table: ArtifactBaseTableCore,
    wx_slots: Vec<WxPageSlot>,
    revoked_wx_slots: Vec<WxPageSlot>,
    callee_contracts: Vec<Option<RefinementCalleeContract>>,
    inclusive_stack_bytes: Vec<u64>,
    admitted_at: Vec<MonotonicNanos>,
    digest_to_slot: BTreeMap<[u8; 32], u32>,
    /// Fixed-size per-slot dependency adjacency bitmask (`MAX_BASE_SLOTS == 64`):
    /// bit `v` in `slot_dep_masks[u]` is set iff slot `u` depends on slot `v`.
    slot_dep_masks: [u64; MAX_BASE_SLOTS],
    stats: StoreLinkedTableStats,
}

impl<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> StoreLinkedBaseTableEngine<M, C> {
    pub fn new(mapper: M, clock: C, dep_policy: DepAdmissionPolicy) -> Self {
        Self {
            mapper,
            clock,
            dep_policy,
            max_slots: MAX_BASE_SLOTS,
            core_table: ArtifactBaseTableCore::new(),
            wx_slots: Vec::new(),
            revoked_wx_slots: Vec::new(),
            callee_contracts: Vec::new(),
            inclusive_stack_bytes: Vec::new(),
            admitted_at: Vec::new(),
            digest_to_slot: BTreeMap::new(),
            slot_dep_masks: [0u64; MAX_BASE_SLOTS],
            stats: StoreLinkedTableStats {
                cold_admissions: 0,
                warm_hits: 0,
                hot_swaps: 0,
                denials: 0,
            },
        }
    }

    pub fn with_max_slots(
        mapper: M,
        clock: C,
        dep_policy: DepAdmissionPolicy,
        max_slots: usize,
    ) -> Result<Self, Failure> {
        if max_slots == 0 || max_slots > MAX_BASE_SLOTS {
            return Err(Failure::new(
                StoreLinkedPortError::BadTableCapacity.code(),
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

    pub fn slot_wx(&self, dep_slot_index: u32) -> Option<WxPageSlot> {
        let idx = usize::try_from(dep_slot_index).ok()?;
        self.wx_slots.get(idx).copied()
    }

    pub fn revoked_wx_slots(&self) -> &[WxPageSlot] {
        &self.revoked_wx_slots
    }

    pub fn verify_wx_slot_executable(&self, slot: WxPageSlot) -> Result<(), Failure> {
        wx_can_execute(slot).map_err(|e| map_wx_error(e, "wx_can_execute failed"))
    }

    pub fn slot_inclusive_stack_bytes(&self, dep_slot_index: u32) -> Option<u64> {
        let idx = usize::try_from(dep_slot_index).ok()?;
        self.inclusive_stack_bytes.get(idx).copied()
    }

    pub fn core_slot_generation(&self, dep_slot_index: u32) -> Option<u64> {
        let idx = usize::try_from(dep_slot_index).ok()?;
        self.core_table.slot(idx).map(|s| s.generation())
    }

    fn artifact_own_max_stack(artifact: &NstoArtifact) -> u64 {
        artifact
            .entries()
            .iter()
            .map(|e| u64::from(e.stack_bound_bytes()))
            .max()
            .unwrap_or(0)
    }

    fn compute_candidate_inclusive_stacks(
        num_nodes: usize,
        own_stacks: &[u64],
        masks: &[u64; MAX_BASE_SLOTS],
    ) -> Result<Vec<u64>, Failure> {
        // The DAG has already been verified acyclic by `validate_dep_graph_acyclic_masks`.
        // Compute exact transitive `inclusive_stack[u] = own[u] + max_{v in adj[u]} inclusive[v]`
        // via bounded fixed-point relaxation (`<= num_nodes` passes).
        let mut inc: Vec<u64> = own_stacks.to_vec();
        for _ in 0..num_nodes {
            let mut changed = false;
            for u in 0..num_nodes {
                let mask = masks[u];
                let mut max_dep = 0u64;
                for v in 0..num_nodes {
                    if (mask & (1u64 << v)) != 0 && inc[v] > max_dep {
                        max_dep = inc[v];
                    }
                }
                let next_inc = own_stacks[u].checked_add(max_dep).ok_or_else(|| {
                    Failure::new(
                        NstoErrorKind::LayoutOverflow.code(),
                        "transitive inclusive_stack_bytes overflow",
                    )
                })?;
                if next_inc != inc[u] {
                    inc[u] = next_inc;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Ok(inc)
    }

    /// Bind a verified [`RefinementCalleeContract`] to an already-admitted slot so subsequent
    /// zero-reproof refinement-subtyping hot-swaps can verify variance against it.
    ///
    /// Fail-closed: verifies `canonical_contract_id` matches an exported entry, verifies entry
    /// stack bounds fit within `contract.max_stack_bytes`, and forbids overwriting a previously
    /// bound contract with a distinct contract.
    pub fn register_slot_refinement_contract(
        &mut self,
        dep_slot_index: u32,
        contract: RefinementCalleeContract,
    ) -> Result<(), Failure> {
        let idx = usize::try_from(dep_slot_index).map_err(|_| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "dep_slot_index overflow")
        })?;
        let slot = self.core_table.slot(idx).ok_or_else(|| {
            Failure::new(
                NstoErrorKind::InvalidBaseSlotIndex.code(),
                format!("ArtifactBaseTable slot {dep_slot_index} does not exist"),
            )
        })?;
        if let Some(Some(existing)) = self.callee_contracts.get(idx) {
            if existing != &contract {
                return Err(Failure::new(
                    StoreLinkedPortError::CalleeContractOverwriteForbidden.code(),
                    format!(
                        "slot {dep_slot_index} already has a bound RefinementCalleeContract; overwrite forbidden"
                    ),
                ));
            }
            return Ok(());
        }
        let cid = contract.canonical_contract_id().map_err(|e| {
            Failure::new(
                StoreLinkedPortError::SubtypeVarianceViolation.code(),
                format!("compute canonical_contract_id: {e}"),
            )
        })?;
        let matches_entry = slot
            .artifact()
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), &cid));
        if !matches_entry {
            return Err(Failure::new(
                NstoErrorKind::HotswapContractMismatch.code(),
                "RefinementCalleeContract canonical_contract_id does not match slot entry contract_id",
            ));
        }
        let max_entry_stack = Self::artifact_own_max_stack(slot.artifact());
        if max_entry_stack > contract.max_stack_bytes {
            return Err(Failure::new(
                NstoErrorKind::HotswapStackWidened.code(),
                format!(
                    "slot {dep_slot_index} entry stack bound ({max_entry_stack}) exceeds contract max_stack_bytes ({})",
                    contract.max_stack_bytes
                ),
            ));
        }
        if let Some(slot_contract) = self.callee_contracts.get_mut(idx) {
            *slot_contract = Some(contract);
        }
        Ok(())
    }

    fn required_pages_4k(code_len: u64) -> Result<u64, Failure> {
        if code_len == 0 {
            return Err(map_wx_error(WxHotswapError::EmptyCode, "empty code image"));
        }
        let pages = code_len
            .saturating_sub(1u64)
            .checked_div(WX_PAGE_SIZE_4K)
            .and_then(|q| q.checked_add(1u64))
            .ok_or_else(|| {
                map_wx_error(WxHotswapError::RangeSizeOverflow, "4 KiB page count overflow")
            })?;
        if pages > WX_MAX_PAGES {
            return Err(map_wx_error(
                WxHotswapError::RangeSizeOverflow,
                "4 KiB page count exceeds WX_MAX_PAGES",
            ));
        }
        Ok(pages)
    }

    fn wx_slot_byte_end(slot: WxPageSlot) -> Result<u64, Failure> {
        let mapped = slot
            .num_pages()
            .checked_mul(WX_PAGE_SIZE_4K)
            .ok_or_else(|| map_wx_error(WxHotswapError::RangeSizeOverflow, "wx slot size overflow"))?;
        slot.base_vaddr()
            .checked_add(mapped)
            .ok_or_else(|| map_wx_error(WxHotswapError::RangeEndOverflow, "wx slot end overflow"))
    }

    fn ensure_disjoint_from_revoked_wx(&self, candidate: WxPageSlot) -> Result<(), Failure> {
        let cand_start = candidate.base_vaddr();
        let cand_end = Self::wx_slot_byte_end(candidate)?;
        for revoked in &self.revoked_wx_slots {
            let rev_start = revoked.base_vaddr();
            let rev_end = Self::wx_slot_byte_end(*revoked)?;
            if !(cand_end <= rev_start || rev_end <= cand_start) {
                return Err(Failure::new(
                    StoreLinkedPortError::WxRevokedRangeReuse.code(),
                    format!(
                        "staged WX range [{cand_start:#x}..{cand_end:#x}) overlaps revoked P=0 guard range [{rev_start:#x}..{rev_end:#x})"
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Stage code into a page-aligned (`4096 * num_pages`) buffer, run copy/pre-seal hooks,
    /// verify zero/trap (`0x00`/`0xCC`) tail padding across `[code.len()..4096 * num_pages)`,
    /// and cryptographically re-hash `&staged_buf[..code.len()]` against `artifact.code_blake3()`
    /// BEFORE mapping any RX page!
    fn prepare_verified_staged_code(
        artifact: &NstoArtifact,
        next_gen: u64,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<(Vec<u8>, u64, u64), Failure> {
        let code = artifact.code_bytes();
        let code_len_u64 = u64::try_from(code.len()).map_err(|_| {
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "code length exceeds u64")
        })?;
        let num_pages = Self::required_pages_4k(code_len_u64)?;
        let backing_len_u64 = num_pages
            .checked_mul(WX_PAGE_SIZE_4K)
            .ok_or_else(|| map_wx_error(WxHotswapError::RangeSizeOverflow, "backing size overflow"))?;
        let backing_len = usize::try_from(backing_len_u64).map_err(|_| {
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "backing size usize overflow")
        })?;

        let probe_slot = wx_begin_stage(PROBE_NEW_BASE_ADDR, num_pages, code_len_u64, next_gen)
            .map_err(|e| map_wx_error(e, "wx_begin_stage probe failed"))?;

        let mut staged_buf = alloc::vec![0u8; backing_len];
        staged_buf[..code.len()].copy_from_slice(code);
        wx_port.on_stage_copy(probe_slot, &mut staged_buf)?;
        wx_port.on_before_seal(probe_slot)?;

        if staged_buf.len() != backing_len {
            return Err(Failure::new(
                StoreLinkedPortError::WxTailPaddingTampered.code(),
                format!(
                    "staged buffer length {} != page-aligned backing length {backing_len}",
                    staged_buf.len()
                ),
            ));
        }
        // Fail-closed: verify every byte in the page tail `[code.len()..4096*N)` is zero or INT3 (`0xCC`).
        for (offset, &byte) in staged_buf[code.len()..].iter().enumerate() {
            if byte != 0x00 && byte != 0xCC {
                return Err(Failure::new(
                    StoreLinkedPortError::WxTailPaddingTampered.code(),
                    format!(
                        "staged RX page tail byte at +{} is 0x{byte:02x} (expected 0x00 or 0xCC)",
                        code.len() + offset
                    ),
                ));
            }
        }
        let observed_code_b3 = compute_nsto_code_blake3(&staged_buf[..code.len()]);
        if !ct_root_eq(&observed_code_b3, &artifact.code_blake3()) {
            return Err(map_wx_error(
                WxHotswapError::BytesHashMismatch,
                "staged code buffer BLAKE3 mismatch before RX map",
            ));
        }
        Ok((staged_buf, num_pages, code_len_u64))
    }

    fn seal_and_flush_mapped_wx(
        &self,
        base_addr: u64,
        num_pages: u64,
        code_len_u64: u64,
        next_gen: u64,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<WxPageSlot, Failure> {
        let staged = wx_begin_stage(base_addr, num_pages, code_len_u64, next_gen)
            .map_err(|e| map_wx_error(e, "wx_begin_stage failed"))?;
        self.ensure_disjoint_from_revoked_wx(staged)?;
        let sealed = wx_seal_rx_after_verify(staged, true, true)
            .map_err(|e| map_wx_error(e, "wx_seal_rx_after_verify failed"))?;
        wx_port.on_flush_tlb(sealed)
    }

    fn verify_subtype_abi_compatible(
        old_contract: &RefinementCalleeContract,
        new_contract: &RefinementCalleeContract,
    ) -> Result<(), Failure> {
        if old_contract.param_types.len() != new_contract.param_types.len() {
            return Err(Failure::new(
                StoreLinkedPortError::SubtypeAbiIncompatible.code(),
                format!(
                    "subtype ABI parameter count mismatch ({} != {})",
                    old_contract.param_types.len(),
                    new_contract.param_types.len()
                ),
            ));
        }
        for (idx, (old_p, new_p)) in old_contract
            .param_types
            .iter()
            .zip(new_contract.param_types.iter())
            .enumerate()
        {
            if old_p.base_prim() != new_p.base_prim() {
                return Err(Failure::new(
                    StoreLinkedPortError::SubtypeAbiIncompatible.code(),
                    format!("subtype ABI param {idx} primitive register type mismatch"),
                ));
            }
        }
        if old_contract.return_type.base_prim() != new_contract.return_type.base_prim() {
            return Err(Failure::new(
                StoreLinkedPortError::SubtypeAbiIncompatible.code(),
                "subtype ABI return primitive register type mismatch",
            ));
        }
        Ok(())
    }

    fn dependent_caller_slots(&self, target_slot: usize) -> Vec<u32> {
        let mut callers = Vec::new();
        for (u, &mask) in self
            .slot_dep_masks
            .iter()
            .enumerate()
            .take(self.core_table.len())
        {
            if u != target_slot && (mask & (1u64 << target_slot)) != 0 {
                if let Ok(u32_idx) = u32::try_from(u) {
                    callers.push(u32_idx);
                }
            }
        }
        callers
    }

    fn slot_count_u32(&self) -> u32 {
        match u32::try_from(self.core_table.len()) {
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

    fn build_admit_response(
        &self,
        slot: &BaseTableSlot,
        admitted_at: MonotonicNanos,
        cache_hit: bool,
        hot_swapped: bool,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let dep_slot_index = u32::try_from(slot.dep_idx()).map_err(|_| {
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "dep_slot_index u32 overflow")
        })?;
        let art = slot.artifact();
        let table_digest = self.core_table.table_blake3();
        Ok(StoreLinkedAdmitResponse {
            schema: STORE_LINKED_RPC_SCHEMA.to_string(),
            status: STORE_LINKED_AUTHENTICATED_STATUS.to_string(),
            authenticated: true,
            execution_admitted: false,
            admitted: false,
            verified: false,
            independent_kernel_verified: false,
            wx_clean: true,
            unverified_text_bytes: art.unverified_code_bytes(),
            cache_hit,
            hot_swapped,
            dep_slot_index,
            base_addr: slot.base_addr(),
            generation: slot.generation(),
            code_len: art.code_len(),
            entry_count: art.entry_count(),
            dep_count: art.dep_count(),
            isa_wire_id: art.isa().wire_id(),
            artifact_blake3: encode_hex_32(&art.artifact_blake3()),
            code_blake3: encode_hex_32(&art.code_blake3()),
            table_blake3: encode_hex_32(&table_digest),
            slot_count: self.slot_count_u32(),
            admitted_at_nanos: admitted_at.as_u64(),
        })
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
                        table_blake3: encode_hex_32(&self.core_table.table_blake3()),
                    },
                    None => {
                        self.stats.denials = self.stats.denials.saturating_add(1);
                        StoreLinkedRpcResponse::Denied {
                            schema: STORE_LINKED_RPC_SCHEMA.to_string(),
                            error_code: NstoErrorKind::InvalidBaseSlotIndex.code().to_string(),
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
                table_blake3: encode_hex_32(&self.core_table.table_blake3()),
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

    /// Admit a verified `.nsto` artifact via an explicit [`ExecdWxTransitionPort`], enforcing
    /// Verus `wx_begin_stage -> wx_seal_rx_after_verify -> wx_mark_tlb_flushed -> wx_can_execute`
    /// and atomic rollback on any failure.
    pub fn admit_artifact_with_wx_port(
        &mut self,
        req: &StoreLinkedAdmitRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let res = self.admit_artifact_inner(req, wx_port);
        if res.is_err() {
            self.stats.denials = self.stats.denials.saturating_add(1);
        }
        res
    }

    /// Admit an ordered multi-module `.nsto` DAG atomically (all-or-nothing rollback on ANY failure,
    /// including `unmap_rx` cleanup for any modules mapped earlier in the batch).
    pub fn admit_nsto_dag(
        &mut self,
        requests: &[StoreLinkedAdmitRequest],
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<Vec<StoreLinkedAdmitResponse>, Failure> {
        let saved_table = self.core_table.clone();
        let saved_wx = self.wx_slots.clone();
        let saved_revoked = self.revoked_wx_slots.clone();
        let saved_contracts = self.callee_contracts.clone();
        let saved_inclusive_stacks = self.inclusive_stack_bytes.clone();
        let saved_admitted_at = self.admitted_at.clone();
        let saved_digest_to_slot = self.digest_to_slot.clone();
        let saved_dep_masks = self.slot_dep_masks;
        let saved_stats = self.stats;

        let mut responses = Vec::with_capacity(requests.len());
        let mut newly_mapped_bases: Vec<BaseAddr> = Vec::new();
        for req in requests {
            match self.admit_artifact_inner(req, wx_port) {
                Ok(resp) => {
                    if !resp.cache_hit {
                        if let Ok(base) = BaseAddr::new(resp.base_addr) {
                            newly_mapped_bases.push(base);
                        }
                    }
                    responses.push(resp);
                }
                Err(err) => {
                    for mapped_base in newly_mapped_bases.into_iter().rev() {
                        self.mapper.unmap_rx(mapped_base);
                    }
                    self.core_table = saved_table;
                    self.wx_slots = saved_wx;
                    self.revoked_wx_slots = saved_revoked;
                    self.callee_contracts = saved_contracts;
                    self.inclusive_stack_bytes = saved_inclusive_stacks;
                    self.admitted_at = saved_admitted_at;
                    self.digest_to_slot = saved_digest_to_slot;
                    self.slot_dep_masks = saved_dep_masks;
                    self.stats = saved_stats;
                    self.stats.denials = self.stats.denials.saturating_add(1);
                    return Err(err);
                }
            }
        }
        Ok(responses)
    }

    fn admit_artifact_inner(
        &mut self,
        req: &StoreLinkedAdmitRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let StoreLinkedAdmitRequest {
            expected_artifact_blake3,
            nsto_bytes,
        } = req;
        let expected_hash = decode_hex_32(expected_artifact_blake3, "expected_artifact_blake3")?;
        let actual_hash = compute_nsto_artifact_blake3(nsto_bytes);

        // O(1) / O(log K) warm cache hit ONLY after constant-time cryptographic digest match.
        if ct_root_eq(&actual_hash, &expected_hash) {
            if let Some(&existing_slot_idx) = self.digest_to_slot.get(&actual_hash) {
                let slot_usize = usize::try_from(existing_slot_idx).map_err(|_| {
                    Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "slot index overflow")
                })?;
                if let (Some(slot), Some(&admitted_at)) = (
                    self.core_table.slot(slot_usize),
                    self.admitted_at.get(slot_usize),
                ) {
                    self.stats.warm_hits = self.stats.warm_hits.saturating_add(1);
                    return self.build_admit_response(slot, admitted_at, true, false);
                }
            }
        }

        // Cold miss: delegate 100% of parsing, validation, and pin auth to Verus-backed core.
        let artifact = parse_and_verify_nsto_with_pins(nsto_bytes, Some(&expected_hash), None, None)
            .map_err(map_nsto_error)?;

        match self.dep_policy {
            DepAdmissionPolicy::AllowUnresolvedDeps => {}
            DepAdmissionPolicy::RequireDepsAdmitted => {
                for (idx, dep) in artifact.deps().iter().enumerate() {
                    if !self.digest_to_slot.contains_key(&dep.dep_artifact_blake3) {
                        return Err(Failure::new(
                            StoreLinkedPortError::DepNotAdmitted.code(),
                            format!(
                                "dependency slot {idx} ({}) is not admitted in ArtifactBaseTable",
                                encode_hex_32(&dep.dep_artifact_blake3)
                            ),
                        ));
                    }
                }
            }
        }

        if self.core_table.len() >= self.max_slots {
            return Err(Failure::new(
                NstoErrorKind::BaseTableExceedsMax.code(),
                format!(
                    "ArtifactBaseTable is full ({} / {} slots)",
                    self.core_table.len(),
                    self.max_slots
                ),
            ));
        }

        let artifact_key = artifact.artifact_blake3();
        let next_slot_idx = self.core_table.len();
        let new_num_nodes = next_slot_idx.saturating_add(1);
        let candidate_masks = self.compute_candidate_dep_masks_for_admit(next_slot_idx, &artifact);
        Self::validate_dep_graph_acyclic_masks(new_num_nodes, &candidate_masks)?;

        let mut own_stacks: Vec<u64> = Vec::with_capacity(new_num_nodes);
        for s in self.core_table.slots() {
            own_stacks.push(Self::artifact_own_max_stack(s.artifact()));
        }
        own_stacks.push(Self::artifact_own_max_stack(&artifact));
        let candidate_inclusive_stacks =
            Self::compute_candidate_inclusive_stacks(new_num_nodes, &own_stacks, &candidate_masks)?;

        // Stage, verify tail padding [code.len()..4096*N), and re-hash BEFORE mapping RX pages.
        let (staged_buf, num_pages, code_len_u64) =
            Self::prepare_verified_staged_code(&artifact, 1u64, wx_port)?;
        let code_len = artifact.code_bytes().len();

        // Map strictly from the verified staged buffer; unmap on ANY subsequent error!
        let base_addr = self
            .mapper
            .map_immutable_rx(&artifact_key, &staged_buf[..code_len])?;

        let post_map = (|| -> Result<(ArtifactBaseTableCore, usize, WxPageSlot), Failure> {
            let mut staged_table = self.core_table.clone();
            let dep_idx = staged_table
                .register_artifact(base_addr.as_u64(), artifact.clone())
                .map_err(map_nsto_error)?;
            let ready_wx = self.seal_and_flush_mapped_wx(
                base_addr.as_u64(),
                num_pages,
                code_len_u64,
                1u64,
                wx_port,
            )?;
            wx_can_execute(ready_wx)
                .map_err(|e| map_wx_error(e, "admit_artifact wx_can_execute failed"))?;
            Ok((staged_table, dep_idx, ready_wx))
        })();

        let (staged_table, dep_idx, ready_wx) = match post_map {
            Ok(ok) => ok,
            Err(err) => {
                self.mapper.unmap_rx(base_addr);
                return Err(err);
            }
        };

        let dep_slot_index = u32::try_from(dep_idx).map_err(|_| {
            self.mapper.unmap_rx(base_addr);
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "dep_slot_index overflow")
        })?;
        let admitted_at = self.clock.now_nanos();

        // Atomic commit.
        self.core_table = staged_table;
        self.wx_slots.push(ready_wx);
        self.callee_contracts.push(None);
        self.inclusive_stack_bytes = candidate_inclusive_stacks;
        self.admitted_at.push(admitted_at);
        self.digest_to_slot.insert(artifact_key, dep_slot_index);
        self.slot_dep_masks = candidate_masks;
        self.stats.cold_admissions = self.stats.cold_admissions.saturating_add(1);

        let slot = self.core_table.slot(dep_idx).ok_or_else(|| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "inserted slot missing")
        })?;
        self.build_admit_response(slot, admitted_at, false, false)
    }

    fn compute_candidate_dep_masks_for_admit(
        &self,
        new_slot_idx: usize,
        artifact: &NstoArtifact,
    ) -> [u64; MAX_BASE_SLOTS] {
        let mut masks = self.slot_dep_masks;
        let new_key = artifact.artifact_blake3();
        let mut new_mask = 0u64;
        for dep in artifact.deps() {
            if ct_root_eq(&dep.dep_artifact_blake3, &new_key) && new_slot_idx < MAX_BASE_SLOTS {
                new_mask |= 1u64 << new_slot_idx;
            } else if let Some(&target_slot) = self.digest_to_slot.get(&dep.dep_artifact_blake3) {
                let target_usize = target_slot as usize;
                if target_usize < MAX_BASE_SLOTS {
                    new_mask |= 1u64 << target_usize;
                }
            }
        }
        if new_slot_idx < MAX_BASE_SLOTS {
            masks[new_slot_idx] = new_mask;
            // Under AllowUnresolvedDeps, an existing slot may have declared a forward dep on `new_key`.
            for existing_idx in 0..self.core_table.len() {
                if let Some(existing_slot) = self.core_table.slot(existing_idx) {
                    if existing_slot
                        .artifact()
                        .deps()
                        .iter()
                        .any(|d| ct_root_eq(&d.dep_artifact_blake3, &new_key))
                    {
                        masks[existing_idx] |= 1u64 << new_slot_idx;
                    }
                }
            }
        }
        masks
    }

    fn compute_candidate_dep_masks_for_hotswap(
        &self,
        slot_usize: usize,
        old_key: [u8; 32],
        new_artifact: &NstoArtifact,
    ) -> [u64; MAX_BASE_SLOTS] {
        let mut masks = self.slot_dep_masks;
        let new_key = new_artifact.artifact_blake3();
        let mut new_mask = 0u64;
        for dep in new_artifact.deps() {
            if (ct_root_eq(&dep.dep_artifact_blake3, &new_key)
                || ct_root_eq(&dep.dep_artifact_blake3, &old_key))
                && slot_usize < MAX_BASE_SLOTS
            {
                new_mask |= 1u64 << slot_usize;
            } else if let Some(&target_slot) = self.digest_to_slot.get(&dep.dep_artifact_blake3) {
                let target_usize = target_slot as usize;
                if target_usize < MAX_BASE_SLOTS {
                    new_mask |= 1u64 << target_usize;
                }
            }
        }
        if slot_usize < MAX_BASE_SLOTS {
            masks[slot_usize] = new_mask;
            // Existing slots that depended on `old_key` (or any prior generation of `slot_usize`)
            // retain their bit `slot_usize` in `masks[existing_idx]`; also link any existing slot
            // that had declared an unresolved forward dep on `new_key`.
            for existing_idx in 0..self.core_table.len() {
                if existing_idx == slot_usize {
                    continue;
                }
                if let Some(existing_slot) = self.core_table.slot(existing_idx) {
                    if existing_slot
                        .artifact()
                        .deps()
                        .iter()
                        .any(|d| ct_root_eq(&d.dep_artifact_blake3, &new_key))
                    {
                        masks[existing_idx] |= 1u64 << slot_usize;
                    }
                }
            }
        }
        masks
    }

    fn validate_dep_graph_acyclic_masks(
        num_nodes: usize,
        masks: &[u64; MAX_BASE_SLOTS],
    ) -> Result<(), Failure> {
        let mut edge_from: Vec<usize> = Vec::new();
        let mut edge_to: Vec<usize> = Vec::new();
        for (u, &mask) in masks.iter().enumerate().take(num_nodes) {
            for v in 0..num_nodes {
                if (mask & (1u64 << v)) != 0 {
                    edge_from.push(u);
                    edge_to.push(v);
                }
            }
        }
        let mut rank_buf = alloc::vec![0usize; num_nodes];
        validate_nsto_dep_graph_acyclic(num_nodes, &edge_from, &edge_to, &mut rank_buf).map_err(
            |err| match err {
                NstoDepCoreError::DepGraphCycle => Failure::new(
                    StoreLinkedPortError::DepGraphCycle.code(),
                    "ArtifactBaseTable dependency graph contains a cycle (rejected fail-closed)",
                ),
                NstoDepCoreError::DepGraphEdgeSliceMismatch
                | NstoDepCoreError::DepGraphRankBufTooShort
                | NstoDepCoreError::DepGraphNodeOutOfBounds
                | NstoDepCoreError::DepRecordOutOfBounds
                | NstoDepCoreError::InvalidHotswapSlot
                | NstoDepCoreError::HotswapOldKeyMismatch
                | NstoDepCoreError::HotswapDepEvicted
                | NstoDepCoreError::HotswapDepNotAdmitted => Failure::new(
                    StoreLinkedPortError::DepGraphCycle.code(),
                    "ArtifactBaseTable dependency graph validation failed",
                ),
            },
        )
    }

    /// Perform live generational hot-swap via an explicit [`ExecdWxTransitionPort`], returning a
    /// sealed [`StoreLinkedWxHotSwapReceipt`] carrying both `new_active_wx` and `revoked_old_wx`
    /// (`PagePermState::Revoked`) plus `caller_admitted_under_tighter_callee` preservation metadata.
    pub fn hot_swap_artifact_with_wx_port(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedWxHotSwapReceipt, Failure> {
        let res = self.hot_swap_artifact_inner(req, wx_port);
        if res.is_err() {
            self.stats.denials = self.stats.denials.saturating_add(1);
        }
        res
    }

    fn hot_swap_artifact_inner(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedWxHotSwapReceipt, Failure> {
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

        if self.revoked_wx_slots.len() >= MAX_EXECD_REVOKED_WX_HISTORY {
            return Err(Failure::new(
                StoreLinkedPortError::WxRevokedHistoryFull.code(),
                "revoked WX slot history reached MAX_EXECD_REVOKED_WX_HISTORY",
            ));
        }

        let slot_usize = usize::try_from(*dep_slot_index).map_err(|_| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "dep_slot_index overflow")
        })?;
        let old_slot = self.core_table.slot(slot_usize).ok_or_else(|| {
            Failure::new(
                NstoErrorKind::InvalidBaseSlotIndex.code(),
                format!("ArtifactBaseTable slot {dep_slot_index} does not exist"),
            )
        })?;
        let old_wx = self.wx_slots.get(slot_usize).copied().ok_or_else(|| {
            Failure::new(
                NstoErrorKind::InvalidBaseSlotIndex.code(),
                format!("WX slot {dep_slot_index} missing"),
            )
        })?;
        let old_key = old_slot.artifact().artifact_blake3();
        if !ct_root_eq(&old_key, &expected_old) {
            return Err(Failure::new(
                StoreLinkedPortError::HotswapOldPinMismatch.code(),
                format!(
                    "slot {dep_slot_index} holds {} != expected old {}",
                    encode_hex_32(&old_key),
                    expected_old_artifact_blake3
                ),
            ));
        }

        // Delegate 100% of parsing, validation, and pin auth to Verus-backed core.
        let new_artifact =
            parse_and_verify_nsto_with_pins(new_nsto_bytes, Some(&expected_new), None, None)
                .map_err(map_nsto_error)?;

        // Pre-validate ISA & Verus-verified monotone subsumption BEFORE allocating RX pages.
        verify_hotswap_subsumption_artifacts(old_slot.artifact(), &new_artifact)?;

        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing_slot) = self.digest_to_slot.get(&new_key) {
            if existing_slot != *dep_slot_index {
                return Err(Failure::new(
                    StoreLinkedPortError::HotswapDuplicateArtifact.code(),
                    format!(
                        "hot-swap target artifact is already admitted at distinct slot {existing_slot}"
                    ),
                ));
            }
        }

        match self.dep_policy {
            DepAdmissionPolicy::AllowUnresolvedDeps => {}
            DepAdmissionPolicy::RequireDepsAdmitted => {
                let mut table_slots: Vec<[u8; 32]> = Vec::with_capacity(self.core_table.len());
                for s_idx in 0..self.core_table.len() {
                    if let Some(s) = self.core_table.slot(s_idx) {
                        table_slots.push(s.artifact().artifact_blake3());
                    }
                }
                check_hotswap_deps_survive(
                    slot_usize,
                    old_key,
                    new_key,
                    new_artifact.deps(),
                    &table_slots,
                )
                .map_err(|err| {
                    let detail = match err {
                        NstoDepCoreError::HotswapDepEvicted => {
                            "hot-swap dependency is not admitted in ArtifactBaseTable (evicted by this hot-swap)"
                        }
                        NstoDepCoreError::HotswapDepNotAdmitted
                        | NstoDepCoreError::InvalidHotswapSlot
                        | NstoDepCoreError::HotswapOldKeyMismatch
                        | NstoDepCoreError::DepRecordOutOfBounds
                        | NstoDepCoreError::DepGraphEdgeSliceMismatch
                        | NstoDepCoreError::DepGraphRankBufTooShort
                        | NstoDepCoreError::DepGraphNodeOutOfBounds
                        | NstoDepCoreError::DepGraphCycle => {
                            "hot-swap dependency is not admitted in ArtifactBaseTable"
                        }
                    };
                    Failure::new(StoreLinkedPortError::DepNotAdmitted.code(), detail)
                })?;
            }
        }

        // Enforce Verus-verified global DAG acyclicity & non-widening transitive inclusive stack
        // BEFORE mapping any RX pages!
        let num_nodes = self.core_table.len();
        let candidate_masks =
            self.compute_candidate_dep_masks_for_hotswap(slot_usize, old_key, &new_artifact);
        Self::validate_dep_graph_acyclic_masks(num_nodes, &candidate_masks)?;

        let old_inclusive_stack = self
            .inclusive_stack_bytes
            .get(slot_usize)
            .copied()
            .unwrap_or_else(|| Self::artifact_own_max_stack(old_slot.artifact()));
        let mut own_stacks: Vec<u64> = Vec::with_capacity(num_nodes);
        for (idx, s) in self.core_table.slots().iter().enumerate() {
            if idx == slot_usize {
                own_stacks.push(Self::artifact_own_max_stack(&new_artifact));
            } else {
                own_stacks.push(Self::artifact_own_max_stack(s.artifact()));
            }
        }
        let candidate_inclusive_stacks =
            Self::compute_candidate_inclusive_stacks(num_nodes, &own_stacks, &candidate_masks)?;
        if candidate_inclusive_stacks[slot_usize] > old_inclusive_stack {
            return Err(Failure::new(
                NstoErrorKind::HotswapStackWidened.code(),
                format!(
                    "zero-reproof hot-swap widened transitive inclusive_stack_bytes ({} > {})",
                    candidate_inclusive_stacks[slot_usize], old_inclusive_stack
                ),
            ));
        }

        let prev_wx_gen = old_wx.generation();
        let next_gen = prev_wx_gen.checked_add(1u64).ok_or_else(|| {
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "generation counter overflow")
        })?;
        noble_pcc_core::execd_slot_core::verify_slot_generation_monotone(prev_wx_gen, next_gen)
            .map_err(|_| {
                Failure::new(
                    NstoErrorKind::LayoutOverflow.code(),
                    "hot-swap generation counter failed Verus monotonicity check",
                )
            })?;

        // Stage, verify tail padding [code.len()..4096*N), and re-hash BEFORE mapping RX pages.
        let (staged_buf, num_pages, code_len_u64) =
            Self::prepare_verified_staged_code(&new_artifact, next_gen, wx_port)?;
        let code_len = new_artifact.code_bytes().len();

        // Map strictly from verified staged buffer; unmap on ANY subsequent error!
        let new_base = self
            .mapper
            .map_immutable_rx(&new_key, &staged_buf[..code_len])?;

        let post_map = (|| -> Result<(ArtifactBaseTableCore, WxPageSlot, WxPageSlot), Failure> {
            let mut staged_table = self.core_table.clone();
            let _table_next_gen = staged_table
                .hot_swap_artifact(slot_usize, new_base.as_u64(), new_artifact.clone())
                .map_err(map_nsto_error)?;
            let ready_wx = self.seal_and_flush_mapped_wx(
                new_base.as_u64(),
                num_pages,
                code_len_u64,
                next_gen,
                wx_port,
            )?;
            wx_port.on_before_commit(old_wx, ready_wx)?;
            let (new_active_wx, revoked_old_wx) = wx_commit_hotswap(old_wx, ready_wx)
                .map_err(|e| map_wx_error(e, "wx_commit_hotswap failed"))?;
            wx_can_execute(new_active_wx)
                .map_err(|e| map_wx_error(e, "post-commit wx_can_execute failed"))?;
            Ok((staged_table, new_active_wx, revoked_old_wx))
        })();

        let (staged_table, new_active_wx, revoked_old_wx) = match post_map {
            Ok(ok) => ok,
            Err(err) => {
                self.mapper.unmap_rx(new_base);
                return Err(err);
            }
        };

        let preserved_caller_slots = self.dependent_caller_slots(slot_usize);

        // Atomic commit.
        self.core_table = staged_table;
        if let Some(wx_mut) = self.wx_slots.get_mut(slot_usize) {
            *wx_mut = new_active_wx;
        }
        self.revoked_wx_slots.push(revoked_old_wx);
        self.inclusive_stack_bytes = candidate_inclusive_stacks;

        let admitted_at = self.clock.now_nanos();
        if let Some(ts_mut) = self.admitted_at.get_mut(slot_usize) {
            *ts_mut = admitted_at;
        }
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.digest_to_slot.remove(&old_key);
        }
        self.digest_to_slot.insert(new_key, *dep_slot_index);
        self.slot_dep_masks = candidate_masks;
        self.stats.hot_swaps = self.stats.hot_swaps.saturating_add(1);

        let updated = self.core_table.slot(slot_usize).ok_or_else(|| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "swapped slot missing")
        })?;
        let mut response = self.build_admit_response(updated, admitted_at, false, true)?;
        response.generation = new_active_wx.generation();
        Ok(StoreLinkedWxHotSwapReceipt {
            response,
            new_active_wx,
            revoked_old_wx,
            early_cutoff: EXECD_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: None,
        })
    }

    /// Perform live zero-reproof callee hot-swap authorized by contravariant-input /
    /// covariant-output refinement subtyping (`check_refinement_subtyping_variance`), backed by
    /// Verus `wx_hotswap_core` + `check_hotswap_deps_survive` + `validate_nsto_dep_graph_acyclic`.
    ///
    /// Rejects any weakened variance or loosened bound fail-closed with
    /// `E_NSTO_SUBTYPE_VARIANCE_VIOLATION` and 100% atomic rollback!
    pub fn hot_swap_artifact_with_refinement_subtyping(
        &mut self,
        req: &StoreLinkedSubtypeHotSwapRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedWxHotSwapReceipt, Failure> {
        let res = self.hot_swap_artifact_subtype_inner(req, wx_port);
        if res.is_err() {
            self.stats.denials = self.stats.denials.saturating_add(1);
        }
        res
    }

    fn hot_swap_artifact_subtype_inner(
        &mut self,
        req: &StoreLinkedSubtypeHotSwapRequest,
        wx_port: &mut dyn ExecdWxTransitionPort,
    ) -> Result<StoreLinkedWxHotSwapReceipt, Failure> {
        let StoreLinkedSubtypeHotSwapRequest {
            dep_slot_index,
            expected_old_artifact_blake3,
            expected_new_artifact_blake3,
            new_nsto_bytes,
            new_callee_contract,
        } = req;
        let expected_old =
            decode_hex_32(expected_old_artifact_blake3, "expected_old_artifact_blake3")?;
        let expected_new =
            decode_hex_32(expected_new_artifact_blake3, "expected_new_artifact_blake3")?;

        if self.revoked_wx_slots.len() >= MAX_EXECD_REVOKED_WX_HISTORY {
            return Err(Failure::new(
                StoreLinkedPortError::WxRevokedHistoryFull.code(),
                "revoked WX slot history reached MAX_EXECD_REVOKED_WX_HISTORY",
            ));
        }

        let slot_usize = usize::try_from(*dep_slot_index).map_err(|_| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "dep_slot_index overflow")
        })?;
        let old_slot = self.core_table.slot(slot_usize).ok_or_else(|| {
            Failure::new(
                NstoErrorKind::InvalidBaseSlotIndex.code(),
                format!("ArtifactBaseTable slot {dep_slot_index} does not exist"),
            )
        })?;
        let old_wx = self.wx_slots.get(slot_usize).copied().ok_or_else(|| {
            Failure::new(
                NstoErrorKind::InvalidBaseSlotIndex.code(),
                format!("WX slot {dep_slot_index} missing"),
            )
        })?;
        let old_contract = self
            .callee_contracts
            .get(slot_usize)
            .and_then(|c| c.as_ref())
            .ok_or_else(|| {
                Failure::new(
                    StoreLinkedPortError::RefinementContractMissing.code(),
                    format!("slot {dep_slot_index} has no registered RefinementCalleeContract"),
                )
            })?;

        let old_key = old_slot.artifact().artifact_blake3();
        let prev_gen = old_wx.generation();
        if !ct_root_eq(&old_key, &expected_old) {
            return Err(Failure::new(
                StoreLinkedPortError::HotswapOldPinMismatch.code(),
                "slot artifact_blake3 disagrees with expected_old_artifact_blake3",
            ));
        }

        // 1. Contravariant-input / covariant-output refinement subtyping variance & ABI verification!
        Self::verify_subtype_abi_compatible(old_contract, new_callee_contract)?;
        let cert = check_refinement_subtyping_variance(old_contract, new_callee_contract).map_err(
            |e| {
                Failure::new(
                    StoreLinkedPortError::SubtypeVarianceViolation.code(),
                    e.message,
                )
            },
        )?;
        let old_exports_cid = old_slot
            .artifact()
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), &cert.old_contract_id()));
        if !old_exports_cid {
            return Err(Failure::new(
                NstoErrorKind::HotswapContractMismatch.code(),
                "active slot .nsto does not export RefinementUpgradeCertificate.old_contract_id",
            ));
        }

        // 2. Parse & verify candidate .nsto binary and entry bindings.
        let new_artifact =
            parse_and_verify_nsto_with_pins(new_nsto_bytes, Some(&expected_new), None, None)
                .map_err(map_nsto_error)?;
        if new_artifact.isa() != old_slot.artifact().isa() {
            return Err(Failure::new(
                NstoErrorKind::HotswapIsaMismatch.code(),
                "subtype hot-swap ISA mismatch",
            ));
        }
        let exports_new_cid = new_artifact
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), &cert.new_contract_id()));
        if !exports_new_cid {
            return Err(Failure::new(
                NstoErrorKind::HotswapContractMismatch.code(),
                "candidate .nsto does not export RefinementUpgradeCertificate.new_contract_id",
            ));
        }
        if new_artifact.entry_count() < old_slot.artifact().entry_count() {
            return Err(Failure::new(
                NstoErrorKind::HotswapEntryCountShrank.code(),
                "subtype hot-swap shrank exported entry count",
            ));
        }
        for (old_e, new_e) in old_slot
            .artifact()
            .entries()
            .iter()
            .zip(new_artifact.entries().iter())
        {
            if (new_e.cap_mask() & !old_e.cap_mask()) != 0 {
                return Err(Failure::new(
                    NstoErrorKind::HotswapCapEscalation.code(),
                    "subtype hot-swap escalated capability mask",
                ));
            }
            if new_e.stack_bound_bytes() > old_e.stack_bound_bytes()
                || u64::from(new_e.stack_bound_bytes()) > new_callee_contract.max_stack_bytes
            {
                return Err(Failure::new(
                    StoreLinkedPortError::SubtypeVarianceViolation.code(),
                    "subtype hot-swap widened stack_bound_bytes",
                ));
            }
        }

        let new_key = new_artifact.artifact_blake3();
        if let Some(&existing_slot) = self.digest_to_slot.get(&new_key) {
            if existing_slot != *dep_slot_index {
                return Err(Failure::new(
                    StoreLinkedPortError::HotswapDuplicateArtifact.code(),
                    format!(
                        "subtype hot-swap target artifact already admitted at slot {existing_slot}"
                    ),
                ));
            }
        }

        // 3. Verus non-self-eviction, global DAG acyclicity, and non-widening inclusive stack!
        if matches!(self.dep_policy, DepAdmissionPolicy::RequireDepsAdmitted) {
            let table_slots: Vec<[u8; 32]> = self
                .core_table
                .slots()
                .iter()
                .map(|s| s.artifact().artifact_blake3())
                .collect();
            check_hotswap_deps_survive(
                slot_usize,
                old_key,
                new_key,
                new_artifact.deps(),
                &table_slots,
            )
            .map_err(|_| {
                Failure::new(
                    StoreLinkedPortError::DepNotAdmitted.code(),
                    "subtype hot-swap dependency not admitted or evicted",
                )
            })?;
        }
        let num_nodes = self.core_table.len();
        let candidate_masks =
            self.compute_candidate_dep_masks_for_hotswap(slot_usize, old_key, &new_artifact);
        Self::validate_dep_graph_acyclic_masks(num_nodes, &candidate_masks)?;

        let old_inclusive_stack = self
            .inclusive_stack_bytes
            .get(slot_usize)
            .copied()
            .unwrap_or_else(|| Self::artifact_own_max_stack(old_slot.artifact()));
        let mut own_stacks: Vec<u64> = Vec::with_capacity(num_nodes);
        for (idx, s) in self.core_table.slots().iter().enumerate() {
            if idx == slot_usize {
                own_stacks.push(Self::artifact_own_max_stack(&new_artifact));
            } else {
                own_stacks.push(Self::artifact_own_max_stack(s.artifact()));
            }
        }
        let candidate_inclusive_stacks =
            Self::compute_candidate_inclusive_stacks(num_nodes, &own_stacks, &candidate_masks)?;
        if candidate_inclusive_stacks[slot_usize] > old_inclusive_stack {
            return Err(Failure::new(
                NstoErrorKind::HotswapStackWidened.code(),
                format!(
                    "subtype hot-swap widened transitive inclusive_stack_bytes ({} > {})",
                    candidate_inclusive_stacks[slot_usize], old_inclusive_stack
                ),
            ));
        }

        // 4. Verus generation monotonicity + pre-map staging/tail-padding/hash verification.
        let next_gen = prev_gen.checked_add(1u64).ok_or_else(|| {
            Failure::new(NstoErrorKind::LayoutOverflow.code(), "generation overflow")
        })?;
        noble_pcc_core::execd_slot_core::verify_slot_generation_monotone(prev_gen, next_gen)
            .map_err(|_| {
                Failure::new(
                    NstoErrorKind::LayoutOverflow.code(),
                    "subtype hot-swap generation counter failed Verus monotonicity check",
                )
            })?;
        let (staged_buf, num_pages, code_len_u64) =
            Self::prepare_verified_staged_code(&new_artifact, next_gen, wx_port)?;
        let code_len = new_artifact.code_bytes().len();

        // Map strictly from verified staged buffer; unmap on ANY subsequent error!
        let new_base = self
            .mapper
            .map_immutable_rx(&new_key, &staged_buf[..code_len])?;

        // 5. Preserve ALL sibling & target ArtifactBaseTableCore generations via
        //    `hot_swap_artifact_subtype` (NEVER reset via `ArtifactBaseTableCore::new()`!),
        //    verify Verus W^X disjointness, and complete `wx_hotswap_core` lifecycle!
        let post_map = (|| -> Result<(ArtifactBaseTableCore, WxPageSlot, WxPageSlot), Failure> {
            let mut staged_table = self.core_table.clone();
            let _table_next_gen = staged_table
                .hot_swap_artifact_subtype(
                    slot_usize,
                    new_base.as_u64(),
                    new_artifact.clone(),
                    &cert.old_contract_id(),
                    &cert.new_contract_id(),
                )
                .map_err(map_nsto_error)?;
            let ready_wx = self.seal_and_flush_mapped_wx(
                new_base.as_u64(),
                num_pages,
                code_len_u64,
                next_gen,
                wx_port,
            )?;
            wx_port.on_before_commit(old_wx, ready_wx)?;
            let (new_active_wx, revoked_old_wx) = wx_commit_hotswap(old_wx, ready_wx)
                .map_err(|e| map_wx_error(e, "subtype wx_commit_hotswap failed"))?;
            wx_can_execute(new_active_wx)
                .map_err(|e| map_wx_error(e, "subtype post-commit wx_can_execute failed"))?;
            Ok((staged_table, new_active_wx, revoked_old_wx))
        })();

        let (staged_table, new_active_wx, revoked_old_wx) = match post_map {
            Ok(ok) => ok,
            Err(err) => {
                self.mapper.unmap_rx(new_base);
                return Err(err);
            }
        };

        let preserved_caller_slots = self.dependent_caller_slots(slot_usize);

        // Atomic commit.
        self.core_table = staged_table;
        if let Some(wx_mut) = self.wx_slots.get_mut(slot_usize) {
            *wx_mut = new_active_wx;
        }
        self.revoked_wx_slots.push(revoked_old_wx);
        self.inclusive_stack_bytes = candidate_inclusive_stacks;
        if let Some(c_mut) = self.callee_contracts.get_mut(slot_usize) {
            *c_mut = Some(new_callee_contract.clone());
        }
        let admitted_at = self.clock.now_nanos();
        if let Some(ts_mut) = self.admitted_at.get_mut(slot_usize) {
            *ts_mut = admitted_at;
        }
        if !ct_root_eq(&old_key, &new_key) {
            let _ = self.digest_to_slot.remove(&old_key);
        }
        self.digest_to_slot.insert(new_key, *dep_slot_index);
        self.slot_dep_masks = candidate_masks;
        self.stats.hot_swaps = self.stats.hot_swaps.saturating_add(1);

        let updated = self.core_table.slot(slot_usize).ok_or_else(|| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "swapped slot missing")
        })?;
        let mut response = self.build_admit_response(updated, admitted_at, false, true)?;
        response.generation = new_active_wx.generation();
        Ok(StoreLinkedWxHotSwapReceipt {
            response,
            new_active_wx,
            revoked_old_wx,
            early_cutoff: EXECD_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
            preserved_caller_slots,
            upgrade_cert_blake3: Some(cert.certificate_blake3()),
        })
    }
}

impl<M: StoreLinkedRxMapperPort, C: MonotonicClockPort> StoreLinkedBaseTablePort
    for StoreLinkedBaseTableEngine<M, C>
{
    fn admit_artifact(
        &mut self,
        req: &StoreLinkedAdmitRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let mut wx_port = DefaultExecdWxTransitionPort;
        self.admit_artifact_with_wx_port(req, &mut wx_port)
    }

    fn hot_swap_artifact(
        &mut self,
        req: &StoreLinkedHotSwapRequest,
    ) -> Result<StoreLinkedAdmitResponse, Failure> {
        let mut wx_port = DefaultExecdWxTransitionPort;
        self.hot_swap_artifact_with_wx_port(req, &mut wx_port)
            .map(|r| r.response)
    }

    fn lookup_slot(&self, dep_slot_index: u32) -> Option<BaseSlotView> {
        let idx = usize::try_from(dep_slot_index).ok()?;
        let slot = self.core_table.slot(idx)?;
        let ts = *self.admitted_at.get(idx)?;
        let mut view = slot_to_view(slot, ts).ok()?;
        if let Some(wx) = self.wx_slots.get(idx) {
            view.generation = wx.generation();
        }
        Some(view)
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
        let slot_usize = usize::try_from(dep_slot_index).map_err(|_| {
            Failure::new(NstoErrorKind::InvalidBaseSlotIndex.code(), "dep_slot_index overflow")
        })?;
        if let Some(&wx) = self.wx_slots.get(slot_usize) {
            wx_can_execute(wx)
                .map_err(|e| map_wx_error(e, "resolve_trampoline_addr wx_can_execute failed"))?;
        }
        self.core_table
            .resolve_slot_address(slot_usize, entry_slot_index)
            .map_err(map_nsto_error)
    }

    fn table_blake3(&self) -> [u8; 32] {
        self.core_table.table_blake3()
    }

    fn slot_count(&self) -> usize {
        self.core_table.len()
    }

    fn stats(&self) -> StoreLinkedTableStats {
        self.stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ports::FixedMonotonicClock;
    use noble_verify_core::store_linked::{build_nsto_bytes, NstoDepRecord, NstoEntrySpec};

    fn make_x86_nsto(contract_tag: u8, body_byte: u8, deps: &[([u8; 32], u8)]) -> Vec<u8> {
        let dep_recs: Vec<NstoDepRecord> = deps
            .iter()
            .map(|&(art_b3, abi_tag)| NstoDepRecord {
                dep_artifact_blake3: art_b3,
                dep_abi_id: [abi_tag; 32],
            })
            .collect();
        let entry = NstoEntrySpec {
            contract_id: [contract_tag; 32],
            body: alloc::vec![0xB8, body_byte, 0x00, 0x00, 0x00, 0xC3],
            stack_bound_bytes: 64,
            cap_mask: 0x01,
        };
        build_nsto_bytes(CoreNstoIsa::X86_64Baseline, &dep_recs, &[entry]).expect("build NSTO")
    }

    #[test]
    fn hotswap_rejects_two_slot_mutual_cycle_fail_closed() {
        let mapper = DeterministicArenaRxMapper::new(0x4000_0000, 64 * 4096).expect("arena");
        let clock = FixedMonotonicClock::new(MonotonicNanos::new(100));
        let mut engine =
            StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::RequireDepsAdmitted);

        // Slot 0: artifact A0 (no deps)
        let a0_bytes = make_x86_nsto(0x11, 0x01, &[]);
        let a0_b3 = compute_nsto_artifact_blake3(&a0_bytes);
        let r0 = engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&a0_b3),
                nsto_bytes: a0_bytes,
            })
            .expect("admit slot 0");
        assert_eq!(r0.dep_slot_index, 0);

        // Slot 1: artifact B depending on slot 0 (A0) -> DAG: 1 -> 0 (acyclic)
        let b_bytes = make_x86_nsto(0x22, 0x02, &[(a0_b3, 0xA0)]);
        let b_b3 = compute_nsto_artifact_blake3(&b_bytes);
        let r1 = engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&b_b3),
                nsto_bytes: b_bytes,
            })
            .expect("admit slot 1");
        assert_eq!(r1.dep_slot_index, 1);

        let table_before = engine.table_blake3();
        let maps_before = engine.mapper().map_invocations();

        // Attempt to hot-swap slot 0 (A0 -> A1) where A1 depends on slot 1 (B):
        // forms mutual cycle slot 0 <-> slot 1!
        let a1_cycle_bytes = make_x86_nsto(0x11, 0x03, &[(b_b3, 0xB0)]);
        let a1_cycle_b3 = compute_nsto_artifact_blake3(&a1_cycle_bytes);
        let err = engine
            .hot_swap_artifact(&StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: encode_hex_32(&a0_b3),
                expected_new_artifact_blake3: encode_hex_32(&a1_cycle_b3),
                new_nsto_bytes: a1_cycle_bytes,
            })
            .expect_err("2-slot mutual cycle MUST be rejected fail-closed");

        assert_eq!(err.code(), StoreLinkedPortError::DepGraphCycle.code());
        assert_eq!(
            engine.table_blake3(),
            table_before,
            "rejected cyclic hot-swap must not mutate ArtifactBaseTable"
        );
        assert_eq!(
            engine.mapper().map_invocations(),
            maps_before,
            "rejected cyclic hot-swap must not allocate RX pages"
        );
        assert_eq!(engine.stats().denials, 1);
        assert_eq!(engine.stats().hot_swaps, 0);

        // Positive control: acyclic hot-swap of slot 0 (A0 -> A1_ok with no deps) succeeds!
        let a1_ok_bytes = make_x86_nsto(0x11, 0x04, &[]);
        let a1_ok_b3 = compute_nsto_artifact_blake3(&a1_ok_bytes);
        let swapped = engine
            .hot_swap_artifact(&StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: encode_hex_32(&a0_b3),
                expected_new_artifact_blake3: encode_hex_32(&a1_ok_b3),
                new_nsto_bytes: a1_ok_bytes,
            })
            .expect("acyclic hot-swap must succeed");
        assert_eq!(swapped.dep_slot_index, 0);
        assert!(swapped.hot_swapped);
    }

    #[test]
    fn hotswap_rejects_two_slot_cycle_under_allow_unresolved_deps() {
        let mapper = DeterministicArenaRxMapper::new(0x5000_0000, 64 * 4096).expect("arena");
        let clock = FixedMonotonicClock::new(MonotonicNanos::new(200));
        let mut engine =
            StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::AllowUnresolvedDeps);

        let a0_bytes = make_x86_nsto(0x31, 0x01, &[]);
        let a0_b3 = compute_nsto_artifact_blake3(&a0_bytes);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&a0_b3),
                nsto_bytes: a0_bytes,
            })
            .expect("admit slot 0");

        let b_bytes = make_x86_nsto(0x32, 0x02, &[(a0_b3, 0xC0)]);
        let b_b3 = compute_nsto_artifact_blake3(&b_bytes);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&b_b3),
                nsto_bytes: b_bytes,
            })
            .expect("admit slot 1");

        let a1_cycle_bytes = make_x86_nsto(0x31, 0x03, &[(b_b3, 0xD0)]);
        let a1_cycle_b3 = compute_nsto_artifact_blake3(&a1_cycle_bytes);
        let err = engine
            .hot_swap_artifact(&StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: encode_hex_32(&a0_b3),
                expected_new_artifact_blake3: encode_hex_32(&a1_cycle_b3),
                new_nsto_bytes: a1_cycle_bytes,
            })
            .expect_err("2-slot mutual cycle MUST be rejected even under AllowUnresolvedDeps");
        assert_eq!(err.code(), StoreLinkedPortError::DepGraphCycle.code());
    }

    #[test]
    fn verus_slot_recovery_integrity_rejects_tampered_layout_and_receipt_digests() {
        use noble_pcc_core::execd_slot_core::{
            validate_slot_recovery_integrity, SlotRecoveryDigestCheck, SlotRecoveryError,
        };

        let base = SlotRecoveryDigestCheck {
            artifact_len: 8192,
            max_artifact_bytes: 16 * 1024 * 1024,
            declared_artifact_blake3: [0xAAu8; 32],
            actual_artifact_blake3: [0xAAu8; 32],
            layout_has_fragment_binding: false,
            declared_layout_binding_blake3: [0xBBu8; 32],
            recomputed_no_frag_layout_blake3: [0xBBu8; 32],
            declared_slot_receipt_blake3: [0xCCu8; 32],
            recomputed_slot_receipt_blake3: [0xCCu8; 32],
        };
        assert_eq!(validate_slot_recovery_integrity(&base), Ok(()));

        // Tampered layout_binding_blake3 MUST be rejected
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                declared_layout_binding_blake3: [0xBDu8; 32],
                ..base
            }),
            Err(SlotRecoveryError::LayoutBindingMismatch)
        );
        // Tampered slot_receipt_blake3 MUST be rejected
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                declared_slot_receipt_blake3: [0xCDu8; 32],
                ..base
            }),
            Err(SlotRecoveryError::SlotReceiptMismatch)
        );
        // Fragment-bound layout aliasing no-fragment digest MUST be rejected
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                layout_has_fragment_binding: true,
                ..base
            }),
            Err(SlotRecoveryError::FragmentBindingIndistinguishable)
        );
    }

    fn make_x86_nsto_with_stack(
        contract_id: [u8; 32],
        body_byte: u8,
        stack_bound_bytes: u32,
        deps: &[([u8; 32], u8)],
    ) -> Vec<u8> {
        let dep_recs: Vec<NstoDepRecord> = deps
            .iter()
            .map(|&(art_b3, abi_tag)| NstoDepRecord {
                dep_artifact_blake3: art_b3,
                dep_abi_id: [abi_tag; 32],
            })
            .collect();
        let entry = NstoEntrySpec {
            contract_id,
            body: alloc::vec![0xB8, body_byte, 0x00, 0x00, 0x00, 0xC3],
            stack_bound_bytes,
            cap_mask: 0x01,
        };
        build_nsto_bytes(CoreNstoIsa::X86_64Baseline, &dep_recs, &[entry]).expect("build NSTO")
    }

    #[test]
    fn neg_p0_4_execd_transitive_inclusive_stack_widening_rejected_fail_closed() {
        let mapper = DeterministicArenaRxMapper::new(0x7000_0000, 64 * 4096).expect("arena");
        let clock = FixedMonotonicClock::new(MonotonicNanos::new(300));
        let mut engine =
            StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::RequireDepsAdmitted);

        // Slot 0: leaf (128B own stack, no deps -> inclusive = 128B)
        let leaf_v1 = make_x86_nsto_with_stack([0x41; 32], 0x01, 128, &[]);
        let leaf_v1_b3 = compute_nsto_artifact_blake3(&leaf_v1);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&leaf_v1_b3),
                nsto_bytes: leaf_v1,
            })
            .expect("admit leaf");
        assert_eq!(engine.slot_inclusive_stack_bytes(0), Some(128));

        // Slot 1: heavy helper (1000B own stack, no deps -> inclusive = 1000B)
        let heavy = make_x86_nsto_with_stack([0x42; 32], 0x02, 1000, &[]);
        let heavy_b3 = compute_nsto_artifact_blake3(&heavy);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&heavy_b3),
                nsto_bytes: heavy,
            })
            .expect("admit heavy");
        assert_eq!(engine.slot_inclusive_stack_bytes(1), Some(1000));

        let maps_before = engine.mapper().map_invocations();

        // Exploit: hot-swap leaf (128B) with leaf_v2 (64B own stack, depends on heavy 1000B -> 1064B inclusive > 128B)!
        let leaf_v2 = make_x86_nsto_with_stack([0x41; 32], 0x03, 64, &[(heavy_b3, 0xAA)]);
        let leaf_v2_b3 = compute_nsto_artifact_blake3(&leaf_v2);
        let err = engine
            .hot_swap_artifact(&StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: encode_hex_32(&leaf_v1_b3),
                expected_new_artifact_blake3: encode_hex_32(&leaf_v2_b3),
                new_nsto_bytes: leaf_v2,
            })
            .expect_err("transitive inclusive stack widening 128B -> 64B+1000B MUST be rejected");
        assert_eq!(err.code(), NstoErrorKind::HotswapStackWidened.code());
        assert_eq!(engine.mapper().map_invocations(), maps_before);
        assert_eq!(engine.slot_inclusive_stack_bytes(0), Some(128));
    }

    #[test]
    fn neg_p1_1_execd_subtype_preserves_core_generations_checks_tail_padding_and_unmaps_on_rollback()
    {
        use alloc::collections::BTreeSet;
        use noble_verify_core::vcgen_refine_pipeline::refinements::{
            canonicalize_refinement_type, CanonicalRefinedType, RefinePrimType,
        };

        let refined_u64 = |pred: &str| -> CanonicalRefinedType {
            canonicalize_refinement_type(RefinePrimType::U64, pred, Some("self"), &BTreeSet::new())
                .expect("canonicalize refinement")
        };

        struct TailTamperWxPort;
        impl ExecdWxTransitionPort for TailTamperWxPort {
            fn on_stage_copy(
                &mut self,
                _slot: WxPageSlot,
                staged_code: &mut Vec<u8>,
            ) -> Result<(), Failure> {
                if let Some(last) = staged_code.last_mut() {
                    *last = 0x90; // Non-zero, non-INT3 tail byte!
                }
                Ok(())
            }
        }

        struct SkipTlbWxPort;
        impl ExecdWxTransitionPort for SkipTlbWxPort {
            fn on_flush_tlb(&mut self, sealed: WxPageSlot) -> Result<WxPageSlot, Failure> {
                Ok(sealed)
            }
        }

        let mapper = DeterministicArenaRxMapper::new(0x7800_0000, 64 * 4096).expect("arena");
        let clock = FixedMonotonicClock::new(MonotonicNanos::new(400));
        let mut engine =
            StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::RequireDepsAdmitted);
        let mut ok_wx = DefaultExecdWxTransitionPort;

        let c_old = RefinementCalleeContract {
            param_types: alloc::vec![refined_u64("self <= 1024")],
            return_type: refined_u64("self <= 4096"),
            max_stack_bytes: 128,
            max_insn_bound: 100,
        };
        let cid_old = c_old.canonical_contract_id().expect("cid_old");
        let s0_v1 = make_x86_nsto_with_stack(cid_old, 0x01, 128, &[]);
        let s0_v1_b3 = compute_nsto_artifact_blake3(&s0_v1);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&s0_v1_b3),
                nsto_bytes: s0_v1,
            })
            .expect("admit slot 0");
        engine
            .register_slot_refinement_contract(0, c_old.clone())
            .expect("register slot 0 contract");

        // Slot 1: sibling bumped to core generation 2 via regular hot-swap.
        let s1_v1 = make_x86_nsto_with_stack([0x55; 32], 0x10, 64, &[]);
        let s1_v1_b3 = compute_nsto_artifact_blake3(&s1_v1);
        engine
            .admit_artifact(&StoreLinkedAdmitRequest {
                expected_artifact_blake3: encode_hex_32(&s1_v1_b3),
                nsto_bytes: s1_v1,
            })
            .expect("admit slot 1");
        let s1_v2 = make_x86_nsto_with_stack([0x55; 32], 0x11, 64, &[]);
        let s1_v2_b3 = compute_nsto_artifact_blake3(&s1_v2);
        engine
            .hot_swap_artifact(&StoreLinkedHotSwapRequest {
                dep_slot_index: 1,
                expected_old_artifact_blake3: encode_hex_32(&s1_v1_b3),
                expected_new_artifact_blake3: encode_hex_32(&s1_v2_b3),
                new_nsto_bytes: s1_v2,
            })
            .expect("bump slot 1 to gen 2");
        assert_eq!(engine.core_slot_generation(1), Some(2));

        // Tail padding tamper MUST fail closed BEFORE map_immutable_rx!
        let c_new = RefinementCalleeContract {
            param_types: alloc::vec![refined_u64("self <= 2048")],
            return_type: refined_u64("self <= 2048"),
            max_stack_bytes: 96,
            max_insn_bound: 80,
        };
        let cid_new = c_new.canonical_contract_id().expect("cid_new");
        let s0_v2 = make_x86_nsto_with_stack(cid_new, 0x02, 96, &[]);
        let s0_v2_b3 = compute_nsto_artifact_blake3(&s0_v2);
        let maps_before_tamper = engine.mapper().map_invocations();
        let err_tail = engine
            .hot_swap_artifact_with_refinement_subtyping(
                &StoreLinkedSubtypeHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: encode_hex_32(&s0_v1_b3),
                    expected_new_artifact_blake3: encode_hex_32(&s0_v2_b3),
                    new_nsto_bytes: s0_v2.clone(),
                    new_callee_contract: c_new.clone(),
                },
                &mut TailTamperWxPort,
            )
            .expect_err("non-zero/non-INT3 tail padding MUST fail closed");
        assert_eq!(err_tail.code(), StoreLinkedPortError::WxTailPaddingTampered.code());
        assert_eq!(engine.mapper().map_invocations(), maps_before_tamper);

        // Post-map failure (SkipTlb) MUST invoke `unmap_rx` to reclaim mapped page!
        let unmaps_before = engine.mapper().unmap_invocations();
        let err_tlb = engine
            .hot_swap_artifact_with_refinement_subtyping(
                &StoreLinkedSubtypeHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: encode_hex_32(&s0_v1_b3),
                    expected_new_artifact_blake3: encode_hex_32(&s0_v2_b3),
                    new_nsto_bytes: s0_v2.clone(),
                    new_callee_contract: c_new.clone(),
                },
                &mut SkipTlbWxPort,
            )
            .expect_err("unflushed TLB MUST fail closed and unmap");
        assert_eq!(err_tlb.code(), StoreLinkedPortError::WxTlbNotFlushed.code());
        assert_eq!(engine.mapper().unmap_invocations(), unmaps_before + 1);

        // Valid subtype hot-swap on slot 0 MUST bump slot 0 core gen 1->2 AND preserve slot 1 core gen == 2!
        let swapped = engine
            .hot_swap_artifact_with_refinement_subtyping(
                &StoreLinkedSubtypeHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: encode_hex_32(&s0_v1_b3),
                    expected_new_artifact_blake3: encode_hex_32(&s0_v2_b3),
                    new_nsto_bytes: s0_v2,
                    new_callee_contract: c_new,
                },
                &mut ok_wx,
            )
            .expect("valid subtype hot-swap succeeds");
        assert_eq!(swapped.new_active_wx().generation(), 2);
        assert_eq!(engine.core_slot_generation(0), Some(2));
        assert_eq!(
            engine.core_slot_generation(1),
            Some(2),
            "sibling slot 1 ArtifactBaseTableCore generation MUST NOT reset to 1!"
        );
    }
}
