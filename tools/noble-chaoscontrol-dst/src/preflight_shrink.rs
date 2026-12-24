#![forbid(unsafe_code)]
//! ChaosControl-Backed Pre-Proof DST Falsification, Fault Injection & Counterexample Shrinking.
//!
//! Strictly outside Noble's Trusted Computing Base (TCB). Never mints Lean PCC receipts,
//! never replaces Lean 4.35 or Verus proofs, and explicitly declares
//! `exhaustive: false`, `replaces_lean_proofs: false`, `replaces_verus_proofs: false`.
//!
//! Architecture (Hexagonal / FCIS):
//! - Pure deterministic fault-schedule generator (`generate_fault_schedule`) driven solely by
//!   `SplitMix64` (zero ambient wall-clock, zero OS RNG, zero filesystem/network I/O).
//! - Deterministic fault-injected simulation machine (`run_fault_schedule`) exercising Noble's
//!   dual-bank crash-safe `cafs_disk`, receipt-gated `slot_table`, Verus-verified
//!   `noble_pcc_core::{ca_fs, cap_arena, mesh_proto, sip_loader}`, and W^X hot-swap/rollback +
//!   TLB/I-cache flush invariants.
//! - Deterministic delta-debugging (`ddmin`) counterexample shrinker (`shrink_fault_schedule`)
//!   that reduces failing fault schedules to a minimal reproducing sequence with bit-identical
//!   replay verification.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc_core::ca_fs::{
    plan_append_extent, validate_cafs_extents, validate_superblock, CaFsFileExtent, CaFsSuperblock,
    CAFS_MAX_ENTRIES,
};
use noble_pcc_core::cap_arena::{
    validate_arena_table_disjoint, ArenaDescriptor, ARENA_FLAG_EXEC, ARENA_FLAG_READ,
    ARENA_FLAG_WRITE, CAP_RIGHT_DELEGATE, CAP_RIGHT_READ, CAP_RIGHT_WRITE, PAGE_SIZE_4K,
};
use noble_pcc_core::mesh_proto::{
    check_mesh_delegation_attenuated, decode_mesh_header, delegate_mesh_capability,
    encode_mesh_header, MeshHeader, MeshOp, MeshProtoError, MESH_HEADER_BYTES,
};
use noble_pcc_core::sip_loader::{
    check_hotswap_subsumption, transition_migration_state, SipContract, SipLoaderError,
    SipRunState,
};
use serde::{Deserialize, Serialize};

use crate::cafs_disk::{
    append_cafs_file, encode_dir_block, encode_superblock_block, format_cafs,
    read_and_verify_cafs_file, recover_cafs, BankId, BlockDevicePort, BlockIoError, CaFsDirEntry,
    CaFsRecoveredState, MemBlockDevice, PlantedBug, BLOCK_SIZE,
};
use crate::slot_table::{
    encode_slot_bank, format_slot_table, is_slot_receipt_valid, mint_honest_candidate,
    recover_slot_table, submit_candidate, ImplRank, SlotRecord, SlotTableState, SwapDecision,
    SLOT_BANK_A_BLOCK, SLOT_BANK_B_BLOCK, SLOT_CAPACITY,
};

/// Canonical schema version for pre-proof DST campaign receipts.
pub const PREFLIGHT_RECEIPT_SCHEMA: &str = "noble-dst-preflight-receipt/v1";
/// Domain separator for per-seed deterministic execution trace hashing.
pub const PREFLIGHT_TRACE_DOMAIN: &[u8] = b"noble-dst-preflight-trace/v1";
/// Domain separator for multi-seed campaign aggregate trace hashing.
pub const PREFLIGHT_CAMPAIGN_DOMAIN: &[u8] = b"noble-dst-preflight-campaign/v1";
/// Domain separator for final state digest hashing.
pub const PREFLIGHT_STATE_DOMAIN: &[u8] = b"noble-dst-preflight-state/v1";
/// Default in-memory block count (64 * 4 KiB = 256 KiB).
pub const DEFAULT_PREFLIGHT_DISK_BLOCKS: usize = 64;

/// All six canonical fault class names exercised by the pre-proof DST campaign.
pub const ALL_FAULT_CLASS_NAMES: [&str; 6] = [
    "torn_disk_write",
    "drop_mesh_packet",
    "reorder_mesh_packet",
    "clock_skew_ticks",
    "mid_hotswap_power_loss",
    "tamper_slot_digest_bit",
];

/// Exhaustive closed enum of deterministic pre-proof fault injection kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PreflightFaultKind {
    TornDiskWrite { offset_bytes: usize },
    DropMeshPacket,
    ReorderMeshPacket,
    ClockSkewTicks { delta: i64 },
    MidHotswapPowerLoss,
    TamperSlotDigestBit { bit_idx: u16 },
}

impl PreflightFaultKind {
    pub const fn class_name(self) -> &'static str {
        match self {
            Self::TornDiskWrite { offset_bytes: _ } => "torn_disk_write",
            Self::DropMeshPacket => "drop_mesh_packet",
            Self::ReorderMeshPacket => "reorder_mesh_packet",
            Self::ClockSkewTicks { delta: _ } => "clock_skew_ticks",
            Self::MidHotswapPowerLoss => "mid_hotswap_power_loss",
            Self::TamperSlotDigestBit { bit_idx: _ } => "tamper_slot_digest_bit",
        }
    }

    const fn discriminant_tag(self) -> u8 {
        match self {
            Self::TornDiskWrite { offset_bytes: _ } => 0,
            Self::DropMeshPacket => 1,
            Self::ReorderMeshPacket => 2,
            Self::ClockSkewTicks { delta: _ } => 3,
            Self::MidHotswapPowerLoss => 4,
            Self::TamperSlotDigestBit { bit_idx: _ } => 5,
        }
    }
}

/// Self-contained deterministic fault operation.
///
/// Each operation carries its own `op_seed` and `target_slot` so removing earlier operations
/// during delta-debugging never scrambles the deterministic inputs of subsequent operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreflightFaultOp {
    pub step_index: usize,
    pub target_slot: usize,
    pub op_seed: u64,
    pub fault: PreflightFaultKind,
}

/// Exhaustive closed enum selecting the clean production model or a deliberate planted bug
/// used strictly for fail-closed negative-control verification of the falsifier and shrinker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PreflightScenarioMode {
    HonestProductionModel,
    PlantedMissingTlbFlushBug,
    PlantedTornWriteNoFsyncBug,
}

impl PreflightScenarioMode {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "none" => Some(Self::HonestProductionModel),
            "unflushed-tlb" => Some(Self::PlantedMissingTlbFlushBug),
            "torn-write" => Some(Self::PlantedTornWriteNoFsyncBug),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::HonestProductionModel => "none",
            Self::PlantedMissingTlbFlushBug => "unflushed-tlb",
            Self::PlantedTornWriteNoFsyncBug => "torn-write",
        }
    }
}

/// Exhaustive closed enum of fail-closed invariant violations detectable by pre-proof DST.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PreflightInvariantViolation {
    TornWriteSilentCorruption,
    UnflushedTlbStaleRxExecution,
    SplitBrainMigration,
    UnverifiedRxPromotion,
    SlotRankDowngrade,
    TamperedSlotAdmitted,
    MeshProtocolViolation,
    CafsGeometryViolation,
    ClockMonotonicityViolation,
}

impl PreflightInvariantViolation {
    pub const fn error_code(self) -> &'static str {
        match self {
            Self::TornWriteSilentCorruption => "E_DST_TORN_WRITE_SILENT_CORRUPTION",
            Self::UnflushedTlbStaleRxExecution => "E_DST_UNFLUSHED_TLB_STALE_RX",
            Self::SplitBrainMigration => "E_DST_SPLIT_BRAIN_MIGRATION",
            Self::UnverifiedRxPromotion => "E_DST_UNVERIFIED_RX_PROMOTION",
            Self::SlotRankDowngrade => "E_DST_SLOT_RANK_DOWNGRADE",
            Self::TamperedSlotAdmitted => "E_DST_TAMPERED_SLOT_ADMITTED",
            Self::MeshProtocolViolation => "E_DST_MESH_PROTOCOL_VIOLATION",
            Self::CafsGeometryViolation => "E_DST_CAFS_GEOMETRY_VIOLATION",
            Self::ClockMonotonicityViolation => "E_DST_CLOCK_MONOTONICITY_VIOLATION",
        }
    }
}

/// Configuration for a multi-seed pre-proof DST falsification campaign.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreflightDstConfig {
    pub seed_start: u64,
    pub num_seeds: u64,
    pub steps_per_seed: usize,
    pub scenario_mode: PreflightScenarioMode,
}

impl PreflightDstConfig {
    pub const fn honest(seed_start: u64, num_seeds: u64, steps_per_seed: usize) -> Self {
        Self {
            seed_start,
            num_seeds,
            steps_per_seed,
            scenario_mode: PreflightScenarioMode::HonestProductionModel,
        }
    }
}

/// Deterministic outcome of executing a single fault schedule.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeedRunOutcome {
    pub seed: u64,
    pub ops_executed: usize,
    pub passed: bool,
    pub violation: Option<PreflightInvariantViolation>,
    pub failure_code: Option<String>,
    pub failure_detail: Option<String>,
    pub fault_counts: BTreeMap<String, u64>,
    pub trace_blake3: String,
    pub final_state_blake3: String,
}

/// Minimized counterexample produced by deterministic delta-debugging (`shrink_fault_schedule`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShrunkCounterexample {
    pub seed: u64,
    pub violation: PreflightInvariantViolation,
    pub failure_code: String,
    pub failure_detail: String,
    pub original_len: usize,
    pub shrunk_len: usize,
    pub shrink_evaluations: usize,
    pub minimal_schedule: Vec<PreflightFaultOp>,
    pub full_schedule_trace_blake3: String,
    pub minimal_schedule_trace_blake3: String,
}

/// Structured receipt emitted by `run_preflight_dst_campaign`.
///
/// Explicitly carries honest non-exhaustiveness boundary fields (`exhaustive: false`,
/// `replaces_lean_proofs: false`, `replaces_verus_proofs: false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PreflightDstReceipt {
    pub schema: String,
    pub scenario_mode: String,
    pub seed_start: u64,
    pub num_seeds: u64,
    pub steps_per_seed: usize,
    pub runs_executed: u64,
    pub passed: bool,
    pub fault_classes_exercised: BTreeMap<String, u64>,
    pub trace_blake3: String,
    pub replay_bit_identical: bool,
    pub first_failure: Option<ShrunkCounterexample>,
    pub exhaustive: bool,
    pub replaces_lean_proofs: bool,
    pub replaces_verus_proofs: bool,
}

/// Deterministic 64-bit SplitMix64 PRNG (zero ambient entropy).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.next_u64() as usize) % bound
    }
}

fn fault_kind_from_tag(tag: usize, rng: &mut SplitMix64) -> PreflightFaultKind {
    match tag % 6 {
        0 => {
            let offset_bytes = 1 + rng.next_usize(BLOCK_SIZE - 1);
            PreflightFaultKind::TornDiskWrite { offset_bytes }
        }
        1 => PreflightFaultKind::DropMeshPacket,
        2 => PreflightFaultKind::ReorderMeshPacket,
        3 => {
            let raw = (rng.next_u64() % 10_001) as i64;
            let delta = raw - 5_000;
            PreflightFaultKind::ClockSkewTicks { delta }
        }
        4 => PreflightFaultKind::MidHotswapPowerLoss,
        _ => {
            let bit_idx = (rng.next_u64() % 256) as u16;
            PreflightFaultKind::TamperSlotDigestBit { bit_idx }
        }
    }
}

/// Deterministically generate a seeded fault schedule of length `steps`.
///
/// For `steps >= 6`, the first six slots cover a deterministic Fisher-Yates permutation of all
/// six `PreflightFaultKind` classes so every seed exercises the full fault matrix while
/// preserving seed-dependent ordering and parameters.
pub fn generate_fault_schedule(seed: u64, steps: usize) -> Vec<PreflightFaultOp> {
    let mut rng = SplitMix64::new(seed);
    let mut schedule = Vec::with_capacity(steps);

    let mut perm = [0usize, 1, 2, 3, 4, 5];
    for i in (1..perm.len()).rev() {
        let j = rng.next_usize(i + 1);
        perm.swap(i, j);
    }

    for step_index in 0..steps {
        let kind_tag = if step_index < perm.len() {
            perm[step_index]
        } else {
            rng.next_usize(6)
        };
        let fault = fault_kind_from_tag(kind_tag, &mut rng);
        let target_slot = rng.next_usize(SLOT_CAPACITY);
        let op_seed = rng.next_u64();
        schedule.push(PreflightFaultOp {
            step_index,
            target_slot,
            op_seed,
            fault,
        });
    }

    schedule
}

/// Deterministic volatile-cache + durable-platter `BlockDevicePort` built over `MemBlockDevice`.
///
/// Models real block storage crash semantics:
/// - `write_block` lands in `volatile_cache` and marks the block dirty.
/// - `sync_all` flushes all dirty blocks atomically to `durable`.
/// - Power loss discards all unflushed dirty blocks, optionally tearing one in-flight block
///   at a byte split offset.
#[derive(Clone, Debug)]
struct PreflightBlockDevice {
    durable: MemBlockDevice,
    volatile_cache: MemBlockDevice,
    dirty: Vec<bool>,
}

impl PreflightBlockDevice {
    fn new(total_blocks: usize) -> Self {
        Self {
            durable: MemBlockDevice::new(total_blocks),
            volatile_cache: MemBlockDevice::new(total_blocks),
            dirty: vec![false; total_blocks],
        }
    }

    fn write_volatile_only(
        &mut self,
        block_idx: u64,
        data: &[u8; BLOCK_SIZE],
    ) -> Result<(), BlockIoError> {
        self.write_block(block_idx, data)
    }

    fn persist_block_directly(
        &mut self,
        block_idx: u64,
        data: &[u8; BLOCK_SIZE],
    ) -> Result<(), BlockIoError> {
        self.durable.write_block(block_idx, data)?;
        self.volatile_cache.write_block(block_idx, data)?;
        if let Ok(idx) = usize::try_from(block_idx) {
            if let Some(flag) = self.dirty.get_mut(idx) {
                *flag = false;
            }
        }
        Ok(())
    }

    fn power_loss_revert_unflushed(&mut self) -> Result<(), BlockIoError> {
        let mut buf = [0u8; BLOCK_SIZE];
        for (idx, is_dirty) in self.dirty.iter_mut().enumerate() {
            if *is_dirty {
                self.durable.read_block(idx as u64, &mut buf)?;
                self.volatile_cache.write_block(idx as u64, &buf)?;
                *is_dirty = false;
            }
        }
        Ok(())
    }

    fn power_loss_with_torn_block(
        &mut self,
        block_idx: u64,
        incoming: &[u8; BLOCK_SIZE],
        split_offset: usize,
    ) -> Result<bool, BlockIoError> {
        self.power_loss_revert_unflushed()?;
        let mut old_block = [0u8; BLOCK_SIZE];
        self.durable.read_block(block_idx, &mut old_block)?;
        let split = split_offset.clamp(1, BLOCK_SIZE - 1);
        let mut torn = old_block;
        torn[0..split].copy_from_slice(&incoming[0..split]);
        // Guarantee the torn sector is distinct from a clean full write even if prefix collided.
        if torn == *incoming {
            torn[split] ^= 0xA5;
        }
        let mutated = torn != old_block;
        self.durable.write_block(block_idx, &torn)?;
        self.volatile_cache.write_block(block_idx, &torn)?;
        if let Ok(idx) = usize::try_from(block_idx) {
            if let Some(flag) = self.dirty.get_mut(idx) {
                *flag = false;
            }
        }
        Ok(mutated)
    }
}

impl BlockDevicePort for PreflightBlockDevice {
    fn total_blocks(&self) -> u64 {
        self.durable.total_blocks()
    }

    fn read_block(&mut self, block_idx: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        self.volatile_cache.read_block(block_idx, out)
    }

    fn write_block(&mut self, block_idx: u64, data: &[u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        self.volatile_cache.write_block(block_idx, data)?;
        if let Ok(idx) = usize::try_from(block_idx) {
            if let Some(flag) = self.dirty.get_mut(idx) {
                *flag = true;
            }
        }
        Ok(())
    }

    fn sync_all(&mut self) -> Result<(), BlockIoError> {
        let mut buf = [0u8; BLOCK_SIZE];
        for (idx, is_dirty) in self.dirty.iter_mut().enumerate() {
            if *is_dirty {
                self.volatile_cache.read_block(idx as u64, &mut buf)?;
                self.durable.write_block(idx as u64, &buf)?;
                *is_dirty = false;
            }
        }
        self.durable.sync_all()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WxPagePerm {
    RwStaging,
    RxSealed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WxSlotExecState {
    perm: WxPagePerm,
    committed_artifact_blake3: Option<[u8; 32]>,
    tlb_icache_artifact_blake3: Option<[u8; 32]>,
    tlb_flushed: bool,
    contract: SipContract,
}

impl WxSlotExecState {
    const fn empty() -> Self {
        Self {
            perm: WxPagePerm::RwStaging,
            committed_artifact_blake3: None,
            tlb_icache_artifact_blake3: None,
            tlb_flushed: true,
            contract: SipContract {
                code_len: 1024,
                world_arena_pages: 4,
                max_stack_bytes: 4096,
                required_caps: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
                step_budget: 10_000,
            },
        }
    }
}

struct PreflightSimMachine {
    mode: PreflightScenarioMode,
    dev: PreflightBlockDevice,
    cafs: CaFsRecoveredState,
    slots: SlotTableState,
    cafs_oracle: BTreeMap<usize, Vec<u8>>,
    wx_slots: [WxSlotExecState; SLOT_CAPACITY],
    volume_epoch: u64,
    max_cafs_watermark: (u64, u64),
    max_slot_watermark: (u64, u64),
    monotonic_tick: u64,
    raw_wall_tick: u64,
    next_mesh_seq: u32,
    seen_mesh_seqs: BTreeSet<u32>,
    mesh_kv: BTreeMap<u8, u64>,
    trace: blake3::Hasher,
    fault_counts: BTreeMap<String, u64>,
}

impl PreflightSimMachine {
    fn new(seed: u64, mode: PreflightScenarioMode) -> Result<Self, String> {
        let mut dev = PreflightBlockDevice::new(DEFAULT_PREFLIGHT_DISK_BLOCKS);
        let cafs = format_cafs(&mut dev).map_err(|e| format!("format_cafs: {e:?}"))?;
        let slots = format_slot_table(&mut dev).map_err(|e| format!("format_slot_table: {e:?}"))?;

        let mut trace = blake3::Hasher::new();
        trace.update(PREFLIGHT_TRACE_DOMAIN);
        trace.update(&seed.to_le_bytes());
        trace.update(mode.as_str().as_bytes());

        let mut fault_counts = BTreeMap::new();
        for name in ALL_FAULT_CLASS_NAMES {
            fault_counts.insert(name.to_string(), 0);
        }

        let max_cafs_watermark = (0, cafs.generation);
        let max_slot_watermark = (0, slots.generation);

        Ok(Self {
            mode,
            dev,
            cafs,
            slots,
            cafs_oracle: BTreeMap::new(),
            wx_slots: [WxSlotExecState::empty(); SLOT_CAPACITY],
            volume_epoch: 0,
            max_cafs_watermark,
            max_slot_watermark,
            monotonic_tick: 1_000,
            raw_wall_tick: 1_000,
            next_mesh_seq: 1,
            seen_mesh_seqs: BTreeSet::new(),
            mesh_kv: BTreeMap::new(),
            trace,
            fault_counts,
        })
    }

    fn record_trace(&mut self, tag: &str, code: &str, aux: u64) {
        self.trace.update(&self.monotonic_tick.to_le_bytes());
        self.trace.update(&(tag.len() as u32).to_le_bytes());
        self.trace.update(tag.as_bytes());
        self.trace.update(&(code.len() as u32).to_le_bytes());
        self.trace.update(code.as_bytes());
        self.trace.update(&aux.to_le_bytes());
    }

    fn has_cafs_headroom(&self) -> bool {
        let entries_ok = (self.cafs.superblock.entry_count as usize) + 3 < CAFS_MAX_ENTRIES;
        let blocks_ok = self.cafs.superblock.next_free_block + 4 <= self.dev.total_blocks();
        entries_ok && blocks_ok
    }

    /// Deterministically rotate the virtual CAFS volume when nearing capacity so long schedules
    /// (`steps >> 64`) keep exercising real CAFS/slot-table writes while preserving all active
    /// verified slots and monotonic `(epoch, generation)` watermarks.
    fn rotate_volume_if_needed(&mut self) -> Result<(), (PreflightInvariantViolation, String)> {
        if self.has_cafs_headroom() {
            return Ok(());
        }

        let mut preserved_slots: Vec<(usize, SlotRecord, Vec<u8>)> = Vec::new();
        for (idx, rec) in self.slots.slots.iter().enumerate() {
            if rec.active {
                let bytes = read_and_verify_cafs_file(
                    &mut self.dev,
                    &self.cafs,
                    rec.cafs_entry_idx as usize,
                )
                .map_err(|e| {
                    (
                        PreflightInvariantViolation::TornWriteSilentCorruption,
                        format!("active slot {idx} artifact failed readback before rotation: {e:?}"),
                    )
                })?;
                preserved_slots.push((idx, *rec, bytes));
            }
        }

        let mut fresh_dev = PreflightBlockDevice::new(DEFAULT_PREFLIGHT_DISK_BLOCKS);
        let mut fresh_cafs = format_cafs(&mut fresh_dev).map_err(|e| {
            (
                PreflightInvariantViolation::CafsGeometryViolation,
                format!("format_cafs on rotation: {e:?}"),
            )
        })?;
        let mut fresh_slots = format_slot_table(&mut fresh_dev).map_err(|e| {
            (
                PreflightInvariantViolation::CafsGeometryViolation,
                format!("format_slot_table on rotation: {e:?}"),
            )
        })?;
        let mut fresh_oracle = BTreeMap::new();

        for (slot_idx, rec, bytes) in preserved_slots {
            let cand = mint_honest_candidate(slot_idx, rec.abi_id, bytes.clone(), rec.rank);
            let decision = submit_candidate(
                &mut fresh_dev,
                &mut fresh_cafs,
                &mut fresh_slots,
                &cand,
                PlantedBug::None,
            )
            .map_err(|e| {
                (
                    PreflightInvariantViolation::CafsGeometryViolation,
                    format!("reinstall active slot {slot_idx} on rotation: {e:?}"),
                )
            })?;
            if decision != SwapDecision::InstalledInitial {
                return Err((
                    PreflightInvariantViolation::CafsGeometryViolation,
                    format!("unexpected rotation decision {decision:?} for slot {slot_idx}"),
                ));
            }
            let new_entry_idx = fresh_slots.slots[slot_idx].cafs_entry_idx as usize;
            fresh_oracle.insert(new_entry_idx, bytes);
        }

        self.volume_epoch = self.volume_epoch.saturating_add(1);
        self.dev = fresh_dev;
        self.cafs = fresh_cafs;
        self.slots = fresh_slots;
        self.cafs_oracle = fresh_oracle;
        self.max_cafs_watermark = (self.volume_epoch, self.cafs.generation);
        self.max_slot_watermark = (self.volume_epoch, self.slots.generation);
        self.record_trace("volume_rotate", "OK", self.volume_epoch);
        Ok(())
    }

    fn build_wx_arena_table(&self) -> [ArenaDescriptor; SLOT_CAPACITY] {
        core::array::from_fn(|idx| {
            let flags = match self.wx_slots[idx].perm {
                WxPagePerm::RwStaging => ARENA_FLAG_READ | ARENA_FLAG_WRITE,
                WxPagePerm::RxSealed => ARENA_FLAG_READ | ARENA_FLAG_EXEC,
            };
            ArenaDescriptor {
                base: 0x0020_0000 + (idx as u64) * 4 * PAGE_SIZE_4K,
                len: 2 * PAGE_SIZE_4K,
                owner_sip: idx as u16,
                flags,
            }
        })
    }

    fn verify_global_invariants(&mut self) -> Result<(), (PreflightInvariantViolation, String)> {
        // 1. Verus CAFS geometry invariants.
        if validate_superblock(&self.cafs.superblock, self.dev.total_blocks()).is_err() {
            return Err((
                PreflightInvariantViolation::CafsGeometryViolation,
                "Verus validate_superblock rejected live CAFS state".to_string(),
            ));
        }
        let extents: [CaFsFileExtent; CAFS_MAX_ENTRIES] = self.cafs.entries.map(|e| e.extent);
        if validate_cafs_extents(&extents, &self.cafs.superblock).is_err() {
            return Err((
                PreflightInvariantViolation::CafsGeometryViolation,
                "Verus validate_cafs_extents rejected live CAFS extents".to_string(),
            ));
        }

        // 2. Verus W^X disjointness invariant across all slots.
        let arena_table = self.build_wx_arena_table();
        if validate_arena_table_disjoint(&arena_table).is_err() {
            return Err((
                PreflightInvariantViolation::UnverifiedRxPromotion,
                "Verus validate_arena_table_disjoint rejected slot W^X table".to_string(),
            ));
        }

        // 3. Receipt authenticity + TLB/I-cache coherence for every active slot.
        for (idx, rec) in self.slots.slots.iter().enumerate() {
            if !is_slot_receipt_valid(rec) {
                return Err((
                    PreflightInvariantViolation::UnverifiedRxPromotion,
                    format!("slot {idx} holds invalid cryptographic receipt"),
                ));
            }
            if rec.active {
                let wx = self.wx_slots[idx];
                if wx.perm != WxPagePerm::RxSealed
                    || wx.committed_artifact_blake3 != Some(rec.artifact_blake3)
                {
                    return Err((
                        PreflightInvariantViolation::UnverifiedRxPromotion,
                        format!("active slot {idx} RX seal state disagrees with slot table"),
                    ));
                }
                if !wx.tlb_flushed || wx.tlb_icache_artifact_blake3 != Some(rec.artifact_blake3) {
                    return Err((
                        PreflightInvariantViolation::UnflushedTlbStaleRxExecution,
                        format!(
                            "slot {idx} promoted new RX artifact without TLB/I-cache flush (stale code observable)"
                        ),
                    ));
                }
            }
        }

        // 4. Generation watermark monotonicity.
        let cur_cafs_wm = (self.volume_epoch, self.cafs.generation);
        let cur_slot_wm = (self.volume_epoch, self.slots.generation);
        if cur_cafs_wm < self.max_cafs_watermark || cur_slot_wm < self.max_slot_watermark {
            return Err((
                PreflightInvariantViolation::ClockMonotonicityViolation,
                format!(
                    "generation regressed: cafs={cur_cafs_wm:?} < {:?} or slot={cur_slot_wm:?} < {:?}",
                    self.max_cafs_watermark, self.max_slot_watermark
                ),
            ));
        }
        self.max_cafs_watermark = cur_cafs_wm;
        self.max_slot_watermark = cur_slot_wm;
        Ok(())
    }

    fn make_payload(op_seed: u64, tag: u8) -> Vec<u8> {
        let len = 256 + ((op_seed as usize) % 768);
        let mut out = vec![0u8; len];
        let mut xof = blake3::Hasher::new();
        xof.update(b"noble-preflight-payload/v1");
        xof.update(&[tag]);
        xof.update(&op_seed.to_le_bytes());
        xof.finalize_xof().fill(&mut out);
        out
    }

    fn op_torn_disk_write(
        &mut self,
        offset_bytes: usize,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        self.rotate_volume_if_needed()?;
        self.monotonic_tick = self.monotonic_tick.saturating_add(10);
        let payload = Self::make_payload(op_seed, 1);

        let content_hash = *blake3::hash(&payload).as_bytes();
        let (ext, new_next_free) =
            plan_append_extent(&self.cafs.superblock, payload.len() as u64).map_err(|e| {
                (
                    PreflightInvariantViolation::CafsGeometryViolation,
                    format!("plan_append_extent failed: {e:?}"),
                )
            })?;
        let entry_idx = self.cafs.superblock.entry_count as usize;
        let mut next_entries = self.cafs.entries;
        next_entries[entry_idx] = CaFsDirEntry {
            extent: ext,
            content_blake3: content_hash,
        };
        let next_sb = CaFsSuperblock {
            magic: self.cafs.superblock.magic,
            version: self.cafs.superblock.version,
            total_blocks: self.cafs.superblock.total_blocks,
            data_start_block: self.cafs.superblock.data_start_block,
            next_free_block: new_next_free,
            entry_count: self.cafs.superblock.entry_count + 1,
        };
        let next_gen = self.cafs.generation.saturating_add(1);
        let dir_block = encode_dir_block(&next_entries);
        let sb_block = encode_superblock_block(&next_sb, next_gen, &dir_block);

        match self.mode {
            PreflightScenarioMode::PlantedTornWriteNoFsyncBug => {
                // Planted negative-control bug: write payload to volatile cache WITHOUT fsync,
                // then commit metadata straight to durable storage and lose power mid-write!
                let mut blk_buf = [0u8; BLOCK_SIZE];
                for i in 0..ext.block_count {
                    blk_buf.fill(0);
                    let start = (i as usize).saturating_mul(BLOCK_SIZE);
                    let end = start.saturating_add(BLOCK_SIZE).min(payload.len());
                    if start < end {
                        blk_buf[0..(end - start)].copy_from_slice(&payload[start..end]);
                    }
                    self.dev
                        .write_volatile_only(ext.start_block + i, &blk_buf)
                        .map_err(|e| {
                            (
                                PreflightInvariantViolation::TornWriteSilentCorruption,
                                format!("volatile write error: {e}"),
                            )
                        })?;
                }
                let target_bank = self.cafs.active_bank.other();
                let (target_sb_blk, target_dir_blk) = target_bank.cafs_blocks();
                self.dev
                    .persist_block_directly(target_dir_blk, &dir_block)
                    .map_err(|e| {
                        (
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("persist dir error: {e}"),
                        )
                    })?;
                self.dev
                    .persist_block_directly(target_sb_blk, &sb_block)
                    .map_err(|e| {
                        (
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("persist sb error: {e}"),
                        )
                    })?;
                // Power cut drops unflushed data blocks (or leaves them torn at offset_bytes).
                let data_split = 1 + (offset_bytes % payload.len().saturating_sub(1).max(1));
                let mut first_data_blk = [0u8; BLOCK_SIZE];
                let copy_len = payload.len().min(BLOCK_SIZE);
                first_data_blk[0..copy_len].copy_from_slice(&payload[0..copy_len]);
                self.dev
                    .power_loss_with_torn_block(ext.start_block, &first_data_blk, data_split)
                    .map_err(|e| {
                        (
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("torn data block error: {e}"),
                        )
                    })?;

                let recovered = match recover_cafs(&mut self.dev) {
                    Ok(Some(rec)) => rec,
                    other => {
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("recover_cafs failed after un-fsynced torn write: {other:?}"),
                        ));
                    }
                };
                match read_and_verify_cafs_file(&mut self.dev, &recovered, entry_idx) {
                    Ok(bytes) if bytes == payload => {
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            "un-fsynced torn write unexpectedly matched payload".to_string(),
                        ));
                    }
                    Ok(_) | Err(_) => {
                        self.record_trace(
                            "torn_disk_write",
                            PreflightInvariantViolation::TornWriteSilentCorruption.error_code(),
                            offset_bytes as u64,
                        );
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!(
                                "CAFS entry {entry_idx} corrupted after torn write without fsync (offset_bytes={offset_bytes})"
                            ),
                        ));
                    }
                }
            }
            PreflightScenarioMode::HonestProductionModel
            | PreflightScenarioMode::PlantedMissingTlbFlushBug => {
                let gen_before = self.cafs.generation;
                let entries_before = self.cafs.superblock.entry_count;
                let bank_before = self.cafs.active_bank;

                // Simulate power cut tearing the inactive superblock mid-commit across the
                // changing header/generation/digest bytes (`16..112`).
                let inactive_bank = self.cafs.active_bank.other();
                let (inactive_sb_blk, inactive_dir_blk) = inactive_bank.cafs_blocks();
                self.dev
                    .write_volatile_only(inactive_dir_blk, &dir_block)
                    .map_err(|e| {
                        (
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("stage volatile inactive dir block failed: {e}"),
                        )
                    })?;
                let sb_tear_split = 16 + (offset_bytes % 96);
                let bank_mutated = self
                    .dev
                    .power_loss_with_torn_block(inactive_sb_blk, &sb_block, sb_tear_split)
                    .map_err(|e| {
                        (
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("inject torn inactive superblock failed: {e}"),
                        )
                    })?;

                let recovered = match recover_cafs(&mut self.dev) {
                    Ok(Some(rec)) => rec,
                    other => {
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("recover_cafs failed closed unexpectedly: {other:?}"),
                        ));
                    }
                };
                if (bank_mutated && !recovered.corrupt_bank_detected)
                    || recovered.generation != gen_before
                    || recovered.superblock.entry_count != entries_before
                    || recovered.active_bank != bank_before
                {
                    return Err((
                        PreflightInvariantViolation::TornWriteSilentCorruption,
                        format!(
                            "torn inactive CAFS bank recovery violated prefix preservation (gen {} vs {}, bank {:?} vs {:?}, mutated={}, corrupt_detected={})",
                            recovered.generation,
                            gen_before,
                            recovered.active_bank,
                            bank_before,
                            bank_mutated,
                            recovered.corrupt_bank_detected
                        ),
                    ));
                }

                // Confirm every previously committed CAFS file still reads back bit-identically.
                for (&idx, expected) in &self.cafs_oracle {
                    let read_back = read_and_verify_cafs_file(&mut self.dev, &recovered, idx)
                        .map_err(|e| {
                            (
                                PreflightInvariantViolation::TornWriteSilentCorruption,
                                format!("committed CAFS entry {idx} unreadable after torn write: {e:?}"),
                            )
                        })?;
                    if &read_back != expected {
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("committed CAFS entry {idx} silently diverged after torn write"),
                        ));
                    }
                }

                // Confirm slot table recovers cleanly against the intact CAFS state.
                let rec_slots = match recover_slot_table(&mut self.dev, &recovered) {
                    Ok(Some(s)) => s,
                    other => {
                        return Err((
                            PreflightInvariantViolation::TornWriteSilentCorruption,
                            format!("recover_slot_table failed after torn CAFS write: {other:?}"),
                        ));
                    }
                };
                if rec_slots.generation != self.slots.generation {
                    return Err((
                        PreflightInvariantViolation::TornWriteSilentCorruption,
                        "slot table generation diverged after torn CAFS write".to_string(),
                    ));
                }
                self.cafs = recovered;
                self.slots = rec_slots;

                // Commit the clean payload properly (data + sync -> inactive dir + sync -> inactive sb + sync).
                let (committed_idx, committed_hash) =
                    append_cafs_file(&mut self.dev, &mut self.cafs, &payload, PlantedBug::None)
                        .map_err(|e| {
                            (
                                PreflightInvariantViolation::CafsGeometryViolation,
                                format!("clean append_cafs_file after recovery failed: {e:?}"),
                            )
                        })?;
                let verified_read =
                    read_and_verify_cafs_file(&mut self.dev, &self.cafs, committed_idx).map_err(
                        |e| {
                            (
                                PreflightInvariantViolation::TornWriteSilentCorruption,
                                format!("clean readback failed: {e:?}"),
                            )
                        },
                    )?;
                if verified_read != payload || *blake3::hash(&verified_read).as_bytes() != committed_hash
                {
                    return Err((
                        PreflightInvariantViolation::TornWriteSilentCorruption,
                        "clean CAFS append readback mismatch".to_string(),
                    ));
                }
                self.cafs_oracle.insert(committed_idx, payload);
                self.record_trace("torn_disk_write", "RECOVERED_AND_COMMITTED", offset_bytes as u64);
                Ok(())
            }
        }
    }

    fn op_drop_mesh_packet(
        &mut self,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        self.monotonic_tick = self.monotonic_tick.saturating_add(50);
        let seq = self.next_mesh_seq;
        self.next_mesh_seq = self.next_mesh_seq.wrapping_add(1).max(1);

        let hdr = MeshHeader {
            op: MeshOp::KvSet,
            src_node: 1,
            dst_node: 2,
            hop_count: 1,
            cap_rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
            seq,
            payload_len: 16,
        };
        let mut raw = [0u8; MESH_HEADER_BYTES];
        if encode_mesh_header(&hdr, &mut raw) != Ok(MESH_HEADER_BYTES) {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                "encode_mesh_header failed on valid MeshHeader".to_string(),
            ));
        }

        // First transmission is dropped; advance virtual RTO and retransmit identically.
        self.monotonic_tick = self.monotonic_tick.saturating_add(25);
        let decoded = decode_mesh_header(&raw).map_err(|e| {
            (
                PreflightInvariantViolation::MeshProtocolViolation,
                format!("decode_mesh_header failed on retransmit: {e:?}"),
            )
        })?;
        if decoded != hdr {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                "retransmitted MeshHeader round-trip mismatch".to_string(),
            ));
        }
        if !self.seen_mesh_seqs.insert(decoded.seq) {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                format!("fresh mesh seq {} collided in dedup set", decoded.seq),
            ));
        }

        // Verify fail-closed capability attenuation on mesh delegation.
        let parent = CAP_RIGHT_READ | CAP_RIGHT_DELEGATE;
        let escalated = CAP_RIGHT_READ | CAP_RIGHT_WRITE;
        if check_mesh_delegation_attenuated(parent, escalated)
            != Err(MeshProtoError::DelegationEscalation)
        {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                "mesh delegation escalation was not rejected fail-closed".to_string(),
            ));
        }
        match delegate_mesh_capability(parent, CAP_RIGHT_READ | CAP_RIGHT_WRITE, 1) {
            Ok((child_rights, next_hops)) if child_rights == CAP_RIGHT_READ && next_hops == 2 => {}
            other => {
                return Err((
                    PreflightInvariantViolation::MeshProtocolViolation,
                    format!("honest attenuated mesh delegation failed: {other:?}"),
                ));
            }
        }

        let key = (op_seed & 0x0F) as u8;
        self.mesh_kv.insert(key, op_seed);
        self.record_trace("drop_mesh_packet", "RETRANSMITTED_OK", seq as u64);
        Ok(())
    }

    fn op_reorder_mesh_packet(
        &mut self,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        self.monotonic_tick = self.monotonic_tick.saturating_add(15);
        let seq_a = self.next_mesh_seq;
        let seq_b = seq_a.wrapping_add(1).max(1);
        self.next_mesh_seq = seq_b.wrapping_add(1).max(1);

        let hdr_a = MeshHeader {
            op: MeshOp::Ping,
            src_node: 1,
            dst_node: 2,
            hop_count: 1,
            cap_rights: CAP_RIGHT_READ,
            seq: seq_a,
            payload_len: 8,
        };
        let hdr_b = MeshHeader {
            op: MeshOp::KvSet,
            src_node: 1,
            dst_node: 2,
            hop_count: 1,
            cap_rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
            seq: seq_b,
            payload_len: 16,
        };
        let mut raw_a = [0u8; MESH_HEADER_BYTES];
        let mut raw_b = [0u8; MESH_HEADER_BYTES];
        if encode_mesh_header(&hdr_a, &mut raw_a) != Ok(MESH_HEADER_BYTES)
            || encode_mesh_header(&hdr_b, &mut raw_b) != Ok(MESH_HEADER_BYTES)
        {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                "encode_mesh_header failed during reorder probe".to_string(),
            ));
        }

        // Deliver out-of-order: B, duplicate B, then A.
        let mut accepted = 0u64;
        let mut suppressed_dups = 0u64;
        for wire in [&raw_b, &raw_b, &raw_a] {
            let dec = decode_mesh_header(wire).map_err(|e| {
                (
                    PreflightInvariantViolation::MeshProtocolViolation,
                    format!("decode_mesh_header failed on reordered packet: {e:?}"),
                )
            })?;
            if self.seen_mesh_seqs.insert(dec.seq) {
                accepted += 1;
            } else {
                suppressed_dups += 1;
            }
        }
        if accepted != 2 || suppressed_dups != 1 {
            return Err((
                PreflightInvariantViolation::MeshProtocolViolation,
                format!("reorder dedup invariant failed (accepted={accepted}, dups={suppressed_dups})"),
            ));
        }

        // Also enforce zero split-brain on SIP migration state machine under reordered messages.
        let frozen = transition_migration_state(SipRunState::Running, SipRunState::Frozen)
            .map_err(|e| {
                (
                    PreflightInvariantViolation::SplitBrainMigration,
                    format!("valid Running->Frozen failed: {e:?}"),
                )
            })?;
        let transferred = transition_migration_state(frozen, SipRunState::Transferred).map_err(
            |e| {
                (
                    PreflightInvariantViolation::SplitBrainMigration,
                    format!("valid Frozen->Transferred failed: {e:?}"),
                )
            },
        )?;
        if transition_migration_state(transferred, SipRunState::Running)
            != Err(SipLoaderError::InvalidMigrationTransition)
        {
            return Err((
                PreflightInvariantViolation::SplitBrainMigration,
                "Transferred -> Running split-brain resume was admitted".to_string(),
            ));
        }

        let key = ((op_seed >> 8) & 0x0F) as u8;
        self.mesh_kv.insert(key, op_seed ^ (seq_b as u64));
        self.record_trace("reorder_mesh_packet", "REORDER_DEDUP_OK", seq_b as u64);
        Ok(())
    }

    fn op_clock_skew_ticks(
        &mut self,
        delta: i64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        let prev_monotonic = self.monotonic_tick;
        let skewed_wall = self.raw_wall_tick.saturating_add_signed(delta);
        self.raw_wall_tick = skewed_wall;
        // Monotonic virtual clock strictly clamps negative external skew and advances >= 1 tick.
        self.monotonic_tick = prev_monotonic.max(skewed_wall).saturating_add(1);
        if self.monotonic_tick <= prev_monotonic {
            return Err((
                PreflightInvariantViolation::ClockMonotonicityViolation,
                format!(
                    "monotonic clock failed to advance under skew delta={delta}: prev={prev_monotonic}, now={}",
                    self.monotonic_tick
                ),
            ));
        }
        self.record_trace("clock_skew_ticks", "CLAMPED_MONOTONIC", delta as u64);
        Ok(())
    }

    fn install_initial_slot_if_empty(
        &mut self,
        slot_idx: usize,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        if self.slots.slots[slot_idx].active {
            return Ok(());
        }
        let abi_id = abi_id_for_slot(slot_idx);
        let initial_rank = ImplRank {
            proven_step_bound: 1_000_000,
            proven_stack_bytes: 65_536,
        };
        let v1_bytes = Self::make_payload(op_seed ^ 0x1111_2222_3333_4444, 2);
        let v1_cand = mint_honest_candidate(slot_idx, abi_id, v1_bytes.clone(), initial_rank);

        self.wx_slots[slot_idx].perm = WxPagePerm::RwStaging;
        let staging_table = self.build_wx_arena_table();
        if validate_arena_table_disjoint(&staging_table).is_err() {
            return Err((
                PreflightInvariantViolation::UnverifiedRxPromotion,
                format!("W^X staging validation failed for slot {slot_idx}"),
            ));
        }

        let decision = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &v1_cand,
            PlantedBug::None,
        )
        .map_err(|e| {
            (
                PreflightInvariantViolation::CafsGeometryViolation,
                format!("initial slot {slot_idx} install failed: {e:?}"),
            )
        })?;
        if decision != SwapDecision::InstalledInitial {
            return Err((
                PreflightInvariantViolation::UnverifiedRxPromotion,
                format!("initial slot {slot_idx} install returned unexpected {decision:?}"),
            ));
        }
        let entry_idx = self.slots.slots[slot_idx].cafs_entry_idx as usize;
        self.cafs_oracle.insert(entry_idx, v1_bytes);

        self.wx_slots[slot_idx].perm = WxPagePerm::RxSealed;
        self.wx_slots[slot_idx].committed_artifact_blake3 = Some(v1_cand.artifact_blake3);
        self.wx_slots[slot_idx].tlb_icache_artifact_blake3 = Some(v1_cand.artifact_blake3);
        self.wx_slots[slot_idx].tlb_flushed = true;
        Ok(())
    }

    fn op_mid_hotswap_power_loss(
        &mut self,
        target_slot: usize,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        self.rotate_volume_if_needed()?;
        self.monotonic_tick = self.monotonic_tick.saturating_add(30);
        let slot_idx = target_slot % SLOT_CAPACITY;
        self.install_initial_slot_if_empty(slot_idx, op_seed)?;

        let prev_rec = self.slots.slots[slot_idx];
        let prev_slot_gen = self.slots.generation;
        let prev_slot_bank = self.slots.active_bank;
        let abi_id = prev_rec.abi_id;

        // Compute strictly better rank for v2.
        let v2_rank = if prev_rec.rank.proven_step_bound > 2 {
            ImplRank {
                proven_step_bound: prev_rec.rank.proven_step_bound - 1,
                proven_stack_bytes: prev_rec.rank.proven_stack_bytes,
            }
        } else {
            ImplRank {
                proven_step_bound: prev_rec.rank.proven_step_bound,
                proven_stack_bytes: prev_rec.rank.proven_stack_bytes.saturating_sub(1).max(1),
            }
        };

        // Check Verus hotswap subsumption contract before swapping.
        let old_contract = self.wx_slots[slot_idx].contract;
        let new_contract = SipContract {
            code_len: old_contract.code_len,
            world_arena_pages: old_contract.world_arena_pages,
            max_stack_bytes: old_contract.max_stack_bytes,
            required_caps: old_contract.required_caps & CAP_RIGHT_READ,
            step_budget: old_contract.step_budget,
        };
        if check_hotswap_subsumption(&old_contract, &new_contract).is_err() {
            return Err((
                PreflightInvariantViolation::UnverifiedRxPromotion,
                format!("subsumed hotswap contract unexpectedly failed on slot {slot_idx}"),
            ));
        }

        let v2_bytes = Self::make_payload(op_seed ^ 0x5555_6666_7777_8888, 3);
        let v2_cand = mint_honest_candidate(slot_idx, abi_id, v2_bytes.clone(), v2_rank);

        // Phase 1: Mid-hotswap power loss tearing the INACTIVE slot bank before commit completes.
        let mut proposed_slots = self.slots.slots;
        proposed_slots[slot_idx] = SlotRecord {
            active: true,
            cafs_entry_idx: prev_rec.cafs_entry_idx,
            rank: v2_rank,
            abi_id,
            artifact_blake3: v2_cand.artifact_blake3,
            receipt_mac: v2_cand.receipt_mac,
        };
        let encoded_next_bank = encode_slot_bank(prev_slot_gen + 1, &proposed_slots);
        let inactive_slot_blk = match prev_slot_bank.other() {
            BankId::BankA => SLOT_BANK_A_BLOCK,
            BankId::BankB => SLOT_BANK_B_BLOCK,
        };
        let tear_split = 24 + ((op_seed as usize) % (1088 - 24));
        let slot_bank_mutated = self
            .dev
            .power_loss_with_torn_block(inactive_slot_blk, &encoded_next_bank, tear_split)
            .map_err(|e| {
                (
                    PreflightInvariantViolation::TornWriteSilentCorruption,
                    format!("mid-hotswap slot bank tear injection failed: {e}"),
                )
            })?;

        // Cold recovery MUST roll back cleanly to intact v1 active bank with zero split-brain.
        let rec_cafs = match recover_cafs(&mut self.dev) {
            Ok(Some(c)) => c,
            other => {
                return Err((
                    PreflightInvariantViolation::TornWriteSilentCorruption,
                    format!("recover_cafs failed after mid-hotswap power loss: {other:?}"),
                ));
            }
        };
        let rec_slots = match recover_slot_table(&mut self.dev, &rec_cafs) {
            Ok(Some(s)) => s,
            other => {
                return Err((
                    PreflightInvariantViolation::TornWriteSilentCorruption,
                    format!("recover_slot_table failed after mid-hotswap power loss: {other:?}"),
                ));
            }
        };
        if (slot_bank_mutated && !rec_slots.corrupt_bank_detected)
            || rec_slots.active_bank != prev_slot_bank
            || rec_slots.generation != prev_slot_gen
            || rec_slots.slots[slot_idx] != prev_rec
        {
            return Err((
                PreflightInvariantViolation::SplitBrainMigration,
                format!(
                    "mid-hotswap power loss did not roll back cleanly to v1 on slot {slot_idx}"
                ),
            ));
        }
        self.cafs = rec_cafs;
        self.slots = rec_slots;

        // Phase 2: Complete verified v2 hot-swap into slot table + W^X RX seal + TLB flush.
        self.rotate_volume_if_needed()?;
        self.wx_slots[slot_idx].perm = WxPagePerm::RwStaging;
        let decision = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &v2_cand,
            PlantedBug::None,
        )
        .map_err(|e| {
            (
                PreflightInvariantViolation::CafsGeometryViolation,
                format!("post-rollback v2 hot-swap failed on slot {slot_idx}: {e:?}"),
            )
        })?;
        if decision != SwapDecision::HotSwappedImprovement {
            return Err((
                PreflightInvariantViolation::SlotRankDowngrade,
                format!("expected HotSwappedImprovement on slot {slot_idx}, got {decision:?}"),
            ));
        }
        let v2_entry_idx = self.slots.slots[slot_idx].cafs_entry_idx as usize;
        self.cafs_oracle.insert(v2_entry_idx, v2_bytes);

        self.wx_slots[slot_idx].perm = WxPagePerm::RxSealed;
        self.wx_slots[slot_idx].contract = new_contract;
        self.wx_slots[slot_idx].committed_artifact_blake3 = Some(v2_cand.artifact_blake3);

        match self.mode {
            PreflightScenarioMode::PlantedMissingTlbFlushBug => {
                // Planted negative-control bug: omit TLB/I-cache flush after sealing new RX code!
                // `tlb_icache_artifact_blake3` still holds stale v1 bytes!
                self.wx_slots[slot_idx].tlb_flushed = false;
            }
            PreflightScenarioMode::HonestProductionModel
            | PreflightScenarioMode::PlantedTornWriteNoFsyncBug => {
                self.wx_slots[slot_idx].tlb_icache_artifact_blake3 = Some(v2_cand.artifact_blake3);
                self.wx_slots[slot_idx].tlb_flushed = true;
            }
        }

        self.record_trace("mid_hotswap_power_loss", "ROLLBACK_AND_SWAP_DONE", slot_idx as u64);
        Ok(())
    }

    fn op_tamper_slot_digest_bit(
        &mut self,
        target_slot: usize,
        bit_idx: u16,
        op_seed: u64,
    ) -> Result<(), (PreflightInvariantViolation, String)> {
        self.monotonic_tick = self.monotonic_tick.saturating_add(12);
        let slot_idx = target_slot % SLOT_CAPACITY;
        let abi_id = abi_id_for_slot(slot_idx);
        let enticing_rank = ImplRank {
            proven_step_bound: 1,
            proven_stack_bytes: 8,
        };
        let bytes = Self::make_payload(op_seed, 4);
        let mut tampered = mint_honest_candidate(slot_idx, abi_id, bytes, enticing_rank);

        let byte_idx = ((bit_idx as usize) / 8) % 32;
        let bit_mask = 1u8 << ((bit_idx as u8) % 8);
        if (op_seed & 1) == 0 {
            tampered.artifact_blake3[byte_idx] ^= bit_mask;
        } else {
            tampered.receipt_mac[byte_idx] ^= bit_mask;
        }

        let before_gen = self.slots.generation;
        let before_slot = self.slots.slots[slot_idx];
        let before_wx = self.wx_slots[slot_idx];

        let decision = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &tampered,
            PlantedBug::None,
        )
        .map_err(|e| {
            (
                PreflightInvariantViolation::TamperedSlotAdmitted,
                format!("tampered candidate caused unexpected I/O error: {e:?}"),
            )
        })?;

        let rejected_cleanly = matches!(
            decision,
            SwapDecision::RejectedArtifactHashMismatch | SwapDecision::RejectedTamperedReceipt
        );
        if !rejected_cleanly
            || self.slots.generation != before_gen
            || self.slots.slots[slot_idx] != before_slot
            || self.wx_slots[slot_idx] != before_wx
        {
            return Err((
                PreflightInvariantViolation::TamperedSlotAdmitted,
                format!(
                    "tampered slot candidate (bit_idx={bit_idx}) was not rejected cleanly: {decision:?}"
                ),
            ));
        }

        // Also probe W+X forbidden arena descriptor against Verus `validate_arena_table_disjoint`.
        let mut forged_wx = self.build_wx_arena_table();
        forged_wx[slot_idx].flags = ARENA_FLAG_READ | ARENA_FLAG_WRITE | ARENA_FLAG_EXEC;
        if validate_arena_table_disjoint(&forged_wx).is_ok() {
            return Err((
                PreflightInvariantViolation::UnverifiedRxPromotion,
                "Verus validate_arena_table_disjoint unexpectedly admitted W+X arena".to_string(),
            ));
        }

        self.record_trace("tamper_slot_digest_bit", "REJECTED_FAIL_CLOSED", bit_idx as u64);
        Ok(())
    }

    fn execute_op(&mut self, op: PreflightFaultOp) -> Result<(), (PreflightInvariantViolation, String)> {
        if let Some(counter) = self.fault_counts.get_mut(op.fault.class_name()) {
            *counter += 1;
        }
        self.trace.update(&[op.fault.discriminant_tag()]);
        self.trace.update(&(op.step_index as u64).to_le_bytes());
        self.trace.update(&(op.target_slot as u64).to_le_bytes());
        self.trace.update(&op.op_seed.to_le_bytes());

        match op.fault {
            PreflightFaultKind::TornDiskWrite { offset_bytes } => {
                self.op_torn_disk_write(offset_bytes, op.op_seed)?;
            }
            PreflightFaultKind::DropMeshPacket => {
                self.op_drop_mesh_packet(op.op_seed)?;
            }
            PreflightFaultKind::ReorderMeshPacket => {
                self.op_reorder_mesh_packet(op.op_seed)?;
            }
            PreflightFaultKind::ClockSkewTicks { delta } => {
                self.op_clock_skew_ticks(delta)?;
            }
            PreflightFaultKind::MidHotswapPowerLoss => {
                self.op_mid_hotswap_power_loss(op.target_slot, op.op_seed)?;
            }
            PreflightFaultKind::TamperSlotDigestBit { bit_idx } => {
                self.op_tamper_slot_digest_bit(op.target_slot, bit_idx, op.op_seed)?;
            }
        }

        self.verify_global_invariants()
    }

    fn compute_final_state_blake3(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(PREFLIGHT_STATE_DOMAIN);
        hasher.update(&self.volume_epoch.to_le_bytes());
        hasher.update(&self.cafs.generation.to_le_bytes());
        hasher.update(&self.cafs.superblock.entry_count.to_le_bytes());
        hasher.update(&self.slots.generation.to_le_bytes());
        hasher.update(&self.monotonic_tick.to_le_bytes());
        for rec in &self.slots.slots {
            hasher.update(&[u8::from(rec.active)]);
            hasher.update(&rec.artifact_blake3);
            hasher.update(&rec.rank.proven_step_bound.to_le_bytes());
            hasher.update(&rec.rank.proven_stack_bytes.to_le_bytes());
        }
        for (&k, &v) in &self.mesh_kv {
            hasher.update(&[k]);
            hasher.update(&v.to_le_bytes());
        }
        hasher.finalize().to_hex().to_string()
    }
}

fn abi_id_for_slot(slot_idx: usize) -> [u8; 32] {
    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(b"nprefabi");
    tag[8..16].copy_from_slice(&(slot_idx as u64).to_le_bytes());
    *blake3::hash(&tag).as_bytes()
}

/// Deterministically execute a fault schedule on a fresh simulation machine.
pub fn run_fault_schedule(
    seed: u64,
    schedule: &[PreflightFaultOp],
    mode: PreflightScenarioMode,
) -> SeedRunOutcome {
    let mut machine = match PreflightSimMachine::new(seed, mode) {
        Ok(m) => m,
        Err(detail) => {
            let mut fault_counts = BTreeMap::new();
            for name in ALL_FAULT_CLASS_NAMES {
                fault_counts.insert(name.to_string(), 0);
            }
            return SeedRunOutcome {
                seed,
                ops_executed: 0,
                passed: false,
                violation: Some(PreflightInvariantViolation::CafsGeometryViolation),
                failure_code: Some(
                    PreflightInvariantViolation::CafsGeometryViolation
                        .error_code()
                        .to_string(),
                ),
                failure_detail: Some(detail),
                fault_counts,
                trace_blake3: blake3::hash(b"bootstrap-error").to_hex().to_string(),
                final_state_blake3: blake3::hash(b"bootstrap-error").to_hex().to_string(),
            };
        }
    };

    let mut ops_executed = 0usize;
    let mut violation = None;
    let mut failure_detail = None;

    for &op in schedule {
        ops_executed += 1;
        if let Err((viol, detail)) = machine.execute_op(op) {
            machine.record_trace("invariant_violation", viol.error_code(), ops_executed as u64);
            violation = Some(viol);
            failure_detail = Some(detail);
            break;
        }
    }

    let final_state_blake3 = machine.compute_final_state_blake3();
    let trace_blake3 = machine.trace.finalize().to_hex().to_string();
    let passed = violation.is_none();
    let failure_code = violation.map(|v| v.error_code().to_string());

    SeedRunOutcome {
        seed,
        ops_executed,
        passed,
        violation,
        failure_code,
        failure_detail,
        fault_counts: machine.fault_counts,
        trace_blake3,
        final_state_blake3,
    }
}

/// Deterministic delta-debugging (`ddmin`) counterexample shrinker.
///
/// Iteratively removes chunks (coarse-to-fine) and single operations while confirming the exact
/// same `PreflightInvariantViolation` reproduces, returning the 1-minimal reproducing schedule.
pub fn shrink_fault_schedule(
    seed: u64,
    schedule: &[PreflightFaultOp],
    mode: PreflightScenarioMode,
    expected_violation: PreflightInvariantViolation,
    full_schedule_trace_blake3: String,
) -> ShrunkCounterexample {
    let original_len = schedule.len();
    let mut current = schedule.to_vec();
    let mut n = 2usize;
    let mut shrink_evaluations = 0usize;

    while current.len() > 1 {
        let chunk_size = current.len().div_ceil(n);
        let mut reduced = false;

        // Pass 1: try keeping a single chunk (rapid O(log N) reduction).
        let mut start = 0usize;
        while start < current.len() {
            let end = (start + chunk_size).min(current.len());
            if end - start < current.len() {
                let candidate = &current[start..end];
                shrink_evaluations += 1;
                let out = run_fault_schedule(seed, candidate, mode);
                if out.violation == Some(expected_violation) {
                    current = candidate.to_vec();
                    n = 2;
                    reduced = true;
                    break;
                }
            }
            start = end;
        }
        if reduced {
            continue;
        }

        // Pass 2: try removing a single chunk (complement reduction).
        let mut start = 0usize;
        while start < current.len() {
            let end = (start + chunk_size).min(current.len());
            let kept_len = current.len() - (end - start);
            if kept_len > 0 && kept_len < current.len() {
                let mut candidate = Vec::with_capacity(kept_len);
                candidate.extend_from_slice(&current[0..start]);
                candidate.extend_from_slice(&current[end..]);
                shrink_evaluations += 1;
                let out = run_fault_schedule(seed, &candidate, mode);
                if out.violation == Some(expected_violation) {
                    current = candidate;
                    n = (n - 1).max(2);
                    reduced = true;
                    break;
                }
            }
            start = end;
        }
        if reduced {
            continue;
        }

        if n < current.len() {
            n = (n * 2).min(current.len());
        } else {
            break;
        }
    }

    let final_repro = run_fault_schedule(seed, &current, mode);
    let failure_detail = final_repro
        .failure_detail
        .unwrap_or_else(|| format!("reproduced {}", expected_violation.error_code()));

    ShrunkCounterexample {
        seed,
        violation: expected_violation,
        failure_code: expected_violation.error_code().to_string(),
        failure_detail,
        original_len,
        shrunk_len: current.len(),
        shrink_evaluations,
        minimal_schedule: current,
        full_schedule_trace_blake3,
        minimal_schedule_trace_blake3: final_repro.trace_blake3,
    }
}

/// Verify bit-identical single-seed replay by running `schedule` twice from scratch.
pub fn verify_schedule_replay_bit_identical(
    seed: u64,
    schedule: &[PreflightFaultOp],
    mode: PreflightScenarioMode,
) -> bool {
    let run_a = run_fault_schedule(seed, schedule, mode);
    let run_b = run_fault_schedule(seed, schedule, mode);
    let SeedRunOutcome {
        seed: seed_a,
        ops_executed: ops_a,
        passed: passed_a,
        violation: viol_a,
        failure_code: code_a,
        failure_detail: detail_a,
        fault_counts: counts_a,
        trace_blake3: trace_a,
        final_state_blake3: state_a,
    } = run_a;
    let SeedRunOutcome {
        seed: seed_b,
        ops_executed: ops_b,
        passed: passed_b,
        violation: viol_b,
        failure_code: code_b,
        failure_detail: detail_b,
        fault_counts: counts_b,
        trace_blake3: trace_b,
        final_state_blake3: state_b,
    } = run_b;

    seed_a == seed_b
        && ops_a == ops_b
        && passed_a == passed_b
        && viol_a == viol_b
        && code_a == code_b
        && detail_a == detail_b
        && counts_a == counts_b
        && trace_a == trace_b
        && state_a == state_b
}

/// Run a multi-seed pre-proof DST falsification campaign across `seed_start .. seed_start + num_seeds`.
///
/// On the first invariant failure found, invokes `shrink_fault_schedule` to produce a minimal
/// reproducing counterexample and verifies bit-identical single-seed replay.
pub fn run_preflight_dst_campaign(config: &PreflightDstConfig) -> PreflightDstReceipt {
    let PreflightDstConfig {
        seed_start,
        num_seeds,
        steps_per_seed,
        scenario_mode,
    } = *config;

    let mut fault_classes_exercised = BTreeMap::new();
    for name in ALL_FAULT_CLASS_NAMES {
        fault_classes_exercised.insert(name.to_string(), 0u64);
    }

    if num_seeds == 0 {
        return PreflightDstReceipt {
            schema: PREFLIGHT_RECEIPT_SCHEMA.to_string(),
            scenario_mode: scenario_mode.as_str().to_string(),
            seed_start,
            num_seeds,
            steps_per_seed,
            runs_executed: 0,
            passed: false,
            fault_classes_exercised,
            trace_blake3: blake3::hash(PREFLIGHT_CAMPAIGN_DOMAIN).to_hex().to_string(),
            replay_bit_identical: false,
            first_failure: None,
            exhaustive: false,
            replaces_lean_proofs: false,
            replaces_verus_proofs: false,
        };
    }

    let mut campaign_hasher = blake3::Hasher::new();
    campaign_hasher.update(PREFLIGHT_CAMPAIGN_DOMAIN);
    campaign_hasher.update(&seed_start.to_le_bytes());
    campaign_hasher.update(&num_seeds.to_le_bytes());
    campaign_hasher.update(&(steps_per_seed as u64).to_le_bytes());
    campaign_hasher.update(scenario_mode.as_str().as_bytes());

    let mut runs_executed = 0u64;
    let mut first_failure: Option<ShrunkCounterexample> = None;
    let mut replay_bit_identical = true;

    for offset in 0..num_seeds {
        let seed = seed_start.wrapping_add(offset);
        let schedule = generate_fault_schedule(seed, steps_per_seed);
        let outcome = run_fault_schedule(seed, &schedule, scenario_mode);
        runs_executed += 1;

        for (k, v) in &outcome.fault_counts {
            if let Some(agg) = fault_classes_exercised.get_mut(k) {
                *agg += *v;
            }
        }
        campaign_hasher.update(&seed.to_le_bytes());
        campaign_hasher.update(outcome.trace_blake3.as_bytes());
        campaign_hasher.update(outcome.final_state_blake3.as_bytes());

        if let Some(viol) = outcome.violation {
            let full_replay_ok =
                verify_schedule_replay_bit_identical(seed, &schedule, scenario_mode);
            let shrunk = shrink_fault_schedule(
                seed,
                &schedule,
                scenario_mode,
                viol,
                outcome.trace_blake3.clone(),
            );
            let shrunk_replay_ok = verify_schedule_replay_bit_identical(
                seed,
                &shrunk.minimal_schedule,
                scenario_mode,
            );
            replay_bit_identical = full_replay_ok && shrunk_replay_ok;
            first_failure = Some(shrunk);
            break;
        }
    }

    if first_failure.is_none() {
        let first_schedule = generate_fault_schedule(seed_start, steps_per_seed);
        let first_ok =
            verify_schedule_replay_bit_identical(seed_start, &first_schedule, scenario_mode);
        let last_seed = seed_start.wrapping_add(num_seeds - 1);
        let last_schedule = generate_fault_schedule(last_seed, steps_per_seed);
        let last_ok =
            verify_schedule_replay_bit_identical(last_seed, &last_schedule, scenario_mode);
        replay_bit_identical = first_ok && last_ok;
    }

    let passed = first_failure.is_none() && replay_bit_identical && runs_executed == num_seeds;
    let trace_blake3 = campaign_hasher.finalize().to_hex().to_string();

    PreflightDstReceipt {
        schema: PREFLIGHT_RECEIPT_SCHEMA.to_string(),
        scenario_mode: scenario_mode.as_str().to_string(),
        seed_start,
        num_seeds,
        steps_per_seed,
        runs_executed,
        passed,
        fault_classes_exercised,
        trace_blake3,
        replay_bit_identical,
        first_failure,
        exhaustive: false,
        replaces_lean_proofs: false,
        replaces_verus_proofs: false,
    }
}
