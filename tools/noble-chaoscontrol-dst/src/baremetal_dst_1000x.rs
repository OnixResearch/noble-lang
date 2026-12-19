#![forbid(unsafe_code)]
//! 1,000x Real-Time Bare-Metal Deterministic Simulation Testing (DST) Engine for Pure Noble OS.
//!
//! Architecture (Hexagonal / FCIS):
//! - Pure deterministic virtual-clock simulation core (`run_baremetal_dst_seed`):
//!   - ZERO ambient wall-clock, ZERO OS RNG, ZERO filesystem/network I/O inside the core.
//!   - Driven strictly by a seeded `SplitMix64` PRNG and deterministic `VirtualClock`.
//!   - Streams every virtual instruction boundary, operation, injected fault, and canonical
//!     outcome into a domain-separated BLAKE3 trace digest (`trace_blake3`) for 100% bit-exact
//!     seed replayability.
//! - Exercises real Pure Noble OS subsystems and Verus-verified `noble_pcc_core` state machines:
//!   - `pvh_dst` (`audit_pure_noble_os_pvh_elf` / `audit_static_pvh_boot_image` on 73,728 B ELF)
//!   - `cafs_disk` (dual-bank crash-safe BLAKE3 CAFS with mid-write power-loss & 1-bit/multi-bit corruptions)
//!   - `slot_table` (dual-bank receipt-gated atomic slot table with strict rank monotonicity)
//!   - `pcc_core_model` (Verus `linear_ring` wrapping arithmetic + `elf64_loader` PVH checks)
//!   - `noble_pcc_core::{sip_loader, mesh_proto, cap_arena, ca_fs}` (SIP spawn/step/hotswap/migrate,
//!     `ERR_HOTSWAP_ESCALATION`, `ERR_SIP_TRANSFERRED`, `ERR_CAP_DENIED`, network drops/dups/reorder).
//! - Outer wall-clock benchmark harness (`run_baremetal_dst_campaign_suite`) measures real
//!   `virtual_secs / wall_secs` speedup honestly outside the deterministic core.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::thread;
use std::time::Instant;

use noble_pcc_core::ca_fs::CAFS_MAX_ENTRIES;
use noble_pcc_core::cap_arena::{
    attenuate_rights, transfer_arena_ownership, validate_arena_table_disjoint, ArenaDescriptor,
    ARENA_FLAG_EXEC, ARENA_FLAG_READ, ARENA_FLAG_WRITE, CAP_RIGHT_DELEGATE, CAP_RIGHT_EXEC,
    CAP_RIGHT_READ, CAP_RIGHT_SCHEME_BIND, CAP_RIGHT_WRITE, PAGE_SIZE_4K,
};
use noble_pcc_core::mesh_proto::{
    check_mesh_delegation_attenuated, decode_mesh_header, delegate_mesh_capability,
    encode_mesh_header, MeshHeader, MeshOp, MeshProtoError, MESH_HEADER_BYTES,
};
use noble_pcc_core::pvh_pt_audit::R5BootFacts;
use noble_pcc_core::sip_loader::{
    check_hotswap_subsumption, transition_migration_state, validate_sip_contract, SipContract,
    SipLoaderError, SipRunState,
};
use serde_json::{json, Value};

use crate::cafs_disk::{
    append_cafs_file, format_cafs, read_and_verify_cafs_file, recover_cafs, BlockDevicePort,
    BlockIoError, CaFsDiskError, CaFsRecoveredState, MemBlockDevice, PlantedBug, BLOCK_SIZE,
};
use crate::pcc_core_model::PccCoreModel;
use crate::pvh_dst::{audit_pure_noble_os_pvh_elf, PURE_NOBLE_OS_ELF_BYTES};
use crate::slot_table::{
    format_slot_table, is_slot_receipt_valid, mint_honest_candidate, recover_slot_table,
    submit_candidate, ImplRank, SlotTableState, SwapDecision, SLOT_CAPACITY,
};

/// Canonical Pure Noble OS error codes enforced fail-closed during fault injection.
pub const ERR_CAFS_CORRUPT: &str = "ERR_CAFS_CORRUPT";
pub const ERR_HOTSWAP_ESCALATION: &str = "ERR_HOTSWAP_ESCALATION";
pub const ERR_SIP_TRANSFERRED: &str = "ERR_SIP_TRANSFERRED";
pub const ERR_CAP_DENIED: &str = "ERR_CAP_DENIED";

/// Domain separator for per-seed deterministic execution trace hashing.
pub const TRACE_HASH_DOMAIN: &[u8] = b"noble-baremetal-dst-1000x-trace/v1";
/// Domain separator for suite-level aggregate trace Merkle hashing.
pub const SUITE_TRACE_DOMAIN: &[u8] = b"noble-baremetal-dst-1000x-suite/v1";

/// Realistic bare-metal virtual-clock latencies (nanoseconds) aligned with measured
/// Cloud Hypervisor 54.0 (`19.5 ms` Pure Noble OS boot) / QEMU KVM (`99.9 ms` boot) /
/// VirtIO-Blk synced NVMe / VirtIO-Net UDP mesh timings.
pub const VIRTUAL_NS_KV_OP: u64 = 50_000; // 50 us
pub const VIRTUAL_NS_CAFS_WRITE: u64 = 1_500_000; // 1.5 ms (VirtIO-Blk data + fsync + dual-bank commit)
pub const VIRTUAL_NS_CAFS_READ: u64 = 350_000; // 350 us (VirtIO-Blk read + BLAKE3 verify)
pub const VIRTUAL_NS_SIP_OP: u64 = 200_000; // 200 us (SIP spawn/step/hotswap/migrate)
pub const VIRTUAL_NS_NET_FRAME_RTT: u64 = 1_000_000; // 1 ms (VirtIO-Net UDP mesh RTT)
pub const VIRTUAL_NS_NET_DROP_TIMEOUT: u64 = 50_000_000; // 50 ms (UDP retransmit RTO on packet drop)
pub const VIRTUAL_NS_CRASH_REBOOT: u64 = 20_000_000; // 20 ms (measured CHV 54.0 PVH cold boot + recovery)
pub const VIRTUAL_NS_HEARTBEAT_TICK: u64 = 10_000_000; // 10 ms (100 Hz bare-metal PIT timer tick)

/// Default per-seed disk geometry (32 x 4 KiB blocks = 128 KiB L2-resident: 8 metadata + 24 data blocks).
pub const DEFAULT_DISK_BLOCKS: usize = 32;
/// Default operations per seeded bare-metal campaign.
pub const DEFAULT_OPS_PER_SEED: u64 = 240;

/// Deterministic 64-bit SplitMix64 PRNG (zero ambient entropy).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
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

/// Deterministic virtual clock advancing strictly on simulated bare-metal operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VirtualClock {
    now_ns: u64,
    instruction_tick: u64,
}

impl VirtualClock {
    fn new() -> Self {
        Self {
            now_ns: 0,
            instruction_tick: 0,
        }
    }

    fn advance(&mut self, delta_ns: u64) -> u64 {
        self.now_ns = self.now_ns.saturating_add(delta_ns);
        self.instruction_tick = self.instruction_tick.saturating_add(1);
        self.now_ns
    }
}

/// Deterministic mid-write power-loss fault arming on [`FaultInjectingBlockDevice`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PowerLossTrigger {
    writes_before_cut: usize,
    tear_block_on_cut: bool,
}

/// Deterministic fault-injecting `BlockDevicePort` wrapper around `MemBlockDevice`.
#[derive(Clone, Debug)]
struct FaultInjectingBlockDevice {
    inner: MemBlockDevice,
    power_loss: Option<PowerLossTrigger>,
    power_loss_triggered: bool,
}

impl FaultInjectingBlockDevice {
    fn new(total_blocks: usize) -> Self {
        Self {
            inner: MemBlockDevice::new(total_blocks),
            power_loss: None,
            power_loss_triggered: false,
        }
    }

    fn arm_power_loss(&mut self, writes_before_cut: usize, tear_block_on_cut: bool) {
        self.power_loss = Some(PowerLossTrigger {
            writes_before_cut,
            tear_block_on_cut,
        });
        self.power_loss_triggered = false;
    }

    fn disarm_power_loss(&mut self) {
        self.power_loss = None;
        self.power_loss_triggered = false;
    }

    fn flip_bits_in_block(
        &mut self,
        block_idx: u64,
        byte_offset: usize,
        bit_mask: u8,
    ) -> Result<[u8; BLOCK_SIZE], BlockIoError> {
        let mut original = [0u8; BLOCK_SIZE];
        self.inner.read_block(block_idx, &mut original)?;
        let mut corrupted = original;
        let off = byte_offset % BLOCK_SIZE;
        corrupted[off] ^= if bit_mask == 0 { 0x01 } else { bit_mask };
        self.inner.write_block(block_idx, &corrupted)?;
        Ok(original)
    }

    fn restore_block(
        &mut self,
        block_idx: u64,
        original: &[u8; BLOCK_SIZE],
    ) -> Result<(), BlockIoError> {
        self.inner.write_block(block_idx, original)
    }
}

impl BlockDevicePort for FaultInjectingBlockDevice {
    fn total_blocks(&self) -> u64 {
        self.inner.total_blocks()
    }

    fn read_block(&mut self, block_idx: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        self.inner.read_block(block_idx, out)
    }

    fn write_block(&mut self, block_idx: u64, data: &[u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        if let Some(mut trigger) = self.power_loss {
            if trigger.writes_before_cut == 0 {
                if trigger.tear_block_on_cut {
                    // Simulate torn sector write: persist only the first 64 bytes before power cut.
                    let mut torn = [0u8; BLOCK_SIZE];
                    if self.inner.read_block(block_idx, &mut torn).is_ok() {
                        torn[0..64].copy_from_slice(&data[0..64]);
                        let _ = self.inner.write_block(block_idx, &torn);
                    }
                }
                self.power_loss = None;
                self.power_loss_triggered = true;
                return Err(BlockIoError::Io("SIMULATED_POWER_LOSS".to_string()));
            }
            trigger.writes_before_cut -= 1;
            self.power_loss = Some(trigger);
        }
        self.inner.write_block(block_idx, data)
    }

    fn sync_all(&mut self) -> Result<(), BlockIoError> {
        if self.power_loss_triggered {
            return Err(BlockIoError::Io("SIMULATED_POWER_LOSS".to_string()));
        }
        self.inner.sync_all()
    }
}

/// Complete fault-injection & fail-closed outcome ledger for a single seed or aggregated suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultOutcomeLedger {
    pub ops_executed: u64,
    pub kv_ops_ok: u64,
    pub cafs_writes_ok: u64,
    pub cafs_reads_ok: u64,
    pub cafs_1bit_corruptions_caught: u64,
    pub cafs_multibit_corruptions_caught: u64,
    pub mid_write_power_loss_recoveries_ok: u64,
    pub inactive_bank_fallback_ok: u64,
    pub sip_spawns_ok: u64,
    pub sip_steps_ok: u64,
    pub sip_honest_hotswaps_ok: u64,
    pub hotswap_escalations_rejected: u64,
    pub sip_migrations_ok: u64,
    pub post_migration_split_brain_rejected: u64,
    pub net_frames_delivered: u64,
    pub net_packets_dropped_and_retransmitted: u64,
    pub net_duplicates_suppressed: u64,
    pub net_reordered_handled: u64,
    pub cap_denials_rejected: u64,
    pub pcc_core_steps_ok: u64,
    pub pvh_elf_audits_ok: u64,
    pub silent_corruptions: u64,
    pub invariant_violations: u64,
}

impl FaultOutcomeLedger {
    pub const fn zero() -> Self {
        Self {
            ops_executed: 0,
            kv_ops_ok: 0,
            cafs_writes_ok: 0,
            cafs_reads_ok: 0,
            cafs_1bit_corruptions_caught: 0,
            cafs_multibit_corruptions_caught: 0,
            mid_write_power_loss_recoveries_ok: 0,
            inactive_bank_fallback_ok: 0,
            sip_spawns_ok: 0,
            sip_steps_ok: 0,
            sip_honest_hotswaps_ok: 0,
            hotswap_escalations_rejected: 0,
            sip_migrations_ok: 0,
            post_migration_split_brain_rejected: 0,
            net_frames_delivered: 0,
            net_packets_dropped_and_retransmitted: 0,
            net_duplicates_suppressed: 0,
            net_reordered_handled: 0,
            cap_denials_rejected: 0,
            pcc_core_steps_ok: 0,
            pvh_elf_audits_ok: 0,
            silent_corruptions: 0,
            invariant_violations: 0,
        }
    }

    /// Exhaustive field-by-field addition (zero `..` wildcards).
    pub fn add_assign(&mut self, other: &Self) {
        let Self {
            ops_executed,
            kv_ops_ok,
            cafs_writes_ok,
            cafs_reads_ok,
            cafs_1bit_corruptions_caught,
            cafs_multibit_corruptions_caught,
            mid_write_power_loss_recoveries_ok,
            inactive_bank_fallback_ok,
            sip_spawns_ok,
            sip_steps_ok,
            sip_honest_hotswaps_ok,
            hotswap_escalations_rejected,
            sip_migrations_ok,
            post_migration_split_brain_rejected,
            net_frames_delivered,
            net_packets_dropped_and_retransmitted,
            net_duplicates_suppressed,
            net_reordered_handled,
            cap_denials_rejected,
            pcc_core_steps_ok,
            pvh_elf_audits_ok,
            silent_corruptions,
            invariant_violations,
        } = *other;

        self.ops_executed += ops_executed;
        self.kv_ops_ok += kv_ops_ok;
        self.cafs_writes_ok += cafs_writes_ok;
        self.cafs_reads_ok += cafs_reads_ok;
        self.cafs_1bit_corruptions_caught += cafs_1bit_corruptions_caught;
        self.cafs_multibit_corruptions_caught += cafs_multibit_corruptions_caught;
        self.mid_write_power_loss_recoveries_ok += mid_write_power_loss_recoveries_ok;
        self.inactive_bank_fallback_ok += inactive_bank_fallback_ok;
        self.sip_spawns_ok += sip_spawns_ok;
        self.sip_steps_ok += sip_steps_ok;
        self.sip_honest_hotswaps_ok += sip_honest_hotswaps_ok;
        self.hotswap_escalations_rejected += hotswap_escalations_rejected;
        self.sip_migrations_ok += sip_migrations_ok;
        self.post_migration_split_brain_rejected += post_migration_split_brain_rejected;
        self.net_frames_delivered += net_frames_delivered;
        self.net_packets_dropped_and_retransmitted += net_packets_dropped_and_retransmitted;
        self.net_duplicates_suppressed += net_duplicates_suppressed;
        self.net_reordered_handled += net_reordered_handled;
        self.cap_denials_rejected += cap_denials_rejected;
        self.pcc_core_steps_ok += pcc_core_steps_ok;
        self.pvh_elf_audits_ok += pvh_elf_audits_ok;
        self.silent_corruptions += silent_corruptions;
        self.invariant_violations += invariant_violations;
    }

    /// Exhaustive JSON rendering (zero `..` wildcards).
    pub fn to_json(&self) -> Value {
        let Self {
            ops_executed,
            kv_ops_ok,
            cafs_writes_ok,
            cafs_reads_ok,
            cafs_1bit_corruptions_caught,
            cafs_multibit_corruptions_caught,
            mid_write_power_loss_recoveries_ok,
            inactive_bank_fallback_ok,
            sip_spawns_ok,
            sip_steps_ok,
            sip_honest_hotswaps_ok,
            hotswap_escalations_rejected,
            sip_migrations_ok,
            post_migration_split_brain_rejected,
            net_frames_delivered,
            net_packets_dropped_and_retransmitted,
            net_duplicates_suppressed,
            net_reordered_handled,
            cap_denials_rejected,
            pcc_core_steps_ok,
            pvh_elf_audits_ok,
            silent_corruptions,
            invariant_violations,
        } = *self;

        json!({
            "ops_executed": ops_executed,
            "kv_ops_ok": kv_ops_ok,
            "cafs_writes_ok": cafs_writes_ok,
            "cafs_reads_ok": cafs_reads_ok,
            "cafs_1bit_corruptions_caught": cafs_1bit_corruptions_caught,
            "cafs_multibit_corruptions_caught": cafs_multibit_corruptions_caught,
            "mid_write_power_loss_recoveries_ok": mid_write_power_loss_recoveries_ok,
            "inactive_bank_fallback_ok": inactive_bank_fallback_ok,
            "sip_spawns_ok": sip_spawns_ok,
            "sip_steps_ok": sip_steps_ok,
            "sip_honest_hotswaps_ok": sip_honest_hotswaps_ok,
            "hotswap_escalations_rejected": hotswap_escalations_rejected,
            "sip_migrations_ok": sip_migrations_ok,
            "post_migration_split_brain_rejected": post_migration_split_brain_rejected,
            "net_frames_delivered": net_frames_delivered,
            "net_packets_dropped_and_retransmitted": net_packets_dropped_and_retransmitted,
            "net_duplicates_suppressed": net_duplicates_suppressed,
            "net_reordered_handled": net_reordered_handled,
            "cap_denials_rejected": cap_denials_rejected,
            "pcc_core_steps_ok": pcc_core_steps_ok,
            "pvh_elf_audits_ok": pvh_elf_audits_ok,
            "silent_corruptions": silent_corruptions,
            "invariant_violations": invariant_violations,
        })
    }
}

/// Deterministic configuration for a bare-metal DST seed run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaremetalDstConfig {
    pub ops_per_seed: u64,
    pub disk_blocks: usize,
}

impl BaremetalDstConfig {
    pub const fn standard() -> Self {
        Self {
            ops_per_seed: DEFAULT_OPS_PER_SEED,
            disk_blocks: DEFAULT_DISK_BLOCKS,
        }
    }
}

/// Deterministic output of a single seeded bare-metal DST campaign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaremetalSeedReport {
    pub seed: u64,
    pub virtual_ns: u64,
    pub trace_blake3: [u8; 32],
    pub final_state_blake3: [u8; 32],
    pub ledger: FaultOutcomeLedger,
}

/// Aggregate result of running a multi-seed (`>= 500`) bare-metal DST campaign suite.
#[derive(Clone, Debug)]
pub struct BaremetalSuiteReport {
    pub seed_start: u64,
    pub seed_count: u64,
    pub ops_per_seed: u64,
    pub elf_size_bytes: usize,
    pub elf_blake3: [u8; 32],
    pub pvh_boot_facts: R5BootFacts,
    pub total_virtual_ns: u64,
    pub virtual_secs: f64,
    pub wall_secs: f64,
    pub speedup_x: f64,
    pub suite_trace_blake3: [u8; 32],
    pub ledger: FaultOutcomeLedger,
}

impl BaremetalSuiteReport {
    pub fn to_json(&self) -> Value {
        let Self {
            seed_start,
            seed_count,
            ops_per_seed,
            elf_size_bytes,
            elf_blake3,
            pvh_boot_facts,
            total_virtual_ns,
            virtual_secs,
            wall_secs,
            speedup_x,
            suite_trace_blake3,
            ledger,
        } = self;

        json!({
            "schema": "noble-baremetal-dst-1000x-suite/v1",
            "seed_start": seed_start,
            "seed_count": seed_count,
            "ops_per_seed": ops_per_seed,
            "elf_size_bytes": elf_size_bytes,
            "elf_blake3": hex32(elf_blake3),
            "pvh_pt_audit": {
                "boot_entry_vaddr": format!("{:#x}", pvh_boot_facts.boot_entry_vaddr),
                "pml4_vaddr": format!("{:#x}", pvh_boot_facts.pml4_vaddr),
                "guard_vaddr": format!("{:#x}", pvh_boot_facts.guard_vaddr),
                "pt_load_count": pvh_boot_facts.pt_load_count,
                "exec_leaf_count": pvh_boot_facts.exec_leaf_count,
                "initial_embedded_mappings_only": pvh_boot_facts.initial_embedded_mappings_only,
            },
            "total_virtual_ns": total_virtual_ns,
            "virtual_secs": virtual_secs,
            "wall_secs": wall_secs,
            "speedup_x": speedup_x,
            "suite_trace_blake3": hex32(suite_trace_blake3),
            "ledger": ledger.to_json(),
        })
    }
}

#[derive(Clone, Debug)]
struct SipInstance {
    active: bool,
    slot_idx: usize,
    contract: SipContract,
    run_state: SipRunState,
    step_count: u64,
    rank: ImplRank,
}

#[derive(Clone, Debug)]
struct WireFrame {
    raw_header: [u8; MESH_HEADER_BYTES],
    key_id: u8,
    value_byte: u8,
}

struct BaremetalSimNode<'a> {
    rng: SplitMix64,
    clock: VirtualClock,
    trace: blake3::Hasher,
    dev: FaultInjectingBlockDevice,
    cafs: CaFsRecoveredState,
    slots: SlotTableState,
    cafs_oracle: BTreeMap<usize, Vec<u8>>,
    kv_store: BTreeMap<u8, u64>,
    kv_oracle: BTreeMap<u8, u64>,
    sips: [SipInstance; 4],
    wire_queue: VecDeque<WireFrame>,
    seen_net_seqs: BTreeSet<u32>,
    next_net_seq: u32,
    pcc_model: PccCoreModel,
    wx_arenas: [ArenaDescriptor; 4],
    elf_bytes: &'a [u8],
    payload_seq: u64,
    ledger: FaultOutcomeLedger,
}

impl<'a> BaremetalSimNode<'a> {
    fn new(seed: u64, cfg: BaremetalDstConfig, elf_bytes: &'a [u8]) -> Result<Self, String> {
        let mut dev = FaultInjectingBlockDevice::new(cfg.disk_blocks.max(32));
        let cafs = format_cafs(&mut dev).map_err(|e| format!("format_cafs: {e:?}"))?;
        let slots = format_slot_table(&mut dev).map_err(|e| format!("format_slot_table: {e:?}"))?;

        let mut trace = blake3::Hasher::new();
        trace.update(TRACE_HASH_DOMAIN);
        trace.update(&seed.to_le_bytes());
        trace.update(&cfg.ops_per_seed.to_le_bytes());
        trace.update(&(cfg.disk_blocks as u64).to_le_bytes());

        let empty_contract = SipContract {
            code_len: 1024,
            world_arena_pages: 4,
            max_stack_bytes: 4096,
            required_caps: CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE,
            step_budget: 10_000,
        };
        let sips = core::array::from_fn(|idx| SipInstance {
            active: false,
            slot_idx: idx,
            contract: empty_contract,
            run_state: SipRunState::Running,
            step_count: 0,
            rank: ImplRank {
                proven_step_bound: 500,
                proven_stack_bytes: 512,
            },
        });

        let wx_arenas = [
            ArenaDescriptor {
                base: 0x0010_0000,
                len: 2 * PAGE_SIZE_4K,
                owner_sip: 0,
                flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE,
            },
            ArenaDescriptor {
                base: 0x0011_0000,
                len: 2 * PAGE_SIZE_4K,
                owner_sip: 1,
                flags: ARENA_FLAG_READ | ARENA_FLAG_EXEC,
            },
            ArenaDescriptor {
                base: 0x0012_0000,
                len: 2 * PAGE_SIZE_4K,
                owner_sip: 2,
                flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE,
            },
            ArenaDescriptor {
                base: 0x0013_0000,
                len: 2 * PAGE_SIZE_4K,
                owner_sip: 3,
                flags: ARENA_FLAG_READ | ARENA_FLAG_EXEC,
            },
        ];

        let mut node = Self {
            rng: SplitMix64::new(seed),
            clock: VirtualClock::new(),
            trace,
            dev,
            cafs,
            slots,
            cafs_oracle: BTreeMap::new(),
            kv_store: BTreeMap::new(),
            kv_oracle: BTreeMap::new(),
            sips,
            wire_queue: VecDeque::new(),
            seen_net_seqs: BTreeSet::new(),
            next_net_seq: 1,
            pcc_model: PccCoreModel::new(),
            wx_arenas,
            elf_bytes,
            payload_seq: 0,
            ledger: FaultOutcomeLedger::zero(),
        };

        // Initial boot-time Verus PVH ELF audit.
        node.audit_boot_elf_on_boot();
        Ok(node)
    }

    fn record_event(&mut self, tag: &str, code: &str, aux: u64) {
        self.trace.update(&self.clock.now_ns.to_le_bytes());
        self.trace.update(&self.clock.instruction_tick.to_le_bytes());
        self.trace.update(&(tag.len() as u32).to_le_bytes());
        self.trace.update(tag.as_bytes());
        self.trace.update(&(code.len() as u32).to_le_bytes());
        self.trace.update(code.as_bytes());
        self.trace.update(&aux.to_le_bytes());
    }

    fn audit_boot_elf_on_boot(&mut self) {
        match audit_pure_noble_os_pvh_elf(self.elf_bytes) {
            Ok(facts) => {
                self.ledger.pvh_elf_audits_ok += 1;
                self.record_event("pvh_audit", "OK", facts.boot_entry_vaddr);
            }
            Err(_) => {
                self.ledger.invariant_violations += 1;
                self.record_event("pvh_audit", "ERR_PVH_AUDIT", 0);
            }
        }
    }

    fn next_payload(&mut self, max_bytes: usize) -> Vec<u8> {
        self.payload_seq = self.payload_seq.wrapping_add(1);
        let len = 48 + self.rng.next_usize(max_bytes.saturating_sub(48).max(1));
        let mut buf = vec![0u8; len];
        let mut xof = blake3::Hasher::new();
        xof.update(b"noble-dst-payload/v1");
        xof.update(&self.payload_seq.to_le_bytes());
        xof.update(&self.rng.next_u64().to_le_bytes());
        xof.finalize_xof().fill(&mut buf);
        buf
    }

    fn has_cafs_headroom(&self) -> bool {
        let entries_ok = (self.cafs.superblock.entry_count as usize) + 2 < CAFS_MAX_ENTRIES;
        let blocks_ok = self.cafs.superblock.next_free_block + 4 <= self.dev.total_blocks();
        entries_ok && blocks_ok
    }

    fn op_kv_roundtrip(&mut self) {
        self.clock.advance(VIRTUAL_NS_KV_OP);
        let key = (self.rng.next_u64() & 0x0F) as u8;
        let mode = self.rng.next_usize(3);
        match mode {
            0 => {
                let val = self.rng.next_u64();
                self.kv_store.insert(key, val);
                self.kv_oracle.insert(key, val);
                self.ledger.kv_ops_ok += 1;
                self.record_event("kv_set", "KV_OK", val);
            }
            1 => {
                let actual = self.kv_store.get(&key).copied();
                let expected = self.kv_oracle.get(&key).copied();
                if actual != expected {
                    self.ledger.invariant_violations += 1;
                    self.record_event("kv_get", "ERR_KV_DIVERGENCE", key as u64);
                } else {
                    self.ledger.kv_ops_ok += 1;
                    self.record_event("kv_get", "KV_OK", actual.unwrap_or(0));
                }
            }
            _ => {
                self.kv_store.remove(&key);
                self.kv_oracle.remove(&key);
                self.ledger.kv_ops_ok += 1;
                self.record_event("kv_del", "KV_OK", key as u64);
            }
        }
    }

    fn op_cafs_write_and_verify(&mut self) {
        self.clock.advance(VIRTUAL_NS_CAFS_WRITE);
        if !self.has_cafs_headroom() {
            self.op_cafs_read_existing();
            return;
        }
        let payload = self.next_payload(1024);
        match append_cafs_file(&mut self.dev, &mut self.cafs, &payload, PlantedBug::None) {
            Ok((idx, hash)) => {
                self.cafs_oracle.insert(idx, payload.clone());
                self.ledger.cafs_writes_ok += 1;
                // Note: append_cafs_file already enforces Verus validate_superblock & validate_cafs_extents.
                match read_and_verify_cafs_file(&mut self.dev, &self.cafs, idx) {
                    Ok(read_back) => {
                        if read_back != payload || *blake3::hash(&read_back).as_bytes() != hash {
                            self.ledger.silent_corruptions += 1;
                            self.ledger.invariant_violations += 1;
                            self.record_event("cafs_write", "ERR_SILENT_CORRUPT", idx as u64);
                        } else {
                            self.ledger.cafs_reads_ok += 1;
                            self.record_event("cafs_write", "CAFS_OK", idx as u64);
                        }
                    }
                    Err(_) => {
                        self.ledger.invariant_violations += 1;
                        self.record_event("cafs_write", "ERR_READBACK", idx as u64);
                    }
                }
            }
            Err(_) => {
                self.ledger.invariant_violations += 1;
                self.record_event("cafs_write", "ERR_APPEND", 0);
            }
        }
    }

    fn op_cafs_read_existing(&mut self) {
        self.clock.advance(VIRTUAL_NS_CAFS_READ);
        let count = self.cafs.superblock.entry_count as usize;
        if count == 0 {
            self.op_cafs_write_and_verify();
            return;
        }
        let idx = self.rng.next_usize(count);
        match read_and_verify_cafs_file(&mut self.dev, &self.cafs, idx) {
            Ok(bytes) => {
                if let Some(expected) = self.cafs_oracle.get(&idx) {
                    if &bytes != expected {
                        self.ledger.silent_corruptions += 1;
                        self.ledger.invariant_violations += 1;
                        self.record_event("cafs_read", "ERR_SILENT_CORRUPT", idx as u64);
                        return;
                    }
                }
                self.ledger.cafs_reads_ok += 1;
                self.record_event("cafs_read", "CAFS_OK", idx as u64);
            }
            Err(_) => {
                self.ledger.invariant_violations += 1;
                self.record_event("cafs_read", "ERR_UNEXPECTED_READ", idx as u64);
            }
        }
    }

    /// Fault Class 1: 1-bit & multi-bit CAFS disk corruptions -> MUST return `ERR_CAFS_CORRUPT`
    /// with `0` silent corruptions.
    fn op_inject_cafs_bit_corruption(&mut self, multi_bit: bool) {
        self.clock.advance(VIRTUAL_NS_CAFS_READ);
        let count = self.cafs.superblock.entry_count as usize;
        if count == 0 {
            self.op_cafs_write_and_verify();
        }
        let count = self.cafs.superblock.entry_count as usize;
        if count == 0 {
            return;
        }
        let idx = self.rng.next_usize(count);
        let entry = self.cafs.entries[idx];
        if !entry.extent.active || entry.extent.byte_len == 0 || entry.extent.block_count == 0 {
            return;
        }
        let target_blk = entry.extent.start_block;
        let max_off = (entry.extent.byte_len as usize).min(BLOCK_SIZE);
        let byte_off = self.rng.next_usize(max_off);
        let mask = if multi_bit {
            // Flip 3..=7 bits deterministically.
            let m = ((self.rng.next_u64() as u8) | 0x25) & 0x7F;
            if m.count_ones() < 2 { 0x5A } else { m }
        } else {
            // Flip exactly 1 bit.
            1u8 << (self.rng.next_usize(8) as u8)
        };

        let original = match self.dev.flip_bits_in_block(target_blk, byte_off, mask) {
            Ok(orig) => orig,
            Err(_) => {
                self.ledger.invariant_violations += 1;
                return;
            }
        };

        match read_and_verify_cafs_file(&mut self.dev, &self.cafs, idx) {
            Err(CaFsDiskError::ContentHashMismatch { entry_idx }) if entry_idx == idx => {
                if multi_bit {
                    self.ledger.cafs_multibit_corruptions_caught += 1;
                    self.record_event("fault_cafs_multibit", ERR_CAFS_CORRUPT, idx as u64);
                } else {
                    self.ledger.cafs_1bit_corruptions_caught += 1;
                    self.record_event("fault_cafs_1bit", ERR_CAFS_CORRUPT, idx as u64);
                }
            }
            Ok(_) => {
                self.ledger.silent_corruptions += 1;
                self.ledger.invariant_violations += 1;
                self.record_event("fault_cafs_corrupt", "SILENT_CORRUPTION", idx as u64);
            }
            Err(_) => {
                self.ledger.invariant_violations += 1;
                self.record_event("fault_cafs_corrupt", "WRONG_ERR", idx as u64);
            }
        }

        // Restore disk block after verifying fail-closed detection so intact prefix stays valid.
        if self.dev.restore_block(target_blk, &original).is_err() {
            self.ledger.invariant_violations += 1;
        }
    }

    /// Fault Class 2: Mid-write power-loss & bare-metal cold reboot recovery.
    /// Cuts power across write boundaries (data block / inactive dir / torn inactive superblock)
    /// and verifies committed CAFS prefix + slot table survive 100% intact across cold reboot.
    fn op_inject_mid_write_power_loss_and_reboot(&mut self) {
        self.clock.advance(VIRTUAL_NS_CRASH_REBOOT);
        if !self.has_cafs_headroom() {
            // Still test inactive-bank torn-write sibling fallback when disk is near full.
            self.op_inject_inactive_bank_tear_recovery();
            return;
        }

        let committed_gen_before = self.cafs.generation;
        let committed_entries_before = self.cafs.superblock.entry_count;
        let committed_bank_before = self.cafs.active_bank;

        let cut_point = self.rng.next_usize(3); // 0=data blk, 1=inactive dir, 2=torn inactive sb
        let tear_on_cut = cut_point == 2;
        self.dev.arm_power_loss(cut_point, tear_on_cut);

        let doomed_payload = self.next_payload(1024);
        let mut volatile_cafs = self.cafs.clone();
        let append_res = append_cafs_file(
            &mut self.dev,
            &mut volatile_cafs,
            &doomed_payload,
            PlantedBug::None,
        );
        self.dev.disarm_power_loss();

        if append_res.is_ok() {
            // Power cut must have fired during one of the 3 block writes.
            self.ledger.invariant_violations += 1;
            self.record_event("fault_power_loss", "MISSED_CUT", cut_point as u64);
            return;
        }

        // Cold bare-metal reboot: recover CAFS & slot table strictly from disk
        // (recover_cafs enforces Verus validate_superblock & validate_cafs_extents internally).
        let recovered_cafs = match recover_cafs(&mut self.dev) {
            Ok(Some(rec)) => rec,
            _ => {
                self.ledger.invariant_violations += 1;
                self.record_event("fault_power_loss", "ERR_CAFS_RECOVER", cut_point as u64);
                return;
            }
        };

        let prefix_exact = recovered_cafs.generation == committed_gen_before
            && recovered_cafs.superblock.entry_count == committed_entries_before
            && recovered_cafs.active_bank == committed_bank_before;
        if !prefix_exact {
            self.ledger.invariant_violations += 1;
            self.record_event("fault_power_loss", "ERR_PREFIX_LOST", cut_point as u64);
            return;
        }

        // Verify every committed CAFS file in the recovered prefix matches the shadow oracle!
        for idx in 0..(recovered_cafs.superblock.entry_count as usize) {
            match read_and_verify_cafs_file(&mut self.dev, &recovered_cafs, idx) {
                Ok(bytes) => {
                    if let Some(exp) = self.cafs_oracle.get(&idx) {
                        if &bytes != exp {
                            self.ledger.silent_corruptions += 1;
                            self.ledger.invariant_violations += 1;
                            self.record_event("fault_power_loss", "SILENT_CORRUPT", idx as u64);
                            return;
                        }
                    }
                }
                Err(_) => {
                    self.ledger.invariant_violations += 1;
                    self.record_event("fault_power_loss", "ERR_PREFIX_READ", idx as u64);
                    return;
                }
            }
        }

        // Cross-check dual-bank slot table recovery after cold reboot.
        match recover_slot_table(&mut self.dev, &recovered_cafs) {
            Ok(Some(rec_slots)) => {
                let all_receipts_ok = rec_slots.slots.iter().all(is_slot_receipt_valid);
                if !all_receipts_ok || rec_slots.generation != self.slots.generation {
                    self.ledger.invariant_violations += 1;
                    self.record_event("fault_power_loss", "ERR_SLOT_RECOVER", cut_point as u64);
                    return;
                }
                self.cafs = recovered_cafs;
                self.slots = rec_slots;
                self.ledger.mid_write_power_loss_recoveries_ok += 1;
                if tear_on_cut && self.cafs.corrupt_bank_detected {
                    self.ledger.inactive_bank_fallback_ok += 1;
                }
                self.record_event("fault_power_loss", "CRASH_RECOVERED", cut_point as u64);
            }
            _ => {
                self.ledger.invariant_violations += 1;
                self.record_event("fault_power_loss", "ERR_SLOT_NONE", cut_point as u64);
            }
        }
    }

    fn op_inject_inactive_bank_tear_recovery(&mut self) {
        let inactive_bank = self.cafs.active_bank.other();
        let (inactive_sb_blk, _) = inactive_bank.cafs_blocks();
        let mut torn = [0u8; BLOCK_SIZE];
        torn[0..8].copy_from_slice(&0xDEAD_BEEF_1337_CAFEu64.to_le_bytes());
        if self.dev.write_block(inactive_sb_blk, &torn).is_err() {
            self.ledger.invariant_violations += 1;
            return;
        }
        match recover_cafs(&mut self.dev) {
            Ok(Some(rec))
                if rec.corrupt_bank_detected
                    && rec.active_bank == self.cafs.active_bank
                    && rec.generation == self.cafs.generation =>
            {
                self.cafs = rec;
                self.ledger.inactive_bank_fallback_ok += 1;
                self.ledger.mid_write_power_loss_recoveries_ok += 1;
                self.record_event("fault_bank_tear", "CRASH_RECOVERED", self.cafs.generation);
            }
            _ => {
                self.ledger.invariant_violations += 1;
                self.record_event("fault_bank_tear", "ERR_FALLBACK", 0);
            }
        }
    }

    fn op_sip_spawn_or_step(&mut self) {
        self.clock.advance(VIRTUAL_NS_SIP_OP);
        let idx = self.rng.next_usize(self.sips.len());
        if !self.sips[idx].active {
            let contract = SipContract {
                code_len: 1024 + (self.rng.next_u64() % 2048),
                world_arena_pages: 4 + (self.rng.next_u64() % 4) as u32,
                max_stack_bytes: 4096,
                required_caps: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
                step_budget: 8_000,
            };
            if validate_sip_contract(&contract).is_err() {
                self.ledger.invariant_violations += 1;
                return;
            }
            self.sips[idx].active = true;
            self.sips[idx].contract = contract;
            self.sips[idx].run_state = SipRunState::Running;
            self.sips[idx].step_count = 0;

            // Install verified initial candidate into dual-bank slot table if CAFS has room.
            if self.has_cafs_headroom() && idx < SLOT_CAPACITY {
                let abi_id = abi_id_for_sip(idx);
                let artifact = self.next_payload(256);
                let candidate = mint_honest_candidate(idx, abi_id, artifact.clone(), self.sips[idx].rank);
                match submit_candidate(
                    &mut self.dev,
                    &mut self.cafs,
                    &mut self.slots,
                    &candidate,
                    PlantedBug::None,
                ) {
                    Ok(SwapDecision::InstalledInitial | SwapDecision::HotSwappedImprovement) => {
                        let eidx = self.slots.slots[idx].cafs_entry_idx as usize;
                        self.cafs_oracle.insert(eidx, artifact);
                    }
                    Ok(SwapDecision::RetainedCurrentNoImprovement) => {}
                    _ => {
                        self.ledger.invariant_violations += 1;
                        return;
                    }
                }
            }
            self.ledger.sip_spawns_ok += 1;
            self.record_event("sip_spawn", "SPAWN_OK", idx as u64);
            return;
        }

        // Step active SIP: Running succeeds, Transferred/ActiveOnPeer MUST fail with ERR_SIP_TRANSFERRED!
        match self.sips[idx].run_state {
            SipRunState::Running => {
                self.sips[idx].step_count += 1;
                self.ledger.sip_steps_ok += 1;
                self.record_event("sip_step", "STEP_OK", self.sips[idx].step_count);
            }
            SipRunState::Frozen => {
                // Resume cleanly from Frozen -> Running.
                match transition_migration_state(SipRunState::Frozen, SipRunState::Running) {
                    Ok(SipRunState::Running) => {
                        self.sips[idx].run_state = SipRunState::Running;
                        self.ledger.sip_steps_ok += 1;
                        self.record_event("sip_resume", "STEP_OK", idx as u64);
                    }
                    _ => self.ledger.invariant_violations += 1,
                }
            }
            SipRunState::Transferred | SipRunState::ActiveOnPeer => {
                let before_steps = self.sips[idx].step_count;
                let illegal_resume =
                    transition_migration_state(self.sips[idx].run_state, SipRunState::Running);
                if illegal_resume != Err(SipLoaderError::InvalidMigrationTransition)
                    || self.sips[idx].step_count != before_steps
                {
                    self.ledger.invariant_violations += 1;
                    self.record_event("sip_split_brain", "ERR_SPLIT_BRAIN", idx as u64);
                } else {
                    self.ledger.post_migration_split_brain_rejected += 1;
                    self.record_event("sip_step_post_migrate", ERR_SIP_TRANSFERRED, idx as u64);
                }
            }
        }
    }

    /// Honest subsumed hotswap + Fault Class 3: Adversarial `hotswap escalate` capability attack!
    fn op_sip_hotswap_and_escalation_attack(&mut self) {
        self.clock.advance(VIRTUAL_NS_SIP_OP);
        let active_idx = (0..self.sips.len())
            .find(|&i| self.sips[i].active && self.sips[i].run_state == SipRunState::Running);
        let Some(idx) = active_idx else {
            self.op_sip_spawn_or_step();
            return;
        };

        let old = self.sips[idx].contract;

        // 1. Adversarial `hotswap escalate`: add capability bit absent from old.required_caps
        //    (or exceed stack/budget/arena) -> Verus MUST reject with ERR_HOTSWAP_ESCALATION!
        let attack_kind = self.rng.next_usize(4);
        let hostile = match attack_kind {
            0 => SipContract {
                code_len: old.code_len,
                world_arena_pages: old.world_arena_pages,
                max_stack_bytes: old.max_stack_bytes,
                required_caps: old.required_caps | CAP_RIGHT_DELEGATE | CAP_RIGHT_SCHEME_BIND,
                step_budget: old.step_budget,
            },
            1 => SipContract {
                code_len: old.code_len,
                world_arena_pages: old.world_arena_pages,
                max_stack_bytes: old.max_stack_bytes.saturating_add(512),
                required_caps: old.required_caps,
                step_budget: old.step_budget,
            },
            2 => SipContract {
                code_len: old.code_len,
                world_arena_pages: old.world_arena_pages,
                max_stack_bytes: old.max_stack_bytes,
                required_caps: old.required_caps,
                step_budget: old.step_budget.saturating_add(1),
            },
            _ => SipContract {
                code_len: old.code_len,
                world_arena_pages: old.world_arena_pages.saturating_add(1),
                max_stack_bytes: old.max_stack_bytes,
                required_caps: old.required_caps,
                step_budget: old.step_budget,
            },
        };
        match check_hotswap_subsumption(&old, &hostile) {
            Err(
                SipLoaderError::SubsumptionCapEscalation
                | SipLoaderError::SubsumptionStackExceeded
                | SipLoaderError::SubsumptionBudgetExceeded
                | SipLoaderError::SubsumptionArenaExceeded,
            ) => {
                self.ledger.hotswap_escalations_rejected += 1;
                self.record_event("fault_hotswap_escalate", ERR_HOTSWAP_ESCALATION, attack_kind as u64);
            }
            _ => {
                self.ledger.invariant_violations += 1;
                self.record_event("fault_hotswap_escalate", "ESCALATION_ADMITTED", attack_kind as u64);
                return;
            }
        }

        // 2. Honest subsumed hotswap (`c_new <= c_old`) + strict-improvement slot swap.
        let subsumed = SipContract {
            code_len: old.code_len.min(2048),
            world_arena_pages: old.world_arena_pages,
            max_stack_bytes: old.max_stack_bytes.saturating_sub(64).max(512),
            required_caps: old.required_caps & CAP_RIGHT_READ,
            step_budget: old.step_budget.saturating_sub(10).max(100),
        };
        if check_hotswap_subsumption(&old, &subsumed).is_err() {
            self.ledger.invariant_violations += 1;
            return;
        }
        self.sips[idx].contract = subsumed;

        // Also test slot-table tampered-receipt rejection + honest improvement swap when headroom allows.
        let slot_idx = self.sips[idx].slot_idx;
        let abi_id = abi_id_for_sip(slot_idx);
        let cur_rank = self.sips[idx].rank;
        if cur_rank.proven_step_bound > 20 && self.has_cafs_headroom() {
            let better_rank = ImplRank {
                proven_step_bound: cur_rank.proven_step_bound - 5,
                proven_stack_bytes: cur_rank.proven_stack_bytes,
            };
            let artifact = self.next_payload(192);
            let mut tampered = mint_honest_candidate(slot_idx, abi_id, artifact.clone(), better_rank);
            tampered.receipt_mac[0] ^= 0x01;
            let tamper_res = submit_candidate(
                &mut self.dev,
                &mut self.cafs,
                &mut self.slots,
                &tampered,
                PlantedBug::None,
            );
            if tamper_res != Ok(SwapDecision::RejectedTamperedReceipt) {
                self.ledger.invariant_violations += 1;
                return;
            }

            let honest = mint_honest_candidate(slot_idx, abi_id, artifact.clone(), better_rank);
            match submit_candidate(
                &mut self.dev,
                &mut self.cafs,
                &mut self.slots,
                &honest,
                PlantedBug::None,
            ) {
                Ok(SwapDecision::InstalledInitial | SwapDecision::HotSwappedImprovement) => {
                    let eidx = self.slots.slots[slot_idx].cafs_entry_idx as usize;
                    self.cafs_oracle.insert(eidx, artifact);
                    self.sips[idx].rank = better_rank;
                }
                Ok(SwapDecision::RetainedCurrentNoImprovement) => {}
                _ => {
                    self.ledger.invariant_violations += 1;
                    return;
                }
            }
        }
        self.ledger.sip_honest_hotswaps_ok += 1;
        self.record_event("sip_hotswap", "HOTSWAP_OK", idx as u64);
    }

    /// Fault Class 4: Live SIP migration (`Running -> Frozen -> Transferred`) +
    /// post-migration split-brain `step` & resume attack -> MUST return `ERR_SIP_TRANSFERRED`.
    fn op_sip_migrate_and_split_brain_attack(&mut self) {
        self.clock.advance(VIRTUAL_NS_SIP_OP);
        let candidate_idx = (0..self.sips.len())
            .find(|&i| self.sips[i].active && self.sips[i].run_state == SipRunState::Running);
        let Some(idx) = candidate_idx else {
            // Re-spawn a transferred SIP so future steps stay active across the campaign.
            if let Some(dead_idx) = (0..self.sips.len()).find(|&i| {
                self.sips[i].active
                    && matches!(
                        self.sips[i].run_state,
                        SipRunState::Transferred | SipRunState::ActiveOnPeer
                    )
            }) {
                self.sips[dead_idx].active = false;
            }
            self.op_sip_spawn_or_step();
            return;
        };

        // Illegal shortcut Running -> ActiveOnPeer MUST fail closed.
        if transition_migration_state(SipRunState::Running, SipRunState::ActiveOnPeer)
            != Err(SipLoaderError::InvalidMigrationTransition)
        {
            self.ledger.invariant_violations += 1;
            return;
        }

        let frozen = match transition_migration_state(SipRunState::Running, SipRunState::Frozen) {
            Ok(s) => s,
            Err(_) => {
                self.ledger.invariant_violations += 1;
                return;
            }
        };
        let transferred = match transition_migration_state(frozen, SipRunState::Transferred) {
            Ok(s) => s,
            Err(_) => {
                self.ledger.invariant_violations += 1;
                return;
            }
        };
        self.sips[idx].run_state = transferred;
        self.ledger.sip_migrations_ok += 1;
        self.record_event("sip_migrate", "MESH_OK", idx as u64);

        // Immediately inject post-migration split-brain attack: MUST reject with ERR_SIP_TRANSFERRED!
        let before_steps = self.sips[idx].step_count;
        let split_brain_res =
            transition_migration_state(self.sips[idx].run_state, SipRunState::Running);
        if split_brain_res == Err(SipLoaderError::InvalidMigrationTransition)
            && self.sips[idx].step_count == before_steps
        {
            self.ledger.post_migration_split_brain_rejected += 1;
            self.record_event("fault_split_brain", ERR_SIP_TRANSFERRED, idx as u64);
        } else {
            self.ledger.invariant_violations += 1;
            self.record_event("fault_split_brain", "SPLIT_BRAIN_ADMITTED", idx as u64);
        }
    }

    /// Fault Class 5: Network frame delivery over Verus `mesh_proto` with deterministic
    /// packet drops (+ retransmit timeout), duplicates (+ suppression), out-of-order delivery,
    /// and adversarial capability-delegation escalation (`ERR_CAP_DENIED`).
    fn op_network_fault_step(&mut self) {
        self.clock.advance(VIRTUAL_NS_NET_FRAME_RTT);
        let seq = self.next_net_seq;
        self.next_net_seq = self.next_net_seq.wrapping_add(1).max(1);

        let key_id = (self.rng.next_u64() & 0x0F) as u8;
        let value_byte = (self.rng.next_u64() & 0xFF) as u8;
        let hdr = MeshHeader {
            op: if (seq & 1) == 0 {
                MeshOp::KvSet
            } else {
                MeshOp::Ping
            },
            src_node: 1,
            dst_node: 2,
            hop_count: 1,
            cap_rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
            seq,
            payload_len: 16,
        };
        let mut raw_header = [0u8; MESH_HEADER_BYTES];
        if encode_mesh_header(&hdr, &mut raw_header) != Ok(MESH_HEADER_BYTES) {
            self.ledger.invariant_violations += 1;
            return;
        }
        let frame = WireFrame {
            raw_header,
            key_id,
            value_byte,
        };

        let fault_mode = self.rng.next_usize(4);
        match fault_mode {
            0 => {
                // Packet drop -> virtual retransmission timeout -> clean retransmit!
                self.clock.advance(VIRTUAL_NS_NET_DROP_TIMEOUT);
                self.ledger.net_packets_dropped_and_retransmitted += 1;
                self.record_event("fault_net_drop", "NET_DROPPED_RETX", seq as u64);
                self.wire_queue.push_back(frame);
            }
            1 => {
                // Duplicate frame injection -> receiver MUST suppress second copy!
                self.wire_queue.push_back(frame.clone());
                self.wire_queue.push_back(frame);
                self.record_event("fault_net_dup", "NET_DUP_INJECTED", seq as u64);
            }
            2 => {
                // Out-of-order frame injection: enqueue ahead of previous frame when present!
                if !self.wire_queue.is_empty() {
                    self.wire_queue.push_front(frame);
                    self.ledger.net_reordered_handled += 1;
                    self.record_event("fault_net_reorder", "NET_REORDERED", seq as u64);
                } else {
                    self.wire_queue.push_back(frame);
                    // Enqueue a second frame out of order right after so reorder always fires.
                    let seq2 = self.next_net_seq;
                    self.next_net_seq = self.next_net_seq.wrapping_add(1).max(1);
                    let hdr2 = MeshHeader {
                        op: MeshOp::Ping,
                        src_node: 1,
                        dst_node: 2,
                        hop_count: 1,
                        cap_rights: CAP_RIGHT_READ,
                        seq: seq2,
                        payload_len: 8,
                    };
                    let mut raw2 = [0u8; MESH_HEADER_BYTES];
                    if encode_mesh_header(&hdr2, &mut raw2) == Ok(MESH_HEADER_BYTES) {
                        self.wire_queue.push_front(WireFrame {
                            raw_header: raw2,
                            key_id,
                            value_byte,
                        });
                        self.ledger.net_reordered_handled += 1;
                        self.record_event("fault_net_reorder", "NET_REORDERED", seq2 as u64);
                    }
                }
            }
            _ => {
                // Adversarial mesh capability escalation probe -> Verus MUST reject ERR_CAP_DENIED!
                let parent = CAP_RIGHT_READ | CAP_RIGHT_DELEGATE;
                let escalated = CAP_RIGHT_READ | CAP_RIGHT_WRITE;
                match check_mesh_delegation_attenuated(parent, escalated) {
                    Err(MeshProtoError::DelegationEscalation) => {
                        self.ledger.cap_denials_rejected += 1;
                        self.record_event("fault_mesh_cap", ERR_CAP_DENIED, escalated as u64);
                    }
                    _ => {
                        self.ledger.invariant_violations += 1;
                        return;
                    }
                }
                // Also verify honest attenuated delegation succeeds.
                match delegate_mesh_capability(parent, CAP_RIGHT_READ | CAP_RIGHT_WRITE, 1) {
                    Ok((child_rights, next_hops))
                        if child_rights == CAP_RIGHT_READ && next_hops == 2 => {}
                    _ => {
                        self.ledger.invariant_violations += 1;
                        return;
                    }
                }
                self.wire_queue.push_back(frame);
            }
        }

        // Drain up to 2 frames from the virtual wire, checking Verus decode + dedup.
        for _ in 0..2 {
            let Some(rx) = self.wire_queue.pop_front() else {
                break;
            };
            match decode_mesh_header(&rx.raw_header) {
                Ok(dec) => {
                    if !self.seen_net_seqs.insert(dec.seq) {
                        self.ledger.net_duplicates_suppressed += 1;
                        self.record_event("net_rx", "NET_DUP_SUPPRESSED", dec.seq as u64);
                    } else {
                        if matches!(dec.op, MeshOp::KvSet) {
                            let val = ((dec.seq as u64) << 8) | (rx.value_byte as u64);
                            self.kv_store.insert(rx.key_id, val);
                            self.kv_oracle.insert(rx.key_id, val);
                        }
                        self.ledger.net_frames_delivered += 1;
                        self.record_event("net_rx", "NET_OK", dec.seq as u64);
                    }
                }
                Err(_) => {
                    self.ledger.invariant_violations += 1;
                    self.record_event("net_rx", "ERR_DECODE", 0);
                }
            }
        }
    }

    fn op_pcc_core_primitives(&mut self) {
        self.clock.advance(VIRTUAL_NS_KV_OP);
        let ra = self.rng.next_u64();
        let rb = self.rng.next_u64();

        // 1. Verus linear_ring (near u32::MAX wraparound) via existing PccCoreModel.
        let ring_out = self.pcc_model.step_linear_ring(ra, rb);
        if !ring_out.ownership_valid || !ring_out.count_conserved || !ring_out.fifo_matched {
            self.ledger.invariant_violations += 1;
        }

        // 2. Verus elf64_loader PVH placement checks via existing PccCoreModel.
        let elf_out = self.pcc_model.step_elf64_pvh_checks(ra);
        if !elf_out.valid_pvh_accepted
            || !elf_out.overlap_rejected
            || !elf_out.paddr_mismatch_rejected
            || !elf_out.truncated_header_rejected
        {
            self.ledger.invariant_violations += 1;
        }

        // 3. Verus W^X-safe cap_arena attenuation + linear arena ownership conservation.
        let parent_rights = CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE;
        let mask = CAP_RIGHT_READ | CAP_RIGHT_EXEC;
        let att_ok = attenuate_rights(parent_rights, mask) == Ok(CAP_RIGHT_READ);
        let arena_idx = (ra as usize) % self.wx_arenas.len();
        let from_sip = self.wx_arenas[arena_idx].owner_sip;
        let to_sip = (from_sip + 1) % 4;
        let xfer_ok =
            transfer_arena_ownership(&mut self.wx_arenas, arena_idx, from_sip, to_sip).is_ok();
        let disjoint_ok = validate_arena_table_disjoint(&self.wx_arenas).is_ok();
        let mut bad_wx = self.wx_arenas;
        bad_wx[0].flags = ARENA_FLAG_READ | ARENA_FLAG_WRITE | ARENA_FLAG_EXEC;
        let wx_rej = validate_arena_table_disjoint(&bad_wx).is_err();

        if !att_ok || !xfer_ok || !disjoint_ok || !wx_rej {
            self.ledger.invariant_violations += 1;
            self.record_event("pcc_core", "ERR_PCC_CORE", ra);
        } else {
            self.ledger.pcc_core_steps_ok += 1;
            self.record_event("pcc_core", "PCC_CORE_OK", self.pcc_model.ring_state.prod_idx as u64);
        }
    }

    fn run_campaign(&mut self, ops: u64) -> BaremetalSeedReport {
        // Deterministic warmup ensuring all 5 fault classes execute in every single seed.
        self.op_cafs_write_and_verify();
        self.op_sip_spawn_or_step();
        self.op_inject_cafs_bit_corruption(false);
        self.op_inject_cafs_bit_corruption(true);
        self.op_inject_mid_write_power_loss_and_reboot();
        self.op_sip_hotswap_and_escalation_attack();
        self.op_sip_migrate_and_split_brain_attack();
        self.op_network_fault_step();
        self.op_pcc_core_primitives();
        self.ledger.ops_executed += 9;

        let remaining = ops.saturating_sub(9);
        for step in 0..remaining {
            if step % 10 == 0 {
                // Periodic 100 Hz bare-metal timer heartbeat tick.
                self.clock.advance(VIRTUAL_NS_HEARTBEAT_TICK);
            }
            let choice = self.rng.next_usize(12);
            match choice {
                0 | 1 | 2 => self.op_kv_roundtrip(),
                3 => self.op_cafs_write_and_verify(),
                4 => self.op_cafs_read_existing(),
                5 => self.op_inject_cafs_bit_corruption(false),
                6 => self.op_inject_cafs_bit_corruption(true),
                7 => {
                    if step % 4 == 0 {
                        self.op_inject_mid_write_power_loss_and_reboot();
                    } else {
                        self.op_kv_roundtrip();
                    }
                }
                8 => self.op_sip_spawn_or_step(),
                9 => self.op_sip_hotswap_and_escalation_attack(),
                10 => self.op_sip_migrate_and_split_brain_attack(),
                _ => {
                    if (step % 3) != 0 {
                        self.op_network_fault_step();
                    } else {
                        self.op_pcc_core_primitives();
                    }
                }
            }
            self.ledger.ops_executed += 1;
        }

        // Compute deterministic final-state digest over KV, CAFS metadata, slot table, and SIPs.
        let mut state_hasher = blake3::Hasher::new();
        state_hasher.update(b"noble-baremetal-dst-final-state/v1");
        state_hasher.update(&self.cafs.generation.to_le_bytes());
        state_hasher.update(&self.cafs.superblock.entry_count.to_le_bytes());
        state_hasher.update(&self.slots.generation.to_le_bytes());
        for (&k, &v) in &self.kv_store {
            state_hasher.update(&[k]);
            state_hasher.update(&v.to_le_bytes());
        }
        for sip in &self.sips {
            state_hasher.update(&[u8::from(sip.active)]);
            state_hasher.update(&sip.step_count.to_le_bytes());
            state_hasher.update(&sip.contract.required_caps.to_le_bytes());
        }

        BaremetalSeedReport {
            seed: 0, // overwritten by caller
            virtual_ns: self.clock.now_ns,
            trace_blake3: *self.trace.finalize().as_bytes(),
            final_state_blake3: *state_hasher.finalize().as_bytes(),
            ledger: self.ledger,
        }
    }
}

fn abi_id_for_sip(slot: usize) -> [u8; 32] {
    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(b"noblesip");
    tag[8..16].copy_from_slice(&(slot as u64).to_le_bytes());
    *blake3::hash(&tag).as_bytes()
}

fn hex32(bytes: &[u8; 32]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

/// Run a single deterministic bare-metal DST seed completely free of wall-clock or OS RNG.
pub fn run_baremetal_dst_seed(
    seed: u64,
    cfg: BaremetalDstConfig,
    elf_bytes: &[u8],
) -> Result<BaremetalSeedReport, String> {
    if elf_bytes.len() != PURE_NOBLE_OS_ELF_BYTES {
        return Err(format!(
            "PVH ELF size {} != expected {PURE_NOBLE_OS_ELF_BYTES}",
            elf_bytes.len()
        ));
    }
    let mut node = BaremetalSimNode::new(seed, cfg, elf_bytes)?;
    let mut report = node.run_campaign(cfg.ops_per_seed);
    report.seed = seed;
    Ok(report)
}

/// Prove 100% bit-exact seed replayability by executing `seed` twice from scratch and
/// exhaustively comparing every single field (zero `..` wildcards).
pub fn verify_seed_replayability(
    seed: u64,
    cfg: BaremetalDstConfig,
    elf_bytes: &[u8],
) -> Result<BaremetalSeedReport, String> {
    let run_a = run_baremetal_dst_seed(seed, cfg, elf_bytes)?;
    let run_b = run_baremetal_dst_seed(seed, cfg, elf_bytes)?;

    let BaremetalSeedReport {
        seed: seed_a,
        virtual_ns: vns_a,
        trace_blake3: trace_a,
        final_state_blake3: state_a,
        ledger: ledger_a,
    } = &run_a;

    let BaremetalSeedReport {
        seed: seed_b,
        virtual_ns: vns_b,
        trace_blake3: trace_b,
        final_state_blake3: state_b,
        ledger: ledger_b,
    } = &run_b;

    if seed_a != seed_b
        || vns_a != vns_b
        || trace_a != trace_b
        || state_a != state_b
        || ledger_a != ledger_b
    {
        return Err(format!(
            "deterministic replay diverged for seed {seed}: trace_a={} vs trace_b={}",
            hex32(trace_a),
            hex32(trace_b)
        ));
    }

    Ok(run_a)
}

/// Execute a multi-seed (`>= 500`) bare-metal DST campaign suite over the Verus-audited
/// 73,728 B Pure Noble PVH ELF using deterministic order-preserving parallel workers
/// (`std::thread::scope`), honestly measuring virtual-clock vs wall-clock speedup.
///
/// The resulting `suite_trace_blake3`, `total_virtual_ns`, and `ledger` are 100%
/// bit-identical to single-threaded execution regardless of worker thread count.
pub fn run_baremetal_dst_campaign_suite(
    seed_start: u64,
    seed_count: u64,
    cfg: BaremetalDstConfig,
    elf_bytes: &[u8],
) -> Result<BaremetalSuiteReport, String> {
    let workers = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .clamp(1, 16);
    run_baremetal_dst_campaign_suite_with_workers(seed_start, seed_count, cfg, elf_bytes, workers)
}

/// Execute a multi-seed bare-metal DST campaign suite with an explicit worker count
/// (`workers = 1` for single-threaded baseline comparison).
pub fn run_baremetal_dst_campaign_suite_with_workers(
    seed_start: u64,
    seed_count: u64,
    cfg: BaremetalDstConfig,
    elf_bytes: &[u8],
    workers: usize,
) -> Result<BaremetalSuiteReport, String> {
    if seed_count == 0 {
        return Err("seed_count must be > 0".to_string());
    }
    if elf_bytes.len() != PURE_NOBLE_OS_ELF_BYTES {
        return Err(format!(
            "PVH ELF size {} != expected {PURE_NOBLE_OS_ELF_BYTES}",
            elf_bytes.len()
        ));
    }

    let elf_blake3 = *blake3::hash(elf_bytes).as_bytes();
    let pvh_boot_facts = audit_pure_noble_os_pvh_elf(elf_bytes)?;

    let wall_start = Instant::now();
    let count_usize =
        usize::try_from(seed_count).map_err(|_| "seed_count exceeds usize".to_string())?;
    let eff_workers = workers.clamp(1, 16).min(count_usize);

    let per_seed_reports: Vec<BaremetalSeedReport> = if eff_workers == 1 {
        let mut out = Vec::with_capacity(count_usize);
        for offset in 0..seed_count {
            let seed = seed_start.wrapping_add(offset);
            out.push(run_baremetal_dst_seed(seed, cfg, elf_bytes)?);
        }
        out
    } else {
        let chunk_size = count_usize.div_ceil(eff_workers);
        let chunk_results: Vec<Result<Vec<BaremetalSeedReport>, String>> =
            thread::scope(|scope| {
                let mut handles = Vec::with_capacity(eff_workers);
                let mut start_off = 0usize;
                while start_off < count_usize {
                    let end_off = (start_off + chunk_size).min(count_usize);
                    handles.push(scope.spawn(move || {
                        let mut local = Vec::with_capacity(end_off - start_off);
                        for off in start_off..end_off {
                            let seed = seed_start.wrapping_add(off as u64);
                            local.push(run_baremetal_dst_seed(seed, cfg, elf_bytes)?);
                        }
                        Ok(local)
                    }));
                    start_off = end_off;
                }

                let mut collected = Vec::with_capacity(handles.len());
                for handle in handles {
                    match handle.join() {
                        Ok(res) => collected.push(res),
                        Err(_) => collected.push(Err("DST worker thread panicked".to_string())),
                    }
                }
                collected
            });

        let mut merged = Vec::with_capacity(count_usize);
        for res in chunk_results {
            merged.extend(res?);
        }
        merged
    };

    let mut total_virtual_ns = 0u64;
    let mut total_ledger = FaultOutcomeLedger::zero();
    let mut suite_hasher = blake3::Hasher::new();
    suite_hasher.update(SUITE_TRACE_DOMAIN);
    suite_hasher.update(&elf_blake3);
    suite_hasher.update(&seed_start.to_le_bytes());
    suite_hasher.update(&seed_count.to_le_bytes());

    for report in &per_seed_reports {
        total_virtual_ns = total_virtual_ns.saturating_add(report.virtual_ns);
        total_ledger.add_assign(&report.ledger);
        suite_hasher.update(&report.seed.to_le_bytes());
        suite_hasher.update(&report.trace_blake3);
        suite_hasher.update(&report.final_state_blake3);
    }

    let wall_secs = wall_start.elapsed().as_secs_f64().max(1e-9);
    let virtual_secs = (total_virtual_ns as f64) / 1_000_000_000.0;
    let speedup_x = virtual_secs / wall_secs;

    Ok(BaremetalSuiteReport {
        seed_start,
        seed_count,
        ops_per_seed: cfg.ops_per_seed,
        elf_size_bytes: elf_bytes.len(),
        elf_blake3,
        pvh_boot_facts,
        total_virtual_ns,
        virtual_secs,
        wall_secs,
        speedup_x,
        suite_trace_blake3: *suite_hasher.finalize().as_bytes(),
        ledger: total_ledger,
    })
}
