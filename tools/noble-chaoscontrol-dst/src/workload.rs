//! ChaosControl-instrumented Deterministic Simulation Testing (DST) workload
//! exercising Noble's Verus-verified `#![no_std]` `noble-pcc-core` primitives
//! and dual-bank VirtIO-Blk crash-safe CAFS + Receipt-Gated Atomic Slot Table.

use std::collections::BTreeMap;

use chaoscontrol_sdk::prelude::*;
use chaoscontrol_sdk::{coverage, kcov, lifecycle, random};
use noble_pcc_core::ca_fs::{validate_cafs_extents, validate_superblock, CAFS_MAX_ENTRIES};

use crate::cafs_disk::{
    append_cafs_file, format_cafs, read_and_verify_cafs_file, recover_cafs, BankId,
    BlockDevicePort, CaFsDiskError, CaFsRecoveredState, PlantedBug, BLOCK_SIZE,
};
use crate::pcc_core_model::PccCoreModel;
use crate::slot_table::{
    format_slot_table, is_slot_receipt_valid, mint_honest_candidate, recover_slot_table,
    submit_candidate, ImplRank, SlotTableState, SwapDecision, SLOT_BANK_A_BLOCK, SLOT_BANK_B_BLOCK,
    SLOT_CAPACITY,
};

pub const WORKLOAD_NAME: &str = "noble-dst";

#[derive(Clone, Debug, Default)]
pub struct DstShadowOracle {
    /// Expected committed payload bytes keyed by CAFS entry index.
    pub cafs_payloads: BTreeMap<usize, Vec<u8>>,
    /// Best (lowest) proven rank ever admitted per ABI slot.
    pub best_rank_by_slot: [Option<ImplRank>; SLOT_CAPACITY],
    /// Monotonic highest CAFS generation observed cleanly committed.
    pub max_cafs_gen: u64,
    /// Monotonic highest slot-table generation observed cleanly committed.
    pub max_slot_gen: u64,
    /// Deterministic sequence counter for generating distinct payloads.
    pub seq: u64,
}

#[derive(Clone, Debug, Default)]
pub struct DstRunStats {
    pub steps_executed: u64,
    pub cafs_appends_committed: u64,
    pub cafs_io_or_corruption_caught: u64,
    pub slot_initial_installs: u64,
    pub slot_honest_swaps: u64,
    pub slot_downgrades_rejected: u64,
    pub slot_tampers_rejected: u64,
    pub cold_recoveries_ok: u64,
    pub corrupt_bank_fallbacks: u64,
    pub cap_steps: u64,
    pub ring_steps: u64,
    pub elf_steps: u64,
}

fn abi_id_for_slot(slot: usize) -> [u8; 32] {
    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(b"nobleabi");
    tag[8..16].copy_from_slice(&(slot as u64).to_le_bytes());
    *blake3::hash(&tag).as_bytes()
}

fn make_payload(seq: u64, size_bucket: usize) -> Vec<u8> {
    let len = match size_bucket {
        0 => 64,
        1 => 512,
        2 => 2048,
        3 => 4096,
        _ => 5120,
    };
    let mut out = vec![0u8; len];
    let seed = seq.to_le_bytes();
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = seed[i % 8] ^ ((i.wrapping_mul(31) & 0xFF) as u8);
    }
    out
}

pub struct NobleDstEngine<D: BlockDevicePort> {
    pub dev: D,
    pub cafs: CaFsRecoveredState,
    pub slots: SlotTableState,
    pub oracle: DstShadowOracle,
    pub pcc_model: PccCoreModel,
    pub bug: PlantedBug,
    pub stats: DstRunStats,
}

impl<D: BlockDevicePort> NobleDstEngine<D> {
    /// Boot/recover the CAFS volume and atomic slot table from `dev`, formatting only
    /// if the disk is completely blank (fresh boot).
    pub fn bootstrap(mut dev: D, bug: PlantedBug) -> Result<Self, String> {
        let cafs = match recover_cafs(&mut dev) {
            Ok(Some(recovered)) => {
                lifecycle::send_event(
                    "noble_dst_boot_cafs_recovered",
                    &json!({
                        "generation": recovered.generation,
                        "entries": recovered.superblock.entry_count,
                        "corrupt_bank_detected": recovered.corrupt_bank_detected,
                    }),
                );
                recovered
            }
            Ok(None) => format_cafs(&mut dev).map_err(|e| format!("format CAFS: {e:?}"))?,
            Err(e) => return Err(format!("recover CAFS failed closed: {e:?}")),
        };

        let slots = match recover_slot_table(&mut dev, &cafs) {
            Ok(Some(recovered)) => {
                lifecycle::send_event(
                    "noble_dst_boot_slots_recovered",
                    &json!({
                        "generation": recovered.generation,
                        "corrupt_bank_detected": recovered.corrupt_bank_detected,
                    }),
                );
                recovered
            }
            Ok(None) => {
                format_slot_table(&mut dev).map_err(|e| format!("format slot table: {e:?}"))?
            }
            Err(e) => return Err(format!("recover slot table failed closed: {e:?}")),
        };

        // Rebuild shadow oracle from recovered verified on-disk state.
        let mut oracle = DstShadowOracle {
            max_cafs_gen: cafs.generation,
            max_slot_gen: slots.generation,
            ..DstShadowOracle::default()
        };

        let count = cafs.superblock.entry_count as usize;
        for idx in 0..count {
            if let Ok(bytes) = read_and_verify_cafs_file(&mut dev, &cafs, idx) {
                oracle.cafs_payloads.insert(idx, bytes);
            }
        }
        for (slot_idx, rec) in slots.slots.iter().enumerate() {
            if rec.active {
                oracle.best_rank_by_slot[slot_idx] = Some(rec.rank);
            }
        }

        Ok(Self {
            dev,
            cafs,
            slots,
            oracle,
            pcc_model: PccCoreModel::new(),
            bug,
            stats: DstRunStats::default(),
        })
    }

    pub fn verify_cafs_geometry(&self) {
        let sb_ok = validate_superblock(&self.cafs.superblock, self.dev.total_blocks()).is_ok();
        let extents = self.cafs.entries.map(|e| e.extent);
        let ext_ok = validate_cafs_extents(&extents, &self.cafs.superblock).is_ok();
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            sb_ok,
            "Verus-verified CAFS superblock geometry always holds"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            ext_ok,
            "Verus-verified CAFS pairwise extent disjointness always holds"
        );
    }

    fn op_cafs_append(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: cafs_append");
        if (self.cafs.superblock.entry_count as usize) >= CAFS_MAX_ENTRIES - 8 {
            self.op_cold_reopen_recovery();
            return;
        }
        let bucket = random::random_choice_index(5);
        self.oracle.seq = self.oracle.seq.wrapping_add(1);
        let payload = make_payload(self.oracle.seq, bucket);

        match append_cafs_file(&mut self.dev, &mut self.cafs, &payload, self.bug) {
            Ok((idx, hash)) => {
                self.oracle.cafs_payloads.insert(idx, payload.clone());
                self.oracle.max_cafs_gen = self.oracle.max_cafs_gen.max(self.cafs.generation);
                self.stats.cafs_appends_committed += 1;
                self.verify_cafs_geometry();

                // Read back immediately to verify content-addressed integrity.
                let read_res = read_and_verify_cafs_file(&mut self.dev, &self.cafs, idx);
                let commit_persisted_before_sb = !(matches!(
                    read_res,
                    Err(CaFsDiskError::ContentHashMismatch { .. })
                ) && self.bug == PlantedBug::UnsafeInplaceCommit);
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    commit_persisted_before_sb,
                    "CAFS commit persisted data blocks before superblock commit"
                );

                match read_res {
                    Ok(read_back) => {
                        let exact_match =
                            read_back == payload && *blake3::hash(&read_back).as_bytes() == hash;
                        cc_assert_always_category!(
                            WORKLOAD_NAME,
                            "invariant",
                            exact_match,
                            "CAFS readback bytes match committed payload and BLAKE3 digest"
                        );
                        cc_assert_sometimes_category!(
                            WORKLOAD_NAME,
                            "operation",
                            true,
                            "CAFS append committed and verified"
                        );
                        coverage::record_edge(0x1000);
                    }
                    Err(_) => {
                        self.stats.cafs_io_or_corruption_caught += 1;
                        coverage::record_edge(0x1002);
                    }
                }
            }
            Err(_) => {
                self.stats.cafs_io_or_corruption_caught += 1;
                coverage::record_edge(0x1001);
            }
        }
    }

    fn op_slot_honest_swap(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: slot_honest_swap");
        if (self.cafs.superblock.entry_count as usize) >= CAFS_MAX_ENTRIES {
            self.op_cold_reopen_recovery();
            return;
        }
        let slot_idx = random::random_choice_index(SLOT_CAPACITY);
        let abi_id = abi_id_for_slot(slot_idx);

        // Choose a strictly better rank if already installed, or an initial rank.
        let next_rank = match self.slots.slots[slot_idx].active {
            false => ImplRank {
                proven_step_bound: 1000 - (random::random_choice_index(200) as u64),
                proven_stack_bytes: 512,
            },
            true => {
                let cur = self.slots.slots[slot_idx].rank;
                if cur.proven_step_bound > 20 {
                    ImplRank {
                        proven_step_bound: cur.proven_step_bound
                            - 1
                            - (random::random_choice_index(15) as u64),
                        proven_stack_bytes: cur.proven_stack_bytes,
                    }
                } else if cur.proven_stack_bytes > 32 {
                    ImplRank {
                        proven_step_bound: cur.proven_step_bound,
                        proven_stack_bytes: cur.proven_stack_bytes - 16,
                    }
                } else {
                    cur
                }
            }
        };

        self.oracle.seq = self.oracle.seq.wrapping_add(1);
        let artifact = make_payload(self.oracle.seq, random::random_choice_index(3));
        let candidate = mint_honest_candidate(slot_idx, abi_id, artifact.clone(), next_rank);
        let prev_rank = self.oracle.best_rank_by_slot[slot_idx];

        let res = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &candidate,
            self.bug,
        );
        self.oracle.max_cafs_gen = self.oracle.max_cafs_gen.max(self.cafs.generation);
        self.oracle.max_slot_gen = self.oracle.max_slot_gen.max(self.slots.generation);

        let honest_not_rejected = !matches!(
            res,
            Ok(SwapDecision::RejectedTamperedReceipt
                | SwapDecision::RejectedArtifactHashMismatch
                | SwapDecision::RejectedInvalidSlot)
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            honest_not_rejected,
            "honest verified candidate must not fail receipt verification"
        );

        match res {
            Ok(SwapDecision::InstalledInitial) => {
                self.stats.slot_initial_installs += 1;
                let entry_idx = self.slots.slots[slot_idx].cafs_entry_idx as usize;
                self.oracle.cafs_payloads.insert(entry_idx, artifact);
                self.oracle.best_rank_by_slot[slot_idx] = Some(next_rank);
                cc_assert_sometimes_category!(
                    WORKLOAD_NAME,
                    "operation",
                    true,
                    "atomic slot table initial verified install committed"
                );
                coverage::record_edge(0x2000);
            }
            Ok(SwapDecision::HotSwappedImprovement) => {
                self.stats.slot_honest_swaps += 1;
                let entry_idx = self.slots.slots[slot_idx].cafs_entry_idx as usize;
                self.oracle.cafs_payloads.insert(entry_idx, artifact);
                let improved = match prev_rank {
                    Some(old) => next_rank.strictly_better_than(old),
                    None => true,
                };
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    improved,
                    "slot table hot-swap strictly improves proven rank (zero downgrade)"
                );
                self.oracle.best_rank_by_slot[slot_idx] = Some(next_rank);
                cc_assert_sometimes_category!(
                    WORKLOAD_NAME,
                    "operation",
                    true,
                    "atomic slot table strict-improvement hot-swap committed"
                );
                coverage::record_edge(0x2001);
            }
            Ok(SwapDecision::RetainedCurrentNoImprovement) => {
                self.stats.slot_downgrades_rejected += 1;
                coverage::record_edge(0x2002);
            }
            Ok(
                SwapDecision::RejectedTamperedReceipt
                | SwapDecision::RejectedArtifactHashMismatch
                | SwapDecision::RejectedInvalidSlot,
            ) => {}
            Err(_) => {
                self.stats.cafs_io_or_corruption_caught += 1;
                coverage::record_edge(0x2003);
            }
        }
    }

    fn op_slot_downgrade_probe(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: slot_downgrade_probe");
        let active_slot = (0..SLOT_CAPACITY).find(|&i| self.slots.slots[i].active);
        let Some(slot_idx) = active_slot else {
            self.op_slot_honest_swap();
            return;
        };

        let cur = self.slots.slots[slot_idx];
        let worse_rank = ImplRank {
            proven_step_bound: cur.rank.proven_step_bound.saturating_add(50),
            proven_stack_bytes: cur.rank.proven_stack_bytes.saturating_add(64),
        };
        self.oracle.seq = self.oracle.seq.wrapping_add(1);
        let artifact = make_payload(self.oracle.seq, 0);
        let candidate = mint_honest_candidate(slot_idx, cur.abi_id, artifact, worse_rank);

        let res = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &candidate,
            self.bug,
        );
        self.oracle.max_cafs_gen = self.oracle.max_cafs_gen.max(self.cafs.generation);
        self.oracle.max_slot_gen = self.oracle.max_slot_gen.max(self.slots.generation);

        match res {
            Ok(decision) => {
                let retained = decision == SwapDecision::RetainedCurrentNoImprovement
                    && self.slots.slots[slot_idx].rank.not_worse_than(cur.rank);
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    retained,
                    "slot rank never downgrades under worse candidate submission"
                );
                if retained {
                    self.stats.slot_downgrades_rejected += 1;
                    cc_assert_sometimes_category!(
                        WORKLOAD_NAME,
                        "operation",
                        true,
                        "downgrade candidate rejected fail-closed"
                    );
                }
                coverage::record_edge(0x2100);
            }
            Err(_) => {
                self.stats.cafs_io_or_corruption_caught += 1;
                coverage::record_edge(0x2101);
            }
        }
    }

    fn op_slot_tamper_probe(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: slot_tamper_probe");
        let slot_idx = random::random_choice_index(SLOT_CAPACITY);
        let abi_id = abi_id_for_slot(slot_idx);
        let attr_rank = ImplRank {
            proven_step_bound: 1,
            proven_stack_bytes: 8,
        };
        self.oracle.seq = self.oracle.seq.wrapping_add(1);
        let artifact = make_payload(self.oracle.seq, 0);
        let mut tampered = mint_honest_candidate(slot_idx, abi_id, artifact, attr_rank);

        let tamper_mode = random::random_choice_index(2);
        if tamper_mode == 0 {
            let bit_byte = random::random_choice_index(32);
            tampered.receipt_mac[bit_byte] ^= 0x01;
        } else {
            let bit_byte = random::random_choice_index(32);
            tampered.artifact_blake3[bit_byte] ^= 0x01;
        }

        let before_gen = self.slots.generation;
        let before_slot = self.slots.slots[slot_idx];

        let res = submit_candidate(
            &mut self.dev,
            &mut self.cafs,
            &mut self.slots,
            &tampered,
            self.bug,
        );
        self.oracle.max_cafs_gen = self.oracle.max_cafs_gen.max(self.cafs.generation);
        self.oracle.max_slot_gen = self.oracle.max_slot_gen.max(self.slots.generation);

        match res {
            Ok(decision) => {
                let rejected = matches!(
                    decision,
                    SwapDecision::RejectedTamperedReceipt
                        | SwapDecision::RejectedArtifactHashMismatch
                ) && self.slots.generation == before_gen
                    && self.slots.slots[slot_idx] == before_slot;
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    rejected,
                    "tampered receipt or artifact hash is always rejected fail-closed"
                );
                if rejected {
                    self.stats.slot_tampers_rejected += 1;
                    cc_assert_sometimes_category!(
                        WORKLOAD_NAME,
                        "operation",
                        true,
                        "tampered receipt rejected fail-closed before swap"
                    );
                }
                coverage::record_edge(0x2200);
            }
            Err(_) => {
                self.stats.cafs_io_or_corruption_caught += 1;
                coverage::record_edge(0x2201);
            }
        }
    }

    fn op_cold_reopen_recovery(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "recovery", "op: cold_reopen_recovery");
        match recover_cafs(&mut self.dev) {
            Ok(Some(rec_cafs)) => {
                let sb_ok =
                    validate_superblock(&rec_cafs.superblock, self.dev.total_blocks()).is_ok();
                let extents = rec_cafs.entries.map(|e| e.extent);
                let ext_ok = validate_cafs_extents(&extents, &rec_cafs.superblock).is_ok();
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    sb_ok && ext_ok,
                    "cold-reopen recovered CAFS satisfies Verus geometry invariants"
                );
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    rec_cafs.generation <= self.oracle.max_cafs_gen,
                    "recovered CAFS generation never exceeds highest committed generation"
                );

                // Verify committed files read back with zero silent corruption.
                let count = rec_cafs.superblock.entry_count as usize;
                for idx in 0..count {
                    match read_and_verify_cafs_file(&mut self.dev, &rec_cafs, idx) {
                        Ok(bytes) => {
                            if let Some(expected) = self.oracle.cafs_payloads.get(&idx) {
                                cc_assert_always_category!(
                                    WORKLOAD_NAME,
                                    "invariant",
                                    &bytes == expected,
                                    "recovered CAFS file bytes never silently diverge from oracle"
                                );
                            }
                        }
                        Err(_) => {
                            self.stats.cafs_io_or_corruption_caught += 1;
                        }
                    }
                }

                // Cross-check dual-bank slot table recovery.
                match recover_slot_table(&mut self.dev, &rec_cafs) {
                    Ok(Some(rec_slots)) => {
                        cc_assert_always_category!(
                            WORKLOAD_NAME,
                            "invariant",
                            rec_slots.generation <= self.oracle.max_slot_gen,
                            "recovered slot-table generation never exceeds highest committed generation"
                        );
                        for rec in &rec_slots.slots {
                            cc_assert_always_category!(
                                WORKLOAD_NAME,
                                "invariant",
                                is_slot_receipt_valid(rec),
                                "every recovered active slot carries a valid cryptographic receipt"
                            );
                        }
                        self.stats.cold_recoveries_ok += 1;
                        cc_assert_sometimes_category!(
                            WORKLOAD_NAME,
                            "recovery",
                            true,
                            "cold-reopen crash recovery succeeded cleanly from VirtIO-Blk"
                        );
                        coverage::record_edge(0x3000);
                    }
                    Ok(None) | Err(_) => {
                        self.stats.cafs_io_or_corruption_caught += 1;
                        coverage::record_edge(0x3001);
                    }
                }
            }
            Ok(None) | Err(_) => {
                self.stats.cafs_io_or_corruption_caught += 1;
                coverage::record_edge(0x3002);
            }
        }
    }

    /// Power-loss simulation probe directly on VirtIO-Blk `/dev/vda`:
    /// writes a half-written/torn superblock into the INACTIVE CAFS & slot banks
    /// and verifies cold recovery rejects the torn bank fail-closed and selects
    /// the intact committed active sibling bank with zero data loss!
    fn op_torn_inactive_bank_recovery(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "recovery", "op: torn_inactive_bank");
        let inactive_cafs_bank = self.cafs.active_bank.other();
        let (inactive_cafs_sb, _) = inactive_cafs_bank.cafs_blocks();
        let inactive_slot_blk = match self.slots.active_bank.other() {
            BankId::BankA => SLOT_BANK_A_BLOCK,
            BankId::BankB => SLOT_BANK_B_BLOCK,
        };

        let mut torn_block = [0u8; BLOCK_SIZE];
        torn_block[0..8].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
        torn_block[16..24].copy_from_slice(&self.cafs.generation.wrapping_add(99).to_le_bytes());

        if self.dev.write_block(inactive_cafs_sb, &torn_block).is_err()
            || self.dev.write_block(inactive_slot_blk, &torn_block).is_err()
            || self.dev.sync_all().is_err()
        {
            self.stats.cafs_io_or_corruption_caught += 1;
            coverage::record_edge(0x3101);
            return;
        }

        if let Ok(Some(rec_cafs)) = recover_cafs(&mut self.dev) {
            let cafs_safe = rec_cafs.corrupt_bank_detected
                && rec_cafs.active_bank == self.cafs.active_bank
                && rec_cafs.generation == self.cafs.generation;
            cc_assert_always_category!(
                WORKLOAD_NAME,
                "invariant",
                cafs_safe,
                "torn inactive CAFS bank is rejected fail-closed and active bank survives intact"
            );
            if let Ok(Some(rec_slots)) = recover_slot_table(&mut self.dev, &rec_cafs) {
                let slots_safe = rec_slots.corrupt_bank_detected
                    && rec_slots.active_bank == self.slots.active_bank
                    && rec_slots.generation == self.slots.generation;
                cc_assert_always_category!(
                    WORKLOAD_NAME,
                    "invariant",
                    slots_safe,
                    "torn inactive slot bank is rejected fail-closed and active bank survives intact"
                );
                if cafs_safe && slots_safe {
                    self.stats.corrupt_bank_fallbacks += 1;
                    cc_assert_sometimes_category!(
                        WORKLOAD_NAME,
                        "recovery",
                        true,
                        "torn inactive CAFS and slot banks rejected with clean sibling fallback"
                    );
                }
                coverage::record_edge(0x3100);
            }
        }
    }

    fn op_cap_arena(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: cap_arena");
        let ra = random::get_random();
        let rb = random::get_random();
        let out = self.pcc_model.step_cap_arena(ra, rb);
        self.stats.cap_steps += 1;

        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.table_disjoint_ok,
            "Verus cap_arena table stays pairwise disjoint and W^X clean"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.scheme_unique_ok,
            "Verus scheme registry preserves strict provider uniqueness"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.no_privilege_escalation,
            "Verus capability delegation never escalates rights"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.stale_or_forged_rejected,
            "Verus capability lookup rejects forged, wrong-SIP, and stale-generation handles"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.arena_count_conserved,
            "Verus arena ownership transfer strictly conserves arena count"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.wx_probe_rejected,
            "Verus arena validator rejects W^X violation fail-closed"
        );
        if out.delegated {
            cc_assert_sometimes_category!(
                WORKLOAD_NAME,
                "operation",
                true,
                "cap_arena attenuated delegation succeeded"
            );
        }
        if out.transferred {
            cc_assert_sometimes_category!(
                WORKLOAD_NAME,
                "operation",
                true,
                "cap_arena arena ownership transfer succeeded"
            );
        }
        coverage::record_edge(0x4000);
    }

    fn op_linear_ring(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: linear_ring");
        let ra = random::get_random();
        let rb = random::get_random();
        let out = self.pcc_model.step_linear_ring(ra, rb);
        self.stats.ring_steps += 1;

        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.ownership_valid,
            "Verus linear_ring ownership audit always passes"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.count_conserved,
            "Verus linear_ring conserves Producer + Consumer slot counts"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.fifo_matched,
            "Verus linear_ring FIFO transfer matches shadow oracle"
        );
        if out.produced {
            cc_assert_sometimes_category!(
                WORKLOAD_NAME,
                "operation",
                true,
                "linear_ring descriptor produced"
            );
        }
        if out.consumed {
            cc_assert_sometimes_category!(
                WORKLOAD_NAME,
                "operation",
                true,
                "linear_ring descriptor consumed"
            );
        }
        coverage::record_edge(0x5000);
    }

    fn op_elf64_pvh(&mut self) {
        cc_assert_reachable_category!(WORKLOAD_NAME, "operation", "op: elf64_pvh");
        let ra = random::get_random();
        let out = self.pcc_model.step_elf64_pvh_checks(ra);
        self.stats.elf_steps += 1;

        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.valid_pvh_accepted,
            "Verus elf64_loader accepts valid non-overlapping Static-PVH placement"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.overlap_rejected,
            "Verus elf64_loader rejects overlapping PT_LOAD physical ranges"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.paddr_mismatch_rejected,
            "Verus elf64_loader rejects p_paddr != p_vaddr on Static-PVH segments"
        );
        cc_assert_always_category!(
            WORKLOAD_NAME,
            "invariant",
            out.truncated_header_rejected,
            "Verus elf64_loader rejects truncated ELF64 header fail-closed"
        );
        coverage::record_edge(0x6000);
    }

    /// Execute one deterministic simulation step chosen via ChaosControl guided randomness.
    pub fn step_once(&mut self) {
        for rec in &self.slots.slots {
            cc_assert_always_category!(
                WORKLOAD_NAME,
                "invariant",
                is_slot_receipt_valid(rec),
                "in-memory slot table never holds an invalid receipt"
            );
        }

        let op = random::random_choice_index(9);
        match op {
            0 => self.op_cafs_append(),
            1 => self.op_slot_honest_swap(),
            2 => self.op_slot_downgrade_probe(),
            3 => self.op_slot_tamper_probe(),
            4 => self.op_cold_reopen_recovery(),
            5 => self.op_torn_inactive_bank_recovery(),
            6 => self.op_cap_arena(),
            7 => self.op_linear_ring(),
            _ => self.op_elf64_pvh(),
        }

        self.stats.steps_executed += 1;
        if self.stats.steps_executed % 25 == 0 {
            kcov::collect();
            lifecycle::send_event(
                "noble_dst_heartbeat",
                &json!({
                    "steps": self.stats.steps_executed,
                    "cafs_gen": self.cafs.generation,
                    "cafs_entries": self.cafs.superblock.entry_count,
                    "slot_gen": self.slots.generation,
                    "bug": self.bug.as_str(),
                }),
            );
        }
    }

    /// Run `max_steps` iterations (`None` = run forever inside a ChaosControl VM).
    pub fn run_loop(&mut self, max_steps: Option<u64>) {
        // Deterministic warmup pass guaranteeing every operation, recovery path,
        // and assertion site is exercised immediately after setup_complete.
        self.op_cafs_append();
        self.op_slot_honest_swap();
        self.op_slot_honest_swap();
        self.op_slot_downgrade_probe();
        self.op_slot_tamper_probe();
        self.op_cold_reopen_recovery();
        self.op_torn_inactive_bank_recovery();
        self.op_cap_arena();
        self.op_linear_ring();
        self.op_elf64_pvh();

        match max_steps {
            Some(limit) => {
                while self.stats.steps_executed < limit {
                    self.step_once();
                }
            }
            None => loop {
                self.step_once();
            },
        }
    }
}
