//! Target B: Noble Receipt-Gated Atomic Slot Table persisted across dual-bank
//! VirtIO-Blk Blocks 4 & 5 and backed by content-addressed CAFS artifacts.
//!
//! Enforces:
//! - Fail-closed cryptographic receipt verification BEFORE any disk write or swap.
//! - Strict lexicographic improvement monotonicity `(step_bound, stack_bytes)`:
//!   zero downgrade, zero equal-rank thrashing.
//! - Content-addressed artifact persistence into CAFS BEFORE ping-pong committing
//!   the inactive slot bank (Block 4 <-> Block 5).
//! - Fail-closed cold-reopen recovery with bank BLAKE3 integrity, per-slot receipt
//!   re-verification, and cross-bank fallback on torn writes or corruption.

use crate::cafs_disk::{
    append_cafs_file, read_and_verify_cafs_file, BankId, BlockDevicePort, BlockIoError,
    CaFsDiskError, CaFsRecoveredState, PlantedBug, BLOCK_SIZE,
};

pub const SLOT_BANK_A_BLOCK: u64 = 4;
pub const SLOT_BANK_B_BLOCK: u64 = 5;
pub const SLOT_MAGIC: u64 = 0x4E4F_424C_534C_4F54;
pub const SLOT_VERSION: u32 = 1;
pub const SLOT_CAPACITY: usize = 8;

const HEADER_BYTES: usize = 64;
const SLOT_RECORD_BYTES: usize = 128;
const SLOT_BANK_DOMAIN: &[u8] = b"noble-slot-bank/v1";
const RECEIPT_DOMAIN: &[u8] = b"noble-dst-receipt/v1";
const AUTHORITY_TAG: &[u8] = b"noble-pcc-triple-kernel-authority/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplRank {
    pub proven_step_bound: u64,
    pub proven_stack_bytes: u64,
}

impl ImplRank {
    pub const fn strictly_better_than(self, other: Self) -> bool {
        self.proven_step_bound < other.proven_step_bound
            || (self.proven_step_bound == other.proven_step_bound
                && self.proven_stack_bytes < other.proven_stack_bytes)
    }

    pub const fn not_worse_than(self, other: Self) -> bool {
        self.strictly_better_than(other)
            || (self.proven_step_bound == other.proven_step_bound
                && self.proven_stack_bytes == other.proven_stack_bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotRecord {
    pub active: bool,
    pub cafs_entry_idx: u16,
    pub rank: ImplRank,
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub receipt_mac: [u8; 32],
}

impl SlotRecord {
    pub const EMPTY: Self = Self {
        active: false,
        cafs_entry_idx: 0,
        rank: ImplRank {
            proven_step_bound: 0,
            proven_stack_bytes: 0,
        },
        abi_id: [0u8; 32],
        artifact_blake3: [0u8; 32],
        receipt_mac: [0u8; 32],
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateBundle {
    pub abi_slot: usize,
    pub abi_id: [u8; 32],
    pub artifact_bytes: Vec<u8>,
    pub artifact_blake3: [u8; 32],
    pub rank: ImplRank,
    pub receipt_mac: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwapDecision {
    InstalledInitial,
    HotSwappedImprovement,
    RetainedCurrentNoImprovement,
    RejectedTamperedReceipt,
    RejectedArtifactHashMismatch,
    RejectedInvalidSlot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotTableState {
    pub active_bank: BankId,
    pub generation: u64,
    pub slots: [SlotRecord; SLOT_CAPACITY],
    pub bank_a_valid: bool,
    pub bank_b_valid: bool,
    pub corrupt_bank_detected: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotTableError {
    Io(BlockIoError),
    CaFs(CaFsDiskError),
    BadChecksum,
    BadEncoding,
    BadReceiptInBank { slot: usize },
    ArtifactMissingOrCorrupt { slot: usize },
    BothBanksCorrupt,
}

impl From<BlockIoError> for SlotTableError {
    fn from(value: BlockIoError) -> Self {
        Self::Io(value)
    }
}

impl From<CaFsDiskError> for SlotTableError {
    fn from(value: CaFsDiskError) -> Self {
        Self::CaFs(value)
    }
}

pub fn compute_receipt_mac(
    abi_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    rank: ImplRank,
) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(RECEIPT_DOMAIN);
    hasher.update(abi_id);
    hasher.update(artifact_blake3);
    hasher.update(&rank.proven_step_bound.to_le_bytes());
    hasher.update(&rank.proven_stack_bytes.to_le_bytes());
    hasher.update(AUTHORITY_TAG);
    *hasher.finalize().as_bytes()
}

pub fn mint_honest_candidate(
    abi_slot: usize,
    abi_id: [u8; 32],
    artifact_bytes: Vec<u8>,
    rank: ImplRank,
) -> CandidateBundle {
    let artifact_blake3 = *blake3::hash(&artifact_bytes).as_bytes();
    let receipt_mac = compute_receipt_mac(&abi_id, &artifact_blake3, rank);
    CandidateBundle {
        abi_slot,
        abi_id,
        artifact_bytes,
        artifact_blake3,
        rank,
        receipt_mac,
    }
}

pub fn is_slot_receipt_valid(slot: &SlotRecord) -> bool {
    if !slot.active {
        return true;
    }
    let expected = compute_receipt_mac(&slot.abi_id, &slot.artifact_blake3, slot.rank);
    slot.receipt_mac == expected
}

fn slot_block_for_bank(bank: BankId) -> u64 {
    match bank {
        BankId::BankA => SLOT_BANK_A_BLOCK,
        BankId::BankB => SLOT_BANK_B_BLOCK,
    }
}

fn compute_bank_digest(buf: &[u8; BLOCK_SIZE]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(SLOT_BANK_DOMAIN);
    hasher.update(&buf[0..24]);
    hasher.update(&buf[HEADER_BYTES..HEADER_BYTES + SLOT_CAPACITY * SLOT_RECORD_BYTES]);
    *hasher.finalize().as_bytes()
}

fn read_u16_le(buf: &[u8], offset: usize) -> Option<u16> {
    let slice = buf.get(offset..offset.checked_add(2)?)?;
    let arr: [u8; 2] = slice.try_into().ok()?;
    Some(u16::from_le_bytes(arr))
}

fn read_u32_le(buf: &[u8], offset: usize) -> Option<u32> {
    let slice = buf.get(offset..offset.checked_add(4)?)?;
    let arr: [u8; 4] = slice.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

fn read_u64_le(buf: &[u8], offset: usize) -> Option<u64> {
    let slice = buf.get(offset..offset.checked_add(8)?)?;
    let arr: [u8; 8] = slice.try_into().ok()?;
    Some(u64::from_le_bytes(arr))
}

fn read_bytes32(buf: &[u8], offset: usize) -> Option<[u8; 32]> {
    let slice = buf.get(offset..offset.checked_add(32)?)?;
    slice.try_into().ok()
}

fn is_all_zero(block: &[u8; BLOCK_SIZE]) -> bool {
    block.iter().all(|&b| b == 0)
}

pub fn encode_slot_bank(generation: u64, slots: &[SlotRecord; SLOT_CAPACITY]) -> [u8; BLOCK_SIZE] {
    let mut buf = [0u8; BLOCK_SIZE];
    let active_count = slots.iter().filter(|s| s.active).count() as u32;
    buf[0..8].copy_from_slice(&SLOT_MAGIC.to_le_bytes());
    buf[8..12].copy_from_slice(&SLOT_VERSION.to_le_bytes());
    buf[12..16].copy_from_slice(&active_count.to_le_bytes());
    buf[16..24].copy_from_slice(&generation.to_le_bytes());

    for (idx, rec) in slots.iter().enumerate() {
        let base = HEADER_BYTES + idx * SLOT_RECORD_BYTES;
        buf[base] = if rec.active { 1 } else { 0 };
        buf[base + 2..base + 4].copy_from_slice(&rec.cafs_entry_idx.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&rec.rank.proven_step_bound.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&rec.rank.proven_stack_bytes.to_le_bytes());
        buf[base + 24..base + 56].copy_from_slice(&rec.abi_id);
        buf[base + 56..base + 88].copy_from_slice(&rec.artifact_blake3);
        buf[base + 88..base + 120].copy_from_slice(&rec.receipt_mac);
    }

    let digest = compute_bank_digest(&buf);
    buf[24..56].copy_from_slice(&digest);
    buf
}

fn decode_slot_bank(buf: &[u8; BLOCK_SIZE]) -> Result<(u64, [SlotRecord; SLOT_CAPACITY]), SlotTableError> {
    let magic = read_u64_le(buf, 0).ok_or(SlotTableError::BadEncoding)?;
    let version = read_u32_le(buf, 8).ok_or(SlotTableError::BadEncoding)?;
    let active_count = read_u32_le(buf, 12).ok_or(SlotTableError::BadEncoding)?;
    let generation = read_u64_le(buf, 16).ok_or(SlotTableError::BadEncoding)?;
    let stored_digest = read_bytes32(buf, 24).ok_or(SlotTableError::BadEncoding)?;
    if magic != SLOT_MAGIC || version != SLOT_VERSION || generation == 0 {
        return Err(SlotTableError::BadEncoding);
    }
    if buf[56..64].iter().any(|&b| b != 0) {
        return Err(SlotTableError::BadEncoding);
    }
    let expected_digest = compute_bank_digest(buf);
    if stored_digest != expected_digest {
        return Err(SlotTableError::BadChecksum);
    }

    let mut slots = [SlotRecord::EMPTY; SLOT_CAPACITY];
    let mut observed_active = 0u32;
    for (idx, dst) in slots.iter_mut().enumerate() {
        let base = HEADER_BYTES + idx * SLOT_RECORD_BYTES;
        let active = match buf[base] {
            0 => false,
            1 => true,
            _ => return Err(SlotTableError::BadEncoding),
        };
        if buf[base + 1] != 0
            || buf[base + 4..base + 8].iter().any(|&b| b != 0)
            || buf[base + 120..base + 128].iter().any(|&b| b != 0)
        {
            return Err(SlotTableError::BadEncoding);
        }
        let cafs_entry_idx = read_u16_le(buf, base + 2).ok_or(SlotTableError::BadEncoding)?;
        let step_bound = read_u64_le(buf, base + 8).ok_or(SlotTableError::BadEncoding)?;
        let stack_bytes = read_u64_le(buf, base + 16).ok_or(SlotTableError::BadEncoding)?;
        let abi_id = read_bytes32(buf, base + 24).ok_or(SlotTableError::BadEncoding)?;
        let artifact_blake3 = read_bytes32(buf, base + 56).ok_or(SlotTableError::BadEncoding)?;
        let receipt_mac = read_bytes32(buf, base + 88).ok_or(SlotTableError::BadEncoding)?;

        let rec = SlotRecord {
            active,
            cafs_entry_idx,
            rank: ImplRank {
                proven_step_bound: step_bound,
                proven_stack_bytes: stack_bytes,
            },
            abi_id,
            artifact_blake3,
            receipt_mac,
        };
        if active {
            observed_active += 1;
            if !is_slot_receipt_valid(&rec) {
                return Err(SlotTableError::BadReceiptInBank { slot: idx });
            }
        }
        *dst = rec;
    }

    if observed_active != active_count {
        return Err(SlotTableError::BadEncoding);
    }
    Ok((generation, slots))
}

pub fn format_slot_table<D: BlockDevicePort>(dev: &mut D) -> Result<SlotTableState, SlotTableError> {
    let slots = [SlotRecord::EMPTY; SLOT_CAPACITY];
    let bank_a = encode_slot_bank(1, &slots);
    let zero_block = [0u8; BLOCK_SIZE];
    dev.write_block(SLOT_BANK_A_BLOCK, &bank_a)?;
    dev.write_block(SLOT_BANK_B_BLOCK, &zero_block)?;
    dev.sync_all()?;
    Ok(SlotTableState {
        active_bank: BankId::BankA,
        generation: 1,
        slots,
        bank_a_valid: true,
        bank_b_valid: false,
        corrupt_bank_detected: false,
    })
}

/// Cold-reopen recovery of the dual-bank slot table from Blocks 4 & 5, cross-checking
/// every active slot's artifact digest against the recovered CAFS volume.
pub fn recover_slot_table<D: BlockDevicePort>(
    dev: &mut D,
    cafs: &CaFsRecoveredState,
) -> Result<Option<SlotTableState>, SlotTableError> {
    let mut raw_a = [0u8; BLOCK_SIZE];
    let mut raw_b = [0u8; BLOCK_SIZE];
    let read_a_ok = dev.read_block(SLOT_BANK_A_BLOCK, &mut raw_a).is_ok();
    let read_b_ok = dev.read_block(SLOT_BANK_B_BLOCK, &mut raw_b).is_ok();

    let dec_a = if read_a_ok {
        decode_slot_bank(&raw_a).ok()
    } else {
        None
    };
    let dec_b = if read_b_ok {
        decode_slot_bank(&raw_b).ok()
    } else {
        None
    };

    let a_nonzero = !is_all_zero(&raw_a);
    let b_nonzero = !is_all_zero(&raw_b);

    let chosen = match (dec_a, dec_b) {
        (Some((gen_a, slots_a)), Some((gen_b, slots_b))) => {
            if gen_b > gen_a {
                SlotTableState {
                    active_bank: BankId::BankB,
                    generation: gen_b,
                    slots: slots_b,
                    bank_a_valid: true,
                    bank_b_valid: true,
                    corrupt_bank_detected: false,
                }
            } else {
                SlotTableState {
                    active_bank: BankId::BankA,
                    generation: gen_a,
                    slots: slots_a,
                    bank_a_valid: true,
                    bank_b_valid: true,
                    corrupt_bank_detected: false,
                }
            }
        }
        (Some((gen_a, slots_a)), None) => SlotTableState {
            active_bank: BankId::BankA,
            generation: gen_a,
            slots: slots_a,
            bank_a_valid: true,
            bank_b_valid: false,
            corrupt_bank_detected: b_nonzero || !read_b_ok,
        },
        (None, Some((gen_b, slots_b))) => SlotTableState {
            active_bank: BankId::BankB,
            generation: gen_b,
            slots: slots_b,
            bank_a_valid: false,
            bank_b_valid: true,
            corrupt_bank_detected: a_nonzero || !read_a_ok,
        },
        (None, None) => {
            if read_a_ok && read_b_ok && !a_nonzero && !b_nonzero {
                return Ok(None);
            }
            return Err(SlotTableError::BothBanksCorrupt);
        }
    };

    // Verify every active slot references an intact CAFS entry whose data blocks hash to artifact_blake3.
    for (idx, rec) in chosen.slots.iter().enumerate() {
        if rec.active {
            let bytes = read_and_verify_cafs_file(dev, cafs, rec.cafs_entry_idx as usize)
                .map_err(|_| SlotTableError::ArtifactMissingOrCorrupt { slot: idx })?;
            let actual = *blake3::hash(&bytes).as_bytes();
            if actual != rec.artifact_blake3 {
                return Err(SlotTableError::ArtifactMissingOrCorrupt { slot: idx });
            }
        }
    }

    Ok(Some(chosen))
}

/// Submit a candidate implementation bundle for atomic receipt-gated hot-swap.
pub fn submit_candidate<D: BlockDevicePort>(
    dev: &mut D,
    cafs: &mut CaFsRecoveredState,
    table: &mut SlotTableState,
    candidate: &CandidateBundle,
    bug: PlantedBug,
) -> Result<SwapDecision, SlotTableError> {
    if candidate.abi_slot >= SLOT_CAPACITY {
        return Ok(SwapDecision::RejectedInvalidSlot);
    }

    let computed_artifact_hash = *blake3::hash(&candidate.artifact_bytes).as_bytes();
    if computed_artifact_hash != candidate.artifact_blake3 {
        return Ok(SwapDecision::RejectedArtifactHashMismatch);
    }

    let expected_mac = compute_receipt_mac(
        &candidate.abi_id,
        &candidate.artifact_blake3,
        candidate.rank,
    );
    if bug != PlantedBug::SkipReceiptCheck && candidate.receipt_mac != expected_mac {
        return Ok(SwapDecision::RejectedTamperedReceipt);
    }

    let current = table.slots[candidate.abi_slot];
    let decision = if !current.active {
        SwapDecision::InstalledInitial
    } else if candidate.rank.strictly_better_than(current.rank) {
        SwapDecision::HotSwappedImprovement
    } else if bug == PlantedBug::AllowDowngrade {
        // Deliberate planted bug: admit a worse/equal rank!
        SwapDecision::HotSwappedImprovement
    } else {
        return Ok(SwapDecision::RetainedCurrentNoImprovement);
    };

    // Step 1: Persist content-addressed artifact into CAFS BEFORE committing slot bank.
    let (entry_idx, persisted_hash) =
        append_cafs_file(dev, cafs, &candidate.artifact_bytes, bug)?;
    if persisted_hash != candidate.artifact_blake3 {
        return Err(SlotTableError::ArtifactMissingOrCorrupt {
            slot: candidate.abi_slot,
        });
    }
    let cafs_entry_idx = u16::try_from(entry_idx).map_err(|_| SlotTableError::BadEncoding)?;

    // Step 2: Ping-pong commit updated slot table into INACTIVE bank (Block 4 <-> Block 5).
    let mut next_slots = table.slots;
    next_slots[candidate.abi_slot] = SlotRecord {
        active: true,
        cafs_entry_idx,
        rank: candidate.rank,
        abi_id: candidate.abi_id,
        artifact_blake3: candidate.artifact_blake3,
        receipt_mac: candidate.receipt_mac,
    };
    let next_gen = table
        .generation
        .checked_add(1)
        .ok_or(SlotTableError::BadEncoding)?;
    let target_bank = table.active_bank.other();
    let encoded = encode_slot_bank(next_gen, &next_slots);
    dev.write_block(slot_block_for_bank(target_bank), &encoded)?;
    dev.sync_all()?;

    table.active_bank = target_bank;
    table.generation = next_gen;
    table.slots = next_slots;
    Ok(decision)
}

