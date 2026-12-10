//! Crash-safe dual-bank (A/B ping-pong) Content-Addressed BLAKE3 Filesystem
//! built directly over Verus-verified `noble_pcc_core::ca_fs` geometry.
//!
//! Block geometry (4 KiB blocks, matching `CAFS_BLOCK_SIZE = 4096`, `CAFS_DATA_START_BLOCK = 8`):
//! - Block 0: CAFS Bank A Superblock (`CaFsSuperblock` + `generation` + `dir_blake3` + `sb_blake3`)
//! - Block 1: CAFS Bank A Directory Table (64 × 64-byte entries = 4096 bytes)
//! - Block 2: CAFS Bank B Superblock
//! - Block 3: CAFS Bank B Directory Table
//! - Blocks 4..=5: Reserved for Target B Atomic Slot Table (Banks A & B)
//! - Blocks 6..=7: Reserved metadata
//! - Blocks 8..total_blocks: Immutable append-only CAFS data extents

use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

use noble_pcc_core::ca_fs::{
    plan_append_extent, validate_cafs_extents, validate_superblock, CaFsError, CaFsFileExtent,
    CaFsSuperblock, CAFS_BLOCK_SIZE, CAFS_DATA_START_BLOCK, CAFS_MAGIC, CAFS_MAX_ENTRIES,
    CAFS_VERSION,
};

pub const BLOCK_SIZE: usize = CAFS_BLOCK_SIZE as usize;
pub const CAFS_BANK_A_SB_BLOCK: u64 = 0;
pub const CAFS_BANK_A_DIR_BLOCK: u64 = 1;
pub const CAFS_BANK_B_SB_BLOCK: u64 = 2;
pub const CAFS_BANK_B_DIR_BLOCK: u64 = 3;

const SB_HASH_DOMAIN: &[u8] = b"noble-cafs-sb/v1";
const DIR_HASH_DOMAIN: &[u8] = b"noble-cafs-dir/v1";
const DIR_ENTRY_BYTES: usize = 64;
const SB_PAYLOAD_END: usize = 80;
const SB_TOTAL_ENCODED: usize = 112;

/// Exhaustive closed enum for deliberate planted-bug negative controls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlantedBug {
    None,
    SkipReceiptCheck,
    AllowDowngrade,
    UnsafeInplaceCommit,
}

impl PlantedBug {
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "none" | "" => Some(Self::None),
            "skip_receipt_check" => Some(Self::SkipReceiptCheck),
            "allow_downgrade" => Some(Self::AllowDowngrade),
            "unsafe_inplace_commit" => Some(Self::UnsafeInplaceCommit),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::SkipReceiptCheck => "skip_receipt_check",
            Self::AllowDowngrade => "allow_downgrade",
            Self::UnsafeInplaceCommit => "unsafe_inplace_commit",
        }
    }
}

/// Active metadata commit bank selector (ping-pong A <-> B).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BankId {
    BankA,
    BankB,
}

impl BankId {
    pub const fn other(self) -> Self {
        match self {
            Self::BankA => Self::BankB,
            Self::BankB => Self::BankA,
        }
    }

    pub const fn cafs_blocks(self) -> (u64, u64) {
        match self {
            Self::BankA => (CAFS_BANK_A_SB_BLOCK, CAFS_BANK_A_DIR_BLOCK),
            Self::BankB => (CAFS_BANK_B_SB_BLOCK, CAFS_BANK_B_DIR_BLOCK),
        }
    }
}

/// Hexagonal block-device port: implemented by `FileBlockDevice` (`/dev/vda` or
/// regular disk image) and pure in-memory `MemBlockDevice` for deterministic unit tests.
pub trait BlockDevicePort {
    fn total_blocks(&self) -> u64;
    fn read_block(&mut self, block_idx: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), BlockIoError>;
    fn write_block(&mut self, block_idx: u64, data: &[u8; BLOCK_SIZE]) -> Result<(), BlockIoError>;
    fn sync_all(&mut self) -> Result<(), BlockIoError>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockIoError {
    OutOfRange { block_idx: u64, total_blocks: u64 },
    Io(String),
}

impl core::fmt::Display for BlockIoError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::OutOfRange {
                block_idx,
                total_blocks,
            } => write!(f, "block {block_idx} out of range (total={total_blocks})"),
            Self::Io(msg) => write!(f, "block I/O error: {msg}"),
        }
    }
}

/// Real file / VirtIO-Blk (`/dev/vda`) implementation of `BlockDevicePort`.
pub struct FileBlockDevice {
    file: File,
    total_blocks: u64,
}

impl FileBlockDevice {
    pub fn open_path(path: &Path, fallback_blocks: u64) -> Result<Self, BlockIoError> {
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(|e| BlockIoError::Io(format!("open `{}`: {e}", path.display())))?;
        let byte_len = file
            .seek(SeekFrom::End(0))
            .map_err(|e| BlockIoError::Io(format!("seek end `{}`: {e}", path.display())))?;
        let detected = byte_len / CAFS_BLOCK_SIZE;
        let total_blocks = if detected >= CAFS_DATA_START_BLOCK + 16 {
            detected
        } else {
            fallback_blocks
        };
        if total_blocks < CAFS_DATA_START_BLOCK + 16 {
            return Err(BlockIoError::Io(format!(
                "block device `{}` too small ({total_blocks} blocks)",
                path.display()
            )));
        }
        Ok(Self { file, total_blocks })
    }
}

impl BlockDevicePort for FileBlockDevice {
    fn total_blocks(&self) -> u64 {
        self.total_blocks
    }

    fn read_block(&mut self, block_idx: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        if block_idx >= self.total_blocks {
            return Err(BlockIoError::OutOfRange {
                block_idx,
                total_blocks: self.total_blocks,
            });
        }
        let offset = block_idx
            .checked_mul(CAFS_BLOCK_SIZE)
            .ok_or(BlockIoError::OutOfRange {
                block_idx,
                total_blocks: self.total_blocks,
            })?;
        self.file
            .seek(SeekFrom::Start(offset))
            .map_err(|e| BlockIoError::Io(format!("seek block {block_idx}: {e}")))?;
        self.file
            .read_exact(out)
            .map_err(|e| BlockIoError::Io(format!("read block {block_idx}: {e}")))?;
        Ok(())
    }

    fn write_block(&mut self, block_idx: u64, data: &[u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        if block_idx >= self.total_blocks {
            return Err(BlockIoError::OutOfRange {
                block_idx,
                total_blocks: self.total_blocks,
            });
        }
        let offset = block_idx
            .checked_mul(CAFS_BLOCK_SIZE)
            .ok_or(BlockIoError::OutOfRange {
                block_idx,
                total_blocks: self.total_blocks,
            })?;
        self.file
            .seek(SeekFrom::Start(offset))
            .map_err(|e| BlockIoError::Io(format!("seek block {block_idx}: {e}")))?;
        self.file
            .write_all(data)
            .map_err(|e| BlockIoError::Io(format!("write block {block_idx}: {e}")))?;
        Ok(())
    }

    fn sync_all(&mut self) -> Result<(), BlockIoError> {
        self.file
            .sync_all()
            .map_err(|e| BlockIoError::Io(format!("sync_all: {e}")))
    }
}

/// Deterministic in-memory `BlockDevicePort` with optional fault injection hooks for unit tests.
#[derive(Clone, Debug)]
pub struct MemBlockDevice {
    blocks: Vec<[u8; BLOCK_SIZE]>,
}

impl MemBlockDevice {
    pub fn new(total_blocks: usize) -> Self {
        Self {
            blocks: vec![[0u8; BLOCK_SIZE]; total_blocks],
        }
    }

    pub fn corrupt_byte(&mut self, block_idx: usize, byte_offset: usize) {
        if let Some(blk) = self.blocks.get_mut(block_idx) {
            if let Some(b) = blk.get_mut(byte_offset) {
                *b ^= 0xFF;
            }
        }
    }

    pub fn raw_block(&self, block_idx: usize) -> Option<&[u8; BLOCK_SIZE]> {
        self.blocks.get(block_idx)
    }
}

impl BlockDevicePort for MemBlockDevice {
    fn total_blocks(&self) -> u64 {
        self.blocks.len() as u64
    }

    fn read_block(&mut self, block_idx: u64, out: &mut [u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        let idx = usize::try_from(block_idx).map_err(|_| BlockIoError::OutOfRange {
            block_idx,
            total_blocks: self.total_blocks(),
        })?;
        let blk = self.blocks.get(idx).ok_or(BlockIoError::OutOfRange {
            block_idx,
            total_blocks: self.total_blocks(),
        })?;
        *out = *blk;
        Ok(())
    }

    fn write_block(&mut self, block_idx: u64, data: &[u8; BLOCK_SIZE]) -> Result<(), BlockIoError> {
        let total = self.total_blocks();
        let idx = usize::try_from(block_idx).map_err(|_| BlockIoError::OutOfRange {
            block_idx,
            total_blocks: total,
        })?;
        let blk = self.blocks.get_mut(idx).ok_or(BlockIoError::OutOfRange {
            block_idx,
            total_blocks: total,
        })?;
        *blk = *data;
        Ok(())
    }

    fn sync_all(&mut self) -> Result<(), BlockIoError> {
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaFsDirEntry {
    pub extent: CaFsFileExtent,
    pub content_blake3: [u8; 32],
}

impl CaFsDirEntry {
    pub const EMPTY: Self = Self {
        extent: CaFsFileExtent {
            active: false,
            start_block: 0,
            block_count: 0,
            byte_len: 0,
        },
        content_blake3: [0u8; 32],
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaFsRecoveredState {
    pub active_bank: BankId,
    pub generation: u64,
    pub superblock: CaFsSuperblock,
    pub entries: [CaFsDirEntry; CAFS_MAX_ENTRIES],
    pub bank_a_valid: bool,
    pub bank_b_valid: bool,
    pub corrupt_bank_detected: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaFsDiskError {
    Io(BlockIoError),
    Core(CaFsError),
    BadChecksum,
    BadEncoding,
    BothBanksCorrupt,
    EntryOutOfBounds,
    ContentHashMismatch { entry_idx: usize },
}

impl From<BlockIoError> for CaFsDiskError {
    fn from(value: BlockIoError) -> Self {
        Self::Io(value)
    }
}

impl From<CaFsError> for CaFsDiskError {
    fn from(value: CaFsError) -> Self {
        Self::Core(value)
    }
}

fn blake3_domain(domain: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain);
    hasher.update(payload);
    *hasher.finalize().as_bytes()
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

pub fn encode_dir_block(entries: &[CaFsDirEntry; CAFS_MAX_ENTRIES]) -> [u8; BLOCK_SIZE] {
    let mut buf = [0u8; BLOCK_SIZE];
    for (idx, entry) in entries.iter().enumerate() {
        let base = idx * DIR_ENTRY_BYTES;
        buf[base] = if entry.extent.active { 1 } else { 0 };
        buf[base + 8..base + 16].copy_from_slice(&entry.extent.start_block.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&entry.extent.block_count.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&entry.extent.byte_len.to_le_bytes());
        buf[base + 32..base + 64].copy_from_slice(&entry.content_blake3);
    }
    buf
}

pub fn decode_dir_block(
    buf: &[u8; BLOCK_SIZE],
    expected_entry_count: u32,
) -> Result<[CaFsDirEntry; CAFS_MAX_ENTRIES], CaFsDiskError> {
    let mut entries = [CaFsDirEntry::EMPTY; CAFS_MAX_ENTRIES];
    let active_limit = expected_entry_count as usize;
    if active_limit > CAFS_MAX_ENTRIES {
        return Err(CaFsDiskError::Core(CaFsError::EntryCountExceedsMax));
    }
    for (idx, slot) in entries.iter_mut().enumerate() {
        let base = idx * DIR_ENTRY_BYTES;
        let active_flag = buf[base];
        let active = match active_flag {
            0 => false,
            1 => true,
            _ => return Err(CaFsDiskError::BadEncoding),
        };
        if buf[base + 1..base + 8].iter().any(|&b| b != 0) {
            return Err(CaFsDiskError::BadEncoding);
        }
        let start_block = read_u64_le(buf, base + 8).ok_or(CaFsDiskError::BadEncoding)?;
        let block_count = read_u64_le(buf, base + 16).ok_or(CaFsDiskError::BadEncoding)?;
        let byte_len = read_u64_le(buf, base + 24).ok_or(CaFsDiskError::BadEncoding)?;
        let content_blake3 = read_bytes32(buf, base + 32).ok_or(CaFsDiskError::BadEncoding)?;
        if idx < active_limit && !active {
            return Err(CaFsDiskError::BadEncoding);
        }
        if idx >= active_limit && active {
            return Err(CaFsDiskError::BadEncoding);
        }
        *slot = CaFsDirEntry {
            extent: CaFsFileExtent {
                active,
                start_block,
                block_count,
                byte_len,
            },
            content_blake3,
        };
    }
    Ok(entries)
}

pub fn encode_superblock_block(
    sb: &CaFsSuperblock,
    generation: u64,
    dir_block: &[u8; BLOCK_SIZE],
) -> [u8; BLOCK_SIZE] {
    let mut buf = [0u8; BLOCK_SIZE];
    buf[0..8].copy_from_slice(&sb.magic.to_le_bytes());
    buf[8..12].copy_from_slice(&sb.version.to_le_bytes());
    buf[12..16].copy_from_slice(&sb.entry_count.to_le_bytes());
    buf[16..24].copy_from_slice(&sb.total_blocks.to_le_bytes());
    buf[24..32].copy_from_slice(&sb.data_start_block.to_le_bytes());
    buf[32..40].copy_from_slice(&sb.next_free_block.to_le_bytes());
    buf[40..48].copy_from_slice(&generation.to_le_bytes());
    let dir_hash = blake3_domain(DIR_HASH_DOMAIN, dir_block);
    buf[48..80].copy_from_slice(&dir_hash);
    let sb_hash = blake3_domain(SB_HASH_DOMAIN, &buf[0..SB_PAYLOAD_END]);
    buf[80..SB_TOTAL_ENCODED].copy_from_slice(&sb_hash);
    buf
}

fn try_decode_bank(
    sb_block: &[u8; BLOCK_SIZE],
    dir_block: &[u8; BLOCK_SIZE],
    disk_blocks: u64,
) -> Result<(u64, CaFsSuperblock, [CaFsDirEntry; CAFS_MAX_ENTRIES]), CaFsDiskError> {
    let stored_sb_hash = read_bytes32(sb_block, 80).ok_or(CaFsDiskError::BadEncoding)?;
    let expected_sb_hash = blake3_domain(SB_HASH_DOMAIN, &sb_block[0..SB_PAYLOAD_END]);
    if stored_sb_hash != expected_sb_hash {
        return Err(CaFsDiskError::BadChecksum);
    }

    let stored_dir_hash = read_bytes32(sb_block, 48).ok_or(CaFsDiskError::BadEncoding)?;
    let expected_dir_hash = blake3_domain(DIR_HASH_DOMAIN, dir_block);
    if stored_dir_hash != expected_dir_hash {
        return Err(CaFsDiskError::BadChecksum);
    }

    let sb = CaFsSuperblock {
        magic: read_u64_le(sb_block, 0).ok_or(CaFsDiskError::BadEncoding)?,
        version: read_u32_le(sb_block, 8).ok_or(CaFsDiskError::BadEncoding)?,
        entry_count: read_u32_le(sb_block, 12).ok_or(CaFsDiskError::BadEncoding)?,
        total_blocks: read_u64_le(sb_block, 16).ok_or(CaFsDiskError::BadEncoding)?,
        data_start_block: read_u64_le(sb_block, 24).ok_or(CaFsDiskError::BadEncoding)?,
        next_free_block: read_u64_le(sb_block, 32).ok_or(CaFsDiskError::BadEncoding)?,
    };
    let generation = read_u64_le(sb_block, 40).ok_or(CaFsDiskError::BadEncoding)?;
    if generation == 0 {
        return Err(CaFsDiskError::BadEncoding);
    }

    // Verus-verified superblock & pairwise disjoint extent geometry checks.
    validate_superblock(&sb, disk_blocks)?;
    let entries = decode_dir_block(dir_block, sb.entry_count)?;
    let extents: [CaFsFileExtent; CAFS_MAX_ENTRIES] = entries.map(|e| e.extent);
    validate_cafs_extents(&extents, &sb)?;

    Ok((generation, sb, entries))
}

/// Format a fresh CAFS volume into Bank A at `generation = 1`.
pub fn format_cafs<D: BlockDevicePort>(dev: &mut D) -> Result<CaFsRecoveredState, CaFsDiskError> {
    let total_blocks = dev.total_blocks();
    let sb = CaFsSuperblock {
        magic: CAFS_MAGIC,
        version: CAFS_VERSION,
        total_blocks,
        data_start_block: CAFS_DATA_START_BLOCK,
        next_free_block: CAFS_DATA_START_BLOCK,
        entry_count: 0,
    };
    validate_superblock(&sb, total_blocks)?;
    let entries = [CaFsDirEntry::EMPTY; CAFS_MAX_ENTRIES];
    let dir_block = encode_dir_block(&entries);
    let sb_block = encode_superblock_block(&sb, 1, &dir_block);
    let zero_block = [0u8; BLOCK_SIZE];

    // Write Bank A dir -> sync -> Bank A sb -> clear Bank B -> sync.
    dev.write_block(CAFS_BANK_A_DIR_BLOCK, &dir_block)?;
    dev.sync_all()?;
    dev.write_block(CAFS_BANK_A_SB_BLOCK, &sb_block)?;
    dev.write_block(CAFS_BANK_B_SB_BLOCK, &zero_block)?;
    dev.write_block(CAFS_BANK_B_DIR_BLOCK, &zero_block)?;
    dev.sync_all()?;

    Ok(CaFsRecoveredState {
        active_bank: BankId::BankA,
        generation: 1,
        superblock: sb,
        entries,
        bank_a_valid: true,
        bank_b_valid: false,
        corrupt_bank_detected: false,
    })
}

/// Recover CAFS state directly from raw blocks 0..=3, selecting the highest-generation
/// cryptographically valid and Verus-geometry-valid bank.
///
/// Returns `Ok(None)` ONLY when both banks are all-zero (unformatted blank disk).
pub fn recover_cafs<D: BlockDevicePort>(
    dev: &mut D,
) -> Result<Option<CaFsRecoveredState>, CaFsDiskError> {
    let total_blocks = dev.total_blocks();
    let mut sb_a = [0u8; BLOCK_SIZE];
    let mut dir_a = [0u8; BLOCK_SIZE];
    let mut sb_b = [0u8; BLOCK_SIZE];
    let mut dir_b = [0u8; BLOCK_SIZE];

    let read_a_ok = dev.read_block(CAFS_BANK_A_SB_BLOCK, &mut sb_a).is_ok()
        && dev.read_block(CAFS_BANK_A_DIR_BLOCK, &mut dir_a).is_ok();
    let read_b_ok = dev.read_block(CAFS_BANK_B_SB_BLOCK, &mut sb_b).is_ok()
        && dev.read_block(CAFS_BANK_B_DIR_BLOCK, &mut dir_b).is_ok();

    let bank_a = if read_a_ok {
        try_decode_bank(&sb_a, &dir_a, total_blocks).ok()
    } else {
        None
    };
    let bank_b = if read_b_ok {
        try_decode_bank(&sb_b, &dir_b, total_blocks).ok()
    } else {
        None
    };

    let a_nonzero = !is_all_zero(&sb_a) || !is_all_zero(&dir_a);
    let b_nonzero = !is_all_zero(&sb_b) || !is_all_zero(&dir_b);

    match (bank_a, bank_b) {
        (Some((gen_a, sb_va, ent_a)), Some((gen_b, sb_vb, ent_b))) => {
            if gen_b > gen_a {
                Ok(Some(CaFsRecoveredState {
                    active_bank: BankId::BankB,
                    generation: gen_b,
                    superblock: sb_vb,
                    entries: ent_b,
                    bank_a_valid: true,
                    bank_b_valid: true,
                    corrupt_bank_detected: false,
                }))
            } else {
                Ok(Some(CaFsRecoveredState {
                    active_bank: BankId::BankA,
                    generation: gen_a,
                    superblock: sb_va,
                    entries: ent_a,
                    bank_a_valid: true,
                    bank_b_valid: true,
                    corrupt_bank_detected: false,
                }))
            }
        }
        (Some((gen_a, sb_va, ent_a)), None) => Ok(Some(CaFsRecoveredState {
            active_bank: BankId::BankA,
            generation: gen_a,
            superblock: sb_va,
            entries: ent_a,
            bank_a_valid: true,
            bank_b_valid: false,
            corrupt_bank_detected: b_nonzero || !read_b_ok,
        })),
        (None, Some((gen_b, sb_vb, ent_b))) => Ok(Some(CaFsRecoveredState {
            active_bank: BankId::BankB,
            generation: gen_b,
            superblock: sb_vb,
            entries: ent_b,
            bank_a_valid: false,
            bank_b_valid: true,
            corrupt_bank_detected: a_nonzero || !read_a_ok,
        })),
        (None, None) => {
            if read_a_ok && read_b_ok && !a_nonzero && !b_nonzero {
                Ok(None)
            } else {
                Err(CaFsDiskError::BothBanksCorrupt)
            }
        }
    }
}

/// Append a content-addressed file using Verus-verified `plan_append_extent`,
/// writing immutable data blocks BEFORE ping-pong committing the inactive metadata bank.
pub fn append_cafs_file<D: BlockDevicePort>(
    dev: &mut D,
    state: &mut CaFsRecoveredState,
    payload: &[u8],
    bug: PlantedBug,
) -> Result<(usize, [u8; 32]), CaFsDiskError> {
    let content_hash = *blake3::hash(payload).as_bytes();
    let (ext, new_next_free) = plan_append_extent(&state.superblock, payload.len() as u64)?;
    let entry_idx = state.superblock.entry_count as usize;
    if entry_idx >= CAFS_MAX_ENTRIES {
        return Err(CaFsDiskError::Core(CaFsError::DirectoryFull));
    }

    let mut next_entries = state.entries;
    next_entries[entry_idx] = CaFsDirEntry {
        extent: ext,
        content_blake3: content_hash,
    };
    let next_sb = CaFsSuperblock {
        magic: state.superblock.magic,
        version: state.superblock.version,
        total_blocks: state.superblock.total_blocks,
        data_start_block: state.superblock.data_start_block,
        next_free_block: new_next_free,
        entry_count: state.superblock.entry_count + 1,
    };
    let next_gen = state.generation.checked_add(1).ok_or(CaFsDiskError::BadEncoding)?;

    // Validate full next geometry with Verus-verified validators before writing anything.
    validate_superblock(&next_sb, dev.total_blocks())?;
    let extents_arr: [CaFsFileExtent; CAFS_MAX_ENTRIES] = next_entries.map(|e| e.extent);
    validate_cafs_extents(&extents_arr, &next_sb)?;

    let dir_block = encode_dir_block(&next_entries);
    let sb_block = encode_superblock_block(&next_sb, next_gen, &dir_block);

    if bug == PlantedBug::UnsafeInplaceCommit {
        // Deliberate planted bug: commit superblock referencing UNWRITTEN data blocks
        // directly over the active bank (destroying crash-safety and content hash integrity!).
        let (active_sb_blk, active_dir_blk) = state.active_bank.cafs_blocks();
        dev.write_block(active_dir_blk, &dir_block)?;
        dev.write_block(active_sb_blk, &sb_block)?;
        dev.sync_all()?;
        // Skip writing payload data blocks so committed file digest fails on readback!
        state.generation = next_gen;
        state.superblock = next_sb;
        state.entries = next_entries;
        return Ok((entry_idx, content_hash));
    }

    // Step 1: Write immutable data blocks strictly in `[ext.start_block, new_next_free)`
    // (disjoint from all previously committed extents by `lemma_append_disjoint_from_committed`).
    let mut blk_buf = [0u8; BLOCK_SIZE];
    for i in 0..ext.block_count {
        blk_buf.fill(0);
        let start = (i as usize).saturating_mul(BLOCK_SIZE);
        let end = start.saturating_add(BLOCK_SIZE).min(payload.len());
        if start < end {
            blk_buf[0..(end - start)].copy_from_slice(&payload[start..end]);
        }
        dev.write_block(ext.start_block + i, &blk_buf)?;
    }
    dev.sync_all()?;

    // Step 2: Ping-pong commit to the INACTIVE bank (directory first, then superblock).
    let target_bank = state.active_bank.other();
    let (target_sb_blk, target_dir_blk) = target_bank.cafs_blocks();
    dev.write_block(target_dir_blk, &dir_block)?;
    dev.sync_all()?;
    dev.write_block(target_sb_blk, &sb_block)?;
    dev.sync_all()?;

    state.active_bank = target_bank;
    state.generation = next_gen;
    state.superblock = next_sb;
    state.entries = next_entries;
    Ok((entry_idx, content_hash))
}

/// Read back an active CAFS entry and verify its exact BLAKE3 content digest.
pub fn read_and_verify_cafs_file<D: BlockDevicePort>(
    dev: &mut D,
    state: &CaFsRecoveredState,
    entry_idx: usize,
) -> Result<Vec<u8>, CaFsDiskError> {
    if entry_idx >= state.superblock.entry_count as usize || entry_idx >= CAFS_MAX_ENTRIES {
        return Err(CaFsDiskError::EntryOutOfBounds);
    }
    let entry = state.entries[entry_idx];
    if !entry.extent.active {
        return Err(CaFsDiskError::EntryOutOfBounds);
    }
    let byte_len = usize::try_from(entry.extent.byte_len).map_err(|_| CaFsDiskError::BadEncoding)?;
    let mut out = Vec::with_capacity(byte_len);
    let mut blk_buf = [0u8; BLOCK_SIZE];
    let mut remaining = byte_len;

    for i in 0..entry.extent.block_count {
        dev.read_block(entry.extent.start_block + i, &mut blk_buf)?;
        let take = remaining.min(BLOCK_SIZE);
        out.extend_from_slice(&blk_buf[0..take]);
        remaining -= take;
    }

    let actual_hash = *blake3::hash(&out).as_bytes();
    if actual_hash != entry.content_blake3 {
        return Err(CaFsDiskError::ContentHashMismatch { entry_idx });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cafs_dual_bank_append_recover_and_corrupt_bank_fallback() {
        let mut dev = MemBlockDevice::new(128);
        assert_eq!(recover_cafs(&mut dev).expect("blank"), None);

        let mut state = format_cafs(&mut dev).expect("format");
        assert_eq!(state.generation, 1);
        assert_eq!(state.active_bank, BankId::BankA);

        let payload_0 = b"noble verified kernel artifact v1";
        let (idx0, hash0) =
            append_cafs_file(&mut dev, &mut state, payload_0, PlantedBug::None).expect("append 0");
        assert_eq!(idx0, 0);
        assert_eq!(state.active_bank, BankId::BankB);
        assert_eq!(state.generation, 2);

        let payload_1 = vec![0xA5u8; 5000]; // spans 2 blocks
        let (idx1, hash1) =
            append_cafs_file(&mut dev, &mut state, &payload_1, PlantedBug::None).expect("append 1");
        assert_eq!(idx1, 1);
        assert_eq!(state.active_bank, BankId::BankA);
        assert_eq!(state.generation, 3);

        // Normal recovery picks Bank A (generation 3).
        let rec = recover_cafs(&mut dev).expect("recover").expect("some");
        assert_eq!(rec.generation, 3);
        assert_eq!(rec.active_bank, BankId::BankA);
        assert!(!rec.corrupt_bank_detected);
        assert_eq!(
            read_and_verify_cafs_file(&mut dev, &rec, 0).expect("read 0"),
            payload_0
        );
        assert_eq!(
            read_and_verify_cafs_file(&mut dev, &rec, 1).expect("read 1"),
            payload_1
        );
        assert_eq!(rec.entries[0].content_blake3, hash0);
        assert_eq!(rec.entries[1].content_blake3, hash1);

        // Simulate torn/corrupted write on Bank A (block 0): recovery MUST fall back cleanly to Bank B (generation 2)!
        dev.corrupt_byte(CAFS_BANK_A_SB_BLOCK as usize, 10);
        let fallback = recover_cafs(&mut dev)
            .expect("recover fallback")
            .expect("bank B intact");
        assert_eq!(fallback.generation, 2);
        assert_eq!(fallback.active_bank, BankId::BankB);
        assert!(fallback.corrupt_bank_detected);
        assert_eq!(
            read_and_verify_cafs_file(&mut dev, &fallback, 0).expect("read 0 after fallback"),
            payload_0
        );
    }

    #[test]
    fn cafs_planted_bug_unsafe_inplace_commit_triggers_hash_mismatch() {
        let mut dev = MemBlockDevice::new(128);
        let mut state = format_cafs(&mut dev).expect("format");
        let payload = b"non-zero payload that must be persisted before superblock commit";
        let (idx, _) = append_cafs_file(&mut dev, &mut state, payload, PlantedBug::UnsafeInplaceCommit)
            .expect("buggy commit returns ok");
        let err = read_and_verify_cafs_file(&mut dev, &state, idx)
            .expect_err("buggy commit MUST fail content hash verification");
        assert_eq!(err, CaFsDiskError::ContentHashMismatch { entry_idx: idx });
    }
}
