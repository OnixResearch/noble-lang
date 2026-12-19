//! Crash-safe SQLite3-compatible Write-Ahead Log (WAL) with exact SQLite3 cumulative checksums
//! (`0x377f0682` / `0x377f0683`) AND chained cryptographic BLAKE3 frame integrity seals.

use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use crate::btree::PageStore;
use crate::page::{validate_page_size, PageNumber};
use crate::{SqliteError, SqliteResult};

/// SQLite3 WAL magic for little-endian 32-bit checksum accumulation.
pub const WAL_MAGIC_LE: u32 = 0x377f_0682;

/// SQLite3 WAL magic for big-endian 32-bit checksum accumulation.
pub const WAL_MAGIC_BE: u32 = 0x377f_0683;

/// SQLite3 WAL format version (`3007000`).
pub const WAL_FORMAT_VERSION: u32 = 3_007_000;

/// Exact byte length of an SQLite3 WAL header.
pub const WAL_HEADER_SIZE: usize = 32;

/// Exact byte length of an SQLite3 WAL frame header.
pub const WAL_FRAME_HEADER_SIZE: usize = 24;

/// Magic prefix for the chained BLAKE3 WAL seal sidecar file (`<db>-wal.b3`).
pub const WAL_SEAL_MAGIC: [u8; 8] = *b"NSQLB3W1";

/// Domain separator for WAL header BLAKE3 seal.
const DOMAIN_WAL_HEADER: &[u8] = b"noble-sqlite-wal-hdr/v1";

/// Domain separator for chained WAL frame BLAKE3 seal.
const DOMAIN_WAL_FRAME: &[u8] = b"noble-sqlite-wal-frame/v1";

/// Closed WAL integrity policy enum (no silent fallback).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WalIntegrityPolicy {
    /// Enforce both SQLite3 cumulative `(s0, s1)` checksum AND chained BLAKE3 frame seals.
    RequireBlake3Seal,
    /// Enforce SQLite3 cumulative `(s0, s1)` checksum only (for importing external `sqlite3` WALs).
    SqliteChecksumOnly,
}

/// Derive the standard SQLite3 WAL path (`<db_path>-wal`).
pub fn wal_path_for(db_path: &Path) -> PathBuf {
    let mut os = db_path.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

/// Derive the BLAKE3 seal sidecar path (`<db_path>-wal.b3`).
pub fn wal_seal_path_for(wal_path: &Path) -> PathBuf {
    let mut os = wal_path.as_os_str().to_os_string();
    os.push(".b3");
    PathBuf::from(os)
}

/// Exact SQLite3 WAL cumulative checksum function (`walChecksumBytes`).
///
/// `data.len()` MUST be a multiple of 8 bytes.
pub fn wal_checksum(
    data: &[u8],
    initial: (u32, u32),
    big_endian: bool,
) -> SqliteResult<(u32, u32)> {
    if !data.len().is_multiple_of(8) {
        return Err(SqliteError::WalCorrupt(format!(
            "WAL checksum input length {} is not a multiple of 8",
            data.len()
        )));
    }
    let mut s0 = initial.0;
    let mut s1 = initial.1;
    let mut pos = 0usize;
    while pos < data.len() {
        let w0_bytes = [data[pos], data[pos + 1], data[pos + 2], data[pos + 3]];
        let w1_bytes = [data[pos + 4], data[pos + 5], data[pos + 6], data[pos + 7]];
        let (x0, x1) = if big_endian {
            (u32::from_be_bytes(w0_bytes), u32::from_be_bytes(w1_bytes))
        } else {
            (u32::from_le_bytes(w0_bytes), u32::from_le_bytes(w1_bytes))
        };
        s0 = s0.wrapping_add(x0).wrapping_add(s1);
        s1 = s1.wrapping_add(x1).wrapping_add(s0);
        pos += 8;
    }
    Ok((s0, s1))
}

/// Compute the BLAKE3 integrity seal of a 32-byte WAL header.
pub fn compute_header_seal(header_bytes: &[u8; WAL_HEADER_SIZE]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_WAL_HEADER);
    hasher.update(header_bytes);
    *hasher.finalize().as_bytes()
}

/// Compute the chained BLAKE3 integrity seal of WAL frame `frame_index`.
pub fn compute_frame_seal(
    prev_seal: &[u8; 32],
    frame_index: u64,
    frame_header: &[u8; WAL_FRAME_HEADER_SIZE],
    page_bytes: &[u8],
) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_WAL_FRAME);
    hasher.update(prev_seal);
    hasher.update(&frame_index.to_be_bytes());
    hasher.update(frame_header);
    hasher.update(page_bytes);
    *hasher.finalize().as_bytes()
}

/// Exact 32-byte SQLite3 WAL header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalHeader {
    pub magic: u32,
    pub format_version: u32,
    pub page_size: u32,
    pub checkpoint_seq: u32,
    pub salt1: u32,
    pub salt2: u32,
    pub checksum1: u32,
    pub checksum2: u32,
}

impl WalHeader {
    /// Construct a fresh WAL header using little-endian checksum mode (`0x377f0682`) and computed checksums.
    pub fn new(page_size: u32, checkpoint_seq: u32, salt1: u32, salt2: u32) -> SqliteResult<Self> {
        validate_page_size(page_size)?;
        let mut prefix = [0u8; 24];
        prefix[0..4].copy_from_slice(&WAL_MAGIC_LE.to_be_bytes());
        prefix[4..8].copy_from_slice(&WAL_FORMAT_VERSION.to_be_bytes());
        prefix[8..12].copy_from_slice(&page_size.to_be_bytes());
        prefix[12..16].copy_from_slice(&checkpoint_seq.to_be_bytes());
        prefix[16..20].copy_from_slice(&salt1.to_be_bytes());
        prefix[20..24].copy_from_slice(&salt2.to_be_bytes());
        let (checksum1, checksum2) = wal_checksum(&prefix, (0, 0), false)?;
        Ok(Self {
            magic: WAL_MAGIC_LE,
            format_version: WAL_FORMAT_VERSION,
            page_size,
            checkpoint_seq,
            salt1,
            salt2,
            checksum1,
            checksum2,
        })
    }

    pub fn is_big_endian_checksum(&self) -> bool {
        self.magic == WAL_MAGIC_BE
    }

    /// Encode all 32 bytes explicitly (zero struct wildcards).
    pub fn encode(&self) -> [u8; WAL_HEADER_SIZE] {
        let WalHeader {
            magic,
            format_version,
            page_size,
            checkpoint_seq,
            salt1,
            salt2,
            checksum1,
            checksum2,
        } = *self;
        let mut out = [0u8; WAL_HEADER_SIZE];
        out[0..4].copy_from_slice(&magic.to_be_bytes());
        out[4..8].copy_from_slice(&format_version.to_be_bytes());
        out[8..12].copy_from_slice(&page_size.to_be_bytes());
        out[12..16].copy_from_slice(&checkpoint_seq.to_be_bytes());
        out[16..20].copy_from_slice(&salt1.to_be_bytes());
        out[20..24].copy_from_slice(&salt2.to_be_bytes());
        out[24..28].copy_from_slice(&checksum1.to_be_bytes());
        out[28..32].copy_from_slice(&checksum2.to_be_bytes());
        out
    }

    /// Decode and strictly verify magic, format version, page size, and header checksum `(s0, s1)`.
    pub fn decode(bytes: &[u8]) -> SqliteResult<Self> {
        let hdr = bytes.get(0..WAL_HEADER_SIZE).ok_or_else(|| {
            SqliteError::WalCorrupt(format!(
                "WAL header truncated: got {} bytes, need {}",
                bytes.len(),
                WAL_HEADER_SIZE
            ))
        })?;
        let magic = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
        let big_endian = match magic {
            WAL_MAGIC_LE => false,
            WAL_MAGIC_BE => true,
            other => {
                return Err(SqliteError::WalCorrupt(format!(
                    "invalid WAL magic 0x{:08X}",
                    other
                )));
            }
        };
        let format_version = u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]);
        if format_version != WAL_FORMAT_VERSION {
            return Err(SqliteError::WalCorrupt(format!(
                "unsupported WAL format version {}",
                format_version
            )));
        }
        let page_size = u32::from_be_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
        validate_page_size(page_size).map_err(|_| {
            SqliteError::WalCorrupt(format!("invalid WAL page_size {}", page_size))
        })?;
        let checkpoint_seq = u32::from_be_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
        let salt1 = u32::from_be_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]);
        let salt2 = u32::from_be_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]);
        let checksum1 = u32::from_be_bytes([hdr[24], hdr[25], hdr[26], hdr[27]]);
        let checksum2 = u32::from_be_bytes([hdr[28], hdr[29], hdr[30], hdr[31]]);

        let (calc1, calc2) = wal_checksum(&hdr[0..24], (0, 0), big_endian)?;
        if calc1 != checksum1 || calc2 != checksum2 {
            return Err(SqliteError::WalCorrupt(format!(
                "WAL header checksum mismatch: stored=({:08X},{:08X}) computed=({:08X},{:08X})",
                checksum1, checksum2, calc1, calc2
            )));
        }

        Ok(Self {
            magic,
            format_version,
            page_size,
            checkpoint_seq,
            salt1,
            salt2,
            checksum1,
            checksum2,
        })
    }
}

/// Exact 24-byte SQLite3 WAL frame header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalFrameHeader {
    pub page_number: PageNumber,
    pub db_size_after_commit: u32,
    pub salt1: u32,
    pub salt2: u32,
    pub checksum1: u32,
    pub checksum2: u32,
}

impl WalFrameHeader {
    pub fn encode(&self) -> [u8; WAL_FRAME_HEADER_SIZE] {
        let WalFrameHeader {
            page_number,
            db_size_after_commit,
            salt1,
            salt2,
            checksum1,
            checksum2,
        } = *self;
        let mut out = [0u8; WAL_FRAME_HEADER_SIZE];
        out[0..4].copy_from_slice(&page_number.get().to_be_bytes());
        out[4..8].copy_from_slice(&db_size_after_commit.to_be_bytes());
        out[8..12].copy_from_slice(&salt1.to_be_bytes());
        out[12..16].copy_from_slice(&salt2.to_be_bytes());
        out[16..20].copy_from_slice(&checksum1.to_be_bytes());
        out[20..24].copy_from_slice(&checksum2.to_be_bytes());
        out
    }

    pub fn decode(bytes: &[u8]) -> SqliteResult<Self> {
        let hdr = bytes.get(0..WAL_FRAME_HEADER_SIZE).ok_or_else(|| {
            SqliteError::WalCorrupt("WAL frame header truncated".to_string())
        })?;
        let raw_pg = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
        let page_number = PageNumber::new(raw_pg).map_err(|_| {
            SqliteError::WalCorrupt("WAL frame page_number 0 is invalid".to_string())
        })?;
        let db_size_after_commit = u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]);
        let salt1 = u32::from_be_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
        let salt2 = u32::from_be_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
        let checksum1 = u32::from_be_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]);
        let checksum2 = u32::from_be_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]);

        Ok(Self {
            page_number,
            db_size_after_commit,
            salt1,
            salt2,
            checksum1,
            checksum2,
        })
    }
}

/// Result of validating and recovering a WAL file.
#[derive(Debug, Clone)]
pub struct WalRecovery {
    pub header: WalHeader,
    pub committed_frames: Vec<(PageNumber, Vec<u8>)>,
    pub committed_db_size: Option<u32>,
    pub committed_frame_count: usize,
    pub truncated_uncommitted_frames: usize,
    pub last_committed_checksum: (u32, u32),
    pub last_committed_seal: [u8; 32],
}

/// Active crash-safe WAL writer backed by `<db>-wal` and `<db>-wal.b3`.
#[derive(Debug, Clone)]
pub struct WalWriter {
    wal_path: PathBuf,
    seal_path: PathBuf,
    header: WalHeader,
    running_checksum: (u32, u32),
    running_seal: [u8; 32],
    total_frames: usize,
    committed_checksum: (u32, u32),
    committed_seal: [u8; 32],
    committed_frames: usize,
}

impl WalWriter {
    /// Initialize a brand-new WAL file and BLAKE3 seal file on disk.
    pub fn create_fresh(
        wal_path: PathBuf,
        page_size: u32,
        checkpoint_seq: u32,
        salt1: u32,
        salt2: u32,
    ) -> SqliteResult<Self> {
        let header = WalHeader::new(page_size, checkpoint_seq, salt1, salt2)?;
        let header_bytes = header.encode();
        let header_seal = compute_header_seal(&header_bytes);
        let seal_path = wal_seal_path_for(&wal_path);

        {
            let mut wf = File::create(&wal_path)?;
            wf.write_all(&header_bytes)?;
            wf.sync_data()?;
        }
        {
            let mut sf = File::create(&seal_path)?;
            sf.write_all(&WAL_SEAL_MAGIC)?;
            sf.write_all(&header_seal)?;
            sf.sync_data()?;
        }

        let init_ck = (header.checksum1, header.checksum2);
        Ok(Self {
            wal_path,
            seal_path,
            header,
            running_checksum: init_ck,
            running_seal: header_seal,
            total_frames: 0,
            committed_checksum: init_ck,
            committed_seal: header_seal,
            committed_frames: 0,
        })
    }

    /// Resume appending to an already-recovered WAL at its exact committed frontier.
    pub fn from_recovery(wal_path: PathBuf, recovery: &WalRecovery) -> Self {
        let seal_path = wal_seal_path_for(&wal_path);
        Self {
            wal_path,
            seal_path,
            header: recovery.header,
            running_checksum: recovery.last_committed_checksum,
            running_seal: recovery.last_committed_seal,
            total_frames: recovery.committed_frame_count,
            committed_checksum: recovery.last_committed_checksum,
            committed_seal: recovery.last_committed_seal,
            committed_frames: recovery.committed_frame_count,
        }
    }

    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    pub fn seal_path(&self) -> &Path {
        &self.seal_path
    }

    pub fn committed_frames(&self) -> usize {
        self.committed_frames
    }

    pub fn total_frames(&self) -> usize {
        self.total_frames
    }

    /// Append a batch of dirty pages as WAL frames. If `commit_db_size` is `Some(sz)`, the final
    /// frame carries `db_size_after_commit = sz`, both files are fsynced, and the committed frontier advances.
    pub fn append_pages(
        &mut self,
        pages: &[(PageNumber, &[u8])],
        commit_db_size: Option<u32>,
    ) -> SqliteResult<()> {
        if pages.is_empty() {
            return Ok(());
        }
        let page_size = self.header.page_size as usize;
        let big_endian = self.header.is_big_endian_checksum();

        let mut wal_buf = Vec::with_capacity(pages.len() * (WAL_FRAME_HEADER_SIZE + page_size));
        let mut seal_buf = Vec::with_capacity(pages.len() * 32);

        let mut ck = self.running_checksum;
        let mut seal = self.running_seal;
        let mut frame_idx = self.total_frames as u64;

        for (i, (page_no, page_bytes)) in pages.iter().enumerate() {
            if page_bytes.len() != page_size {
                return Err(SqliteError::WalCorrupt(format!(
                    "WAL append page {} len {} != page_size {}",
                    page_no.get(),
                    page_bytes.len(),
                    page_size
                )));
            }
            let is_last = i + 1 == pages.len();
            let db_size_after_commit = if is_last {
                commit_db_size.unwrap_or(0)
            } else {
                0
            };

            let mut hdr_prefix = [0u8; 8];
            hdr_prefix[0..4].copy_from_slice(&page_no.get().to_be_bytes());
            hdr_prefix[4..8].copy_from_slice(&db_size_after_commit.to_be_bytes());

            ck = wal_checksum(&hdr_prefix, ck, big_endian)?;
            ck = wal_checksum(page_bytes, ck, big_endian)?;

            let frame_hdr = WalFrameHeader {
                page_number: *page_no,
                db_size_after_commit,
                salt1: self.header.salt1,
                salt2: self.header.salt2,
                checksum1: ck.0,
                checksum2: ck.1,
            };
            let frame_hdr_bytes = frame_hdr.encode();
            seal = compute_frame_seal(&seal, frame_idx, &frame_hdr_bytes, page_bytes);
            frame_idx += 1;

            wal_buf.extend_from_slice(&frame_hdr_bytes);
            wal_buf.extend_from_slice(page_bytes);
            seal_buf.extend_from_slice(&seal);
        }

        {
            let mut wf = OpenOptions::new().append(true).open(&self.wal_path)?;
            wf.write_all(&wal_buf)?;
            if commit_db_size.is_some() {
                wf.sync_data()?;
            }
        }
        {
            let mut sf = OpenOptions::new().append(true).open(&self.seal_path)?;
            sf.write_all(&seal_buf)?;
            if commit_db_size.is_some() {
                sf.sync_data()?;
            }
        }

        self.running_checksum = ck;
        self.running_seal = seal;
        self.total_frames = frame_idx as usize;
        if commit_db_size.is_some() {
            self.committed_checksum = ck;
            self.committed_seal = seal;
            self.committed_frames = self.total_frames;
        }
        Ok(())
    }

    /// Truncate any uncommitted tail frames back to the last committed frontier (used on `ROLLBACK`).
    pub fn rollback_uncommitted(&mut self) -> SqliteResult<()> {
        let frame_stride = WAL_FRAME_HEADER_SIZE + (self.header.page_size as usize);
        let wal_target_len = (WAL_HEADER_SIZE + self.committed_frames * frame_stride) as u64;
        let seal_target_len = (8 + 32 + self.committed_frames * 32) as u64;

        let wf = OpenOptions::new().write(true).open(&self.wal_path)?;
        wf.set_len(wal_target_len)?;
        wf.sync_data()?;

        let sf = OpenOptions::new().write(true).open(&self.seal_path)?;
        sf.set_len(seal_target_len)?;
        sf.sync_data()?;

        self.running_checksum = self.committed_checksum;
        self.running_seal = self.committed_seal;
        self.total_frames = self.committed_frames;
        Ok(())
    }

    /// Remove `<db>-wal` and `<db>-wal.b3` after a clean checkpoint.
    pub fn remove_files(&self) -> SqliteResult<()> {
        remove_wal_files(&self.wal_path)
    }
}

/// Remove `<db>-wal` and `<db>-wal.b3` if present.
pub fn remove_wal_files(wal_path: &Path) -> SqliteResult<()> {
    let seal_path = wal_seal_path_for(wal_path);
    if wal_path.exists() {
        fs::remove_file(wal_path)?;
    }
    if seal_path.exists() {
        fs::remove_file(seal_path)?;
    }
    Ok(())
}

/// Validate and recover a WAL file, returning all committed frames and truncating any
/// cleanly-written uncommitted tail frames left behind by a mid-transaction crash.
///
/// Fails closed with `ERR_WAL_CORRUPT` on any 1-bit flip in the WAL header, any WAL frame
/// header or page payload, cumulative checksum `(s0, s1)`, or chained BLAKE3 seal.
pub fn recover_wal(
    wal_path: &Path,
    expected_page_size: u32,
    policy: WalIntegrityPolicy,
) -> SqliteResult<WalRecovery> {
    let wal_bytes = fs::read(wal_path)?;
    let header = WalHeader::decode(&wal_bytes)?;
    if header.page_size != expected_page_size {
        return Err(SqliteError::WalCorrupt(format!(
            "WAL page_size {} mismatches DB page_size {}",
            header.page_size, expected_page_size
        )));
    }

    let mut hdr_arr = [0u8; WAL_HEADER_SIZE];
    hdr_arr.copy_from_slice(&wal_bytes[0..WAL_HEADER_SIZE]);
    let expected_header_seal = compute_header_seal(&hdr_arr);

    let seal_path = wal_seal_path_for(wal_path);
    let seal_bytes = match policy {
        WalIntegrityPolicy::RequireBlake3Seal => {
            if !seal_path.exists() {
                return Err(SqliteError::WalCorrupt(
                    "missing BLAKE3 WAL integrity seal sidecar".to_string(),
                ));
            }
            let bytes = fs::read(&seal_path)?;
            if bytes.len() < 40 {
                return Err(SqliteError::WalCorrupt(
                    "BLAKE3 WAL seal sidecar truncated".to_string(),
                ));
            }
            if bytes[0..8] != WAL_SEAL_MAGIC {
                return Err(SqliteError::WalCorrupt(
                    "invalid BLAKE3 WAL seal sidecar magic".to_string(),
                ));
            }
            if bytes[8..40] != expected_header_seal {
                return Err(SqliteError::WalCorrupt(
                    "WAL header BLAKE3 seal mismatch".to_string(),
                ));
            }
            Some(bytes)
        }
        WalIntegrityPolicy::SqliteChecksumOnly => None,
    };

    let page_size = header.page_size as usize;
    let frame_stride = WAL_FRAME_HEADER_SIZE + page_size;
    let body = &wal_bytes[WAL_HEADER_SIZE..];
    if (body.len() % frame_stride) != 0 {
        return Err(SqliteError::WalCorrupt(format!(
            "WAL body length {} is not a multiple of frame stride {}",
            body.len(),
            frame_stride
        )));
    }
    let total_frames = body.len() / frame_stride;

    if let Some(ref sb) = seal_bytes {
        let expected_seal_len = 40 + total_frames * 32;
        if sb.len() != expected_seal_len {
            return Err(SqliteError::WalCorrupt(format!(
                "BLAKE3 seal count mismatch: file len {}, expected {}",
                sb.len(),
                expected_seal_len
            )));
        }
    }

    let big_endian = header.is_big_endian_checksum();
    let mut running_ck = (header.checksum1, header.checksum2);
    let mut running_seal = expected_header_seal;

    let mut committed_frames: Vec<(PageNumber, Vec<u8>)> = Vec::new();
    let mut pending_tx_frames: Vec<(PageNumber, Vec<u8>)> = Vec::new();
    let mut committed_db_size: Option<u32> = None;
    let mut committed_frame_count = 0usize;
    let mut last_committed_checksum = running_ck;
    let mut last_committed_seal = running_seal;

    for idx in 0..total_frames {
        let off = idx * frame_stride;
        let frame_hdr_slice = &body[off..off + WAL_FRAME_HEADER_SIZE];
        let page_slice = &body[off + WAL_FRAME_HEADER_SIZE..off + frame_stride];
        let frame_hdr = WalFrameHeader::decode(frame_hdr_slice)?;

        if frame_hdr.salt1 != header.salt1 || frame_hdr.salt2 != header.salt2 {
            return Err(SqliteError::WalCorrupt(format!(
                "WAL frame {} salt mismatch",
                idx
            )));
        }

        let ck1 = wal_checksum(&frame_hdr_slice[0..8], running_ck, big_endian)?;
        let ck2 = wal_checksum(page_slice, ck1, big_endian)?;
        if ck2.0 != frame_hdr.checksum1 || ck2.1 != frame_hdr.checksum2 {
            return Err(SqliteError::WalCorrupt(format!(
                "WAL frame {} cumulative checksum mismatch: stored=({:08X},{:08X}) computed=({:08X},{:08X})",
                idx, frame_hdr.checksum1, frame_hdr.checksum2, ck2.0, ck2.1
            )));
        }
        running_ck = ck2;

        let mut frame_hdr_arr = [0u8; WAL_FRAME_HEADER_SIZE];
        frame_hdr_arr.copy_from_slice(frame_hdr_slice);
        let computed_seal = compute_frame_seal(&running_seal, idx as u64, &frame_hdr_arr, page_slice);

        if let Some(ref sb) = seal_bytes {
            let seal_off = 40 + idx * 32;
            if sb[seal_off..seal_off + 32] != computed_seal {
                return Err(SqliteError::WalCorrupt(format!(
                    "WAL frame {} BLAKE3 seal mismatch",
                    idx
                )));
            }
        }
        running_seal = computed_seal;

        pending_tx_frames.push((frame_hdr.page_number, page_slice.to_vec()));
        if frame_hdr.db_size_after_commit > 0 {
            committed_frames.append(&mut pending_tx_frames);
            committed_db_size = Some(frame_hdr.db_size_after_commit);
            committed_frame_count = idx + 1;
            last_committed_checksum = running_ck;
            last_committed_seal = running_seal;
        }
    }

    let truncated_uncommitted_frames = pending_tx_frames.len();
    if truncated_uncommitted_frames > 0 {
        let wal_target_len = (WAL_HEADER_SIZE + committed_frame_count * frame_stride) as u64;
        let wf = OpenOptions::new().write(true).open(wal_path)?;
        wf.set_len(wal_target_len)?;
        wf.sync_data()?;

        if seal_bytes.is_some() {
            let seal_target_len = (40 + committed_frame_count * 32) as u64;
            let sf = OpenOptions::new().write(true).open(&seal_path)?;
            sf.set_len(seal_target_len)?;
            sf.sync_data()?;
        }
    }

    Ok(WalRecovery {
        header,
        committed_frames,
        committed_db_size,
        committed_frame_count,
        truncated_uncommitted_frames,
        last_committed_checksum,
        last_committed_seal,
    })
}

/// Atomically checkpoint a `PageStore` into `db_path` (write temp + fsync + rename) and remove WAL files.
pub fn checkpoint_store_to_db(
    db_path: &Path,
    wal_path: &Path,
    store: &mut PageStore,
) -> SqliteResult<()> {
    let bytes = store.to_bytes()?;
    let mut tmp_os = db_path.as_os_str().to_os_string();
    tmp_os.push(".noble-ckpt-tmp");
    let tmp_path = PathBuf::from(tmp_os);

    {
        let mut f = File::create(&tmp_path)?;
        f.write_all(&bytes)?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, db_path)?;
    store.clear_dirty_pages();
    remove_wal_files(wal_path)?;
    Ok(())
}
