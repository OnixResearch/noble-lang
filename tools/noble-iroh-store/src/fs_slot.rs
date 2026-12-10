#![forbid(unsafe_code)]
//! Atomic filesystem slot table and bounded watch-sync loop for `noble-iroh-store`.
//!
//! Strictly outside Noble's TCB. Only `VerifiedImplSlot` values minted from a
//! live-replayed `AdmissionReceipt` can ever be written to `--out-dir`.

use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use serde::Deserialize;

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionVerifierPort, Blake3Hex32, BlobStorePort,
    BundleHash, CoreError, DocIndexPort, InMemorySlotTable, SlotTablePort, SwapOutcome,
    VerifiedImplSlot, WorldStoreSyncEngine, MAX_ARTIFACT_BYTES,
};

static ATOMIC_WRITE_SEQ: AtomicU64 = AtomicU64::new(1);

const MAX_SLOT_RECEIPT_BYTES: usize = 256 * 1024;
const MAX_SLOT_DIR_ENTRIES: usize = 4096;

pub(crate) fn next_atomic_write_seq() -> u64 {
    ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed)
}

// Exact OS/architecture `O_NOFOLLOW` bitmasks matching kernel UAPI headers and `libc`:
// - Linux x86/x86_64/riscv/s390x/loongarch64: 0o400_000 (0x20000)
// - Linux aarch64/arm/powerpc/powerpc64:      0o100_000 (0x8000)
// - macOS/iOS/BSD family:                     0x0100
// Any unsupported Unix target fails at compile time rather than silently passing
// the wrong flag bitmask to `open(2)`.
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o100_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NOFOLLOW_FLAG: i32 = 0x0100;

#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))
))]
compile_error!(
    "O_NOFOLLOW_FLAG is not defined for this Unix target OS/architecture; \
     refusing to silently compile with an incorrect flag bitmask"
);

/// Return the compile-time-verified `O_NOFOLLOW` bitmask for the active Unix target.
#[cfg(unix)]
pub const fn o_nofollow_flag() -> i32 {
    O_NOFOLLOW_FLAG
}

/// Atomic filesystem-backed `SlotTablePort`.
///
/// Persists content-addressed `<out_dir>/<abi_id>.<artifact_blake3>.artifact.bin`
/// first, then atomically commits `<out_dir>/<abi_id>.slot.json` as the sole
/// atomic commit point via `create_new(true)` + `O_NOFOLLOW` temp files ONLY
/// when `InMemorySlotTable` admits an initial install or a strictly improving
/// hot-swap.
#[derive(Debug, Clone)]
pub struct AtomicFsSlotTable {
    out_dir: PathBuf,
    inner: InMemorySlotTable,
    last_io_error: Option<String>,
}

pub(crate) fn reject_parent_dir_components(path: &Path) -> Result<(), CoreError> {
    if path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(CoreError::Transport(format!(
            "out_dir `{}` contains forbidden parent traversal `..` component (rejected fail-closed)",
            path.display()
        )));
    }
    Ok(())
}

pub(crate) fn resolve_out_dir_path(out_dir: &Path) -> Result<PathBuf, CoreError> {
    reject_parent_dir_components(out_dir)?;
    let mut resolved = if out_dir.is_relative() {
        fs::canonicalize(".")
            .map_err(|e| CoreError::Transport(format!("canonicalize working directory `.`: {e}")))?
    } else {
        PathBuf::new()
    };
    for component in out_dir.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(CoreError::Transport(format!(
                    "out_dir `{}` contains forbidden parent traversal `..` component (rejected fail-closed)",
                    out_dir.display()
                )));
            }
            other => resolved.push(other),
        }
    }
    Ok(resolved)
}

pub(crate) fn reject_symlink_in_path(path: &Path, allow_missing_tail: bool) -> Result<(), CoreError> {
    reject_parent_dir_components(path)?;
    let mut prefix = PathBuf::new();
    for component in path.components() {
        prefix.push(component);
        match fs::symlink_metadata(&prefix) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(CoreError::Transport(format!(
                        "out_dir component `{}` is a symlink (rejected fail-closed)",
                        prefix.display()
                    )));
                }
            }
            Err(e) if allow_missing_tail && e.kind() == std::io::ErrorKind::NotFound => break,
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat out_dir component `{}`: {e}",
                    prefix.display()
                )));
            }
        }
    }
    Ok(())
}

pub(crate) fn verify_existing_dir_no_symlinks(dir: &Path) -> Result<(), CoreError> {
    reject_symlink_in_path(dir, false)?;
    let meta = fs::symlink_metadata(dir)
        .map_err(|e| CoreError::Transport(format!("stat out_dir `{}`: {e}", dir.display())))?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(CoreError::Transport(format!(
            "out_dir `{}` must be a non-symlink directory",
            dir.display()
        )));
    }
    Ok(())
}

pub(crate) fn write_new_nofollow_temp_mode(
    tmp_path: &Path,
    bytes: &[u8],
    mode_override: Option<u32>,
) -> Result<(), String> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
        if let Some(mode) = mode_override {
            opts.mode(mode);
        }
    }
    #[cfg(not(unix))]
    {
        let _ = mode_override;
    }
    let mut file = opts
        .open(tmp_path)
        .map_err(|e| format!("create temp file `{}`: {e}", tmp_path.display()))?;
    if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
        drop(file);
        match fs::remove_file(tmp_path) {
            Ok(()) => {}
            Err(cleanup_err) => {
                return Err(format!(
                    "write temp file `{}`: {e} (cleanup also failed: {cleanup_err})",
                    tmp_path.display()
                ));
            }
        }
        return Err(format!("write temp file `{}`: {e}", tmp_path.display()));
    }
    Ok(())
}

pub(crate) fn atomic_write_via_nofollow_temp_mode(
    tmp_path: &Path,
    dest_path: &Path,
    bytes: &[u8],
    mode_override: Option<u32>,
) -> Result<(), String> {
    write_new_nofollow_temp_mode(tmp_path, bytes, mode_override)?;
    if let Err(e) = fs::rename(tmp_path, dest_path) {
        match fs::remove_file(tmp_path) {
            Ok(()) => {}
            Err(cleanup_err) => {
                return Err(format!(
                    "atomic rename `{}` -> `{}`: {e} (cleanup also failed: {cleanup_err})",
                    tmp_path.display(),
                    dest_path.display()
                ));
            }
        }
        return Err(format!(
            "atomic rename `{}` -> `{}`: {e}",
            tmp_path.display(),
            dest_path.display()
        ));
    }
    Ok(())
}

pub(crate) fn atomic_write_via_nofollow_temp(
    tmp_path: &Path,
    dest_path: &Path,
    bytes: &[u8],
) -> Result<(), String> {
    atomic_write_via_nofollow_temp_mode(tmp_path, dest_path, bytes, None)
}

pub(crate) enum ReadRegularFileError {
    SymlinkAttack(String),
    Other,
}

enum ValidateSlotError {
    SymlinkAttack(String),
    Torn,
}

#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const ELOOP_ERRNO: i32 = 62;

fn is_eloop_error(err: &std::io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(ELOOP_ERRNO)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

pub(crate) fn read_regular_file_nofollow(
    path: &Path,
    max_bytes: usize,
) -> Result<Vec<u8>, ReadRegularFileError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }
    let file = opts.open(path).map_err(|e| {
        if is_eloop_error(&e) {
            ReadRegularFileError::SymlinkAttack(format!(
                "symlink attack (ELOOP) on open `{}` with O_NOFOLLOW: {e}",
                path.display()
            ))
        } else {
            ReadRegularFileError::Other
        }
    })?;
    let meta = file.metadata().map_err(|_| ReadRegularFileError::Other)?;
    if !meta.is_file() {
        return Err(ReadRegularFileError::Other);
    }
    let mut bytes = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut bytes)
        .map_err(|_| ReadRegularFileError::Other)?;
    if bytes.len() > max_bytes {
        return Err(ReadRegularFileError::Other);
    }
    Ok(bytes)
}

/// Private wire struct for validating committed `<abi_id>.slot.json` files during
/// crash recovery. Discarded immediately; NEVER constructs a `VerifiedImplSlot`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SlotReceiptDiskWire {
    schema: String,
    status: String,
    abi_id: String,
    artifact_blake3: String,
    artifact_filename: String,
    bundle_blake3: String,
    step_bound: u64,
    stack_bytes: u64,
    artifact_len: usize,
    checker_summary: String,
}

/// Integrity-checked metadata summary of a committed on-disk slot found during
/// crash recovery. Intentionally NOT a `VerifiedImplSlot` (never bypasses live
/// cryptographic replay for runtime admission).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommittedSlotRecord {
    pub abi_id: AbiId,
    pub artifact_blake3: Blake3Hex32,
    pub bundle_blake3: BundleHash,
    pub artifact_path: PathBuf,
    pub receipt_path: PathBuf,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub artifact_len: usize,
}

/// Deterministic report returned by [`AtomicFsSlotTable::recover_slot_dir`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotDirRecoveryReport {
    pub orphan_tmps_removed: usize,
    pub valid_committed_slots: Vec<CommittedSlotRecord>,
    pub torn_slot_files: Vec<PathBuf>,
}

impl From<ReadRegularFileError> for ValidateSlotError {
    fn from(err: ReadRegularFileError) -> Self {
        match err {
            ReadRegularFileError::SymlinkAttack(msg) => Self::SymlinkAttack(msg),
            ReadRegularFileError::Other => Self::Torn,
        }
    }
}

fn validate_committed_slot_file(
    out_dir: &Path,
    expected_abi_hex: &str,
    receipt_path: &Path,
) -> Result<CommittedSlotRecord, ValidateSlotError> {
    let raw = read_regular_file_nofollow(receipt_path, MAX_SLOT_RECEIPT_BYTES)?;
    reject_duplicate_json_keys(&raw).map_err(|_| ValidateSlotError::Torn)?;
    let wire: SlotReceiptDiskWire =
        serde_json::from_slice(&raw).map_err(|_| ValidateSlotError::Torn)?;
    let SlotReceiptDiskWire {
        schema,
        status,
        abi_id: wire_abi_hex,
        artifact_blake3: wire_art_hex,
        artifact_filename,
        bundle_blake3: wire_bundle_hex,
        step_bound,
        stack_bytes,
        artifact_len,
        checker_summary,
    } = wire;

    if schema != "noble-iroh-slot-receipt/v1" {
        return Err(ValidateSlotError::Torn);
    }
    if status != "admitted_live_replayed" {
        return Err(ValidateSlotError::Torn);
    }
    if checker_summary.is_empty() {
        return Err(ValidateSlotError::Torn);
    }
    if wire_abi_hex != expected_abi_hex {
        return Err(ValidateSlotError::Torn);
    }

    let abi_id = AbiId::parse_hex(&wire_abi_hex).map_err(|_| ValidateSlotError::Torn)?;
    let artifact_blake3 =
        Blake3Hex32::parse_hex(&wire_art_hex).map_err(|_| ValidateSlotError::Torn)?;
    let bundle_blake3 =
        BundleHash::parse_hex(&wire_bundle_hex).map_err(|_| ValidateSlotError::Torn)?;

    let expected_filename = format!("{}.{}.artifact.bin", abi_id.to_hex(), artifact_blake3.to_hex());
    if artifact_filename != expected_filename {
        return Err(ValidateSlotError::Torn);
    }
    if artifact_len > MAX_ARTIFACT_BYTES {
        return Err(ValidateSlotError::Torn);
    }

    let artifact_path = out_dir.join(&expected_filename);
    let art_bytes = read_regular_file_nofollow(&artifact_path, MAX_ARTIFACT_BYTES)?;
    if art_bytes.len() != artifact_len {
        return Err(ValidateSlotError::Torn);
    }
    let actual_blake3 = Blake3Hex32::of_bytes(&art_bytes);
    if actual_blake3 != artifact_blake3 {
        return Err(ValidateSlotError::Torn);
    }

    Ok(CommittedSlotRecord {
        abi_id,
        artifact_blake3,
        bundle_blake3,
        artifact_path,
        receipt_path: receipt_path.to_path_buf(),
        step_bound,
        stack_bytes,
        artifact_len,
    })
}

impl AtomicFsSlotTable {
    pub fn new(out_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(&out_dir)?;
        reject_symlink_in_path(&resolved, true)?;
        fs::create_dir_all(&resolved)
            .map_err(|e| CoreError::Transport(format!("create out_dir `{}`: {e}", resolved.display())))?;
        verify_existing_dir_no_symlinks(&resolved)?;
        Ok(Self {
            out_dir: resolved,
            inner: InMemorySlotTable::new(),
            last_io_error: None,
        })
    }

    /// Sweep orphan `.tmp.*` staging artifacts left by interrupted writes and
    /// cryptographically verify every committed `<abi_id>.slot.json` against its
    /// content-addressed `<abi_id>.<artifact_blake3>.artifact.bin` via `O_NOFOLLOW`.
    ///
    /// Torn or corrupted `.slot.json` files are reported fail-closed in
    /// `torn_slot_files` without panicking or fabricating runtime admission.
    pub fn recover_slot_dir(&self) -> Result<SlotDirRecoveryReport, CoreError> {
        verify_existing_dir_no_symlinks(&self.out_dir)?;
        let mut entries: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(&self.out_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.out_dir.display()))
        })?;
        for entry_res in read_dir {
            if entries.len() >= MAX_SLOT_DIR_ENTRIES {
                return Err(CoreError::Transport(format!(
                    "slot dir `{}` exceeds MAX_SLOT_DIR_ENTRIES ({MAX_SLOT_DIR_ENTRIES})",
                    self.out_dir.display()
                )));
            }
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.out_dir.display()))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            entries.push((name, entry.path()));
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));

        let mut orphan_tmps_removed = 0usize;
        let mut valid_committed_slots = Vec::new();
        let mut torn_slot_files = Vec::new();

        for (name, path) in entries {
            let meta = fs::symlink_metadata(&path).map_err(|e| {
                CoreError::Transport(format!("lstat `{}` during recovery: {e}", path.display()))
            })?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in slot directory during recovery (rejected fail-closed)",
                    path.display()
                )));
            }

            if name.starts_with('.') && name.contains(".tmp.") && meta.is_file() {
                if let Some(pid) = crate::disk_store::parse_tmp_pid(&name) {
                    if crate::disk_store::is_pid_alive(pid) {
                        continue;
                    }
                }
                fs::remove_file(&path).map_err(|e| {
                    CoreError::Transport(format!(
                        "remove orphan temp file `{}`: {e}",
                        path.display()
                    ))
                })?;
                orphan_tmps_removed = orphan_tmps_removed.saturating_add(1);
                continue;
            }

            if !name.starts_with('.') {
                if let Some(abi_hex) = name.strip_suffix(".slot.json") {
                    match validate_committed_slot_file(&self.out_dir, abi_hex, &path) {
                        Ok(record) => {
                            if valid_committed_slots.len() < MAX_SLOT_DIR_ENTRIES {
                                valid_committed_slots.push(record);
                            }
                        }
                        Err(ValidateSlotError::SymlinkAttack(msg)) => {
                            return Err(CoreError::Transport(msg));
                        }
                        Err(ValidateSlotError::Torn) => {
                            if torn_slot_files.len() < MAX_SLOT_DIR_ENTRIES {
                                torn_slot_files.push(path);
                            }
                        }
                    }
                }
            }
        }

        Ok(SlotDirRecoveryReport {
            orphan_tmps_removed,
            valid_committed_slots,
            torn_slot_files,
        })
    }

    pub fn out_dir(&self) -> &Path {
        &self.out_dir
    }

    pub fn content_addressed_artifact_path(
        &self,
        abi_id: &AbiId,
        artifact_blake3: &Blake3Hex32,
    ) -> PathBuf {
        self.out_dir.join(format!(
            "{}.{}.artifact.bin",
            abi_id.to_hex(),
            artifact_blake3.to_hex()
        ))
    }

    pub fn artifact_path(&self, abi_id: &AbiId) -> PathBuf {
        match self.inner.current_slot(abi_id) {
            Some(slot) => self.content_addressed_artifact_path(abi_id, slot.artifact_blake3()),
            None => self.out_dir.join(format!("{}.artifact.bin", abi_id.to_hex())),
        }
    }

    pub fn receipt_path(&self, abi_id: &AbiId) -> PathBuf {
        self.out_dir.join(format!("{}.slot.json", abi_id.to_hex()))
    }

    pub fn last_io_error(&self) -> Option<&str> {
        self.last_io_error.as_deref()
    }

    fn persist_slot_atomically(&self, slot: &VerifiedImplSlot) -> Result<(), String> {
        let seq = ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed);
        self.persist_slot_atomically_with_seq(slot, seq)
    }

    fn persist_slot_atomically_with_seq(
        &self,
        slot: &VerifiedImplSlot,
        seq: u64,
    ) -> Result<(), String> {
        verify_existing_dir_no_symlinks(&self.out_dir).map_err(|e| e.to_string())?;
        let pid = std::process::id();
        let abi_hex = slot.abi_id().to_hex();
        let art_hex = slot.artifact_blake3().to_hex();
        let artifact_filename = format!("{abi_hex}.{art_hex}.artifact.bin");
        let artifact_dest = self.out_dir.join(&artifact_filename);

        let artifact_existed_before = match fs::symlink_metadata(&artifact_dest) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "content-addressed artifact destination `{}` is a symlink (rejected fail-closed)",
                        artifact_dest.display()
                    ));
                }
                true
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => {
                return Err(format!(
                    "stat artifact destination `{}`: {e}",
                    artifact_dest.display()
                ));
            }
        };
        let is_active_artifact = self
            .inner
            .current_slot(slot.abi_id())
            .is_some_and(|cur| cur.artifact_blake3() == slot.artifact_blake3());

        // Step 1: Persist immutable content-addressed artifact first via create_new + O_NOFOLLOW.
        let artifact_tmp = self
            .out_dir
            .join(format!(".{abi_hex}.{art_hex}.artifact.bin.tmp.{pid}.{seq}"));
        atomic_write_via_nofollow_temp(&artifact_tmp, &artifact_dest, slot.artifact_bytes())?;

        // Step 2: Re-verify out_dir and atomically commit `<abi_id>.slot.json` as sole commit point.
        let commit_res = (|| -> Result<(), String> {
            verify_existing_dir_no_symlinks(&self.out_dir).map_err(|e| e.to_string())?;
            let receipt_json = serde_json::json!({
                "schema": "noble-iroh-slot-receipt/v1",
                "status": "admitted_live_replayed",
                "abi_id": abi_hex,
                "artifact_blake3": art_hex,
                "artifact_filename": artifact_filename,
                "bundle_blake3": slot.bundle_blake3().to_hex(),
                "step_bound": slot.rank().proven_step_bound(),
                "stack_bytes": slot.rank().proven_stack_bytes(),
                "artifact_len": slot.artifact_bytes().len(),
                "checker_summary": slot.checker_summary(),
            });
            let receipt_bytes = serde_json::to_vec_pretty(&receipt_json)
                .map_err(|e| format!("serialize slot receipt: {e}"))?;

            let receipt_dest = self.receipt_path(slot.abi_id());
            match fs::symlink_metadata(&receipt_dest) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err(format!(
                        "slot receipt destination `{}` is a symlink (rejected fail-closed)",
                        receipt_dest.display()
                    ));
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(format!(
                        "stat slot receipt destination `{}`: {e}",
                        receipt_dest.display()
                    ));
                }
            }
            let receipt_tmp = self
                .out_dir
                .join(format!(".{abi_hex}.slot.json.tmp.{pid}.{seq}"));
            atomic_write_via_nofollow_temp(&receipt_tmp, &receipt_dest, &receipt_bytes)
        })();

        if let Err(err) = commit_res {
            if !is_active_artifact && !artifact_existed_before {
                if let Err(cleanup_err) = fs::remove_file(&artifact_dest) {
                    return Err(format!("{err} (artifact rollback also failed: {cleanup_err})"));
                }
            }
            return Err(err);
        }

        Ok(())
    }
}

impl SlotTablePort for AtomicFsSlotTable {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot> {
        self.inner.current_slot(abi_id)
    }

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError> {
        let should_persist = match self.inner.current_slot(slot.abi_id()) {
            None => true,
            Some(current) => slot.rank().strictly_better_than(current.rank()),
        };

        if should_persist {
            if let Err(err) = self.persist_slot_atomically(&slot) {
                self.last_io_error = Some(err.clone());
                return Err(CoreError::Transport(err));
            }
        }

        self.inner.install_or_swap(slot)
    }

    fn list_slots(&self) -> Vec<VerifiedImplSlot> {
        self.inner.list_slots()
    }
}

/// Summary of a bounded `watch-sync` execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchSyncSummary {
    pub cycles_completed: usize,
    pub total_candidates_seen: usize,
    pub total_installed_or_swapped: usize,
    pub total_retained_current: usize,
    pub total_rejected: usize,
}

/// Run a bounded deterministic watch-sync loop for `max_cycles` passes.
///
/// Between cycles, sleeps `interval` (if `interval > Duration::ZERO` and more
/// cycles remain). Returns aggregate counts across all completed cycles.
pub fn run_watch_sync_bounded<B, D, V, S>(
    engine: &mut WorldStoreSyncEngine,
    blob_store: &B,
    doc_index: &D,
    verifier: &V,
    slots: &mut S,
    max_cycles: usize,
    interval: Duration,
) -> Result<WatchSyncSummary, CoreError>
where
    B: BlobStorePort,
    D: DocIndexPort,
    V: AdmissionVerifierPort,
    S: SlotTablePort,
{
    let mut summary = WatchSyncSummary {
        cycles_completed: 0,
        total_candidates_seen: 0,
        total_installed_or_swapped: 0,
        total_retained_current: 0,
        total_rejected: 0,
    };

    for cycle in 0..max_cycles {
        let report = engine.sync_once(blob_store, doc_index, verifier, slots)?;
        summary.cycles_completed = summary.cycles_completed.saturating_add(1);
        summary.total_candidates_seen = summary
            .total_candidates_seen
            .saturating_add(report.candidates_seen);
        summary.total_installed_or_swapped = summary
            .total_installed_or_swapped
            .saturating_add(report.installed_or_swapped);
        summary.total_retained_current = summary
            .total_retained_current
            .saturating_add(report.retained_current);
        summary.total_rejected = summary.total_rejected.saturating_add(report.rejected);

        if cycle.saturating_add(1) < max_cycles && !interval.is_zero() {
            std::thread::sleep(interval);
        }
    }

    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AdmissionReceipt, AdmissionVerdict, AuthorId, Blake3Hex32, BundleHash, CandidateOutcome,
        ContractId, DocIndexEntry, DocKey, ImplBundle, ImplBundleParams, IsaTarget, SpecId,
        SyncRejectionReason,
    };
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_temp_dir(prefix: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "noble-iroh-fs-slot-{prefix}-{}-{nanos}",
            std::process::id()
        ))
    }

    struct SingleBlobStore {
        hash: BundleHash,
        bytes: Vec<u8>,
    }

    impl BlobStorePort for SingleBlobStore {
        fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
            Ok(BundleHash::of_bytes(bytes))
        }
        fn get_blob(&self, hash: &BundleHash, _max_bytes: usize) -> Result<Vec<u8>, CoreError> {
            if *hash == self.hash {
                Ok(self.bytes.clone())
            } else {
                Err(CoreError::Transport("not found".to_string()))
            }
        }
    }

    struct SingleDocIndex {
        entry: DocIndexEntry,
    }

    impl DocIndexPort for SingleDocIndex {
        fn publish_entry(&self, _entry: DocIndexEntry) -> Result<(), CoreError> {
            Ok(())
        }
        fn list_impls_for_abi(
            &self,
            _abi_id: &AbiId,
            _limit: usize,
        ) -> Result<Vec<DocIndexEntry>, CoreError> {
            Ok(vec![self.entry.clone()])
        }
    }

    struct AlwaysAcceptVerifier;

    impl AdmissionVerifierPort for AlwaysAcceptVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
                bundle.abi_id().clone(),
                bundle.artifact_blake3().clone(),
                bundle.bundle_blake3().clone(),
                bundle.claimed_step_bound(),
                bundle.claimed_stack_bytes(),
                "test-checker".to_string(),
            ))
        }
    }

    #[test]
    fn fs_slot_persistence_failure_leaves_current_slot_none_no_split_brain() {
        let out_dir = unique_temp_dir("persist-fail");
        let mut table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        // Remove out_dir so persist_slot_atomically fails on initial install.
        fs::remove_dir_all(&out_dir).expect("remove out_dir");

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-abi"));
        let bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 42,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "test-witness".to_string(),
        })
        .expect("build bundle");
        let wire = bundle.to_wire_bytes().expect("wire bytes");
        let blob_hash = BundleHash::of_bytes(&wire);
        let blobs = SingleBlobStore {
            hash: blob_hash.clone(),
            bytes: wire.clone(),
        };
        let index = SingleDocIndex {
            entry: DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_id.clone(),
                    artifact_blake3: bundle.artifact_blake3().clone(),
                },
                author: AuthorId::parse("peer-test").expect("author"),
                blob_hash,
                claimed_len: wire.len() as u64,
            },
        };
        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());

        let report = engine
            .sync_once(&blobs, &index, &AlwaysAcceptVerifier, &mut table)
            .expect("sync_once completes with rejection");
        assert_eq!(report.installed_or_swapped, 0);
        assert_eq!(report.rejected, 1);
        assert!(matches!(
            report.outcomes.as_slice(),
            [CandidateOutcome::Rejected {
                reason: SyncRejectionReason::SlotPersistenceFailed(_),
                ..
            }]
        ));
        assert!(
            table.current_slot(&abi_id).is_none(),
            "in-memory slot table must remain empty on disk persistence failure (no split-brain)"
        );
        assert!(table.list_slots().is_empty());
        assert!(table.last_io_error().is_some());
    }

    #[cfg(unix)]
    #[test]
    fn fs_slot_rejects_symlink_out_dir_and_ancestor() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("symlink");
        let real_dir = base.join("real");
        let link_dir = base.join("link");
        fs::create_dir_all(&real_dir).expect("create real dir");
        symlink(&real_dir, &link_dir).expect("create symlink");

        let err_direct = AtomicFsSlotTable::new(link_dir.clone())
            .expect_err("direct symlink out_dir must be rejected");
        assert!(
            err_direct.to_string().contains("symlink"),
            "expected symlink error, got: {err_direct}"
        );

        let err_nested = AtomicFsSlotTable::new(link_dir.join("nested_child"))
            .expect_err("symlink ancestor in out_dir must be rejected");
        assert!(
            err_nested.to_string().contains("symlink"),
            "expected symlink error, got: {err_nested}"
        );

        // (a) Deterministic `..` symlink bypass: `/base/nonexistent/../link/child` MUST fail closed!
        let bypass_path = base.join("nonexistent").join("..").join("link").join("child");
        let err_bypass = AtomicFsSlotTable::new(bypass_path)
            .expect_err("parent traversal `..` symlink bypass must be rejected");
        assert!(
            err_bypass.to_string().contains(".."),
            "expected parent traversal rejection, got: {err_bypass}"
        );
        assert!(
            !base.join("nonexistent").exists(),
            "failed constructor must not create nonexistent directory before rejecting `..`"
        );
        assert!(
            !real_dir.join("child").exists(),
            "symlink target must remain untouched"
        );

        let _ = fs::remove_dir_all(&base);
    }

    fn make_verified_slot(abi_id: &AbiId, step_bound: u64, artifact: &[u8]) -> VerifiedImplSlot {
        let bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-spec-2")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-contract-2")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: step_bound,
            claimed_stack_bytes: 128,
            artifact_bytes: artifact.to_vec(),
            witness_payload: "test-witness".to_string(),
        })
        .expect("build bundle");
        let wire = bundle.to_wire_bytes().expect("wire bytes");
        let blob_hash = BundleHash::of_bytes(&wire);
        let blobs = SingleBlobStore {
            hash: blob_hash.clone(),
            bytes: wire.clone(),
        };
        let index = SingleDocIndex {
            entry: DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_id.clone(),
                    artifact_blake3: bundle.artifact_blake3().clone(),
                },
                author: AuthorId::parse("peer-slot-helper").expect("author"),
                blob_hash,
                claimed_len: wire.len() as u64,
            },
        };
        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());
        let mut mem_slots = InMemorySlotTable::new();
        let report = engine
            .sync_once(&blobs, &index, &AlwaysAcceptVerifier, &mut mem_slots)
            .expect("admit slot via WorldStoreSyncEngine");
        assert_eq!(report.installed_or_swapped, 1);
        mem_slots
            .current_slot(abi_id)
            .expect("admitted verified slot")
    }

    #[cfg(unix)]
    #[test]
    fn fs_slot_rejects_preplanted_symlink_at_temp_path() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("tmp-symlink");
        let out_dir = base.join("out");
        let victim = base.join("victim.txt");
        fs::create_dir_all(&base).expect("create base");
        fs::write(&victim, b"UNTOUCHED_VICTIM").expect("write victim");

        let table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"tmp-symlink-abi"));
        let slot = make_verified_slot(&abi_id, 50, b"\x48\x31\xc0\xc3");

        let seq = 900_001u64;
        let pid = std::process::id();
        let abi_hex = abi_id.to_hex();
        let art_hex = slot.artifact_blake3().to_hex();
        let planted_art_tmp = table
            .out_dir()
            .join(format!(".{abi_hex}.{art_hex}.artifact.bin.tmp.{pid}.{seq}"));
        symlink(&victim, &planted_art_tmp).expect("plant symlink at artifact temp path");

        let err = table
            .persist_slot_atomically_with_seq(&slot, seq)
            .expect_err("pre-planted symlink at temp path MUST be rejected fail-closed");
        assert!(
            err.contains("create temp file"),
            "expected temp creation failure, got: {err}"
        );
        assert_eq!(
            fs::read(&victim).expect("read victim"),
            b"UNTOUCHED_VICTIM",
            "victim target of pre-planted symlink must remain untouched"
        );
        assert!(!table.receipt_path(&abi_id).exists());

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn fs_slot_receipt_failure_preserves_previous_active_artifact_and_zero_orphan_tmps() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("split-brain");
        let out_dir = base.join("out");
        let victim = base.join("receipt-victim.txt");
        fs::create_dir_all(&base).expect("create base");
        fs::write(&victim, b"RECEIPT_VICTIM").expect("write victim");

        let mut table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"split-brain-abi"));

        // Install v1 cleanly.
        let v1_bytes = b"\x48\x31\xc0\xc3";
        let v1 = make_verified_slot(&abi_id, 100, v1_bytes);
        let outcome = table.install_or_swap(v1.clone()).expect("install v1");
        assert!(matches!(outcome, SwapOutcome::InstalledInitial { .. }));

        let v1_art_path = table.artifact_path(&abi_id);
        let receipt_path = table.receipt_path(&abi_id);
        assert_eq!(fs::read(&v1_art_path).expect("read v1 artifact"), v1_bytes);
        let v1_receipt_before = fs::read_to_string(&receipt_path).expect("read v1 receipt");

        // Attempt to persist v2 (strictly better rank) while `.slot.json` temp creation fails.
        let v2_bytes = b"\x31\xc0\xc3";
        let v2 = make_verified_slot(&abi_id, 40, v2_bytes);
        let v2_art_path = table.content_addressed_artifact_path(&abi_id, v2.artifact_blake3());
        let seq = 900_002u64;
        let pid = std::process::id();
        let planted_rcpt_tmp = table
            .out_dir()
            .join(format!(".{}.slot.json.tmp.{pid}.{seq}", abi_id.to_hex()));
        symlink(&victim, &planted_rcpt_tmp).expect("block receipt temp path with symlink");

        let err = table
            .persist_slot_atomically_with_seq(&v2, seq)
            .expect_err(".slot.json persistence failure must fail closed");
        assert!(err.contains("create temp file"), "unexpected err: {err}");
        // Remove the test-planted blocker so we can verify ZERO orphan `.tmp` files remain.
        fs::remove_file(&planted_rcpt_tmp).expect("remove test blocker");

        // Previous active v1 artifact & v1 `.slot.json` MUST remain completely untouched!
        assert_eq!(
            table.current_slot(&abi_id).expect("v1 still active").artifact_blake3(),
            v1.artifact_blake3()
        );
        assert_eq!(fs::read(&v1_art_path).expect("v1 artifact intact"), v1_bytes);
        assert_eq!(
            fs::read_to_string(&receipt_path).expect("v1 receipt intact"),
            v1_receipt_before
        );
        assert_eq!(fs::read(&victim).expect("victim untouched"), b"RECEIPT_VICTIM");
        assert!(
            !v2_art_path.exists(),
            "uncommitted content-addressed v2 artifact must be rolled back on receipt failure"
        );

        let orphan_tmps: Vec<_> = fs::read_dir(table.out_dir())
            .expect("read_dir")
            .filter_map(Result::ok)
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(
            orphan_tmps.is_empty(),
            "expected zero orphan .tmp files, found: {orphan_tmps:?}"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn o_nofollow_flag_matches_target_arch_and_blocks_symlink_open_at_kernel() {
        use std::os::unix::fs::symlink;

        #[cfg(all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
            )
        ))]
        assert_eq!(o_nofollow_flag(), 0o400_000);

        #[cfg(all(
            target_os = "linux",
            any(
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
            )
        ))]
        assert_eq!(o_nofollow_flag(), 0o100_000);

        #[cfg(any(
            target_os = "macos",
            target_os = "ios",
            target_os = "freebsd",
            target_os = "dragonfly",
            target_os = "openbsd",
            target_os = "netbsd",
        ))]
        assert_eq!(o_nofollow_flag(), 0x0100);

        // Live OS kernel check: opening an existing symlink with `O_NOFOLLOW_FLAG`
        // (and WITHOUT `create_new`) MUST fail with ELOOP, proving the bitmask is
        // genuinely the active kernel's O_NOFOLLOW flag.
        let base = unique_temp_dir("nofollow-kernel");
        fs::create_dir_all(&base).expect("create base");
        let target = base.join("regular.txt");
        let link = base.join("link.txt");
        fs::write(&target, b"kernel-o-nofollow-probe").expect("write target");
        symlink(&target, &link).expect("create symlink");

        let mut opts = OpenOptions::new();
        opts.read(true).custom_flags(o_nofollow_flag());
        let err = opts
            .open(&link)
            .expect_err("O_NOFOLLOW_FLAG MUST reject opening an existing symlink");
        #[cfg(target_os = "linux")]
        assert_eq!(
            err.raw_os_error(),
            Some(40),
            "expected Linux ELOOP (40) from O_NOFOLLOW_FLAG=0x{:x}, got: {err}",
            o_nofollow_flag()
        );
        #[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd"))]
        assert_eq!(
            err.raw_os_error(),
            Some(62),
            "expected BSD/macOS ELOOP (62) from O_NOFOLLOW_FLAG=0x{:x}, got: {err}",
            o_nofollow_flag()
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn fs_slot_recover_slot_dir_cleans_orphan_tmps_and_detects_torn_slots() {
        let base = unique_temp_dir("recover-dir");
        let out_dir = base.join("out");
        let mut table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");

        let abi_good = AbiId::from_digest(Blake3Hex32::of_bytes(b"recover-abi-good"));
        let abi_torn = AbiId::from_digest(Blake3Hex32::of_bytes(b"recover-abi-torn"));
        let v1_bytes = b"\x48\x31\xc0\xc3";
        let v1 = make_verified_slot(&abi_good, 100, v1_bytes);
        table.install_or_swap(v1.clone()).expect("install good v1");

        // Plant orphan temp files simulating an interrupted write + a torn `.slot.json`.
        let orphan1 = table
            .out_dir()
            .join(format!(".{}.slot.json.tmp.99991.7", abi_good.to_hex()));
        let orphan2 = table.out_dir().join(format!(
            ".{}.{}.artifact.bin.tmp.99991.8",
            abi_good.to_hex(),
            Blake3Hex32::of_bytes(b"partial").to_hex()
        ));
        fs::write(&orphan1, b"{\"schema\":\"noble-iroh-slot-receipt/v1\",\"truncated\":").expect("write orphan1");
        fs::write(&orphan2, b"\xde\xad\xbe").expect("write orphan2");

        let torn_receipt = table.receipt_path(&abi_torn);
        fs::write(&torn_receipt, b"{\"schema\":\"noble-iroh-slot-receipt/v1\",\"status\":")
            .expect("write torn receipt");

        // Fresh table simulating process restart after crash.
        let restarted = AtomicFsSlotTable::new(out_dir.clone()).expect("reopen slot table");
        let report = restarted.recover_slot_dir().expect("recover slot dir");
        assert_eq!(report.orphan_tmps_removed, 2);
        assert!(!orphan1.exists());
        assert!(!orphan2.exists());
        assert_eq!(report.valid_committed_slots.len(), 1);
        assert_eq!(report.valid_committed_slots[0].abi_id, abi_good);
        assert_eq!(
            report.valid_committed_slots[0].artifact_blake3,
            *v1.artifact_blake3()
        );
        assert_eq!(report.valid_committed_slots[0].step_bound, 100);
        assert_eq!(
            fs::read(&report.valid_committed_slots[0].artifact_path).expect("read committed art"),
            v1_bytes
        );
        assert_eq!(report.torn_slot_files, vec![torn_receipt]);

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn fs_slot_recover_slot_dir_propagates_symlink_and_eloop_errors_fail_closed() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("recover-symlink");
        let out_dir = base.join("out");
        let external_victim = base.join("external.json");
        fs::create_dir_all(&base).expect("create base");
        fs::write(&external_victim, b"{}").expect("write external victim");

        let mut table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"recover-symlink-abi"));
        let v1_bytes = b"\x48\x31\xc0\xc3";
        let v1 = make_verified_slot(&abi_id, 100, v1_bytes);
        table.install_or_swap(v1.clone()).expect("install v1");

        // Case 1: Replace `.slot.json` with a symlink — both `validate_committed_slot_file`
        // (ELOOP via O_NOFOLLOW) and `recover_slot_dir` MUST propagate Err fail-closed rather
        // than swallowing into `torn_slot_files`.
        let receipt_path = table.receipt_path(&abi_id);
        fs::remove_file(&receipt_path).expect("remove real receipt");
        symlink(&external_victim, &receipt_path).expect("plant symlinked .slot.json");

        match validate_committed_slot_file(table.out_dir(), &abi_id.to_hex(), &receipt_path) {
            Err(ValidateSlotError::SymlinkAttack(msg)) => {
                assert!(
                    msg.contains("ELOOP"),
                    "expected ELOOP symlink attack diagnostic, got: {msg}"
                );
            }
            Err(ValidateSlotError::Torn) => {
                panic!("ELOOP symlink attack was misclassified as Torn");
            }
            Ok(_) => panic!("symlinked .slot.json must never validate"),
        }

        let err_receipt = table
            .recover_slot_dir()
            .expect_err("recover_slot_dir MUST return Err fail-closed on symlinked .slot.json");
        assert!(
            err_receipt.to_string().contains("symlink"),
            "expected symlink error from recover_slot_dir, got: {err_receipt}"
        );

        // Case 2: Restore valid regular `.slot.json` but replace its `.artifact.bin` with a
        // symlink — both `validate_committed_slot_file` (ELOOP) and `recover_slot_dir` MUST
        // fail closed with Err!
        fs::remove_file(&receipt_path).expect("remove symlinked receipt");
        let v2_bytes = b"\x31\xc0\xc3";
        let v2 = make_verified_slot(&abi_id, 50, v2_bytes);
        table.install_or_swap(v2.clone()).expect("install v2");
        let art_path = table.content_addressed_artifact_path(&abi_id, v2.artifact_blake3());
        fs::remove_file(&art_path).expect("remove real artifact");
        symlink(&external_victim, &art_path).expect("plant symlinked .artifact.bin");

        match validate_committed_slot_file(table.out_dir(), &abi_id.to_hex(), &receipt_path) {
            Err(ValidateSlotError::SymlinkAttack(msg)) => {
                assert!(
                    msg.contains("ELOOP"),
                    "expected ELOOP symlink attack on artifact, got: {msg}"
                );
            }
            Err(ValidateSlotError::Torn) => {
                panic!("artifact ELOOP symlink attack was misclassified as Torn");
            }
            Ok(_) => panic!("symlinked .artifact.bin must never validate"),
        }

        let err_art = table
            .recover_slot_dir()
            .expect_err("recover_slot_dir MUST return Err fail-closed on symlinked .artifact.bin");
        assert!(
            err_art.to_string().contains("symlink"),
            "expected symlink error from recover_slot_dir on artifact, got: {err_art}"
        );

        let _ = fs::remove_dir_all(&base);
    }
}
