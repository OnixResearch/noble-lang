#![forbid(unsafe_code)]
//! Offline Local Persistent Store (`noble-store-core::local_disk`).
//!
//! Zero `iroh`, zero `tokio`, zero networking dependencies.
//! Provides crash-safe `O_NOFOLLOW` + `create_new(true)` local persistence for:
//! - `<root>/blobs/` (`DiskBlobStore`)
//! - `<root>/contract/` (live `ContractEntry` records + `DocKey::Contract` index records)
//! - `<root>/impl/` (live `ImplCandidateRef` discovery records + `DocKey::Impl` index records)
//! - `<root>/docs/` (general `DocKey::Spec` index records)
//! - `<root>/slots/` (`AtomicFsSlotTable`)
//! - Pinned-slot garbage collection (`gc_unreferenced_blobs`)
//! - Text-hash candidate discovery followed by exact semantic matching (`LocalOfflineStore`).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs::{self, OpenOptions};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use serde::{Deserialize, Serialize};

use crate::core::{
    check_core_bundle_max_bytes, reject_duplicate_json_keys, validate_and_bind_linked_layout,
    AbiId, AuthorId, Blake3Hex32, BlobStorePort, BundleHash, ContractEntry, ContractId, CoreError,
    DocIndexEntry, DocIndexPort, DocKey, ImplBundle, ImplCandidateRef, LinkedLayoutSpec,
    ProofContextId, SemanticMatchQuery, SpecId, SwImportIdHex, TextHash, VerifiedImplSlot,
    MAX_BUNDLE_BYTES, MAX_CONTRACT_ENTRY_BYTES,
};
use crate::fs_slot::{
    atomic_write_via_nofollow_temp, is_noble_temp_filename, is_pid_alive, next_atomic_write_seq,
    parse_tmp_pid, persist_verified_slot_to_dir, read_regular_file_nofollow,
    read_regular_file_nofollow_if_present, reject_if_symlink, reject_symlink_in_path,
    resolve_out_dir_path, scan_committed_slots_readonly_in_dir, verify_existing_dir_no_symlinks,
    AtomicFsSlotTable, CommittedSlotRecord, ReadRegularFileError,
};
use crate::merkle_world::WorldRootSnapshot;
use crate::storage_port::{
    check_bundle_max_bytes, verify_blob_digest, verify_frozen_contract_unchanged,
    verify_slot_commit_digest_check, ContractStoreEntry, InMemorySlotStorage, SlotStoragePort,
    StoreError,
};

/// Hard capacity cap on persisted blobs in `DiskBlobStore`.
pub const MAX_DISK_BLOBS: usize = 4096;
/// Hard capacity cap on persisted doc index entries in `DiskDocIndex`.
pub const MAX_DISK_DOC_ENTRIES: usize = 4096;
/// Hard cap on a single `.doc.json` record file size (8 KiB).
pub const MAX_DOC_RECORD_BYTES: usize = 8 * 1024;
/// Hard cap on persisted `contract/` entries scanned.
pub const MAX_DISK_CONTRACTS: usize = 4096;
/// Hard cap on persisted `impl/` candidate discovery records scanned.
pub const MAX_DISK_IMPL_CANDIDATES: usize = 4096;
/// Hard cap on active slots tracked by `LocalOfflineStore` via `SlotStoragePort`.
pub const MAX_DISK_SLOTS: usize = 4096;
/// Hard bound on UCM branch snapshot ancestry depth walked during unified GC root collection.
pub const MAX_UCM_GC_HISTORY_DEPTH: usize = 4096;
/// Hard bound on UCM branch `.head` files enumerated during unified GC root collection.
pub const MAX_UCM_GC_BRANCHES: usize = 256;
/// Fail-closed error code returned when a UCM GC history retention limit is outside
/// `1..=MAX_UCM_GC_HISTORY_DEPTH`.
pub const E_GC_INVALID_HISTORY_LIMIT: &str = "E_GC_INVALID_HISTORY_LIMIT";

/// Execution mode for unified store garbage collection (`gc_store_with_policy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GcExecutionMode {
    /// Acquire exclusive unified GC locks and sweep unreferenced blobs & stale `.tmp.*` files.
    Execute,
    /// Strictly read-only dry-run: acquires zero locks, creates zero lockfiles on disk
    /// (works cleanly on `chmod 0555` read-only stores), and computes the exact predicted
    /// [`GcReport`].
    DryRun,
}

/// Bounded UCM branch snapshot ancestry retention policy for unified store GC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UcmGcHistoryPolicy {
    /// Retain up to `MAX_UCM_GC_HISTORY_DEPTH` (4096) ancestors per branch (fail closed if deeper).
    FullBounded,
    /// Retain only the latest `keep_last` (`1..=MAX_UCM_GC_HISTORY_DEPTH`) snapshots per branch
    /// without mutating `.head` files or rewriting snapshot hashes; older superseded ancestors
    /// become reclaimable by GC cleanly (reusing shallow-history boundary semantics).
    KeepLast(usize),
}

impl UcmGcHistoryPolicy {
    /// Validate this retention policy, returning `(max_snapshots_per_branch, fail_on_exceeded)`.
    pub fn validated_limit(self) -> Result<(usize, bool), CoreError> {
        match self {
            Self::FullBounded => Ok((MAX_UCM_GC_HISTORY_DEPTH, true)),
            Self::KeepLast(k) => {
                if k == 0 || k > MAX_UCM_GC_HISTORY_DEPTH {
                    return Err(CoreError::Transport(format!(
                        "{E_GC_INVALID_HISTORY_LIMIT}: keep_last {k} outside 1..={MAX_UCM_GC_HISTORY_DEPTH}"
                    )));
                }
                Ok((k, false))
            }
        }
    }
}

const DISK_DOC_KEY_DOMAIN: &[u8] = b"noble-disk-doc/v1\0";
const IMPL_CANDIDATE_KEY_DOMAIN: &[u8] = b"noble-impl-candidate/v1\0";
const GC_LOCK_FILENAME: &str = ".gc.lock";
const UCM_BRANCHES_DIR_LOCK_FILENAME: &str = ".ucm-branches.lock";
const UNPARSED_TMP_GRACE_PERIOD: Duration = Duration::from_secs(60);
const FLOCK_WRITER_MAX_RETRIES: usize = 80;
const FLOCK_WRITER_RETRY_DELAY: Duration = Duration::from_millis(10);
const FLOCK_GC_MAX_RETRIES: usize = 100;
const FLOCK_GC_RETRY_DELAY: Duration = Duration::from_millis(20);
const DISK_DOC_SCHEMA: &str = "noble-disk-doc-record/v1";
const IMPL_CANDIDATE_SCHEMA: &str = "noble-impl-candidate-record/v1";

pub fn map_read_err(path: &Path, err: ReadRegularFileError) -> CoreError {
    match err {
        ReadRegularFileError::SymlinkAttack(msg) => CoreError::Transport(msg),
        ReadRegularFileError::Other => {
            CoreError::Transport(format!("failed reading regular file `{}`", path.display()))
        }
    }
}

fn require_regular_non_symlink_dest(
    meta: &fs::Metadata,
    dest: &Path,
    label: &str,
) -> Result<(), CoreError> {
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(CoreError::Transport(format!(
            "{label} destination `{}` must be a non-symlink regular file",
            dest.display()
        )));
    }
    Ok(())
}

fn collect_sorted_dir_files(
    dir: &Path,
    suffix: &str,
    max_files: usize,
    dir_label: &str,
) -> Result<Vec<(String, PathBuf)>, CoreError> {
    verify_existing_dir_no_symlinks(dir)?;
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    let read_dir = fs::read_dir(dir)
        .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| {
            CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display()))
        })?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        let meta = match fs::symlink_metadata(&path) {
            Ok(meta) => meta,
            Err(e) if is_noble_temp_filename(&name) && e.kind() == std::io::ErrorKind::NotFound => {
                continue;
            }
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "lstat `{}`: {e}",
                    path.display()
                )));
            }
        };
        reject_if_symlink(&meta, &path, &format!("found in {dir_label}"))?;
        if !name.starts_with('.') && name.ends_with(suffix) && meta.is_file() {
            if files.len() >= max_files {
                return Err(CoreError::Transport(format!(
                    "{dir_label} exceeds maximum entry cap ({max_files})"
                )));
            }
            files.push((name, path));
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

pub fn reject_symlink_dest(path: &Path) -> Result<(), CoreError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(CoreError::Transport(format!(
            "destination `{}` is a symlink (rejected fail-closed)",
            path.display()
        ))),
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(CoreError::Transport(format!(
            "stat destination `{}`: {e}",
            path.display()
        ))),
    }
}

pub fn ensure_hardened_dir(dir: &Path) -> Result<PathBuf, CoreError> {
    let resolved = resolve_out_dir_path(dir)?;
    reject_symlink_in_path(&resolved, true)?;
    fs::create_dir_all(&resolved)
        .map_err(|e| CoreError::Transport(format!("create dir `{}`: {e}", resolved.display())))?;
    verify_existing_dir_no_symlinks(&resolved)?;
    Ok(resolved)
}

/// Atomically write `bytes` to `path` via `create_new(true)` + `O_NOFOLLOW` temp file
/// after verifying parent directory traversal & symlink invariants fail-closed.
pub fn write_file_atomic_nofollow(path: &Path, bytes: &[u8]) -> Result<(), CoreError> {
    let resolved = resolve_out_dir_path(path)?;
    reject_symlink_in_path(&resolved, true)?;
    let parent = resolved.parent().ok_or_else(|| {
        CoreError::Transport(format!(
            "target path `{}` has no parent directory",
            resolved.display()
        ))
    })?;
    let file_name = resolved
        .file_name()
        .ok_or_else(|| {
            CoreError::Transport(format!(
                "target path `{}` has no file name",
                resolved.display()
            ))
        })?
        .to_str()
        .ok_or_else(|| {
            CoreError::Transport(format!(
                "target path `{}` has non-UTF-8 file name (rejected fail-closed)",
                resolved.display()
            ))
        })?;
    let verified_parent = ensure_hardened_dir(parent)?;
    let dest = verified_parent.join(file_name);
    reject_symlink_dest(&dest)?;
    let seq = next_atomic_write_seq();
    let tmp_path = verified_parent.join(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
    atomic_write_via_nofollow_temp(&tmp_path, &dest, bytes).map_err(CoreError::Transport)
}

/// Validated, symlink-free on-disk directory layout for an offline local store (and shared by
/// network daemons).
///
/// Layout:
/// - `<root>/blobs/`
/// - `<root>/contract/` (live `ContractEntry` files & `DocKey::Contract` index records)
/// - `<root>/impl/` (live `ImplCandidateRef` records & `DocKey::Impl` index records)
/// - `<root>/docs/` (general `DocKey::Spec` index records)
/// - `<root>/slots/` (atomic slot commits)
/// - `<root>/peers.json` (optional network peer book path; unused offline)
/// - `<root>/node.key` (optional network identity key path; unused offline)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataDirLayout {
    root_dir: PathBuf,
    blobs_dir: PathBuf,
    contract_dir: PathBuf,
    impl_dir: PathBuf,
    docs_dir: PathBuf,
    slots_dir: PathBuf,
    peers_path: PathBuf,
    node_key_path: PathBuf,
}

impl DataDirLayout {
    pub fn open(root: PathBuf) -> Result<Self, CoreError> {
        let root_dir = ensure_hardened_dir(&root)?;
        let blobs_dir = ensure_hardened_dir(&root_dir.join("blobs"))?;
        let contract_dir = ensure_hardened_dir(&root_dir.join("contract"))?;
        let impl_dir = ensure_hardened_dir(&root_dir.join("impl"))?;
        let docs_dir = ensure_hardened_dir(&root_dir.join("docs"))?;
        let slots_dir = ensure_hardened_dir(&root_dir.join("slots"))?;
        let peers_path = root_dir.join("peers.json");
        let node_key_path = root_dir.join("node.key");
        reject_symlink_dest(&peers_path)?;
        reject_symlink_dest(&node_key_path)?;
        Ok(Self {
            root_dir,
            blobs_dir,
            contract_dir,
            impl_dir,
            docs_dir,
            slots_dir,
            peers_path,
            node_key_path,
        })
    }

    /// Open an already-initialized local store directory strictly read-only without creating any
    /// directories on disk, rejecting missing paths or symlinks fail-closed.
    pub fn open_existing(root: PathBuf) -> Result<Self, CoreError> {
        let root_dir = resolve_out_dir_path(&root)?;
        verify_existing_dir_no_symlinks(&root_dir)?;
        let blobs_dir = root_dir.join("blobs");
        let contract_dir = root_dir.join("contract");
        let impl_dir = root_dir.join("impl");
        let docs_dir = root_dir.join("docs");
        let slots_dir = root_dir.join("slots");
        for sub in [&blobs_dir, &contract_dir, &impl_dir, &docs_dir, &slots_dir] {
            verify_existing_dir_no_symlinks(sub)?;
        }
        let peers_path = root_dir.join("peers.json");
        let node_key_path = root_dir.join("node.key");
        reject_symlink_dest(&peers_path)?;
        reject_symlink_dest(&node_key_path)?;
        Ok(Self {
            root_dir,
            blobs_dir,
            contract_dir,
            impl_dir,
            docs_dir,
            slots_dir,
            peers_path,
            node_key_path,
        })
    }

    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }

    pub fn blobs_dir(&self) -> &Path {
        &self.blobs_dir
    }

    pub fn contract_dir(&self) -> &Path {
        &self.contract_dir
    }

    pub fn impl_dir(&self) -> &Path {
        &self.impl_dir
    }

    pub fn docs_dir(&self) -> &Path {
        &self.docs_dir
    }

    pub fn slots_dir(&self) -> &Path {
        &self.slots_dir
    }

    pub fn peers_path(&self) -> &Path {
        &self.peers_path
    }

    pub fn node_key_path(&self) -> &Path {
        &self.node_key_path
    }
}

// ---------------------------------------------------------------------------
// DiskBlobStore (implements BlobStorePort)
// ---------------------------------------------------------------------------

/// Crash-safe, content-addressed on-disk blob store under `<data_dir>/blobs/`.
#[derive(Debug, Clone)]
pub struct DiskBlobStore {
    blobs_dir: PathBuf,
}

impl DiskBlobStore {
    pub fn open(blobs_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = ensure_hardened_dir(&blobs_dir)?;
        Ok(Self {
            blobs_dir: resolved,
        })
    }

    /// Open an already-initialized blobs directory without creating directories on disk.
    pub fn open_existing(blobs_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(&blobs_dir)?;
        verify_existing_dir_no_symlinks(&resolved)?;
        Ok(Self {
            blobs_dir: resolved,
        })
    }

    pub fn blobs_dir(&self) -> &Path {
        &self.blobs_dir
    }

    pub fn blob_path(&self, hash: &BundleHash) -> PathBuf {
        self.blobs_dir.join(format!("{}.blob", hash.to_hex()))
    }

    pub fn contains_blob(&self, hash: &BundleHash) -> Result<bool, CoreError> {
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let path = self.blob_path(hash);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                reject_if_symlink(&meta, &path, "at blob path")?;
                Ok(meta.is_file())
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(CoreError::Transport(format!(
                "stat blob `{}`: {e}",
                path.display()
            ))),
        }
    }

    /// Return all persisted blob hashes sorted canonically (bounded by `MAX_DISK_BLOBS`).
    pub fn list_blob_hashes(&self) -> Result<Vec<BundleHash>, CoreError> {
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let mut hashes = Vec::new();
        let read_dir = fs::read_dir(&self.blobs_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.blobs_dir.display()))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!(
                    "read_dir entry in `{}`: {e}",
                    self.blobs_dir.display()
                ))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| CoreError::Transport(format!("lstat `{}`: {e}", path.display())))?;
            reject_if_symlink(&meta, &path, "found in blobs dir")?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.starts_with('.') {
                continue;
            }
            if let Some(hex_str) = name.strip_suffix(".blob") {
                if hashes.len() >= MAX_DISK_BLOBS {
                    return Err(CoreError::Transport(format!(
                        "disk blob store exceeds MAX_DISK_BLOBS ({MAX_DISK_BLOBS})"
                    )));
                }
                let hash = BundleHash::parse_hex(hex_str)?;
                hashes.push(hash);
            }
        }
        hashes.sort();
        Ok(hashes)
    }

    /// Read and digest-verify a persisted blob if present on disk.
    ///
    /// Uses a single `O_NOFOLLOW | O_NONBLOCK` open (`read_regular_file_nofollow_if_present`)
    /// so missing blobs return `Ok(None)` without any pre-stat TOCTOU race or locale-dependent
    /// error-message string matching.
    pub fn get_blob_if_present(
        &self,
        hash: &BundleHash,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, CoreError> {
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let path = self.blob_path(hash);
        read_verified_blob_at(&path, hash, max_bytes)
    }

    fn gc_lock_dir(&self) -> Result<PathBuf, CoreError> {
        if self.blobs_dir.file_name() == Some(OsStr::new("blobs")) {
            if let Some(parent) = self.blobs_dir.parent().filter(|p| !p.as_os_str().is_empty()) {
                verify_existing_dir_no_symlinks(parent)?;
                return Ok(parent.to_path_buf());
            }
        }
        Ok(self.blobs_dir.clone())
    }

    fn count_blobs(&self) -> Result<usize, CoreError> {
        let mut count = 0usize;
        let read_dir = fs::read_dir(&self.blobs_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.blobs_dir.display()))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!(
                    "read_dir entry in `{}`: {e}",
                    self.blobs_dir.display()
                ))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".blob") {
                count = count.saturating_add(1);
            }
        }
        Ok(count)
    }
}

impl BlobStorePort for DiskBlobStore {
    fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
        check_core_bundle_max_bytes(bytes.len())?;
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let lock_dir = self.gc_lock_dir()?;
        let _gc_barrier = StoreWriteBarrier::acquire_existing(&lock_dir)?;
        let hash = BundleHash::of_bytes(bytes);
        let dest = self.blob_path(&hash);
        reject_symlink_dest(&dest)?;

        match fs::symlink_metadata(&dest) {
            Ok(meta) => {
                require_regular_non_symlink_dest(&meta, &dest, "blob")?;
                let existing = read_regular_file_nofollow(&dest, MAX_BUNDLE_BYTES)
                    .map_err(|e| map_read_err(&dest, e))?;
                if BundleHash::of_bytes(&existing) == hash {
                    return Ok(hash);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let existing_count = self.count_blobs()?;
                if existing_count >= MAX_DISK_BLOBS {
                    return Err(CoreError::Transport(format!(
                        "disk blob store at capacity MAX_DISK_BLOBS ({MAX_DISK_BLOBS})"
                    )));
                }
            }
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat blob destination `{}`: {e}",
                    dest.display()
                )));
            }
        }

        let seq = next_atomic_write_seq();
        let tmp_path = self.blobs_dir.join(format!(
            ".{}.blob.tmp.{}.{seq}",
            hash.to_hex(),
            std::process::id()
        ));
        atomic_write_via_nofollow_temp(&tmp_path, &dest, bytes).map_err(CoreError::Transport)?;
        Ok(hash)
    }

    fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError> {
        self.get_blob_if_present(hash, max_bytes)?.ok_or_else(|| {
            CoreError::Transport(format!(
                "failed reading regular file `{}`",
                self.blob_path(hash).display()
            ))
        })
    }
}

// ---------------------------------------------------------------------------
// DiskDocIndex (implements DocIndexPort with live `contract/` and `impl/` dirs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DiskDocRecordWire {
    schema: String,
    key: String,
    author: String,
    blob_hash_hex: String,
    claimed_len: u64,
}

fn compute_doc_record_id(entry: &DocIndexEntry) -> String {
    let mut h = blake3::Hasher::new();
    h.update(DISK_DOC_KEY_DOMAIN);
    let key_s = entry.key.to_key_string();
    h.update(&(key_s.len() as u64).to_le_bytes());
    h.update(key_s.as_bytes());
    h.update(&[0u8]);
    let author_s = entry.author.as_str();
    h.update(&(author_s.len() as u64).to_le_bytes());
    h.update(author_s.as_bytes());
    h.update(&[0u8]);
    h.update(entry.blob_hash.as_digest().as_bytes());
    h.finalize().to_hex().to_string()
}

/// Crash-safe persistent doc index partitioning `contract/` and `impl/` entries alongside `docs/`.
#[derive(Debug, Clone)]
pub struct DiskDocIndex {
    docs_dir: PathBuf,
    contract_dir: PathBuf,
    impl_dir: PathBuf,
    gc_lock_root: Option<PathBuf>,
}

impl DiskDocIndex {
    /// Open using a single root `docs_dir` (creating `contract/` and `impl/` siblings if opened
    /// via `open_from_layout`, or subdirectories under `docs_dir` when opened standalone).
    pub fn open(docs_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = ensure_hardened_dir(&docs_dir)?;
        let contract_dir = ensure_hardened_dir(&resolved.join("contract"))?;
        let impl_dir = ensure_hardened_dir(&resolved.join("impl"))?;
        let gc_lock_root = if resolved.file_name() == Some(OsStr::new("docs")) {
            resolved
                .parent()
                .filter(|p| {
                    !p.as_os_str().is_empty()
                        && fs::symlink_metadata(p.join("blobs"))
                            .is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir())
                })
                .map(Path::to_path_buf)
        } else {
            None
        };
        Ok(Self {
            docs_dir: resolved,
            contract_dir,
            impl_dir,
            gc_lock_root,
        })
    }

    /// Open directly against a [`DataDirLayout`] so `contract/` and `impl/` live at
    /// `<root>/contract/` and `<root>/impl/`.
    pub fn open_from_layout(layout: &DataDirLayout) -> Result<Self, CoreError> {
        let docs_dir = ensure_hardened_dir(layout.docs_dir())?;
        let contract_dir = ensure_hardened_dir(layout.contract_dir())?;
        let impl_dir = ensure_hardened_dir(layout.impl_dir())?;
        Ok(Self {
            docs_dir,
            contract_dir,
            impl_dir,
            gc_lock_root: Some(layout.root_dir().to_path_buf()),
        })
    }

    /// Open directly against an already-initialized [`DataDirLayout`] without creating directories.
    pub fn open_existing_from_layout(layout: &DataDirLayout) -> Result<Self, CoreError> {
        let docs_dir = resolve_out_dir_path(layout.docs_dir())?;
        let contract_dir = resolve_out_dir_path(layout.contract_dir())?;
        let impl_dir = resolve_out_dir_path(layout.impl_dir())?;
        for dir in [&docs_dir, &contract_dir, &impl_dir] {
            verify_existing_dir_no_symlinks(dir)?;
        }
        Ok(Self {
            docs_dir,
            contract_dir,
            impl_dir,
            gc_lock_root: Some(layout.root_dir().to_path_buf()),
        })
    }

    pub fn docs_dir(&self) -> &Path {
        &self.docs_dir
    }

    pub fn contract_dir(&self) -> &Path {
        &self.contract_dir
    }

    pub fn impl_dir(&self) -> &Path {
        &self.impl_dir
    }

    fn target_dir_for_key(&self, key: &DocKey) -> &Path {
        match key {
            DocKey::Contract {
                spec_id: _,
                contract_id: _,
            } => &self.contract_dir,
            DocKey::Impl {
                abi_id: _,
                artifact_blake3: _,
            } => &self.impl_dir,
            DocKey::Spec { spec_id: _ } => &self.docs_dir,
        }
    }

    fn read_doc_files_in_dir(dir: &Path, out: &mut Vec<DocIndexEntry>) -> Result<(), CoreError> {
        let remaining = MAX_DISK_DOC_ENTRIES.saturating_sub(out.len());
        let files = collect_sorted_dir_files(dir, ".doc.json", remaining, "docs dir")?;

        for (_, path) in files {
            let raw = read_regular_file_nofollow(&path, MAX_DOC_RECORD_BYTES)
                .map_err(|e| map_read_err(&path, e))?;
            reject_duplicate_json_keys(&raw)?;
            let wire: DiskDocRecordWire = serde_json::from_slice(&raw)
                .map_err(|e| CoreError::MalformedJson(format!("disk doc record: {e}")))?;
            let DiskDocRecordWire {
                schema,
                key,
                author,
                blob_hash_hex,
                claimed_len,
            } = wire;
            if schema != DISK_DOC_SCHEMA {
                return Err(CoreError::MalformedJson(format!(
                    "unexpected disk doc record schema `{schema}`"
                )));
            }
            if out.len() < MAX_DISK_DOC_ENTRIES {
                out.push(DocIndexEntry {
                    key: DocKey::parse(&key)?,
                    author: AuthorId::parse(&author)?,
                    blob_hash: BundleHash::parse_hex(&blob_hash_hex)?,
                    claimed_len,
                });
            }
        }
        Ok(())
    }

    /// Return all persisted `DocIndexEntry` records across `contract/`, `impl/`, and `docs/`.
    pub fn list_all_entries(&self) -> Result<Vec<DocIndexEntry>, CoreError> {
        let mut out = Vec::new();
        Self::read_doc_files_in_dir(&self.contract_dir, &mut out)?;
        Self::read_doc_files_in_dir(&self.impl_dir, &mut out)?;
        Self::read_doc_files_in_dir(&self.docs_dir, &mut out)?;
        Ok(out)
    }

    fn count_docs_in_dir(dir: &Path) -> Result<usize, CoreError> {
        let mut count = 0usize;
        let read_dir = fs::read_dir(dir)
            .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display()))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".doc.json") {
                count = count.saturating_add(1);
            }
        }
        Ok(count)
    }

    fn count_total_docs(&self) -> Result<usize, CoreError> {
        let c1 = Self::count_docs_in_dir(&self.contract_dir)?;
        let c2 = Self::count_docs_in_dir(&self.impl_dir)?;
        let c3 = Self::count_docs_in_dir(&self.docs_dir)?;
        Ok(c1.saturating_add(c2).saturating_add(c3))
    }
}

impl DocIndexPort for DiskDocIndex {
    fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError> {
        let _gc_barrier = match &self.gc_lock_root {
            Some(root) => Some(StoreWriteBarrier::acquire_existing(root)?),
            None => None,
        };
        let target_dir = self.target_dir_for_key(&entry.key);
        verify_existing_dir_no_symlinks(target_dir)?;
        let record_id = compute_doc_record_id(&entry);
        let dest = target_dir.join(format!("{record_id}.doc.json"));
        reject_symlink_dest(&dest)?;

        match fs::symlink_metadata(&dest) {
            Ok(meta) => {
                require_regular_non_symlink_dest(&meta, &dest, "doc")?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let existing = self.count_total_docs()?;
                if existing >= MAX_DISK_DOC_ENTRIES {
                    return Err(CoreError::Transport(format!(
                        "disk doc index at capacity MAX_DISK_DOC_ENTRIES ({MAX_DISK_DOC_ENTRIES})"
                    )));
                }
            }
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat doc destination `{}`: {e}",
                    dest.display()
                )));
            }
        }

        let wire = DiskDocRecordWire {
            schema: DISK_DOC_SCHEMA.to_string(),
            key: entry.key.to_key_string(),
            author: entry.author.as_str().to_string(),
            blob_hash_hex: entry.blob_hash.to_hex(),
            claimed_len: entry.claimed_len,
        };
        let bytes = serde_json::to_vec(&wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize disk doc record: {e}")))?;
        if bytes.len() > MAX_DOC_RECORD_BYTES {
            return Err(CoreError::Transport(format!(
                "doc record size {} exceeds MAX_DOC_RECORD_BYTES ({MAX_DOC_RECORD_BYTES})",
                bytes.len()
            )));
        }

        let seq = next_atomic_write_seq();
        let tmp_path = target_dir.join(format!(
            ".{record_id}.doc.json.tmp.{}.{seq}",
            std::process::id()
        ));
        atomic_write_via_nofollow_temp(&tmp_path, &dest, &bytes).map_err(CoreError::Transport)?;
        Ok(())
    }

    fn list_impls_for_abi(
        &self,
        abi_id: &AbiId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        // Also scan legacy flat `docs_dir` for backward compatibility if any records sit there.
        Self::filter_doc_entries(
            &[&self.impl_dir, &self.docs_dir],
            max_entries,
            |key| match key {
                DocKey::Impl {
                    abi_id: a,
                    artifact_blake3: _,
                } => a == abi_id,
                DocKey::Spec { spec_id: _ }
                | DocKey::Contract {
                    spec_id: _,
                    contract_id: _,
                } => false,
            },
        )
    }

    fn list_contracts_for_spec(
        &self,
        spec_id: &SpecId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        Self::filter_doc_entries(&[&self.contract_dir], max_entries, |key| match key {
            DocKey::Contract {
                spec_id: s,
                contract_id: _,
            } => s == spec_id,
            DocKey::Spec { spec_id: _ }
            | DocKey::Impl {
                abi_id: _,
                artifact_blake3: _,
            } => false,
        })
    }
}

impl DiskDocIndex {
    fn filter_doc_entries(
        dirs: &[&Path],
        max_entries: usize,
        predicate: impl Fn(&DocKey) -> bool,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        let mut all = Vec::new();
        for dir in dirs {
            Self::read_doc_files_in_dir(dir, &mut all)?;
        }
        let cap = max_entries.min(MAX_DISK_DOC_ENTRIES);
        let mut matched = Vec::new();
        for entry in all {
            if matched.len() >= cap {
                break;
            }
            if predicate(&entry.key) {
                matched.push(entry);
            }
        }
        Ok(matched)
    }
}

// ---------------------------------------------------------------------------
// Live Offline Store: `contract/` + `impl/` Candidate Discovery + Exact Semantic Match
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ImplCandidateRecordWire {
    schema: String,
    text_hash: String,
    sw_import_id: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    proof_context_id: String,
    bundle_hash: String,
}

fn compute_impl_candidate_id(cand: &ImplCandidateRef) -> String {
    let ImplCandidateRef {
        text_hash,
        sw_import_id,
        spec_id,
        contract_id,
        abi_id,
        proof_context_id,
        bundle_hash,
    } = cand;
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CANDIDATE_KEY_DOMAIN);
    h.update(text_hash.as_digest().as_bytes());
    h.update(sw_import_id.as_digest().as_bytes());
    h.update(spec_id.as_digest().as_bytes());
    h.update(contract_id.as_digest().as_bytes());
    h.update(abi_id.as_digest().as_bytes());
    h.update(proof_context_id.as_digest().as_bytes());
    h.update(bundle_hash.as_digest().as_bytes());
    h.finalize().to_hex().to_string()
}

/// Complete 100% offline local store combining `DataDirLayout`, `DiskBlobStore`, `DiskDocIndex`,
/// live `contract/` entries, and `impl/` text-hash discovery + exact semantic matching.
#[derive(Debug, Clone)]
pub struct LocalOfflineStore {
    layout: DataDirLayout,
    slot_layout: LinkedLayoutSpec,
    blobs: DiskBlobStore,
    docs: DiskDocIndex,
    active_slots: BTreeMap<AbiId, VerifiedImplSlot>,
}

impl LocalOfflineStore {
    pub fn open(root: PathBuf) -> Result<Self, CoreError> {
        Self::open_with_slot_layout(root, LinkedLayoutSpec::default_for_offline_slot())
    }

    /// Open an already-initialized local offline store strictly read-only without creating any
    /// directories on disk.
    pub fn open_existing(root: PathBuf) -> Result<Self, CoreError> {
        let layout = DataDirLayout::open_existing(root)?;
        let blobs = DiskBlobStore::open_existing(layout.blobs_dir().to_path_buf())?;
        let docs = DiskDocIndex::open_existing_from_layout(&layout)?;
        Ok(Self {
            layout,
            slot_layout: LinkedLayoutSpec::default_for_offline_slot(),
            blobs,
            docs,
            active_slots: BTreeMap::new(),
        })
    }

    /// Open a local offline store with an explicit [`LinkedLayoutSpec`] enforced whenever
    /// [`SlotStoragePort::commit_slot_atomic`] validates and persists `<abi_id>.slot.json`.
    pub fn open_with_slot_layout(
        root: PathBuf,
        slot_layout: LinkedLayoutSpec,
    ) -> Result<Self, CoreError> {
        let layout = DataDirLayout::open(root)?;
        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf())?;
        let docs = DiskDocIndex::open_from_layout(&layout)?;
        Ok(Self {
            layout,
            slot_layout,
            blobs,
            docs,
            active_slots: BTreeMap::new(),
        })
    }

    pub fn layout(&self) -> &DataDirLayout {
        &self.layout
    }

    pub fn slot_layout(&self) -> &LinkedLayoutSpec {
        &self.slot_layout
    }

    pub fn set_slot_layout(&mut self, slot_layout: LinkedLayoutSpec) {
        self.slot_layout = slot_layout;
    }

    pub fn blobs(&self) -> &DiskBlobStore {
        &self.blobs
    }

    pub fn docs(&self) -> &DiskDocIndex {
        &self.docs
    }

    /// Write a live `ContractEntry` into `<root>/contract/` AND index it via `DocIndexPort`.
    pub fn write_contract(
        &self,
        author: AuthorId,
        entry: &ContractEntry,
    ) -> Result<BundleHash, CoreError> {
        let _gc_barrier = StoreWriteBarrier::acquire_existing(self.layout.root_dir())?;
        verify_existing_dir_no_symlinks(self.layout.contract_dir())?;
        let wire = entry.to_wire_bytes()?;
        let blob_hash = self.blobs.put_blob(&wire)?;
        let contract_filename = format!(
            "{}.{}.contract.json",
            entry.spec_id().to_hex(),
            entry.contract_id().to_hex()
        );
        let dest = self.layout.contract_dir().join(&contract_filename);
        reject_symlink_dest(&dest)?;
        let seq = next_atomic_write_seq();
        let tmp = self.layout.contract_dir().join(format!(
            ".{contract_filename}.tmp.{}.{seq}",
            std::process::id()
        ));
        atomic_write_via_nofollow_temp(&tmp, &dest, &wire).map_err(CoreError::Transport)?;
        self.docs.publish_entry(DocIndexEntry {
            key: entry.doc_key(),
            author,
            blob_hash: blob_hash.clone(),
            claimed_len: wire.len() as u64,
        })?;
        Ok(blob_hash)
    }

    /// Read a live `ContractEntry` from `<root>/contract/` and verify its canonical BLAKE3 digest.
    pub fn read_contract(
        &self,
        spec_id: &SpecId,
        contract_id: &ContractId,
    ) -> Result<Option<ContractEntry>, CoreError> {
        verify_existing_dir_no_symlinks(self.layout.contract_dir())?;
        let contract_filename = format!(
            "{}.{}.contract.json",
            spec_id.to_hex(),
            contract_id.to_hex()
        );
        let path = self.layout.contract_dir().join(&contract_filename);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "contract file `{}` must be a regular non-symlink file",
                        path.display()
                    )));
                }
                let raw = read_regular_file_nofollow(&path, MAX_CONTRACT_ENTRY_BYTES)
                    .map_err(|e| map_read_err(&path, e))?;
                let parsed = ContractEntry::from_wire_bytes(&raw)?;
                if parsed.spec_id() != spec_id || parsed.contract_id() != contract_id {
                    return Err(CoreError::MalformedJson(
                        "contract file spec_id/contract_id disagrees with filename".to_string(),
                    ));
                }
                Ok(Some(parsed))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(CoreError::Transport(format!(
                "stat contract file `{}`: {e}",
                path.display()
            ))),
        }
    }

    /// List all persisted live `ContractEntry` records in `<root>/contract/`.
    pub fn list_contracts(&self) -> Result<Vec<ContractEntry>, CoreError> {
        let files = collect_sorted_dir_files(
            self.layout.contract_dir(),
            ".contract.json",
            MAX_DISK_CONTRACTS,
            "contract dir",
        )?;

        let mut out = Vec::with_capacity(files.len());
        for (_, path) in files {
            let raw = read_regular_file_nofollow(&path, MAX_CONTRACT_ENTRY_BYTES)
                .map_err(|e| map_read_err(&path, e))?;
            out.push(ContractEntry::from_wire_bytes(&raw)?);
        }
        Ok(out)
    }

    /// Publish an `ImplBundle` under `<root>/impl/` keyed by BOTH its raw text hash (for
    /// candidate discovery) AND its exact semantic identity `(sw_import_id, contract_id, abi_id,
    /// proof_context_id)` so identical bytes carrying multiple contracts or proof contexts
    /// coexist cleanly without colliding!
    pub fn write_impl_candidate(
        &self,
        author: AuthorId,
        bundle: &ImplBundle,
        sw_import_id: SwImportIdHex,
        proof_context_id: ProofContextId,
    ) -> Result<ImplCandidateRef, CoreError> {
        let _gc_barrier = StoreWriteBarrier::acquire_existing(self.layout.root_dir())?;
        verify_existing_dir_no_symlinks(self.layout.impl_dir())?;
        let wire = bundle.to_wire_bytes()?;
        let blob_hash = self.blobs.put_blob(&wire)?;
        let candidate = ImplCandidateRef {
            text_hash: bundle.text_hash(),
            sw_import_id,
            spec_id: bundle.spec_id().clone(),
            contract_id: bundle.contract_id().clone(),
            abi_id: bundle.abi_id().clone(),
            proof_context_id,
            bundle_hash: blob_hash.clone(),
        };
        let record_id = compute_impl_candidate_id(&candidate);
        let filename = format!("{record_id}.candidate.json");
        let dest = self.layout.impl_dir().join(&filename);
        reject_symlink_dest(&dest)?;

        let cand_wire = ImplCandidateRecordWire {
            schema: IMPL_CANDIDATE_SCHEMA.to_string(),
            text_hash: candidate.text_hash.to_hex(),
            sw_import_id: candidate.sw_import_id.to_hex(),
            spec_id: candidate.spec_id.to_hex(),
            contract_id: candidate.contract_id.to_hex(),
            abi_id: candidate.abi_id.to_hex(),
            proof_context_id: candidate.proof_context_id.to_hex(),
            bundle_hash: candidate.bundle_hash.to_hex(),
        };
        let bytes = serde_json::to_vec(&cand_wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize candidate record: {e}")))?;
        let seq = next_atomic_write_seq();
        let tmp = self
            .layout
            .impl_dir()
            .join(format!(".{filename}.tmp.{}.{seq}", std::process::id()));
        atomic_write_via_nofollow_temp(&tmp, &dest, &bytes).map_err(CoreError::Transport)?;

        self.docs.publish_entry(DocIndexEntry {
            key: bundle.doc_key(),
            author,
            blob_hash,
            claimed_len: wire.len() as u64,
        })?;
        Ok(candidate)
    }

    /// Step A (Candidate Discovery ONLY): return all stored candidates sharing raw `text_hash`.
    /// NEVER treats text-hash equality as contract/proof equality!
    pub fn discover_candidates_by_text_hash(
        &self,
        text_hash: &TextHash,
    ) -> Result<Vec<ImplCandidateRef>, CoreError> {
        let files = collect_sorted_dir_files(
            self.layout.impl_dir(),
            ".candidate.json",
            MAX_DISK_IMPL_CANDIDATES,
            "impl dir",
        )?;

        let mut matched = Vec::new();
        for (_, path) in files {
            let raw = read_regular_file_nofollow(&path, MAX_DOC_RECORD_BYTES)
                .map_err(|e| map_read_err(&path, e))?;
            reject_duplicate_json_keys(&raw)?;
            let wire: ImplCandidateRecordWire = serde_json::from_slice(&raw)
                .map_err(|e| CoreError::MalformedJson(format!("candidate record: {e}")))?;
            let ImplCandidateRecordWire {
                schema,
                text_hash: w_text,
                sw_import_id,
                spec_id,
                contract_id,
                abi_id,
                proof_context_id,
                bundle_hash,
            } = wire;
            if schema != IMPL_CANDIDATE_SCHEMA {
                return Err(CoreError::MalformedJson(format!(
                    "unexpected candidate schema `{schema}`"
                )));
            }
            let parsed_text = TextHash::parse_hex(&w_text)?;
            if &parsed_text == text_hash {
                matched.push(ImplCandidateRef {
                    text_hash: parsed_text,
                    sw_import_id: SwImportIdHex::parse_hex(&sw_import_id)?,
                    spec_id: SpecId::parse_hex(&spec_id)?,
                    contract_id: ContractId::parse_hex(&contract_id)?,
                    abi_id: AbiId::parse_hex(&abi_id)?,
                    proof_context_id: ProofContextId::parse_hex(&proof_context_id)?,
                    bundle_hash: BundleHash::parse_hex(&bundle_hash)?,
                });
            }
        }
        Ok(matched)
    }

    /// Step B (Exact Semantic Matching after Text-Hash Discovery):
    /// Discovers candidates by raw `text_hash`, then requires an EXACT semantic match on
    /// `(sw_import_id, contract_id, abi_id, proof_context_id)` and loads the matching `ImplBundle`.
    pub fn resolve_semantic_candidate(
        &self,
        text_hash: &TextHash,
        query: &SemanticMatchQuery,
    ) -> Result<Option<(ImplCandidateRef, ImplBundle)>, CoreError> {
        let candidates = self.discover_candidates_by_text_hash(text_hash)?;
        for cand in candidates {
            if query.matches(&cand) {
                let raw = self.blobs.get_blob(&cand.bundle_hash, MAX_BUNDLE_BYTES)?;
                let bundle = ImplBundle::from_wire_bytes(&raw)?;
                if &bundle.text_hash() != text_hash
                    || bundle.contract_id() != &query.contract_id
                    || bundle.abi_id() != &query.abi_id
                {
                    return Err(CoreError::MalformedJson(
                        "resolved bundle disagrees with semantic candidate identity".to_string(),
                    ));
                }
                return Ok(Some((cand, bundle)));
            }
        }
        Ok(None)
    }
}

impl SlotStoragePort for LocalOfflineStore {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        if let Some(existing) = self.get_contract(entry.contract_id())? {
            return verify_frozen_contract_unchanged(&existing, entry);
        }
        let author = AuthorId::parse("local-storage-port")?;
        let _blob_hash = self.write_contract(author, entry)?;
        Ok(())
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        let mut found: Option<ContractStoreEntry> = None;
        for entry in self.list_contracts()? {
            if entry.contract_id() == contract_id {
                if let Some(prev) = &found {
                    verify_frozen_contract_unchanged(prev, &entry)?;
                } else {
                    found = Some(entry);
                }
            }
        }
        Ok(found)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        slot_put_blob_verified(&self.blobs, expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        slot_get_blob_with(
            |hash| self.blobs.get_blob_if_present(hash, MAX_BUNDLE_BYTES),
            digest,
        )
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(self.active_slots.get(abi_id).cloned())
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        let _gc_barrier = StoreWriteBarrier::acquire_existing(self.layout.root_dir())?;
        let actual = Blake3Hex32::of_bytes(slot.artifact_bytes());
        let verus_ok = noble_verified_cores::store_core::check_slot_hotswap_generation(
            0,
            1,
            &actual == slot.artifact_blake3(),
        )
        .is_ok();
        verify_slot_commit_digest_check(slot.artifact_blake3(), actual, verus_ok)?;
        let abi_id = slot.abi_id().clone();
        if !self.active_slots.contains_key(&abi_id) && self.active_slots.len() >= MAX_DISK_SLOTS {
            return Err(StoreError::CapacityExceeded {
                kind: "slots",
                max: MAX_DISK_SLOTS,
            });
        }

        let receipt = validate_and_bind_linked_layout(&slot, &self.slot_layout)?;
        let is_active_artifact = self
            .active_slots
            .get(&abi_id)
            .is_some_and(|cur| cur.artifact_blake3() == slot.artifact_blake3());

        persist_verified_slot_to_dir(self.layout.slots_dir(), &slot, &receipt, is_active_artifact)
            .map_err(StoreError::Storage)?;

        self.active_slots.insert(abi_id, slot);
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Pinned-Slot Garbage Collection (`gc_unreferenced_blobs`)
// ---------------------------------------------------------------------------

/// Deterministic receipt emitted by [`gc_unreferenced_blobs`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GcReport {
    pub retained_blobs: usize,
    pub deleted_blobs: usize,
    pub stale_tmps_deleted: usize,
    pub reclaimed_bytes: u64,
}

/// Kernel-enforced shared `flock(2)` barrier on `<store_root>/.gc.lock`.
///
/// Writers (including multi-step transactions such as blob writes followed by MVCC head/root
/// publication) hold a shared barrier so concurrent writers run with zero contention against
/// each other while exclusive GC (`gc_store_all_roots` / `gc_unreferenced_blobs`) drains all
/// active writers before collecting roots and sweeping.
pub struct StoreWriteBarrier {
    store_root: PathBuf,
    _file: fs::File,
}

impl StoreWriteBarrier {
    /// Acquire a shared `flock(2)` write barrier on `<store_root>/.gc.lock` (creating
    /// `store_root` if absent after symlink validation).
    pub fn acquire(store_root: &Path) -> Result<Self, CoreError> {
        let hardened = ensure_hardened_dir(store_root)?;
        Self::acquire_in_verified_dir(hardened)
    }

    /// Acquire a shared `flock(2)` write barrier strictly inside an already-existing store root.
    pub fn acquire_existing(store_root: &Path) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(store_root)?;
        verify_existing_dir_no_symlinks(&resolved)?;
        Self::acquire_in_verified_dir(resolved)
    }

    fn acquire_in_verified_dir(store_root: PathBuf) -> Result<Self, CoreError> {
        let lock_path = store_root.join(GC_LOCK_FILENAME);
        let file = acquire_flock_file(
            &lock_path,
            FlockMode::Shared,
            "store write barrier",
            "E_GC_LOCK_TIMEOUT",
            FLOCK_GC_MAX_RETRIES,
            FLOCK_GC_RETRY_DELAY,
        )?;
        Ok(Self {
            store_root,
            _file: file,
        })
    }

    #[must_use]
    pub fn store_root(&self) -> &Path {
        &self.store_root
    }

    /// Duplicate the open file description onto the exact same kernel `flock(2)` lock without
    /// re-opening `.gc.lock` or issuing a second `flock(2)` syscall, so sub-locks stay guarded
    /// even if the caller drops the original [`StoreWriteBarrier`] early.
    fn try_clone_ofd(&self) -> Result<Self, CoreError> {
        let dup = self._file.try_clone().map_err(|e| {
            CoreError::Transport(format!(
                "dup store write barrier fd for `{}`: {e}",
                self.store_root.display()
            ))
        })?;
        Ok(Self {
            store_root: self.store_root.clone(),
            _file: dup,
        })
    }
}

fn fsync_parent_dir(path: &Path, label: &str) -> Result<(), CoreError> {
    if let Some(parent_dir) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        let dir_handle = fs::File::open(parent_dir).map_err(|e| {
            CoreError::Transport(format!(
                "open parent directory `{}` for fsync after {label}: {e}",
                parent_dir.display()
            ))
        })?;
        dir_handle.sync_all().map_err(|e| {
            CoreError::Transport(format!(
                "fsync parent directory `{}` after {label}: {e}",
                parent_dir.display()
            ))
        })?;
    }
    Ok(())
}

/// Acquire a shared `flock(2)` write barrier on `<store_root>/.gc.lock` so multi-step store
/// writes (blob puts + root/head commits) cannot race with exclusive GC.
pub fn acquire_store_gc_shared_barrier(store_root: &Path) -> Result<StoreWriteBarrier, CoreError> {
    StoreWriteBarrier::acquire_existing(store_root)
}

struct GcLockGuard {
    _file: fs::File,
}

fn acquire_gc_lock(root_dir: &Path) -> Result<GcLockGuard, CoreError> {
    let resolved = resolve_out_dir_path(root_dir)?;
    verify_existing_dir_no_symlinks(&resolved)?;
    let lock_path = resolved.join(GC_LOCK_FILENAME);
    let file = acquire_flock_file(
        &lock_path,
        FlockMode::Exclusive,
        "gc lock",
        "E_GC_LOCK_TIMEOUT",
        FLOCK_GC_MAX_RETRIES,
        FLOCK_GC_RETRY_DELAY,
    )?;
    Ok(GcLockGuard { _file: file })
}

fn is_stale_tmp_eligible(name: &str, meta: &fs::Metadata) -> bool {
    if let Some(pid) = parse_tmp_pid(name) {
        return !is_pid_alive(pid);
    }
    match meta.modified() {
        Ok(mtime) => match SystemTime::now().duration_since(mtime) {
            Ok(age) => age >= UNPARSED_TMP_GRACE_PERIOD,
            Err(_) => false,
        },
        Err(_) => false,
    }
}

fn collect_stale_tmps_in_dir(
    dir: &Path,
    out: &mut Vec<(PathBuf, u64)>,
) -> Result<(), CoreError> {
    verify_existing_dir_no_symlinks(dir)?;
    let read_dir = fs::read_dir(dir)
        .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| {
            CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display()))
        })?;
        let path = entry.path();
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "lstat `{}`: {e}",
                    path.display()
                )));
            }
        };
        reject_if_symlink(&meta, &path, "found during GC sweep")?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if is_noble_temp_filename(&name) && meta.is_file() && is_stale_tmp_eligible(&name, &meta) {
            out.push((path, meta.len()));
        }
    }
    Ok(())
}

struct StoreGcPinSet {
    blob_digests: BTreeSet<Blake3Hex32>,
    bundle_digests: BTreeSet<BundleHash>,
    slot_keys: BTreeSet<(AbiId, Blake3Hex32)>,
}

impl StoreGcPinSet {
    fn new() -> Self {
        Self {
            blob_digests: BTreeSet::new(),
            bundle_digests: BTreeSet::new(),
            slot_keys: BTreeSet::new(),
        }
    }

    fn matches_blob_file(&self, digest: &Blake3Hex32, path: &Path) -> bool {
        if self.blob_digests.contains(digest) {
            return true;
        }
        if self.bundle_digests.is_empty() && self.slot_keys.is_empty() {
            return false;
        }
        if let Ok(raw) = read_regular_file_nofollow(path, MAX_BUNDLE_BYTES) {
            if let Ok(bundle) = ImplBundle::from_wire_bytes(&raw) {
                if self.bundle_digests.contains(bundle.bundle_blake3())
                    || self
                        .slot_keys
                        .contains(&(bundle.abi_id().clone(), bundle.artifact_blake3().clone()))
                {
                    return true;
                }
            }
        }
        false
    }
}

struct BlobSweepPlan {
    retained_blobs: usize,
    blobs_to_delete: Vec<(PathBuf, u64)>,
    tmps_to_delete: Vec<(PathBuf, u64)>,
}

fn execute_sweep_plan(plan: BlobSweepPlan) -> Result<GcReport, CoreError> {
    let mut deleted_blobs = 0usize;
    let mut stale_tmps_deleted = 0usize;
    let mut reclaimed_bytes = 0u64;

    for (path, file_len) in plan.tmps_to_delete {
        match fs::remove_file(&path) {
            Ok(()) => {
                stale_tmps_deleted = stale_tmps_deleted.saturating_add(1);
                reclaimed_bytes = reclaimed_bytes.saturating_add(file_len);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "remove stale tmp `{}`: {e}",
                    path.display()
                )));
            }
        }
    }
    for (path, file_len) in plan.blobs_to_delete {
        remove_orphan_blob_file(&path, file_len, &mut deleted_blobs, &mut reclaimed_bytes)?;
    }

    Ok(GcReport {
        retained_blobs: plan.retained_blobs,
        deleted_blobs,
        stale_tmps_deleted,
        reclaimed_bytes,
    })
}

fn summarize_sweep_plan_dry_run(plan: &BlobSweepPlan) -> GcReport {
    let mut reclaimed_bytes = 0u64;
    for (_, file_len) in &plan.tmps_to_delete {
        reclaimed_bytes = reclaimed_bytes.saturating_add(*file_len);
    }
    for (_, file_len) in &plan.blobs_to_delete {
        reclaimed_bytes = reclaimed_bytes.saturating_add(*file_len);
    }
    GcReport {
        retained_blobs: plan.retained_blobs,
        deleted_blobs: plan.blobs_to_delete.len(),
        stale_tmps_deleted: plan.tmps_to_delete.len(),
        reclaimed_bytes,
    }
}

fn verify_dir_within_store_root(
    dir: &Path,
    resolved_root: &Path,
    label: &str,
) -> Result<PathBuf, CoreError> {
    let resolved_dir = resolve_out_dir_path(dir)?;
    verify_existing_dir_no_symlinks(&resolved_dir)?;
    if !resolved_dir.starts_with(resolved_root) {
        return Err(CoreError::Transport(format!(
            "E_GC_STORE_ROOT_MISMATCH: {label} `{}` is outside layout store root `{}`",
            resolved_dir.display(),
            resolved_root.display()
        )));
    }
    Ok(resolved_dir)
}

/// Garbage-collect unreferenced/orphan blobs (across both flat and 2-level sharded layouts) and
/// stale `.tmp.*` files safely under the canonical unified GC lock hierarchy.
pub fn gc_unreferenced_blobs(
    layout: &DataDirLayout,
    blob_store: &DiskBlobStore,
    doc_index: &DiskDocIndex,
    slot_table: &AtomicFsSlotTable,
    active_slots: &[VerifiedImplSlot],
) -> Result<GcReport, CoreError> {
    let resolved_root = resolve_out_dir_path(layout.root_dir())?;
    verify_existing_dir_no_symlinks(&resolved_root)?;
    verify_existing_dir_no_symlinks(blob_store.blobs_dir())?;
    if blob_store.blobs_dir() != layout.blobs_dir() {
        return Err(CoreError::Transport(format!(
            "E_GC_STORE_ROOT_MISMATCH: blob store `{}` does not match layout blobs dir `{}`",
            blob_store.blobs_dir().display(),
            layout.blobs_dir().display()
        )));
    }
    let docs_dir = verify_dir_within_store_root(doc_index.docs_dir(), &resolved_root, "doc_index docs dir")?;
    let contract_dir = verify_dir_within_store_root(
        doc_index.contract_dir(),
        &resolved_root,
        "doc_index contract dir",
    )?;
    let impl_dir = verify_dir_within_store_root(doc_index.impl_dir(), &resolved_root, "doc_index impl dir")?;
    let slot_dir = verify_dir_within_store_root(slot_table.out_dir(), &resolved_root, "slot_table out dir")?;

    let _locks = acquire_unified_gc_locks(&resolved_root)?;

    let mut pins = StoreGcPinSet::new();
    for entry in doc_index.list_all_entries()? {
        pins.blob_digests.insert(entry.blob_hash.as_digest().clone());
    }
    for slot in active_slots {
        pins.bundle_digests.insert(slot.bundle_blake3().clone());
        pins.slot_keys
            .insert((slot.abi_id().clone(), slot.artifact_blake3().clone()));
    }

    let committed_slots = slot_table.scan_committed_slots_readonly()?;
    pin_committed_slots(&committed_slots, &mut pins);

    let sharded = ShardedDiskBlobStore::open_existing(blob_store.blobs_dir().to_path_buf())?;
    let reuse_slots = if slot_dir.as_path() == layout.slots_dir() {
        Some(committed_slots.as_slice())
    } else {
        None
    };
    collect_all_store_gc_pins_into(
        &resolved_root, &sharded, reuse_slots, UcmGcHistoryPolicy::FullBounded, &mut pins,
    )?;

    let mut extra_tmp_dirs: Vec<PathBuf> = vec![
        resolved_root.clone(),
        layout.docs_dir().to_path_buf(),
        layout.contract_dir().to_path_buf(),
        layout.impl_dir().to_path_buf(),
        layout.slots_dir().to_path_buf(),
        docs_dir,
        contract_dir,
        impl_dir,
        slot_dir,
    ];
    let branches_dir = resolved_root.join("ucm-branches");
    if optional_existing_dir_no_symlinks(&branches_dir)? {
        extra_tmp_dirs.push(branches_dir);
    }

    let plan = sharded.plan_sweep_two_phase(&pins, &extra_tmp_dirs)?;
    execute_sweep_plan(plan)
}

// ---------------------------------------------------------------------------
// 2-Level Sharded CAS Blob Store (`ShardedDiskBlobStore`) & MVCC Pointer (`AtomicWorldRootRef`)
// ---------------------------------------------------------------------------

/// Canonical MVCC world root pointer filename under `<root>/world_root.hex`.
pub const WORLD_ROOT_FILENAME: &str = "world_root.hex";

/// Maximum size in bytes of `<root>/world_root.hex` (64 hex chars + optional newline).
const MAX_WORLD_ROOT_REF_BYTES: usize = 128;
const WORLD_STORE_LOCK_FILENAME: &str = ".world-store.lock";

/// Kernel-enforced exclusive `flock(2)` lock witness for `<root>/.world-store.lock`, bound to
/// a canonical `root_dir`.
///
/// Dropping this guard closes the file descriptor and releases the OS lock atomically without
/// unlinking `.world-store.lock` (eliminating `SIGKILL` wedges, unlink TOCTOU, and PID-reuse races).
pub struct WorldStoreLock {
    root_dir: PathBuf,
    _file: fs::File,
    _gc_barrier: Option<StoreWriteBarrier>,
}

fn verify_barrier_root(
    dir: &Path,
    barrier: &StoreWriteBarrier,
    label: &str,
) -> Result<PathBuf, CoreError> {
    let resolved = resolve_out_dir_path(dir)?;
    verify_existing_dir_no_symlinks(&resolved)?;
    if resolved.as_path() != barrier.store_root() {
        return Err(CoreError::Transport(format!(
            "E_GC_STORE_ROOT_MISMATCH: {label} `{}` does not match barrier root `{}`",
            resolved.display(),
            barrier.store_root().display()
        )));
    }
    Ok(resolved)
}

impl WorldStoreLock {
    /// Acquire exclusive `<lock_dir>/.world-store.lock` under a shared `.gc.lock` write barrier.
    pub fn acquire(lock_dir: &Path) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(lock_dir)?;
        verify_existing_dir_no_symlinks(&resolved)?;
        let gc_barrier = StoreWriteBarrier::acquire_existing(&resolved)?;
        let lock_path = resolved.join(WORLD_STORE_LOCK_FILENAME);
        let file = acquire_flock_file(
            &lock_path,
            FlockMode::Exclusive,
            "world store lock",
            "E_WORLD_STORE_LOCK_TIMEOUT",
            FLOCK_GC_MAX_RETRIES,
            FLOCK_GC_RETRY_DELAY,
        )?;
        Ok(Self {
            root_dir: resolved,
            _file: file,
            _gc_barrier: Some(gc_barrier),
        })
    }

    /// Acquire exclusive `<lock_dir>/.world-store.lock` reusing an already-held
    /// [`StoreWriteBarrier`] for the same canonical store root without re-opening `.gc.lock`.
    pub fn acquire_under_barrier(
        lock_dir: &Path,
        barrier: &StoreWriteBarrier,
    ) -> Result<Self, CoreError> {
        let resolved = verify_barrier_root(lock_dir, barrier, "world store lock dir")?;
        let gc_barrier = barrier.try_clone_ofd()?;
        let lock_path = resolved.join(WORLD_STORE_LOCK_FILENAME);
        let file = acquire_flock_file(
            &lock_path,
            FlockMode::Exclusive,
            "world store lock",
            "E_WORLD_STORE_LOCK_TIMEOUT",
            FLOCK_GC_MAX_RETRIES,
            FLOCK_GC_RETRY_DELAY,
        )?;
        Ok(Self {
            root_dir: resolved,
            _file: file,
            _gc_barrier: Some(gc_barrier),
        })
    }

    fn acquire_under_gc_lock(lock_dir: &Path, _gc_lock: &GcLockGuard) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(lock_dir)?;
        verify_existing_dir_no_symlinks(&resolved)?;
        let lock_path = resolved.join(WORLD_STORE_LOCK_FILENAME);
        let file = acquire_flock_file(
            &lock_path,
            FlockMode::Exclusive,
            "world store lock",
            "E_WORLD_STORE_LOCK_TIMEOUT",
            FLOCK_GC_MAX_RETRIES,
            FLOCK_GC_RETRY_DELAY,
        )?;
        Ok(Self {
            root_dir: resolved,
            _file: file,
            _gc_barrier: None,
        })
    }

    #[must_use]
    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }
}

fn read_verified_blob_at(
    path: &Path,
    hash: &BundleHash,
    max_bytes: usize,
) -> Result<Option<Vec<u8>>, CoreError> {
    let capped = max_bytes.min(MAX_BUNDLE_BYTES);
    let Some(bytes) =
        read_regular_file_nofollow_if_present(path, capped).map_err(|e| map_read_err(path, e))?
    else {
        return Ok(None);
    };
    let actual = BundleHash::of_bytes(&bytes);
    if &actual != hash {
        return Err(CoreError::BundleHashMismatch {
            expected: hash.to_hex(),
            actual: actual.to_hex(),
        });
    }
    Ok(Some(bytes))
}

fn remove_orphan_blob_file(
    path: &Path,
    file_len: u64,
    deleted: &mut usize,
    reclaimed: &mut u64,
) -> Result<(), CoreError> {
    fs::remove_file(path).map_err(|e| {
        CoreError::Transport(format!("delete orphan blob `{}`: {e}", path.display()))
    })?;
    *deleted = deleted.saturating_add(1);
    *reclaimed = reclaimed.saturating_add(file_len);
    Ok(())
}

fn slot_put_blob_verified<B: BlobStorePort>(
    store: &B,
    expected_digest: &Blake3Hex32,
    bytes: &[u8],
) -> Result<(), StoreError> {
    check_bundle_max_bytes(bytes)?;
    verify_blob_digest(expected_digest, bytes)?;
    let stored = store.put_blob(bytes)?;
    if stored.as_digest() != expected_digest {
        return Err(StoreError::BlobDigestMismatch {
            expected: expected_digest.clone(),
            actual: stored.as_digest().clone(),
        });
    }
    Ok(())
}

fn slot_get_blob_with(
    fetch: impl FnOnce(&BundleHash) -> Result<Option<Vec<u8>>, CoreError>,
    digest: &Blake3Hex32,
) -> Result<Option<Vec<u8>>, StoreError> {
    let hash = BundleHash::from_digest(digest.clone());
    match fetch(&hash) {
        Ok(Some(bytes)) => {
            verify_blob_digest(digest, &bytes)?;
            Ok(Some(bytes))
        }
        Ok(None) => Ok(None),
        Err(CoreError::BundleHashMismatch { expected, actual }) => {
            Err(StoreError::BlobDigestMismatch {
                expected: Blake3Hex32::parse_hex(&expected)?,
                actual: Blake3Hex32::parse_hex(&actual)?,
            })
        }
        Err(err) => Err(err.into()),
    }
}

fn verify_optional_shard_dir_no_symlink(dir: &Path) -> Result<bool, CoreError> {
    match fs::symlink_metadata(dir) {
        Ok(_) => {
            verify_existing_dir_no_symlinks(dir)?;
            Ok(true)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(CoreError::Transport(format!(
            "stat blob shard dir `{}`: {e}",
            dir.display()
        ))),
    }
}

/// 2-level sharded CAS blob store under `<root>/blobs/<ab>/<cd>/<64-hex>.blob` with transparent
/// read fallback to legacy flat `<root>/blobs/<64-hex>.blob`.
///
/// Enforces `O_NOFOLLOW`, atomic `create_new(true)` + fsync + rename writes, and full BLAKE3
/// digest verification on every read. Implements both [`BlobStorePort`] and [`SlotStoragePort`]
/// so it plugs directly into `noble_store_core::merkle_world`.
#[derive(Debug, Clone)]
pub struct ShardedDiskBlobStore {
    flat: DiskBlobStore,
    slot_mem: InMemorySlotStorage,
}

impl ShardedDiskBlobStore {
    /// Open or initialize a sharded blobs directory with full symlink-hostile validation.
    pub fn open(blobs_dir: PathBuf) -> Result<Self, CoreError> {
        Ok(Self {
            flat: DiskBlobStore::open(blobs_dir)?,
            slot_mem: InMemorySlotStorage::new(),
        })
    }

    /// Open an already-initialized blobs directory strictly read-only (no mkdirs).
    pub fn open_existing(blobs_dir: PathBuf) -> Result<Self, CoreError> {
        Ok(Self {
            flat: DiskBlobStore::open_existing(blobs_dir)?,
            slot_mem: InMemorySlotStorage::new(),
        })
    }

    pub fn blobs_dir(&self) -> &Path {
        self.flat.blobs_dir()
    }

    /// Return the 2-level sharded path `<blobs_dir>/<ab>/<cd>/<64-hex>.blob`.
    pub fn sharded_blob_path(&self, hash: &BundleHash) -> PathBuf {
        let hex = hash.to_hex();
        self.flat
            .blobs_dir()
            .join(&hex[0..2])
            .join(&hex[2..4])
            .join(format!("{hex}.blob"))
    }

    /// Return the legacy flat fallback path `<blobs_dir>/<64-hex>.blob`.
    pub fn flat_blob_path(&self, hash: &BundleHash) -> PathBuf {
        self.flat.blob_path(hash)
    }

    fn check_sharded_blob_exists(&self, hex: &str) -> Result<bool, CoreError> {
        let shard_l1 = self.flat.blobs_dir().join(&hex[0..2]);
        if !verify_optional_shard_dir_no_symlink(&shard_l1)? {
            return Ok(false);
        }
        let shard_l2 = shard_l1.join(&hex[2..4]);
        if !verify_optional_shard_dir_no_symlink(&shard_l2)? {
            return Ok(false);
        }
        let sharded = shard_l2.join(format!("{hex}.blob"));
        match fs::symlink_metadata(&sharded) {
            Ok(meta) => {
                reject_if_symlink(&meta, &sharded, "at sharded blob path")?;
                if !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "sharded blob path `{}` must be a regular non-symlink file",
                        sharded.display()
                    )));
                }
                Ok(true)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(CoreError::Transport(format!(
                "stat sharded blob `{}`: {e}",
                sharded.display()
            ))),
        }
    }

    /// Check whether `hash` exists in either the sharded or legacy flat location (symlink-hostile).
    pub fn contains_blob(&self, hash: &BundleHash) -> Result<bool, CoreError> {
        verify_existing_dir_no_symlinks(self.flat.blobs_dir())?;
        let hex = hash.to_hex();
        if self.check_sharded_blob_exists(&hex)? {
            return Ok(true);
        }
        self.flat.contains_blob(hash)
    }

    /// Read and BLAKE3-verify a blob from `<ab>/<cd>/<hex>.blob`, falling back to `<hex>.blob`.
    pub fn get_blob_if_present(
        &self,
        hash: &BundleHash,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, CoreError> {
        verify_existing_dir_no_symlinks(self.flat.blobs_dir())?;
        let hex = hash.to_hex();
        let shard_l1 = self.flat.blobs_dir().join(&hex[0..2]);
        if verify_optional_shard_dir_no_symlink(&shard_l1)? {
            let shard_l2 = shard_l1.join(&hex[2..4]);
            if verify_optional_shard_dir_no_symlink(&shard_l2)? {
                let sharded = shard_l2.join(format!("{hex}.blob"));
                if let Some(bytes) = read_verified_blob_at(&sharded, hash, max_bytes)? {
                    return Ok(Some(bytes));
                }
            }
        }
        self.flat.get_blob_if_present(hash, max_bytes)
    }

    fn world_store_lock_dir(&self) -> Result<PathBuf, CoreError> {
        let blobs_dir = self.flat.blobs_dir();
        if blobs_dir.file_name() == Some(OsStr::new("blobs")) {
            if let Some(parent) = blobs_dir.parent().filter(|p| !p.as_os_str().is_empty()) {
                verify_existing_dir_no_symlinks(parent)?;
                return Ok(parent.to_path_buf());
            }
        }
        Ok(blobs_dir.to_path_buf())
    }

    /// Sweep unreferenced blobs across both 2-level sharded and flat layouts against a
    /// Merkle-reachable digest set computed by `world_collect_reachable` / `hamt_collect_reachable`.
    pub fn gc_unreachable_blobs(
        &self,
        reachable: &BTreeSet<Blake3Hex32>,
    ) -> Result<GcReport, CoreError> {
        verify_existing_dir_no_symlinks(self.flat.blobs_dir())?;
        let lock_dir = self.world_store_lock_dir()?;
        let gc_lock = acquire_gc_lock(&lock_dir)?;
        let _world_lock = WorldStoreLock::acquire_under_gc_lock(&lock_dir, &gc_lock)?;
        let mut pins = StoreGcPinSet::new();
        pins.blob_digests.extend(reachable.iter().cloned());
        let plan = self.plan_sweep_two_phase(&pins, &[])?;
        execute_sweep_plan(plan)
    }

    /// Unified fail-closed GC across an entire shared store (`world_root.hex`,
    /// `ucm-branches/*.head` under `history`, `ucm-proof-cache.root` `NPC1` HAMT + referenced
    /// `.npkg` v3 & `NLD1` proof blobs, and `LocalOfflineStore` `contract/`, `impl/`, `docs/`,
    /// `slots/`).
    ///
    /// - Under [`GcExecutionMode::Execute`], holds canonical-order exclusive locks across root
    ///   collection and two-phase sweeping.
    /// - Under [`GcExecutionMode::DryRun`], executes strictly read-only without acquiring locks or
    ///   creating lockfiles on disk (safe on `chmod 0555` stores), returning the exact predicted
    ///   [`GcReport`].
    pub fn gc_store_with_policy(
        &self,
        store_root: &Path,
        history: UcmGcHistoryPolicy,
        mode: GcExecutionMode,
    ) -> Result<GcReport, CoreError> {
        let _validated = history.validated_limit()?;
        let resolved_store = resolve_out_dir_path(store_root)?;
        verify_existing_dir_no_symlinks(&resolved_store)?;
        verify_existing_dir_no_symlinks(self.flat.blobs_dir())?;
        let expected_blobs = resolved_store.join("blobs");
        if self.flat.blobs_dir() != expected_blobs.as_path() {
            return Err(CoreError::Transport(format!(
                "E_GC_STORE_ROOT_MISMATCH: blob store `{}` does not match store_root blobs dir `{}`",
                self.flat.blobs_dir().display(),
                expected_blobs.display()
            )));
        }

        let _locks = match mode {
            GcExecutionMode::Execute => Some(acquire_unified_gc_locks(&resolved_store)?),
            GcExecutionMode::DryRun => None,
        };
        let mut pins = StoreGcPinSet::new();
        collect_all_store_gc_pins_into(&resolved_store, self, None, history, &mut pins)?;

        let mut extra_tmp_dirs: Vec<PathBuf> = vec![resolved_store.clone()];
        for sub in ["ucm-branches", "docs", "contract", "impl", "slots"] {
            let sub_dir = resolved_store.join(sub);
            if optional_existing_dir_no_symlinks(&sub_dir)? {
                extra_tmp_dirs.push(sub_dir);
            }
        }
        let plan = self.plan_sweep_two_phase(&pins, &extra_tmp_dirs)?;
        match mode {
            GcExecutionMode::DryRun => Ok(summarize_sweep_plan_dry_run(&plan)),
            GcExecutionMode::Execute => execute_sweep_plan(plan),
        }
    }

    /// Unified fail-closed GC across an entire shared store (`world_root.hex`,
    /// `ucm-branches/*.head` with full ancestry, `ucm-proof-cache.root` `NPC1` HAMT + referenced
    /// `.npkg` v3 & `NLD1` proof blobs, and `LocalOfflineStore` `contract/`, `impl/`, `docs/`,
    /// `slots/`), holding canonical-order locks across root collection and two-phase sweeping.
    pub fn gc_store_all_roots(&self, store_root: &Path) -> Result<GcReport, CoreError> {
        self.gc_store_with_policy(
            store_root,
            UcmGcHistoryPolicy::FullBounded,
            GcExecutionMode::Execute,
        )
    }

    fn resolve_slot_pinned_blob_digests(&self, pins: &mut StoreGcPinSet) -> Result<(), CoreError> {
        let dirs = self.collect_blob_sweep_dirs()?;
        for dir in &dirs {
            let entries = fs::read_dir(dir)
                .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
            for entry_res in entries {
                let entry = entry_res.map_err(|e| {
                    CoreError::Transport(format!("read_dir entry `{}`: {e}", dir.display()))
                })?;
                let path = entry.path();
                let name = entry.file_name().to_string_lossy().into_owned();
                let meta = match fs::symlink_metadata(&path) {
                    Ok(m) => m,
                    Err(e)
                        if is_noble_temp_filename(&name)
                            && e.kind() == std::io::ErrorKind::NotFound =>
                    {
                        continue;
                    }
                    Err(e) => {
                        return Err(CoreError::Transport(format!(
                            "lstat `{}`: {e}",
                            path.display()
                        )));
                    }
                };
                reject_if_symlink(&meta, &path, "during readonly slot pin resolution")?;
                if !meta.is_file() || name.starts_with('.') {
                    continue;
                }
                let Some(hex_str) = name.strip_suffix(".blob") else {
                    continue;
                };
                let digest = Blake3Hex32::parse_hex(hex_str)?;
                if !pins.blob_digests.contains(&digest) && pins.matches_blob_file(&digest, &path) {
                    pins.blob_digests.insert(digest);
                }
            }
        }
        Ok(())
    }

    fn collect_blob_sweep_dirs(&self) -> Result<Vec<PathBuf>, CoreError> {
        let root = self.flat.blobs_dir();
        verify_existing_dir_no_symlinks(root)?;
        let mut dirs_to_sweep: Vec<PathBuf> = vec![root.to_path_buf()];
        let mut l1_entries: Vec<(String, PathBuf)> = Vec::new();
        let top_entries = fs::read_dir(root)
            .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", root.display())))?;
        for entry_res in top_entries {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry `{}`: {e}", root.display()))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            l1_entries.push((name, entry.path()));
        }
        l1_entries.sort_by(|a, b| a.0.cmp(&b.0));

        for (name, path) in l1_entries {
            let meta = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e)
                    if is_noble_temp_filename(&name) && e.kind() == std::io::ErrorKind::NotFound =>
                {
                    continue;
                }
                Err(e) => {
                    return Err(CoreError::Transport(format!(
                        "lstat `{}`: {e}",
                        path.display()
                    )));
                }
            };
            reject_if_symlink(&meta, &path, "in sharded blobs root")?;
            if meta.is_dir() {
                dirs_to_sweep.push(path.clone());
                let mut l2_list: Vec<(String, PathBuf)> = Vec::new();
                let l2_entries = fs::read_dir(&path).map_err(|e| {
                    CoreError::Transport(format!("read_dir `{}`: {e}", path.display()))
                })?;
                for l2_res in l2_entries {
                    let l2 = l2_res.map_err(|e| {
                        CoreError::Transport(format!("read_dir entry `{}`: {e}", path.display()))
                    })?;
                    let l2_name = l2.file_name().to_string_lossy().into_owned();
                    l2_list.push((l2_name, l2.path()));
                }
                l2_list.sort_by(|a, b| a.0.cmp(&b.0));
                for (l2_name, l2_path) in l2_list {
                    let l2_meta = match fs::symlink_metadata(&l2_path) {
                        Ok(m) => m,
                        Err(e)
                            if is_noble_temp_filename(&l2_name)
                                && e.kind() == std::io::ErrorKind::NotFound =>
                        {
                            continue;
                        }
                        Err(e) => {
                            return Err(CoreError::Transport(format!(
                                "lstat `{}`: {e}",
                                l2_path.display()
                            )));
                        }
                    };
                    reject_if_symlink(&l2_meta, &l2_path, "in sharded blobs l1")?;
                    if l2_meta.is_dir() {
                        dirs_to_sweep.push(l2_path);
                    }
                }
            }
        }
        Ok(dirs_to_sweep)
    }

    fn plan_sweep_two_phase(
        &self,
        pins: &StoreGcPinSet,
        extra_tmp_dirs: &[PathBuf],
    ) -> Result<BlobSweepPlan, CoreError> {
        let dirs_to_sweep = self.collect_blob_sweep_dirs()?;
        let mut retained_blobs = 0usize;
        let mut blobs_to_delete: Vec<(PathBuf, u64)> = Vec::new();
        let mut tmps_to_delete: Vec<(PathBuf, u64)> = Vec::new();

        for dir in &dirs_to_sweep {
            collect_stale_tmps_in_dir(dir, &mut tmps_to_delete)?;
            let entries = fs::read_dir(dir)
                .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
            for entry_res in entries {
                let entry = entry_res.map_err(|e| {
                    CoreError::Transport(format!("read_dir entry `{}`: {e}", dir.display()))
                })?;
                let path = entry.path();
                let meta = fs::symlink_metadata(&path).map_err(|e| {
                    CoreError::Transport(format!("lstat `{}`: {e}", path.display()))
                })?;
                reject_if_symlink(&meta, &path, "during sharded GC")?;
                if !meta.is_file() {
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                if name.starts_with('.') {
                    continue;
                }
                if let Some(hex_str) = name.strip_suffix(".blob") {
                    let digest = Blake3Hex32::parse_hex(hex_str)?;
                    if pins.matches_blob_file(&digest, &path) {
                        retained_blobs = retained_blobs.saturating_add(1);
                    } else {
                        blobs_to_delete.push((path, meta.len()));
                    }
                }
            }
        }

        let mut seen_extra: BTreeSet<&Path> = BTreeSet::new();
        for dir in extra_tmp_dirs {
            if seen_extra.insert(dir.as_path()) {
                collect_stale_tmps_in_dir(dir, &mut tmps_to_delete)?;
            }
        }

        Ok(BlobSweepPlan {
            retained_blobs,
            blobs_to_delete,
            tmps_to_delete,
        })
    }
}

struct UnifiedGcLocks {
    _branch_locks: Vec<UcmBranchHeadLock>,
    _branches_dir_lock: fs::File,
    _proof_cache_lock: ProofCacheRootLock,
    _world_lock: WorldStoreLock,
    _gc_lock: GcLockGuard,
}

fn optional_existing_dir_no_symlinks(dir: &Path) -> Result<bool, CoreError> {
    match fs::symlink_metadata(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(CoreError::Transport(format!(
            "stat directory `{}`: {e}",
            dir.display()
        ))),
        Ok(_) => {
            verify_existing_dir_no_symlinks(dir)?;
            Ok(true)
        }
    }
}

fn collect_sorted_ucm_branch_heads(
    branches_dir: &Path,
) -> Result<Vec<(UcmBranchName, PathBuf)>, CoreError> {
    verify_existing_dir_no_symlinks(branches_dir)?;
    let mut heads: Vec<(UcmBranchName, PathBuf)> = Vec::new();
    let read_dir = fs::read_dir(branches_dir).map_err(|e| {
        CoreError::Transport(format!("read_dir `{}`: {e}", branches_dir.display()))
    })?;
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| {
            CoreError::Transport(format!("read_dir entry in `{}`: {e}", branches_dir.display()))
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = entry.path();
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(e) if is_noble_temp_filename(&name) && e.kind() == std::io::ErrorKind::NotFound => {
                continue;
            }
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "lstat `{}`: {e}",
                    path.display()
                )));
            }
        };
        reject_if_symlink(&meta, &path, "found in ucm-branches dir")?;
        if name.starts_with('.') {
            continue;
        }
        if let Some(stem) = name.strip_suffix(".head") {
            require_regular_non_symlink_dest(&meta, &path, "ucm branch head")?;
            if heads.len() >= MAX_UCM_GC_BRANCHES {
                return Err(CoreError::Transport(format!(
                    "ucm-branches exceeds MAX_UCM_GC_BRANCHES ({MAX_UCM_GC_BRANCHES})"
                )));
            }
            let branch = UcmBranchName::parse(stem)?;
            heads.push((branch, path));
        }
    }
    heads.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(heads)
}

fn acquire_unified_gc_locks(store_root: &Path) -> Result<UnifiedGcLocks, CoreError> {
    let resolved = resolve_out_dir_path(store_root)?;
    verify_existing_dir_no_symlinks(&resolved)?;
    let gc_lock = acquire_gc_lock(&resolved)?;
    let world_lock = WorldStoreLock::acquire_under_gc_lock(&resolved, &gc_lock)?;
    let proof_cache_lock = ProofCacheRootLock::acquire_existing_under_gc_lock(&resolved, &gc_lock)?;
    let branches_dir_lock = acquire_flock_file(
        &resolved.join(UCM_BRANCHES_DIR_LOCK_FILENAME),
        FlockMode::Exclusive,
        "ucm branches dir lock",
        "E_GC_LOCK_TIMEOUT",
        FLOCK_GC_MAX_RETRIES,
        FLOCK_GC_RETRY_DELAY,
    )?;
    let mut branch_locks: Vec<UcmBranchHeadLock> = Vec::new();
    let branches_dir = resolved.join("ucm-branches");
    if optional_existing_dir_no_symlinks(&branches_dir)? {
        let heads = collect_sorted_ucm_branch_heads(&branches_dir)?;
        for (branch, _path) in heads {
            branch_locks.push(UcmBranchHeadLock::acquire_under_gc_lock(
                &resolved, &branch, &gc_lock,
            )?);
        }
    }
    Ok(UnifiedGcLocks {
        _branch_locks: branch_locks,
        _branches_dir_lock: branches_dir_lock,
        _proof_cache_lock: proof_cache_lock,
        _world_lock: world_lock,
        _gc_lock: gc_lock,
    })
}

fn enforce_strict_generation_descent(
    snap_hash: &Blake3Hex32,
    snap_generation: u64,
    prev_generation: Option<u64>,
) -> Result<(), CoreError> {
    let Some(prev_gen) = prev_generation else {
        return Ok(());
    };
    if snap_generation >= prev_gen {
        return Err(CoreError::Transport(format!(
            "E_UCM_GC_GENERATION_NON_MONOTONIC: parent snapshot `{}` generation \
             {snap_generation} is not strictly less than child generation {prev_gen}",
            snap_hash.to_hex()
        )));
    }
    Ok(())
}

fn load_ucm_snapshot_for_gc_walk(
    blob_store: &ShardedDiskBlobStore,
    snap_hash: &Blake3Hex32,
    depth: usize,
) -> Result<Option<crate::ucm_namespace::NamespaceSnapshot>, CoreError> {
    if depth == 0 {
        return crate::ucm_namespace::get_snapshot(blob_store, snap_hash)
            .map(Some)
            .map_err(|e| CoreError::Transport(e.to_string()));
    }
    let Some(blob_bytes) = SlotStoragePort::get_blob(blob_store, snap_hash)
        .map_err(|e| CoreError::Transport(e.to_string()))?
    else {
        return Ok(None);
    };
    crate::ucm_namespace::NamespaceSnapshot::decode_wire(&blob_bytes)
        .map(Some)
        .map_err(|e| CoreError::Transport(e.to_string()))
}

enum UcmBranchWalkCache {
    /// For `KeepLast(k)`: maps snapshot hash -> `(generation, max_remaining_budget_walked)`.
    KeepLast(BTreeMap<Blake3Hex32, (u64, usize)>),
    /// For `FullBounded`: maps snapshot hash -> `(generation, exact_chain_len_to_bottom)`.
    /// Populated bottom-up only after a branch finishes walking cleanly, guaranteeing both
    /// O(N) performance and 100% branch-order-independent `MAX_UCM_GC_HISTORY_DEPTH` checks.
    FullBounded(BTreeMap<Blake3Hex32, (u64, usize)>),
}

fn pin_ucm_snapshot_blobs(
    snap_hash: &Blake3Hex32,
    snap: &crate::ucm_namespace::NamespaceSnapshot,
    reachable: &mut BTreeSet<Blake3Hex32>,
) {
    reachable.insert(snap_hash.clone());
    for binding in snap.terms.values() {
        reachable.insert(binding.dag_blob.clone());
        if let Some(ref npkg_blob) = binding.npkg_v3_blob {
            reachable.insert(npkg_blob.clone());
        }
    }
}

fn record_keep_last_snap(
    snap_hash: Blake3Hex32,
    snap_gen: u64,
    current_remaining: usize,
    verified_snaps: &mut BTreeMap<Blake3Hex32, (u64, usize)>,
) {
    verified_snaps
        .entry(snap_hash)
        .and_modify(|(cached_gen, cached_rem)| {
            *cached_gen = snap_gen;
            if current_remaining > *cached_rem {
                *cached_rem = current_remaining;
            }
        })
        .or_insert((snap_gen, current_remaining));
}

fn check_ucm_walk_depth_limit(
    blob_store: &ShardedDiskBlobStore,
    snap_hash: &Blake3Hex32,
    depth: usize,
    max_depth: usize,
    cache: &UcmBranchWalkCache,
) -> Result<bool, CoreError> {
    if depth < max_depth {
        return Ok(false);
    }
    match cache {
        UcmBranchWalkCache::KeepLast(_) => Ok(true),
        UcmBranchWalkCache::FullBounded(_) => {
            if !blob_store.contains_blob(&BundleHash::from_digest(snap_hash.clone()))? {
                return Ok(true);
            }
            Err(CoreError::Transport(format!(
                "UCM branch history exceeded MAX_UCM_GC_HISTORY_DEPTH \
                 ({MAX_UCM_GC_HISTORY_DEPTH})"
            )))
        }
    }
}

fn check_ucm_walk_cache_hit(
    snap_hash: &Blake3Hex32,
    depth: usize,
    max_depth: usize,
    prev_generation: Option<u64>,
    cache: &UcmBranchWalkCache,
) -> Result<Option<usize>, CoreError> {
    match cache {
        UcmBranchWalkCache::KeepLast(verified_snaps) => {
            let current_remaining = max_depth.saturating_sub(depth);
            let Some(&(ancestor_gen, cached_remaining)) =
                (depth > 0).then(|| verified_snaps.get(snap_hash)).flatten()
            else {
                return Ok(None);
            };
            if cached_remaining < current_remaining {
                return Ok(None);
            }
            enforce_strict_generation_descent(snap_hash, ancestor_gen, prev_generation)?;
            Ok(Some(0))
        }
        UcmBranchWalkCache::FullBounded(full_heights) => {
            let Some(&(ancestor_gen, subtree_len)) = full_heights.get(snap_hash) else {
                return Ok(None);
            };
            enforce_strict_generation_descent(snap_hash, ancestor_gen, prev_generation)?;
            if depth.saturating_add(subtree_len) > max_depth {
                return Err(CoreError::Transport(format!(
                    "UCM branch history exceeded MAX_UCM_GC_HISTORY_DEPTH \
                     ({MAX_UCM_GC_HISTORY_DEPTH})"
                )));
            }
            Ok(Some(subtree_len))
        }
    }
}

fn walk_ucm_branch_history_roots(
    head_path: &Path,
    blob_store: &ShardedDiskBlobStore,
    max_depth: usize,
    cache: &mut UcmBranchWalkCache,
    reachable: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), CoreError> {
    let raw = read_regular_file_nofollow(head_path, MAX_UCM_BRANCH_HEAD_FILE_BYTES)
        .map_err(|e| map_read_err(head_path, e))?;
    let text = std::str::from_utf8(&raw).map_err(|e| {
        CoreError::InvalidDigest(format!("branch head `{}` invalid UTF-8: {e}", head_path.display()))
    })?;
    let mut cur_opt = Some(Blake3Hex32::parse_hex(text.trim())?);
    let mut branch_seen: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut prev_generation: Option<u64> = None;
    let mut depth = 0usize;
    let mut walked_chain: Vec<(Blake3Hex32, u64)> = Vec::new();
    let mut tail_height = 0usize;

    while let Some(snap_hash) = cur_opt {
        if !branch_seen.insert(snap_hash.clone()) {
            return Err(CoreError::Transport(format!(
                "E_UCM_GC_HISTORY_CYCLE: branch `{}` history contains cycle at `{}`",
                head_path.display(),
                snap_hash.to_hex()
            )));
        }
        if check_ucm_walk_depth_limit(blob_store, &snap_hash, depth, max_depth, cache)? {
            break;
        }
        if let Some(hit_tail) =
            check_ucm_walk_cache_hit(&snap_hash, depth, max_depth, prev_generation, cache)?
        {
            tail_height = hit_tail;
            break;
        }
        let Some(snap) = load_ucm_snapshot_for_gc_walk(blob_store, &snap_hash, depth)? else {
            break;
        };
        enforce_strict_generation_descent(&snap_hash, snap.generation, prev_generation)?;
        pin_ucm_snapshot_blobs(&snap_hash, &snap, reachable);
        let snap_gen = snap.generation;
        match cache {
            UcmBranchWalkCache::KeepLast(verified_snaps) => {
                let current_remaining = max_depth.saturating_sub(depth);
                record_keep_last_snap(snap_hash, snap_gen, current_remaining, verified_snaps);
            }
            UcmBranchWalkCache::FullBounded(_) => {
                walked_chain.push((snap_hash, snap_gen));
            }
        }
        prev_generation = Some(snap_gen);
        cur_opt = snap.parent_snapshot;
        depth = depth.saturating_add(1);
    }

    if let UcmBranchWalkCache::FullBounded(full_heights) = cache {
        let mut height = tail_height;
        for (s_hash, s_gen) in walked_chain.into_iter().rev() {
            height = height.saturating_add(1);
            full_heights.insert(s_hash, (s_gen, height));
        }
    }
    Ok(())
}

fn collect_ucm_branch_gc_roots(
    branches_dir: &Path,
    blob_store: &ShardedDiskBlobStore,
    history: UcmGcHistoryPolicy,
    reachable: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), CoreError> {
    let (max_depth, fail_on_exceeded) = history.validated_limit()?;
    let heads = collect_sorted_ucm_branch_heads(branches_dir)?;
    let mut cache = if fail_on_exceeded {
        UcmBranchWalkCache::FullBounded(BTreeMap::new())
    } else {
        UcmBranchWalkCache::KeepLast(BTreeMap::new())
    };
    for (_branch, head_path) in heads {
        walk_ucm_branch_history_roots(
            &head_path,
            blob_store,
            max_depth,
            &mut cache,
            reachable,
        )?;
    }
    Ok(())
}

fn collect_impl_candidate_gc_pins(
    impl_dir: &Path,
    pins: &mut StoreGcPinSet,
) -> Result<(), CoreError> {
    if !optional_existing_dir_no_symlinks(impl_dir)? {
        return Ok(());
    }
    let files = collect_sorted_dir_files(
        impl_dir,
        ".candidate.json",
        MAX_DISK_IMPL_CANDIDATES,
        "impl dir",
    )?;
    for (_, path) in files {
        let raw = read_regular_file_nofollow(&path, MAX_DOC_RECORD_BYTES)
            .map_err(|e| map_read_err(&path, e))?;
        reject_duplicate_json_keys(&raw)?;
        let wire: ImplCandidateRecordWire = serde_json::from_slice(&raw)
            .map_err(|e| CoreError::MalformedJson(format!("candidate record: {e}")))?;
        let ImplCandidateRecordWire {
            schema,
            text_hash: _,
            sw_import_id: _,
            spec_id: _,
            contract_id: _,
            abi_id: _,
            proof_context_id: _,
            bundle_hash,
        } = wire;
        if schema != IMPL_CANDIDATE_SCHEMA {
            return Err(CoreError::MalformedJson(format!(
                "unexpected candidate schema `{schema}`"
            )));
        }
        let parsed_bundle = BundleHash::parse_hex(&bundle_hash)?;
        pins.blob_digests.insert(parsed_bundle.as_digest().clone());
    }
    Ok(())
}

fn pin_committed_slots(slots: &[CommittedSlotRecord], pins: &mut StoreGcPinSet) {
    for committed in slots {
        pins.blob_digests
            .insert(committed.bundle_blake3.as_digest().clone());
        pins.bundle_digests.insert(committed.bundle_blake3.clone());
        pins.slot_keys
            .insert((committed.abi_id.clone(), committed.artifact_blake3.clone()));
    }
}

fn collect_local_offline_store_gc_pins(
    resolved: &Path,
    already_scanned_slots: Option<&[CommittedSlotRecord]>,
    pins: &mut StoreGcPinSet,
) -> Result<(), CoreError> {
    let mut doc_entries: Vec<DocIndexEntry> = Vec::new();
    for sub in ["contract", "impl", "docs"] {
        let dir = resolved.join(sub);
        if optional_existing_dir_no_symlinks(&dir)? {
            DiskDocIndex::read_doc_files_in_dir(&dir, &mut doc_entries)?;
        }
    }
    for entry in doc_entries {
        pins.blob_digests.insert(entry.blob_hash.as_digest().clone());
    }

    let contract_dir = resolved.join("contract");
    if optional_existing_dir_no_symlinks(&contract_dir)? {
        let files = collect_sorted_dir_files(
            &contract_dir,
            ".contract.json",
            MAX_DISK_CONTRACTS,
            "contract dir",
        )?;
        for (_, path) in files {
            let raw = read_regular_file_nofollow(&path, MAX_CONTRACT_ENTRY_BYTES)
                .map_err(|e| map_read_err(&path, e))?;
            let _parsed = ContractEntry::from_wire_bytes(&raw)?;
            pins.blob_digests.insert(Blake3Hex32::of_bytes(&raw));
        }
    }

    collect_impl_candidate_gc_pins(&resolved.join("impl"), pins)?;

    if let Some(committed) = already_scanned_slots {
        pin_committed_slots(committed, pins);
    } else {
        let slots_dir = resolved.join("slots");
        if optional_existing_dir_no_symlinks(&slots_dir)? {
            let committed = scan_committed_slots_readonly_in_dir(&slots_dir)?;
            pin_committed_slots(&committed, pins);
        }
    }
    Ok(())
}

fn collect_all_store_gc_pins_into(
    store_root: &Path,
    blob_store: &ShardedDiskBlobStore,
    already_scanned_slots: Option<&[CommittedSlotRecord]>,
    history: UcmGcHistoryPolicy,
    pins: &mut StoreGcPinSet,
) -> Result<(), CoreError> {
    let _validated = history.validated_limit()?;
    let resolved = resolve_out_dir_path(store_root)?;
    verify_existing_dir_no_symlinks(&resolved)?;

    // (a) world_root.hex
    let world_ref = AtomicWorldRootRef::open_existing(resolved.clone())?;
    if let Some(world_root) = world_ref.read_current()? {
        crate::merkle_world::world_collect_reachable(blob_store, &world_root, &mut pins.blob_digests)
            .map_err(|e| CoreError::Transport(e.to_string()))?;
    }

    // (b) ucm-branches/*.head + parent_snapshot ancestry
    let branches_dir = resolved.join("ucm-branches");
    if optional_existing_dir_no_symlinks(&branches_dir)? {
        collect_ucm_branch_gc_roots(&branches_dir, blob_store, history, &mut pins.blob_digests)?;
    }

    // (c) ucm-proof-cache.root (NPC1 HAMT + leaf blobs + OptionBProof npkg/NLD1 blobs)
    if let Some(cache_root) = read_proof_cache_root_file(&resolved)? {
        crate::ucm_proof_cache::collect_proof_cache_gc_roots(
            blob_store,
            &cache_root,
            &mut pins.blob_digests,
        )
        .map_err(|e| CoreError::Transport(e.to_string()))?;
    }

    // (d) LocalOfflineStore roots (`contract/`, `impl/`, `docs/`, `slots/`)
    collect_local_offline_store_gc_pins(&resolved, already_scanned_slots, pins)?;
    Ok(())
}

/// Fail-closed unified read-only GC root collector across `world_root.hex`, `ucm-branches/*.head`
/// (under `history` retention policy, including `NFD1` `dag_blob`s and `npkg_v3_blob`s),
/// `ucm-proof-cache.root` (`NPC1` HAMT nodes, leaf entries, and `OptionBProof` `.npkg` v3 +
/// `NLD1` proof blobs), and `LocalOfflineStore` (`contract/`, `impl/`, `docs/`, `slots/`).
pub fn collect_all_store_gc_roots_with_policy(
    store_root: &Path,
    blob_store: &ShardedDiskBlobStore,
    history: UcmGcHistoryPolicy,
) -> Result<BTreeSet<Blake3Hex32>, CoreError> {
    let mut pins = StoreGcPinSet::new();
    collect_all_store_gc_pins_into(store_root, blob_store, None, history, &mut pins)?;
    if !pins.bundle_digests.is_empty() || !pins.slot_keys.is_empty() {
        blob_store.resolve_slot_pinned_blob_digests(&mut pins)?;
    }
    Ok(pins.blob_digests)
}

/// Fail-closed unified read-only GC root collector across `world_root.hex`, `ucm-branches/*.head`
/// (with full `parent_snapshot` ancestry, `NFD1` `dag_blob`s, and `npkg_v3_blob`s),
/// `ucm-proof-cache.root` (`NPC1` HAMT nodes, leaf entries, and `OptionBProof` `.npkg` v3 +
/// `NLD1` proof blobs), and `LocalOfflineStore` (`contract/`, `impl/`, `docs/`, `slots/`).
pub fn collect_all_store_gc_roots(
    store_root: &Path,
    blob_store: &ShardedDiskBlobStore,
) -> Result<BTreeSet<Blake3Hex32>, CoreError> {
    collect_all_store_gc_roots_with_policy(store_root, blob_store, UcmGcHistoryPolicy::FullBounded)
}

impl BlobStorePort for ShardedDiskBlobStore {
    fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
        check_core_bundle_max_bytes(bytes.len())?;
        verify_existing_dir_no_symlinks(self.flat.blobs_dir())?;
        let lock_dir = self.world_store_lock_dir()?;
        let _gc_barrier = StoreWriteBarrier::acquire_existing(&lock_dir)?;
        let hash = BundleHash::of_bytes(bytes);
        let hex = hash.to_hex();
        let shard_l1 = ensure_hardened_dir(&self.flat.blobs_dir().join(&hex[0..2]))?;
        let shard_l2 = ensure_hardened_dir(&shard_l1.join(&hex[2..4]))?;
        let dest = shard_l2.join(format!("{hex}.blob"));
        reject_symlink_dest(&dest)?;

        if let Some(existing) = read_regular_file_nofollow_if_present(&dest, MAX_BUNDLE_BYTES)
            .map_err(|e| map_read_err(&dest, e))?
        {
            if BundleHash::of_bytes(&existing) == hash {
                return Ok(hash);
            }
        }

        let seq = next_atomic_write_seq();
        let tmp_path = shard_l2.join(format!(".{hex}.blob.tmp.{}.{seq}", std::process::id()));
        atomic_write_via_nofollow_temp(&tmp_path, &dest, bytes).map_err(CoreError::Transport)?;
        Ok(hash)
    }

    fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError> {
        self.get_blob_if_present(hash, max_bytes)?.ok_or_else(|| {
            CoreError::Transport(format!(
                "blob `{}` not found in sharded or flat store",
                hash.to_hex()
            ))
        })
    }
}

impl SlotStoragePort for ShardedDiskBlobStore {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.slot_mem.put_contract(entry)
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.slot_mem.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        slot_put_blob_verified(self, expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        slot_get_blob_with(
            |hash| self.get_blob_if_present(hash, MAX_BUNDLE_BYTES),
            digest,
        )
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        self.slot_mem.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        self.slot_mem.commit_slot_atomic(slot)
    }
}

/// Crash-safe MVCC atomic pointer file `<root>/world_root.hex`.
///
/// Snapshot publication, compare-and-swap, and instant MVCC rollback all require a sealed
/// [`WorldRootSnapshot`] witness (minted solely by `commit_world_root` or `load_world_root`)
/// and execute under an exclusive `O_NOFOLLOW` lockfile (`<root>/.world-store.lock`).
///
/// ```compile_fail,E0308
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::local_disk::AtomicWorldRootRef;
///
/// fn raw_digest_rejected(root_ref: &AtomicWorldRootRef, raw: &Blake3Hex32) {
///     let _ = root_ref.swap_atomic(raw);
/// }
/// ```
#[derive(Debug, Clone)]
pub struct AtomicWorldRootRef {
    root_dir: PathBuf,
    root_file_path: PathBuf,
}

impl AtomicWorldRootRef {
    fn from_verified_dir(root_dir: PathBuf) -> Result<Self, CoreError> {
        let root_file_path = root_dir.join(WORLD_ROOT_FILENAME);
        reject_symlink_dest(&root_file_path)?;
        Ok(Self {
            root_dir,
            root_file_path,
        })
    }

    /// Open or initialize `<root>/world_root.hex` in a symlink-free root directory.
    pub fn open(root_dir: PathBuf) -> Result<Self, CoreError> {
        Self::from_verified_dir(ensure_hardened_dir(&root_dir)?)
    }

    /// Open an already-initialized root directory strictly read-only (no mkdirs).
    pub fn open_existing(root_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(&root_dir)?;
        verify_existing_dir_no_symlinks(&resolved)?;
        Self::from_verified_dir(resolved)
    }

    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }

    pub fn path(&self) -> &Path {
        &self.root_file_path
    }

    /// Read the current committed `WorldRootSnapshot` digest fail-closed via `O_NOFOLLOW`.
    pub fn read_current(&self) -> Result<Option<Blake3Hex32>, CoreError> {
        verify_existing_dir_no_symlinks(&self.root_dir)?;
        let Some(raw) =
            read_regular_file_nofollow_if_present(&self.root_file_path, MAX_WORLD_ROOT_REF_BYTES)
                .map_err(|e| map_read_err(&self.root_file_path, e))?
        else {
            return Ok(None);
        };
        let text = std::str::from_utf8(&raw).map_err(|e| {
            CoreError::InvalidDigest(format!(
                "corrupt non-UTF-8 world_root.hex `{}`: {e}",
                self.root_file_path.display()
            ))
        })?;
        let trimmed = text.trim_end_matches(['\r', '\n']);
        let digest = Blake3Hex32::parse_hex(trimmed)?;
        Ok(Some(digest))
    }

    fn write_root_unlocked(&self, new_root: &WorldRootSnapshot) -> Result<(), CoreError> {
        verify_existing_dir_no_symlinks(&self.root_dir)?;
        reject_symlink_dest(&self.root_file_path)?;
        let payload = format!("{}\n", new_root.world_root_blake3().to_hex());
        write_file_atomic_nofollow(&self.root_file_path, payload.as_bytes())
    }

    fn verify_world_lock_binding(&self, lock: &WorldStoreLock) -> Result<(), CoreError> {
        if lock.root_dir != self.root_dir {
            return Err(CoreError::Transport(format!(
                "E_WORLD_ROOT_CAS_MISMATCH: world store lock bound to `{}` cannot commit `{}`",
                lock.root_dir.display(),
                self.root_dir.display()
            )));
        }
        Ok(())
    }

    /// Atomically replace `<root>/world_root.hex` with a verified [`WorldRootSnapshot`] while the
    /// caller already holds a bound [`WorldStoreLock`].
    pub fn swap_atomic_under_lock(
        &self,
        lock: &WorldStoreLock,
        new_root: &WorldRootSnapshot,
    ) -> Result<(), CoreError> {
        self.verify_world_lock_binding(lock)?;
        self.write_root_unlocked(new_root)
    }

    /// Atomically replace `<root>/world_root.hex` with a verified [`WorldRootSnapshot`] under the
    /// exclusive `<root>/.world-store.lock` kernel `flock(2)` lock.
    pub fn swap_atomic(&self, new_root: &WorldRootSnapshot) -> Result<(), CoreError> {
        let lock = WorldStoreLock::acquire(&self.root_dir)?;
        self.swap_atomic_under_lock(&lock, new_root)
    }

    /// Compare-and-swap `<root>/world_root.hex` while the caller already holds a bound
    /// [`WorldStoreLock`] iff current matches `expected`; fails closed on mismatch.
    pub fn compare_and_swap_under_lock(
        &self,
        lock: &WorldStoreLock,
        expected: Option<&Blake3Hex32>,
        new_root: &WorldRootSnapshot,
    ) -> Result<(), CoreError> {
        self.verify_world_lock_binding(lock)?;
        let cur = self.read_current()?;
        if cur.as_ref() != expected {
            return Err(CoreError::Transport(format!(
                "E_WORLD_ROOT_CAS_MISMATCH: expected {}, current is {}",
                expected.map_or_else(|| "None".to_string(), Blake3Hex32::to_hex),
                cur.as_ref()
                    .map_or_else(|| "None".to_string(), Blake3Hex32::to_hex),
            )));
        }
        self.write_root_unlocked(new_root)
    }

    /// Compare-and-swap `<root>/world_root.hex` under the exclusive `<root>/.world-store.lock`
    /// kernel `flock(2)` lock iff current matches `expected`; fails closed on mismatch.
    pub fn compare_and_swap(
        &self,
        expected: Option<&Blake3Hex32>,
        new_root: &WorldRootSnapshot,
    ) -> Result<(), CoreError> {
        let lock = WorldStoreLock::acquire(&self.root_dir)?;
        self.compare_and_swap_under_lock(&lock, expected, new_root)
    }

    /// Instant MVCC rollback: atomically point `<root>/world_root.hex` back to a verified
    /// [`WorldRootSnapshot`] under the exclusive `<root>/.world-store.lock` lock.
    pub fn rollback_to(&self, target_root: &WorldRootSnapshot) -> Result<(), CoreError> {
        self.swap_atomic(target_root)
    }

    /// Compensating transaction rollback helper under an already-held bound [`WorldStoreLock`]:
    /// atomically writes a sealed [`WorldRootSnapshot`] back to `world_root.hex` when `Some`, or
    /// removes `world_root.hex` (ignoring `NotFound`, fsyncing parent directory) when `None`.
    ///
    /// Raw [`Blake3Hex32`] digests are intentionally rejected at compile time to preserve the
    /// sealed [`WorldRootSnapshot`] witness invariant:
    ///
    /// ```compile_fail,E0308
    /// use noble_store_core::core::Blake3Hex32;
    /// use noble_store_core::local_disk::{AtomicWorldRootRef, WorldStoreLock};
    /// fn forged(r: &AtomicWorldRootRef, lock: &WorldStoreLock, raw: &Blake3Hex32) {
    ///     let _ = r.restore_root_under_lock(lock, Some(raw));
    /// }
    /// ```
    pub fn restore_root_under_lock(
        &self,
        lock: &WorldStoreLock,
        prev: Option<&WorldRootSnapshot>,
    ) -> Result<(), CoreError> {
        self.verify_world_lock_binding(lock)?;
        verify_existing_dir_no_symlinks(&self.root_dir)?;
        reject_symlink_dest(&self.root_file_path)?;
        match prev {
            Some(snap) => {
                let payload = format!("{}\n", snap.world_root_blake3().to_hex());
                write_file_atomic_nofollow(&self.root_file_path, payload.as_bytes())
            }
            None => match fs::remove_file(&self.root_file_path) {
                Ok(()) => fsync_parent_dir(&self.root_file_path, "world root rollback remove"),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                Err(e) => Err(CoreError::Transport(format!(
                    "remove world root `{}` during rollback: {e}",
                    self.root_file_path.display()
                ))),
            },
        }
    }
}

/// Maximum UCM branch name byte length.
pub const MAX_UCM_BRANCH_NAME_BYTES: usize = 64;
const MAX_UCM_BRANCH_HEAD_FILE_BYTES: usize = 128;

/// Validated symlink-safe UCM branch name (`[a-z0-9]` ends, `[a-z0-9._-]` body, no `..`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UcmBranchName(String);

impl UcmBranchName {
    pub fn parse(raw: &str) -> Result<Self, CoreError> {
        let bytes = raw.as_bytes();
        if bytes.is_empty() || bytes.len() > MAX_UCM_BRANCH_NAME_BYTES {
            return Err(CoreError::Transport(format!(
                "E_UCM_INVALID_BRANCH: branch `{raw}` length outside 1..={MAX_UCM_BRANCH_NAME_BYTES}"
            )));
        }
        let first_ok = matches!(bytes[0], b'a'..=b'z' | b'0'..=b'9');
        let last_ok = matches!(bytes[bytes.len().saturating_sub(1)], b'a'..=b'z' | b'0'..=b'9');
        if !first_ok || !last_ok {
            return Err(CoreError::Transport(format!(
                "E_UCM_INVALID_BRANCH: branch `{raw}` must start and end with [a-z0-9]"
            )));
        }
        if raw.contains("..") {
            return Err(CoreError::Transport(format!(
                "E_UCM_INVALID_BRANCH: branch `{raw}` contains forbidden `..`"
            )));
        }
        if !bytes
            .iter()
            .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b'-'))
        {
            return Err(CoreError::Transport(format!(
                "E_UCM_INVALID_BRANCH: branch `{raw}` must contain only [a-z0-9._-]"
            )));
        }
        Ok(Self(raw.to_string()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

/// Exclusive kernel-enforced (`std::fs::File::try_lock`) `O_NOFOLLOW` lock witness for
/// `<store>/ucm-branches/.<branch>.lock`, bound to a specific canonical `store_root` and
/// [`UcmBranchName`], holding shared `.gc.lock` and `.ucm-branches.lock` barriers so
/// concurrent writes to distinct branches execute in parallel while GC cannot race branch creation.
///
/// Dropping this guard closes file descriptors in strict reverse lock order without unlinking
/// any lockfile (eliminating stale locks, unlink TOCTOU, and PID-reuse races).
pub struct UcmBranchHeadLock {
    store_root: PathBuf,
    branch: UcmBranchName,
    _file: fs::File,
    _branches_dir_file: Option<fs::File>,
    _gc_barrier: Option<StoreWriteBarrier>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlockMode {
    Shared,
    Exclusive,
}

fn acquire_flock_file(
    lock_path: &Path,
    mode: FlockMode,
    label: &str,
    timeout_code: &str,
    max_retries: usize,
    retry_delay: Duration,
) -> Result<fs::File, CoreError> {
    reject_symlink_dest(lock_path)?;
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        opts.custom_flags(crate::fs_slot::o_nofollow_flag());
    }
    let file = opts.open(lock_path).map_err(|e| {
        CoreError::Transport(format!("open {label} `{}`: {e}", lock_path.display()))
    })?;
    let meta = file.metadata().map_err(|e| {
        CoreError::Transport(format!("fstat {label} `{}`: {e}", lock_path.display()))
    })?;
    require_regular_non_symlink_dest(&meta, lock_path, label)?;

    for attempt in 0..=max_retries {
        let lock_res = match mode {
            FlockMode::Shared => file.try_lock_shared(),
            FlockMode::Exclusive => file.try_lock(),
        };
        match lock_res {
            Ok(()) => return Ok(file),
            Err(fs::TryLockError::WouldBlock) => {
                if attempt == max_retries {
                    return Err(CoreError::Transport(format!(
                        "{timeout_code}: timed out acquiring `{}`",
                        lock_path.display()
                    )));
                }
                std::thread::sleep(retry_delay);
            }
            Err(fs::TryLockError::Error(e)) => {
                return Err(CoreError::Transport(format!(
                    "flock {label} `{}`: {e}",
                    lock_path.display()
                )));
            }
        }
    }
    Err(CoreError::Transport(format!(
        "{timeout_code}: failed acquiring `{}`",
        lock_path.display()
    )))
}

fn acquire_exclusive_flock_file(
    lock_path: &Path,
    label: &str,
    timeout_code: &str,
) -> Result<fs::File, CoreError> {
    acquire_flock_file(
        lock_path,
        FlockMode::Exclusive,
        label,
        timeout_code,
        FLOCK_WRITER_MAX_RETRIES,
        FLOCK_WRITER_RETRY_DELAY,
    )
}

impl UcmBranchHeadLock {
    pub fn acquire(store_dir: &Path, branch: &UcmBranchName) -> Result<Self, CoreError> {
        let store_root = ensure_hardened_dir(&resolve_out_dir_path(store_dir)?)?;
        let gc_barrier = StoreWriteBarrier::acquire_existing(&store_root)?;
        let branches_dir_lock_path = store_root.join(UCM_BRANCHES_DIR_LOCK_FILENAME);
        let branches_dir_file = acquire_flock_file(
            &branches_dir_lock_path,
            FlockMode::Shared,
            "ucm branches dir lock",
            "E_UCM_BRANCH_LOCK_TIMEOUT",
            FLOCK_WRITER_MAX_RETRIES,
            FLOCK_WRITER_RETRY_DELAY,
        )?;
        let branches_dir = ensure_hardened_dir(&store_root.join("ucm-branches"))?;
        let lock_path = branches_dir.join(format!(".{}.lock", branch.as_str()));
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm branch lock",
            "E_UCM_BRANCH_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            branch: branch.clone(),
            _file: file,
            _branches_dir_file: Some(branches_dir_file),
            _gc_barrier: Some(gc_barrier),
        })
    }

    /// Acquire exclusive `<store>/ucm-branches/.<branch>.lock` (plus shared `.ucm-branches.lock`)
    /// reusing an already-held [`StoreWriteBarrier`] for the same canonical store root without
    /// re-opening `.gc.lock`.
    pub fn acquire_under_barrier(
        store_dir: &Path,
        branch: &UcmBranchName,
        barrier: &StoreWriteBarrier,
    ) -> Result<Self, CoreError> {
        let store_root = verify_barrier_root(store_dir, barrier, "ucm branch lock dir")?;
        let gc_barrier = barrier.try_clone_ofd()?;
        let branches_dir_lock_path = store_root.join(UCM_BRANCHES_DIR_LOCK_FILENAME);
        let branches_dir_file = acquire_flock_file(
            &branches_dir_lock_path,
            FlockMode::Shared,
            "ucm branches dir lock",
            "E_UCM_BRANCH_LOCK_TIMEOUT",
            FLOCK_WRITER_MAX_RETRIES,
            FLOCK_WRITER_RETRY_DELAY,
        )?;
        let branches_dir = ensure_hardened_dir(&store_root.join("ucm-branches"))?;
        let lock_path = branches_dir.join(format!(".{}.lock", branch.as_str()));
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm branch lock",
            "E_UCM_BRANCH_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            branch: branch.clone(),
            _file: file,
            _branches_dir_file: Some(branches_dir_file),
            _gc_barrier: Some(gc_barrier),
        })
    }

    fn acquire_under_gc_lock(
        store_dir: &Path,
        branch: &UcmBranchName,
        _gc_lock: &GcLockGuard,
    ) -> Result<Self, CoreError> {
        let store_root = resolve_out_dir_path(store_dir)?;
        let branches_dir = store_root.join("ucm-branches");
        verify_existing_dir_no_symlinks(&branches_dir)?;
        let lock_path = branches_dir.join(format!(".{}.lock", branch.as_str()));
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm branch lock",
            "E_UCM_BRANCH_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            branch: branch.clone(),
            _file: file,
            _branches_dir_file: None,
            _gc_barrier: None,
        })
    }

    /// Atomically write `<store_root>/ucm-branches/<branch>.head` using this bound lock witness.
    pub fn write_head(&self, digest: &Blake3Hex32) -> Result<(), CoreError> {
        let path = ucm_branch_head_path(&self.store_root, &self.branch)?;
        let payload = format!("{}\n", digest.to_hex());
        write_file_atomic_nofollow(&path, payload.as_bytes())
    }
}

/// Kernel-enforced `flock(2)` exclusive lock bound to `<store>/ucm-proof-cache.root`.
pub struct ProofCacheRootLock {
    store_root: PathBuf,
    _file: fs::File,
    _gc_barrier: Option<StoreWriteBarrier>,
}

fn proof_cache_root_path(store_root: &Path) -> Result<PathBuf, CoreError> {
    let full = store_root.join("ucm-proof-cache.root");
    reject_symlink_in_path(&full, true)?;
    Ok(full)
}

impl ProofCacheRootLock {
    /// Acquire `<store>/.ucm-proof-cache.lock` exclusively (ensuring `<store>` exists).
    pub fn acquire(store_dir: &Path) -> Result<Self, CoreError> {
        let store_root = resolve_out_dir_path(store_dir)?;
        let hardened = ensure_hardened_dir(&store_root)?;
        let gc_barrier = StoreWriteBarrier::acquire_existing(&hardened)?;
        let lock_path = hardened.join(".ucm-proof-cache.lock");
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm proof cache lock",
            "E_NPC1_CACHE_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root: hardened,
            _file: file,
            _gc_barrier: Some(gc_barrier),
        })
    }

    /// Acquire `<store>/.ucm-proof-cache.lock` strictly inside an already-existing store directory.
    pub fn acquire_existing(store_dir: &Path) -> Result<Self, CoreError> {
        let store_root = resolve_out_dir_path(store_dir)?;
        verify_existing_dir_no_symlinks(&store_root)?;
        let gc_barrier = StoreWriteBarrier::acquire_existing(&store_root)?;
        let lock_path = store_root.join(".ucm-proof-cache.lock");
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm proof cache lock",
            "E_NPC1_CACHE_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            _file: file,
            _gc_barrier: Some(gc_barrier),
        })
    }

    /// Acquire `<store>/.ucm-proof-cache.lock` strictly inside an already-existing store directory
    /// reusing an already-held [`StoreWriteBarrier`] without re-opening `.gc.lock`.
    pub fn acquire_existing_under_barrier(
        store_dir: &Path,
        barrier: &StoreWriteBarrier,
    ) -> Result<Self, CoreError> {
        let store_root = verify_barrier_root(store_dir, barrier, "proof cache lock dir")?;
        let gc_barrier = barrier.try_clone_ofd()?;
        let lock_path = store_root.join(".ucm-proof-cache.lock");
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm proof cache lock",
            "E_NPC1_CACHE_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            _file: file,
            _gc_barrier: Some(gc_barrier),
        })
    }

    fn acquire_existing_under_gc_lock(
        store_dir: &Path,
        _gc_lock: &GcLockGuard,
    ) -> Result<Self, CoreError> {
        let store_root = resolve_out_dir_path(store_dir)?;
        verify_existing_dir_no_symlinks(&store_root)?;
        let lock_path = store_root.join(".ucm-proof-cache.lock");
        let file = acquire_exclusive_flock_file(
            &lock_path,
            "ucm proof cache lock",
            "E_NPC1_CACHE_LOCK_TIMEOUT",
        )?;
        Ok(Self {
            store_root,
            _file: file,
            _gc_barrier: None,
        })
    }

    /// Read `<store_root>/ucm-proof-cache.root` under this held lock witness.
    pub fn read_root(&self) -> Result<Option<Blake3Hex32>, CoreError> {
        read_proof_cache_root_file(&self.store_root)
    }

    /// Atomically write `<store_root>/ucm-proof-cache.root` under this held lock witness.
    pub fn write_root(&self, digest: &Blake3Hex32) -> Result<(), CoreError> {
        let path = proof_cache_root_path(&self.store_root)?;
        let payload = format!("{}\n", digest.to_hex());
        write_file_atomic_nofollow(&path, payload.as_bytes())
    }

    /// Remove `<store_root>/ucm-proof-cache.root` under this held lock witness (ignoring
    /// `NotFound`), for compensating rollback when no previous cache root existed.
    pub fn remove_root(&self) -> Result<(), CoreError> {
        let path = proof_cache_root_path(&self.store_root)?;
        reject_symlink_dest(&path)?;
        match fs::remove_file(&path) {
            Ok(()) => fsync_parent_dir(&path, "proof cache root rollback remove"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(CoreError::Transport(format!(
                "remove proof cache root `{}`: {e}",
                path.display()
            ))),
        }
    }
}

/// Read `<store>/ucm-proof-cache.root` using `O_NOFOLLOW` if present.
pub fn read_proof_cache_root_file(store_dir: &Path) -> Result<Option<Blake3Hex32>, CoreError> {
    let store_root = resolve_out_dir_path(store_dir)?;
    let path = proof_cache_root_path(&store_root)?;
    let raw = match read_regular_file_nofollow_if_present(&path, MAX_UCM_BRANCH_HEAD_FILE_BYTES) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return Ok(None),
        Err(e) => return Err(map_read_err(&path, e)),
    };
    let text = std::str::from_utf8(&raw).map_err(|e| {
        CoreError::InvalidDigest(format!("cache root `{}` invalid UTF-8: {e}", path.display()))
    })?;
    let digest = Blake3Hex32::parse_hex(text.trim())?;
    Ok(Some(digest))
}

fn ucm_branch_head_path(store_dir: &Path, branch: &UcmBranchName) -> Result<PathBuf, CoreError> {
    let root = resolve_out_dir_path(store_dir)?;
    let full = root
        .join("ucm-branches")
        .join(format!("{}.head", branch.as_str()));
    reject_symlink_in_path(&full, true)?;
    Ok(full)
}

/// Read `<store>/ucm-branches/<branch>.head` using `O_NOFOLLOW` if present.
pub fn read_ucm_branch_head(
    store_dir: &Path,
    branch: &UcmBranchName,
) -> Result<Option<Blake3Hex32>, CoreError> {
    let path = ucm_branch_head_path(store_dir, branch)?;
    let raw = match read_regular_file_nofollow_if_present(&path, MAX_UCM_BRANCH_HEAD_FILE_BYTES) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return Ok(None),
        Err(e) => return Err(map_read_err(&path, e)),
    };
    let text = std::str::from_utf8(&raw).map_err(|e| {
        CoreError::InvalidDigest(format!("branch head `{}` invalid UTF-8: {e}", path.display()))
    })?;
    let digest = Blake3Hex32::parse_hex(text.trim())?;
    Ok(Some(digest))
}

/// Write `<store>/ucm-branches/<branch>.head` atomically while caller holds [`UcmBranchHeadLock`].
///
/// Fails closed with `E_UCM_BRANCH_CAS_MISMATCH` if `lock` is bound to a different store root
/// or branch.
pub fn write_ucm_branch_head_locked(
    store_dir: &Path,
    branch: &UcmBranchName,
    lock: &UcmBranchHeadLock,
    digest: &Blake3Hex32,
) -> Result<(), CoreError> {
    let resolved_root = resolve_out_dir_path(store_dir)?;
    if resolved_root != lock.store_root || branch != &lock.branch {
        return Err(CoreError::Transport(format!(
            "E_UCM_BRANCH_CAS_MISMATCH: lock witness bound to `{}` branch `{}` cannot write \
             `{}` branch `{}`",
            lock.store_root.display(),
            lock.branch.as_str(),
            resolved_root.display(),
            branch.as_str()
        )));
    }
    lock.write_head(digest)
}

/// Atomically advance `<store>/ucm-branches/<branch>.head` iff current matches `expected_prev`.
pub fn write_ucm_branch_head_cas(
    store_dir: &Path,
    branch: &UcmBranchName,
    expected_prev: Option<&Blake3Hex32>,
    next: &Blake3Hex32,
) -> Result<(), CoreError> {
    let lock = UcmBranchHeadLock::acquire(store_dir, branch)?;
    let current = read_ucm_branch_head(store_dir, branch)?;
    if current.as_ref() != expected_prev {
        let exp_s = expected_prev.map_or_else(|| "none".to_string(), Blake3Hex32::to_hex);
        let cur_s = current
            .as_ref()
            .map_or_else(|| "none".to_string(), Blake3Hex32::to_hex);
        return Err(CoreError::Transport(format!(
            "E_UCM_BRANCH_CAS_MISMATCH: branch `{}` expected={exp_s}, observed={cur_s}",
            branch.as_str()
        )));
    }
    write_ucm_branch_head_locked(store_dir, branch, &lock, next)
}

/// Open an existing `LocalOfflineStore` if `<store>/blobs` exists (symlink-safe), else `Ok(None)`.
pub fn open_existing_local_store_if_present(
    store_dir: &Path,
) -> Result<Option<LocalOfflineStore>, CoreError> {
    let resolved = resolve_out_dir_path(store_dir)?;
    reject_symlink_in_path(&resolved, true)?;
    match fs::symlink_metadata(&resolved) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(CoreError::Transport(format!(
                "stat store dir `{}`: {e}",
                resolved.display()
            )));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(CoreError::Transport(format!(
                    "store path `{}` is not a non-symlink directory",
                    resolved.display()
                )));
            }
        }
    }
    let blobs_dir = resolved.join("blobs");
    match fs::symlink_metadata(&blobs_dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(CoreError::Transport(format!(
                "stat store blobs dir `{}`: {e}",
                blobs_dir.display()
            )));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(CoreError::Transport(format!(
                    "store blobs path `{}` is not a non-symlink directory",
                    blobs_dir.display()
                )));
            }
        }
    }
    let store = LocalOfflineStore::open_existing(resolved)?;
    Ok(Some(store))
}
