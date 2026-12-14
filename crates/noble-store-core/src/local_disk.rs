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
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, validate_and_bind_linked_layout, AbiId, AuthorId, Blake3Hex32,
    BlobStorePort, BundleHash, ContractEntry, ContractId, CoreError, DocIndexEntry, DocIndexPort,
    DocKey, ImplBundle, ImplCandidateRef, LinkedLayoutSpec, ProofContextId, SemanticMatchQuery,
    SpecId, SwImportIdHex, TextHash, VerifiedImplSlot, MAX_BUNDLE_BYTES, MAX_CONTRACT_ENTRY_BYTES,
};
use crate::fs_slot::{
    atomic_write_via_nofollow_temp, is_pid_alive, next_atomic_write_seq, parse_tmp_pid,
    persist_verified_slot_to_dir, read_regular_file_nofollow, reject_symlink_in_path,
    resolve_out_dir_path, verify_existing_dir_no_symlinks, write_new_nofollow_temp_mode,
    AtomicFsSlotTable, ReadRegularFileError,
};
use crate::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};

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

const DISK_DOC_KEY_DOMAIN: &[u8] = b"noble-disk-doc/v1\0";
const IMPL_CANDIDATE_KEY_DOMAIN: &[u8] = b"noble-impl-candidate/v1\0";
const GC_LOCK_FILENAME: &str = ".gc.lock";
const MAX_GC_LOCK_BYTES: usize = 64;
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
    let verified_parent = ensure_hardened_dir(parent)?;
    let file_name = resolved
        .file_name()
        .ok_or_else(|| {
            CoreError::Transport(format!("target path `{}` has no file name", resolved.display()))
        })?
        .to_string_lossy()
        .into_owned();
    let dest = verified_parent.join(&file_name);
    reject_symlink_dest(&dest)?;
    let seq = next_atomic_write_seq();
    let tmp_path = verified_parent.join(format!(
        ".{file_name}.tmp.{}.{seq}",
        std::process::id()
    ));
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
                if meta.file_type().is_symlink() {
                    return Err(CoreError::Transport(format!(
                        "blob `{}` is a symlink (rejected fail-closed)",
                        path.display()
                    )));
                }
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
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in blobs dir (rejected fail-closed)",
                    path.display()
                )));
            }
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
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(CoreError::BundleTooLarge {
                actual: bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let hash = BundleHash::of_bytes(bytes);
        let dest = self.blob_path(&hash);
        reject_symlink_dest(&dest)?;

        match fs::symlink_metadata(&dest) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "blob destination `{}` must be a non-symlink regular file",
                        dest.display()
                    )));
                }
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
        verify_existing_dir_no_symlinks(&self.blobs_dir)?;
        let capped = max_bytes.min(MAX_BUNDLE_BYTES);
        let path = self.blob_path(hash);
        let bytes = read_regular_file_nofollow(&path, capped).map_err(|e| map_read_err(&path, e))?;
        let actual = BundleHash::of_bytes(&bytes);
        if &actual != hash {
            return Err(CoreError::BundleHashMismatch {
                expected: hash.to_hex(),
                actual: actual.to_hex(),
            });
        }
        Ok(bytes)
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
}

impl DiskDocIndex {
    /// Open using a single root `docs_dir` (creating `contract/` and `impl/` siblings if opened
    /// via `open_from_layout`, or subdirectories under `docs_dir` when opened standalone).
    pub fn open(docs_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = ensure_hardened_dir(&docs_dir)?;
        let contract_dir = ensure_hardened_dir(&resolved.join("contract"))?;
        let impl_dir = ensure_hardened_dir(&resolved.join("impl"))?;
        Ok(Self {
            docs_dir: resolved,
            contract_dir,
            impl_dir,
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

    fn read_doc_files_in_dir(
        dir: &Path,
        out: &mut Vec<DocIndexEntry>,
    ) -> Result<(), CoreError> {
        verify_existing_dir_no_symlinks(dir)?;
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(dir)
            .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display()))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| CoreError::Transport(format!("lstat `{}`: {e}", path.display())))?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in docs dir (rejected fail-closed)",
                    path.display()
                )));
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".doc.json") && meta.is_file() {
                if out.len().saturating_add(files.len()) >= MAX_DISK_DOC_ENTRIES {
                    return Err(CoreError::Transport(format!(
                        "disk doc index exceeds MAX_DISK_DOC_ENTRIES ({MAX_DISK_DOC_ENTRIES})"
                    )));
                }
                files.push((name, path));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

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
        let target_dir = self.target_dir_for_key(&entry.key);
        verify_existing_dir_no_symlinks(target_dir)?;
        let record_id = compute_doc_record_id(&entry);
        let dest = target_dir.join(format!("{record_id}.doc.json"));
        reject_symlink_dest(&dest)?;

        match fs::symlink_metadata(&dest) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "doc destination `{}` must be a non-symlink regular file",
                        dest.display()
                    )));
                }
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
        let mut impls = Vec::new();
        Self::read_doc_files_in_dir(&self.impl_dir, &mut impls)?;
        // Also scan legacy flat `docs_dir` for backward compatibility if any records sit there.
        Self::read_doc_files_in_dir(&self.docs_dir, &mut impls)?;
        let cap = max_entries.min(MAX_DISK_DOC_ENTRIES);
        let mut matched = Vec::new();
        for entry in impls {
            if matched.len() >= cap {
                break;
            }
            match &entry.key {
                DocKey::Impl {
                    abi_id: a,
                    artifact_blake3: _,
                } if a == abi_id => matched.push(entry),
                DocKey::Impl {
                    abi_id: _,
                    artifact_blake3: _,
                }
                | DocKey::Spec { spec_id: _ }
                | DocKey::Contract {
                    spec_id: _,
                    contract_id: _,
                } => {}
            }
        }
        Ok(matched)
    }

    fn list_contracts_for_spec(
        &self,
        spec_id: &SpecId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        let mut contracts = Vec::new();
        Self::read_doc_files_in_dir(&self.contract_dir, &mut contracts)?;
        let cap = max_entries.min(MAX_DISK_DOC_ENTRIES);
        let mut matched = Vec::new();
        for entry in contracts {
            if matched.len() >= cap {
                break;
            }
            match &entry.key {
                DocKey::Contract {
                    spec_id: s,
                    contract_id: _,
                } if s == spec_id => matched.push(entry),
                DocKey::Contract {
                    spec_id: _,
                    contract_id: _,
                }
                | DocKey::Spec { spec_id: _ }
                | DocKey::Impl {
                    abi_id: _,
                    artifact_blake3: _,
                } => {}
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
        verify_existing_dir_no_symlinks(self.layout.contract_dir())?;
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(self.layout.contract_dir()).map_err(|e| {
            CoreError::Transport(format!(
                "read_dir `{}`: {e}",
                self.layout.contract_dir().display()
            ))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!(
                    "read_dir entry in `{}`: {e}",
                    self.layout.contract_dir().display()
                ))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| CoreError::Transport(format!("lstat `{}`: {e}", path.display())))?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in contract dir (rejected fail-closed)",
                    path.display()
                )));
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".contract.json") && meta.is_file() {
                if files.len() >= MAX_DISK_CONTRACTS {
                    return Err(CoreError::Transport(format!(
                        "contract dir exceeds MAX_DISK_CONTRACTS ({MAX_DISK_CONTRACTS})"
                    )));
                }
                files.push((name, path));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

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
        verify_existing_dir_no_symlinks(self.layout.impl_dir())?;
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(self.layout.impl_dir()).map_err(|e| {
            CoreError::Transport(format!(
                "read_dir `{}`: {e}",
                self.layout.impl_dir().display()
            ))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!(
                    "read_dir entry in `{}`: {e}",
                    self.layout.impl_dir().display()
                ))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| CoreError::Transport(format!("lstat `{}`: {e}", path.display())))?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in impl dir (rejected fail-closed)",
                    path.display()
                )));
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".candidate.json") && meta.is_file() {
                if files.len() >= MAX_DISK_IMPL_CANDIDATES {
                    return Err(CoreError::Transport(format!(
                        "impl dir exceeds MAX_DISK_IMPL_CANDIDATES ({MAX_DISK_IMPL_CANDIDATES})"
                    )));
                }
                files.push((name, path));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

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
            if &existing == entry {
                return Ok(());
            }
            return Err(StoreError::ContractAlreadyFrozenConflict {
                contract_id: entry.contract_id().clone(),
                existing_blake3: existing.entry_blake3().clone(),
                incoming_blake3: entry.entry_blake3().clone(),
            });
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
                    if prev != &entry {
                        return Err(StoreError::ContractAlreadyFrozenConflict {
                            contract_id: contract_id.clone(),
                            existing_blake3: prev.entry_blake3().clone(),
                            incoming_blake3: entry.entry_blake3().clone(),
                        });
                    }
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
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let actual = Blake3Hex32::of_bytes(bytes);
        if &actual != expected_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_digest.clone(),
                actual,
            });
        }
        let stored = self.blobs.put_blob(bytes)?;
        if stored.as_digest() != expected_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_digest.clone(),
                actual: stored.as_digest().clone(),
            });
        }
        Ok(())
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        let hash = BundleHash::from_digest(digest.clone());
        if !self.blobs.contains_blob(&hash)? {
            return Ok(None);
        }
        let bytes = self.blobs.get_blob(&hash, MAX_BUNDLE_BYTES)?;
        let actual = Blake3Hex32::of_bytes(&bytes);
        if &actual != digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: digest.clone(),
                actual,
            });
        }
        Ok(Some(bytes))
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(self.active_slots.get(abi_id).cloned())
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        let actual = Blake3Hex32::of_bytes(slot.artifact_bytes());
        if &actual != slot.artifact_blake3() {
            return Err(StoreError::BlobDigestMismatch {
                expected: slot.artifact_blake3().clone(),
                actual,
            });
        }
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

struct GcLockGuard {
    lock_path: PathBuf,
}

impl Drop for GcLockGuard {
    fn drop(&mut self) {
        match fs::remove_file(&self.lock_path) {
            Ok(()) | Err(_) => {}
        }
    }
}

fn acquire_gc_lock(root_dir: &Path) -> Result<GcLockGuard, CoreError> {
    verify_existing_dir_no_symlinks(root_dir)?;
    let lock_path = root_dir.join(GC_LOCK_FILENAME);
    reject_symlink_dest(&lock_path)?;
    let payload = format!("{}\n", std::process::id());
    if write_new_nofollow_temp_mode(&lock_path, payload.as_bytes(), Some(0o600)).is_ok() {
        return Ok(GcLockGuard { lock_path });
    }

    let existing = read_regular_file_nofollow(&lock_path, MAX_GC_LOCK_BYTES)
        .map_err(|e| map_read_err(&lock_path, e))?;
    let text = std::str::from_utf8(&existing)
        .map_err(|e| {
            CoreError::Transport(format!("corrupt gc lockfile `{}`: {e}", lock_path.display()))
        })?
        .trim();
    if let Ok(holder_pid) = text.parse::<u32>() {
        if is_pid_alive(holder_pid) {
            return Err(CoreError::Transport(format!(
                "gc lock `{}` is already held by live process pid {holder_pid}",
                lock_path.display()
            )));
        }
        fs::remove_file(&lock_path).map_err(|e| {
            CoreError::Transport(format!(
                "remove stale gc lock `{}`: {e}",
                lock_path.display()
            ))
        })?;
        write_new_nofollow_temp_mode(&lock_path, payload.as_bytes(), Some(0o600))
            .map_err(CoreError::Transport)?;
        return Ok(GcLockGuard { lock_path });
    }

    Err(CoreError::Transport(format!(
        "gc lock `{}` exists with invalid holder metadata (refusing concurrent GC)",
        lock_path.display()
    )))
}

fn sweep_stale_tmps_in_dir(dir: &Path) -> Result<(usize, u64), CoreError> {
    verify_existing_dir_no_symlinks(dir)?;
    let mut deleted = 0usize;
    let mut reclaimed = 0u64;
    let read_dir = fs::read_dir(dir)
        .map_err(|e| CoreError::Transport(format!("read_dir `{}`: {e}", dir.display())))?;
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| {
            CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display()))
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| CoreError::Transport(format!("lstat `{}`: {e}", path.display())))?;
        if meta.file_type().is_symlink() {
            return Err(CoreError::Transport(format!(
                "symlink `{}` found during GC sweep (rejected fail-closed)",
                path.display()
            )));
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') && name.contains(".tmp.") && meta.is_file() {
            if let Some(pid) = parse_tmp_pid(&name) {
                if is_pid_alive(pid) {
                    continue;
                }
            }
            let file_len = meta.len();
            fs::remove_file(&path).map_err(|e| {
                CoreError::Transport(format!("remove stale tmp `{}`: {e}", path.display()))
            })?;
            deleted = deleted.saturating_add(1);
            reclaimed = reclaimed.saturating_add(file_len);
        }
    }
    Ok((deleted, reclaimed))
}

/// Garbage-collect unreferenced/orphan blobs and stale `.tmp.*` files safely.
pub fn gc_unreferenced_blobs(
    layout: &DataDirLayout,
    blob_store: &DiskBlobStore,
    doc_index: &DiskDocIndex,
    slot_table: &AtomicFsSlotTable,
    active_slots: &[VerifiedImplSlot],
) -> Result<GcReport, CoreError> {
    verify_existing_dir_no_symlinks(layout.root_dir())?;
    verify_existing_dir_no_symlinks(blob_store.blobs_dir())?;
    verify_existing_dir_no_symlinks(doc_index.docs_dir())?;
    verify_existing_dir_no_symlinks(doc_index.contract_dir())?;
    verify_existing_dir_no_symlinks(doc_index.impl_dir())?;

    let _gc_lock = acquire_gc_lock(layout.root_dir())?;

    let mut pinned_blob_hashes: BTreeSet<BundleHash> = BTreeSet::new();
    let mut pinned_bundle_digests: BTreeSet<BundleHash> = BTreeSet::new();
    let mut pinned_slot_keys: BTreeSet<(AbiId, Blake3Hex32)> = BTreeSet::new();

    for entry in doc_index.list_all_entries()? {
        pinned_blob_hashes.insert(entry.blob_hash);
    }

    for slot in active_slots {
        pinned_bundle_digests.insert(slot.bundle_blake3().clone());
        pinned_slot_keys.insert((slot.abi_id().clone(), slot.artifact_blake3().clone()));
    }

    let recovery = slot_table.recover_slot_dir()?;
    let mut stale_tmps_deleted = recovery.orphan_tmps_removed;
    for committed in recovery.valid_committed_slots {
        pinned_bundle_digests.insert(committed.bundle_blake3);
        pinned_slot_keys.insert((committed.abi_id, committed.artifact_blake3));
    }

    let mut reclaimed_bytes = 0u64;
    for dir in [
        layout.root_dir(),
        blob_store.blobs_dir(),
        doc_index.docs_dir(),
        doc_index.contract_dir(),
        doc_index.impl_dir(),
    ] {
        let (tmps, bytes) = sweep_stale_tmps_in_dir(dir)?;
        stale_tmps_deleted = stale_tmps_deleted.saturating_add(tmps);
        reclaimed_bytes = reclaimed_bytes.saturating_add(bytes);
    }

    let mut retained_blobs = 0usize;
    let mut deleted_blobs = 0usize;
    let blob_hashes = blob_store.list_blob_hashes()?;

    for hash in blob_hashes {
        let path = blob_store.blob_path(&hash);
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| CoreError::Transport(format!("lstat blob `{}`: {e}", path.display())))?;
        if meta.file_type().is_symlink() {
            return Err(CoreError::Transport(format!(
                "symlink blob `{}` found during GC (rejected fail-closed)",
                path.display()
            )));
        }

        let mut is_pinned = pinned_blob_hashes.contains(&hash);
        if !is_pinned && (!pinned_bundle_digests.is_empty() || !pinned_slot_keys.is_empty()) {
            if let Ok(raw) = read_regular_file_nofollow(&path, MAX_BUNDLE_BYTES) {
                if let Ok(bundle) = ImplBundle::from_wire_bytes(&raw) {
                    if pinned_bundle_digests.contains(bundle.bundle_blake3())
                        || pinned_slot_keys
                            .contains(&(bundle.abi_id().clone(), bundle.artifact_blake3().clone()))
                    {
                        is_pinned = true;
                    }
                }
            }
        }

        if is_pinned {
            retained_blobs = retained_blobs.saturating_add(1);
        } else {
            let file_len = meta.len();
            fs::remove_file(&path).map_err(|e| {
                CoreError::Transport(format!("delete orphan blob `{}`: {e}", path.display()))
            })?;
            deleted_blobs = deleted_blobs.saturating_add(1);
            reclaimed_bytes = reclaimed_bytes.saturating_add(file_len);
        }
    }

    Ok(GcReport {
        retained_blobs,
        deleted_blobs,
        stale_tmps_deleted,
        reclaimed_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        LeakagePolicyEvidence, LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile,
        ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption,
        TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };

    use crate::core::{
        AdmissionReceipt, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
        ContractEntryParams, ImplBundleParams, IsaTarget, PeakStackBinding, SelectionBasis,
        SlotSelectionPolicy, SwapOutcome,
    };
    use crate::storage_port::ZeroTrustSlotController;

    static DISK_PORT_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_store_dir(label: &str) -> PathBuf {
        let seq = DISK_PORT_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-store-port-disk-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn mint_disk_receipt(
        bundle: &ImplBundle,
        steps: u64,
        stack_bytes: u64,
    ) -> AdmissionReceipt {
        let checker = *blake3::hash(b"disk-slot-port-checker/v1").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        let const_dom = InputDomain::new("const", BTreeMap::new()).expect("domain");
        let step_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            const_dom.clone(),
            BoundExpr::Const(steps),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "DiskPort.step",
        )
        .expect("step bound");
        let stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes,
            const_dom,
            BoundExpr::Const(stack_bytes),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "DiskPort.stack",
        )
        .expect("stack bound");
        let thm = |n: &str| {
            TheoremRef::new("DiskPort", n, *blake3::hash(n.as_bytes()).as_bytes()).expect("thm")
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let art_bytes = *bundle.artifact_blake3().as_bytes();
        let stmt = *blake3::hash(&[spec_bytes.as_slice(), art_bytes.as_slice()].concat()).as_bytes();
        let auth = policy.mint_verified_authority(stmt).expect("authority");
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "disk_port_kernel".to_string(),
                artifact_blake3: art_bytes,
                source_ssa_blake3: *blake3::hash(b"disk_port_ssa").as_bytes(),
                spec_id: Some(spec_bytes),
                checker_digest: checker,
                statement_authority: auth,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("frame")),
                    private_frame_extent: PropertyStatus::Established(thm("priv")),
                    stack_safety: PropertyStatus::Established(thm("stack")),
                    return_slot_integrity: PropertyStatus::Established(thm("retslot")),
                    region_frame_disjointness: PropertyStatus::Established(thm("disj")),
                    stack_bound: PropertyStatus::Established(stack_bound.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_bound),
                access_safety: PropertyStatus::Established(thm("access")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: Some(LeakagePolicyEvidence {
                    policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                    theorem_ref: thm("ct"),
                }),
            },
        )
        .expect("evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::SecretHandlingExecution)
            .expect("authorize");
        let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat diskPort".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStackSWLinkedCalleeInclusiveFn", stack_bytes)
                .expect("peak stack"),
            transitive_deps: Vec::new(),
        })
        .expect("callee binding");
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_bound,
                callee_binding,
                checker_summary: "disk-port-certified".to_string(),
            },
        )
        .expect("receipt")
    }

    #[test]
    fn local_offline_store_implements_slot_storage_port_with_controller() {
        let root = temp_store_dir("controller-e2e");
        let store = LocalOfflineStore::open(root.clone()).expect("open local store");

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-port-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-port-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-port-abi"));
        let contract = ContractEntry::build(ContractEntryParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            sw_import_id: SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"disk-port-sw")),
            proof_context_id: ProofContextId::from_digest(Blake3Hex32::of_bytes(b"disk-port-ctx")),
            isa_required: IsaTarget::X86_64Baseline,
            max_stack_bytes: 256,
            required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
        })
        .expect("contract");

        let mut policy = SlotSelectionPolicy::with_stack_limit(256);
        policy.required_contract_id = Some(contract_id.clone());
        policy.required_abi_id = Some(abi_id.clone());
        policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);

        let mut controller = ZeroTrustSlotController::with_default_layout(store, policy);
        controller.freeze_contract(&contract).expect("freeze contract on disk");
        assert_eq!(
            controller.get_contract(&contract_id).expect("read frozen contract"),
            Some(contract)
        );

        // Tampered blob rejected fail-closed before touching disk.
        let blob_bytes = b"verified-disk-blob".to_vec();
        let blob_digest = Blake3Hex32::of_bytes(&blob_bytes);
        let err = controller
            .store_blob_verified(&blob_digest, b"tampered-disk-blob")
            .expect_err("tampered blob must fail closed");
        assert!(matches!(
            err,
            StoreError::BlobDigestMismatch {
                expected: _,
                actual: _,
            }
        ));
        assert_eq!(controller.load_blob(&blob_digest).expect("not stored"), None);

        // Admit impl_v1 (100 steps) then hot-swap to impl_v2 (40 steps).
        let v1_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 100,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x90u8; 20],
            witness_payload: "v1".to_string(),
        })
        .expect("v1 bundle");
        let v1_rcpt = mint_disk_receipt(&v1_bundle, 100, 128);
        let out_v1 = controller
            .admit_verified_bundle(v1_bundle, v1_rcpt, None)
            .expect("install v1");
        assert!(matches!(
            out_v1,
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3: _,
                artifact_len: 20,
                proven_step_bound_at_min: 100,
                proven_stack_bytes: 128,
                installed_receipt: _,
            }
        ));

        let v2_bytes = vec![0xc3u8; 12];
        let v2_bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 40,
            claimed_stack_bytes: 96,
            artifact_bytes: v2_bytes.clone(),
            witness_payload: "v2".to_string(),
        })
        .expect("v2 bundle");
        let v2_art = v2_bundle.artifact_blake3().clone();
        let v2_rcpt = mint_disk_receipt(&v2_bundle, 40, 96);
        let out_v2 = controller
            .admit_verified_bundle(v2_bundle, v2_rcpt, None)
            .expect("hot-swap v2");
        assert!(matches!(
            out_v2,
            SwapOutcome::HotSwapped {
                abi_id: _,
                previous_artifact: _,
                previous_artifact_len: 20,
                new_artifact: _,
                new_artifact_len: 12,
                basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
                installed_receipt: _,
            }
        ));

        // Verify disk blob & crash-recovery slot integrity via AtomicFsSlotTable!
        assert_eq!(
            controller.load_blob(&v2_art).expect("load v2 blob"),
            Some(v2_bytes)
        );
        let slots_dir = controller.storage().layout().slots_dir().to_path_buf();
        let recovery = AtomicFsSlotTable::new(slots_dir)
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover slot dir");
        assert_eq!(recovery.torn_slot_files.len(), 0);
        assert_eq!(recovery.valid_committed_slots.len(), 1);
        assert_eq!(recovery.valid_committed_slots[0].abi_id, abi_id);
        assert_eq!(recovery.valid_committed_slots[0].artifact_blake3, v2_art);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn local_offline_store_commit_slot_atomic_enforces_and_persists_slot_layout() {
        use noble_verify_core::pilot_binding::HintFragment;

        let root = temp_store_dir("slot-layout-enforced");
        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-abi"));

        let valid_bytes = vec![0x90u8; 16];
        let strict_layout = LinkedLayoutSpec {
            image_capacity_bytes: 32,
            required_alignment: 16,
            reserved_peer_intervals: vec![(32, 64)],
            optional_fragments: Some((
                vec![HintFragment {
                    offset: 0,
                    len: valid_bytes.len() as u64,
                    bytes: valid_bytes.clone(),
                    jump_targets: Vec::new(),
                }],
                0,
            )),
        };

        let mut store = LocalOfflineStore::open_with_slot_layout(root.clone(), strict_layout.clone())
            .expect("open local store with strict slot layout");
        assert_eq!(store.slot_layout(), &strict_layout);

        // 1) Oversized slot (> image_capacity_bytes = 32) rejected fail-closed by commit_slot_atomic.
        let oversized_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 50,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x90u8; 40],
            witness_payload: "oversized".to_string(),
        })
        .expect("oversized bundle");
        let oversized_rcpt = mint_disk_receipt(&oversized_bundle, 50, 64);
        let oversized_slot =
            VerifiedImplSlot::admit(oversized_bundle, oversized_rcpt, None).expect("admit oversized");
        let err_cap = store
            .commit_slot_atomic(oversized_slot)
            .expect_err("oversized slot must fail closed against configured slot_layout");
        assert!(matches!(
            err_cap,
            StoreError::Core(CoreError::LayoutValidationFailed {
                code: _,
                message: _,
            })
        ));

        // 2) Same-length slot whose bytes violate optional_fragments is rejected fail-closed.
        let wrong_frag_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 50,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0xc3u8; 16],
            witness_payload: "wrong-frag".to_string(),
        })
        .expect("wrong frag bundle");
        let wrong_frag_rcpt = mint_disk_receipt(&wrong_frag_bundle, 50, 64);
        let wrong_frag_slot = VerifiedImplSlot::admit(wrong_frag_bundle, wrong_frag_rcpt, None)
            .expect("admit wrong frag");
        let err_frag = store
            .commit_slot_atomic(wrong_frag_slot)
            .expect_err("fragment-mismatched slot must fail closed against configured slot_layout");
        assert!(matches!(
            err_frag,
            StoreError::Core(CoreError::LayoutValidationFailed {
                code: _,
                message: _,
            })
        ));

        // Verify zero slot files leaked onto disk after rejected commits.
        let empty_recovery = AtomicFsSlotTable::new(store.layout().slots_dir().to_path_buf())
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover empty slot dir");
        assert_eq!(empty_recovery.valid_committed_slots.len(), 0);
        assert_eq!(empty_recovery.torn_slot_files.len(), 0);

        // 3) Valid slot satisfying strict_layout commits cleanly through ZeroTrustSlotController,
        //    and disk recovery preserves the exact layout_binding_blake3 + slot_receipt_blake3
        //    bound to `strict_layout` (distinct from a permissive `optional_fragments: None` layout).
        let mut policy = SlotSelectionPolicy::with_stack_limit(256);
        policy.required_contract_id = Some(contract_id.clone());
        policy.required_abi_id = Some(abi_id.clone());
        policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);

        let mut controller = ZeroTrustSlotController::new(store, policy, strict_layout.clone());
        let valid_bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 40,
            claimed_stack_bytes: 64,
            artifact_bytes: valid_bytes,
            witness_payload: "valid-strict-layout".to_string(),
        })
        .expect("valid bundle");
        let valid_rcpt = mint_disk_receipt(&valid_bundle, 40, 64);
        let reference_slot = VerifiedImplSlot::admit(valid_bundle.clone(), valid_rcpt.clone(), None)
            .expect("reference slot");
        let permissive_receipt = validate_and_bind_linked_layout(
            &reference_slot,
            &LinkedLayoutSpec::default_for_offline_slot(),
        )
        .expect("permissive reference receipt");

        let outcome = controller
            .admit_verified_bundle(valid_bundle, valid_rcpt, None)
            .expect("install valid slot under strict layout");
        assert!(matches!(
            outcome,
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3: _,
                artifact_len: 16,
                proven_step_bound_at_min: 40,
                proven_stack_bytes: 64,
                installed_receipt: _,
            }
        ));
        let controller_receipt = controller
            .current_receipt(&abi_id)
            .expect("controller receipt installed");

        let slots_dir = controller.storage().layout().slots_dir().to_path_buf();
        let recovery = AtomicFsSlotTable::new(slots_dir)
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover committed slot");
        assert_eq!(recovery.torn_slot_files.len(), 0);
        assert_eq!(recovery.valid_committed_slots.len(), 1);
        let recovered = &recovery.valid_committed_slots[0];
        assert_eq!(
            &recovered.layout_binding_blake3,
            controller_receipt.layout_binding_blake3()
        );
        assert_eq!(
            &recovered.slot_receipt_blake3,
            controller_receipt.slot_receipt_blake3()
        );
        assert_ne!(
            &recovered.layout_binding_blake3,
            permissive_receipt.layout_binding_blake3()
        );
        assert_ne!(
            &recovered.slot_receipt_blake3,
            permissive_receipt.slot_receipt_blake3()
        );

        let _ = fs::remove_dir_all(&root);
    }
}
