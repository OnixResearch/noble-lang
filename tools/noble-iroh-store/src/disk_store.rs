#![forbid(unsafe_code)]
//! Persistent, crash-safe on-disk content-addressed blob store, doc index,
//! peer book, deterministic node identity key, and pinned-slot garbage collector.
//!
//! Strictly outside Noble's TCB. Reuses `fs_slot`'s hardened `O_NOFOLLOW` +
//! `create_new(true)` + parent-traversal/symlink rejection + temp-fsync-rename
//! durability primitives.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

use iroh::{EndpointAddr, EndpointId, SecretKey};
use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, AbiId, AuthorId, Blake3Hex32, BlobStorePort, BundleHash, CoreError,
    DocIndexEntry, DocIndexPort, DocKey, ImplBundle, VerifiedImplSlot, MAX_BUNDLE_BYTES,
};
use crate::fs_slot::{
    atomic_write_via_nofollow_temp, atomic_write_via_nofollow_temp_mode, next_atomic_write_seq,
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, write_new_nofollow_temp_mode, AtomicFsSlotTable,
    ReadRegularFileError,
};

/// Hard capacity cap on persisted blobs in `DiskBlobStore`.
pub const MAX_DISK_BLOBS: usize = 4096;
/// Hard capacity cap on persisted doc index entries in `DiskDocIndex`.
pub const MAX_DISK_DOC_ENTRIES: usize = 4096;
/// Hard capacity cap on persisted remote peers in `DiskPeerBook`.
pub const MAX_PERSISTED_PEERS: usize = 256;
/// Reserved slots in `DiskPeerBook` protected for configured seed peers (never evicted by gossip).
pub const MAX_RESERVED_SEED_PEERS: usize = 64;
/// Hard capacity cap on gossip seen/quarantine inventory entries.
pub const MAX_GOSSIP_INV_ENTRIES: usize = 1024;
/// Hard cap on `peers.json` file size (512 KiB).
pub const MAX_PEER_BOOK_BYTES: usize = 512 * 1024;
/// Hard cap on a single `.doc.json` record file size (8 KiB).
pub const MAX_DOC_RECORD_BYTES: usize = 8 * 1024;
/// Owner-only Unix file mode for `node.key`.
pub const NODE_KEY_FILE_MODE: u32 = 0o600;

const DISK_DOC_KEY_DOMAIN: &[u8] = b"noble-disk-doc/v1\0";
const MAX_NODE_KEY_FILE_BYTES: usize = 128;
const GC_LOCK_FILENAME: &str = ".gc.lock";
const MAX_GC_LOCK_BYTES: usize = 64;

fn map_read_err(path: &Path, err: ReadRegularFileError) -> CoreError {
    match err {
        ReadRegularFileError::SymlinkAttack(msg) => CoreError::Transport(msg),
        ReadRegularFileError::Other => {
            CoreError::Transport(format!("failed reading regular file `{}`", path.display()))
        }
    }
}

fn reject_symlink_dest(path: &Path) -> Result<(), CoreError> {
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

fn ensure_hardened_dir(dir: &Path) -> Result<PathBuf, CoreError> {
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
        CoreError::Transport(format!("target path `{}` has no parent directory", resolved.display()))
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

/// Validated, symlink-free on-disk directory layout for a persistent daemon node.
///
/// Layout:
/// - `<root>/blobs/`
/// - `<root>/docs/`
/// - `<root>/slots/`
/// - `<root>/peers.json`
/// - `<root>/node.key` (`0o600`)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataDirLayout {
    root_dir: PathBuf,
    blobs_dir: PathBuf,
    docs_dir: PathBuf,
    slots_dir: PathBuf,
    peers_path: PathBuf,
    node_key_path: PathBuf,
}

impl DataDirLayout {
    pub fn open(root: PathBuf) -> Result<Self, CoreError> {
        let root_dir = ensure_hardened_dir(&root)?;
        let blobs_dir = ensure_hardened_dir(&root_dir.join("blobs"))?;
        let docs_dir = ensure_hardened_dir(&root_dir.join("docs"))?;
        let slots_dir = ensure_hardened_dir(&root_dir.join("slots"))?;
        let peers_path = root_dir.join("peers.json");
        let node_key_path = root_dir.join("node.key");
        reject_symlink_dest(&peers_path)?;
        reject_symlink_dest(&node_key_path)?;
        Ok(Self {
            root_dir,
            blobs_dir,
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

/// Load the persistent `0o600` node identity key from `<data_dir>/node.key`,
/// or create it atomically if absent so `EndpointId` is stable across restarts.
pub fn load_or_create_node_secret_key(layout: &DataDirLayout) -> Result<SecretKey, CoreError> {
    verify_existing_dir_no_symlinks(layout.root_dir())?;
    let key_path = layout.node_key_path();
    match fs::symlink_metadata(key_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(CoreError::Transport(format!(
                    "node.key `{}` must be a non-symlink regular file",
                    key_path.display()
                )));
            }
            let raw = read_regular_file_nofollow(key_path, MAX_NODE_KEY_FILE_BYTES)
                .map_err(|e| map_read_err(key_path, e))?;
            let text = std::str::from_utf8(&raw)
                .map_err(|e| CoreError::Transport(format!("node.key invalid UTF-8: {e}")))?
                .trim();
            let parsed = Blake3Hex32::parse_hex(text)
                .map_err(|e| CoreError::Transport(format!("node.key invalid hex: {e}")))?;
            Ok(SecretKey::from_bytes(parsed.as_bytes()))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let key = SecretKey::generate();
            let encoded = format!("{}\n", hex::encode(key.to_bytes()));
            let seq = next_atomic_write_seq();
            let tmp_path = layout
                .root_dir()
                .join(format!(".node.key.tmp.{}.{seq}", std::process::id()));
            atomic_write_via_nofollow_temp_mode(
                &tmp_path,
                key_path,
                encoded.as_bytes(),
                Some(NODE_KEY_FILE_MODE),
            )
            .map_err(CoreError::Transport)?;
            Ok(key)
        }
        Err(e) => Err(CoreError::Transport(format!(
            "stat node.key `{}`: {e}",
            key_path.display()
        ))),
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
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.blobs_dir.display()))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| {
                CoreError::Transport(format!("lstat `{}`: {e}", path.display()))
            })?;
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
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.blobs_dir.display()))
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

        // Idempotent if already persisted and intact; inspect strictly via lstat (never follows symlinks).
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
// DiskDocIndex (implements DocIndexPort)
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

const DISK_DOC_SCHEMA: &str = "noble-disk-doc-record/v1";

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

/// Crash-safe persistent doc index under `<data_dir>/docs/`.
#[derive(Debug, Clone)]
pub struct DiskDocIndex {
    docs_dir: PathBuf,
}

impl DiskDocIndex {
    pub fn open(docs_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = ensure_hardened_dir(&docs_dir)?;
        Ok(Self { docs_dir: resolved })
    }

    pub fn docs_dir(&self) -> &Path {
        &self.docs_dir
    }

    /// Return all persisted `DocIndexEntry` records sorted canonically by record filename.
    pub fn list_all_entries(&self) -> Result<Vec<DocIndexEntry>, CoreError> {
        verify_existing_dir_no_symlinks(&self.docs_dir)?;
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(&self.docs_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.docs_dir.display()))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.docs_dir.display()))
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| {
                CoreError::Transport(format!("lstat `{}`: {e}", path.display()))
            })?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in docs dir (rejected fail-closed)",
                    path.display()
                )));
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".doc.json") {
                if files.len() >= MAX_DISK_DOC_ENTRIES {
                    return Err(CoreError::Transport(format!(
                        "disk doc index exceeds MAX_DISK_DOC_ENTRIES ({MAX_DISK_DOC_ENTRIES})"
                    )));
                }
                files.push((name, path));
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

        let mut out = Vec::new();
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
        Ok(out)
    }

    fn count_docs(&self) -> Result<usize, CoreError> {
        let mut count = 0usize;
        let read_dir = fs::read_dir(&self.docs_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.docs_dir.display()))
        })?;
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.docs_dir.display()))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if !name.starts_with('.') && name.ends_with(".doc.json") {
                count = count.saturating_add(1);
            }
        }
        Ok(count)
    }
}

impl DocIndexPort for DiskDocIndex {
    fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError> {
        verify_existing_dir_no_symlinks(&self.docs_dir)?;
        let record_id = compute_doc_record_id(&entry);
        let dest = self.docs_dir.join(format!("{record_id}.doc.json"));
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
                let existing = self.count_docs()?;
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
        let tmp_path = self.docs_dir.join(format!(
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
        let all = self.list_all_entries()?;
        let cap = max_entries.min(MAX_DISK_DOC_ENTRIES);
        let mut matched = Vec::new();
        for entry in all {
            if matched.len() >= cap {
                break;
            }
            match &entry.key {
                DocKey::Impl { abi_id: a, .. } if a == abi_id => matched.push(entry),
                DocKey::Impl { .. } | DocKey::Spec { .. } | DocKey::Contract { .. } => {}
            }
        }
        Ok(matched)
    }
}

// ---------------------------------------------------------------------------
// DiskPeerBook (bounded persistent peer table under `<data_dir>/peers.json`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PeerBookWire {
    schema: String,
    peers: Vec<EndpointAddr>,
}

const PEER_BOOK_SCHEMA: &str = "noble-world-peer-book/v1";

/// Bounded, crash-safe persistent peer book stored atomically in `<data_dir>/peers.json`.
///
/// Reserves up to `MAX_RESERVED_SEED_PEERS` slots for configured seed peers so gossip
/// discovery can never eclipse seed connectivity, and rotates oldest non-seed peers on cap.
#[derive(Debug, Clone)]
pub struct DiskPeerBook {
    peers_path: PathBuf,
    peers: BTreeMap<EndpointId, EndpointAddr>,
    seed_peers: BTreeSet<EndpointId>,
    non_seed_order: VecDeque<EndpointId>,
}

impl DiskPeerBook {
    pub fn open(peers_path: PathBuf) -> Result<Self, CoreError> {
        let parent = peers_path.parent().ok_or_else(|| {
            CoreError::Transport(format!("peers path `{}` has no parent", peers_path.display()))
        })?;
        verify_existing_dir_no_symlinks(parent)?;
        reject_symlink_dest(&peers_path)?;

        let mut peers = BTreeMap::new();
        let mut non_seed_order = VecDeque::new();
        match fs::symlink_metadata(&peers_path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CoreError::Transport(format!(
                        "peers.json `{}` must be a non-symlink regular file",
                        peers_path.display()
                    )));
                }
                let raw = read_regular_file_nofollow(&peers_path, MAX_PEER_BOOK_BYTES)
                    .map_err(|e| map_read_err(&peers_path, e))?;
                reject_duplicate_json_keys(&raw)?;
                let wire: PeerBookWire = serde_json::from_slice(&raw)
                    .map_err(|e| CoreError::MalformedJson(format!("peers.json: {e}")))?;
                let PeerBookWire {
                    schema,
                    peers: wire_peers,
                } = wire;
                if schema != PEER_BOOK_SCHEMA {
                    return Err(CoreError::MalformedJson(format!(
                        "unexpected peers.json schema `{schema}`"
                    )));
                }
                for addr in wire_peers {
                    if peers.len() >= MAX_PERSISTED_PEERS && !peers.contains_key(&addr.id) {
                        break;
                    }
                    let is_new = !peers.contains_key(&addr.id);
                    peers.insert(addr.id, addr.clone());
                    if is_new && non_seed_order.len() < MAX_PERSISTED_PEERS {
                        non_seed_order.push_back(addr.id);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat peers.json `{}`: {e}",
                    peers_path.display()
                )));
            }
        }

        Ok(Self {
            peers_path,
            peers,
            seed_peers: BTreeSet::new(),
            non_seed_order,
        })
    }

    /// Register a protected seed peer. Seed peers are never evicted by gossip intake;
    /// if the peer book is full, the oldest non-seed peer is evicted to make room.
    pub fn register_seed_peer(&mut self, addr: EndpointAddr) -> bool {
        if !self.seed_peers.contains(&addr.id) && self.seed_peers.len() >= MAX_RESERVED_SEED_PEERS {
            return false;
        }
        if !self.peers.contains_key(&addr.id) && self.peers.len() >= MAX_PERSISTED_PEERS {
            let mut evicted = false;
            while let Some(oldest) = self.non_seed_order.pop_front() {
                if !self.seed_peers.contains(&oldest) && self.peers.remove(&oldest).is_some() {
                    evicted = true;
                    break;
                }
            }
            if !evicted {
                return false;
            }
        }
        self.non_seed_order.retain(|id| *id != addr.id);
        self.seed_peers.insert(addr.id);
        self.peers.insert(addr.id, addr);
        true
    }

    /// Insert or update a direct peer address, bounded strictly by `MAX_PERSISTED_PEERS`.
    /// Preserves seed status if already registered as a seed.
    pub fn upsert_peer(&mut self, addr: EndpointAddr) -> bool {
        if let std::collections::btree_map::Entry::Occupied(mut e) = self.peers.entry(addr.id) {
            e.insert(addr);
            return true;
        }
        if self.peers.len() >= MAX_PERSISTED_PEERS {
            return false;
        }
        let id = addr.id;
        self.peers.insert(id, addr);
        if !self.seed_peers.contains(&id) && self.non_seed_order.len() < MAX_PERSISTED_PEERS {
            self.non_seed_order.push_back(id);
        }
        true
    }

    /// Insert or update a gossip-learned (non-seed) peer while strictly reserving
    /// `MAX_RESERVED_SEED_PEERS` slots for seeds and evicting the oldest non-seed peer
    /// when non-seed capacity is reached. Never evicts or downgrades a seed peer.
    pub fn upsert_learned_peer(&mut self, addr: EndpointAddr) -> bool {
        if let std::collections::btree_map::Entry::Occupied(mut e) = self.peers.entry(addr.id) {
            e.insert(addr);
            return true;
        }
        let reserved = self.seed_peers.len().max(MAX_RESERVED_SEED_PEERS);
        let max_non_seed = MAX_PERSISTED_PEERS.saturating_sub(reserved);
        if max_non_seed == 0 {
            return false;
        }
        let current_non_seed = self.peers.len().saturating_sub(self.seed_peers.len());
        if current_non_seed >= max_non_seed {
            let mut evicted = false;
            while let Some(oldest) = self.non_seed_order.pop_front() {
                if !self.seed_peers.contains(&oldest) && self.peers.remove(&oldest).is_some() {
                    evicted = true;
                    break;
                }
            }
            if !evicted {
                return false;
            }
        }
        let id = addr.id;
        self.peers.insert(id, addr);
        if self.non_seed_order.len() < MAX_PERSISTED_PEERS {
            self.non_seed_order.push_back(id);
        }
        true
    }

    /// Evict an unreachable non-seed peer from the peer book. Seed peers are never evicted.
    pub fn evict_non_seed_peer(&mut self, id: &EndpointId) -> bool {
        if self.seed_peers.contains(id) {
            return false;
        }
        if self.peers.remove(id).is_some() {
            self.non_seed_order.retain(|existing| existing != id);
            return true;
        }
        false
    }

    pub fn is_seed(&self, id: &EndpointId) -> bool {
        self.seed_peers.contains(id)
    }

    /// Atomically persist the peer book to `peers.json` via `create_new` + `O_NOFOLLOW`.
    pub fn save(&self) -> Result<(), CoreError> {
        let parent = self.peers_path.parent().ok_or_else(|| {
            CoreError::Transport(format!(
                "peers path `{}` has no parent",
                self.peers_path.display()
            ))
        })?;
        verify_existing_dir_no_symlinks(parent)?;
        reject_symlink_dest(&self.peers_path)?;

        let wire = PeerBookWire {
            schema: PEER_BOOK_SCHEMA.to_string(),
            peers: self.peers.values().cloned().collect(),
        };
        let bytes = serde_json::to_vec_pretty(&wire)
            .map_err(|e| CoreError::MalformedJson(format!("serialize peers.json: {e}")))?;
        if bytes.len() > MAX_PEER_BOOK_BYTES {
            return Err(CoreError::Transport(format!(
                "peers.json size {} exceeds MAX_PEER_BOOK_BYTES ({MAX_PEER_BOOK_BYTES})",
                bytes.len()
            )));
        }

        let seq = next_atomic_write_seq();
        let tmp_path = parent.join(format!(".peers.json.tmp.{}.{seq}", std::process::id()));
        atomic_write_via_nofollow_temp(&tmp_path, &self.peers_path, &bytes)
            .map_err(CoreError::Transport)?;
        Ok(())
    }

    pub fn peers(&self) -> Vec<EndpointAddr> {
        self.peers.values().cloned().collect()
    }

    pub fn get(&self, id: &EndpointId) -> Option<EndpointAddr> {
        self.peers.get(id).cloned()
    }

    pub fn contains(&self, id: &EndpointId) -> bool {
        self.peers.contains_key(id)
    }

    pub fn len(&self) -> usize {
        self.peers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.peers.is_empty()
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

pub(crate) fn parse_tmp_pid(name: &str) -> Option<u32> {
    let idx = name.find(".tmp.")?;
    let after = name.get(idx.saturating_add(5)..)?;
    let pid_part = after.split('.').next()?;
    pid_part.parse::<u32>().ok()
}

pub(crate) fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    if pid == std::process::id() {
        return true;
    }
    #[cfg(target_os = "linux")]
    {
        Path::new(&format!("/proc/{pid}")).exists()
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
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

    // Lockfile already exists: inspect holder PID strictly via O_NOFOLLOW.
    let existing = read_regular_file_nofollow(&lock_path, MAX_GC_LOCK_BYTES)
        .map_err(|e| map_read_err(&lock_path, e))?;
    let text = std::str::from_utf8(&existing)
        .map_err(|e| CoreError::Transport(format!("corrupt gc lockfile `{}`: {e}", lock_path.display())))?
        .trim();
    if let Ok(holder_pid) = text.parse::<u32>() {
        if is_pid_alive(holder_pid) {
            return Err(CoreError::Transport(format!(
                "gc lock `{}` is already held by live process pid {holder_pid}",
                lock_path.display()
            )));
        }
        // Stale lock left by a dead process: remove and atomically re-acquire once.
        fs::remove_file(&lock_path).map_err(|e| {
            CoreError::Transport(format!("remove stale gc lock `{}`: {e}", lock_path.display()))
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
        let entry = entry_res
            .map_err(|e| CoreError::Transport(format!("read_dir entry in `{}`: {e}", dir.display())))?;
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
///
/// Acquires an exclusive atomic `<data_dir>/.gc.lock` lockfile and skips any
/// `.tmp.<live-pid>.*` files belonging to live processes so concurrent daemon
/// atomic writes are never unlinked mid-flight.
///
/// Retains EVERY blob referenced by:
/// - any active in-memory `VerifiedImplSlot` (`active_slots`),
/// - any valid committed on-disk slot in `slot_table` (`recover_slot_dir`), or
/// - any live `DocIndexEntry` in `doc_index`.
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

    let _gc_lock = acquire_gc_lock(layout.root_dir())?;

    // 1. Collect all pinned blob hashes (wire hashes) & bundle digests (inner bundle_blake3).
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

    // 2. Sweep stale `.tmp.*` files in root, blobs, and docs directories.
    let mut reclaimed_bytes = 0u64;
    for dir in [layout.root_dir(), blob_store.blobs_dir(), doc_index.docs_dir()] {
        let (tmps, bytes) = sweep_stale_tmps_in_dir(dir)?;
        stale_tmps_deleted = stale_tmps_deleted.saturating_add(tmps);
        reclaimed_bytes = reclaimed_bytes.saturating_add(bytes);
    }

    // 3. Inspect every `.blob` file deterministically and delete only unreferenced orphans.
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
    use crate::core::{
        AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, ContractId, ImplBundleParams,
        IsaTarget, SlotTablePort, SpecId, WorldStoreSyncEngine,
    };
    use std::sync::atomic::{AtomicU64, Ordering};

    static DISK_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_data_dir(label: &str) -> PathBuf {
        let seq = DISK_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-disk-store-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    struct TestAcceptVerifier;
    impl AdmissionVerifierPort for TestAcceptVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
                bundle.abi_id().clone(),
                bundle.artifact_blake3().clone(),
                bundle.bundle_blake3().clone(),
                bundle.claimed_step_bound(),
                bundle.claimed_stack_bytes(),
                "disk-test-ok".to_string(),
            ))
        }
    }

    #[test]
    fn disk_store_persists_node_key_blobs_docs_peers_and_gcs_only_orphans() {
        let dir = temp_data_dir("persist-gc");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let key1 = load_or_create_node_secret_key(&layout).unwrap();
        let key2 = load_or_create_node_secret_key(&layout).unwrap();
        assert_eq!(key1.public(), key2.public(), "EndpointId must be deterministic across reloads");

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(layout.node_key_path()).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "node.key must be 0o600");
        }

        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).unwrap();
        let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf()).unwrap();
        let mut slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).unwrap();

        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-abi"));
        let active_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-contract")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 50,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "ok".to_string(),
        })
        .unwrap();
        let active_wire = active_bundle.to_wire_bytes().unwrap();
        let active_blob_hash = blobs.put_blob(&active_wire).unwrap();

        // Install active slot WITHOUT adding active_bundle to doc_index (proves slot-pinned retention!)
        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());
        let verifier = TestAcceptVerifier;
        engine
            .verify_and_admit_bundle(active_bundle.clone(), &verifier, &mut slots)
            .unwrap();

        // Add a second blob referenced by doc_index.
        let doc_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-contract")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 100,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "ok2".to_string(),
        })
        .unwrap();
        let doc_wire = doc_bundle.to_wire_bytes().unwrap();
        let doc_blob_hash = blobs.put_blob(&doc_wire).unwrap();
        docs.publish_entry(DocIndexEntry {
            key: doc_bundle.doc_key(),
            author: AuthorId::parse("peer-a").unwrap(),
            blob_hash: doc_blob_hash.clone(),
            claimed_len: doc_wire.len() as u64,
        })
        .unwrap();

        // Add an orphan blob NOT referenced by any slot or doc record + a stale .tmp file from a dead PID.
        let orphan_bytes = b"orphan-unreferenced-blob-payload".to_vec();
        let orphan_hash = blobs.put_blob(&orphan_bytes).unwrap();
        let stale_tmp = layout.blobs_dir().join(".stale.blob.tmp.4194305.1");
        fs::write(&stale_tmp, b"partial-tmp").unwrap();

        // Save peer book and reload.
        let mut peer_book = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();
        let fake_peer = EndpointAddr::new(SecretKey::generate().public());
        assert!(peer_book.upsert_peer(fake_peer.clone()));
        peer_book.save().unwrap();

        // Simulate restart: reopen all handles from disk!
        drop(slots);
        let layout2 = DataDirLayout::open(dir.clone()).unwrap();
        let blobs2 = DiskBlobStore::open(layout2.blobs_dir().to_path_buf()).unwrap();
        let docs2 = DiskDocIndex::open(layout2.docs_dir().to_path_buf()).unwrap();
        let slots2 = AtomicFsSlotTable::new(layout2.slots_dir().to_path_buf()).unwrap();
        let peer_book2 = DiskPeerBook::open(layout2.peers_path().to_path_buf()).unwrap();

        assert_eq!(peer_book2.len(), 1);
        assert!(peer_book2.contains(&fake_peer.id));
        assert_eq!(docs2.list_impls_for_abi(&abi_id, 16).unwrap().len(), 1);

        let gc = gc_unreferenced_blobs(&layout2, &blobs2, &docs2, &slots2, &slots2.list_slots())
            .unwrap();
        assert_eq!(gc.retained_blobs, 2, "must retain slot-pinned + doc-pinned blobs");
        assert_eq!(gc.deleted_blobs, 1, "must delete only the orphan blob");
        assert_eq!(gc.stale_tmps_deleted, 1, "must delete stale tmp");
        assert_eq!(
            gc.reclaimed_bytes,
            (orphan_bytes.len() as u64) + (b"partial-tmp".len() as u64)
        );
        assert!(blobs2.contains_blob(&active_blob_hash).unwrap());
        assert!(blobs2.contains_blob(&doc_blob_hash).unwrap());
        assert!(!blobs2.contains_blob(&orphan_hash).unwrap());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn gc_lock_blocks_concurrent_gc_and_preserves_live_pid_tmp_files() {
        let dir = temp_data_dir("gc-lock-live-tmp");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).unwrap();
        let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf()).unwrap();
        let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).unwrap();

        let live_tmp = layout
            .blobs_dir()
            .join(format!(".inflight.blob.tmp.{}.77", std::process::id()));
        let dead_tmp = layout.blobs_dir().join(".stale.blob.tmp.4194305.88");
        fs::write(&live_tmp, b"live-in-flight").unwrap();
        fs::write(&dead_tmp, b"dead-process-tmp").unwrap();

        // Simulate concurrent live GC holder via `.gc.lock` containing our live PID.
        let lock_path = layout.root_dir().join(".gc.lock");
        fs::write(&lock_path, format!("{}\n", std::process::id())).unwrap();
        let locked_err = gc_unreferenced_blobs(&layout, &blobs, &docs, &slots, &[]).unwrap_err();
        assert!(
            locked_err.to_string().contains("already held by live process"),
            "expected live gc lock rejection, got: {locked_err}"
        );
        // Remove live lock and verify stale lock recovery + live-PID tmp preservation.
        fs::remove_file(&lock_path).unwrap();
        fs::write(&lock_path, "4194305\n").unwrap();

        let gc = gc_unreferenced_blobs(&layout, &blobs, &docs, &slots, &[]).unwrap();
        assert_eq!(gc.stale_tmps_deleted, 1, "must sweep only dead-PID tmp");
        assert!(live_tmp.exists(), "live-PID in-flight tmp must NOT be unlinked by GC");
        assert!(!dead_tmp.exists(), "dead-PID stale tmp must be removed");
        assert!(!lock_path.exists(), "GC lockfile must be cleaned up on drop");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_file_atomic_nofollow_and_peer_book_seed_reservation_hardening() {
        let dir = temp_data_dir("atomic-nofollow-seed-book");
        let layout = DataDirLayout::open(dir.clone()).unwrap();
        let status_path = dir.join("status.json");
        write_file_atomic_nofollow(&status_path, br#"{"status":"ok"}"#).unwrap();
        assert_eq!(fs::read_to_string(&status_path).unwrap(), r#"{"status":"ok"}"#);

        #[cfg(unix)]
        {
            let target = dir.join("real-target.txt");
            fs::write(&target, b"untouched").unwrap();
            let symlink_status = dir.join("symlink-status.json");
            std::os::unix::fs::symlink(&target, &symlink_status).unwrap();
            assert!(
                write_file_atomic_nofollow(&symlink_status, br#"{"pwned":true}"#).is_err(),
                "symlink destination MUST fail closed"
            );
            assert_eq!(fs::read(&target).unwrap(), b"untouched");
        }

        // Seed-peer reservation: flooding 300 gossip-learned peers can never evict seed peers.
        let mut book = DiskPeerBook::open(layout.peers_path().to_path_buf()).unwrap();
        let seed_a = EndpointAddr::new(SecretKey::generate().public());
        let seed_b = EndpointAddr::new(SecretKey::generate().public());
        assert!(book.register_seed_peer(seed_a.clone()));
        assert!(book.register_seed_peer(seed_b.clone()));
        for _ in 0..300 {
            let learned = EndpointAddr::new(SecretKey::generate().public());
            assert!(book.upsert_learned_peer(learned));
        }
        assert!(book.contains(&seed_a.id), "seed A must survive non-seed flood");
        assert!(book.contains(&seed_b.id), "seed B must survive non-seed flood");
        assert!(book.is_seed(&seed_a.id));
        assert!(!book.evict_non_seed_peer(&seed_a.id), "seed peers must never be evicted");
        assert!(book.len() <= MAX_PERSISTED_PEERS);

        let _ = fs::remove_dir_all(&dir);
    }
}
