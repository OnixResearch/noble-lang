#![forbid(unsafe_code)]
//! Network-adapter persistence (`DiskPeerBook` + `load_or_create_node_secret_key`) for
//! `noble-iroh-store`, re-exporting all offline local persistence (`DataDirLayout`,
//! `DiskBlobStore`, `DiskDocIndex`, `gc_unreferenced_blobs`, `write_file_atomic_nofollow`)
//! from `noble-store-core::local_disk`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
use std::path::PathBuf;
use std::sync::atomic::{compiler_fence, Ordering};

use iroh::{EndpointAddr, EndpointId, SecretKey};
use serde::{Deserialize, Serialize};

pub use noble_store_core::local_disk::{
    gc_unreferenced_blobs, write_file_atomic_nofollow, DataDirLayout, DiskBlobStore, DiskDocIndex,
    GcReport, LocalOfflineStore, MAX_DISK_BLOBS, MAX_DISK_DOC_ENTRIES, MAX_DOC_RECORD_BYTES,
};

use crate::core::{reject_duplicate_json_keys, Blake3Hex32, CoreError};
use crate::fs_slot::{
    atomic_write_via_nofollow_temp, atomic_write_via_nofollow_temp_mode, next_atomic_write_seq,
    read_regular_file_nofollow, verify_existing_dir_no_symlinks,
};
use noble_store_core::local_disk::{map_read_err, reject_symlink_dest};

/// Hard capacity cap on persisted remote peers in `DiskPeerBook`.
pub const MAX_PERSISTED_PEERS: usize = 256;
/// Reserved slots in `DiskPeerBook` protected for configured seed peers (never evicted by gossip).
pub const MAX_RESERVED_SEED_PEERS: usize = 64;
/// Hard capacity cap on gossip seen/quarantine inventory entries.
pub const MAX_GOSSIP_INV_ENTRIES: usize = 1024;
/// Hard cap on `peers.json` file size (512 KiB).
pub const MAX_PEER_BOOK_BYTES: usize = 512 * 1024;
/// Owner-only Unix file mode for `node.key`.
pub const NODE_KEY_FILE_MODE: u32 = 0o600;

const MAX_NODE_KEY_FILE_BYTES: usize = 128;
const PEER_BOOK_SCHEMA: &str = "noble-world-peer-book/v1";

struct ZeroizingBytes(Vec<u8>);

impl Drop for ZeroizingBytes {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(self.0.as_slice());
        compiler_fence(Ordering::SeqCst);
    }
}

struct ZeroizingKey([u8; 32]);

impl Drop for ZeroizingKey {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(&self.0);
        compiler_fence(Ordering::SeqCst);
    }
}

fn open_node_key_nofollow(key_path: &std::path::Path) -> Result<fs::File, std::io::Error> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(crate::fs_slot::o_nofollow_flag());
    }
    opts.open(key_path)
}

fn verify_node_key_fd_metadata(
    file: &fs::File,
    key_path: &std::path::Path,
) -> Result<fs::Metadata, CoreError> {
    let meta = file.metadata().map_err(|e| {
        CoreError::Transport(format!("fstat node.key `{}`: {e}", key_path.display()))
    })?;
    if !meta.is_file() {
        return Err(CoreError::Transport(format!(
            "node.key `{}` must be a regular file",
            key_path.display()
        )));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode() & 0o777;
        if (mode & 0o077) != 0 {
            return Err(CoreError::Transport(format!(
                "node.key `{}` has insecure permissions 0o{:03o} (group/other access forbidden; expected 0o600)",
                key_path.display(),
                mode
            )));
        }
    }
    Ok(meta)
}

/// Load the persistent `0o600` node identity key from `<data_dir>/node.key`,
/// or create it atomically if absent so `EndpointId` is stable across restarts.
pub fn load_or_create_node_secret_key(layout: &DataDirLayout) -> Result<SecretKey, CoreError> {
    verify_existing_dir_no_symlinks(layout.root_dir())?;
    let key_path = layout.node_key_path();
    match open_node_key_nofollow(key_path) {
        Ok(file) => {
            let meta = verify_node_key_fd_metadata(&file, key_path)?;
            if meta.len() > MAX_NODE_KEY_FILE_BYTES as u64 {
                return Err(CoreError::Transport(format!(
                    "node.key `{}` size {} exceeds cap {MAX_NODE_KEY_FILE_BYTES}",
                    key_path.display(),
                    meta.len()
                )));
            }
            let mut raw = ZeroizingBytes(Vec::with_capacity(
                usize::try_from(meta.len()).unwrap_or(MAX_NODE_KEY_FILE_BYTES),
            ));
            let cap = (MAX_NODE_KEY_FILE_BYTES as u64).saturating_add(1);
            file.take(cap).read_to_end(&mut raw.0).map_err(|e| {
                CoreError::Transport(format!("read node.key `{}`: {e}", key_path.display()))
            })?;
            if raw.0.len() > MAX_NODE_KEY_FILE_BYTES {
                return Err(CoreError::Transport(format!(
                    "node.key `{}` grew past {MAX_NODE_KEY_FILE_BYTES} bytes",
                    key_path.display()
                )));
            }
            let text = std::str::from_utf8(&raw.0)
                .map_err(|e| CoreError::Transport(format!("node.key invalid UTF-8: {e}")))?
                .trim();
            let parsed = Blake3Hex32::parse_hex(text)
                .map_err(|e| CoreError::Transport(format!("node.key invalid hex: {e}")))?;
            let key_bytes = ZeroizingKey(*parsed.as_bytes());
            Ok(SecretKey::from_bytes(&key_bytes.0))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let key = SecretKey::generate();
            let raw_key = ZeroizingKey(key.to_bytes());
            let mut encoded_str = hex::encode(raw_key.0);
            encoded_str.push('\n');
            let encoded = ZeroizingBytes(encoded_str.into_bytes());
            let seq = next_atomic_write_seq();
            let tmp_path = layout
                .root_dir()
                .join(format!(".node.key.tmp.{}.{seq}", std::process::id()));
            atomic_write_via_nofollow_temp_mode(
                &tmp_path,
                key_path,
                &encoded.0,
                Some(NODE_KEY_FILE_MODE),
            )
            .map_err(CoreError::Transport)?;
            let created_fd = open_node_key_nofollow(key_path).map_err(|err| {
                CoreError::Transport(format!(
                    "re-open created node.key `{}`: {err}",
                    key_path.display()
                ))
            })?;
            let _ = verify_node_key_fd_metadata(&created_fd, key_path)?;
            Ok(key)
        }
        Err(e) => Err(CoreError::Transport(format!(
            "open node.key `{}` (O_NOFOLLOW): {e}",
            key_path.display()
        ))),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PeerBookWire {
    schema: String,
    peers: Vec<EndpointAddr>,
}

/// Bounded, crash-safe persistent peer book stored atomically in `<data_dir>/peers.json`.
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

    fn has_evictable_non_seed(&self) -> bool {
        self.non_seed_order
            .iter()
            .any(|id| !self.seed_peers.contains(id) && self.peers.contains_key(id))
    }

    pub fn register_seed_peer(&mut self, addr: EndpointAddr) -> bool {
        let policy = noble_pcc_core::gossip_peer_core::SeedPeerPolicy {
            max_persisted_peers: MAX_PERSISTED_PEERS,
            max_reserved_seed_peers: MAX_RESERVED_SEED_PEERS,
        };
        let snap = noble_pcc_core::gossip_peer_core::PeerTableSnapshot {
            total_peers: self.peers.len(),
            seed_peers: self.seed_peers.len(),
            target_is_seed: self.seed_peers.contains(&addr.id),
            target_exists: self.peers.contains_key(&addr.id),
            evictable_non_seed_available: self.has_evictable_non_seed(),
        };
        match noble_pcc_core::gossip_peer_core::decide_seed_peer_register(policy, snap) {
            noble_pcc_core::gossip_peer_core::PeerBookAction::RejectInvalidPolicy
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectSeedImmutable
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectCapacityFull => {
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::EvictNonSeedThenInsert => {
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
            noble_pcc_core::gossip_peer_core::PeerBookAction::UpdateExisting
            | noble_pcc_core::gossip_peer_core::PeerBookAction::InsertDirect => {}
        }
        self.non_seed_order.retain(|id| *id != addr.id);
        self.seed_peers.insert(addr.id);
        self.peers.insert(addr.id, addr);
        true
    }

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

    pub fn upsert_learned_peer(&mut self, addr: EndpointAddr) -> bool {
        // Configured/pinned seed peers are strictly immutable against untrusted gossip overwrites
        // (enforced by Verus-verified `gossip_peer_core::decide_learned_peer_upsert`).
        let policy = noble_pcc_core::gossip_peer_core::SeedPeerPolicy {
            max_persisted_peers: MAX_PERSISTED_PEERS,
            max_reserved_seed_peers: MAX_RESERVED_SEED_PEERS,
        };
        let snap = noble_pcc_core::gossip_peer_core::PeerTableSnapshot {
            total_peers: self.peers.len(),
            seed_peers: self.seed_peers.len(),
            target_is_seed: self.seed_peers.contains(&addr.id),
            target_exists: self.peers.contains_key(&addr.id),
            evictable_non_seed_available: self.has_evictable_non_seed(),
        };
        match noble_pcc_core::gossip_peer_core::decide_learned_peer_upsert(policy, snap) {
            noble_pcc_core::gossip_peer_core::PeerBookAction::RejectInvalidPolicy
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectSeedImmutable
            | noble_pcc_core::gossip_peer_core::PeerBookAction::RejectCapacityFull => {
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::UpdateExisting => {
                if let std::collections::btree_map::Entry::Occupied(mut e) =
                    self.peers.entry(addr.id)
                {
                    e.insert(addr);
                    return true;
                }
                return false;
            }
            noble_pcc_core::gossip_peer_core::PeerBookAction::EvictNonSeedThenInsert => {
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
            noble_pcc_core::gossip_peer_core::PeerBookAction::InsertDirect => {}
        }
        let id = addr.id;
        self.peers.insert(id, addr);
        if self.non_seed_order.len() < MAX_PERSISTED_PEERS {
            self.non_seed_order.push_back(id);
        }
        true
    }

    pub fn evict_non_seed_peer(&mut self, id: &EndpointId) -> bool {
        if !noble_pcc_core::gossip_peer_core::decide_peer_eviction(
            self.seed_peers.contains(id),
            self.peers.contains_key(id),
        ) {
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

