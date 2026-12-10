#![forbid(unsafe_code)]
//! Multi-hop Peer Mesh & Gossip Protocol over real `iroh 1.5.0` QUIC.
//!
//! Strictly outside Noble's TCB. Uses ALPN `noble-world-gossip/v1` alongside
//! `noble-world-store/v1` on a single persistent `iroh::Endpoint` backed by
//! `DiskBlobStore`, `DiskDocIndex`, `DiskPeerBook`, and `AtomicFsSlotTable`.
//!
//! Zero-trust quarantine invariant:
//! Every announced bundle is pulled over QUIC, content-hash verified, parsed,
//! cost-claim checked, and verified across `AdmissionVerifierPort` BEFORE it
//! is persisted to disk, committed to any local slot, or re-gossiped to peers.

use std::collections::{BTreeSet, VecDeque};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, EndpointId};
use serde::{Deserialize, Serialize};
use tokio::task::{JoinHandle, JoinSet};

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionVerdict, AdmissionVerifierPort, AuthorId,
    Blake3Hex32, BlobStorePort, BundleHash, CoreError, DocIndexEntry, DocIndexPort, ImplBundle,
    SlotTablePort, SwapOutcome, VerifiedImplSlot, WorldStoreSyncEngine, MAX_BUNDLE_BYTES,
};
use crate::disk_store::{
    gc_unreferenced_blobs, load_or_create_node_secret_key, DataDirLayout, DiskBlobStore,
    DiskDocIndex, DiskPeerBook, GcReport, MAX_GOSSIP_INV_ENTRIES,
};
use crate::fs_slot::{AtomicFsSlotTable, SlotDirRecoveryReport};
use crate::iroh_transport::{
    fetch_blob_via_endpoint, handle_world_store_bi_stream, read_bounded_payload, write_frame,
    NOBLE_WORLD_STORE_ALPN,
};

/// ALPN protocol identifier for Noble's bounded zero-trust gossip mesh over QUIC.
pub const NOBLE_WORLD_GOSSIP_ALPN: &[u8] = b"noble-world-gossip/v1";
/// Maximum multi-hop propagation TTL enforced on all `GossipAnnounce` messages.
pub const MAX_GOSSIP_HOPS: u8 = 4;
/// Hard wire frame cap on any single gossip message (256 KiB).
pub const MAX_GOSSIP_FRAME_BYTES: usize = 256 * 1024;
/// Hard cap on peer addresses included in a single `GossipHello` or `GossipPeerList`.
pub const MAX_GOSSIP_PEERS_PER_MSG: usize = 64;
/// Hard cap on subscribed ABI hex strings included in a single `GossipHello`.
pub const MAX_GOSSIP_ABIS_PER_HELLO: usize = 128;

const GOSSIP_STATUS_OK: u8 = 0x00;
const GOSSIP_STATUS_ERR: u8 = 0x01;
const GOSSIP_RPC_TIMEOUT: Duration = Duration::from_secs(5);

/// Policy governing whether `GossipHello` / `GossipPeerList` exchanges transitive peers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PeerExchangePolicy {
    /// Advertise and learn transitive peers via `GossipHello` / `GossipPeerList`.
    FullMeshDiscovery,
    /// Only peer with directly configured/connecting neighbors (strict relay topology).
    DirectPeersOnly,
}

/// Bounded wire messages exchanged over `NOBLE_WORLD_GOSSIP_ALPN`.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum GossipWireMessage {
    GossipHello {
        sender_addr: EndpointAddr,
        known_peers: Vec<EndpointAddr>,
        subscribed_abis: Vec<String>,
    },
    GossipAnnounce {
        origin_peer_id: String,
        abi_id: String,
        artifact_blake3: String,
        bundle_hash: String,
        step_bound: u64,
        stack_bytes: u64,
        hop_ttl: u8,
    },
    GossipPeerList {
        peers: Vec<EndpointAddr>,
    },
}

/// Bounded FIFO-evicting set for loop prevention and quarantine tracking.
#[derive(Debug, Clone)]
struct BoundedKeySet<K: Ord + Clone> {
    capacity: usize,
    set: BTreeSet<K>,
    order: VecDeque<K>,
}

impl<K: Ord + Clone> BoundedKeySet<K> {
    fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            set: BTreeSet::new(),
            order: VecDeque::new(),
        }
    }

    fn contains(&self, key: &K) -> bool {
        self.set.contains(key)
    }

    fn insert(&mut self, key: K) -> bool {
        if self.set.contains(&key) {
            return false;
        }
        while self.set.len() >= self.capacity {
            if let Some(oldest) = self.order.pop_front() {
                self.set.remove(&oldest);
            } else {
                break;
            }
        }
        self.set.insert(key.clone());
        self.order.push_back(key);
        true
    }

    fn len(&self) -> usize {
        self.set.len()
    }
}

/// Observable statistics for a running `GossipMeshNode`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GossipMeshStats {
    pub endpoint_id: String,
    pub peer_count: usize,
    pub active_slot_count: usize,
    pub announces_received: u64,
    pub announces_forwarded: u64,
    pub announces_quarantined: u64,
    pub announces_deduped: u64,
    pub slots_admitted_or_swapped: u64,
    pub quarantined_bundle_count: usize,
}

/// Summary of one periodic gossip maintenance round.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GossipRoundReport {
    pub peers_contacted: usize,
    pub peers_discovered: usize,
    pub bundles_reannounced: usize,
}

/// Configuration for initializing a persistent `GossipMeshNode`.
#[derive(Debug, Clone)]
pub struct GossipMeshConfig {
    pub data_dir: PathBuf,
    pub subscribed_abis: Vec<AbiId>,
    pub seed_peers: Vec<EndpointAddr>,
    pub peer_exchange: PeerExchangePolicy,
}

type AnnounceDedupKey = (BundleHash, AbiId, u64, u64);
type QuarantineKey = (BundleHash, AbiId);

struct MeshInnerState {
    peer_book: DiskPeerBook,
    seen_announces: BoundedKeySet<AnnounceDedupKey>,
    quarantined: BoundedKeySet<QuarantineKey>,
    engine: WorldStoreSyncEngine,
    slots: AtomicFsSlotTable,
    peer_exchange: PeerExchangePolicy,
    announces_received: u64,
    announces_forwarded: u64,
    announces_quarantined: u64,
    announces_deduped: u64,
    slots_admitted_or_swapped: u64,
}

/// Persistent multi-hop gossip & world-store node running over real `iroh 1.5.0` QUIC.
#[derive(Clone)]
pub struct GossipMeshNode {
    endpoint: Endpoint,
    layout: DataDirLayout,
    blobs: DiskBlobStore,
    docs: DiskDocIndex,
    verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    state: Arc<Mutex<MeshInnerState>>,
}

impl GossipMeshNode {
    /// Open `--data-dir`, restore deterministic `node.key` + persisted blobs/docs/peers/slots,
    /// and bind a real `iroh::Endpoint` serving BOTH `noble-world-store/v1` and `noble-world-gossip/v1`.
    pub async fn open_and_bind(
        config: GossipMeshConfig,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<(Self, SlotDirRecoveryReport), CoreError> {
        let GossipMeshConfig {
            data_dir,
            subscribed_abis,
            seed_peers,
            peer_exchange,
        } = config;

        let layout = DataDirLayout::open(data_dir)?;
        let secret_key = load_or_create_node_secret_key(&layout)?;
        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf())?;
        let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf())?;
        let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf())?;
        let recovery = slots.recover_slot_dir()?;

        let mut peer_book = DiskPeerBook::open(layout.peers_path().to_path_buf())?;

        let endpoint = Endpoint::builder(presets::Minimal)
            .secret_key(secret_key)
            .alpns(vec![
                NOBLE_WORLD_STORE_ALPN.to_vec(),
                NOBLE_WORLD_GOSSIP_ALPN.to_vec(),
            ])
            .bind()
            .await
            .map_err(|e| CoreError::Transport(format!("iroh mesh endpoint bind failed: {e}")))?;

        let self_id = endpoint.id();
        let mut peer_book_changed = false;
        for peer in seed_peers {
            if peer.id != self_id && peer_book.upsert_peer(peer) {
                peer_book_changed = true;
            }
        }
        if peer_book_changed {
            peer_book.save()?;
        }

        let mut engine = WorldStoreSyncEngine::new();
        for abi in subscribed_abis {
            engine.subscribe(abi);
        }

        let state = Arc::new(Mutex::new(MeshInnerState {
            peer_book,
            seen_announces: BoundedKeySet::new(MAX_GOSSIP_INV_ENTRIES),
            quarantined: BoundedKeySet::new(MAX_GOSSIP_INV_ENTRIES),
            engine,
            slots,
            peer_exchange,
            announces_received: 0,
            announces_forwarded: 0,
            announces_quarantined: 0,
            announces_deduped: 0,
            slots_admitted_or_swapped: 0,
        }));

        Ok((
            Self {
                endpoint,
                layout,
                blobs,
                docs,
                verifier,
                state,
            },
            recovery,
        ))
    }

    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    pub fn endpoint_id(&self) -> EndpointId {
        self.endpoint.id()
    }

    pub fn endpoint(&self) -> &Endpoint {
        &self.endpoint
    }

    pub fn layout(&self) -> &DataDirLayout {
        &self.layout
    }

    pub fn blobs(&self) -> &DiskBlobStore {
        &self.blobs
    }

    pub fn docs(&self) -> &DiskDocIndex {
        &self.docs
    }

    /// Return the current verified slot for `abi_id` if installed in memory.
    pub fn current_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard.slots.current_slot(abi_id))
    }

    /// Return all recovered on-disk committed slots from `<data_dir>/slots/`.
    pub fn recover_slots(&self) -> Result<SlotDirRecoveryReport, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        guard.slots.recover_slot_dir()
    }

    /// Return snapshot of known peers in the persistent peer book.
    pub fn known_peers(&self) -> Result<Vec<EndpointAddr>, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard.peer_book.peers())
    }

    /// Check whether `(bundle_hash, abi_id)` is currently quarantined.
    pub fn is_quarantined(&self, bundle_hash: &BundleHash, abi_id: &AbiId) -> Result<bool, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard
            .quarantined
            .contains(&(bundle_hash.clone(), abi_id.clone())))
    }

    /// Return current mesh observability counters.
    pub fn stats(&self) -> Result<GossipMeshStats, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(GossipMeshStats {
            endpoint_id: self.endpoint.id().to_string(),
            peer_count: guard.peer_book.len(),
            active_slot_count: guard.slots.list_slots().len(),
            announces_received: guard.announces_received,
            announces_forwarded: guard.announces_forwarded,
            announces_quarantined: guard.announces_quarantined,
            announces_deduped: guard.announces_deduped,
            slots_admitted_or_swapped: guard.slots_admitted_or_swapped,
            quarantined_bundle_count: guard.quarantined.len(),
        })
    }

    /// Run pinned-slot garbage collection on this node's persistent data directory.
    pub fn run_gc(&self) -> Result<GcReport, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        let active = guard.slots.list_slots();
        gc_unreferenced_blobs(&self.layout, &self.blobs, &self.docs, &guard.slots, &active)
    }

    /// Add a peer to the persistent peer book and send a `GossipHello` handshake.
    pub async fn connect_and_hello(&self, peer_addr: EndpointAddr) -> Result<usize, CoreError> {
        let self_addr = self.endpoint.addr();
        let (known_peers, subscribed_abis, policy) = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            if peer_addr.id != self_addr.id && guard.peer_book.upsert_peer(peer_addr.clone()) {
                guard.peer_book.save()?;
            }
            let peers = match guard.peer_exchange {
                PeerExchangePolicy::FullMeshDiscovery => guard
                    .peer_book
                    .peers()
                    .into_iter()
                    .take(MAX_GOSSIP_PEERS_PER_MSG)
                    .collect(),
                PeerExchangePolicy::DirectPeersOnly => Vec::new(),
            };
            let abis: Vec<String> = guard
                .engine
                .subscribed_abis()
                .iter()
                .take(MAX_GOSSIP_ABIS_PER_HELLO)
                .map(AbiId::to_hex)
                .collect();
            (peers, abis, guard.peer_exchange)
        };

        let hello = GossipWireMessage::GossipHello {
            sender_addr: self_addr.clone(),
            known_peers,
            subscribed_abis,
        };
        let reply = send_gossip_message(&self.endpoint, peer_addr, &hello).await?;

        let mut discovered = 0usize;
        if let Some(GossipWireMessage::GossipPeerList { peers }) = reply {
            if matches!(policy, PeerExchangePolicy::FullMeshDiscovery) {
                let mut guard = self
                    .state
                    .lock()
                    .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                let mut changed = false;
                for p in peers.into_iter().take(MAX_GOSSIP_PEERS_PER_MSG) {
                    if p.id != self_addr.id && !guard.peer_book.contains(&p.id) && guard.peer_book.upsert_peer(p) {
                        discovered = discovered.saturating_add(1);
                        changed = true;
                    }
                }
                if changed {
                    guard.peer_book.save()?;
                }
            }
        }
        Ok(discovered)
    }

    /// Persist a self-consistent `ImplBundle` to disk and announce it to all known peers
    /// with `hop_ttl = MAX_GOSSIP_HOPS`.
    ///
    /// If this node is subscribed to `bundle.abi_id()`, it also verifies and commits locally
    /// through `AdmissionVerifierPort` -> `AtomicFsSlotTable`.
    pub async fn publish_and_gossip(
        &self,
        author: AuthorId,
        bundle: &ImplBundle,
    ) -> Result<BundleHash, CoreError> {
        let wire_bytes = bundle.to_wire_bytes()?;
        let blob_hash = self.blobs.put_blob(&wire_bytes)?;
        let entry = DocIndexEntry {
            key: bundle.doc_key(),
            author,
            blob_hash: blob_hash.clone(),
            claimed_len: wire_bytes.len() as u64,
        };
        self.docs.publish_entry(entry)?;

        // If subscribed locally, verify across AdmissionVerifierPort before committing locally.
        let is_subscribed = {
            let guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard.engine.subscribed_abis().contains(bundle.abi_id())
        };
        if is_subscribed {
            let verifier = Arc::clone(&self.verifier);
            let bundle_clone = bundle.clone();
            let verdict = tokio::task::spawn_blocking(move || verifier.verify_bundle(&bundle_clone))
                .await
                .map_err(|e| CoreError::Verifier(format!("verifier task join error: {e}")))?;
            if let AdmissionVerdict::Verified(receipt) = verdict {
                let mut guard = self
                    .state
                    .lock()
                    .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                let MeshInnerState {
                    peer_book: _,
                    seen_announces: _,
                    quarantined: _,
                    engine,
                    slots,
                    peer_exchange: _,
                    announces_received: _,
                    announces_forwarded: _,
                    announces_quarantined: _,
                    announces_deduped: _,
                    slots_admitted_or_swapped,
                } = &mut *guard;
                if let Ok(SwapOutcome::InstalledInitial { .. } | SwapOutcome::HotSwapped { .. }) =
                    engine.admit_verified_receipt(bundle.clone(), receipt, slots)
                {
                    *slots_admitted_or_swapped = slots_admitted_or_swapped.saturating_add(1);
                }
            }
        }

        let dedup_key = (
            blob_hash.clone(),
            bundle.abi_id().clone(),
            bundle.claimed_step_bound(),
            bundle.claimed_stack_bytes(),
        );
        let peers = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard.seen_announces.insert(dedup_key);
            guard.peer_book.peers()
        };

        let announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: self.endpoint.id().to_string(),
            abi_id: bundle.abi_id().to_hex(),
            artifact_blake3: bundle.artifact_blake3().to_hex(),
            bundle_hash: blob_hash.to_hex(),
            step_bound: bundle.claimed_step_bound(),
            stack_bytes: bundle.claimed_stack_bytes(),
            hop_ttl: MAX_GOSSIP_HOPS,
        };

        for peer in peers {
            match send_gossip_message(&self.endpoint, peer, &announce).await {
                Ok(_) | Err(_) => {}
            }
        }

        Ok(blob_hash)
    }

    /// Execute one periodic gossip maintenance round: hello all known peers and
    /// re-announce locally persisted valid bundles.
    pub async fn gossip_round(&self) -> Result<GossipRoundReport, CoreError> {
        let peers = self.known_peers()?;
        let mut peers_contacted = 0usize;
        let mut peers_discovered = 0usize;

        for peer in peers {
            if let Ok(new_peers) = self.connect_and_hello(peer).await {
                peers_contacted = peers_contacted.saturating_add(1);
                peers_discovered = peers_discovered.saturating_add(new_peers);
            }
        }

        let current_peers = self.known_peers()?;
        let entries = self.docs.list_all_entries()?;
        let mut bundles_reannounced = 0usize;

        for entry in entries.into_iter().take(MAX_GOSSIP_INV_ENTRIES) {
            if let Ok(raw) = self.blobs.get_blob(&entry.blob_hash, MAX_BUNDLE_BYTES) {
                if let Ok(bundle) = ImplBundle::from_wire_bytes(&raw) {
                    let announce = GossipWireMessage::GossipAnnounce {
                        origin_peer_id: self.endpoint.id().to_string(),
                        abi_id: bundle.abi_id().to_hex(),
                        artifact_blake3: bundle.artifact_blake3().to_hex(),
                        bundle_hash: entry.blob_hash.to_hex(),
                        step_bound: bundle.claimed_step_bound(),
                        stack_bytes: bundle.claimed_stack_bytes(),
                        hop_ttl: MAX_GOSSIP_HOPS,
                    };
                    for peer in &current_peers {
                        match send_gossip_message(&self.endpoint, peer.clone(), &announce).await {
                            Ok(_) | Err(_) => {}
                        }
                    }
                    bundles_reannounced = bundles_reannounced.saturating_add(1);
                }
            }
        }

        Ok(GossipRoundReport {
            peers_contacted,
            peers_discovered,
            bundles_reannounced,
        })
    }

    /// Spawn the background QUIC accept loop serving BOTH `NOBLE_WORLD_STORE_ALPN`
    /// and `NOBLE_WORLD_GOSSIP_ALPN`.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        let node = self.clone();
        tokio::spawn(async move {
            let mut conn_tasks: JoinSet<()> = JoinSet::new();
            while let Some(incoming) = node.endpoint.accept().await {
                while conn_tasks.try_join_next().is_some() {}
                let node_conn = node.clone();
                conn_tasks.spawn(async move {
                    if let Ok(conn) = incoming.await {
                        let alpn = conn.alpn().to_vec();
                        let remote_id = conn.remote_id();
                        let mut stream_tasks: JoinSet<()> = JoinSet::new();
                        while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                            while stream_tasks.try_join_next().is_some() {}
                            let node_stream = node_conn.clone();
                            let alpn_stream = alpn.clone();
                            stream_tasks.spawn(async move {
                                if alpn_stream.as_slice() == NOBLE_WORLD_STORE_ALPN {
                                    match handle_world_store_bi_stream(
                                        &node_stream.blobs,
                                        &node_stream.docs,
                                        &mut send,
                                        &mut recv,
                                    )
                                    .await
                                    {
                                        Ok(()) | Err(_) => {}
                                    }
                                } else if alpn_stream.as_slice() == NOBLE_WORLD_GOSSIP_ALPN {
                                    match node_stream
                                        .handle_gossip_bi_stream(remote_id, &mut send, &mut recv)
                                        .await
                                    {
                                        Ok(()) | Err(_) => {}
                                    }
                                } else {
                                    match write_frame(
                                        &mut send,
                                        GOSSIP_STATUS_ERR,
                                        b"unsupported alpn",
                                    )
                                    .await
                                    {
                                        Ok(()) | Err(_) => {}
                                    }
                                }
                            });
                        }
                        while stream_tasks.join_next().await.is_some() {}
                    }
                });
            }
            while conn_tasks.join_next().await.is_some() {}
        })
    }

    async fn handle_gossip_bi_stream(
        &self,
        remote_id: EndpointId,
        send: &mut iroh::endpoint::SendStream,
        recv: &mut iroh::endpoint::RecvStream,
    ) -> Result<(), CoreError> {
        let mut len_buf = [0u8; 4];
        recv.read_exact(&mut len_buf)
            .await
            .map_err(|e| CoreError::Transport(format!("read gossip req len failed: {e}")))?;
        let req_len = u32::from_be_bytes(len_buf) as usize;
        if req_len > MAX_GOSSIP_FRAME_BYTES {
            return write_frame(send, GOSSIP_STATUS_ERR, b"gossip frame exceeds cap").await;
        }
        let mut req_buf = vec![0u8; req_len];
        recv.read_exact(&mut req_buf)
            .await
            .map_err(|e| CoreError::Transport(format!("read gossip req body failed: {e}")))?;

        if let Err(e) = reject_duplicate_json_keys(&req_buf) {
            return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await;
        }

        let msg: GossipWireMessage = match serde_json::from_slice(&req_buf) {
            Ok(m) => m,
            Err(e) => {
                let err_msg = format!("invalid gossip message: {e}");
                return write_frame(send, GOSSIP_STATUS_ERR, err_msg.as_bytes()).await;
            }
        };

        match msg {
            GossipWireMessage::GossipHello {
                sender_addr,
                known_peers,
                subscribed_abis,
            } => {
                if sender_addr.id != remote_id {
                    return write_frame(
                        send,
                        GOSSIP_STATUS_ERR,
                        b"sender_addr.id does not match authenticated TLS EndpointId",
                    )
                    .await;
                }
                if known_peers.len() > MAX_GOSSIP_PEERS_PER_MSG
                    || subscribed_abis.len() > MAX_GOSSIP_ABIS_PER_HELLO
                {
                    return write_frame(
                        send,
                        GOSSIP_STATUS_ERR,
                        b"gossip hello list exceeds hard cap",
                    )
                    .await;
                }
                for abi_hex in &subscribed_abis {
                    if let Err(e) = AbiId::parse_hex(abi_hex) {
                        return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await;
                    }
                }

                let self_addr = self.endpoint.addr();
                let reply_peers = {
                    let mut guard = self
                        .state
                        .lock()
                        .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                    let mut changed = false;
                    if sender_addr.id != self_addr.id && guard.peer_book.upsert_peer(sender_addr) {
                        changed = true;
                    }
                    if matches!(guard.peer_exchange, PeerExchangePolicy::FullMeshDiscovery) {
                        for p in known_peers {
                            if p.id != self_addr.id && guard.peer_book.upsert_peer(p) {
                                changed = true;
                            }
                        }
                    }
                    if changed {
                        guard.peer_book.save()?;
                    }
                    match guard.peer_exchange {
                        PeerExchangePolicy::FullMeshDiscovery => {
                            let mut list = vec![self_addr];
                            for p in guard.peer_book.peers() {
                                if list.len() >= MAX_GOSSIP_PEERS_PER_MSG {
                                    break;
                                }
                                list.push(p);
                            }
                            list
                        }
                        PeerExchangePolicy::DirectPeersOnly => vec![self_addr],
                    }
                };

                let resp = GossipWireMessage::GossipPeerList { peers: reply_peers };
                let resp_bytes = serde_json::to_vec(&resp)
                    .map_err(|e| CoreError::Transport(format!("encode peer list failed: {e}")))?;
                write_frame(send, GOSSIP_STATUS_OK, &resp_bytes).await
            }
            GossipWireMessage::GossipPeerList { peers } => {
                if peers.len() > MAX_GOSSIP_PEERS_PER_MSG {
                    return write_frame(
                        send,
                        GOSSIP_STATUS_ERR,
                        b"gossip peer list exceeds hard cap",
                    )
                    .await;
                }
                let self_id = self.endpoint.id();
                {
                    let mut guard = self
                        .state
                        .lock()
                        .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                    if matches!(guard.peer_exchange, PeerExchangePolicy::FullMeshDiscovery) {
                        let mut changed = false;
                        for p in peers {
                            if p.id != self_id && guard.peer_book.upsert_peer(p) {
                                changed = true;
                            }
                        }
                        if changed {
                            guard.peer_book.save()?;
                        }
                    }
                }
                write_frame(send, GOSSIP_STATUS_OK, b"").await
            }
            GossipWireMessage::GossipAnnounce {
                origin_peer_id,
                abi_id,
                artifact_blake3,
                bundle_hash,
                step_bound,
                stack_bytes,
                hop_ttl,
            } => {
                if hop_ttl == 0 {
                    return write_frame(send, GOSSIP_STATUS_ERR, b"hop_ttl must be >= 1").await;
                }
                let parsed_abi = match AbiId::parse_hex(&abi_id) {
                    Ok(a) => a,
                    Err(e) => return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await,
                };
                let parsed_artifact = match Blake3Hex32::parse_hex(&artifact_blake3) {
                    Ok(a) => a,
                    Err(e) => return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await,
                };
                let parsed_bundle_hash = match BundleHash::parse_hex(&bundle_hash) {
                    Ok(h) => h,
                    Err(e) => return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await,
                };
                let clamped_ttl = hop_ttl.min(MAX_GOSSIP_HOPS);

                // Ack immediately or process & reply? Processing before replying makes
                // multi-hop integration deterministic and provides direct quarantine feedback!
                let outcome = self
                    .process_incoming_announce(IncomingAnnounce {
                        sender_id: remote_id,
                        origin_peer_id,
                        abi_id: parsed_abi,
                        artifact_blake3: parsed_artifact,
                        bundle_hash: parsed_bundle_hash,
                        step_bound,
                        stack_bytes,
                        clamped_ttl,
                    })
                    .await;

                match outcome {
                    Ok(()) => write_frame(send, GOSSIP_STATUS_OK, b"").await,
                    Err(reason) => write_frame(send, GOSSIP_STATUS_ERR, reason.as_bytes()).await,
                }
            }
        }
    }

    async fn process_incoming_announce(&self, incoming: IncomingAnnounce) -> Result<(), String> {
        let IncomingAnnounce {
            sender_id,
            origin_peer_id,
            abi_id,
            artifact_blake3,
            bundle_hash,
            step_bound,
            stack_bytes,
            clamped_ttl,
        } = incoming;
        let dedup_key = (bundle_hash.clone(), abi_id.clone(), step_bound, stack_bytes);
        let quarantine_key = (bundle_hash.clone(), abi_id.clone());

        // 1. Check seen / quarantine sets and snapshot fetch candidate peers.
        let candidate_peers: Vec<EndpointAddr> = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            guard.announces_received = guard.announces_received.saturating_add(1);
            if guard.quarantined.contains(&quarantine_key) {
                guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                return Err("quarantined bundle rejected".to_string());
            }
            if !guard.seen_announces.insert(dedup_key) {
                guard.announces_deduped = guard.announces_deduped.saturating_add(1);
                return Ok(());
            }

            let mut fetch_list = Vec::new();
            if let Some(sender_addr) = guard.peer_book.get(&sender_id) {
                fetch_list.push(sender_addr);
            }
            for peer in guard.peer_book.peers() {
                if peer.id != sender_id && fetch_list.len() < MAX_GOSSIP_PEERS_PER_MSG {
                    fetch_list.push(peer);
                }
            }
            fetch_list
        };

        // 2. Fetch bundle bytes (from local DiskBlobStore if already present, else over QUIC).
        let raw_bytes = match self.blobs.get_blob(&bundle_hash, MAX_BUNDLE_BYTES) {
            Ok(bytes) => bytes,
            Err(_) => {
                let mut fetched = None;
                for addr in candidate_peers {
                    if let Ok(Ok(bytes)) = tokio::time::timeout(
                        GOSSIP_RPC_TIMEOUT,
                        fetch_blob_via_endpoint(
                            &self.endpoint,
                            addr,
                            &bundle_hash,
                            MAX_BUNDLE_BYTES,
                        ),
                    )
                    .await
                    {
                        fetched = Some(bytes);
                        break;
                    }
                }
                match fetched {
                    Some(b) => b,
                    None => {
                        self.record_quarantine(
                            quarantine_key,
                            QuarantineScope::RejectAnnouncementOnly,
                        );
                        return Err("failed fetching announced blob from peers".to_string());
                    }
                }
            }
        };

        // 3. Content-hash check, strict ImplBundle parse, and exact cost-claim match!
        if BundleHash::of_bytes(&raw_bytes) != bundle_hash {
            self.record_quarantine(quarantine_key, QuarantineScope::RecordBundle);
            return Err("fetched blob BLAKE3 mismatch (quarantined)".to_string());
        }

        let bundle = match ImplBundle::from_wire_bytes(&raw_bytes) {
            Ok(b) => b,
            Err(e) => {
                self.record_quarantine(quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("invalid ImplBundle (quarantined): {e}"));
            }
        };

        if bundle.abi_id() != &abi_id || bundle.artifact_blake3() != &artifact_blake3 {
            self.record_quarantine(quarantine_key, QuarantineScope::RecordBundle);
            return Err("bundle abi_id/artifact_blake3 disagrees with gossip announce".to_string());
        }

        if bundle.claimed_step_bound() != step_bound || bundle.claimed_stack_bytes() != stack_bytes
        {
            // Forged cost advertisement: do not poison the real bundle hash, just reject & never forward!
            self.record_quarantine(quarantine_key, QuarantineScope::RejectAnnouncementOnly);
            return Err("forged cost claim in gossip announce (rejected)".to_string());
        }

        // 4. Zero-trust verification across AdmissionVerifierPort (off async worker thread).
        let verifier = Arc::clone(&self.verifier);
        let bundle_for_verify = bundle.clone();
        let verdict = tokio::task::spawn_blocking(move || verifier.verify_bundle(&bundle_for_verify))
            .await
            .map_err(|e| format!("verifier task join error: {e}"))?;

        let receipt = match verdict {
            AdmissionVerdict::Verified(r) => r,
            AdmissionVerdict::Rejected { code, reason } => {
                self.record_quarantine(quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("verifier rejected ({code}): {reason}"));
            }
        };

        if receipt.abi_id() != &abi_id
            || receipt.artifact_blake3() != &artifact_blake3
            || receipt.bundle_blake3() != bundle.bundle_blake3()
            || receipt.proven_step_bound() != step_bound
            || receipt.proven_stack_bytes() != stack_bytes
        {
            self.record_quarantine(quarantine_key, QuarantineScope::RecordBundle);
            return Err("verifier receipt binding or proven bound mismatch (quarantined)".to_string());
        }

        // 5. Verified! Persist blob + doc index entry so downstream hops can pull from us.
        self.blobs
            .put_blob(&raw_bytes)
            .map_err(|e| format!("persist verified blob: {e}"))?;
        let author_str = format!("peer-{}", sender_id);
        let sanitized: String = author_str
            .chars()
            .filter(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | ':'))
            .take(AuthorId::MAX_LEN)
            .collect();
        let author = AuthorId::parse(&sanitized)
            .map_err(|e| format!("invalid peer author id: {e}"))?;
        self.docs
            .publish_entry(DocIndexEntry {
                key: bundle.doc_key(),
                author,
                blob_hash: bundle_hash.clone(),
                claimed_len: raw_bytes.len() as u64,
            })
            .map_err(|e| format!("persist verified doc entry: {e}"))?;

        // 6. Commit to local AtomicFsSlotTable if subscribed, and snapshot forward targets.
        let forward_peers = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            if guard.engine.subscribed_abis().contains(&abi_id) {
                let MeshInnerState {
                    peer_book: _,
                    seen_announces: _,
                    quarantined: _,
                    engine,
                    slots,
                    peer_exchange: _,
                    announces_received: _,
                    announces_forwarded: _,
                    announces_quarantined: _,
                    announces_deduped: _,
                    slots_admitted_or_swapped,
                } = &mut *guard;
                match engine.admit_verified_receipt(bundle, receipt, slots) {
                    Ok(SwapOutcome::InstalledInitial { .. } | SwapOutcome::HotSwapped { .. }) => {
                        *slots_admitted_or_swapped = slots_admitted_or_swapped.saturating_add(1);
                    }
                    Ok(SwapOutcome::RetainedCurrent { .. }) => {}
                    Err(reason) => {
                        return Err(format!("slot admission failed: {reason:?}"));
                    }
                }
            }

            let self_id = self.endpoint.id();
            let mut targets = Vec::new();
            for peer in guard.peer_book.peers() {
                if peer.id != sender_id
                    && peer.id != self_id
                    && peer.id.to_string() != origin_peer_id
                    && targets.len() < MAX_GOSSIP_PEERS_PER_MSG
                {
                    targets.push(peer);
                }
            }
            targets
        };

        // 7. Re-gossip ONLY verified bundles with decremented hop_ttl!
        if clamped_ttl > 1 && !forward_peers.is_empty() {
            let next_announce = GossipWireMessage::GossipAnnounce {
                origin_peer_id,
                abi_id: abi_id.to_hex(),
                artifact_blake3: artifact_blake3.to_hex(),
                bundle_hash: bundle_hash.to_hex(),
                step_bound,
                stack_bytes,
                hop_ttl: clamped_ttl.saturating_sub(1),
            };
            let mut forwarded = 0u64;
            for target in forward_peers {
                if send_gossip_message(&self.endpoint, target, &next_announce)
                    .await
                    .is_ok()
                {
                    forwarded = forwarded.saturating_add(1);
                }
            }
            if forwarded > 0 {
                if let Ok(mut guard) = self.state.lock() {
                    guard.announces_forwarded =
                        guard.announces_forwarded.saturating_add(forwarded);
                }
            }
        }

        Ok(())
    }

    fn record_quarantine(&self, key: QuarantineKey, scope: QuarantineScope) {
        if let Ok(mut guard) = self.state.lock() {
            guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
            match scope {
                QuarantineScope::RecordBundle => {
                    guard.quarantined.insert(key);
                }
                QuarantineScope::RejectAnnouncementOnly => {}
            }
        }
    }

    /// Gracefully close the underlying Iroh QUIC endpoint.
    pub async fn close(self) {
        self.endpoint.close().await;
    }
}

struct IncomingAnnounce {
    sender_id: EndpointId,
    origin_peer_id: String,
    abi_id: AbiId,
    artifact_blake3: Blake3Hex32,
    bundle_hash: BundleHash,
    step_bound: u64,
    stack_bytes: u64,
    clamped_ttl: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QuarantineScope {
    RecordBundle,
    RejectAnnouncementOnly,
}

/// Send one bounded `GossipWireMessage` over `NOBLE_WORLD_GOSSIP_ALPN` and parse an optional reply.
pub async fn send_gossip_message(
    endpoint: &Endpoint,
    addr: EndpointAddr,
    msg: &GossipWireMessage,
) -> Result<Option<GossipWireMessage>, CoreError> {
    tokio::time::timeout(
        GOSSIP_RPC_TIMEOUT,
        send_gossip_message_inner(endpoint, addr, msg),
    )
    .await
    .map_err(|_| CoreError::Transport("gossip RPC timed out".to_string()))?
}

async fn send_gossip_message_inner(
    endpoint: &Endpoint,
    addr: EndpointAddr,
    msg: &GossipWireMessage,
) -> Result<Option<GossipWireMessage>, CoreError> {
    let payload = serde_json::to_vec(msg)
        .map_err(|e| CoreError::Transport(format!("encode gossip msg failed: {e}")))?;
    if payload.len() > MAX_GOSSIP_FRAME_BYTES {
        return Err(CoreError::BundleTooLarge {
            actual: payload.len(),
            max: MAX_GOSSIP_FRAME_BYTES,
        });
    }
    let len_u32 = u32::try_from(payload.len())
        .map_err(|_| CoreError::Transport("gossip frame len overflows u32".to_string()))?;

    let conn = endpoint
        .connect(addr, NOBLE_WORLD_GOSSIP_ALPN)
        .await
        .map_err(|e| CoreError::Transport(format!("iroh gossip connect failed: {e}")))?;
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| CoreError::Transport(format!("iroh gossip open_bi failed: {e}")))?;

    send.write_all(&len_u32.to_be_bytes())
        .await
        .map_err(|e| CoreError::Transport(format!("write gossip len failed: {e}")))?;
    send.write_all(&payload)
        .await
        .map_err(|e| CoreError::Transport(format!("write gossip body failed: {e}")))?;
    send.finish()
        .map_err(|e| CoreError::Transport(format!("finish gossip stream failed: {e}")))?;

    let (status, resp_bytes) = read_bounded_payload(&mut recv, MAX_GOSSIP_FRAME_BYTES).await?;
    conn.close(0u32.into(), b"gossip-done");

    if status != GOSSIP_STATUS_OK {
        let reason = String::from_utf8_lossy(&resp_bytes).to_string();
        return Err(CoreError::Transport(format!("gossip peer rejected: {reason}")));
    }
    if resp_bytes.is_empty() {
        return Ok(None);
    }
    reject_duplicate_json_keys(&resp_bytes)?;
    let reply: GossipWireMessage = serde_json::from_slice(&resp_bytes)
        .map_err(|e| CoreError::MalformedJson(format!("gossip reply: {e}")))?;
    Ok(Some(reply))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    static MESH_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    struct RejectAllVerifier;
    impl AdmissionVerifierPort for RejectAllVerifier {
        fn verify_bundle(&self, _bundle: &ImplBundle) -> AdmissionVerdict {
            AdmissionVerdict::Rejected {
                code: "E_REJECT_ALL".to_string(),
                reason: "test verifier".to_string(),
            }
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn full_mesh_hello_discovers_and_persists_transitive_peers() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-discovery-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(RejectAllVerifier);

        let (node_b, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("b"),
                subscribed_abis: Vec::new(),
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::FullMeshDiscovery,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let b_task = node_b.spawn_accept_loop();

        let (node_a, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("a"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![node_b.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::FullMeshDiscovery,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let a_task = node_a.spawn_accept_loop();

        let (node_c, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("c"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![node_b.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::FullMeshDiscovery,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let c_task = node_c.spawn_accept_loop();

        node_a.connect_and_hello(node_b.endpoint_addr()).await.unwrap();
        let discovered_by_c = node_c.connect_and_hello(node_b.endpoint_addr()).await.unwrap();
        assert_eq!(discovered_by_c, 1, "C must discover A transitively via B's GossipPeerList");
        assert!(node_c
            .known_peers()
            .unwrap()
            .iter()
            .any(|p| p.id == node_a.endpoint_id()));

        a_task.abort();
        b_task.abort();
        c_task.abort();
        node_a.close().await;
        node_b.close().await;
        node_c.close().await;
        let _ = fs::remove_dir_all(&work);
    }
}
