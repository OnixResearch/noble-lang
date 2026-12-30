#![forbid(unsafe_code)]
//! Live Iroh QUIC + 4 KiB Bao P2P Sync for `NPC1` Content-Addressed Proof/Fuzz/Test Cache.
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`, zero direct
//! filesystem/env/clock calls, zero lint suppressions, zero inline test blocks, zero struct
//! wildcards).
//!
//! Protocol (`NOBLE_UCM_CACHE_SYNC_ALPN = b"noble-ucm-cache-sync/v1"`):
//! - Loopback-only `iroh::Endpoint` (`presets::Minimal`, `127.0.0.1:0`) with fail-fast loopback
//!   `peer_addr` validation (Gate 5), 15s idle timeout, 10s per-stream deadline,
//!   `PerPeerStreamLimiter`, `reject_duplicate_json_keys`, and `#[serde(deny_unknown_fields)]`.
//! - Uses `merkle_world::diff_hamt_roots` over 4 KiB Bao-verified QUIC streams to fetch ONLY
//!   missing HAMT nodes, `NPC1` leaf receipts, and referenced `OptionBProof` CAS blobs.
//! - Validates EVERY fetched `NMD1` HAMT node, leaf-key binding, `NPC1` entry (`decode_npc1`),
//!   and referenced `.npkg` v3 container (`verify_npkg_v3_container_bytes`) in memory BEFORE
//!   persisting to local `ShardedDiskBlobStore` or updating `<store>/ucm-proof-cache.root`.
//! - Honest trust boundary: `execution_admitted` is ALWAYS `false`; executable RX sealing
//!   remains strictly gated by typed Gate 17 `.npkg` v3 admission.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use iroh::{Endpoint, EndpointAddr, EndpointId, SecretKey};
use noble_store_core::core::{
    reject_duplicate_json_keys, AbiId, Blake3Hex32, ContractId, CoreError, VerifiedImplSlot,
    MAX_BUNDLE_BYTES,
};
use noble_store_core::fs_slot::{reject_symlink_in_path, resolve_out_dir_path};
use noble_store_core::local_disk::{
    read_proof_cache_root_file, ProofCacheRootLock, ShardedDiskBlobStore,
};
use noble_store_core::merkle_world::{
    hamt_collect_reachable, hamt_get, hamt_insert, MAX_HAMT_DEPTH, MAX_HAMT_REACHABLE_BLOBS,
};
use noble_store_core::storage_port::{
    ContractStoreEntry, InMemorySlotStorage, SlotStoragePort, StoreError,
};
use noble_store_core::ucm_proof_cache::{
    cache_hamt_key, decode_proof_cache_hamt_node, validate_hamt_leaf_path_prefix, ProofCacheEntry,
    ProofCacheHamtNode, ProofCachePayload,
};
use serde::{Deserialize, Serialize};
use tokio::runtime::Handle;
use tokio::sync::{watch, Mutex as AsyncMutex, OwnedSemaphorePermit, Semaphore};
use tokio::task::{JoinHandle, JoinSet};

use crate::bao_stream_verify::encode_bao_stream;
use crate::fleet_registry::{
    parse_udp_port_flag, resolve_fleet_client_target, FleetClientPeerInput,
};
use crate::iroh_transport::{
    bind_endpoint_with_profile, ensure_stream_eof, evict_managed_quic_conn,
    finish_bounded_connection, init_live_allowed_peers, live_allowed_peer_count, live_allows_peer,
    live_bind_profile_snapshot, load_secret_key_file, open_managed_quic_bi_stream,
    parse_bind_profile_flags, read_bounded_payload, read_exact_chunked, swap_live_allowed_peers,
    validate_peer_addr_for_profile, verify_bao_json_for_digest, write_frame, LiveAllowedPeers,
    ManagedQuicConn, PerPeerStreamGuard, PerPeerStreamLimiter, TransportBindProfile,
    E_TRANSPORT_PEER_UNAUTHORIZED, MAX_CONCURRENT_CONNS_PER_PEER, MAX_PEER_NODE_CONCURRENT_CONNS,
    MAX_PEER_NODE_CONCURRENT_STREAMS, MAX_STREAMS_PER_PEER,
};

/// ALPN protocol identifier for Noble's live `NPC1` proof-cache QUIC + 4 KiB Bao P2P sync.
pub const NOBLE_UCM_CACHE_SYNC_ALPN: &[u8] = b"noble-ucm-cache-sync/v1";

/// Canonical filename for the atomic `NPC1` proof-cache HAMT root pointer under `<store>/`.
pub const PROOF_CACHE_ROOT_FILENAME: &str = "ucm-proof-cache.root";

/// Hard wire cap on inbound cache-sync requests (`128 KiB`).
pub const MAX_CACHE_SYNC_REQ_BYTES: usize = 128 * 1024;

/// Hard wire cap on cache-sync response envelopes including 4 KiB Bao framing (`20 MiB`).
pub const MAX_CACHE_SYNC_RESP_BYTES: usize = 20 * 1024 * 1024;

/// Hard cap on unique blobs transferred in a single proof-cache sync session.
pub const MAX_CACHE_SYNC_BLOBS: usize = 4096;

/// Hard cap on total decoded blob bytes transferred in a single proof-cache sync session (`64 MiB`).
pub const MAX_CACHE_SYNC_TOTAL_BYTES: usize = 64 * 1024 * 1024;

/// Hard cap on total accepted bi-streams per single QUIC connection.
pub const MAX_CACHE_SYNC_STREAMS_PER_CONN: usize = 1024;

/// Strict wall-clock timeout enforced on each inbound and outbound QUIC bi-stream.
pub const CACHE_SYNC_STREAM_TIMEOUT: Duration = Duration::from_secs(10);

/// Strict idle timeout enforced on open inbound QUIC connections waiting for `accept_bi()`.
pub const CACHE_SYNC_CONN_IDLE_TIMEOUT: Duration = Duration::from_secs(15);

/// Wire frame kind tag for bounded `NPC1` proof-cache sync requests.
pub const CACHE_SYNC_REQ_KIND: u8 = 0x01;

/// Wire frame status byte for successful cache-sync RPC responses.
pub const CACHE_SYNC_RESP_STATUS_OK: u8 = 0x00;

/// Wire frame status byte for fail-closed cache-sync RPC errors.
pub const CACHE_SYNC_RESP_STATUS_ERR: u8 = 0x01;

/// Fail-closed error code: wire payload, blob count, or byte budget exceeded hard cap.
pub const E_CACHE_SYNC_WIRE_LIMIT: &str = "E_CACHE_SYNC_WIRE_LIMIT";
/// Fail-closed error code: remote peer returned tampered, non-loopback, or inconsistent data.
pub const E_CACHE_SYNC_REMOTE_TAMPER: &str = "E_CACHE_SYNC_REMOTE_TAMPER";
/// Fail-closed error code: required proof-cache or referenced CAS blob missing on remote peer.
pub const E_CACHE_SYNC_BLOB_MISSING: &str = "E_CACHE_SYNC_BLOB_MISSING";

const MAX_CACHE_TRACKED_PEERS: usize = 512;

/// Canonical schema string for [`UcmCacheServerMetricsSnapshot`] (`GetHealth` RPC).
pub const UCM_CACHE_HEALTH_SCHEMA: &str = "noble.ucm-health.v1";

/// Live operational health & metrics snapshot returned by `GetHealth` on
/// [`IrohUcmCacheSyncServer`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmCacheServerMetricsSnapshot {
    pub schema: String,
    pub service: String,
    pub endpoint_id: String,
    pub bind_mode: String,
    pub allowed_peer_count: usize,
    pub served_requests: u64,
    pub rejected_unauthorized_peers: u64,
    pub blobs_served: u64,
    pub bytes_served: u64,
}

/// Request envelope sent over `NOBLE_UCM_CACHE_SYNC_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum CacheSyncWireRequest {
    GetHealth,
    GetCacheRoot,
    FetchCacheBlobBao {
        digest_hex: String,
    },
    DiffCacheBlobs {
        local_root_hex: Option<String>,
        have_digests: Vec<String>,
    },
}

/// Response envelope returned over `NOBLE_UCM_CACHE_SYNC_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CacheSyncWireResponse {
    Health(UcmCacheServerMetricsSnapshot),
    CacheRoot {
        root_hex: Option<String>,
    },
    BlobBao {
        bao_json: String,
    },
    DiffBlobsResp {
        remote_root_hex: Option<String>,
        missing_digests: Vec<String>,
    },
    NotFound,
}

/// Verified delta-sync report returned by [`sync_proof_cache_over_quic_bao`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCacheSyncReport {
    pub old_cache_root: Option<Blake3Hex32>,
    pub new_cache_root: Option<Blake3Hex32>,
    pub blobs_transferred: usize,
    pub bytes_transferred: usize,
    pub nodes_visited: usize,
    pub subtrees_skipped: usize,
    pub wire_fetches: usize,
    pub bao_verified: bool,
    pub execution_admitted: bool,
}

// ---------------------------------------------------------------------------
// Symlink-Safe Store Helpers (Strictly via `noble_store_core`)
// ---------------------------------------------------------------------------

fn read_cache_root_file(store_dir: &Path) -> Result<Option<Blake3Hex32>, String> {
    read_proof_cache_root_file(store_dir).map_err(|e| e.to_string())
}

fn open_existing_blobs_if_present(
    store_dir: &Path,
    require_when_root_exists: bool,
) -> Result<Option<ShardedDiskBlobStore>, String> {
    let resolved = resolve_out_dir_path(store_dir).map_err(|e| e.to_string())?;
    reject_symlink_in_path(&resolved, true).map_err(|e| e.to_string())?;
    let blobs_dir = resolved.join("blobs");
    reject_symlink_in_path(&blobs_dir, true).map_err(|e| e.to_string())?;
    match ShardedDiskBlobStore::open_existing(blobs_dir) {
        Ok(store) => Ok(Some(store)),
        Err(err) => {
            let msg = err.to_string();
            if require_when_root_exists
                || msg.contains("symlink")
                || msg.contains("must be a non-symlink directory")
                || msg.contains("parent traversal")
            {
                Err(msg)
            } else {
                Ok(None)
            }
        }
    }
}

enum LocalCacheReadView {
    Disk(ShardedDiskBlobStore),
    Empty(InMemorySlotStorage),
}

impl SlotStoragePort for LocalCacheReadView {
    fn put_contract(&mut self, _entry: &ContractStoreEntry) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "LocalCacheReadView is read-only".to_string(),
        ))
    }

    fn get_contract(
        &self,
        _contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        Ok(None)
    }

    fn put_blob_verified(
        &mut self,
        _expected_digest: &Blake3Hex32,
        _bytes: &[u8],
    ) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "LocalCacheReadView is read-only".to_string(),
        ))
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        match self {
            Self::Disk(store) => store.get_blob(digest),
            Self::Empty(mem) => mem.get_blob(digest),
        }
    }

    fn read_active_slot(&self, _abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(None)
    }

    fn commit_slot_atomic(&mut self, _slot: VerifiedImplSlot) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "LocalCacheReadView is read-only".to_string(),
        ))
    }
}

// ---------------------------------------------------------------------------
// Framing & Loopback Peer Guard (Gate 5)
// ---------------------------------------------------------------------------

fn validate_peer_addr_for_cache_profile(
    peer_addr: &EndpointAddr,
    profile: &TransportBindProfile,
) -> Result<(), String> {
    validate_peer_addr_for_profile(peer_addr, profile).map_err(|e| match profile {
        TransportBindProfile::LoopbackOnly => {
            format!("{E_CACHE_SYNC_REMOTE_TAMPER}: {e}")
        }
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers: _,
        }
        | TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers: _,
            relay_url: _,
        } => e.to_string(),
    })
}

async fn write_cache_err(
    send: &mut iroh::endpoint::SendStream,
    msg: &str,
) -> Result<(), CoreError> {
    write_frame(send, CACHE_SYNC_RESP_STATUS_ERR, msg.as_bytes()).await
}

async fn read_cache_request(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<CacheSyncWireRequest, String> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| format!("read cache-sync request header failed: {e}"))?;
    let kind = header[0];
    if kind != CACHE_SYNC_REQ_KIND {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: unknown cache-sync request frame kind 0x{kind:02x}"
        ));
    }
    let len_u32 = u32::from_be_bytes([header[1], header[2], header[3], header[4]]);
    let len = usize::try_from(len_u32)
        .map_err(|_| format!("{E_CACHE_SYNC_WIRE_LIMIT}: request length overflows usize"))?;
    if len > MAX_CACHE_SYNC_REQ_BYTES {
        return Err(format!(
            "{E_CACHE_SYNC_WIRE_LIMIT}: request {len} bytes exceeds cap {MAX_CACHE_SYNC_REQ_BYTES}"
        ));
    }
    let payload = read_exact_chunked(recv, len)
        .await
        .map_err(|e| e.to_string())?;
    ensure_stream_eof(recv).await.map_err(|e| e.to_string())?;
    reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
    serde_json::from_slice(&payload).map_err(|e| format!("malformed cache-sync request JSON: {e}"))
}

// ---------------------------------------------------------------------------
// IrohUcmCacheSyncServer (Loopback-Only)
// ---------------------------------------------------------------------------

/// Iroh QUIC server exposing a local `NPC1` proof-cache HAMT over `NOBLE_UCM_CACHE_SYNC_ALPN`
/// with 4 KiB Bao streaming verification (loopback-only by default, with explicit opt-in
/// [`TransportBindProfile::AuthenticatedBind`]).
#[derive(Clone)]
pub struct IrohUcmCacheSyncServer {
    endpoint: Endpoint,
    store_dir: Arc<PathBuf>,
    bind_profile: Arc<TransportBindProfile>,
    allowed_peers: LiveAllowedPeers,
    served_requests: Arc<AtomicU64>,
    rejected_unauthorized_peers: Arc<AtomicU64>,
    blobs_served: Arc<AtomicU64>,
    bytes_served: Arc<AtomicU64>,
}

impl IrohUcmCacheSyncServer {
    /// Bind a real `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`).
    pub async fn bind_loopback(store_dir: PathBuf) -> Result<Self, CoreError> {
        Self::bind_with_profile(store_dir, None, TransportBindProfile::LoopbackOnly).await
    }

    /// Bind a real `iroh::Endpoint` under an explicit [`TransportBindProfile`]
    /// (`LoopbackOnly` or opt-in `AuthenticatedBind` requiring persisted key + allowlist).
    pub async fn bind_with_profile(
        store_dir: PathBuf,
        secret_key: Option<SecretKey>,
        profile: TransportBindProfile,
    ) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(&store_dir)?;
        reject_symlink_in_path(&resolved, true)?;
        let endpoint = bind_endpoint_with_profile(
            vec![NOBLE_UCM_CACHE_SYNC_ALPN.to_vec()],
            secret_key,
            &profile,
        )
        .await?;
        let allowed_peers = init_live_allowed_peers(&profile);
        Ok(Self {
            endpoint,
            store_dir: Arc::new(resolved),
            bind_profile: Arc::new(profile),
            allowed_peers,
            served_requests: Arc::new(AtomicU64::new(0)),
            rejected_unauthorized_peers: Arc::new(AtomicU64::new(0)),
            blobs_served: Arc::new(AtomicU64::new(0)),
            bytes_served: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Return a live up-to-date [`TransportBindProfile`] snapshot reflecting rotated allowlists.
    #[must_use]
    pub fn bind_profile(&self) -> TransportBindProfile {
        live_bind_profile_snapshot(&self.bind_profile, &self.allowed_peers)
    }

    /// Atomically replace the active peer allowlist on an `AuthenticatedBind` server for
    /// zero-downtime key rotation.
    ///
    /// Fails closed with `E_TRANSPORT_AUTH_REQUIRED` if the server is `LoopbackOnly` or `next`
    /// is empty.
    pub fn reload_allowed_peers(&self, next: BTreeSet<EndpointId>) -> Result<(), CoreError> {
        swap_live_allowed_peers(&self.allowed_peers, next)
    }

    /// Return a live snapshot of operational health & metrics counters for this server.
    #[must_use]
    pub fn metrics_snapshot(&self) -> UcmCacheServerMetricsSnapshot {
        UcmCacheServerMetricsSnapshot {
            schema: UCM_CACHE_HEALTH_SCHEMA.to_string(),
            service: "ucm-cache-sync".to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            allowed_peer_count: live_allowed_peer_count(&self.allowed_peers),
            served_requests: self.served_requests.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            blobs_served: self.blobs_served.load(Ordering::Acquire),
            bytes_served: self.bytes_served.load(Ordering::Acquire),
        }
    }

    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    pub fn endpoint_id(&self) -> EndpointId {
        self.endpoint.id()
    }

    pub fn store_dir(&self) -> &Path {
        self.store_dir.as_path()
    }

    #[must_use]
    pub fn served_requests(&self) -> u64 {
        self.served_requests.load(Ordering::Acquire)
    }

    /// Spawn an unbounded background QUIC accept loop under strict concurrency & timeout bounds.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        self.spawn_accept_loop_bounded(None)
    }

    /// Spawn a background QUIC accept loop that exits cleanly after `max_requests` bi-stream
    /// requests have been reserved and handled (or runs indefinitely when `max_requests` is `None`).
    pub fn spawn_accept_loop_bounded(&self, max_requests: Option<usize>) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let ctx = Arc::new(CacheAcceptShared {
            endpoint_id: self.endpoint.id(),
            store_dir: Arc::clone(&self.store_dir),
            bind_profile: Arc::clone(&self.bind_profile),
            allowed_peers: self.allowed_peers.clone(),
            served_requests: Arc::clone(&self.served_requests),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
            blobs_served: Arc::clone(&self.blobs_served),
            bytes_served: Arc::clone(&self.bytes_served),
            reserved_requests: Arc::new(AtomicUsize::new(0)),
            stream_sem: Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS)),
            peer_conn_limiter: PerPeerStreamLimiter::new(
                MAX_CONCURRENT_CONNS_PER_PEER,
                MAX_CACHE_TRACKED_PEERS,
            ),
            peer_limiter: PerPeerStreamLimiter::new(MAX_STREAMS_PER_PEER, MAX_CACHE_TRACKED_PEERS),
            max_requests,
        });
        let conn_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_CONNS));
        let (shutdown_tx, mut shutdown_rx) = watch::channel(false);

        tokio::spawn(async move {
            if max_requests == Some(0) {
                return;
            }
            let mut conn_tasks: JoinSet<()> = JoinSet::new();
            loop {
                if *shutdown_rx.borrow() {
                    break;
                }
                let incoming = tokio::select! {
                    changed = shutdown_rx.changed() => match changed {
                        Ok(()) if *shutdown_rx.borrow() => break,
                        Ok(()) => continue,
                        Err(_) => break,
                    },
                    maybe_inc = endpoint.accept() => match maybe_inc {
                        Some(inc) => inc,
                        None => break,
                    },
                };
                while conn_tasks.try_join_next().is_some() {}
                let Ok(conn_permit) = Arc::clone(&conn_sem).try_acquire_owned() else {
                    drop(incoming);
                    continue;
                };
                let ctx_conn = Arc::clone(&ctx);
                let tx_conn = shutdown_tx.clone();
                let rx_conn = shutdown_tx.subscribe();
                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    serve_cache_connection(incoming, ctx_conn, tx_conn, rx_conn).await;
                });
            }
            while conn_tasks.join_next().await.is_some() {}
            if max_requests.is_some() {
                tokio::time::sleep(Duration::from_millis(50)).await;
            }
        })
    }

    /// Gracefully close the underlying Iroh QUIC endpoint.
    pub async fn close(self) {
        self.endpoint.close().await;
    }
}

pub(crate) struct CacheAcceptShared {
    pub(crate) endpoint_id: EndpointId,
    pub(crate) store_dir: Arc<PathBuf>,
    pub(crate) bind_profile: Arc<TransportBindProfile>,
    pub(crate) allowed_peers: LiveAllowedPeers,
    pub(crate) served_requests: Arc<AtomicU64>,
    pub(crate) rejected_unauthorized_peers: Arc<AtomicU64>,
    pub(crate) blobs_served: Arc<AtomicU64>,
    pub(crate) bytes_served: Arc<AtomicU64>,
    pub(crate) reserved_requests: Arc<AtomicUsize>,
    pub(crate) stream_sem: Arc<Semaphore>,
    pub(crate) peer_conn_limiter: PerPeerStreamLimiter,
    pub(crate) peer_limiter: PerPeerStreamLimiter,
    pub(crate) max_requests: Option<usize>,
}

impl CacheAcceptShared {
    fn metrics_snapshot(&self) -> UcmCacheServerMetricsSnapshot {
        UcmCacheServerMetricsSnapshot {
            schema: UCM_CACHE_HEALTH_SCHEMA.to_string(),
            service: "ucm-cache-sync".to_string(),
            endpoint_id: self.endpoint_id.to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            allowed_peer_count: live_allowed_peer_count(&self.allowed_peers),
            served_requests: self.served_requests.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            blobs_served: self.blobs_served.load(Ordering::Acquire),
            bytes_served: self.bytes_served.load(Ordering::Acquire),
        }
    }
}

pub(crate) struct CacheStreamPermits {
    _stream_permit: OwnedSemaphorePermit,
    _peer_guard: PerPeerStreamGuard,
}

impl CacheStreamPermits {
    pub(crate) fn new(stream_permit: OwnedSemaphorePermit, peer_guard: PerPeerStreamGuard) -> Self {
        Self {
            _stream_permit: stream_permit,
            _peer_guard: peer_guard,
        }
    }
}

fn reserve_cache_request(
    reserved: &AtomicUsize,
    max_requests: Option<usize>,
    shutdown_tx: &watch::Sender<bool>,
) -> bool {
    let Some(cap) = max_requests else {
        return true;
    };
    let res = reserved.fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
        if cur < cap {
            Some(cur.saturating_add(1))
        } else {
            None
        }
    });
    match res {
        Ok(prev) => {
            if prev.saturating_add(1) >= cap {
                match shutdown_tx.send(true) {
                    Ok(()) | Err(_) => {}
                }
            }
            true
        }
        Err(_) => {
            match shutdown_tx.send(true) {
                Ok(()) | Err(_) => {}
            }
            false
        }
    }
}

fn spawn_cache_stream_task(
    stream_tasks: &mut JoinSet<()>,
    ctx: &Arc<CacheAcceptShared>,
    remote_id: EndpointId,
    mut send: iroh::endpoint::SendStream,
    mut recv: iroh::endpoint::RecvStream,
    permits: Arc<CacheStreamPermits>,
) {
    let cancelled = Arc::new(AtomicBool::new(false));
    let ctx_stream = Arc::clone(ctx);
    stream_tasks.spawn(async move {
        let timed = tokio::time::timeout(
            CACHE_SYNC_STREAM_TIMEOUT,
            handle_cache_bi_stream(
                Arc::clone(&ctx_stream),
                remote_id,
                &mut send,
                &mut recv,
                permits,
                Arc::clone(&cancelled),
            ),
        )
        .await;
        if timed.is_err() {
            cancelled.store(true, Ordering::Release);
        }
    });
}

enum CacheStreamPermitResult {
    Acquired(Arc<CacheStreamPermits>),
    Saturated,
    MaxRequestsReached,
}

fn acquire_cache_stream_permits(
    ctx: &CacheAcceptShared,
    remote_id: EndpointId,
    shutdown_tx: &watch::Sender<bool>,
) -> CacheStreamPermitResult {
    let Ok(stream_permit) = Arc::clone(&ctx.stream_sem).try_acquire_owned() else {
        return CacheStreamPermitResult::Saturated;
    };
    let Some(peer_guard) = ctx.peer_limiter.try_acquire(remote_id) else {
        drop(stream_permit);
        return CacheStreamPermitResult::Saturated;
    };
    if !reserve_cache_request(&ctx.reserved_requests, ctx.max_requests, shutdown_tx) {
        drop(peer_guard);
        drop(stream_permit);
        return CacheStreamPermitResult::MaxRequestsReached;
    }
    CacheStreamPermitResult::Acquired(Arc::new(CacheStreamPermits {
        _stream_permit: stream_permit,
        _peer_guard: peer_guard,
    }))
}

async fn serve_cache_connection(
    incoming: iroh::endpoint::Incoming,
    ctx: Arc<CacheAcceptShared>,
    shutdown_tx: watch::Sender<bool>,
    mut shutdown_rx: watch::Receiver<bool>,
) {
    let Ok(Ok(conn)) = tokio::time::timeout(CACHE_SYNC_STREAM_TIMEOUT, incoming).await else {
        return;
    };
    let remote_id = conn.remote_id();
    if !live_allows_peer(&ctx.allowed_peers, &remote_id) {
        ctx.rejected_unauthorized_peers
            .fetch_add(1, Ordering::AcqRel);
        conn.close(4u32.into(), E_TRANSPORT_PEER_UNAUTHORIZED.as_bytes());
        return;
    }
    let Some(_peer_conn_guard) = ctx.peer_conn_limiter.try_acquire(remote_id) else {
        conn.close(1u32.into(), b"peer conn limit");
        return;
    };
    let mut stream_tasks: JoinSet<()> = JoinSet::new();
    let mut accepted_streams = 0usize;
    let mut close_reason: Option<(u32, &'static [u8])> = None;

    while !*shutdown_rx.borrow() {
        if accepted_streams >= MAX_CACHE_SYNC_STREAMS_PER_CONN {
            close_reason = Some((3u32, b"max streams per conn"));
            break;
        }
        let accepted = tokio::select! {
            changed = shutdown_rx.changed() => match changed {
                Ok(()) if *shutdown_rx.borrow() => break,
                Ok(()) => continue,
                Err(_) => break,
            },
            res = tokio::time::timeout(CACHE_SYNC_CONN_IDLE_TIMEOUT, conn.accept_bi()) => match res {
                Ok(Ok(pair)) => pair,
                Ok(Err(_)) => break,
                Err(_) => {
                    close_reason = Some((2u32, b"idle timeout"));
                    break;
                }
            },
        };
        if !live_allows_peer(&ctx.allowed_peers, &remote_id) {
            ctx.rejected_unauthorized_peers
                .fetch_add(1, Ordering::AcqRel);
            conn.close(4u32.into(), E_TRANSPORT_PEER_UNAUTHORIZED.as_bytes());
            drop(accepted);
            break;
        }
        accepted_streams = accepted_streams.saturating_add(1);
        while stream_tasks.try_join_next().is_some() {}
        match acquire_cache_stream_permits(&ctx, remote_id, &shutdown_tx) {
            CacheStreamPermitResult::Acquired(permits) => {
                spawn_cache_stream_task(
                    &mut stream_tasks,
                    &ctx,
                    remote_id,
                    accepted.0,
                    accepted.1,
                    permits,
                );
            }
            CacheStreamPermitResult::Saturated => continue,
            CacheStreamPermitResult::MaxRequestsReached => break,
        }
    }
    while stream_tasks.join_next().await.is_some() {}
    let shutting_down = *shutdown_rx.borrow();
    finish_bounded_connection(&conn, close_reason, shutting_down).await;
}

async fn ensure_cache_peer_authorized(
    ctx: &CacheAcceptShared,
    remote_id: &EndpointId,
    cancelled: &AtomicBool,
    send: &mut iroh::endpoint::SendStream,
) -> Result<bool, CoreError> {
    if !cancelled.load(Ordering::Acquire) && live_allows_peer(&ctx.allowed_peers, remote_id) {
        return Ok(true);
    }
    ctx.rejected_unauthorized_peers
        .fetch_add(1, Ordering::AcqRel);
    write_cache_err(
        send,
        &format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{remote_id}` is not in allowed_peers"
        ),
    )
    .await?;
    Ok(false)
}

pub(crate) async fn handle_cache_bi_stream(
    ctx: Arc<CacheAcceptShared>,
    remote_id: EndpointId,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
    permits: Arc<CacheStreamPermits>,
    cancelled: Arc<AtomicBool>,
) -> Result<(), CoreError> {
    if !ensure_cache_peer_authorized(&ctx, &remote_id, &cancelled, send).await? {
        return Ok(());
    }
    ctx.served_requests.fetch_add(1, Ordering::AcqRel);
    let req = match read_cache_request(recv).await {
        Ok(r) => r,
        Err(msg) => return write_cache_err(send, &msg).await,
    };
    if !ensure_cache_peer_authorized(&ctx, &remote_id, &cancelled, send).await? {
        return Ok(());
    }
    let (resp, served_blob_bytes) = if matches!(req, CacheSyncWireRequest::GetHealth) {
        (CacheSyncWireResponse::Health(ctx.metrics_snapshot()), None)
    } else {
        let store_path = (*ctx.store_dir).clone();
        let cancelled_worker = Arc::clone(&cancelled);
        let permits_worker = Arc::clone(&permits);
        let dispatch_res = tokio::task::spawn_blocking(move || {
            let _keep_permits = permits_worker;
            dispatch_cache_request(&store_path, req, &cancelled_worker)
        })
        .await
        .map_err(|e| CoreError::Transport(format!("cache-sync worker join failed: {e}")))?;

        match dispatch_res {
            Ok(pair) => pair,
            Err(msg) => return write_cache_err(send, &msg).await,
        }
    };
    let resp_bytes = serde_json::to_vec(&resp)
        .map_err(|e| CoreError::Transport(format!("encode cache-sync resp failed: {e}")))?;
    if resp_bytes.len() > MAX_CACHE_SYNC_RESP_BYTES {
        return write_cache_err(
            send,
            &format!(
                "{E_CACHE_SYNC_WIRE_LIMIT}: response {} bytes exceeds {MAX_CACHE_SYNC_RESP_BYTES}",
                resp_bytes.len()
            ),
        )
        .await;
    }
    write_frame(send, CACHE_SYNC_RESP_STATUS_OK, &resp_bytes).await?;
    if let Some(blob_len) = served_blob_bytes {
        ctx.blobs_served.fetch_add(1, Ordering::AcqRel);
        ctx.bytes_served.fetch_add(blob_len, Ordering::AcqRel);
    }
    Ok(())
}

fn check_cancelled(cancelled: &AtomicBool) -> Result<(), String> {
    if cancelled.load(Ordering::Acquire) {
        return Err("cache-sync request cancelled after stream timeout".to_string());
    }
    Ok(())
}

fn dispatch_cache_request(
    store_dir: &Path,
    req: CacheSyncWireRequest,
    cancelled: &AtomicBool,
) -> Result<(CacheSyncWireResponse, Option<u64>), String> {
    check_cancelled(cancelled)?;
    match req {
        CacheSyncWireRequest::GetHealth => Err("GetHealth handled inline".to_string()),
        CacheSyncWireRequest::GetCacheRoot => {
            let root_opt = read_cache_root_file(store_dir)?;
            Ok((
                CacheSyncWireResponse::CacheRoot {
                    root_hex: root_opt.map(|d| d.to_hex()),
                },
                None,
            ))
        }
        CacheSyncWireRequest::FetchCacheBlobBao { digest_hex } => {
            let digest = Blake3Hex32::parse_hex(&digest_hex).map_err(|e| e.to_string())?;
            let Some(store) = open_existing_blobs_if_present(store_dir, false)? else {
                return Ok((CacheSyncWireResponse::NotFound, None));
            };
            let Some(raw) = store.get_blob(&digest).map_err(|e| e.to_string())? else {
                return Ok((CacheSyncWireResponse::NotFound, None));
            };
            let raw_len_u64 = u64::try_from(raw.len())
                .map_err(|_| format!("{E_CACHE_SYNC_WIRE_LIMIT}: blob length overflows u64"))?;
            let bao_stream = encode_bao_stream(&raw).map_err(|e| e.to_string())?;
            let bao_json = serde_json::to_string(&bao_stream)
                .map_err(|e| format!("encode Bao stream JSON: {e}"))?;
            Ok((
                CacheSyncWireResponse::BlobBao { bao_json },
                Some(raw_len_u64),
            ))
        }
        CacheSyncWireRequest::DiffCacheBlobs {
            local_root_hex,
            have_digests,
        } => handle_diff_cache_blobs(store_dir, local_root_hex, have_digests, cancelled)
            .map(|r| (r, None)),
    }
}

fn handle_diff_cache_blobs(
    store_dir: &Path,
    local_root_hex: Option<String>,
    have_digests: Vec<String>,
    cancelled: &AtomicBool,
) -> Result<CacheSyncWireResponse, String> {
    if have_digests.len() > MAX_CACHE_SYNC_BLOBS {
        return Err(format!(
            "{E_CACHE_SYNC_WIRE_LIMIT}: DiffCacheBlobs have_digests count {} exceeds \
             {MAX_CACHE_SYNC_BLOBS}",
            have_digests.len()
        ));
    }
    let remote_root_opt = read_cache_root_file(store_dir)?;
    let Some(remote_root) = remote_root_opt else {
        return Ok(CacheSyncWireResponse::DiffBlobsResp {
            remote_root_hex: None,
            missing_digests: Vec::new(),
        });
    };
    if let Some(ref local_hex) = local_root_hex {
        let local_root = Blake3Hex32::parse_hex(local_hex).map_err(|e| e.to_string())?;
        if local_root == remote_root {
            return Ok(CacheSyncWireResponse::DiffBlobsResp {
                remote_root_hex: Some(remote_root.to_hex()),
                missing_digests: Vec::new(),
            });
        }
    }
    let Some(store) = open_existing_blobs_if_present(store_dir, true)? else {
        return Err(format!(
            "{E_CACHE_SYNC_BLOB_MISSING}: cache root `{}` exists without blobs dir",
            remote_root.to_hex()
        ));
    };
    let mut have_set: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for hex in &have_digests {
        check_cancelled(cancelled)?;
        let d = Blake3Hex32::parse_hex(hex).map_err(|e| e.to_string())?;
        let _ = have_set.insert(d);
    }
    let mut reachable: BTreeSet<Blake3Hex32> = BTreeSet::new();
    hamt_collect_reachable(&store, &remote_root, &mut reachable).map_err(|e| e.to_string())?;
    let mut missing: Vec<String> = Vec::new();
    for d in reachable {
        check_cancelled(cancelled)?;
        if !have_set.contains(&d) {
            if missing.len() >= MAX_CACHE_SYNC_BLOBS {
                return Err(format!(
                    "{E_CACHE_SYNC_WIRE_LIMIT}: missing digest count exceeds {MAX_CACHE_SYNC_BLOBS}"
                ));
            }
            missing.push(d.to_hex());
        }
    }
    Ok(CacheSyncWireResponse::DiffBlobsResp {
        remote_root_hex: Some(remote_root.to_hex()),
        missing_digests: missing,
    })
}

fn validate_cache_health_snapshot(
    snap: &UcmCacheServerMetricsSnapshot,
    expected_peer_id: &EndpointId,
) -> Result<(), String> {
    if snap.schema != UCM_CACHE_HEALTH_SCHEMA {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: GetHealth schema `{}` != `{UCM_CACHE_HEALTH_SCHEMA}`",
            snap.schema
        ));
    }
    if snap.service != "ucm-cache-sync" {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: GetHealth service `{}` != `ucm-cache-sync`",
            snap.service
        ));
    }
    if snap.endpoint_id != expected_peer_id.to_string() {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: GetHealth endpoint_id `{}` disagrees with dialed peer `{expected_peer_id}`",
            snap.endpoint_id
        ));
    }
    if !TransportBindProfile::is_valid_label(&snap.bind_mode) {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: GetHealth unknown bind_mode `{}`",
            snap.bind_mode
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// IrohUcmCacheSyncClient & RemoteCacheBaoStorage
// ---------------------------------------------------------------------------

/// Pooled Iroh QUIC client for `NOBLE_UCM_CACHE_SYNC_ALPN` backed by RAII [`ManagedQuicConn`]
/// handles so concurrent tasks can safely share one client across cold starts and rotation.
pub struct IrohUcmCacheSyncClient {
    endpoint: Endpoint,
    peer_addr: EndpointAddr,
    rpc_timeout: Duration,
    wire_fetches: AtomicUsize,
    cached_conn: AsyncMutex<Option<(Arc<ManagedQuicConn>, usize)>>,
}

impl IrohUcmCacheSyncClient {
    /// Bind a loopback-only `IrohUcmCacheSyncClient` targeting `peer_addr`.
    pub async fn bind_loopback(peer_addr: EndpointAddr) -> Result<Self, String> {
        Self::bind_with_profile(peer_addr, None, &TransportBindProfile::LoopbackOnly).await
    }

    /// Bind an `IrohUcmCacheSyncClient` under an explicit [`TransportBindProfile`].
    pub async fn bind_with_profile(
        peer_addr: EndpointAddr,
        secret_key: Option<SecretKey>,
        profile: &TransportBindProfile,
    ) -> Result<Self, String> {
        validate_peer_addr_for_cache_profile(&peer_addr, profile)?;
        let endpoint = bind_endpoint_with_profile(Vec::new(), secret_key, profile)
            .await
            .map_err(|e| e.to_string())?;
        Ok(Self {
            endpoint,
            peer_addr,
            rpc_timeout: CACHE_SYNC_STREAM_TIMEOUT,
            wire_fetches: AtomicUsize::new(0),
            cached_conn: AsyncMutex::new(None),
        })
    }

    pub fn wire_fetches(&self) -> usize {
        self.wire_fetches.load(Ordering::Acquire)
    }

    pub async fn close(self) {
        let taken = self.cached_conn.lock().await.take();
        drop(taken);
        self.endpoint.close().await;
    }

    async fn evict_cached_conn(&self, managed: &ManagedQuicConn) {
        evict_managed_quic_conn(&self.cached_conn, managed).await;
    }

    async fn open_bi_stream(
        &self,
        active_conn: &mut Option<Arc<ManagedQuicConn>>,
    ) -> Result<
        (
            Arc<ManagedQuicConn>,
            iroh::endpoint::SendStream,
            iroh::endpoint::RecvStream,
        ),
        String,
    > {
        open_managed_quic_bi_stream(
            &self.cached_conn,
            &self.endpoint,
            &self.peer_addr,
            NOBLE_UCM_CACHE_SYNC_ALPN,
            MAX_CACHE_SYNC_STREAMS_PER_CONN,
            "cache-sync",
            active_conn,
        )
        .await
    }

    async fn rpc(
        &self,
        req: &CacheSyncWireRequest,
        max_resp_bytes: usize,
    ) -> Result<CacheSyncWireResponse, String> {
        let req_bytes = serde_json::to_vec(req)
            .map_err(|e| format!("encode cache-sync request failed: {e}"))?;
        if req_bytes.len() > MAX_CACHE_SYNC_REQ_BYTES {
            return Err(format!(
                "{E_CACHE_SYNC_WIRE_LIMIT}: outbound request {} bytes exceeds \
                 {MAX_CACHE_SYNC_REQ_BYTES}",
                req_bytes.len()
            ));
        }
        let mut active_conn: Option<Arc<ManagedQuicConn>> = None;
        let rpc_fut = async {
            let (managed, mut send, mut recv) = self.open_bi_stream(&mut active_conn).await?;
            if let Err(err) = write_frame(&mut send, CACHE_SYNC_REQ_KIND, &req_bytes).await {
                self.evict_cached_conn(&managed).await;
                return Err(err.to_string());
            }
            let (status, payload) = match read_bounded_payload(&mut recv, max_resp_bytes).await {
                Ok(pair) => pair,
                Err(err) => {
                    self.evict_cached_conn(&managed).await;
                    return Err(err.to_string());
                }
            };
            if status != CACHE_SYNC_RESP_STATUS_OK {
                let msg = String::from_utf8_lossy(&payload).into_owned();
                return Err(format!("remote peer rejected cache-sync RPC: {msg}"));
            }
            reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
            serde_json::from_slice(&payload)
                .map_err(|e| format!("malformed cache-sync response JSON: {e}"))
        };
        match tokio::time::timeout(self.rpc_timeout, rpc_fut).await {
            Ok(res) => res,
            Err(_) => {
                if let Some(managed) = active_conn {
                    self.evict_cached_conn(&managed).await;
                }
                Err("cache-sync QUIC RPC timed out".to_string())
            }
        }
    }

    /// Fetch the remote peer's live operational health & metrics snapshot over QUIC.
    pub async fn get_health(&self) -> Result<UcmCacheServerMetricsSnapshot, String> {
        let resp = self
            .rpc(&CacheSyncWireRequest::GetHealth, MAX_CACHE_SYNC_REQ_BYTES)
            .await?;
        match resp {
            CacheSyncWireResponse::Health(snap) => {
                validate_cache_health_snapshot(&snap, &self.peer_addr.id)?;
                Ok(snap)
            }
            CacheSyncWireResponse::CacheRoot { root_hex: _ }
            | CacheSyncWireResponse::BlobBao { bao_json: _ }
            | CacheSyncWireResponse::DiffBlobsResp {
                remote_root_hex: _,
                missing_digests: _,
            }
            | CacheSyncWireResponse::NotFound => Err(format!(
                "{E_CACHE_SYNC_REMOTE_TAMPER}: unexpected response variant to GetHealth"
            )),
        }
    }

    /// Fetch the remote peer's committed proof-cache HAMT root digest over QUIC.
    pub async fn get_cache_root(&self) -> Result<Option<Blake3Hex32>, String> {
        let resp = self
            .rpc(
                &CacheSyncWireRequest::GetCacheRoot,
                MAX_CACHE_SYNC_REQ_BYTES,
            )
            .await?;
        match resp {
            CacheSyncWireResponse::CacheRoot {
                root_hex: Some(hex),
            } => Ok(Some(
                Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?,
            )),
            CacheSyncWireResponse::CacheRoot { root_hex: None } => Ok(None),
            CacheSyncWireResponse::Health(_)
            | CacheSyncWireResponse::BlobBao { bao_json: _ }
            | CacheSyncWireResponse::DiffBlobsResp {
                remote_root_hex: _,
                missing_digests: _,
            }
            | CacheSyncWireResponse::NotFound => Err(format!(
                "{E_CACHE_SYNC_REMOTE_TAMPER}: unexpected response variant to GetCacheRoot"
            )),
        }
    }

    /// Fetch and 4 KiB Bao-verify a single proof-cache blob by BLAKE3 digest over QUIC.
    pub async fn fetch_blob_bao_verified(
        &self,
        digest: &Blake3Hex32,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        self.wire_fetches.fetch_add(1, Ordering::AcqRel);
        let req = CacheSyncWireRequest::FetchCacheBlobBao {
            digest_hex: digest.to_hex(),
        };
        let resp = self
            .rpc(&req, MAX_CACHE_SYNC_RESP_BYTES)
            .await
            .map_err(StoreError::Storage)?;
        match resp {
            CacheSyncWireResponse::BlobBao { bao_json } => {
                let verified = verify_bao_json_for_digest(&bao_json, digest)?;
                Ok(Some(verified))
            }
            CacheSyncWireResponse::NotFound => Ok(None),
            CacheSyncWireResponse::Health(_)
            | CacheSyncWireResponse::CacheRoot { root_hex: _ }
            | CacheSyncWireResponse::DiffBlobsResp {
                remote_root_hex: _,
                missing_digests: _,
            } => Err(StoreError::Storage(format!(
                "{E_CACHE_SYNC_REMOTE_TAMPER}: unexpected response variant to FetchCacheBlobBao"
            ))),
        }
    }
}

#[derive(Default)]
struct RemoteCacheState {
    entries: BTreeMap<Blake3Hex32, Vec<u8>>,
    total_fetched_bytes: usize,
    total_fetched_count: usize,
}

struct RemoteCacheBaoStorage {
    client: Arc<IrohUcmCacheSyncClient>,
    handle: Handle,
    state: Mutex<RemoteCacheState>,
}

impl RemoteCacheBaoStorage {
    fn new(client: Arc<IrohUcmCacheSyncClient>, handle: Handle) -> Self {
        Self {
            client,
            handle,
            state: Mutex::new(RemoteCacheState::default()),
        }
    }

    fn fetched_summary(&self) -> Result<(usize, usize), String> {
        let guard = self
            .state
            .lock()
            .map_err(|_| "remote cache lock poisoned".to_string())?;
        Ok((guard.entries.len(), guard.total_fetched_bytes))
    }
}

impl SlotStoragePort for RemoteCacheBaoStorage {
    fn put_contract(&mut self, _entry: &ContractStoreEntry) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteCacheBaoStorage is read-only".to_string(),
        ))
    }

    fn get_contract(
        &self,
        _contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        Ok(None)
    }

    fn put_blob_verified(
        &mut self,
        _expected_digest: &Blake3Hex32,
        _bytes: &[u8],
    ) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteCacheBaoStorage is read-only".to_string(),
        ))
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        {
            let guard = self
                .state
                .lock()
                .map_err(|_| StoreError::Storage("remote cache lock poisoned".to_string()))?;
            if let Some(bytes) = guard.entries.get(digest) {
                return Ok(Some(bytes.clone()));
            }
            if guard.total_fetched_count >= MAX_CACHE_SYNC_BLOBS
                || guard.total_fetched_count >= MAX_HAMT_REACHABLE_BLOBS
            {
                return Err(StoreError::Storage(format!(
                    "{E_CACHE_SYNC_WIRE_LIMIT}: fetched blob count exceeded {MAX_CACHE_SYNC_BLOBS}"
                )));
            }
        }
        let fetched = self
            .handle
            .block_on(self.client.fetch_blob_bao_verified(digest))?;
        let mut guard = self
            .state
            .lock()
            .map_err(|_| StoreError::Storage("remote cache lock poisoned".to_string()))?;
        guard.total_fetched_count = guard.total_fetched_count.saturating_add(1);
        if let Some(ref bytes) = fetched {
            if bytes.len() > MAX_BUNDLE_BYTES {
                return Err(StoreError::BlobTooLarge {
                    actual: bytes.len(),
                    max: MAX_BUNDLE_BYTES,
                });
            }
            let next_bytes = guard
                .total_fetched_bytes
                .checked_add(bytes.len())
                .filter(|&sum| sum <= MAX_CACHE_SYNC_TOTAL_BYTES)
                .ok_or_else(|| {
                    StoreError::Storage(format!(
                        "{E_CACHE_SYNC_WIRE_LIMIT}: total fetched bytes exceeded \
                         {MAX_CACHE_SYNC_TOTAL_BYTES}"
                    ))
                })?;
            guard.total_fetched_bytes = next_bytes;
            let _ = guard.entries.insert(digest.clone(), bytes.clone());
        }
        Ok(fetched)
    }

    fn read_active_slot(&self, _abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(None)
    }

    fn commit_slot_atomic(&mut self, _slot: VerifiedImplSlot) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteCacheBaoStorage is read-only".to_string(),
        ))
    }
}

// ---------------------------------------------------------------------------
// High-Level Delta-Only Proof-Cache Sync (In-Memory Verify + Monotonic L ∪ R)
// ---------------------------------------------------------------------------

fn verify_sync_blob_digest(expected: &Blake3Hex32, bytes: &[u8]) -> Result<(), StoreError> {
    let actual = Blake3Hex32::of_bytes(bytes);
    if &actual != expected {
        return Err(StoreError::BlobDigestMismatch {
            expected: expected.clone(),
            actual,
        });
    }
    Ok(())
}

struct MergeOverlayStorage<'a> {
    disk: &'a LocalCacheReadView,
    new_blobs: BTreeMap<Blake3Hex32, Vec<u8>>,
}

impl<'a> MergeOverlayStorage<'a> {
    const fn new(disk: &'a LocalCacheReadView) -> Self {
        Self {
            disk,
            new_blobs: BTreeMap::new(),
        }
    }
}

impl SlotStoragePort for MergeOverlayStorage<'_> {
    fn put_contract(&mut self, _entry: &ContractStoreEntry) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "MergeOverlayStorage does not support contracts".to_string(),
        ))
    }

    fn get_contract(
        &self,
        _contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        Ok(None)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        verify_sync_blob_digest(expected_digest, bytes)?;
        if !self.new_blobs.contains_key(expected_digest)
            && self.disk.get_blob(expected_digest)?.is_none()
        {
            if self.new_blobs.len() >= MAX_HAMT_REACHABLE_BLOBS {
                return Err(StoreError::Storage(format!(
                    "{E_CACHE_SYNC_WIRE_LIMIT}: merged HAMT scratch blob count exceeds \
                     {MAX_HAMT_REACHABLE_BLOBS}"
                )));
            }
            let _ = self
                .new_blobs
                .insert(expected_digest.clone(), bytes.to_vec());
        }
        Ok(())
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        if let Some(raw) = self.new_blobs.get(digest) {
            return Ok(Some(raw.clone()));
        }
        self.disk.get_blob(digest)
    }

    fn read_active_slot(&self, _abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(None)
    }

    fn commit_slot_atomic(&mut self, _slot: VerifiedImplSlot) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "MergeOverlayStorage does not support slot commits".to_string(),
        ))
    }
}

struct RemoteLeafRecord {
    key: Blake3Hex32,
    val: Blake3Hex32,
    extra_blobs: Vec<Blake3Hex32>,
}

struct CacheSyncWalkState {
    visited_nodes: BTreeSet<Blake3Hex32>,
    nodes_visited: usize,
    subtrees_skipped: usize,
    staged: BTreeMap<Blake3Hex32, Vec<u8>>,
    staged_bytes: usize,
    remote_leaves: Vec<RemoteLeafRecord>,
}

impl CacheSyncWalkState {
    const fn new() -> Self {
        Self {
            visited_nodes: BTreeSet::new(),
            nodes_visited: 0,
            subtrees_skipped: 0,
            staged: BTreeMap::new(),
            staged_bytes: 0,
            remote_leaves: Vec::new(),
        }
    }
}

fn child_index_for_nibble(bitmap: u16, nibble: u8) -> Option<usize> {
    let bit = 1u16 << u32::from(nibble);
    if (bitmap & bit) == 0 {
        return None;
    }
    let below_mask = bit.wrapping_sub(1);
    Some((bitmap & below_mask).count_ones() as usize)
}

fn add_staged_blob(
    staged: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    total_bytes: &mut usize,
    digest: Blake3Hex32,
    raw: Vec<u8>,
) -> Result<(), String> {
    if staged.contains_key(&digest) {
        return Ok(());
    }
    if staged.len() >= MAX_CACHE_SYNC_BLOBS {
        return Err(format!(
            "{E_CACHE_SYNC_WIRE_LIMIT}: staged blob count exceeds {MAX_CACHE_SYNC_BLOBS}"
        ));
    }
    let next_total = total_bytes
        .checked_add(raw.len())
        .filter(|&sum| sum <= MAX_CACHE_SYNC_TOTAL_BYTES)
        .ok_or_else(|| {
            format!("{E_CACHE_SYNC_WIRE_LIMIT}: staged bytes exceed {MAX_CACHE_SYNC_TOTAL_BYTES}")
        })?;
    *total_bytes = next_total;
    let _ = staged.insert(digest, raw);
    Ok(())
}

fn read_overlay_blob(
    local_ro: &LocalCacheReadView,
    remote_storage: &RemoteCacheBaoStorage,
    staged: &BTreeMap<Blake3Hex32, Vec<u8>>,
    digest: &Blake3Hex32,
    label: &str,
) -> Result<(Vec<u8>, bool), String> {
    if let Some(staged_raw) = staged.get(digest) {
        verify_sync_blob_digest(digest, staged_raw).map_err(|e| e.to_string())?;
        return Ok((staged_raw.clone(), false));
    }
    if let Some(local_raw) = local_ro.get_blob(digest).map_err(|e| e.to_string())? {
        verify_sync_blob_digest(digest, &local_raw).map_err(|e| e.to_string())?;
        return Ok((local_raw, false));
    }
    let remote_raw = remote_storage
        .get_blob(digest)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| {
            format!(
                "{E_CACHE_SYNC_BLOB_MISSING}: remote {label} `{}` missing",
                digest.to_hex()
            )
        })?;
    verify_sync_blob_digest(digest, &remote_raw).map_err(|e| e.to_string())?;
    Ok((remote_raw, true))
}

fn stage_option_b_referenced_blobs(
    local_ro: &LocalCacheReadView,
    remote_storage: &RemoteCacheBaoStorage,
    entry: &ProofCacheEntry,
    staged: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    total_bytes: &mut usize,
) -> Result<Vec<Blake3Hex32>, String> {
    let ProofCachePayload::OptionBProof {
        npkg_v3_blob,
        proof_nld1_blob,
        semantics_blake3: _,
        nanoda_stack_bytes: _,
        con_ron_verified: _,
        leanchecker_verified: _,
        proven_step_bound: _,
        proven_stack_bytes: _,
    } = entry.payload()
    else {
        return Ok(Vec::new());
    };

    let (npkg_bytes, npkg_from_remote) = read_overlay_blob(
        local_ro,
        remote_storage,
        staged,
        npkg_v3_blob,
        "OptionBProof npkg_v3_blob",
    )?;
    let (proof_bytes, proof_from_remote) = read_overlay_blob(
        local_ro,
        remote_storage,
        staged,
        proof_nld1_blob,
        "OptionBProof proof_nld1_blob",
    )?;
    // Unconditionally validate .npkg v3 spec_id/abi_id/isa_tag + NLD1 wire + proof_entries
    // even when either blob already existed in staged or local_ro!
    entry
        .verify_option_b_blob_bytes(&npkg_bytes, &proof_bytes)
        .map_err(|e| e.to_string())?;

    if npkg_from_remote {
        add_staged_blob(staged, total_bytes, npkg_v3_blob.clone(), npkg_bytes)?;
    }
    if proof_from_remote {
        add_staged_blob(staged, total_bytes, proof_nld1_blob.clone(), proof_bytes)?;
    }
    Ok(vec![npkg_v3_blob.clone(), proof_nld1_blob.clone()])
}

fn load_local_internal_hamt(
    local_ro: &LocalCacheReadView,
    local_hash: &Blake3Hex32,
) -> Result<Option<(u16, Vec<Blake3Hex32>)>, String> {
    let Some(raw) = local_ro.get_blob(local_hash).map_err(|e| e.to_string())? else {
        return Ok(None);
    };
    verify_sync_blob_digest(local_hash, &raw).map_err(|e| e.to_string())?;
    match decode_proof_cache_hamt_node(&raw).map_err(|e| e.to_string())? {
        ProofCacheHamtNode::Internal { bitmap, children } => Ok(Some((bitmap, children))),
        ProofCacheHamtNode::Leaf { key: _, val: _ } => Ok(None),
    }
}

fn verify_and_collect_differing_leaf(
    local_ro: &LocalCacheReadView,
    remote_storage: &RemoteCacheBaoStorage,
    leaf_key: Blake3Hex32,
    leaf_val: Blake3Hex32,
    path_prefix: &[u8],
    state: &mut CacheSyncWalkState,
) -> Result<(), String> {
    validate_hamt_leaf_path_prefix(&leaf_key, path_prefix).map_err(|e| e.to_string())?;
    let (leaf_raw, leaf_from_remote) = read_overlay_blob(
        local_ro,
        remote_storage,
        &state.staged,
        &leaf_val,
        "NPC1 leaf value",
    )?;
    // Unconditionally decode as NPC1 and bind leaf_key + OptionBProof blobs even if leaf_val
    // already sat in local shared <store>/blobs (closes shared-CAS HamtLeaf bypass).
    let entry = ProofCacheEntry::decode_npc1(&leaf_raw).map_err(|e| e.to_string())?;
    let computed_key = cache_hamt_key(entry.key()).map_err(|e| e.to_string())?;
    if computed_key != leaf_key {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: HAMT leaf key `{}` disagrees with NPC1 key `{}`",
            leaf_key.to_hex(),
            computed_key.to_hex()
        ));
    }
    let extra_blobs = stage_option_b_referenced_blobs(
        local_ro,
        remote_storage,
        &entry,
        &mut state.staged,
        &mut state.staged_bytes,
    )?;
    if leaf_from_remote {
        add_staged_blob(
            &mut state.staged,
            &mut state.staged_bytes,
            leaf_val.clone(),
            leaf_raw,
        )?;
    }
    if state.remote_leaves.len() >= MAX_CACHE_SYNC_BLOBS {
        return Err(format!(
            "{E_CACHE_SYNC_WIRE_LIMIT}: differing remote leaf count exceeds {MAX_CACHE_SYNC_BLOBS}"
        ));
    }
    state.remote_leaves.push(RemoteLeafRecord {
        key: leaf_key,
        val: leaf_val,
        extra_blobs,
    });
    Ok(())
}

type HamtWalkFrame = (
    Option<Blake3Hex32>,
    Blake3Hex32,
    [u8; MAX_HAMT_DEPTH],
    usize,
);

fn push_differing_internal_children(
    local_ro: &LocalCacheReadView,
    local_node: Option<&Blake3Hex32>,
    bitmap: u16,
    children: &[Blake3Hex32],
    path: [u8; MAX_HAMT_DEPTH],
    depth: usize,
    stack: &mut Vec<HamtWalkFrame>,
) -> Result<(), String> {
    if depth >= MAX_HAMT_DEPTH {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: remote HAMT internal node at MAX_HAMT_DEPTH \
             ({MAX_HAMT_DEPTH})"
        ));
    }
    let local_internal = match local_node {
        Some(l_hash) => load_local_internal_hamt(local_ro, l_hash)?,
        None => None,
    };
    let mut child_idx = 0usize;
    let mut next_frames: Vec<(Option<Blake3Hex32>, Blake3Hex32, u8)> =
        Vec::with_capacity(children.len());
    for nib in 0u8..16u8 {
        let bit = 1u16 << u32::from(nib);
        if (bitmap & bit) != 0 {
            let r_child = children[child_idx].clone();
            child_idx = child_idx.saturating_add(1);
            let l_child = local_internal.as_ref().and_then(|(l_bm, l_kids)| {
                child_index_for_nibble(*l_bm, nib).map(|idx| l_kids[idx].clone())
            });
            next_frames.push((l_child, r_child, nib));
        }
    }
    for (l_child, r_child, nib) in next_frames.into_iter().rev() {
        let mut next_path = path;
        next_path[depth] = nib;
        stack.push((l_child, r_child, next_path, depth.saturating_add(1)));
    }
    Ok(())
}

fn check_walk_node_bounds(
    state: &mut CacheSyncWalkState,
    remote_node: &Blake3Hex32,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_HAMT_DEPTH {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: remote HAMT exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"
        ));
    }
    if !state.visited_nodes.insert(remote_node.clone()) {
        return Err(format!(
            "{E_CACHE_SYNC_REMOTE_TAMPER}: remote HAMT diamond-DAG shared node `{}`",
            remote_node.to_hex()
        ));
    }
    if state.nodes_visited >= MAX_CACHE_SYNC_BLOBS {
        return Err(format!(
            "{E_CACHE_SYNC_WIRE_LIMIT}: remote HAMT nodes visited exceeded {MAX_CACHE_SYNC_BLOBS}"
        ));
    }
    state.nodes_visited = state.nodes_visited.saturating_add(1);
    Ok(())
}

fn walk_differing_remote_hamt(
    local_ro: &LocalCacheReadView,
    remote_storage: &RemoteCacheBaoStorage,
    local_root: Option<&Blake3Hex32>,
    remote_root: &Blake3Hex32,
) -> Result<CacheSyncWalkState, String> {
    let mut state = CacheSyncWalkState::new();
    let mut stack: Vec<HamtWalkFrame> = vec![(
        local_root.cloned(),
        remote_root.clone(),
        [0u8; MAX_HAMT_DEPTH],
        0,
    )];

    while let Some((local_node, remote_node, path, depth)) = stack.pop() {
        if local_node.as_ref() == Some(&remote_node)
            && local_ro
                .get_blob(&remote_node)
                .map_err(|e| e.to_string())?
                .is_some()
        {
            state.subtrees_skipped = state.subtrees_skipped.saturating_add(1);
            continue;
        }
        check_walk_node_bounds(&mut state, &remote_node, depth)?;
        let (raw, _node_from_remote) = read_overlay_blob(
            local_ro,
            remote_storage,
            &state.staged,
            &remote_node,
            "HAMT node",
        )?;
        match decode_proof_cache_hamt_node(&raw).map_err(|e| e.to_string())? {
            ProofCacheHamtNode::Leaf { key, val } => {
                verify_and_collect_differing_leaf(
                    local_ro,
                    remote_storage,
                    key,
                    val,
                    &path[..depth],
                    &mut state,
                )?;
            }
            ProofCacheHamtNode::Internal { bitmap, children } => {
                push_differing_internal_children(
                    local_ro,
                    local_node.as_ref(),
                    bitmap,
                    &children,
                    path,
                    depth,
                    &mut stack,
                )?;
            }
        }
    }
    Ok(state)
}

fn merge_and_commit_verified_leaves(
    resolved_store: &Path,
    state: &CacheSyncWalkState,
) -> Result<(Option<Blake3Hex32>, Option<Blake3Hex32>), String> {
    let root_lock = ProofCacheRootLock::acquire(resolved_store).map_err(|e| e.to_string())?;
    let current_local_root = root_lock.read_root().map_err(|e| e.to_string())?;
    let local_under_lock =
        match open_existing_blobs_if_present(resolved_store, current_local_root.is_some())? {
            Some(disk) => LocalCacheReadView::Disk(disk),
            None => LocalCacheReadView::Empty(InMemorySlotStorage::new()),
        };

    let mut overlay = MergeOverlayStorage::new(&local_under_lock);
    let mut merged_root = current_local_root.clone();
    let mut inserted_staged_digests: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for leaf in &state.remote_leaves {
        // Monotonic L ∪ R merge: preserve all L-only keys and keep local value on key collision.
        let already_local = hamt_get(&overlay, merged_root.as_ref(), &leaf.key)
            .map_err(|e| e.to_string())?
            .is_some();
        if !already_local {
            let next = hamt_insert(&mut overlay, merged_root.as_ref(), &leaf.key, &leaf.val)
                .map_err(|e| e.to_string())?;
            merged_root = Some(next);
            let _ = inserted_staged_digests.insert(leaf.val.clone());
            for dep in &leaf.extra_blobs {
                let _ = inserted_staged_digests.insert(dep.clone());
            }
        }
    }

    if let Some(ref final_root) = merged_root {
        if current_local_root.as_ref() != Some(final_root) {
            // Collect strictly final_root-reachable HAMT blobs so zero dead intermediate
            // internal nodes or skipped colliding remote blobs are ever written to disk.
            let mut reachable: BTreeSet<Blake3Hex32> = BTreeSet::new();
            hamt_collect_reachable(&overlay, final_root, &mut reachable)
                .map_err(|e| e.to_string())?;
            let mut disk_store = ShardedDiskBlobStore::open(resolved_store.join("blobs"))
                .map_err(|e| e.to_string())?;
            for digest in &inserted_staged_digests {
                if let Some(raw) = state.staged.get(digest) {
                    disk_store
                        .put_blob_verified(digest, raw)
                        .map_err(|e| e.to_string())?;
                }
            }
            for (digest, raw) in &overlay.new_blobs {
                if reachable.contains(digest) {
                    disk_store
                        .put_blob_verified(digest, raw)
                        .map_err(|e| e.to_string())?;
                }
            }
            root_lock
                .write_root(final_root)
                .map_err(|e| e.to_string())?;
        }
    }
    Ok((current_local_root, merged_root))
}

fn execute_proof_cache_sync_blocking(
    resolved_store: PathBuf,
    local_root_opt: Option<Blake3Hex32>,
    remote_root: Blake3Hex32,
    client: Arc<IrohUcmCacheSyncClient>,
    handle: Handle,
) -> Result<ProofCacheSyncReport, String> {
    let local_ro = match open_existing_blobs_if_present(&resolved_store, local_root_opt.is_some())?
    {
        Some(disk) => LocalCacheReadView::Disk(disk),
        None => LocalCacheReadView::Empty(InMemorySlotStorage::new()),
    };

    if local_root_opt.as_ref() == Some(&remote_root) {
        let has_root = local_ro
            .get_blob(&remote_root)
            .map_err(|e| e.to_string())?
            .is_some();
        if has_root {
            return Ok(ProofCacheSyncReport {
                old_cache_root: local_root_opt,
                new_cache_root: Some(remote_root),
                blobs_transferred: 0,
                bytes_transferred: 0,
                nodes_visited: 0,
                subtrees_skipped: 1,
                wire_fetches: client.wire_fetches(),
                bao_verified: true,
                execution_admitted: false,
            });
        }
    }

    let remote_storage = RemoteCacheBaoStorage::new(Arc::clone(&client), handle);
    let state = walk_differing_remote_hamt(
        &local_ro,
        &remote_storage,
        local_root_opt.as_ref(),
        &remote_root,
    )?;
    let (blobs_transferred, bytes_transferred) = remote_storage.fetched_summary()?;
    let (old_cache_root, new_cache_root) =
        merge_and_commit_verified_leaves(&resolved_store, &state)?;

    Ok(ProofCacheSyncReport {
        old_cache_root,
        new_cache_root,
        blobs_transferred,
        bytes_transferred,
        nodes_visited: state.nodes_visited,
        subtrees_skipped: state.subtrees_skipped,
        wire_fetches: client.wire_fetches(),
        bao_verified: true,
        execution_admitted: false,
    })
}

async fn close_client_arc(client: Arc<IrohUcmCacheSyncClient>) {
    if let Ok(owned) = Arc::try_unwrap(client) {
        owned.close().await;
    }
}

async fn read_local_cache_root_async(
    resolved_store: PathBuf,
) -> Result<Option<Blake3Hex32>, String> {
    tokio::task::spawn_blocking(move || read_cache_root_file(&resolved_store))
        .await
        .map_err(|e| format!("cache-sync local root read join failed: {e}"))?
}

/// Synchronize missing `NPC1` proof/fuzz/test cache blobs from `peer_addr` into `local_store_dir`
/// over live loopback Iroh QUIC + 4 KiB Bao using `merkle_world::diff_hamt_roots`.
///
/// Validates every fetched `NMD1` HAMT node, leaf-key binding, `NPC1` entry, and referenced
/// `OptionBProof` `.npkg` v3 container in memory BEFORE writing anything to disk or updating
/// `<local_store_dir>/ucm-proof-cache.root`.
pub async fn sync_proof_cache_over_quic_bao(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
) -> Result<ProofCacheSyncReport, String> {
    sync_proof_cache_over_quic_bao_with_profile(
        local_store_dir,
        peer_addr,
        None,
        &TransportBindProfile::LoopbackOnly,
    )
    .await
}

/// Synchronize missing `NPC1` proof/fuzz/test cache blobs from `peer_addr` into `local_store_dir`
/// over live Iroh QUIC + 4 KiB Bao using an explicit [`TransportBindProfile`] and optional
/// persisted Ed25519 `SecretKey`.
pub async fn sync_proof_cache_over_quic_bao_with_profile(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<ProofCacheSyncReport, String> {
    let resolved_store = resolve_out_dir_path(local_store_dir).map_err(|e| e.to_string())?;
    reject_symlink_in_path(&resolved_store, true).map_err(|e| e.to_string())?;
    let client =
        Arc::new(IrohUcmCacheSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?);

    let outcome = sync_proof_cache_with_client(resolved_store, Arc::clone(&client)).await;
    close_client_arc(client).await;
    outcome
}

/// Query a live [`IrohUcmCacheSyncServer`]'s operational health & metrics snapshot over loopback.
pub async fn ucm_cache_health_over_quic(
    peer_addr: EndpointAddr,
) -> Result<UcmCacheServerMetricsSnapshot, String> {
    ucm_cache_health_over_quic_with_profile(peer_addr, None, &TransportBindProfile::LoopbackOnly)
        .await
}

/// Query a live [`IrohUcmCacheSyncServer`]'s operational health & metrics snapshot over QUIC using
/// an explicit [`TransportBindProfile`] and optional persisted Ed25519 `SecretKey`.
pub async fn ucm_cache_health_over_quic_with_profile(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmCacheServerMetricsSnapshot, String> {
    let client = IrohUcmCacheSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?;
    let outcome = client.get_health().await;
    client.close().await;
    outcome
}

async fn sync_proof_cache_with_client(
    resolved_store: PathBuf,
    client: Arc<IrohUcmCacheSyncClient>,
) -> Result<ProofCacheSyncReport, String> {
    let local_root_opt = read_local_cache_root_async(resolved_store.clone()).await?;
    let Some(remote_root) = client.get_cache_root().await? else {
        return Ok(ProofCacheSyncReport {
            old_cache_root: local_root_opt.clone(),
            new_cache_root: local_root_opt,
            blobs_transferred: 0,
            bytes_transferred: 0,
            nodes_visited: 0,
            subtrees_skipped: 0,
            wire_fetches: client.wire_fetches(),
            bao_verified: true,
            execution_admitted: false,
        });
    };
    let handle = Handle::current();
    tokio::task::spawn_blocking(move || {
        execute_proof_cache_sync_blocking(
            resolved_store,
            local_root_opt,
            remote_root,
            client,
            handle,
        )
    })
    .await
    .map_err(|e| format!("cache-sync blocking worker join failed: {e}"))?
}

// ---------------------------------------------------------------------------
// CLI Entrypoint: `noble-iroh-store ucm-cache-sync <serve|pull>`
// ---------------------------------------------------------------------------

fn assign_sync_flag_once(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    sub: &str,
) -> Result<(), String> {
    if val.is_empty() {
        return Err(format!(
            "flag `{flag}` requires a non-empty value for `{sub}`"
        ));
    }
    if val.starts_with("--") || val == "-h" {
        return Err(format!(
            "flag `{flag}` received flag-like value `{val}` for `{sub}`"
        ));
    }
    if slot.is_some() {
        return Err(format!("duplicate flag `{flag}` for `{sub}`"));
    }
    *slot = Some(val.to_string());
    Ok(())
}

struct ParsedCacheServeFlags {
    store_dir: PathBuf,
    max_requests: Option<usize>,
    secret_key_file: Option<PathBuf>,
    bind_profile: TransportBindProfile,
}

fn push_allow_peer_flag(
    allow_peers: &mut BTreeSet<EndpointId>,
    val: &str,
    sub: &str,
) -> Result<(), String> {
    if val.is_empty() || val.starts_with("--") || val == "-h" {
        return Err(format!(
            "flag `--allow-peer` received invalid value `{val}` for `{sub}`"
        ));
    }
    let id: EndpointId = val
        .trim()
        .parse()
        .map_err(|e| format!("invalid --allow-peer `{val}`: {e}"))?;
    let _ = allow_peers.insert(id);
    Ok(())
}

struct RawCacheServeFlags {
    store_dir: Option<String>,
    max_requests_raw: Option<String>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_peers: BTreeSet<EndpointId>,
}

fn apply_serve_flag_pair(
    raw: &mut RawCacheServeFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" => assign_sync_flag_once(&mut raw.store_dir, val, flag, "serve")?,
        "--max-requests" => assign_sync_flag_once(&mut raw.max_requests_raw, val, flag, "serve")?,
        "--bind-addr" => assign_sync_flag_once(&mut raw.bind_addr_raw, val, flag, "serve")?,
        "--secret-key-file" => assign_sync_flag_once(&mut raw.secret_key_raw, val, flag, "serve")?,
        "--allow-peer" => push_allow_peer_flag(&mut raw.allowed_peers, val, "serve")?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn parse_serve_flags(rest: &[String]) -> Result<ParsedCacheServeFlags, String> {
    let mut raw = RawCacheServeFlags {
        store_dir: None,
        max_requests_raw: None,
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_peers: BTreeSet::new(),
    };
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_serve_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `serve`"));
        }
        let Some(val) = rest.get(i.saturating_add(1)) else {
            return match arg {
                "--store-dir" | "--max-requests" | "--bind-addr" | "--secret-key-file"
                | "--allow-peer" => Err(format!("flag `{arg}` requires a value for `serve`")),
                _ => Err(format!("unexpected argument `{arg}` for `serve`")),
            };
        };
        if !apply_serve_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `serve`"));
        }
        i = i.saturating_add(2);
    }
    let store = PathBuf::from(
        raw.store_dir
            .ok_or_else(|| "missing required flag `--store-dir` for `serve`".to_string())?,
    );
    let max_requests = match raw.max_requests_raw {
        Some(s) => Some(
            s.parse::<usize>()
                .map_err(|e| format!("invalid --max-requests `{s}`: {e}"))?,
        ),
        None => None,
    };
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let bind_profile = parse_bind_profile_flags(
        raw.bind_addr_raw.as_deref(),
        secret_key_file.is_some(),
        raw.allowed_peers,
    )?;
    Ok(ParsedCacheServeFlags {
        store_dir: store,
        max_requests,
        secret_key_file,
        bind_profile,
    })
}

struct ParsedCachePullFlags {
    store_dir: PathBuf,
    peer_addr: EndpointAddr,
    secret_key_file: Option<PathBuf>,
    bind_profile: TransportBindProfile,
}

struct RawCachePullFlags {
    store_dir: Option<String>,
    peer_raw: Option<String>,
    peer_host: Option<String>,
    peer_id_raw: Option<String>,
    fleet_json_raw: Option<String>,
    port_raw: Option<String>,
    relay_url_raw: Option<String>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_peers: BTreeSet<EndpointId>,
}

fn apply_pull_flag_pair(
    raw: &mut RawCachePullFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" => assign_sync_flag_once(&mut raw.store_dir, val, flag, "pull")?,
        "--peer-addr-json" => assign_sync_flag_once(&mut raw.peer_raw, val, flag, "pull")?,
        "--peer-host" => assign_sync_flag_once(&mut raw.peer_host, val, flag, "pull")?,
        "--peer" => assign_sync_flag_once(&mut raw.peer_id_raw, val, flag, "pull")?,
        "--fleet-json" => assign_sync_flag_once(&mut raw.fleet_json_raw, val, flag, "pull")?,
        "--port" => assign_sync_flag_once(&mut raw.port_raw, val, flag, "pull")?,
        "--relay-url" => assign_sync_flag_once(&mut raw.relay_url_raw, val, flag, "pull")?,
        "--bind-addr" => assign_sync_flag_once(&mut raw.bind_addr_raw, val, flag, "pull")?,
        "--secret-key-file" => assign_sync_flag_once(&mut raw.secret_key_raw, val, flag, "pull")?,
        "--allow-peer" => push_allow_peer_flag(&mut raw.allowed_peers, val, "pull")?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn parse_pull_flags(rest: &[String]) -> Result<ParsedCachePullFlags, String> {
    let mut raw = RawCachePullFlags {
        store_dir: None,
        peer_raw: None,
        peer_host: None,
        peer_id_raw: None,
        fleet_json_raw: None,
        port_raw: None,
        relay_url_raw: None,
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_peers: BTreeSet::new(),
    };
    let mut i = 0usize;
    while i < rest.len() {
        let arg = rest[i].as_str();
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_pull_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `pull`"));
        }
        let Some(val) = rest.get(i.saturating_add(1)) else {
            return match arg {
                "--store-dir" | "--peer-addr-json" | "--peer-host" | "--peer" | "--fleet-json"
                | "--port" | "--relay-url" | "--bind-addr" | "--secret-key-file"
                | "--allow-peer" => Err(format!("flag `{arg}` requires a value for `pull`")),
                _ => Err(format!("unexpected argument `{arg}` for `pull`")),
            };
        };
        if !apply_pull_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `pull`"));
        }
        i = i.saturating_add(2);
    }
    let store_dir = PathBuf::from(
        raw.store_dir
            .ok_or_else(|| "missing required flag `--store-dir` for `pull`".to_string())?,
    );
    let udp_port = match raw.port_raw.as_deref() {
        Some(p) => Some(parse_udp_port_flag(p, "pull")?),
        None => None,
    };
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let (peer_addr, bind_profile) = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: raw.peer_raw,
            peer_host: raw.peer_host,
            peer_id_raw: raw.peer_id_raw,
            fleet_json_path: raw.fleet_json_raw.map(PathBuf::from),
            udp_port,
            bind_addr_raw: raw.bind_addr_raw,
            has_secret_key: secret_key_file.is_some(),
            allowed_peers: raw.allowed_peers,
            relay_url_raw: raw.relay_url_raw,
        },
        "pull",
    )?
    .into_parts();
    validate_peer_addr_for_cache_profile(&peer_addr, &bind_profile)?;
    Ok(ParsedCachePullFlags {
        store_dir,
        peer_addr,
        secret_key_file,
        bind_profile,
    })
}

async fn cmd_ucm_cache_sync_serve(rest: &[String]) -> Result<(), String> {
    let ParsedCacheServeFlags {
        store_dir,
        max_requests,
        secret_key_file,
        bind_profile,
    } = parse_serve_flags(rest)?;
    let secret_key = match secret_key_file {
        Some(ref path) => Some(load_secret_key_file(path)?),
        None => None,
    };
    let server =
        IrohUcmCacheSyncServer::bind_with_profile(store_dir.clone(), secret_key, bind_profile)
            .await
            .map_err(|e| e.to_string())?;
    let banner = serde_json::json!({
        "status": "ucm_cache_sync_serving",
        "alpn": String::from_utf8_lossy(NOBLE_UCM_CACHE_SYNC_ALPN),
        "bind_profile": server.bind_profile().label(),
        "endpoint_id": server.endpoint_id().to_string(),
        "endpoint_addr": server.endpoint_addr(),
        "store_dir": store_dir.display().to_string(),
        "max_requests": max_requests,
        "execution_admitted": false,
    });
    println!(
        "{}",
        serde_json::to_string(&banner).map_err(|e| e.to_string())?
    );
    let _ = std::io::stdout().flush();

    let accept_handle = server.spawn_accept_loop_bounded(max_requests);
    if max_requests.is_some() {
        accept_handle
            .await
            .map_err(|e| format!("ucm-cache-sync accept loop failed: {e}"))?;
    } else {
        tokio::select! {
            res = accept_handle => {
                res.map_err(|e| format!("ucm-cache-sync accept loop failed: {e}"))?;
            }
            _ = tokio::signal::ctrl_c() => {}
        }
    }
    server.close().await;
    Ok(())
}

async fn cmd_ucm_cache_sync_pull(rest: &[String]) -> Result<(), String> {
    let ParsedCachePullFlags {
        store_dir,
        peer_addr,
        secret_key_file,
        bind_profile,
    } = parse_pull_flags(rest)?;
    let secret_key = match secret_key_file {
        Some(ref path) => Some(load_secret_key_file(path)?),
        None => None,
    };
    let report = sync_proof_cache_over_quic_bao_with_profile(
        &store_dir,
        peer_addr,
        secret_key,
        &bind_profile,
    )
    .await?;
    let out = serde_json::json!({
        "status": "ucm_cache_synced_quic_bao",
        "bind_profile": bind_profile.label(),
        "store_dir": store_dir.display().to_string(),
        "old_cache_root": report.old_cache_root.as_ref().map(Blake3Hex32::to_hex),
        "new_cache_root": report.new_cache_root.as_ref().map(Blake3Hex32::to_hex),
        "blobs_transferred": report.blobs_transferred,
        "bytes_transferred": report.bytes_transferred,
        "nodes_visited": report.nodes_visited,
        "subtrees_skipped": report.subtrees_skipped,
        "wire_fetches": report.wire_fetches,
        "bao_verified": report.bao_verified,
        "execution_admitted": report.execution_admitted,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

/// CLI entrypoint for `noble-iroh-store ucm-cache-sync <serve|pull>`.
pub async fn cmd_ucm_cache_sync(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err(
            "usage: noble-iroh-store ucm-cache-sync <serve|pull> [flags...]\n  \
             serve --store-dir <DIR> [--max-requests <N>] \
             [--bind-addr <IP:PORT> --secret-key-file <PATH> --allow-peer <ID>...]\n  \
             pull  --store-dir <DIR> \
             (--peer-addr-json <JSON|FILE> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
             [--port <PORT>] [--relay-url <URL>] \
             [--bind-addr <IP:PORT>] [--secret-key-file <PATH>] [--allow-peer <ID>...]"
                .to_string(),
        );
    };
    let rest = &args[1..];
    match sub {
        "serve" => cmd_ucm_cache_sync_serve(rest).await,
        "pull" => cmd_ucm_cache_sync_pull(rest).await,
        other => Err(format!(
            "unknown ucm-cache-sync subcommand `{other}` (expected serve|pull)"
        )),
    }
}
