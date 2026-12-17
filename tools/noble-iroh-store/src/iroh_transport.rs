#![forbid(unsafe_code)]
//! Real `iroh` 1.5.0 QUIC Transport Adapter (strictly outside Noble's TCB).
//!
//! Uses real `iroh::Endpoint` + TLS 1.3 QUIC streams with ALPN `noble-world-store/v1`
//! to serve and fetch:
//! - Demand-filtered `DocIndex` listings (`impl/<abi_id>/*`)
//! - BLAKE3-verified `ImplBundle` blobs bounded strictly by `MAX_BUNDLE_BYTES`.
//!
//! Every peer is treated as Byzantine / untrusted: received blobs are size-capped
//! on the wire, BLAKE3-verified against their requested hash, and handed to
//! `WorldStoreSyncEngine` + `AdmissionVerifierPort` before any slot admission.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, RwLock};
use std::time::Duration;

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, EndpointId};
use serde::{Deserialize, Serialize};
use tokio::runtime::Handle;
use tokio::sync::Semaphore;
use tokio::task::{JoinHandle, JoinSet};

use crate::core::{
    reject_duplicate_json_keys, AbiId, AuthorId, BlobStorePort, BundleHash, CoreError,
    DiscoveryPort, DocIndexEntry, DocIndexPort, DocKey, ImplBundle, MAX_BUNDLE_BYTES,
    MAX_DOCS_PER_ABI,
};

/// ALPN protocol identifier for Noble's zero-trust world-store QUIC transport.
pub const NOBLE_WORLD_STORE_ALPN: &[u8] = b"noble-world-store/v1";

/// Hard cap on concurrent inbound QUIC connections on `IrohPeerNode`.
pub const MAX_PEER_NODE_CONCURRENT_CONNS: usize = 64;
/// Hard cap on concurrent inbound QUIC bi-streams on `IrohPeerNode`.
pub const MAX_PEER_NODE_CONCURRENT_STREAMS: usize = 128;
/// Hard cap on concurrent active bi-streams from any single remote peer `EndpointId`.
pub const MAX_STREAMS_PER_PEER: usize = 16;
/// Strict wall-clock timeout enforced on inbound world-store QUIC stream handlers.
pub const WORLD_STORE_STREAM_TIMEOUT: Duration = Duration::from_secs(10);

const MAX_TRACKED_STREAM_PEERS: usize = 512;
const MAX_REQUEST_BYTES: usize = 64 * 1024;
const MAX_INDEX_RESPONSE_BYTES: usize = 512 * 1024;
const READ_CHUNK_BYTES: usize = 16 * 1024;
const RESP_STATUS_OK: u8 = 0x00;
const RESP_STATUS_ERR: u8 = 0x01;

/// Bounded, leak-safe per-peer active stream concurrency limiter.
#[derive(Clone, Debug)]
pub(crate) struct PerPeerStreamLimiter {
    max_per_peer: usize,
    max_tracked_peers: usize,
    active: Arc<Mutex<BTreeMap<EndpointId, usize>>>,
}

pub(crate) struct PerPeerStreamGuard {
    peer_id: EndpointId,
    active: Arc<Mutex<BTreeMap<EndpointId, usize>>>,
}

impl Drop for PerPeerStreamGuard {
    fn drop(&mut self) {
        if let Ok(mut map) = self.active.lock() {
            let tracked = map.len();
            if let Some(&current) = map.get(&self.peer_id) {
                match noble_pcc_core::gossip_peer_core::plan_peer_stream_release(current, tracked) {
                    Ok((0, _)) => {
                        let _ = map.remove(&self.peer_id);
                    }
                    Ok((next, _)) => {
                        let _ = map.insert(self.peer_id, next);
                    }
                    Err(_) => {
                        let _ = map.remove(&self.peer_id);
                    }
                }
            }
        }
    }
}

impl PerPeerStreamLimiter {
    pub(crate) fn new(max_per_peer: usize, max_tracked_peers: usize) -> Self {
        Self {
            max_per_peer: max_per_peer.max(1),
            max_tracked_peers: max_tracked_peers.max(1),
            active: Arc::new(Mutex::new(BTreeMap::new())),
        }
    }

    pub(crate) fn try_acquire(&self, peer_id: EndpointId) -> Option<PerPeerStreamGuard> {
        let mut map = self.active.lock().ok()?;
        let tracked = map.len();
        let (current, already_tracked) = match map.get(&peer_id) {
            Some(&c) => (c, true),
            None => (0, false),
        };
        let (next_streams, _next_tracked) =
            noble_pcc_core::gossip_peer_core::plan_peer_stream_acquire(
                current,
                tracked,
                already_tracked,
                self.max_per_peer,
                self.max_tracked_peers,
            )
            .ok()?;
        map.insert(peer_id, next_streams);
        Some(PerPeerStreamGuard {
            peer_id,
            active: Arc::clone(&self.active),
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum WireRequest {
    ListImpls {
        abi_id_hex: String,
        max_entries: usize,
    },
    FetchBlob {
        bundle_hash_hex: String,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireIndexEntry {
    key: String,
    author: String,
    blob_hash_hex: String,
    claimed_len: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireIndexResponse {
    entries: Vec<WireIndexEntry>,
}

#[derive(Debug, Default)]
struct PeerStoreState {
    blobs: BTreeMap<BundleHash, Vec<u8>>,
    entries: Vec<DocIndexEntry>,
}

/// Real Iroh QUIC peer serving an untrusted doc index and content-addressed blob store.
#[derive(Clone)]
pub struct IrohPeerNode {
    endpoint: Endpoint,
    state: Arc<RwLock<PeerStoreState>>,
}

impl IrohPeerNode {
    /// Bind a real `iroh::Endpoint` using `presets::Minimal` (offline / loopback safe).
    pub async fn bind_loopback() -> Result<Self, CoreError> {
        let endpoint = Endpoint::builder(presets::Minimal)
            .alpns(vec![NOBLE_WORLD_STORE_ALPN.to_vec()])
            .bind()
            .await
            .map_err(|e| CoreError::Transport(format!("iroh endpoint bind failed: {e}")))?;
        Ok(Self {
            endpoint,
            state: Arc::new(RwLock::new(PeerStoreState::default())),
        })
    }

    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    pub fn endpoint_id(&self) -> EndpointId {
        self.endpoint.id()
    }

    /// Publish a self-consistent `ImplBundle` to this peer's blob store and doc index.
    pub fn publish_bundle(
        &self,
        author: AuthorId,
        bundle: &ImplBundle,
    ) -> Result<BundleHash, CoreError> {
        let wire_bytes = bundle.to_wire_bytes()?;
        let blob_hash = BundleHash::of_bytes(&wire_bytes);
        let entry = DocIndexEntry {
            key: bundle.doc_key(),
            author,
            blob_hash: blob_hash.clone(),
            claimed_len: wire_bytes.len() as u64,
        };
        let mut guard = self
            .state
            .write()
            .map_err(|_| CoreError::Transport("peer store lock poisoned".to_string()))?;
        guard.blobs.insert(blob_hash.clone(), wire_bytes);
        guard.entries.push(entry);
        Ok(blob_hash)
    }

    /// Insert arbitrary raw bytes under an arbitrary `DocIndexEntry` (used for
    /// hostile-peer tamper tests over real QUIC).
    pub fn publish_raw_entry(&self, entry: DocIndexEntry, raw_bytes: Vec<u8>) -> Result<(), CoreError> {
        let mut guard = self
            .state
            .write()
            .map_err(|_| CoreError::Transport("peer store lock poisoned".to_string()))?;
        guard.blobs.insert(entry.blob_hash.clone(), raw_bytes);
        guard.entries.push(entry);
        Ok(())
    }

    /// Spawn the background QUIC accept loop for this peer under strict connection,
    /// global stream, per-peer stream, and per-stream timeout bounds.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let state = Arc::clone(&self.state);
        let conn_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_CONNS));
        let stream_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS));
        let peer_limiter = PerPeerStreamLimiter::new(MAX_STREAMS_PER_PEER, MAX_TRACKED_STREAM_PEERS);
        tokio::spawn(async move {
            let mut conn_tasks: JoinSet<()> = JoinSet::new();
            while let Some(incoming) = endpoint.accept().await {
                while conn_tasks.try_join_next().is_some() {}
                let Ok(conn_permit) = Arc::clone(&conn_sem).try_acquire_owned() else {
                    drop(incoming);
                    continue;
                };
                let state_conn = Arc::clone(&state);
                let stream_sem_conn = Arc::clone(&stream_sem);
                let peer_limiter_conn = peer_limiter.clone();
                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    let Ok(Ok(conn)) =
                        tokio::time::timeout(WORLD_STORE_STREAM_TIMEOUT, incoming).await
                    else {
                        return;
                    };
                    let remote_id = conn.remote_id();
                    let mut stream_tasks: JoinSet<()> = JoinSet::new();
                    while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                        while stream_tasks.try_join_next().is_some() {}
                        let Ok(stream_permit) =
                            Arc::clone(&stream_sem_conn).try_acquire_owned()
                        else {
                            continue;
                        };
                        let Some(peer_guard) = peer_limiter_conn.try_acquire(remote_id) else {
                            drop(stream_permit);
                            continue;
                        };
                        let state_stream = Arc::clone(&state_conn);
                        stream_tasks.spawn(async move {
                            let _stream_permit = stream_permit;
                            let _peer_guard = peer_guard;
                            match tokio::time::timeout(
                                WORLD_STORE_STREAM_TIMEOUT,
                                handle_bi_stream(&state_stream, &mut send, &mut recv),
                            )
                            .await
                            {
                                Ok(Ok(())) | Ok(Err(_)) | Err(_) => {}
                            }
                        });
                    }
                    while stream_tasks.join_next().await.is_some() {}
                });
            }
            while conn_tasks.join_next().await.is_some() {}
        })
    }

    /// Gracefully close the underlying Iroh QUIC endpoint.
    pub async fn close(self) {
        self.endpoint.close().await;
    }
}

pub(crate) async fn write_frame(
    send: &mut iroh::endpoint::SendStream,
    status: u8,
    payload: &[u8],
) -> Result<(), CoreError> {
    let len_u32 = u32::try_from(payload.len())
        .map_err(|_| CoreError::Transport("frame length overflows u32".to_string()))?;
    send.write_all(&[status])
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC write status failed: {e}")))?;
    send.write_all(&len_u32.to_be_bytes())
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC write len failed: {e}")))?;
    send.write_all(payload)
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC write payload failed: {e}")))?;
    send.finish()
        .map_err(|e| CoreError::Transport(format!("QUIC finish failed: {e}")))?;
    Ok(())
}

/// Incrementally read exactly `len` bytes in bounded chunks (`<= READ_CHUNK_BYTES`)
/// so a hostile peer advertising a large length prefix cannot force upfront `vec![0u8; len]`
/// memory allocation before delivering actual bytes.
pub(crate) async fn read_exact_chunked(
    recv: &mut iroh::endpoint::RecvStream,
    len: usize,
) -> Result<Vec<u8>, CoreError> {
    let mut out = Vec::with_capacity(len.min(READ_CHUNK_BYTES));
    let mut chunk = [0u8; READ_CHUNK_BYTES];
    let mut remaining = len;
    while remaining > 0 {
        let to_read = remaining.min(READ_CHUNK_BYTES);
        let maybe_n = recv
            .read(&mut chunk[..to_read])
            .await
            .map_err(|e| CoreError::Transport(format!("QUIC chunked read failed: {e}")))?;
        match maybe_n {
            Some(0) | None => {
                return Err(CoreError::Transport(format!(
                    "QUIC stream truncated after {} of {len} advertised bytes",
                    out.len()
                )));
            }
            Some(n) => {
                out.extend_from_slice(&chunk[..n]);
                remaining = remaining.saturating_sub(n);
            }
        }
    }
    Ok(out)
}

pub(crate) async fn read_bounded_payload(
    recv: &mut iroh::endpoint::RecvStream,
    max_bytes: usize,
) -> Result<(u8, Vec<u8>), CoreError> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC read header failed: {e}")))?;
    let status = header[0];
    let len = u32::from_be_bytes([header[1], header[2], header[3], header[4]]) as usize;
    if len > max_bytes {
        return Err(CoreError::BundleTooLarge {
            actual: len,
            max: max_bytes,
        });
    }
    let buf = read_exact_chunked(recv, len).await?;
    Ok((status, buf))
}

async fn write_err_frame(
    send: &mut iroh::endpoint::SendStream,
    msg: &[u8],
) -> Result<(), CoreError> {
    write_frame(send, RESP_STATUS_ERR, msg).await
}

/// Serve one `NOBLE_WORLD_STORE_ALPN` bi-directional stream backed by any `BlobStorePort` + `DocIndexPort`.
pub(crate) async fn handle_world_store_bi_stream<B, D>(
    blobs: &B,
    docs: &D,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(), CoreError>
where
    B: BlobStorePort,
    D: DocIndexPort,
{
    let mut len_buf = [0u8; 4];
    recv.read_exact(&mut len_buf)
        .await
        .map_err(|e| CoreError::Transport(format!("read req len failed: {e}")))?;
    let req_len = u32::from_be_bytes(len_buf) as usize;
    if req_len > MAX_REQUEST_BYTES {
        return write_err_frame(send, b"request too large").await;
    }
    let req_buf = read_exact_chunked(recv, req_len).await?;
    if let Err(e) = reject_duplicate_json_keys(&req_buf) {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }

    let req: WireRequest = match serde_json::from_slice(&req_buf) {
        Ok(r) => r,
        Err(e) => {
            let msg = format!("bad request JSON: {e}");
            return write_err_frame(send, msg.as_bytes()).await;
        }
    };

    match req {
        WireRequest::ListImpls {
            abi_id_hex,
            max_entries,
        } => {
            let abi_id = match AbiId::parse_hex(&abi_id_hex) {
                Ok(a) => a,
                Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
            };
            let capped = max_entries.min(MAX_DOCS_PER_ABI.saturating_add(1));
            let entries: Vec<WireIndexEntry> = match docs.list_impls_for_abi(&abi_id, capped) {
                Ok(list) => list
                    .into_iter()
                    .map(|e| WireIndexEntry {
                        key: e.key.to_key_string(),
                        author: e.author.as_str().to_string(),
                        blob_hash_hex: e.blob_hash.to_hex(),
                        claimed_len: e.claimed_len,
                    })
                    .collect(),
                Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
            };
            let resp = WireIndexResponse { entries };
            let bytes = serde_json::to_vec(&resp)
                .map_err(|e| CoreError::Transport(format!("encode index resp failed: {e}")))?;
            write_frame(send, RESP_STATUS_OK, &bytes).await
        }
        WireRequest::FetchBlob { bundle_hash_hex } => {
            let hash = match BundleHash::parse_hex(&bundle_hash_hex) {
                Ok(h) => h,
                Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
            };
            match blobs.get_blob(&hash, MAX_BUNDLE_BYTES) {
                Ok(bytes) => write_frame(send, RESP_STATUS_OK, &bytes).await,
                Err(_) => write_err_frame(send, b"blob not found").await,
            }
        }
    }
}

/// Fetch one content-addressed blob from a peer over `NOBLE_WORLD_STORE_ALPN` using an existing endpoint.
pub(crate) async fn fetch_blob_via_endpoint(
    endpoint: &Endpoint,
    addr: EndpointAddr,
    bundle_hash: &BundleHash,
    max_bytes: usize,
) -> Result<Vec<u8>, CoreError> {
    let conn = endpoint
        .connect(addr, NOBLE_WORLD_STORE_ALPN)
        .await
        .map_err(|e| CoreError::Transport(format!("iroh connect failed: {e}")))?;
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| CoreError::Transport(format!("iroh open_bi failed: {e}")))?;

    let req = WireRequest::FetchBlob {
        bundle_hash_hex: bundle_hash.to_hex(),
    };
    let req_bytes = serde_json::to_vec(&req)
        .map_err(|e| CoreError::Transport(format!("encode req failed: {e}")))?;
    let req_len = u32::try_from(req_bytes.len())
        .map_err(|_| CoreError::Transport("req too large".to_string()))?;
    send.write_all(&req_len.to_be_bytes())
        .await
        .map_err(|e| CoreError::Transport(format!("write req len failed: {e}")))?;
    send.write_all(&req_bytes)
        .await
        .map_err(|e| CoreError::Transport(format!("write req body failed: {e}")))?;
    send.finish()
        .map_err(|e| CoreError::Transport(format!("finish req stream failed: {e}")))?;

    let capped = max_bytes.min(MAX_BUNDLE_BYTES);
    let (status, payload) = read_bounded_payload(&mut recv, capped).await?;
    conn.close(0u32.into(), b"done");

    if status != RESP_STATUS_OK {
        let msg = String::from_utf8_lossy(&payload).to_string();
        return Err(CoreError::Transport(format!("peer error: {msg}")));
    }
    if BundleHash::of_bytes(&payload) != *bundle_hash {
        return Err(CoreError::Transport(
            "peer returned corrupt blob payload (BLAKE3 mismatch)".to_string(),
        ));
    }
    Ok(payload)
}

async fn handle_bi_stream(
    state: &Arc<RwLock<PeerStoreState>>,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(), CoreError> {
    let mut len_buf = [0u8; 4];
    recv.read_exact(&mut len_buf)
        .await
        .map_err(|e| CoreError::Transport(format!("read req len failed: {e}")))?;
    let req_len = u32::from_be_bytes(len_buf) as usize;
    if req_len > MAX_REQUEST_BYTES {
        return write_err_frame(send, b"request too large").await;
    }
    let req_buf = read_exact_chunked(recv, req_len).await?;
    if let Err(e) = reject_duplicate_json_keys(&req_buf) {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }

    let req: WireRequest = match serde_json::from_slice(&req_buf) {
        Ok(r) => r,
        Err(e) => {
            let msg = format!("bad request JSON: {e}");
            return write_err_frame(send, msg.as_bytes()).await;
        }
    };

    match req {
        WireRequest::ListImpls {
            abi_id_hex,
            max_entries,
        } => {
            let abi_id = match AbiId::parse_hex(&abi_id_hex) {
                Ok(a) => a,
                Err(e) => {
                    return write_err_frame(send, e.to_string().as_bytes()).await;
                }
            };
            let capped = max_entries.min(MAX_DOCS_PER_ABI.saturating_add(1));
            let entries: Vec<WireIndexEntry> = {
                let guard = state
                    .read()
                    .map_err(|_| CoreError::Transport("peer store lock poisoned".to_string()))?;
                guard
                    .entries
                    .iter()
                    .filter(|e| match &e.key {
                        DocKey::Impl { abi_id: a, .. } => a == &abi_id,
                        DocKey::Spec { .. } | DocKey::Contract { .. } => false,
                    })
                    .take(capped)
                    .map(|e| WireIndexEntry {
                        key: e.key.to_key_string(),
                        author: e.author.as_str().to_string(),
                        blob_hash_hex: e.blob_hash.to_hex(),
                        claimed_len: e.claimed_len,
                    })
                    .collect()
            };
            let resp = WireIndexResponse { entries };
            let bytes = serde_json::to_vec(&resp)
                .map_err(|e| CoreError::Transport(format!("encode index resp failed: {e}")))?;
            write_frame(send, RESP_STATUS_OK, &bytes).await
        }
        WireRequest::FetchBlob { bundle_hash_hex } => {
            let hash = match BundleHash::parse_hex(&bundle_hash_hex) {
                Ok(h) => h,
                Err(e) => {
                    return write_err_frame(send, e.to_string().as_bytes()).await;
                }
            };
            let maybe_blob = {
                let guard = state
                    .read()
                    .map_err(|_| CoreError::Transport("peer store lock poisoned".to_string()))?;
                guard.blobs.get(&hash).cloned()
            };
            match maybe_blob {
                Some(bytes) => write_frame(send, RESP_STATUS_OK, &bytes).await,
                None => write_err_frame(send, b"blob not found").await,
            }
        }
    }
}

/// Real Iroh QUIC client implementing `DiscoveryPort`, `DocIndexPort`, and `BlobStorePort`
/// across one or more remote `EndpointAddr`s.
pub struct IrohRemoteClient {
    endpoint: Endpoint,
    peers: RwLock<Vec<EndpointAddr>>,
    handle: Handle,
    rpc_timeout: Duration,
}

impl IrohRemoteClient {
    /// Bind a local client `iroh::Endpoint` (`presets::Minimal`) attached to the active Tokio runtime.
    pub async fn bind_loopback(initial_peers: Vec<EndpointAddr>) -> Result<Self, CoreError> {
        let endpoint = Endpoint::builder(presets::Minimal)
            .bind()
            .await
            .map_err(|e| CoreError::Transport(format!("iroh client bind failed: {e}")))?;
        Ok(Self {
            endpoint,
            peers: RwLock::new(initial_peers),
            handle: Handle::current(),
            rpc_timeout: WORLD_STORE_STREAM_TIMEOUT,
        })
    }

    /// Override per-peer RPC timeout (bounded to at least 1 ms).
    pub fn with_rpc_timeout(mut self, timeout: Duration) -> Self {
        self.rpc_timeout = timeout.max(Duration::from_millis(1));
        self
    }

    /// Add another remote peer address to query during sync.
    pub fn add_peer(&self, addr: EndpointAddr) -> Result<(), CoreError> {
        let mut guard = self
            .peers
            .write()
            .map_err(|_| CoreError::Transport("peers lock poisoned".to_string()))?;
        guard.push(addr);
        Ok(())
    }

    pub async fn close(self) {
        self.endpoint.close().await;
    }

    async fn rpc_peer(
        &self,
        addr: EndpointAddr,
        req: &WireRequest,
        max_resp_bytes: usize,
    ) -> Result<Vec<u8>, CoreError> {
        let conn = self
            .endpoint
            .connect(addr, NOBLE_WORLD_STORE_ALPN)
            .await
            .map_err(|e| CoreError::Transport(format!("iroh connect failed: {e}")))?;
        let (mut send, mut recv) = conn
            .open_bi()
            .await
            .map_err(|e| CoreError::Transport(format!("iroh open_bi failed: {e}")))?;

        let req_bytes = serde_json::to_vec(req)
            .map_err(|e| CoreError::Transport(format!("encode req failed: {e}")))?;
        let req_len = u32::try_from(req_bytes.len())
            .map_err(|_| CoreError::Transport("req too large".to_string()))?;
        send.write_all(&req_len.to_be_bytes())
            .await
            .map_err(|e| CoreError::Transport(format!("write req len failed: {e}")))?;
        send.write_all(&req_bytes)
            .await
            .map_err(|e| CoreError::Transport(format!("write req body failed: {e}")))?;
        send.finish()
            .map_err(|e| CoreError::Transport(format!("finish req stream failed: {e}")))?;

        let (status, payload) = read_bounded_payload(&mut recv, max_resp_bytes).await?;
        conn.close(0u32.into(), b"done");

        if status != RESP_STATUS_OK {
            let msg = String::from_utf8_lossy(&payload).to_string();
            return Err(CoreError::Transport(format!("peer error: {msg}")));
        }
        Ok(payload)
    }

    fn peer_snapshot(&self) -> Result<Vec<EndpointAddr>, CoreError> {
        let guard = self
            .peers
            .read()
            .map_err(|_| CoreError::Transport("peers lock poisoned".to_string()))?;
        Ok(guard.clone())
    }
}

impl DiscoveryPort for IrohRemoteClient {
    fn discovered_peers(&self) -> Vec<String> {
        match self.peers.read() {
            Ok(guard) => guard.iter().map(|p| p.id.to_string()).collect(),
            Err(_) => Vec::new(),
        }
    }
}

impl DocIndexPort for IrohRemoteClient {
    fn publish_entry(&self, _entry: DocIndexEntry) -> Result<(), CoreError> {
        Err(CoreError::Transport(
            "IrohRemoteClient is read-only; publish via IrohPeerNode".to_string(),
        ))
    }

    fn list_impls_for_abi(
        &self,
        abi_id: &AbiId,
        max_entries: usize,
    ) -> Result<Vec<DocIndexEntry>, CoreError> {
        let peers = self.peer_snapshot()?;
        let req = WireRequest::ListImpls {
            abi_id_hex: abi_id.to_hex(),
            max_entries,
        };
        tokio::task::block_in_place(|| {
            self.handle.block_on(async {
                let mut combined = Vec::new();
                for addr in peers {
                    if combined.len() >= max_entries {
                        break;
                    }
                    let peer_id = addr.id;
                    let raw = tokio::time::timeout(
                        self.rpc_timeout,
                        self.rpc_peer(addr, &req, MAX_INDEX_RESPONSE_BYTES),
                    )
                    .await
                    .map_err(|_| {
                        CoreError::Transport(format!(
                            "peer {peer_id} timed out listing impls for ABI {}",
                            abi_id.to_hex()
                        ))
                    })??;
                    reject_duplicate_json_keys(&raw)?;
                    let resp: WireIndexResponse = serde_json::from_slice(&raw)
                        .map_err(|e| CoreError::MalformedJson(format!("index response: {e}")))?;
                    for item in resp.entries {
                        if combined.len() >= max_entries {
                            break;
                        }
                        let key = DocKey::parse(&item.key)?;
                        let author = AuthorId::parse(&item.author)?;
                        let blob_hash = BundleHash::parse_hex(&item.blob_hash_hex)?;
                        combined.push(DocIndexEntry {
                            key,
                            author,
                            blob_hash,
                            claimed_len: item.claimed_len,
                        });
                    }
                }
                Ok(combined)
            })
        })
    }
}

impl BlobStorePort for IrohRemoteClient {
    fn put_blob(&self, _bytes: &[u8]) -> Result<BundleHash, CoreError> {
        Err(CoreError::Transport(
            "IrohRemoteClient is read-only; publish via IrohPeerNode".to_string(),
        ))
    }

    fn get_blob(&self, hash: &BundleHash, max_bytes: usize) -> Result<Vec<u8>, CoreError> {
        let capped = max_bytes.min(MAX_BUNDLE_BYTES);
        let peers = self.peer_snapshot()?;
        let req = WireRequest::FetchBlob {
            bundle_hash_hex: hash.to_hex(),
        };
        tokio::task::block_in_place(|| {
            self.handle.block_on(async {
                let mut integrity_err: Option<CoreError> = None;
                let mut last_err = CoreError::Transport("no peers configured".to_string());
                for addr in peers {
                    let peer_id = addr.id;
                    match tokio::time::timeout(
                        self.rpc_timeout,
                        self.rpc_peer(addr, &req, capped),
                    )
                    .await
                    {
                        Ok(Ok(bytes)) => {
                            let actual = BundleHash::of_bytes(&bytes);
                            if actual == *hash {
                                return Ok(bytes);
                            }
                            let err = CoreError::Transport(format!(
                                "peer {peer_id} returned corrupt blob payload (BLAKE3 mismatch: expected {}, got {})",
                                hash.to_hex(),
                                actual.to_hex()
                            ));
                            if integrity_err.is_none() {
                                integrity_err = Some(err.clone());
                            }
                            last_err = err;
                        }
                        Ok(Err(err)) => last_err = err,
                        Err(_) => {
                            last_err = CoreError::Transport(format!(
                                "peer {peer_id} timed out fetching blob {}",
                                hash.to_hex()
                            ));
                        }
                    }
                }
                Err(integrity_err.unwrap_or(last_err))
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, CandidateOutcome,
        ContractId, ImplBundleParams, InMemorySlotTable, IsaTarget, SlotTablePort, SpecId,
        SyncRejectionReason, WorldStoreSyncEngine,
    };

    struct LoopbackStrictVerifier;

    impl AdmissionVerifierPort for LoopbackStrictVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            if bundle.witness_payload() == "LIVE_TRIPLE_KERNEL_REPLAY_OK" {
                use crate::core::{
                    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
                    PeakStackBinding,
                };
                use noble_verify_core::evidence::{
                    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
                    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities,
                    ExecutionModel, ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence,
                    ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption,
                    TheoremRef,
                };
                use noble_verify_core::resource_bound::{
                    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence,
                    ResourceUnit,
                };
                use std::collections::BTreeMap;

                let checker = *blake3::hash(b"loopback-test-checker").as_bytes();
                let policy = ConsumerAdmissionPolicy::strict(checker).unwrap();
                let dom = InputDomain::new("unit", BTreeMap::new()).unwrap();
                let step_b = ProvenBound::new(
                    ResourceUnit::InclusiveNativeInstructions,
                    dom.clone(),
                    BoundExpr::Const(bundle.claimed_step_bound()),
                    ExecutionModel::X86_64StoreWorld,
                    AccountingRule::InclusiveNativeInsnCount,
                    "LoopbackTest.step",
                )
                .unwrap();
                let stack_b = ProvenBound::new(
                    ResourceUnit::StackBytes,
                    dom,
                    BoundExpr::Const(bundle.claimed_stack_bytes()),
                    ExecutionModel::X86_64StoreWorld,
                    AccountingRule::StaticPeakStackBytes,
                    "LoopbackTest.stack",
                )
                .unwrap();
                let thm = |n: &str| {
                    TheoremRef::new("LoopbackTest", n, *blake3::hash(n.as_bytes()).as_bytes())
                        .unwrap()
                };
                let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
                let auth = policy
                    .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
                    .unwrap();
                let ev = ResearchEvidence::new(
                    EvidenceIdentities {
                        kernel_name: "loopback_test".to_string(),
                        artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                        source_ssa_blake3: *blake3::hash(b"loopback_ssa").as_bytes(),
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
                            preservation_outside_write_footprint: PropertyStatus::Established(
                                thm("pres"),
                            ),
                            private_frame_extent: PropertyStatus::Established(thm("frame")),
                            stack_safety: PropertyStatus::Established(thm("ss")),
                            return_slot_integrity: PropertyStatus::Established(thm("rs")),
                            region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                            stack_bound: PropertyStatus::Established(stack_b.clone()),
                        },
                        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                            spec_id: spec_bytes,
                            behavioral_spec_ref: thm("spec"),
                        }),
                        termination: PropertyStatus::Established(thm("term")),
                        execution_bound: ResourceEvidence::proven(step_b),
                        access_safety: PropertyStatus::Established(thm("acc")),
                        abi_restoration: PropertyStatus::Established(thm("abi")),
                        leakage: None,
                    },
                )
                .unwrap();
                let cap = policy.authorize(&ev, ReleaseProfile::CallableCallee).unwrap();
                let binding = CalleeBindingRecord::new(CalleeBindingParams {
                    entry_precondition: "SWEntryPreSat".to_string(),
                    target_offset: 0,
                    callee_bytes_blake3: bundle.artifact_blake3().clone(),
                    contract_id: bundle.contract_id().clone(),
                    exec_fn: "ExecStoreWorldLinked".to_string(),
                    peak_stack_fn: PeakStackBinding::new("peakStack", bundle.claimed_stack_bytes())
                        .unwrap(),
                    transitive_deps: Vec::new(),
                })
                .unwrap();
                let receipt = AdmissionReceipt::from_capability(
                    &cap,
                    CertifiedCheckerMetadata {
                        spec_id: bundle.spec_id().clone(),
                        contract_id: bundle.contract_id().clone(),
                        abi_id: bundle.abi_id().clone(),
                        bundle_blake3: bundle.bundle_blake3().clone(),
                        required_isa: bundle.isa_required(),
                        proven_stack_bound: stack_b,
                        callee_binding: binding,
                        checker_summary: "loopback-verified".to_string(),
                    },
                )
                .unwrap();
                AdmissionVerdict::Verified(Box::new(receipt))
            } else {
                AdmissionVerdict::Rejected {
                    code: "E_UNVERIFIED".to_string(),
                    reason: "witness rejected".to_string(),
                }
            }
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn live_two_peer_iroh_quic_hotswap_and_hostile_tamper_rejection() {
        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"spec-chacha20"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"contract-chacha20"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-chacha20-x86_64"));

        // Peer A: honest publisher over real Iroh QUIC.
        let peer_a = IrohPeerNode::bind_loopback().await.unwrap();
        let peer_a_task = peer_a.spawn_accept_loop();

        // v1 (slow: 200 steps, 128 stack).
        let v1 = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 200,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3],
            witness_payload: "LIVE_TRIPLE_KERNEL_REPLAY_OK".to_string(),
        })
        .unwrap();
        peer_a
            .publish_bundle(AuthorId::parse("peer-a").unwrap(), &v1)
            .unwrap();

        // Peer B: subscriber client over real Iroh QUIC.
        let peer_b = IrohRemoteClient::bind_loopback(vec![peer_a.endpoint_addr()])
            .await
            .unwrap();
        assert_eq!(peer_b.discovered_peers().len(), 1);

        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());
        let verifier = LoopbackStrictVerifier;
        let mut slots = InMemorySlotTable::new();

        // Sync 1: Peer B fetches v1 from Peer A over real Iroh QUIC and installs it.
        let rep1 = engine
            .sync_once(&peer_b, &peer_b, &verifier, &mut slots)
            .unwrap();
        assert_eq!(rep1.installed_or_swapped, 1);
        assert_eq!(rep1.rejected, 0);
        assert_eq!(
            slots.current_slot(&abi_id).unwrap().artifact_blake3(),
            v1.artifact_blake3()
        );
        assert_eq!(
            slots.current_slot(&abi_id).unwrap().proven_step_bound_at_min(),
            200
        );

        // Peer A publishes v2 (faster: 80 steps, 64 stack) for exact same abi_id.
        let v2 = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 80,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "LIVE_TRIPLE_KERNEL_REPLAY_OK".to_string(),
        })
        .unwrap();
        peer_a
            .publish_bundle(AuthorId::parse("peer-a").unwrap(), &v2)
            .unwrap();

        // Sync 2: Peer B pulls v2 over real Iroh QUIC and atomically hot-swaps v1 -> v2!
        let rep2 = engine
            .sync_once(&peer_b, &peer_b, &verifier, &mut slots)
            .unwrap();
        assert_eq!(rep2.installed_or_swapped, 1);
        assert_eq!(rep2.rejected, 0);
        assert_eq!(
            slots.current_slot(&abi_id).unwrap().artifact_blake3(),
            v2.artifact_blake3()
        );
        assert_eq!(
            slots.current_slot(&abi_id).unwrap().proven_step_bound_at_min(),
            80
        );

        // Peer C (hostile): advertises a 1-bit-tampered blob claiming 10x better bound (8 steps, 16 stack)!
        let peer_c = IrohPeerNode::bind_loopback().await.unwrap();
        let peer_c_task = peer_c.spawn_accept_loop();

        let fake_fast = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: 8,
            claimed_stack_bytes: 16,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "LIVE_TRIPLE_KERNEL_REPLAY_OK".to_string(),
        })
        .unwrap();
        let mut tampered_bytes = fake_fast.to_wire_bytes().unwrap();
        let advertised_hash = BundleHash::of_bytes(&tampered_bytes);
        // Flip 1 bit in the served blob bytes!
        let flip_idx = tampered_bytes.len() / 2;
        tampered_bytes[flip_idx] ^= 0x01;
        peer_c
            .publish_raw_entry(
                DocIndexEntry {
                    key: fake_fast.doc_key(),
                    author: AuthorId::parse("peer-c-hostile").unwrap(),
                    blob_hash: advertised_hash,
                    claimed_len: tampered_bytes.len() as u64,
                },
                tampered_bytes,
            )
            .unwrap();

        peer_b.add_peer(peer_c.endpoint_addr()).unwrap();

        // Sync 3: Peer B pulls from Peer A + Hostile Peer C; rejects tampered blob fail-closed and retains v2!
        let rep3 = engine
            .sync_once(&peer_b, &peer_b, &verifier, &mut slots)
            .unwrap();
        assert_eq!(rep3.installed_or_swapped, 0);
        assert!(rep3.rejected >= 1);
        assert!(rep3.outcomes.iter().any(|o| matches!(
            o,
            CandidateOutcome::Rejected {
                author,
                reason: SyncRejectionReason::BlobFetchFailed(msg),
                ..
            } if author == "peer-c-hostile" && msg.contains("BLAKE3 mismatch")
        )));
        // Active slot MUST still be v2!
        let active = slots.current_slot(&abi_id).unwrap();
        assert_eq!(active.artifact_blake3(), v2.artifact_blake3());
        assert_eq!(active.proven_step_bound_at_min(), 80);

        peer_b.close().await;
        peer_a_task.abort();
        peer_c_task.abort();
        peer_a.close().await;
        peer_c.close().await;
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn get_blob_rejects_corrupt_peer_and_falls_back_to_honest_peer() {
        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"eclipse-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"eclipse-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"eclipse-abi"));

        let honest_bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 42,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "LIVE_TRIPLE_KERNEL_REPLAY_OK".to_string(),
        })
        .unwrap();
        let valid_wire = honest_bundle.to_wire_bytes().unwrap();
        let target_hash = BundleHash::of_bytes(&valid_wire);

        let mut corrupt_wire = valid_wire.clone();
        corrupt_wire[0] ^= 0xFF;
        assert_ne!(BundleHash::of_bytes(&corrupt_wire), target_hash);

        // Peer 1 (rogue): serves corrupt bytes under target_hash.
        let peer_rogue = IrohPeerNode::bind_loopback().await.unwrap();
        let rogue_task = peer_rogue.spawn_accept_loop();
        peer_rogue
            .publish_raw_entry(
                DocIndexEntry {
                    key: honest_bundle.doc_key(),
                    author: AuthorId::parse("peer-rogue").unwrap(),
                    blob_hash: target_hash.clone(),
                    claimed_len: corrupt_wire.len() as u64,
                },
                corrupt_wire,
            )
            .unwrap();

        // Peer 2 (honest): serves genuine bytes matching target_hash.
        let peer_honest = IrohPeerNode::bind_loopback().await.unwrap();
        let honest_task = peer_honest.spawn_accept_loop();
        let published_hash = peer_honest
            .publish_bundle(AuthorId::parse("peer-honest").unwrap(), &honest_bundle)
            .unwrap();
        assert_eq!(published_hash, target_hash);

        // Rogue peer is listed FIRST so an unverified get_blob would return corrupt bytes and fail eclipse!
        let client = IrohRemoteClient::bind_loopback(vec![
            peer_rogue.endpoint_addr(),
            peer_honest.endpoint_addr(),
        ])
        .await
        .unwrap();

        let fetched = client
            .get_blob(&target_hash, MAX_BUNDLE_BYTES)
            .expect("get_blob MUST reject corrupt peer #1 and succeed from honest peer #2");
        assert_eq!(fetched, valid_wire);
        assert_eq!(BundleHash::of_bytes(&fetched), target_hash);

        client.close().await;
        rogue_task.abort();
        honest_task.abort();
        peer_rogue.close().await;
        peer_honest.close().await;
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn peer_node_rejects_duplicate_json_key_request_fail_closed() {
        let peer = IrohPeerNode::bind_loopback().await.unwrap();
        let peer_task = peer.spawn_accept_loop();

        let client_ep = Endpoint::builder(presets::Minimal).bind().await.unwrap();
        let conn = client_ep
            .connect(peer.endpoint_addr(), NOBLE_WORLD_STORE_ALPN)
            .await
            .unwrap();
        let (mut send, mut recv) = conn.open_bi().await.unwrap();

        let dup_json = format!(
            r#"{{"op":"fetch_blob","bundle_hash_hex":"{}","bundle_hash_hex":"{}"}}"#,
            "a".repeat(64),
            "b".repeat(64)
        );
        let len_u32 = u32::try_from(dup_json.len()).unwrap();
        send.write_all(&len_u32.to_be_bytes()).await.unwrap();
        send.write_all(dup_json.as_bytes()).await.unwrap();
        send.finish().unwrap();

        let (status, body) = read_bounded_payload(&mut recv, MAX_INDEX_RESPONSE_BYTES)
            .await
            .unwrap();
        assert_eq!(
            status, RESP_STATUS_ERR,
            "duplicate-key JSON request MUST be rejected with RESP_STATUS_ERR"
        );
        let body_str = String::from_utf8_lossy(&body);
        assert!(
            body_str.to_lowercase().contains("duplicate"),
            "expected duplicate key error message, got: {body_str}"
        );

        conn.close(0u32.into(), b"done");
        client_ep.close().await;
        peer_task.abort();
        peer.close().await;
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn list_impls_enforces_rpc_timeout_and_chunked_read_rejects_inflated_len() {
        // 1. Stalled peer: accept bi-stream and never reply -> list_impls_for_abi MUST time out.
        let stalled_ep = Endpoint::builder(presets::Minimal)
            .alpns(vec![NOBLE_WORLD_STORE_ALPN.to_vec()])
            .bind()
            .await
            .unwrap();
        let stalled_addr = stalled_ep.addr();
        let stalled_ep_task = stalled_ep.clone();
        let stalled_task = tokio::spawn(async move {
            if let Some(incoming) = stalled_ep_task.accept().await {
                if let Ok(conn) = incoming.await {
                    if let Ok((_send, _recv)) = conn.accept_bi().await {
                        tokio::time::sleep(Duration::from_secs(30)).await;
                    }
                }
            }
        });

        let client = IrohRemoteClient::bind_loopback(vec![stalled_addr])
            .await
            .unwrap()
            .with_rpc_timeout(Duration::from_millis(150));
        let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes([0x55; 32]));
        let err = client
            .list_impls_for_abi(&abi_id, 16)
            .expect_err("stalled peer MUST trigger explicit RPC timeout in list_impls_for_abi");
        assert!(
            err.to_string().contains("timed out"),
            "expected timeout error, got: {err}"
        );
        client.close().await;
        stalled_task.abort();
        stalled_ep.close().await;

        // 2. Inflated length prefix with immediate EOF -> chunked reader rejects fail-closed.
        let rogue_ep = Endpoint::builder(presets::Minimal)
            .alpns(vec![NOBLE_WORLD_STORE_ALPN.to_vec()])
            .bind()
            .await
            .unwrap();
        let rogue_addr = rogue_ep.addr();
        let rogue_ep_task = rogue_ep.clone();
        let rogue_task = tokio::spawn(async move {
            if let Some(incoming) = rogue_ep_task.accept().await {
                if let Ok(conn) = incoming.await {
                    if let Ok((mut send, mut recv)) = conn.accept_bi().await {
                        let _ = recv.read_to_end(MAX_REQUEST_BYTES).await;
                        // Advertise MAX_INDEX_RESPONSE_BYTES (512 KiB) but send only 4 bytes and finish!
                        let fake_len = u32::try_from(MAX_INDEX_RESPONSE_BYTES).unwrap();
                        let _ = send.write_all(&[RESP_STATUS_OK]).await;
                        let _ = send.write_all(&fake_len.to_be_bytes()).await;
                        let _ = send.write_all(b"tiny").await;
                        let _ = send.finish();
                        tokio::time::sleep(Duration::from_millis(200)).await;
                    }
                }
            }
        });

        let client2 = IrohRemoteClient::bind_loopback(vec![rogue_addr])
            .await
            .unwrap()
            .with_rpc_timeout(Duration::from_secs(2));
        let trunc_err = client2
            .list_impls_for_abi(&abi_id, 16)
            .expect_err("inflated length prefix with truncated body MUST fail closed");
        assert!(
            trunc_err.to_string().contains("truncated"),
            "expected truncated chunked read error, got: {trunc_err}"
        );
        client2.close().await;
        rogue_task.abort();
        rogue_ep.close().await;
    }

    #[test]
    fn per_peer_stream_limiter_enforces_verus_bounds_and_conserves_on_drop() {
        let limiter = PerPeerStreamLimiter::new(2, 2);
        let peer_a = iroh::SecretKey::generate().public();
        let peer_b = iroh::SecretKey::generate().public();
        let peer_c = iroh::SecretKey::generate().public();

        let g_a1 = limiter.try_acquire(peer_a).expect("peer A stream 1");
        let g_a2 = limiter.try_acquire(peer_a).expect("peer A stream 2");
        assert!(
            limiter.try_acquire(peer_a).is_none(),
            "peer A stream 3 MUST be rejected by Verus per-peer bound"
        );

        let g_b1 = limiter.try_acquire(peer_b).expect("peer B stream 1");
        assert!(
            limiter.try_acquire(peer_c).is_none(),
            "peer C MUST be rejected when max_tracked_peers (2) is saturated"
        );

        // Dropping peer A's streams releases exact slots and removes peer A entry cleanly.
        drop(g_a1);
        let g_a2_again = limiter
            .try_acquire(peer_a)
            .expect("peer A regains 1 slot after drop");
        drop(g_a2);
        drop(g_a2_again);

        // Now tracked peers == 1 (only peer B), so peer C MUST be admitted.
        let g_c1 = limiter
            .try_acquire(peer_c)
            .expect("peer C admitted after peer A drained to 0");
        drop(g_b1);
        drop(g_c1);

        let active_len = limiter.active.lock().expect("lock").len();
        assert_eq!(active_len, 0, "all tracked entries must drain cleanly to 0");
    }
}
