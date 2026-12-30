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

use std::collections::{BTreeMap, BTreeSet};
use std::future::Future;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::time::Duration;

use iroh::endpoint::{presets, Connection};
use iroh::{Endpoint, EndpointAddr, EndpointId, TransportAddr};
use noble_store_core::merkle_world::{
    reconcile_world_from_peer, reconcile_world_from_peer_admitting, MAX_HAMT_REACHABLE_BLOBS,
};
use noble_verify_core::npkg_v3_core::NpkgV3Admitted;
use serde::{Deserialize, Serialize};
use tokio::runtime::{Handle, RuntimeFlavor};
use tokio::sync::{watch, Mutex as AsyncMutex, Semaphore};
use tokio::task::{JoinHandle, JoinSet};

use crate::bao_stream_verify::{
    encode_bao_stream, BaoEncodedStream, BaoStreamVerifier, E_BAO_LENGTH_MISMATCH,
};
use crate::core::{
    reject_duplicate_json_keys, AbiId, AuthorId, Blake3Hex32, BlobStorePort, BundleHash,
    ContractId, CoreError, DiscoveryPort, DocIndexEntry, DocIndexPort, DocKey, ImplBundle,
    VerifiedImplSlot, MAX_BUNDLE_BYTES, MAX_DOCS_PER_ABI,
};
use crate::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use crate::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};

/// ALPN protocol identifier for Noble's zero-trust world-store QUIC transport.
pub const NOBLE_WORLD_STORE_ALPN: &[u8] = b"noble-world-store/v1";
/// ALPN protocol identifier for Noble's Merkle-world + 4 KiB Bao subtree sync over QUIC.
pub const NOBLE_WORLD_MERKLE_ALPN: &[u8] = b"noble-world-merkle/v1";

/// Fail-closed error code: `AuthenticatedBind` missing persisted `SecretKey` or non-empty allowlist.
pub const E_TRANSPORT_AUTH_REQUIRED: &str = "E_TRANSPORT_AUTH_REQUIRED";
/// Fail-closed error code: remote peer `EndpointId` is not in the profile's `allowed_peers` set.
pub const E_TRANSPORT_PEER_UNAUTHORIZED: &str = "E_TRANSPORT_PEER_UNAUTHORIZED";
/// Fail-closed error code: peer `EndpointAddr` contains a forbidden or empty `TransportAddr`.
pub const E_TRANSPORT_ADDR_FORBIDDEN: &str = "E_TRANSPORT_ADDR_FORBIDDEN";

/// Explicit transport bind profile for Noble Iroh QUIC servers and clients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransportBindProfile {
    /// Default strict loopback-only mode (`127.0.0.1:0`, Gate 5).
    LoopbackOnly,
    /// Explicit opt-in multi-host/LAN bind requiring a persisted Ed25519 `SecretKey`
    /// AND a non-empty `BTreeSet<EndpointId>` peer allowlist (fail-closed otherwise).
    AuthenticatedBind {
        bind_addr: SocketAddr,
        allowed_peers: BTreeSet<EndpointId>,
    },
}

impl TransportBindProfile {
    /// Return `true` iff `peer_id` is authorized under this bind profile.
    #[must_use]
    pub fn allows_peer(&self, peer_id: &EndpointId) -> bool {
        match self {
            Self::LoopbackOnly => true,
            Self::AuthenticatedBind {
                bind_addr: _,
                allowed_peers,
            } => allowed_peers.contains(peer_id),
        }
    }

    /// Stable machine-readable label for CLI status output.
    #[must_use]
    pub const fn label(&self) -> &'static str {
        match self {
            Self::LoopbackOnly => "loopback_only",
            Self::AuthenticatedBind {
                bind_addr: _,
                allowed_peers: _,
            } => "authenticated_bind",
        }
    }
}

/// Fail-closed validation of a [`TransportBindProfile`] before binding any UDP socket.
pub fn validate_bind_profile(
    profile: &TransportBindProfile,
    has_persisted_secret_key: bool,
) -> Result<(), CoreError> {
    match profile {
        TransportBindProfile::LoopbackOnly => Ok(()),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers,
        } => {
            if !has_persisted_secret_key {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind requires a persisted \
                     Ed25519 SecretKey"
                )));
            }
            if allowed_peers.is_empty() {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind requires a non-empty \
                     allowed_peers allowlist"
                )));
            }
            Ok(())
        }
    }
}

fn validate_loopback_transport_addrs(peer_addr: &EndpointAddr) -> Result<(), CoreError> {
    for addr in &peer_addr.addrs {
        match addr {
            TransportAddr::Ip(sa) if sa.ip().is_loopback() && sa.port() != 0 => {}
            TransportAddr::Ip(sa) => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: loopback profile refuses non-loopback \
                     or port-0 peer IP `{sa}`"
                )));
            }
            TransportAddr::Relay(_) => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: loopback profile refuses relay URLs"
                )));
            }
            TransportAddr::Custom(_) => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: loopback profile refuses custom \
                     transport addresses"
                )));
            }
            other => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: loopback profile refuses unsupported \
                     transport address `{other:?}`"
                )));
            }
        }
    }
    Ok(())
}

fn is_forbidden_authenticated_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => {
            v4.is_unspecified() || v4.is_multicast() || v4.is_broadcast()
        }
        std::net::IpAddr::V6(v6) => {
            v6.is_unspecified()
                || v6.is_multicast()
                || v6.to_ipv4_mapped().is_some_and(|v4| {
                    v4.is_unspecified() || v4.is_multicast() || v4.is_broadcast()
                })
        }
    }
}

fn validate_authenticated_transport_addrs(
    peer_addr: &EndpointAddr,
    allowed_peers: &BTreeSet<EndpointId>,
) -> Result<(), CoreError> {
    if allowed_peers.is_empty() {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind requires a non-empty \
             allowed_peers allowlist"
        )));
    }
    if !allowed_peers.contains(&peer_addr.id) {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{}` is not in allowed_peers",
            peer_addr.id
        )));
    }
    for addr in &peer_addr.addrs {
        match addr {
            TransportAddr::Ip(sa)
                if is_forbidden_authenticated_ip(sa.ip()) || sa.port() == 0 =>
            {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses unspecified, \
                     multicast, broadcast, or port-0 peer IP `{sa}`"
                )));
            }
            TransportAddr::Ip(_) => {}
            TransportAddr::Relay(_) => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses relay URLs"
                )));
            }
            TransportAddr::Custom(_) => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses custom \
                     transport addresses"
                )));
            }
            other => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses \
                     unsupported transport address `{other:?}`"
                )));
            }
        }
    }
    Ok(())
}

/// Exhaustively validate a remote peer [`EndpointAddr`] against `profile` before dialing.
///
/// Rejects empty `addrs`, `TransportAddr::Relay`, `TransportAddr::Custom`, any non-loopback IP
/// under [`TransportBindProfile::LoopbackOnly`], and any non-allowlisted `EndpointId` under
/// [`TransportBindProfile::AuthenticatedBind`].
pub fn validate_peer_addr_for_profile(
    peer_addr: &EndpointAddr,
    profile: &TransportBindProfile,
) -> Result<(), CoreError> {
    if peer_addr.addrs.is_empty() {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_ADDR_FORBIDDEN}: peer address contains zero transport addresses"
        )));
    }
    match profile {
        TransportBindProfile::LoopbackOnly => validate_loopback_transport_addrs(peer_addr),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers,
        } => validate_authenticated_transport_addrs(peer_addr, allowed_peers),
    }
}

/// Parse CLI `--bind-addr`, `--secret-key-file` presence, and `--allow-peer` allowlist into a
/// fail-closed [`TransportBindProfile`].
pub fn parse_bind_profile_flags(
    bind_addr_raw: Option<&str>,
    has_secret_key: bool,
    allowed_peers: BTreeSet<EndpointId>,
) -> Result<TransportBindProfile, String> {
    match bind_addr_raw {
        Some(addr_str) => {
            let bind_addr: SocketAddr = addr_str
                .parse()
                .map_err(|e| format!("invalid --bind-addr `{addr_str}`: {e}"))?;
            if !has_secret_key || allowed_peers.is_empty() {
                return Err(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: `--bind-addr` requires `--secret-key-file` and \
                     at least one `--allow-peer`"
                ));
            }
            Ok(TransportBindProfile::AuthenticatedBind {
                bind_addr,
                allowed_peers,
            })
        }
        None => {
            if !allowed_peers.is_empty() {
                return Err(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: `--allow-peer` requires `--bind-addr` and \
                     `--secret-key-file`"
                ));
            }
            Ok(TransportBindProfile::LoopbackOnly)
        }
    }
}

fn decode_secret_key_bytes(path: &Path, raw: &[u8]) -> Result<iroh::SecretKey, String> {
    if raw.len() == 32 {
        let mut key_bytes = [0u8; 32];
        key_bytes.copy_from_slice(raw);
        return Ok(iroh::SecretKey::from_bytes(&key_bytes));
    }
    let text = std::str::from_utf8(raw).map_err(|e| {
        format!(
            "invalid --secret-key-file `{}`: expected 32-byte raw or 64-hex Ed25519 key ({e})",
            path.display()
        )
    })?;
    let trimmed = text.trim();
    if trimmed.len() != 64 {
        return Err(format!(
            "invalid --secret-key-file `{}`: expected 32-byte raw or 64-hex Ed25519 key",
            path.display()
        ));
    }
    let decoded = hex::decode(trimmed).map_err(|e| {
        format!(
            "invalid --secret-key-file `{}` hex encoding: {e}",
            path.display()
        )
    })?;
    if decoded.len() != 32 {
        return Err(format!(
            "invalid --secret-key-file `{}`: decoded length {} != 32",
            path.display(),
            decoded.len()
        ));
    }
    let mut key_bytes = [0u8; 32];
    key_bytes.copy_from_slice(&decoded);
    Ok(iroh::SecretKey::from_bytes(&key_bytes))
}

/// Read an Ed25519 `iroh::SecretKey` from a regular non-symlink file (32 raw bytes or 64 hex)
/// after verifying zero ancestor symlinks and single-fd owner-only permissions
/// (`mode & 0o077 == 0` via `fstat(fd)` on the opened descriptor, zero `lstat -> open` TOCTOU).
pub fn load_secret_key_file(path: &Path) -> Result<iroh::SecretKey, String> {
    const MAX_SECRET_KEY_FILE_BYTES: usize = 128;
    let resolved = noble_store_core::fs_slot::resolve_out_dir_path(path)
        .map_err(|e| format!("invalid --secret-key-file `{}`: {e}", path.display()))?;
    noble_store_core::fs_slot::reject_symlink_in_path(&resolved, false)
        .map_err(|e| format!("invalid --secret-key-file `{}`: {e}", path.display()))?;
    let raw = match crate::fs_slot::read_regular_file_nofollow_owner_only(
        &resolved,
        MAX_SECRET_KEY_FILE_BYTES,
    ) {
        Ok(bytes) => bytes,
        Err(crate::fs_slot::ReadOwnerOnlyError::SymlinkAttack(msg)) => {
            return Err(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: --secret-key-file `{}` rejected ({msg})",
                path.display()
            ));
        }
        Err(crate::fs_slot::ReadOwnerOnlyError::PermissionsTooOpen(msg)) => {
            return Err(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: --secret-key-file `{}` rejected ({msg})",
                path.display()
            ));
        }
        Err(crate::fs_slot::ReadOwnerOnlyError::NotFound) => {
            return Err(format!(
                "invalid --secret-key-file `{}`: file not found",
                path.display()
            ));
        }
        Err(crate::fs_slot::ReadOwnerOnlyError::TooLarge) => {
            return Err(format!(
                "invalid --secret-key-file `{}`: exceeds {MAX_SECRET_KEY_FILE_BYTES} bytes",
                path.display()
            ));
        }
        Err(crate::fs_slot::ReadOwnerOnlyError::Other(msg)) => {
            return Err(format!(
                "invalid --secret-key-file `{}`: {msg}",
                path.display()
            ));
        }
    };
    decode_secret_key_bytes(path, &raw)
}

/// Format an error together with its full `Error::source()` chain so QUIC
/// `ConnectionError::ApplicationClosed` close reasons are never hidden behind `"connection lost"`.
#[must_use]
pub(crate) fn format_error_chain(err: &(dyn std::error::Error + 'static)) -> String {
    let mut out = err.to_string();
    let mut cur = err.source();
    while let Some(src) = cur {
        out.push_str(": ");
        out.push_str(&src.to_string());
        cur = src.source();
    }
    out
}

/// RAII wrapper around an `iroh::endpoint::Connection` that closes the QUIC connection
/// only when the final `Arc<ManagedQuicConn>` drops, preventing concurrent rotation or
/// cache replacement from aborting sibling in-flight RPC streams.
pub(crate) struct ManagedQuicConn {
    conn: Connection,
}

impl ManagedQuicConn {
    pub(crate) fn new(conn: Connection) -> Self {
        Self { conn }
    }

    pub(crate) fn connection(&self) -> &Connection {
        &self.conn
    }

    pub(crate) fn stable_id(&self) -> usize {
        self.conn.stable_id()
    }
}

impl Drop for ManagedQuicConn {
    fn drop(&mut self) {
        self.conn.close(0u32.into(), b"managed conn drop");
    }
}

/// Shared bounded connection-cache slot type storing `(Arc<ManagedQuicConn>, streams_opened)`.
pub(crate) type ManagedQuicConnSlot = AsyncMutex<Option<(Arc<ManagedQuicConn>, usize)>>;

/// Evict `managed` from `slot` iff it is still the cached connection, dropping only the cache's
/// `Arc` so any sibling in-flight RPCs keep the connection alive until they complete.
pub(crate) async fn evict_managed_quic_conn(
    slot: &ManagedQuicConnSlot,
    managed: &ManagedQuicConn,
) {
    let evicted = {
        let mut guard = slot.lock().await;
        if guard
            .as_ref()
            .is_some_and(|(cached, _)| cached.stable_id() == managed.stable_id())
        {
            guard.take()
        } else {
            None
        }
    };
    drop(evicted);
}

/// Open a bi-directional QUIC stream from `slot`, rotating cleanly at `max_streams_per_conn`
/// without calling `conn.close()` directly on evicted or replaced connections.
pub(crate) async fn open_managed_quic_bi_stream(
    slot: &ManagedQuicConnSlot,
    endpoint: &Endpoint,
    peer_addr: &EndpointAddr,
    alpn: &[u8],
    max_streams_per_conn: usize,
    label: &str,
    active_conn: &mut Option<Arc<ManagedQuicConn>>,
) -> Result<
    (
        Arc<ManagedQuicConn>,
        iroh::endpoint::SendStream,
        iroh::endpoint::RecvStream,
    ),
    String,
> {
    let mut retired: Option<Arc<ManagedQuicConn>> = None;
    let existing = {
        let mut guard = slot.lock().await;
        match guard.take() {
            Some((managed, count)) if count >= max_streams_per_conn => {
                retired = Some(managed);
                None
            }
            Some((managed, count)) => {
                let next_count = count.saturating_add(1);
                *guard = Some((Arc::clone(&managed), next_count));
                Some(managed)
            }
            None => None,
        }
    };
    drop(retired);
    if let Some(managed) = existing {
        *active_conn = Some(Arc::clone(&managed));
        if let Ok((send, recv)) = managed.connection().open_bi().await {
            return Ok((managed, send, recv));
        }
        *active_conn = None;
        evict_managed_quic_conn(slot, &managed).await;
    }
    let conn = endpoint
        .connect(peer_addr.clone(), alpn)
        .await
        .map_err(|e| format!("iroh {label} connect failed: {}", format_error_chain(&e)))?;
    let managed = Arc::new(ManagedQuicConn::new(conn));
    let (send, recv) = managed
        .connection()
        .open_bi()
        .await
        .map_err(|e| format!("iroh {label} open_bi failed: {}", format_error_chain(&e)))?;
    let replaced = {
        let mut guard = slot.lock().await;
        guard.replace((Arc::clone(&managed), 1))
    };
    *active_conn = Some(Arc::clone(&managed));
    drop(replaced);
    Ok((managed, send, recv))
}

/// Gracefully drain a bounded QUIC connection after exiting its stream accept loop so the final
/// accepted stream's response is never aborted in-flight by a premature `CONNECTION_CLOSE`.
pub(crate) async fn finish_bounded_connection(
    conn: &Connection,
    close_reason: Option<(u32, &'static [u8])>,
    shutting_down: bool,
) {
    if let Some((code, msg)) = close_reason {
        if code == 3 {
            tokio::select! {
                _ = conn.closed() => {}
                _ = conn.accept_bi() => {
                    conn.close(code.into(), msg);
                }
                _ = tokio::time::sleep(Duration::from_millis(250)) => {
                    conn.close(code.into(), msg);
                }
            }
        } else {
            conn.close(code.into(), msg);
        }
    } else if shutting_down {
        let _ = tokio::time::timeout(Duration::from_millis(250), conn.closed()).await;
    }
}

/// Truncate a UTF-8 string to at most `max_bytes` bytes on a valid UTF-8 char boundary.
#[must_use]
pub(crate) fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end = end.saturating_sub(1);
    }
    &s[..end]
}

/// Hard wire cap on a single JSON-encoded `WorldMerkleResponse` (including 4 KiB Bao framing).
pub const MAX_WORLD_MERKLE_RESPONSE_BYTES: usize = 20 * 1024 * 1024;
const MAX_REMOTE_BAO_CACHE_BLOBS: usize = 4096;
/// Hard byte cap on cached Bao-verified blobs held in memory by `RemoteQuicBaoStorage` (64 MiB).
pub const MAX_REMOTE_BAO_CACHE_BYTES: usize = 64 * 1024 * 1024;
/// Hard total fetched-bytes cap per `RemoteQuicBaoStorage` sync session (128 MiB).
pub const MAX_REMOTE_SYNC_FETCH_BYTES: usize = 128 * 1024 * 1024;
/// Hard total fetch-count cap per `RemoteQuicBaoStorage` sync session.
pub const MAX_REMOTE_SYNC_FETCH_COUNT: usize = MAX_HAMT_REACHABLE_BLOBS;

/// Hard cap on concurrent inbound QUIC connections on `IrohPeerNode`.
pub const MAX_PEER_NODE_CONCURRENT_CONNS: usize = 64;
/// Hard cap on concurrent inbound QUIC connections from any single remote peer `EndpointId`.
pub const MAX_CONCURRENT_CONNS_PER_PEER: usize = 8;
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

pub(crate) async fn bind_loopback_endpoint(alpns: Vec<Vec<u8>>) -> Result<Endpoint, CoreError> {
    bind_loopback_endpoint_with_key(alpns, None).await
}

pub(crate) async fn bind_loopback_endpoint_with_key(
    alpns: Vec<Vec<u8>>,
    secret_key: Option<iroh::SecretKey>,
) -> Result<Endpoint, CoreError> {
    bind_endpoint_with_profile(alpns, secret_key, &TransportBindProfile::LoopbackOnly).await
}

pub(crate) async fn bind_endpoint_with_profile(
    alpns: Vec<Vec<u8>>,
    secret_key: Option<iroh::SecretKey>,
    profile: &TransportBindProfile,
) -> Result<Endpoint, CoreError> {
    validate_bind_profile(profile, secret_key.is_some())?;
    let bind_addr = match profile {
        TransportBindProfile::LoopbackOnly => SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: _,
        } => *bind_addr,
    };
    let mut builder = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(bind_addr)
        .map_err(|e| CoreError::Transport(format!("iroh bind_addr `{bind_addr}` failed: {e}")))?;
    if let Some(key) = secret_key {
        builder = builder.secret_key(key);
    }
    if !alpns.is_empty() {
        builder = builder.alpns(alpns);
    }
    let endpoint = builder
        .bind()
        .await
        .map_err(|e| CoreError::Transport(format!("iroh endpoint bind failed: {e}")))?;
    let addr = endpoint.addr();
    let ips: Vec<SocketAddr> = addr.ip_addrs().copied().collect();
    match profile {
        TransportBindProfile::LoopbackOnly => {
            if ips.is_empty() || ips.iter().any(|sa| !sa.ip().is_loopback()) {
                endpoint.close().await;
                return Err(CoreError::Transport(format!(
                    "iroh loopback bind produced non-loopback or empty IP addresses: {ips:?}"
                )));
            }
        }
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers: _,
        } => {
            if ips.is_empty() {
                endpoint.close().await;
                return Err(CoreError::Transport(
                    "iroh authenticated bind produced zero bound IP addresses".to_string(),
                ));
            }
        }
    }
    Ok(endpoint)
}

fn block_in_place_multithread<T, E, F>(
    handle: &Handle,
    fut: F,
    map_runtime_err: impl FnOnce(String) -> E,
) -> Result<T, E>
where
    F: Future<Output = Result<T, E>>,
{
    let is_current_thread = handle.runtime_flavor() == RuntimeFlavor::CurrentThread
        || Handle::try_current()
            .is_ok_and(|cur| cur.runtime_flavor() == RuntimeFlavor::CurrentThread);
    if is_current_thread {
        return Err(map_runtime_err(
            "blocking Iroh QUIC call requires a multi-threaded Tokio runtime".to_string(),
        ));
    }
    tokio::task::block_in_place(|| handle.block_on(fut))
}

/// Real Iroh QUIC peer serving an untrusted doc index and content-addressed blob store.
#[derive(Clone)]
pub struct IrohPeerNode {
    endpoint: Endpoint,
    state: Arc<RwLock<PeerStoreState>>,
}

impl IrohPeerNode {
    /// Bind a real `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`).
    pub async fn bind_loopback() -> Result<Self, CoreError> {
        let endpoint = bind_loopback_endpoint(vec![NOBLE_WORLD_STORE_ALPN.to_vec()]).await?;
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
    pub fn publish_raw_entry(
        &self,
        entry: DocIndexEntry,
        raw_bytes: Vec<u8>,
    ) -> Result<(), CoreError> {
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
        let peer_conn_limiter =
            PerPeerStreamLimiter::new(MAX_CONCURRENT_CONNS_PER_PEER, MAX_TRACKED_STREAM_PEERS);
        let peer_limiter =
            PerPeerStreamLimiter::new(MAX_STREAMS_PER_PEER, MAX_TRACKED_STREAM_PEERS);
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
                let peer_conn_limiter_conn = peer_conn_limiter.clone();
                let peer_limiter_conn = peer_limiter.clone();
                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    let Ok(Ok(conn)) =
                        tokio::time::timeout(WORLD_STORE_STREAM_TIMEOUT, incoming).await
                    else {
                        return;
                    };
                    let remote_id = conn.remote_id();
                    let Some(_peer_conn_guard) = peer_conn_limiter_conn.try_acquire(remote_id)
                    else {
                        conn.close(1u32.into(), b"peer conn limit");
                        return;
                    };
                    let mut stream_tasks: JoinSet<()> = JoinSet::new();
                    while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                        while stream_tasks.try_join_next().is_some() {}
                        let Ok(stream_permit) = Arc::clone(&stream_sem_conn).try_acquire_owned()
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
        .map_err(|e| CoreError::Transport(format!("QUIC write status failed: {}", format_error_chain(&e))))?;
    send.write_all(&len_u32.to_be_bytes())
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC write len failed: {}", format_error_chain(&e))))?;
    send.write_all(payload)
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC write payload failed: {}", format_error_chain(&e))))?;
    send.finish()
        .map_err(|e| CoreError::Transport(format!("QUIC finish failed: {}", format_error_chain(&e))))?;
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
            .map_err(|e| CoreError::Transport(format!("QUIC chunked read failed: {}", format_error_chain(&e))))?;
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

pub(crate) async fn ensure_stream_eof(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(), CoreError> {
    let mut extra = [0u8; 1];
    match recv
        .read(&mut extra)
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC EOF check failed: {}", format_error_chain(&e))))?
    {
        None => Ok(()),
        Some(_) => Err(CoreError::Transport(
            "QUIC stream contained unexpected trailing bytes after frame".to_string(),
        )),
    }
}

pub(crate) async fn read_bounded_payload(
    recv: &mut iroh::endpoint::RecvStream,
    max_bytes: usize,
) -> Result<(u8, Vec<u8>), CoreError> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| CoreError::Transport(format!("QUIC read header failed: {}", format_error_chain(&e))))?;
    let status = header[0];
    let len = u32::from_be_bytes([header[1], header[2], header[3], header[4]]) as usize;
    if len > max_bytes {
        return Err(CoreError::BundleTooLarge {
            actual: len,
            max: max_bytes,
        });
    }
    let buf = read_exact_chunked(recv, len).await?;
    ensure_stream_eof(recv).await?;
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
    if let Err(e) = ensure_stream_eof(recv).await {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }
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
    if let Err(e) = ensure_stream_eof(recv).await {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }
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
    /// Bind a local client `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`).
    pub async fn bind_loopback(initial_peers: Vec<EndpointAddr>) -> Result<Self, CoreError> {
        let endpoint = bind_loopback_endpoint(Vec::new()).await?;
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
        block_in_place_multithread(
            &self.handle,
            async {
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
            },
            CoreError::Transport,
        )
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
        block_in_place_multithread(
            &self.handle,
            async {
                let mut integrity_err: Option<CoreError> = None;
                let mut last_err = CoreError::Transport("no peers configured".to_string());
                for addr in peers {
                    let peer_id = addr.id;
                    match tokio::time::timeout(self.rpc_timeout, self.rpc_peer(addr, &req, capped))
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
            },
            CoreError::Transport,
        )
    }
}

// ---------------------------------------------------------------------------
// Live Iroh QUIC + 4 KiB Bao Subtree Sync for `merkle_world` (`NMD1`)
// ---------------------------------------------------------------------------

/// Request envelope sent over `NOBLE_WORLD_MERKLE_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum WorldMerkleRequest {
    GetWorldRoot,
    GetBlobBao { hash_hex: String },
}

/// Response envelope returned over `NOBLE_WORLD_MERKLE_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum WorldMerkleResponse {
    WorldRoot { root_hex: Option<String> },
    BlobBao { bao_json: String },
    NotFound,
}

/// Summary report returned by [`sync_world_over_quic_bao`] after verified Merkle + Bao sync.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuicBaoSyncReport {
    pub old_world_root: Option<Blake3Hex32>,
    pub new_world_root: Blake3Hex32,
    pub new_generation: u64,
    pub blobs_transferred: usize,
    pub bytes_transferred: usize,
    pub nodes_visited: usize,
    pub subtrees_skipped: usize,
    pub wire_fetches: usize,
    pub bao_verified: bool,
}

/// Real loopback-safe Iroh QUIC server exposing a local [`ShardedDiskBlobStore`] +
/// [`AtomicWorldRootRef`] over `NOBLE_WORLD_MERKLE_ALPN` with 4 KiB Bao stream framing.
#[derive(Clone)]
pub struct IrohWorldSyncServer {
    endpoint: Endpoint,
    store: Arc<ShardedDiskBlobStore>,
    world_root_ref: Arc<AtomicWorldRootRef>,
    served_requests: Arc<AtomicUsize>,
}

impl IrohWorldSyncServer {
    /// Bind a real `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`).
    pub async fn bind_loopback(
        store: Arc<ShardedDiskBlobStore>,
        world_root_ref: AtomicWorldRootRef,
    ) -> Result<Self, CoreError> {
        let endpoint = bind_loopback_endpoint(vec![NOBLE_WORLD_MERKLE_ALPN.to_vec()]).await?;
        Ok(Self {
            endpoint,
            store,
            world_root_ref: Arc::new(world_root_ref),
            served_requests: Arc::new(AtomicUsize::new(0)),
        })
    }

    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    pub fn endpoint_id(&self) -> EndpointId {
        self.endpoint.id()
    }

    pub fn current_world_root(&self) -> Result<Option<Blake3Hex32>, CoreError> {
        self.world_root_ref.read_current()
    }

    pub fn served_requests(&self) -> usize {
        self.served_requests.load(Ordering::Acquire)
    }

    /// Spawn an unbounded background QUIC accept loop with strict connection, global stream,
    /// per-peer stream, and per-stream timeout bounds.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        self.spawn_accept_loop_bounded(None)
    }

    /// Spawn a background QUIC accept loop that exits cleanly once `max_requests` bi-stream
    /// requests have been reserved and handled (or runs indefinitely when `max_requests` is `None`).
    pub fn spawn_accept_loop_bounded(&self, max_requests: Option<usize>) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let store = Arc::clone(&self.store);
        let world_root_ref = Arc::clone(&self.world_root_ref);
        let served_requests = Arc::clone(&self.served_requests);
        let reserved_requests = Arc::new(AtomicUsize::new(0));
        let conn_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_CONNS));
        let stream_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS));
        let peer_conn_limiter =
            PerPeerStreamLimiter::new(MAX_CONCURRENT_CONNS_PER_PEER, MAX_TRACKED_STREAM_PEERS);
        let peer_limiter =
            PerPeerStreamLimiter::new(MAX_STREAMS_PER_PEER, MAX_TRACKED_STREAM_PEERS);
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
                let store_conn = Arc::clone(&store);
                let ref_conn = Arc::clone(&world_root_ref);
                let served_conn = Arc::clone(&served_requests);
                let reserved_conn = Arc::clone(&reserved_requests);
                let stream_sem_conn = Arc::clone(&stream_sem);
                let peer_conn_limiter_conn = peer_conn_limiter.clone();
                let peer_limiter_conn = peer_limiter.clone();
                let shutdown_tx_conn = shutdown_tx.clone();
                let mut shutdown_rx_conn = shutdown_tx.subscribe();

                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    let Ok(Ok(conn)) =
                        tokio::time::timeout(WORLD_STORE_STREAM_TIMEOUT, incoming).await
                    else {
                        return;
                    };
                    let remote_id = conn.remote_id();
                    let Some(_peer_conn_guard) = peer_conn_limiter_conn.try_acquire(remote_id)
                    else {
                        conn.close(1u32.into(), b"peer conn limit");
                        return;
                    };
                    let mut stream_tasks: JoinSet<()> = JoinSet::new();
                    loop {
                        if *shutdown_rx_conn.borrow() {
                            break;
                        }
                        let accepted = tokio::select! {
                            changed = shutdown_rx_conn.changed() => match changed {
                                Ok(()) if *shutdown_rx_conn.borrow() => break,
                                Ok(()) => continue,
                                Err(_) => break,
                            },
                            res = conn.accept_bi() => match res {
                                Ok(pair) => pair,
                                Err(_) => break,
                            },
                        };
                        let (mut send, mut recv) = accepted;
                        while stream_tasks.try_join_next().is_some() {}
                        if let Some(cap) = max_requests {
                            let reserve_res = reserved_conn.fetch_update(
                                Ordering::AcqRel,
                                Ordering::Acquire,
                                |cur| {
                                    if cur < cap {
                                        Some(cur.saturating_add(1))
                                    } else {
                                        None
                                    }
                                },
                            );
                            match reserve_res {
                                Ok(prev) => {
                                    if prev.saturating_add(1) >= cap {
                                        match shutdown_tx_conn.send(true) {
                                            Ok(()) | Err(_) => {}
                                        }
                                    }
                                }
                                Err(_) => {
                                    match shutdown_tx_conn.send(true) {
                                        Ok(()) | Err(_) => {}
                                    }
                                    break;
                                }
                            }
                        }
                        let Ok(stream_permit) = Arc::clone(&stream_sem_conn).try_acquire_owned()
                        else {
                            continue;
                        };
                        let Some(peer_guard) = peer_limiter_conn.try_acquire(remote_id) else {
                            drop(stream_permit);
                            continue;
                        };
                        let store_stream = Arc::clone(&store_conn);
                        let ref_stream = Arc::clone(&ref_conn);
                        let served_stream = Arc::clone(&served_conn);

                        stream_tasks.spawn(async move {
                            let _stream_permit = stream_permit;
                            let _peer_guard = peer_guard;
                            match tokio::time::timeout(
                                WORLD_STORE_STREAM_TIMEOUT,
                                handle_world_merkle_bi_stream(
                                    &store_stream,
                                    &ref_stream,
                                    &mut send,
                                    &mut recv,
                                ),
                            )
                            .await
                            {
                                Ok(Ok(())) | Ok(Err(_)) | Err(_) => {}
                            }
                            served_stream.fetch_add(1, Ordering::AcqRel);
                        });
                    }
                    while stream_tasks.join_next().await.is_some() {}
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

async fn handle_world_merkle_bi_stream(
    store: &ShardedDiskBlobStore,
    world_root_ref: &AtomicWorldRootRef,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(), CoreError> {
    let mut len_buf = [0u8; 4];
    recv.read_exact(&mut len_buf)
        .await
        .map_err(|e| CoreError::Transport(format!("read world-merkle req len failed: {e}")))?;
    let req_len = u32::from_be_bytes(len_buf) as usize;
    if req_len > MAX_REQUEST_BYTES {
        return write_err_frame(send, b"request too large").await;
    }
    let req_buf = read_exact_chunked(recv, req_len).await?;
    if let Err(e) = ensure_stream_eof(recv).await {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }
    if let Err(e) = reject_duplicate_json_keys(&req_buf) {
        return write_err_frame(send, e.to_string().as_bytes()).await;
    }

    let req: WorldMerkleRequest = match serde_json::from_slice(&req_buf) {
        Ok(r) => r,
        Err(e) => {
            let msg = format!("bad world-merkle request JSON: {e}");
            return write_err_frame(send, msg.as_bytes()).await;
        }
    };

    let resp = match req {
        WorldMerkleRequest::GetWorldRoot => match world_root_ref.read_current() {
            Ok(root_opt) => WorldMerkleResponse::WorldRoot {
                root_hex: root_opt.map(|d| d.to_hex()),
            },
            Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
        },
        WorldMerkleRequest::GetBlobBao { hash_hex } => {
            let digest = match Blake3Hex32::parse_hex(&hash_hex) {
                Ok(d) => d,
                Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
            };
            match SlotStoragePort::get_blob(store, &digest) {
                Ok(Some(bytes)) => {
                    let bao_stream = match encode_bao_stream(&bytes) {
                        Ok(s) => s,
                        Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
                    };
                    let bao_json = serde_json::to_string(&bao_stream).map_err(|e| {
                        CoreError::Transport(format!("encode bao stream JSON failed: {e}"))
                    })?;
                    WorldMerkleResponse::BlobBao { bao_json }
                }
                Ok(None) => WorldMerkleResponse::NotFound,
                Err(e) => return write_err_frame(send, e.to_string().as_bytes()).await,
            }
        }
    };

    let resp_bytes = serde_json::to_vec(&resp)
        .map_err(|e| CoreError::Transport(format!("encode world-merkle resp failed: {e}")))?;
    if resp_bytes.len() > MAX_WORLD_MERKLE_RESPONSE_BYTES {
        return write_err_frame(send, b"world-merkle response exceeds hard cap").await;
    }
    write_frame(send, RESP_STATUS_OK, &resp_bytes).await
}

/// Fail-closed 4 KiB chunk-group Bao verification + full BLAKE3 digest binding for a
/// JSON-encoded [`BaoEncodedStream`] fetched over QUIC.
pub fn verify_bao_json_for_digest(
    bao_json: &str,
    expected_digest: &Blake3Hex32,
) -> Result<Vec<u8>, StoreError> {
    reject_duplicate_json_keys(bao_json.as_bytes()).map_err(StoreError::Core)?;
    let stream: BaoEncodedStream = serde_json::from_str(bao_json).map_err(|e| {
        StoreError::Storage(format!(
            "parse BaoEncodedStream JSON for {}: {e}",
            expected_digest.to_hex()
        ))
    })?;
    let BaoEncodedStream {
        root_hash,
        total_len,
        chunk_count,
        packets,
    } = stream;
    if total_len > (MAX_BUNDLE_BYTES as u64) {
        return Err(StoreError::BlobTooLarge {
            actual: usize::try_from(total_len).unwrap_or(usize::MAX),
            max: MAX_BUNDLE_BYTES,
        });
    }

    let mut verifier = BaoStreamVerifier::new(root_hash, total_len).map_err(|e| {
        StoreError::Storage(format!(
            "Bao verifier init failed for {}: {e}",
            expected_digest.to_hex()
        ))
    })?;
    if chunk_count != verifier.chunk_count() {
        return Err(StoreError::Storage(format!(
            "{E_BAO_LENGTH_MISMATCH}: stream chunk_count ({chunk_count}) != expected ({})",
            verifier.chunk_count()
        )));
    }
    if (packets.len() as u64) != chunk_count {
        return Err(StoreError::Storage(format!(
            "{E_BAO_LENGTH_MISMATCH}: packet count ({}) != chunk_count ({chunk_count})",
            packets.len()
        )));
    }
    for packet in &packets {
        verifier.verify_chunk(packet).map_err(|e| {
            StoreError::Storage(format!(
                "Bao 4 KiB chunk verification failed for {}: {e}",
                expected_digest.to_hex()
            ))
        })?;
    }
    let payload = verifier.finish().map_err(|e| {
        StoreError::Storage(format!(
            "Bao stream finish failed for {}: {e}",
            expected_digest.to_hex()
        ))
    })?;
    let actual = Blake3Hex32::of_bytes(&payload);
    if &actual != expected_digest {
        return Err(StoreError::BlobDigestMismatch {
            expected: expected_digest.clone(),
            actual,
        });
    }
    Ok(payload)
}

/// Real loopback-safe Iroh QUIC client for `NOBLE_WORLD_MERKLE_ALPN` with incremental
/// fail-closed 4 KiB Bao verification and exact wire-fetch accounting.
pub struct IrohWorldSyncClient {
    endpoint: Endpoint,
    peer_addr: EndpointAddr,
    handle: Handle,
    rpc_timeout: Duration,
    blobs_fetched_over_wire: Arc<AtomicUsize>,
    cached_conn: Arc<AsyncMutex<Option<Connection>>>,
}

impl IrohWorldSyncClient {
    /// Bind a local client `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`).
    pub async fn bind_loopback(peer_addr: EndpointAddr) -> Result<Self, CoreError> {
        let endpoint = bind_loopback_endpoint(Vec::new()).await?;
        Ok(Self {
            endpoint,
            peer_addr,
            handle: Handle::current(),
            rpc_timeout: WORLD_STORE_STREAM_TIMEOUT,
            blobs_fetched_over_wire: Arc::new(AtomicUsize::new(0)),
            cached_conn: Arc::new(AsyncMutex::new(None)),
        })
    }

    pub fn with_rpc_timeout(mut self, timeout: Duration) -> Self {
        self.rpc_timeout = timeout.max(Duration::from_millis(1));
        self
    }

    pub fn blobs_fetched_over_wire(&self) -> usize {
        self.blobs_fetched_over_wire.load(Ordering::Acquire)
    }

    pub async fn close(self) {
        if let Some(conn) = self.cached_conn.lock().await.take() {
            conn.close(0u32.into(), b"done");
        }
        self.endpoint.close().await;
    }

    async fn open_bi_stream(
        &self,
    ) -> Result<(iroh::endpoint::SendStream, iroh::endpoint::RecvStream), CoreError> {
        let existing = self.cached_conn.lock().await.clone();
        if let Some(conn) = existing {
            if let Ok(pair) = conn.open_bi().await {
                return Ok(pair);
            }
            let mut guard = self.cached_conn.lock().await;
            *guard = None;
        }
        let conn = self
            .endpoint
            .connect(self.peer_addr.clone(), NOBLE_WORLD_MERKLE_ALPN)
            .await
            .map_err(|e| CoreError::Transport(format!("iroh world-merkle connect failed: {e}")))?;
        let pair = conn
            .open_bi()
            .await
            .map_err(|e| CoreError::Transport(format!("iroh world-merkle open_bi failed: {e}")))?;
        let mut guard = self.cached_conn.lock().await;
        *guard = Some(conn);
        Ok(pair)
    }

    async fn rpc_world_merkle(
        &self,
        req: &WorldMerkleRequest,
        max_resp_bytes: usize,
    ) -> Result<WorldMerkleResponse, CoreError> {
        let (mut send, mut recv) = self.open_bi_stream().await?;
        let req_bytes = serde_json::to_vec(req)
            .map_err(|e| CoreError::Transport(format!("encode world-merkle req failed: {e}")))?;
        let req_len = u32::try_from(req_bytes.len())
            .map_err(|_| CoreError::Transport("world-merkle req too large".to_string()))?;
        send.write_all(&req_len.to_be_bytes())
            .await
            .map_err(|e| CoreError::Transport(format!("write world-merkle req len failed: {e}")))?;
        send.write_all(&req_bytes).await.map_err(|e| {
            CoreError::Transport(format!("write world-merkle req body failed: {e}"))
        })?;
        send.finish()
            .map_err(|e| CoreError::Transport(format!("finish world-merkle req failed: {e}")))?;

        let (status, payload) = read_bounded_payload(&mut recv, max_resp_bytes).await?;
        if status != RESP_STATUS_OK {
            let msg = String::from_utf8_lossy(&payload).to_string();
            return Err(CoreError::Transport(format!("peer error: {msg}")));
        }
        reject_duplicate_json_keys(&payload)?;
        serde_json::from_slice(&payload)
            .map_err(|e| CoreError::MalformedJson(format!("world-merkle response JSON: {e}")))
    }

    /// Fetch the remote peer's committed 32-byte `world_root` digest over QUIC.
    pub async fn fetch_remote_world_root_async(&self) -> Result<Option<Blake3Hex32>, CoreError> {
        let resp = tokio::time::timeout(
            self.rpc_timeout,
            self.rpc_world_merkle(&WorldMerkleRequest::GetWorldRoot, MAX_REQUEST_BYTES),
        )
        .await
        .map_err(|_| CoreError::Transport("peer timed out on GetWorldRoot".to_string()))??;
        match resp {
            WorldMerkleResponse::WorldRoot {
                root_hex: Some(hex),
            } => Ok(Some(Blake3Hex32::parse_hex(&hex)?)),
            WorldMerkleResponse::WorldRoot { root_hex: None } => Ok(None),
            other => Err(CoreError::Transport(format!(
                "unexpected response to GetWorldRoot: {other:?}"
            ))),
        }
    }

    /// Synchronous wrapper for fetching the remote peer's 32-byte `world_root` digest.
    pub fn fetch_remote_world_root(&self) -> Result<Option<Blake3Hex32>, CoreError> {
        block_in_place_multithread(
            &self.handle,
            self.fetch_remote_world_root_async(),
            CoreError::Transport,
        )
    }

    /// Fetch one content-addressed blob over QUIC with fail-closed 4 KiB Bao + BLAKE3 checks.
    pub async fn fetch_blob_bao_verified_async(
        &self,
        digest: &Blake3Hex32,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        self.blobs_fetched_over_wire.fetch_add(1, Ordering::AcqRel);
        let req = WorldMerkleRequest::GetBlobBao {
            hash_hex: digest.to_hex(),
        };
        let resp = tokio::time::timeout(
            self.rpc_timeout,
            self.rpc_world_merkle(&req, MAX_WORLD_MERKLE_RESPONSE_BYTES),
        )
        .await
        .map_err(|_| {
            StoreError::Core(CoreError::Transport(format!(
                "peer timed out on GetBlobBao {}",
                digest.to_hex()
            )))
        })?
        .map_err(StoreError::Core)?;

        match resp {
            WorldMerkleResponse::BlobBao { bao_json } => {
                let verified = verify_bao_json_for_digest(&bao_json, digest)?;
                Ok(Some(verified))
            }
            WorldMerkleResponse::NotFound => Ok(None),
            other => Err(StoreError::Storage(format!(
                "unexpected response to GetBlobBao {}: {other:?}",
                digest.to_hex()
            ))),
        }
    }

    /// Synchronous wrapper fetching and Bao-verifying one blob over QUIC.
    pub fn fetch_blob_bao_verified(
        &self,
        digest: &Blake3Hex32,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        block_in_place_multithread(
            &self.handle,
            self.fetch_blob_bao_verified_async(digest),
            |msg| StoreError::Core(CoreError::Transport(msg)),
        )
    }

    /// Borrow a read-only [`RemoteQuicBaoStorage`] adapter implementing [`SlotStoragePort`].
    pub fn remote_storage(&self) -> RemoteQuicBaoStorage<'_> {
        RemoteQuicBaoStorage::new(self)
    }
}

#[derive(Default)]
struct RemoteBaoCacheState {
    entries: BTreeMap<Blake3Hex32, Vec<u8>>,
    cached_bytes: usize,
    total_fetched_bytes: usize,
    total_fetched_count: usize,
}

/// Read-only [`SlotStoragePort`] backed by [`IrohWorldSyncClient`] + fail-closed 4 KiB
/// [`BaoStreamVerifier`] and a byte- and count-bounded verified content-addressed cache so each
/// missing blob is fetched over QUIC at most once without unbounded RAM amplification.
pub struct RemoteQuicBaoStorage<'a> {
    client: &'a IrohWorldSyncClient,
    cache_state: Mutex<RemoteBaoCacheState>,
}

impl<'a> RemoteQuicBaoStorage<'a> {
    pub fn new(client: &'a IrohWorldSyncClient) -> Self {
        Self {
            client,
            cache_state: Mutex::new(RemoteBaoCacheState::default()),
        }
    }

    pub fn blobs_fetched_over_wire(&self) -> usize {
        self.client.blobs_fetched_over_wire()
    }
}

impl SlotStoragePort for RemoteQuicBaoStorage<'_> {
    fn put_contract(&mut self, _entry: &ContractStoreEntry) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteQuicBaoStorage is read-only (put_contract forbidden)".to_string(),
        ))
    }

    fn get_contract(
        &self,
        _contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        Err(StoreError::Storage(
            "RemoteQuicBaoStorage does not serve contracts".to_string(),
        ))
    }

    fn put_blob_verified(
        &mut self,
        _expected_digest: &Blake3Hex32,
        _bytes: &[u8],
    ) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteQuicBaoStorage is read-only (put_blob_verified forbidden)".to_string(),
        ))
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        {
            let state = self
                .cache_state
                .lock()
                .map_err(|_| StoreError::Storage("remote Bao cache lock poisoned".to_string()))?;
            if let Some(cached) = state.entries.get(digest) {
                return Ok(Some(cached.clone()));
            }
            if state.total_fetched_count >= MAX_REMOTE_SYNC_FETCH_COUNT {
                return Err(StoreError::CapacityExceeded {
                    kind: "remote_sync_fetch_count",
                    max: MAX_REMOTE_SYNC_FETCH_COUNT,
                });
            }
        }
        let fetched = self.client.fetch_blob_bao_verified(digest)?;
        {
            let mut state = self
                .cache_state
                .lock()
                .map_err(|_| StoreError::Storage("remote Bao cache lock poisoned".to_string()))?;
            state.total_fetched_count = state.total_fetched_count.saturating_add(1);
            if let Some(ref bytes) = fetched {
                let next_total = state.total_fetched_bytes.checked_add(bytes.len()).ok_or(
                    StoreError::CapacityExceeded {
                        kind: "remote_sync_fetch_bytes",
                        max: MAX_REMOTE_SYNC_FETCH_BYTES,
                    },
                )?;
                if next_total > MAX_REMOTE_SYNC_FETCH_BYTES {
                    return Err(StoreError::CapacityExceeded {
                        kind: "remote_sync_fetch_bytes",
                        max: MAX_REMOTE_SYNC_FETCH_BYTES,
                    });
                }
                state.total_fetched_bytes = next_total;
                if state.entries.len() < MAX_REMOTE_BAO_CACHE_BLOBS
                    && state
                        .cached_bytes
                        .checked_add(bytes.len())
                        .is_some_and(|next_cached| next_cached <= MAX_REMOTE_BAO_CACHE_BYTES)
                {
                    if state
                        .entries
                        .insert(digest.clone(), bytes.clone())
                        .is_none()
                    {
                        state.cached_bytes = state.cached_bytes.saturating_add(bytes.len());
                    }
                }
            }
        }
        Ok(fetched)
    }

    fn read_active_slot(&self, _abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Err(StoreError::Storage(
            "RemoteQuicBaoStorage does not serve active slots".to_string(),
        ))
    }

    fn commit_slot_atomic(&mut self, _slot: VerifiedImplSlot) -> Result<(), StoreError> {
        Err(StoreError::Storage(
            "RemoteQuicBaoStorage is read-only (commit_slot_atomic forbidden)".to_string(),
        ))
    }
}

enum SyncReconcilePolicy<F> {
    RefuseRemoteProofAdmitted,
    AdmitWith(F),
}

fn sync_world_over_quic_bao_with_handle<F>(
    handle: &Handle,
    local_store: &mut ShardedDiskBlobStore,
    local_ref: &AtomicWorldRootRef,
    peer_addr: EndpointAddr,
    policy: SyncReconcilePolicy<F>,
) -> Result<QuicBaoSyncReport, String>
where
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    let old_world_root = local_ref.read_current().map_err(|e| e.to_string())?;
    let client = handle
        .block_on(IrohWorldSyncClient::bind_loopback(peer_addr))
        .map_err(|e| e.to_string())?;

    let sync_result = (|| -> Result<QuicBaoSyncReport, String> {
        let remote_root = handle
            .block_on(client.fetch_remote_world_root_async())
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "remote peer has no committed world_root".to_string())?;

        let remote_storage = client.remote_storage();
        let receipt = match policy {
            SyncReconcilePolicy::RefuseRemoteProofAdmitted => reconcile_world_from_peer(
                local_store,
                old_world_root.as_ref(),
                &remote_storage,
                &remote_root,
            ),
            SyncReconcilePolicy::AdmitWith(verify_remote_npkg) => {
                reconcile_world_from_peer_admitting(
                    local_store,
                    old_world_root.as_ref(),
                    &remote_storage,
                    &remote_root,
                    verify_remote_npkg,
                )
            }
        }
        .map_err(|e| e.to_string())?;

        local_ref
            .compare_and_swap(old_world_root.as_ref(), receipt.new_world_snapshot())
            .map_err(|e| e.to_string())?;

        Ok(QuicBaoSyncReport {
            old_world_root,
            new_world_root: receipt.new_world_root().clone(),
            new_generation: receipt.new_generation(),
            blobs_transferred: receipt.blobs_transferred(),
            bytes_transferred: receipt.bytes_transferred(),
            nodes_visited: receipt.nodes_visited(),
            subtrees_skipped: receipt.subtrees_skipped(),
            wire_fetches: remote_storage.blobs_fetched_over_wire(),
            bao_verified: true,
        })
    })();

    handle.block_on(client.close());
    sync_result
}

fn run_sync_world_over_quic_bao<F>(
    local_store: &mut ShardedDiskBlobStore,
    local_ref: &AtomicWorldRootRef,
    peer_addr: EndpointAddr,
    fn_name: &str,
    policy: SyncReconcilePolicy<F>,
) -> Result<QuicBaoSyncReport, String>
where
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    match Handle::try_current() {
        Ok(handle) if handle.runtime_flavor() == RuntimeFlavor::MultiThread => {
            tokio::task::block_in_place(|| {
                sync_world_over_quic_bao_with_handle(
                    &handle,
                    local_store,
                    local_ref,
                    peer_addr,
                    policy,
                )
            })
        }
        Ok(_) => Err(format!(
            "{fn_name} requires a multi-threaded Tokio runtime or synchronous caller"
        )),
        Err(_) => {
            let rt = tokio::runtime::Builder::new_multi_thread()
                .worker_threads(2)
                .enable_all()
                .build()
                .map_err(|e| format!("create tokio runtime for QUIC Bao sync: {e}"))?;
            sync_world_over_quic_bao_with_handle(
                rt.handle(),
                local_store,
                local_ref,
                peer_addr,
                policy,
            )
        }
    }
}

/// Fetch a remote peer's 32-byte `world_root` over live Iroh QUIC (`NOBLE_WORLD_MERKLE_ALPN`),
/// run Merkle-HAMT subtree reconciliation with fail-closed 4 KiB Bao verification on every
/// transferred blob, and atomically advance `local_ref` upon full verification.
///
/// Refuses fail-closed (`E_MERKLE_WORLD_UNADMITTED_CANDIDATE`) any remote `ProofAdmitted` Pareto
/// candidate without a local consumer admission policy; use [`sync_world_over_quic_bao_admitting`]
/// to re-verify remote `ProofAdmitted` candidates locally.
pub fn sync_world_over_quic_bao(
    local_store: &mut ShardedDiskBlobStore,
    local_ref: &AtomicWorldRootRef,
    peer_addr: EndpointAddr,
) -> Result<QuicBaoSyncReport, String> {
    let policy: SyncReconcilePolicy<fn(&[u8]) -> Result<NpkgV3Admitted<'_>, StoreError>> =
        SyncReconcilePolicy::RefuseRemoteProofAdmitted;
    run_sync_world_over_quic_bao(
        local_store,
        local_ref,
        peer_addr,
        "sync_world_over_quic_bao",
        policy,
    )
}

/// Fetch a remote peer's 32-byte `world_root` over live Iroh QUIC (`NOBLE_WORLD_MERKLE_ALPN`),
/// run Merkle-HAMT subtree reconciliation with fail-closed 4 KiB Bao verification AND local
/// consumer-owned [`NpkgV3Admitted`] re-admission for every incoming `ProofAdmitted` Pareto
/// candidate, and atomically advance `local_ref` upon full verification.
pub fn sync_world_over_quic_bao_admitting<F>(
    local_store: &mut ShardedDiskBlobStore,
    local_ref: &AtomicWorldRootRef,
    peer_addr: EndpointAddr,
    verify_remote_npkg: F,
) -> Result<QuicBaoSyncReport, String>
where
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    run_sync_world_over_quic_bao(
        local_store,
        local_ref,
        peer_addr,
        "sync_world_over_quic_bao_admitting",
        SyncReconcilePolicy::AdmitWith(verify_remote_npkg),
    )
}
