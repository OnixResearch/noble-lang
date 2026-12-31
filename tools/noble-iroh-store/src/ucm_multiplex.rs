#![forbid(unsafe_code)]
//! Single-Endpoint Multi-ALPN Multiplexed Iroh QUIC Server (`ucm_multiplex`).
//!
//! Binds **ONE** `iroh::Endpoint` on **ONE** `EndpointId` and **ONE** UDP socket advertising
//! ALL THREE Noble UCM ALPNs:
//! - `NOBLE_UCM_SYNC_ALPN` (`noble-ucm-sync/v1`)
//! - `NOBLE_UCM_CACHE_SYNC_ALPN` (`noble-ucm-cache-sync/v1`)
//! - `UCM_COMPUTE_ALPN` (`noble-ucm-compute/v1`)
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`, zero lint
//! suppressions, zero inline unit tests, zero struct wildcards, zero copy-pasted protocol logic).
//! Live `reload_allowed_peers` / `reload_access_policy` updates all three ALPN handlers atomically
//! and notifies active connection loops so revoked persistent connections are closed immediately
//! with application close code `4` (`E_TRANSPORT_PEER_UNAUTHORIZED`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, RwLock};
use std::time::{Duration, Instant};

use iroh::endpoint::{Connection, Incoming, RecvStream, SendStream};
use iroh::{Endpoint, EndpointAddr, EndpointId, SecretKey};
use noble_store_core::core::{Blake3Hex32, CoreError};
use noble_store_core::fs_slot::{reject_symlink_in_path, resolve_out_dir_path};
use tokio::sync::{watch, OwnedSemaphorePermit, Semaphore};
use tokio::task::{JoinHandle, JoinSet};

use crate::iroh_transport::{
    bind_endpoint_with_profile, finish_bounded_connection, init_live_allowed_peers,
    live_allowed_peer_count, swap_live_allowed_peers, LiveAllowedPeers, PerPeerStreamGuard,
    PerPeerStreamLimiter, TransportBindProfile, E_TRANSPORT_AUTH_REQUIRED,
    E_TRANSPORT_PEER_UNAUTHORIZED, MAX_CONCURRENT_CONNS_PER_PEER, MAX_PEER_NODE_CONCURRENT_CONNS,
    MAX_PEER_NODE_CONCURRENT_STREAMS, MAX_STREAMS_PER_PEER,
};
use crate::ucm_cache_sync::{
    handle_cache_bi_stream, CacheAcceptShared, CacheStreamPermits, UcmCacheServerMetricsSnapshot,
    CACHE_SYNC_CONN_IDLE_TIMEOUT, CACHE_SYNC_STREAM_TIMEOUT, MAX_CACHE_SYNC_STREAMS_PER_CONN,
    NOBLE_UCM_CACHE_SYNC_ALPN, UCM_CACHE_HEALTH_SCHEMA,
};
use crate::ucm_remote_compute::{
    handle_multiplex_compute_bi_stream, MultiplexComputeAcceptShared,
    MultiplexComputeStreamPermits, UcmComputeServerMetricsSnapshot, COMPUTE_CONN_IDLE_TIMEOUT,
    COMPUTE_STREAM_TIMEOUT, MAX_COMPUTE_STREAMS_PER_CONN, UCM_COMPUTE_HEALTH_SCHEMA,
};
pub use crate::ucm_remote_compute::{
    ComputeCacheWritePolicy, ComputeCacheWriteRule, UCM_COMPUTE_ALPN,
};
use crate::ucm_sync::{
    access_allowed_peer_count, access_allows_peer, access_bind_profile_snapshot,
    access_push_policy_snapshot, handle_ucm_bi_stream, reserve_ucm_request,
    validate_authenticated_access_pair, UcmAcceptShared, UcmPushPolicy, UcmStreamPermits,
    UcmSyncAccessPolicy, UcmSyncServerMetricsSnapshot, MAX_CONCURRENT_PUSH_STREAMS,
    MAX_STREAMS_PER_CONN, NOBLE_UCM_SYNC_ALPN, UCM_CONN_IDLE_TIMEOUT, UCM_HEALTH_SCHEMA,
    UCM_STREAM_TIMEOUT,
};

/// Fail-closed error code: accepted connection negotiated an ALPN not served by this multiplexer.
pub const E_MULTIPLEX_UNKNOWN_ALPN: &str = "E_MULTIPLEX_UNKNOWN_ALPN";

/// Schema identifier for production atomic `ucm-daemon` `/health` JSON status snapshots.
pub const UCM_DAEMON_HEALTH_SCHEMA: &str = "noble-ucm-daemon-health/v1";

/// Domain separator for [`UcmDaemonHealthSnapshot::snapshot_blake3`].
pub const UCM_DAEMON_HEALTH_DIGEST_DOMAIN: &[u8] = b"noble-ucm-daemon-health-digest/v1\0";

/// Exact `noble-iroh-store` crate binary version stamped into health snapshots.
pub const UCM_DAEMON_BINARY_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Default periodic refresh interval for atomic `--health-file` snapshots.
pub const DEFAULT_HEALTH_SNAPSHOT_INTERVAL_MS: u64 = 1_000;
pub const MIN_HEALTH_SNAPSHOT_INTERVAL_MS: u64 = 100;
pub const MAX_HEALTH_SNAPSHOT_INTERVAL_MS: u64 = 60_000;

/// Production live `/health` status JSON snapshot emitted atomically by `ucm-daemon`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmDaemonHealthSnapshot {
    pub schema: String,
    pub binary_version: String,
    pub endpoint_id: String,
    pub bind_mode: String,
    pub push_policy: String,
    pub compute_cache_write_policy: String,
    pub active_alpns: Vec<String>,
    pub admitted_npkg_count: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub served_requests_total: u64,
    pub ucm_sync_requests: u64,
    pub cache_sync_requests: u64,
    pub compute_requests: u64,
    pub rejected_unauthorized_peers: u64,
    pub allowed_peer_count: usize,
    pub uptime_secs: u64,
    pub uptime_ms: u64,
    pub snapshot_unix_secs: u64,
    pub snapshot_blake3: String,
}

impl UcmDaemonHealthSnapshot {
    /// Compute canonical domain-separated BLAKE3 digest over all snapshot fields (zero wildcards).
    #[must_use]
    pub fn compute_digest(&self) -> String {
        let Self {
            schema,
            binary_version,
            endpoint_id,
            bind_mode,
            push_policy,
            compute_cache_write_policy,
            active_alpns,
            admitted_npkg_count,
            cache_hits,
            cache_misses,
            served_requests_total,
            ucm_sync_requests,
            cache_sync_requests,
            compute_requests,
            rejected_unauthorized_peers,
            allowed_peer_count,
            uptime_secs,
            uptime_ms,
            snapshot_unix_secs,
            snapshot_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(UCM_DAEMON_HEALTH_DIGEST_DOMAIN);
        for s in [
            schema.as_str(),
            binary_version.as_str(),
            endpoint_id.as_str(),
            bind_mode.as_str(),
            push_policy.as_str(),
            compute_cache_write_policy.as_str(),
        ] {
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        h.update(&(active_alpns.len() as u64).to_le_bytes());
        for alpn in active_alpns {
            h.update(&(alpn.len() as u64).to_le_bytes());
            h.update(alpn.as_bytes());
        }
        for v in [
            *admitted_npkg_count,
            *cache_hits,
            *cache_misses,
            *served_requests_total,
            *ucm_sync_requests,
            *cache_sync_requests,
            *compute_requests,
            *rejected_unauthorized_peers,
            *allowed_peer_count as u64,
            *uptime_secs,
            *uptime_ms,
            *snapshot_unix_secs,
        ] {
            h.update(&v.to_le_bytes());
        }
        h.finalize().to_hex().to_string()
    }

    /// Verify that `snapshot_blake3` matches the recomputed canonical digest.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.snapshot_blake3 == self.compute_digest()
    }
}

/// Dedicated short pre-authentication handshake timeout preventing unauthenticated stalled peers
/// from holding handshake slots indefinitely.
pub const UCM_HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(2);

/// Hard cap on concurrent in-flight unauthenticated QUIC handshakes (separate from authenticated
/// fleet connection slots in `conn_sem`).
pub const MAX_PRE_AUTH_HANDSHAKES: usize = 64;

const MAX_MULTIPLEX_TRACKED_PEERS: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MultiplexAlpn {
    UcmSync,
    UcmCacheSync,
    UcmCompute,
}

impl MultiplexAlpn {
    fn from_bytes(alpn: &[u8]) -> Option<Self> {
        if alpn == NOBLE_UCM_SYNC_ALPN {
            Some(Self::UcmSync)
        } else if alpn == NOBLE_UCM_CACHE_SYNC_ALPN {
            Some(Self::UcmCacheSync)
        } else if alpn == UCM_COMPUTE_ALPN {
            Some(Self::UcmCompute)
        } else {
            None
        }
    }

    const fn max_streams_per_conn(self) -> usize {
        match self {
            Self::UcmSync => MAX_STREAMS_PER_CONN,
            Self::UcmCacheSync => MAX_CACHE_SYNC_STREAMS_PER_CONN,
            Self::UcmCompute => MAX_COMPUTE_STREAMS_PER_CONN,
        }
    }

    const fn idle_timeout(self) -> Duration {
        match self {
            Self::UcmSync => UCM_CONN_IDLE_TIMEOUT,
            Self::UcmCacheSync => CACHE_SYNC_CONN_IDLE_TIMEOUT,
            Self::UcmCompute => COMPUTE_CONN_IDLE_TIMEOUT,
        }
    }
}

/// Single-endpoint multi-ALPN Iroh QUIC server serving `noble-ucm-sync/v1`,
/// `noble-ucm-cache-sync/v1`, and `noble-ucm-compute/v1` on one `EndpointId` and one UDP socket.
#[derive(Clone)]
pub struct IrohUcmMultiplexServer {
    endpoint: Endpoint,
    store_dir: Arc<PathBuf>,
    bind_profile: Arc<TransportBindProfile>,
    allowed_peers: LiveAllowedPeers,
    access_policy: Arc<RwLock<UcmSyncAccessPolicy>>,
    cache_write_rule: Arc<RwLock<ComputeCacheWriteRule>>,
    policy_rev_tx: Arc<watch::Sender<u64>>,
    ucm_served_requests: Arc<AtomicU64>,
    ucm_blobs_served: Arc<AtomicU64>,
    ucm_bytes_served: Arc<AtomicU64>,
    cache_served_requests: Arc<AtomicU64>,
    cache_blobs_served: Arc<AtomicU64>,
    cache_bytes_served: Arc<AtomicU64>,
    compute_served_requests: Arc<AtomicU64>,
    compute_cache_hits: Arc<AtomicU64>,
    compute_cache_misses: Arc<AtomicU64>,
    compute_return_values: Arc<RwLock<BTreeMap<Blake3Hex32, u64>>>,
    rejected_unauthorized_peers: Arc<AtomicU64>,
    started_at: Arc<Instant>,
}

impl IrohUcmMultiplexServer {
    /// Bind a single-endpoint multiplexed UCM server strictly on loopback (`127.0.0.1:0`) with
    /// default [`UcmPushPolicy::AllowLoopbackFastForward`].
    pub async fn bind_loopback(store_dir: PathBuf) -> Result<Self, CoreError> {
        Self::bind_loopback_with_policy(store_dir, UcmPushPolicy::AllowLoopbackFastForward).await
    }

    /// Bind a single-endpoint multiplexed UCM server strictly on loopback enforcing `push_policy`.
    pub async fn bind_loopback_with_policy(
        store_dir: PathBuf,
        push_policy: UcmPushPolicy,
    ) -> Result<Self, CoreError> {
        Self::bind_with_profile(
            store_dir,
            push_policy,
            None,
            TransportBindProfile::LoopbackOnly,
        )
        .await
    }

    /// Bind ONE `iroh::Endpoint` advertising `NOBLE_UCM_SYNC_ALPN`, `NOBLE_UCM_CACHE_SYNC_ALPN`,
    /// and `UCM_COMPUTE_ALPN` under an explicit [`TransportBindProfile`].
    pub async fn bind_with_profile(
        store_dir: PathBuf,
        push_policy: UcmPushPolicy,
        secret_key: Option<SecretKey>,
        profile: TransportBindProfile,
    ) -> Result<Self, CoreError> {
        Self::bind_with_profile_and_cache_rule(
            store_dir,
            push_policy,
            ComputeCacheWriteRule::FollowPushPolicyPerPeer,
            secret_key,
            profile,
        )
        .await
    }

    /// Bind ONE `iroh::Endpoint` advertising all three Noble UCM ALPNs with an explicit
    /// [`ComputeCacheWritePolicy`] controlling whether `EvalPureTerm` persists new `NPC1` entries.
    pub async fn bind_with_profile_and_cache_policy(
        store_dir: PathBuf,
        push_policy: UcmPushPolicy,
        cache_write_policy: ComputeCacheWritePolicy,
        secret_key: Option<SecretKey>,
        profile: TransportBindProfile,
    ) -> Result<Self, CoreError> {
        Self::bind_with_profile_and_cache_rule(
            store_dir,
            push_policy,
            ComputeCacheWriteRule::from_explicit_policy(cache_write_policy),
            secret_key,
            profile,
        )
        .await
    }

    /// Bind ONE `iroh::Endpoint` advertising all three Noble UCM ALPNs with an explicit live
    /// [`ComputeCacheWriteRule`] controlling per-peer `NPC1` cache writes in `EvalPureTerm`.
    pub async fn bind_with_profile_and_cache_rule(
        store_dir: PathBuf,
        push_policy: UcmPushPolicy,
        cache_write_rule: ComputeCacheWriteRule,
        secret_key: Option<SecretKey>,
        profile: TransportBindProfile,
    ) -> Result<Self, CoreError> {
        match &profile {
            TransportBindProfile::AuthenticatedBind {
                bind_addr: _,
                allowed_peers,
            }
            | TransportBindProfile::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers,
                relay_url: _,
            } => {
                validate_authenticated_access_pair(allowed_peers, &push_policy)?;
            }
            TransportBindProfile::LoopbackOnly => {}
        }
        let resolved = resolve_out_dir_path(&store_dir)?;
        reject_symlink_in_path(&resolved, true)?;
        let alpns = vec![
            NOBLE_UCM_SYNC_ALPN.to_vec(),
            NOBLE_UCM_CACHE_SYNC_ALPN.to_vec(),
            UCM_COMPUTE_ALPN.to_vec(),
        ];
        let endpoint = bind_endpoint_with_profile(alpns, secret_key, &profile).await?;
        let allowed_peers = init_live_allowed_peers(&profile);
        let access_policy = Arc::new(RwLock::new(UcmSyncAccessPolicy {
            allowed_peers: allowed_peers.clone(),
            push_policy,
        }));
        let cache_write_rule = Arc::new(RwLock::new(cache_write_rule));
        let (policy_rev_tx, _rx) = watch::channel(0u64);
        Ok(Self {
            endpoint,
            store_dir: Arc::new(resolved),
            bind_profile: Arc::new(profile),
            allowed_peers,
            access_policy,
            cache_write_rule,
            policy_rev_tx: Arc::new(policy_rev_tx),
            ucm_served_requests: Arc::new(AtomicU64::new(0)),
            ucm_blobs_served: Arc::new(AtomicU64::new(0)),
            ucm_bytes_served: Arc::new(AtomicU64::new(0)),
            cache_served_requests: Arc::new(AtomicU64::new(0)),
            cache_blobs_served: Arc::new(AtomicU64::new(0)),
            cache_bytes_served: Arc::new(AtomicU64::new(0)),
            compute_served_requests: Arc::new(AtomicU64::new(0)),
            compute_cache_hits: Arc::new(AtomicU64::new(0)),
            compute_cache_misses: Arc::new(AtomicU64::new(0)),
            compute_return_values: Arc::new(RwLock::new(BTreeMap::new())),
            rejected_unauthorized_peers: Arc::new(AtomicU64::new(0)),
            started_at: Arc::new(crate::iroh_transport::monotonic_now()),
        })
    }

    fn bump_policy_revision(&self) {
        self.policy_rev_tx
            .send_modify(|rev| *rev = rev.wrapping_add(1));
    }

    /// Atomically replace BOTH the active peer allowlist and [`UcmPushPolicy`] across all three ALPNs
    /// and immediately close any revoked persistent connections with code `4`.
    ///
    /// **Intentional fail-closed one-way lockdown latch:** when `next_push` is
    /// [`UcmPushPolicy::ReadOnly`], the live [`ComputeCacheWriteRule`] is atomically latched to
    /// [`ComputeCacheWriteRule::ForceReadOnly`] so emergency ReadOnly lockdown immediately disables
    /// compute cache writes. This latch is strictly **one-way**: subsequent calls to
    /// `reload_access_policy` with [`UcmPushPolicy::AllowAuthorizedPeers`] intentionally leave
    /// `ComputeCacheWriteRule::ForceReadOnly` engaged (preventing silent privilege re-escalation
    /// after an incident lockdown; re-enabling compute cache writes requires a fresh server bind).
    pub fn reload_access_policy(
        &self,
        next_allowed: BTreeSet<EndpointId>,
        next_push: UcmPushPolicy,
    ) -> Result<(), CoreError> {
        if matches!(*self.bind_profile, TransportBindProfile::LoopbackOnly) {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_access_policy requires authenticated bind"
            )));
        }
        validate_authenticated_access_pair(&next_allowed, &next_push)?;
        let mut guard = self.access_policy.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: access_policy lock poisoned"
            ))
        })?;
        let mut rule_guard = self.cache_write_rule.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: cache_write_rule lock poisoned"
            ))
        })?;
        swap_live_allowed_peers(&guard.allowed_peers, next_allowed)?;
        if matches!(next_push, UcmPushPolicy::ReadOnly) {
            *rule_guard = ComputeCacheWriteRule::ForceReadOnly;
        }
        guard.push_policy = next_push;
        drop(rule_guard);
        drop(guard);
        self.bump_policy_revision();
        Ok(())
    }

    /// Atomically replace the active peer allowlist across all three ALPNs and immediately close any
    /// revoked persistent connections with code `4` (`E_TRANSPORT_PEER_UNAUTHORIZED`).
    pub fn reload_allowed_peers(&self, next: BTreeSet<EndpointId>) -> Result<(), CoreError> {
        if matches!(*self.bind_profile, TransportBindProfile::LoopbackOnly) {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires authenticated bind"
            )));
        }
        if next.is_empty() {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires a non-empty allowlist"
            )));
        }
        let guard = self.access_policy.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: access_policy lock poisoned"
            ))
        })?;
        if let UcmPushPolicy::AllowAuthorizedPeers(ref push_peers) = guard.push_policy {
            if !push_peers.is_subset(&next) {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers cannot drop peers \
                     required by AllowAuthorizedPeers push policy"
                )));
            }
        }
        swap_live_allowed_peers(&guard.allowed_peers, next)?;
        drop(guard);
        self.bump_policy_revision();
        Ok(())
    }

    /// Return a live up-to-date [`TransportBindProfile`] snapshot reflecting rotated allowlists.
    #[must_use]
    pub fn bind_profile(&self) -> TransportBindProfile {
        access_bind_profile_snapshot(&self.bind_profile, &self.access_policy)
    }

    #[must_use]
    pub fn push_policy(&self) -> UcmPushPolicy {
        access_push_policy_snapshot(&self.access_policy)
    }

    #[must_use]
    pub fn compute_cache_write_rule(&self) -> ComputeCacheWriteRule {
        match self.cache_write_rule.read() {
            Ok(guard) => *guard,
            Err(_) => ComputeCacheWriteRule::ForceReadOnly,
        }
    }

    #[must_use]
    pub fn compute_cache_write_policy(&self) -> ComputeCacheWritePolicy {
        let Ok(access_guard) = self.access_policy.read() else {
            return ComputeCacheWritePolicy::ReadOnly;
        };
        let Ok(rule_guard) = self.cache_write_rule.read() else {
            return ComputeCacheWritePolicy::ReadOnly;
        };
        rule_guard.effective_policy(&access_guard.push_policy)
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
        self.ucm_served_requests
            .load(Ordering::Acquire)
            .saturating_add(self.cache_served_requests.load(Ordering::Acquire))
            .saturating_add(self.compute_served_requests.load(Ordering::Acquire))
    }

    #[must_use]
    pub fn rejected_unauthorized_peers(&self) -> u64 {
        self.rejected_unauthorized_peers.load(Ordering::Acquire)
    }

    /// Return a live operational metrics snapshot for the `noble-ucm-sync/v1` ALPN handler.
    #[must_use]
    pub fn ucm_metrics_snapshot(&self) -> UcmSyncServerMetricsSnapshot {
        let push_policy = access_push_policy_snapshot(&self.access_policy);
        UcmSyncServerMetricsSnapshot {
            schema: UCM_HEALTH_SCHEMA.to_string(),
            service: "ucm-sync".to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            push_policy: push_policy.label().to_string(),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
            served_requests: self.ucm_served_requests.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            blobs_served: self.ucm_blobs_served.load(Ordering::Acquire),
            bytes_served: self.ucm_bytes_served.load(Ordering::Acquire),
        }
    }

    /// Return a live operational metrics snapshot for the `noble-ucm-cache-sync/v1` ALPN handler.
    #[must_use]
    pub fn cache_metrics_snapshot(&self) -> UcmCacheServerMetricsSnapshot {
        UcmCacheServerMetricsSnapshot {
            schema: UCM_CACHE_HEALTH_SCHEMA.to_string(),
            service: "ucm-cache-sync".to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            allowed_peer_count: live_allowed_peer_count(&self.allowed_peers),
            served_requests: self.cache_served_requests.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            blobs_served: self.cache_blobs_served.load(Ordering::Acquire),
            bytes_served: self.cache_bytes_served.load(Ordering::Acquire),
        }
    }

    /// Return a live operational metrics snapshot for the `noble-ucm-compute/v1` ALPN handler.
    #[must_use]
    pub fn compute_metrics_snapshot(&self) -> UcmComputeServerMetricsSnapshot {
        UcmComputeServerMetricsSnapshot {
            schema: UCM_COMPUTE_HEALTH_SCHEMA.to_string(),
            service: "ucm-compute".to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
            served_requests: self.compute_served_requests.load(Ordering::Acquire),
            cache_hits: self.compute_cache_hits.load(Ordering::Acquire),
            cache_misses: self.compute_cache_misses.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
        }
    }

    pub(crate) fn started_at(&self) -> Instant {
        *self.started_at
    }

    /// Build a deterministic production `/health` status JSON snapshot from injected clock and
    /// store-count inputs (pure-core; filesystem/clock I/O lives in `iroh_transport`).
    #[must_use]
    pub fn daemon_health_snapshot_at(
        &self,
        admitted_npkg_count: u64,
        uptime: Duration,
        snapshot_unix_secs: u64,
    ) -> UcmDaemonHealthSnapshot {
        let uptime_secs = uptime.as_secs();
        let uptime_ms = u64::try_from(uptime.as_millis()).unwrap_or(u64::MAX);
        let ucm_sync_requests = self.ucm_served_requests.load(Ordering::Acquire);
        let cache_sync_requests = self.cache_served_requests.load(Ordering::Acquire);
        let compute_requests = self.compute_served_requests.load(Ordering::Acquire);
        let served_requests_total = ucm_sync_requests
            .saturating_add(cache_sync_requests)
            .saturating_add(compute_requests);
        let push_policy = access_push_policy_snapshot(&self.access_policy);
        let mut snap = UcmDaemonHealthSnapshot {
            schema: UCM_DAEMON_HEALTH_SCHEMA.to_string(),
            binary_version: UCM_DAEMON_BINARY_VERSION.to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            push_policy: push_policy.label().to_string(),
            compute_cache_write_policy: self.compute_cache_write_policy().label().to_string(),
            active_alpns: vec![
                String::from_utf8_lossy(NOBLE_UCM_SYNC_ALPN).into_owned(),
                String::from_utf8_lossy(NOBLE_UCM_CACHE_SYNC_ALPN).into_owned(),
                String::from_utf8_lossy(UCM_COMPUTE_ALPN).into_owned(),
            ],
            admitted_npkg_count,
            cache_hits: self.compute_cache_hits.load(Ordering::Acquire),
            cache_misses: self.compute_cache_misses.load(Ordering::Acquire),
            served_requests_total,
            ucm_sync_requests,
            cache_sync_requests,
            compute_requests,
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
            uptime_secs,
            uptime_ms,
            snapshot_unix_secs,
            snapshot_blake3: String::new(),
        };
        snap.snapshot_blake3 = snap.compute_digest();
        snap
    }

    /// Spawn an unbounded background accept loop multiplexing all three UCM ALPNs.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        self.spawn_accept_loop_bounded(None)
    }

    fn build_accept_shared(&self, max_requests: Option<usize>) -> Arc<MultiplexAcceptShared> {
        let reserved_requests = Arc::new(AtomicUsize::new(0));
        let stream_sem = Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS));
        let peer_conn_limiter =
            PerPeerStreamLimiter::new(MAX_CONCURRENT_CONNS_PER_PEER, MAX_MULTIPLEX_TRACKED_PEERS);
        let peer_limiter =
            PerPeerStreamLimiter::new(MAX_STREAMS_PER_PEER, MAX_MULTIPLEX_TRACKED_PEERS);
        let ucm_ctx = Arc::new(UcmAcceptShared {
            endpoint_id: self.endpoint.id(),
            store_dir: Arc::clone(&self.store_dir),
            bind_profile: Arc::clone(&self.bind_profile),
            access_policy: Arc::clone(&self.access_policy),
            served_requests: Arc::clone(&self.ucm_served_requests),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
            blobs_served: Arc::clone(&self.ucm_blobs_served),
            bytes_served: Arc::clone(&self.ucm_bytes_served),
            reserved_requests: Arc::clone(&reserved_requests),
            stream_sem: Arc::clone(&stream_sem),
            push_sem: Arc::new(Semaphore::new(MAX_CONCURRENT_PUSH_STREAMS)),
            peer_conn_limiter: peer_conn_limiter.clone(),
            peer_limiter: peer_limiter.clone(),
            max_requests,
        });
        let cache_ctx = Arc::new(CacheAcceptShared {
            endpoint_id: self.endpoint.id(),
            store_dir: Arc::clone(&self.store_dir),
            bind_profile: Arc::clone(&self.bind_profile),
            allowed_peers: self.allowed_peers.clone(),
            served_requests: Arc::clone(&self.cache_served_requests),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
            blobs_served: Arc::clone(&self.cache_blobs_served),
            bytes_served: Arc::clone(&self.cache_bytes_served),
            reserved_requests: Arc::clone(&reserved_requests),
            stream_sem: Arc::clone(&stream_sem),
            peer_conn_limiter: peer_conn_limiter.clone(),
            peer_limiter: peer_limiter.clone(),
            max_requests,
        });
        let compute_ctx = Arc::new(MultiplexComputeAcceptShared {
            endpoint_id: self.endpoint.id(),
            store_dir: Arc::clone(&self.store_dir),
            bind_profile: Arc::clone(&self.bind_profile),
            access_policy: Arc::clone(&self.access_policy),
            cache_write_rule: Arc::clone(&self.cache_write_rule),
            served_requests: Arc::clone(&self.compute_served_requests),
            cache_hits: Arc::clone(&self.compute_cache_hits),
            cache_misses: Arc::clone(&self.compute_cache_misses),
            return_value_memo: Arc::clone(&self.compute_return_values),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
        });
        Arc::new(MultiplexAcceptShared {
            ucm: ucm_ctx,
            cache: cache_ctx,
            compute: compute_ctx,
            reserved_requests,
            conn_sem: Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_CONNS)),
            stream_sem,
            peer_conn_limiter,
            peer_limiter,
            policy_rev_tx: Arc::clone(&self.policy_rev_tx),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
            max_requests,
        })
    }

    /// Spawn a background accept loop that exits cleanly after `max_requests` total bi-stream
    /// requests across all three ALPNs have been reserved and handled.
    pub fn spawn_accept_loop_bounded(&self, max_requests: Option<usize>) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let shared = self.build_accept_shared(max_requests);
        let pre_auth_sem = Arc::new(Semaphore::new(MAX_PRE_AUTH_HANDSHAKES));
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
                let Ok(pre_auth_permit) = Arc::clone(&pre_auth_sem).try_acquire_owned() else {
                    drop(incoming);
                    continue;
                };
                let ctx_conn = Arc::clone(&shared);
                let tx_conn = shutdown_tx.clone();
                let rx_conn = shutdown_tx.subscribe();
                conn_tasks.spawn(async move {
                    serve_multiplex_connection(
                        incoming,
                        pre_auth_permit,
                        ctx_conn,
                        tx_conn,
                        rx_conn,
                    )
                    .await;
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

struct MultiplexAcceptShared {
    ucm: Arc<UcmAcceptShared>,
    cache: Arc<CacheAcceptShared>,
    compute: Arc<MultiplexComputeAcceptShared>,
    reserved_requests: Arc<AtomicUsize>,
    conn_sem: Arc<Semaphore>,
    stream_sem: Arc<Semaphore>,
    peer_conn_limiter: PerPeerStreamLimiter,
    peer_limiter: PerPeerStreamLimiter,
    policy_rev_tx: Arc<watch::Sender<u64>>,
    rejected_unauthorized_peers: Arc<AtomicU64>,
    max_requests: Option<usize>,
}

enum MultiplexPermitResult {
    Acquired(OwnedSemaphorePermit, PerPeerStreamGuard),
    Saturated,
    MaxRequestsReached,
}

fn acquire_multiplex_stream_permits(
    ctx: &MultiplexAcceptShared,
    remote_id: EndpointId,
    shutdown_tx: &watch::Sender<bool>,
) -> MultiplexPermitResult {
    let Ok(stream_permit) = Arc::clone(&ctx.stream_sem).try_acquire_owned() else {
        return MultiplexPermitResult::Saturated;
    };
    let Some(peer_guard) = ctx.peer_limiter.try_acquire(remote_id) else {
        drop(stream_permit);
        return MultiplexPermitResult::Saturated;
    };
    if !reserve_ucm_request(&ctx.reserved_requests, ctx.max_requests, shutdown_tx) {
        drop(peer_guard);
        drop(stream_permit);
        return MultiplexPermitResult::MaxRequestsReached;
    }
    MultiplexPermitResult::Acquired(stream_permit, peer_guard)
}

struct MultiplexStreamDispatch {
    alpn_kind: MultiplexAlpn,
    remote_id: EndpointId,
    send: SendStream,
    recv: RecvStream,
    stream_permit: OwnedSemaphorePermit,
    peer_guard: PerPeerStreamGuard,
    conn_revoked: Arc<AtomicBool>,
    revoked_rx: watch::Receiver<bool>,
}

async fn wait_for_conn_revocation(
    conn_revoked: &AtomicBool,
    revoked_rx: &mut watch::Receiver<bool>,
) {
    loop {
        if conn_revoked.load(Ordering::Acquire) || *revoked_rx.borrow() {
            return;
        }
        if revoked_rx.changed().await.is_err() {
            std::future::pending::<()>().await;
        }
    }
}

async fn run_stream_with_timeout_and_revocation<F>(
    timeout: Duration,
    cancelled: &AtomicBool,
    conn_revoked: &AtomicBool,
    revoked_rx: &mut watch::Receiver<bool>,
    fut: F,
) where
    F: std::future::Future<Output = Result<(), CoreError>>,
{
    if conn_revoked.load(Ordering::Acquire) || *revoked_rx.borrow() {
        cancelled.store(true, Ordering::Release);
        return;
    }
    tokio::pin!(fut);
    let timed = tokio::time::timeout(timeout, async {
        tokio::select! {
            _res = &mut fut => {}
            () = wait_for_conn_revocation(conn_revoked, revoked_rx) => {
                cancelled.store(true, Ordering::Release);
            }
        }
    })
    .await;
    if timed.is_err() || conn_revoked.load(Ordering::Acquire) {
        cancelled.store(true, Ordering::Release);
    }
}

fn spawn_multiplex_stream_task(
    stream_tasks: &mut JoinSet<()>,
    ctx: &Arc<MultiplexAcceptShared>,
    dispatch: MultiplexStreamDispatch,
) {
    let MultiplexStreamDispatch {
        alpn_kind,
        remote_id,
        mut send,
        mut recv,
        stream_permit,
        peer_guard,
        conn_revoked,
        mut revoked_rx,
    } = dispatch;
    let cancelled = Arc::new(AtomicBool::new(conn_revoked.load(Ordering::Acquire)));
    let ctx_shared = Arc::clone(ctx);
    stream_tasks.spawn(async move {
        let timeout = match alpn_kind {
            MultiplexAlpn::UcmSync => UCM_STREAM_TIMEOUT,
            MultiplexAlpn::UcmCacheSync => CACHE_SYNC_STREAM_TIMEOUT,
            MultiplexAlpn::UcmCompute => COMPUTE_STREAM_TIMEOUT,
        };
        let args = MultiplexBiStreamArgs {
            alpn_kind,
            ctx: ctx_shared,
            remote_id,
            stream_permit,
            peer_guard,
            cancelled: Arc::clone(&cancelled),
        };
        let fut = dispatch_multiplex_bi_stream(args, &mut send, &mut recv);
        run_stream_with_timeout_and_revocation(
            timeout,
            &cancelled,
            &conn_revoked,
            &mut revoked_rx,
            fut,
        )
        .await;
    });
}

struct MultiplexBiStreamArgs {
    alpn_kind: MultiplexAlpn,
    ctx: Arc<MultiplexAcceptShared>,
    remote_id: EndpointId,
    stream_permit: OwnedSemaphorePermit,
    peer_guard: PerPeerStreamGuard,
    cancelled: Arc<AtomicBool>,
}

async fn dispatch_multiplex_bi_stream(
    args: MultiplexBiStreamArgs,
    send: &mut SendStream,
    recv: &mut RecvStream,
) -> Result<(), CoreError> {
    let MultiplexBiStreamArgs {
        alpn_kind,
        ctx,
        remote_id,
        stream_permit,
        peer_guard,
        cancelled,
    } = args;
    match alpn_kind {
        MultiplexAlpn::UcmSync => {
            let permits = Arc::new(UcmStreamPermits::new(stream_permit, peer_guard));
            handle_ucm_bi_stream(
                Arc::clone(&ctx.ucm),
                remote_id,
                send,
                recv,
                permits,
                cancelled,
            )
            .await
        }
        MultiplexAlpn::UcmCacheSync => {
            let permits = Arc::new(CacheStreamPermits::new(stream_permit, peer_guard));
            handle_cache_bi_stream(
                Arc::clone(&ctx.cache),
                remote_id,
                send,
                recv,
                permits,
                cancelled,
            )
            .await
        }
        MultiplexAlpn::UcmCompute => {
            let permits = Arc::new(MultiplexComputeStreamPermits::new(
                stream_permit,
                peer_guard,
            ));
            handle_multiplex_compute_bi_stream(
                Arc::clone(&ctx.compute),
                remote_id,
                send,
                recv,
                permits,
                cancelled,
            )
            .await
        }
    }
}

enum ConnLoopEvent {
    BiStream(SendStream, RecvStream),
    Revoked,
    IdleTimeout,
    Stop,
}

async fn next_multiplex_event(
    conn: &Connection,
    ctx: &MultiplexAcceptShared,
    remote_id: &EndpointId,
    idle_timeout: Duration,
    shutdown_rx: &mut watch::Receiver<bool>,
    policy_rev_rx: &mut watch::Receiver<u64>,
) -> ConnLoopEvent {
    loop {
        if *shutdown_rx.borrow() {
            return ConnLoopEvent::Stop;
        }
        if !access_allows_peer(&ctx.ucm.access_policy, remote_id) {
            return ConnLoopEvent::Revoked;
        }
        tokio::select! {
            changed = shutdown_rx.changed() => match changed {
                Ok(()) if *shutdown_rx.borrow() => return ConnLoopEvent::Stop,
                Ok(()) => continue,
                Err(_) => return ConnLoopEvent::Stop,
            },
            rev = policy_rev_rx.changed() => match rev {
                Ok(()) => {
                    if !access_allows_peer(&ctx.ucm.access_policy, remote_id) {
                        return ConnLoopEvent::Revoked;
                    }
                    continue;
                }
                Err(_) => return ConnLoopEvent::Stop,
            },
            res = tokio::time::timeout(idle_timeout, conn.accept_bi()) => match res {
                Ok(Ok((send, recv))) => return ConnLoopEvent::BiStream(send, recv),
                Ok(Err(_)) => return ConnLoopEvent::Stop,
                Err(_) => return ConnLoopEvent::IdleTimeout,
            },
        }
    }
}

struct RevocationSignal {
    flag: Arc<AtomicBool>,
    tx: watch::Sender<bool>,
}

impl RevocationSignal {
    fn new() -> Self {
        let (tx, _rx) = watch::channel(false);
        Self {
            flag: Arc::new(AtomicBool::new(false)),
            tx,
        }
    }

    fn trigger(&self, conn: &Connection, rejected_counter: &AtomicU64) {
        self.flag.store(true, Ordering::Release);
        let _prev = self.tx.send_replace(true);
        rejected_counter.fetch_add(1, Ordering::AcqRel);
        conn.close(4u32.into(), E_TRANSPORT_PEER_UNAUTHORIZED.as_bytes());
    }
}

async fn run_multiplex_stream_loop(
    conn: &Connection,
    ctx: &Arc<MultiplexAcceptShared>,
    alpn_kind: MultiplexAlpn,
    remote_id: EndpointId,
    shutdown_tx: &watch::Sender<bool>,
    shutdown_rx: &mut watch::Receiver<bool>,
    policy_rev_rx: &mut watch::Receiver<u64>,
) -> Option<(u32, &'static [u8])> {
    let mut stream_tasks: JoinSet<()> = JoinSet::new();
    let mut accepted_streams = 0usize;
    let mut close_reason: Option<(u32, &'static [u8])> = None;
    let max_streams = alpn_kind.max_streams_per_conn();
    let idle_timeout = alpn_kind.idle_timeout();
    let rev = RevocationSignal::new();

    loop {
        if accepted_streams >= max_streams {
            close_reason = Some((3u32, b"max streams per conn"));
            break;
        }
        let event = next_multiplex_event(
            conn,
            ctx,
            &remote_id,
            idle_timeout,
            shutdown_rx,
            policy_rev_rx,
        )
        .await;
        let (send, recv) = match event {
            ConnLoopEvent::BiStream(s, r) => (s, r),
            ConnLoopEvent::Revoked => {
                rev.trigger(conn, &ctx.rejected_unauthorized_peers);
                break;
            }
            ConnLoopEvent::IdleTimeout => {
                close_reason = Some((2u32, b"idle timeout"));
                break;
            }
            ConnLoopEvent::Stop => break,
        };
        if !access_allows_peer(&ctx.ucm.access_policy, &remote_id) {
            rev.trigger(conn, &ctx.rejected_unauthorized_peers);
            drop((send, recv));
            break;
        }
        accepted_streams = accepted_streams.saturating_add(1);
        while stream_tasks.try_join_next().is_some() {}
        match acquire_multiplex_stream_permits(ctx, remote_id, shutdown_tx) {
            MultiplexPermitResult::Acquired(stream_permit, peer_guard) => {
                spawn_multiplex_stream_task(
                    &mut stream_tasks,
                    ctx,
                    MultiplexStreamDispatch {
                        alpn_kind,
                        remote_id,
                        send,
                        recv,
                        stream_permit,
                        peer_guard,
                        conn_revoked: Arc::clone(&rev.flag),
                        revoked_rx: rev.tx.subscribe(),
                    },
                );
            }
            MultiplexPermitResult::Saturated => continue,
            MultiplexPermitResult::MaxRequestsReached => break,
        }
    }
    while stream_tasks.join_next().await.is_some() {}
    close_reason
}

async fn serve_multiplex_connection(
    incoming: Incoming,
    pre_auth_permit: OwnedSemaphorePermit,
    ctx: Arc<MultiplexAcceptShared>,
    shutdown_tx: watch::Sender<bool>,
    mut shutdown_rx: watch::Receiver<bool>,
) {
    let Ok(Ok(conn)) = tokio::time::timeout(UCM_HANDSHAKE_TIMEOUT, incoming).await else {
        drop(pre_auth_permit);
        return;
    };
    let remote_id = conn.remote_id();
    let mut policy_rev_rx = ctx.policy_rev_tx.subscribe();
    if !access_allows_peer(&ctx.ucm.access_policy, &remote_id) {
        ctx.rejected_unauthorized_peers
            .fetch_add(1, Ordering::AcqRel);
        conn.close(4u32.into(), E_TRANSPORT_PEER_UNAUTHORIZED.as_bytes());
        drop(pre_auth_permit);
        return;
    }
    let Some(alpn_kind) = MultiplexAlpn::from_bytes(conn.alpn()) else {
        conn.close(5u32.into(), E_MULTIPLEX_UNKNOWN_ALPN.as_bytes());
        drop(pre_auth_permit);
        return;
    };
    let Ok(_conn_permit) = Arc::clone(&ctx.conn_sem).try_acquire_owned() else {
        conn.close(1u32.into(), b"server conn limit");
        drop(pre_auth_permit);
        return;
    };
    drop(pre_auth_permit);
    let Some(_peer_conn_guard) = ctx.peer_conn_limiter.try_acquire(remote_id) else {
        conn.close(1u32.into(), b"peer conn limit");
        return;
    };
    let close_reason = run_multiplex_stream_loop(
        &conn,
        &ctx,
        alpn_kind,
        remote_id,
        &shutdown_tx,
        &mut shutdown_rx,
        &mut policy_rev_rx,
    )
    .await;
    let shutting_down = *shutdown_rx.borrow();
    finish_bounded_connection(&conn, close_reason, shutting_down).await;
}
