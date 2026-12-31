#![forbid(unsafe_code)]
//! Live Iroh QUIC + 4 KiB Bao UCM Namespace P2P Sync & Remote-Exec Adapter (`ucm_sync`).
//!
//! Strictly outside Noble's Trusted Computing Base (forbids unsafe code,
//! zero lint suppressions, zero inline unit tests, zero struct wildcards,
//! zero direct filesystem I/O imports).
//!
//! Protocol (`NOBLE_UCM_SYNC_ALPN = b"noble-ucm-sync/v1"`):
//! - Loopback-only `iroh::Endpoint` (`presets::Minimal`, `127.0.0.1:0`) with bounded
//!   connections, streams, push concurrency, per-peer quotas, idle timeouts, and 10s
//!   per-stream deadlines with cooperative `spawn_blocking` cancellation.
//! - True delta-only set-reconciliation for both `ucm_push_over_quic_bao` and
//!   `ucm_pull_over_quic_bao` via `GetBranchHead`, chunked `HaveBlobs`, `FetchBlobBao`,
//!   and `PushBranch`.
//! - Every transferred blob is 4 KiB chunk-group Bao-verified (`BaoStreamVerifier`) +
//!   BLAKE3-verified + structurally decoded (`NUCM`, `NFD1` root & callee parity,
//!   Verus `.npkg` v3 + `spec_id` binding) in memory BEFORE persisting to disk or
//!   advancing `<store>/ucm-branches/<branch>.head`.
//! - Cryptographic fast-forward ancestry and bounded monotonic generation (enforcing
//!   `< MAX_UCM_GENERATION` and per-hop jumps `<= MAX_UCM_GENERATION_JUMP_PER_HOP`)
//!   under a kernel-enforced (`File::try_lock`) `O_NOFOLLOW` branch lock witness.
//! - Honest trust boundary: `execution_admitted` is ALWAYS `false`; executable RX sealing
//!   remains strictly gated by typed Gate 17 `.npkg` v3 admission.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, RwLock};
use std::time::Duration;

use iroh::{Endpoint, EndpointAddr, EndpointId, SecretKey};
use noble_store_core::core::{
    reject_duplicate_json_keys, Blake3Hex32, BundleHash, CoreError, MAX_BUNDLE_BYTES,
};
use noble_store_core::flat_dag_store::E_FLAT_DAG_ROOT_MISMATCH;
use noble_store_core::fs_slot::{reject_symlink_in_path, resolve_out_dir_path};
pub use noble_store_core::local_disk::{
    open_existing_local_store_if_present, read_ucm_branch_head, write_ucm_branch_head_cas,
    write_ucm_branch_head_locked, UcmBranchHeadLock, UcmBranchName,
};
use noble_store_core::local_disk::{LocalOfflineStore, MAX_UCM_BRANCH_NAME_BYTES};
use noble_store_core::storage_port::{InMemorySlotStorage, SlotStoragePort};
use noble_store_core::ucm_namespace::{
    build_remote_closure_plan, find_terms, get_snapshot, verify_npkg_v3_container_bytes,
    verify_remote_closure_blobs, NamespaceSnapshot, TermBinding, TermQuery, UcmPath,
    E_UCM_CAPACITY_EXCEEDED, E_UCM_CLOSURE_BLOB_MISSING, E_UCM_GENERATION_REGRESSION,
    E_UCM_SNAPSHOT_NOT_FOUND, E_UCM_TERM_NOT_FOUND, MAX_UCM_CLOSURE_BLOBS, MAX_UCM_TRAVERSAL_STEPS,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, FlatDagNode};
use serde::{Deserialize, Serialize};
use tokio::sync::{watch, Mutex as AsyncMutex, OwnedSemaphorePermit, Semaphore};
use tokio::task::{JoinHandle, JoinSet};

use crate::bao_stream_verify::encode_bao_stream;
use crate::iroh_transport::{
    bind_endpoint_with_profile, ensure_stream_eof, evict_managed_quic_conn,
    finish_bounded_connection, init_live_allowed_peers, live_allowed_peer_count, live_allows_peer,
    live_bind_profile_snapshot, open_managed_quic_bi_stream, read_bounded_payload,
    read_exact_chunked, swap_live_allowed_peers, validate_peer_addr_for_profile,
    verify_bao_json_for_digest, write_frame, LiveAllowedPeers, ManagedQuicConn, PerPeerStreamGuard,
    PerPeerStreamLimiter, TransportBindProfile, E_TRANSPORT_AUTH_REQUIRED,
    E_TRANSPORT_PEER_UNAUTHORIZED, MAX_CONCURRENT_CONNS_PER_PEER, MAX_PEER_NODE_CONCURRENT_CONNS,
    MAX_PEER_NODE_CONCURRENT_STREAMS, MAX_STREAMS_PER_PEER,
};

/// ALPN protocol identifier for Noble's live UCM QUIC + 4 KiB Bao P2P sync transport.
pub const NOBLE_UCM_SYNC_ALPN: &[u8] = b"noble-ucm-sync/v1";

/// Default UCM namespace branch name.
pub const DEFAULT_UCM_BRANCH: &str = "main";

/// Maximum branch name byte length.
pub const MAX_UCM_BRANCH_BYTES: usize = MAX_UCM_BRANCH_NAME_BYTES;

/// Hard wire cap on control UCM QUIC requests (`GetBranchHead`, `HaveBlobs`, `FetchBlobBao`).
pub const MAX_UCM_WIRE_REQ_BYTES: usize = 128 * 1024;

/// Hard wire cap on UCM QUIC response envelopes and `PushBranch` batch frames (20 MiB).
pub const MAX_UCM_WIRE_RESP_BYTES: usize = 20 * 1024 * 1024;

/// Hard cap on unique blobs referenced or transferred in a single UCM sync session.
pub const MAX_UCM_SYNC_BLOBS: usize = 4096;

/// Hard cap on total decoded blob bytes transferred in a single UCM sync session (64 MiB).
pub const MAX_UCM_SYNC_TOTAL_BYTES: usize = 64 * 1024 * 1024;

/// Hard upper bound on valid UCM snapshot generations (`2^48`) preventing branch-bricking jumps.
pub const MAX_UCM_GENERATION: u64 = 1u64 << 48;

/// Hard upper bound on single-hop generation delta between parent and child snapshots.
pub const MAX_UCM_GENERATION_JUMP_PER_HOP: u64 = 1_000_000;

/// Hard cap on concurrent inbound `PushBranch` streams on [`IrohUcmSyncServer`].
pub const MAX_CONCURRENT_PUSH_STREAMS: usize = 4;

/// Hard cap on total accepted bi-streams per single QUIC connection.
pub const MAX_STREAMS_PER_CONN: usize = 1024;

/// Strict wall-clock timeout enforced on each inbound and outbound UCM QUIC bi-stream.
pub const UCM_STREAM_TIMEOUT: Duration = Duration::from_secs(10);

/// Strict idle timeout enforced on open inbound QUIC connections waiting for `accept_bi()`.
pub const UCM_CONN_IDLE_TIMEOUT: Duration = Duration::from_secs(15);

/// Wire frame kind tag for bounded control RPCs (`<= MAX_UCM_WIRE_REQ_BYTES`).
pub const UCM_REQ_KIND_CONTROL: u8 = 0x01;

/// Wire frame kind tag for delta `PushBranch` batches (`<= MAX_UCM_WIRE_RESP_BYTES`).
pub const UCM_REQ_KIND_PUSH: u8 = 0x02;

/// Wire frame status byte for successful UCM RPC responses.
pub const UCM_RESP_STATUS_OK: u8 = 0x00;

/// Wire frame status byte for fail-closed UCM RPC errors.
pub const UCM_RESP_STATUS_ERR: u8 = 0x01;

/// Fail-closed error code: malformed or unsafe UCM branch name.
pub const E_UCM_INVALID_BRANCH: &str = "E_UCM_INVALID_BRANCH";
/// Fail-closed error code: timed out acquiring per-branch exclusive lockfile.
pub const E_UCM_BRANCH_LOCK_TIMEOUT: &str = "E_UCM_BRANCH_LOCK_TIMEOUT";
/// Fail-closed error code: concurrent branch head compare-and-swap mismatch.
pub const E_UCM_BRANCH_CAS_MISMATCH: &str = "E_UCM_BRANCH_CAS_MISMATCH";
/// Fail-closed error code: hash prefix matched multiple distinct terms.
pub const E_UCM_AMBIGUOUS_HASH: &str = "E_UCM_AMBIGUOUS_HASH";
/// Fail-closed error code: wire payload, blob count, or byte budget exceeded hard cap.
pub const E_UCM_WIRE_LIMIT_EXCEEDED: &str = "E_UCM_WIRE_LIMIT_EXCEEDED";
/// Fail-closed error code: remote peer returned tampered or inconsistent data.
pub const E_UCM_REMOTE_TAMPER: &str = "E_UCM_REMOTE_TAMPER";
/// Fail-closed error code: inbound `PushBranch` rejected by server [`UcmPushPolicy`].
pub const E_UCM_PUSH_UNAUTHORIZED: &str = "E_UCM_PUSH_UNAUTHORIZED";

/// Honest trust boundary disclosure emitted on every remote-exec report.
pub const UCM_REMOTE_EXEC_BOUNDARY_NOTE: &str =
    "Remote closure verified via 4 KiB Bao + BLAKE3 + NUCM + NFD1 + .npkg v3 structural checks \
     only; RX sealing remains strictly gated by typed Gate 17 .npkg v3 admission.";

const MAX_UCM_TRACKED_STREAM_PEERS: usize = 512;
const HAVE_BLOBS_CHUNK_SIZE: usize = 1024;
const UCM_REMOTE_EXEC_ATTESTATION_DOMAIN: &[u8] = b"noble-ucm-remote-exec-closure/v1\0";

/// Explicit authorization policy controlling inbound `PushBranch` RPCs on [`IrohUcmSyncServer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UcmPushPolicy {
    /// Reject all inbound `PushBranch` RPCs while continuing to serve read-only pull RPCs.
    ReadOnly,
    /// Permit fast-forward `PushBranch` from any peer connecting over loopback.
    AllowLoopbackFastForward,
    /// Permit fast-forward `PushBranch` exclusively from explicitly authorized `EndpointId`s.
    AllowAuthorizedPeers(BTreeSet<EndpointId>),
}

impl UcmPushPolicy {
    /// Return `true` iff `peer_id` is authorized to submit `PushBranch` updates.
    #[must_use]
    pub fn authorizes_peer(&self, peer_id: &EndpointId) -> bool {
        match self {
            Self::ReadOnly => false,
            Self::AllowLoopbackFastForward => true,
            Self::AllowAuthorizedPeers(peers) => peers.contains(peer_id),
        }
    }

    /// Stable machine-readable label for CLI status output.
    #[must_use]
    pub const fn label(&self) -> &'static str {
        match self {
            Self::ReadOnly => "read_only",
            Self::AllowLoopbackFastForward => "allow_loopback_fast_forward",
            Self::AllowAuthorizedPeers(_) => "allow_authorized_peers",
        }
    }
}

/// Persistence mode for [`ucm_remote_exec_over_quic_bao`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RemoteExecMode {
    /// Verify the full remote closure in memory and persist missing blobs into the local store.
    PersistVerified,
    /// Verify the full remote closure strictly in memory without writing anything to local disk.
    DryRun,
}

impl RemoteExecMode {
    #[must_use]
    pub const fn is_dry_run(self) -> bool {
        match self {
            Self::PersistVerified => false,
            Self::DryRun => true,
        }
    }
}

/// Wire carrier for a single 4 KiB Bao-encoded blob inside a `PushBranch` delta batch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmWireBaoBlob {
    pub digest_hex: String,
    pub bao_json: String,
}

/// Canonical schema string for [`UcmSyncServerMetricsSnapshot`] (`GetHealth` RPC).
pub const UCM_HEALTH_SCHEMA: &str = "noble.ucm-health.v1";

/// Live operational health and metrics snapshot returned by `GetHealth` on [`IrohUcmSyncServer`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmSyncServerMetricsSnapshot {
    pub schema: String,
    pub service: String,
    pub endpoint_id: String,
    pub bind_mode: String,
    pub push_policy: String,
    pub allowed_peer_count: usize,
    pub served_requests: u64,
    pub rejected_unauthorized_peers: u64,
    pub blobs_served: u64,
    pub bytes_served: u64,
}

/// Request envelope sent over `NOBLE_UCM_SYNC_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum UcmWireRequest {
    GetHealth,
    GetBranchHead {
        branch: String,
    },
    HaveBlobs {
        digests: Vec<String>,
    },
    FetchBlobBao {
        digest_hex: String,
    },
    PushBranch {
        branch: String,
        head_digest_hex: String,
        blobs: Vec<UcmWireBaoBlob>,
    },
}

/// Response envelope returned over `NOBLE_UCM_SYNC_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum UcmWireResponse {
    Health(UcmSyncServerMetricsSnapshot),
    BranchHead {
        head_digest_hex: Option<String>,
        generation: Option<u64>,
    },
    HaveBlobsResp {
        missing: Vec<String>,
    },
    BlobBao {
        bao_json: String,
    },
    NotFound,
    PushBranchAck {
        branch: String,
        head_digest_hex: String,
        generation: u64,
        blobs_persisted: usize,
        already_present_blobs: usize,
    },
}

/// Verified delta sync report returned by [`ucm_push_over_quic_bao`] and [`ucm_pull_over_quic_bao`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UcmQuicSyncReport {
    pub branch: String,
    pub old_head: Option<Blake3Hex32>,
    pub new_head: Blake3Hex32,
    pub new_generation: u64,
    pub blobs_transferred: usize,
    pub already_present_blobs: usize,
    pub bytes_transferred: usize,
    pub wire_fetches: usize,
    pub bao_verified: bool,
    pub execution_admitted: bool,
}

/// Verified remote closure report returned by [`ucm_remote_exec_over_quic_bao`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UcmRemoteExecReport {
    pub branch: String,
    pub snapshot_digest: Blake3Hex32,
    pub snapshot_generation: u64,
    pub term_path: String,
    pub term_spec_id: Option<Blake3Hex32>,
    pub dag_blob: Blake3Hex32,
    pub dag_root: Blake3Hex32,
    pub npkg_v3_blob: Option<Blake3Hex32>,
    pub closure_blobs: Vec<Blake3Hex32>,
    pub closure_attestation_blake3: Blake3Hex32,
    pub blobs_transferred: usize,
    pub already_present_blobs: usize,
    pub bytes_transferred: usize,
    pub wire_fetches: usize,
    pub dry_run: bool,
    pub bao_verified: bool,
    pub closure_verified: bool,
    pub execution_admitted: bool,
    pub boundary_note: String,
}

// ---------------------------------------------------------------------------
// Closure Collection & In-Memory Cryptographic/Structural Validation
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq)]
enum SyncBlobKind {
    Snapshot,
    Nfd1(Blake3Hex32),
    NpkgV3(Option<Blake3Hex32>),
}

fn check_cancelled(cancelled: &AtomicBool) -> Result<(), String> {
    if cancelled.load(Ordering::Acquire) {
        return Err("UCM request cancelled after stream timeout".to_string());
    }
    Ok(())
}

fn insert_sync_blob_ref(
    refs: &mut BTreeMap<Blake3Hex32, SyncBlobKind>,
    digest: Blake3Hex32,
    kind: SyncBlobKind,
    max_blobs: usize,
) -> Result<(), String> {
    if let Some(existing) = refs.get_mut(&digest) {
        match (existing, kind) {
            (SyncBlobKind::Snapshot, SyncBlobKind::Snapshot) => return Ok(()),
            (SyncBlobKind::Nfd1(r1), SyncBlobKind::Nfd1(r2)) if *r1 == r2 => return Ok(()),
            (SyncBlobKind::NpkgV3(s1), SyncBlobKind::NpkgV3(s2)) => match (s1.as_ref(), s2) {
                (Some(a), Some(b)) if a == &b => return Ok(()),
                (Some(a), Some(b)) => {
                    return Err(format!(
                        "{E_UCM_REMOTE_TAMPER}: snapshot binds .npkg v3 blob `{}` to conflicting \
                         spec_ids `{}` vs `{}`",
                        digest.to_hex(),
                        a.to_hex(),
                        b.to_hex()
                    ));
                }
                (None, Some(b)) => {
                    *s1 = Some(b);
                    return Ok(());
                }
                (Some(_), None) | (None, None) => return Ok(()),
            },
            (SyncBlobKind::Snapshot, SyncBlobKind::Nfd1(_) | SyncBlobKind::NpkgV3(_))
            | (SyncBlobKind::Nfd1(_), _)
            | (SyncBlobKind::NpkgV3(_), SyncBlobKind::Snapshot | SyncBlobKind::Nfd1(_)) => {
                return Err(format!(
                    "{E_UCM_REMOTE_TAMPER}: snapshot binds blob `{}` to conflicting kinds/roots",
                    digest.to_hex()
                ));
            }
        }
    }
    if refs.len() >= max_blobs {
        return Err(format!(
            "{E_UCM_CAPACITY_EXCEEDED}: closure blob count exceeds hard cap {max_blobs}"
        ));
    }
    let _ = refs.insert(digest, kind);
    Ok(())
}

fn collect_snapshot_sync_blobs(
    snap_digest: &Blake3Hex32,
    snap: &NamespaceSnapshot,
) -> Result<BTreeMap<Blake3Hex32, SyncBlobKind>, String> {
    snap.validate().map_err(|e| e.to_string())?;
    let mut refs: BTreeMap<Blake3Hex32, SyncBlobKind> = BTreeMap::new();
    insert_sync_blob_ref(
        &mut refs,
        snap_digest.clone(),
        SyncBlobKind::Snapshot,
        MAX_UCM_SYNC_BLOBS,
    )?;
    for binding in snap.terms.values() {
        insert_sync_blob_ref(
            &mut refs,
            binding.dag_blob.clone(),
            SyncBlobKind::Nfd1(binding.dag_root.clone()),
            MAX_UCM_SYNC_BLOBS,
        )?;
        if let Some(ref npkg) = binding.npkg_v3_blob {
            insert_sync_blob_ref(
                &mut refs,
                npkg.clone(),
                SyncBlobKind::NpkgV3(binding.spec_id.clone()),
                MAX_UCM_SYNC_BLOBS,
            )?;
        }
    }
    Ok(refs)
}

fn validate_nfd1_blob(
    digest: &Blake3Hex32,
    expected_root: &Blake3Hex32,
    raw: &[u8],
) -> Result<(), String> {
    let expected = DagDigest::parse_hex(&expected_root.to_hex()).map_err(|e| e.to_string())?;
    let arena = FlatDagArena::decode_nfd1(raw).map_err(|e| e.to_string())?;
    if arena.root_digest() != expected {
        return Err(format!(
            "{E_FLAT_DAG_ROOT_MISMATCH}: NFD1 blob `{}` root mismatch (expected={}, actual={})",
            digest.to_hex(),
            expected_root.to_hex(),
            arena.root_digest().to_hex()
        ));
    }
    if let Some(FlatDagNode::StoreWorldProgRoot {
        arity: _,
        num_slots: _,
        frame_bytes: _,
        ret_slot: _,
        body: _,
        entry_pre: _,
        callees: _,
        sw_callees: _,
        sw_imports: _,
    }) = arena.node(arena.root())
    {
        let _ = arena.to_store_world_prog().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn validate_npkg_v3_blob(
    digest: &Blake3Hex32,
    expected_spec_id: Option<&Blake3Hex32>,
    raw: &[u8],
) -> Result<(), String> {
    verify_npkg_v3_container_bytes(raw).map_err(|e| e.to_string())?;
    let view = verify_npkg_v3_structural_bytes(raw).map_err(|e| {
        format!("{E_UCM_REMOTE_TAMPER}: .npkg v3 structural verification failed: {e}")
    })?;
    if let Some(expected_spec) = expected_spec_id {
        if view.spec_id() != expected_spec.as_bytes() {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: .npkg v3 blob `{}` spec_id `{}` disagrees with \
                 TermBinding spec_id `{}`",
                digest.to_hex(),
                Blake3Hex32::from_bytes(*view.spec_id()).to_hex(),
                expected_spec.to_hex()
            ));
        }
    }
    Ok(())
}

fn validate_sync_blob_in_memory(
    digest: &Blake3Hex32,
    kind: &SyncBlobKind,
    raw: &[u8],
) -> Result<(), String> {
    if raw.len() > MAX_BUNDLE_BYTES {
        return Err(format!(
            "{E_UCM_WIRE_LIMIT_EXCEEDED}: blob `{}` len {} exceeds {MAX_BUNDLE_BYTES}",
            digest.to_hex(),
            raw.len()
        ));
    }
    let actual = Blake3Hex32::of_bytes(raw);
    if &actual != digest {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: blob `{}` failed BLAKE3 verification (actual={})",
            digest.to_hex(),
            actual.to_hex()
        ));
    }
    match kind {
        SyncBlobKind::Snapshot => {
            let _ = NamespaceSnapshot::decode_wire(raw).map_err(|e| e.to_string())?;
            Ok(())
        }
        SyncBlobKind::Nfd1(expected_root) => validate_nfd1_blob(digest, expected_root, raw),
        SyncBlobKind::NpkgV3(expected_spec_id) => {
            validate_npkg_v3_blob(digest, expected_spec_id.as_ref(), raw)
        }
    }
}

fn resolve_cached_callee_ssa<'a, F>(
    dag_blob: &Blake3Hex32,
    ssa_hash_cache: &mut BTreeMap<Blake3Hex32, Option<String>>,
    load_blob: &mut F,
) -> Result<Option<String>, String>
where
    F: FnMut(&Blake3Hex32) -> Result<Option<Cow<'a, [u8]>>, String>,
{
    if let Some(entry) = ssa_hash_cache.get(dag_blob) {
        return Ok(entry.clone());
    }
    let c_raw = load_blob(dag_blob)?.ok_or_else(|| {
        format!(
            "{E_UCM_CLOSURE_BLOB_MISSING}: callee NFD1 blob `{}` missing",
            dag_blob.to_hex()
        )
    })?;
    let c_arena = FlatDagArena::decode_nfd1(c_raw.as_ref()).map_err(|e| e.to_string())?;
    let h = match c_arena.to_store_world_prog() {
        Ok(cp) => Some(
            cp.canonical_ssa_blake3()
                .map_err(|e| e.to_string())?
                .as_str()
                .to_string(),
        ),
        Err(_) => None,
    };
    let _ = ssa_hash_cache.insert(dag_blob.clone(), h.clone());
    Ok(h)
}

fn collect_declared_callee_ssa<'a, F>(
    callee_roots: &[Blake3Hex32],
    by_root: &BTreeMap<&Blake3Hex32, Vec<&TermBinding>>,
    ssa_hash_cache: &mut BTreeMap<Blake3Hex32, Option<String>>,
    load_blob: &mut F,
    cancelled: Option<&AtomicBool>,
) -> Result<BTreeSet<String>, String>
where
    F: FnMut(&Blake3Hex32) -> Result<Option<Cow<'a, [u8]>>, String>,
{
    let mut declared: BTreeSet<String> = BTreeSet::new();
    for callee_root in callee_roots {
        if let Some(flag) = cancelled {
            check_cancelled(flag)?;
        }
        if let Some(c_bindings) = by_root.get(callee_root) {
            for cb in c_bindings {
                if let Some(flag) = cancelled {
                    check_cancelled(flag)?;
                }
                if let Some(ssa_hex) =
                    resolve_cached_callee_ssa(&cb.dag_blob, ssa_hash_cache, load_blob)?
                {
                    let _ = declared.insert(ssa_hex);
                }
            }
        }
    }
    Ok(declared)
}

fn verify_term_sw_callees<'a, F>(
    path: &str,
    binding: &TermBinding,
    by_root: &BTreeMap<&Blake3Hex32, Vec<&TermBinding>>,
    ssa_hash_cache: &mut BTreeMap<Blake3Hex32, Option<String>>,
    load_blob: &mut F,
    cancelled: Option<&AtomicBool>,
) -> Result<(), String>
where
    F: FnMut(&Blake3Hex32) -> Result<Option<Cow<'a, [u8]>>, String>,
{
    if let Some(flag) = cancelled {
        check_cancelled(flag)?;
    }
    let Some(dag_raw) = load_blob(&binding.dag_blob)? else {
        return Err(format!(
            "{E_UCM_CLOSURE_BLOB_MISSING}: term `{path}` NFD1 blob `{}` missing from closure",
            binding.dag_blob.to_hex()
        ));
    };
    let arena = FlatDagArena::decode_nfd1(dag_raw.as_ref()).map_err(|e| e.to_string())?;
    let is_prog_root = matches!(
        arena.node(arena.root()),
        Some(FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body: _,
            entry_pre: _,
            callees: _,
            sw_callees: _,
            sw_imports: _,
        })
    );
    if !is_prog_root {
        return Ok(());
    }
    let prog = arena.to_store_world_prog().map_err(|e| e.to_string())?;
    if prog.sw_callees.is_empty() {
        return Ok(());
    }
    let declared_callee_ssa = collect_declared_callee_ssa(
        &binding.callee_roots,
        by_root,
        ssa_hash_cache,
        load_blob,
        cancelled,
    )?;
    for sw_callee in &prog.sw_callees {
        if !declared_callee_ssa.contains(sw_callee.ssa_blake3.as_str()) {
            return Err(format!(
                "{E_UCM_CLOSURE_BLOB_MISSING}: NFD1 term `{path}` sw_callee `{}` not covered \
                 by declared callee_roots closure",
                sw_callee.ssa_blake3
            ));
        }
    }
    Ok(())
}

fn validate_terms_callee_consistency<'a, H, F>(
    snap: &NamespaceSnapshot,
    terms_to_check: &[(&str, &TermBinding)],
    mut has_blob: H,
    mut load_blob: F,
    cancelled: Option<&AtomicBool>,
) -> Result<(), String>
where
    H: FnMut(&Blake3Hex32) -> Result<bool, String>,
    F: FnMut(&Blake3Hex32) -> Result<Option<Cow<'a, [u8]>>, String>,
{
    let mut by_root: BTreeMap<&Blake3Hex32, Vec<&TermBinding>> = BTreeMap::new();
    for binding in snap.terms.values() {
        by_root.entry(&binding.dag_root).or_default().push(binding);
    }

    let mut verified_present: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut ssa_hash_cache: BTreeMap<Blake3Hex32, Option<String>> = BTreeMap::new();
    for &(path, binding) in terms_to_check {
        if let Some(flag) = cancelled {
            check_cancelled(flag)?;
        }
        for callee_root in &binding.callee_roots {
            if let Some(flag) = cancelled {
                check_cancelled(flag)?;
            }
            let Some(c_bindings) = by_root.get(callee_root) else {
                return Err(format!(
                    "{E_UCM_CLOSURE_BLOB_MISSING}: term `{path}` references callee_root `{}` \
                     absent from snapshot",
                    callee_root.to_hex()
                ));
            };
            for cb in c_bindings {
                if let Some(flag) = cancelled {
                    check_cancelled(flag)?;
                }
                if !verified_present.contains(&cb.dag_blob) {
                    if !has_blob(&cb.dag_blob)? {
                        return Err(format!(
                            "{E_UCM_CLOSURE_BLOB_MISSING}: term `{path}` callee NFD1 blob `{}` \
                             missing from verified closure",
                            cb.dag_blob.to_hex()
                        ));
                    }
                    let _ = verified_present.insert(cb.dag_blob.clone());
                }
            }
        }
        verify_term_sw_callees(
            path,
            binding,
            &by_root,
            &mut ssa_hash_cache,
            &mut load_blob,
            cancelled,
        )?;
    }
    Ok(())
}

fn check_snapshot_generation_valid(
    branch: &UcmBranchName,
    head: &Blake3Hex32,
    generation: u64,
) -> Result<(), String> {
    if generation >= MAX_UCM_GENERATION {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: refusing generation {generation} >= \
             MAX_UCM_GENERATION ({MAX_UCM_GENERATION}) on branch `{}` head {}",
            branch.as_str(),
            head.to_hex()
        ));
    }
    Ok(())
}

fn check_generation_hop_step(
    branch: &UcmBranchName,
    parent_digest: &Blake3Hex32,
    parent_gen: u64,
    child_gen: u64,
) -> Result<(), String> {
    if parent_gen >= child_gen {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: branch `{}` ancestor `{}` gen {parent_gen} is not \
             strictly below child gen {child_gen}",
            branch.as_str(),
            parent_digest.to_hex()
        ));
    }
    let jump = child_gen.saturating_sub(parent_gen);
    if jump > MAX_UCM_GENERATION_JUMP_PER_HOP {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: branch `{}` single-hop generation jump {jump} \
             (parent `{}` gen {parent_gen} -> child gen {child_gen}) exceeds \
             MAX_UCM_GENERATION_JUMP_PER_HOP ({MAX_UCM_GENERATION_JUMP_PER_HOP})",
            branch.as_str(),
            parent_digest.to_hex()
        ));
    }
    Ok(())
}

fn check_monotonic_generation(
    branch: &UcmBranchName,
    current_head: &Blake3Hex32,
    current_generation: u64,
    incoming_head: &Blake3Hex32,
    incoming_generation: u64,
) -> Result<(), String> {
    check_snapshot_generation_valid(branch, incoming_head, incoming_generation)?;
    if incoming_generation < current_generation
        || (incoming_generation == current_generation && incoming_head != current_head)
    {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: refusing non-monotonic update on branch `{}` \
             (incoming gen {incoming_generation} head {} cannot overwrite current gen \
             {current_generation} head {})",
            branch.as_str(),
            incoming_head.to_hex(),
            current_head.to_hex()
        ));
    }
    Ok(())
}

fn decode_and_check_intermediate_ancestor(
    branch: &UcmBranchName,
    incoming_head: &Blake3Hex32,
    target_ancestor: &Blake3Hex32,
    target_generation: u64,
    cur_gen: u64,
    parent_digest: &Blake3Hex32,
    parent_bytes: &[u8],
) -> Result<NamespaceSnapshot, String> {
    validate_sync_blob_in_memory(parent_digest, &SyncBlobKind::Snapshot, parent_bytes).map_err(
        |e| {
            format!(
                "{E_UCM_GENERATION_REGRESSION}: corrupt intermediate ancestor `{}`: {e}",
                parent_digest.to_hex()
            )
        },
    )?;
    let parent_snap = NamespaceSnapshot::decode_wire(parent_bytes).map_err(|e| {
        format!(
            "{E_UCM_GENERATION_REGRESSION}: invalid intermediate ancestor `{}`: {e}",
            parent_digest.to_hex()
        )
    })?;
    check_snapshot_generation_valid(branch, parent_digest, parent_snap.generation)?;
    check_generation_hop_step(branch, parent_digest, parent_snap.generation, cur_gen)?;
    if parent_snap.generation <= target_generation {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: branch `{}` head {} diverged from current head \
             {} (passed gen {target_generation} at unrelated ancestor `{}` gen {})",
            branch.as_str(),
            incoming_head.to_hex(),
            target_ancestor.to_hex(),
            parent_digest.to_hex(),
            parent_snap.generation
        ));
    }
    Ok(parent_snap)
}

struct AncestryTarget<'a> {
    branch: &'a UcmBranchName,
    incoming_head: &'a Blake3Hex32,
    incoming_snap: &'a NamespaceSnapshot,
    target_ancestor: &'a Blake3Hex32,
    target_generation: u64,
}

enum AncestryHopDecision {
    ReachedTarget,
    LoadIntermediate(Blake3Hex32),
}

fn evaluate_ancestry_hop(
    target: &AncestryTarget<'_>,
    next_parent_opt: Option<Blake3Hex32>,
    cur_gen: u64,
    visited: &mut BTreeSet<Blake3Hex32>,
) -> Result<AncestryHopDecision, String> {
    let Some(parent_digest) = next_parent_opt else {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: branch `{}` head {} does not fast-forward \
             head {} (reached genesis without ancestor link)",
            target.branch.as_str(),
            target.incoming_head.to_hex(),
            target.target_ancestor.to_hex()
        ));
    };
    if &parent_digest == target.target_ancestor {
        check_generation_hop_step(
            target.branch,
            &parent_digest,
            target.target_generation,
            cur_gen,
        )?;
        return Ok(AncestryHopDecision::ReachedTarget);
    }
    if !visited.insert(parent_digest.clone()) {
        return Err(format!(
            "{E_UCM_GENERATION_REGRESSION}: cyclic parent_snapshot `{}` on branch `{}`",
            parent_digest.to_hex(),
            target.branch.as_str()
        ));
    }
    Ok(AncestryHopDecision::LoadIntermediate(parent_digest))
}

/// Walk `parent_snapshot` backwards from `incoming_snap` through verified incoming + stored
/// `NUCM` snapshots (bounded `<= MAX_UCM_SYNC_BLOBS` hops, strictly descending generations,
/// cycle-free) until reaching `target_ancestor`. Returns intermediate ancestor snapshot digests
/// strictly between `incoming_head` and `target_ancestor`.
fn verify_fast_forward_ancestry_sync<F>(
    target: &AncestryTarget<'_>,
    mut load_snapshot_bytes: F,
    cancelled: Option<&AtomicBool>,
) -> Result<Vec<Blake3Hex32>, String>
where
    F: FnMut(&Blake3Hex32) -> Result<Option<Vec<u8>>, String>,
{
    check_monotonic_generation(
        target.branch,
        target.target_ancestor,
        target.target_generation,
        target.incoming_head,
        target.incoming_snap.generation,
    )?;
    if target.incoming_head == target.target_ancestor {
        return Ok(Vec::new());
    }
    let mut visited: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let _ = visited.insert(target.incoming_head.clone());
    let mut intermediates: Vec<Blake3Hex32> = Vec::new();
    let mut cur_gen = target.incoming_snap.generation;
    let mut next_parent_opt = target.incoming_snap.parent_snapshot.clone();

    for _hop in 0..MAX_UCM_SYNC_BLOBS {
        if let Some(flag) = cancelled {
            check_cancelled(flag)?;
        }
        let parent_digest =
            match evaluate_ancestry_hop(target, next_parent_opt, cur_gen, &mut visited)? {
                AncestryHopDecision::ReachedTarget => return Ok(intermediates),
                AncestryHopDecision::LoadIntermediate(d) => d,
            };
        let Some(parent_bytes) = load_snapshot_bytes(&parent_digest)? else {
            return Err(format!(
                "{E_UCM_GENERATION_REGRESSION}: branch `{}` missing intermediate snapshot `{}`",
                target.branch.as_str(),
                parent_digest.to_hex()
            ));
        };
        let parent_snap = decode_and_check_intermediate_ancestor(
            target.branch,
            target.incoming_head,
            target.target_ancestor,
            target.target_generation,
            cur_gen,
            &parent_digest,
            &parent_bytes,
        )?;
        intermediates.push(parent_digest);
        cur_gen = parent_snap.generation;
        next_parent_opt = parent_snap.parent_snapshot;
    }

    Err(format!(
        "{E_UCM_GENERATION_REGRESSION}: branch `{}` fast-forward ancestry walk exceeded \
         {MAX_UCM_SYNC_BLOBS} hops without reaching {}",
        target.branch.as_str(),
        target.target_ancestor.to_hex()
    ))
}

pub(crate) fn resolve_term_selector<'a>(
    snap: &'a NamespaceSnapshot,
    selector: &str,
) -> Result<(UcmPath, &'a TermBinding), String> {
    if let Some(hash_prefix) = selector.strip_prefix('#') {
        let query = TermQuery {
            prefix: None,
            hash_prefix: Some(hash_prefix.to_string()),
            signature_digest: None,
            spec_id: None,
        };
        let matches = find_terms(snap, &query).map_err(|e| e.to_string())?;
        let Some(first) = matches.first() else {
            return Err(format!(
                "{E_UCM_TERM_NOT_FOUND}: no term matching hash prefix `#{hash_prefix}`"
            ));
        };
        let same_semantic = matches.iter().all(|m| {
            m.binding.dag_root == first.binding.dag_root
                && m.binding.dag_blob == first.binding.dag_blob
                && m.binding.signature_digest == first.binding.signature_digest
                && m.binding.npkg_v3_blob == first.binding.npkg_v3_blob
                && m.binding.callee_roots == first.binding.callee_roots
                && m.binding.spec_id == first.binding.spec_id
        });
        if !same_semantic {
            return Err(format!(
                "{E_UCM_AMBIGUOUS_HASH}: hash prefix `#{hash_prefix}` matched {} terms with \
                 divergent semantic bindings",
                matches.len()
            ));
        }
        let parsed = UcmPath::parse(&first.path).map_err(|e| e.to_string())?;
        let binding = snap
            .terms
            .get(parsed.as_str())
            .ok_or_else(|| format!("{E_UCM_TERM_NOT_FOUND}: matched path missing from snapshot"))?;
        Ok((parsed, binding))
    } else {
        let parsed = UcmPath::parse(selector).map_err(|e| e.to_string())?;
        let binding = snap.terms.get(parsed.as_str()).ok_or_else(|| {
            format!(
                "{E_UCM_TERM_NOT_FOUND}: term `{}` not found in branch snapshot",
                parsed.as_str()
            )
        })?;
        Ok((parsed, binding))
    }
}

struct ClosureExpansionState<'a> {
    refs: BTreeMap<Blake3Hex32, SyncBlobKind>,
    visited_roots: BTreeSet<Blake3Hex32>,
    queue: VecDeque<&'a TermBinding>,
    closure_terms: Vec<(&'a str, &'a TermBinding)>,
}

fn expand_callee_roots<'a>(
    paths_by_root: &BTreeMap<&'a Blake3Hex32, Vec<(&'a str, &'a TermBinding)>>,
    curr: &'a TermBinding,
    max_blobs: usize,
    state: &mut ClosureExpansionState<'a>,
) -> Result<(), String> {
    for callee_root in &curr.callee_roots {
        if !state.visited_roots.insert(callee_root.clone()) {
            continue;
        }
        let Some(callee_entries) = paths_by_root.get(callee_root) else {
            return Err(format!(
                "{E_UCM_CLOSURE_BLOB_MISSING}: callee root `{}` missing in snapshot",
                callee_root.to_hex()
            ));
        };
        for &(c_path, cb) in callee_entries {
            insert_sync_blob_ref(
                &mut state.refs,
                cb.dag_blob.clone(),
                SyncBlobKind::Nfd1(cb.dag_root.clone()),
                max_blobs,
            )?;
            if let Some(ref dep_npkg) = cb.npkg_v3_blob {
                insert_sync_blob_ref(
                    &mut state.refs,
                    dep_npkg.clone(),
                    SyncBlobKind::NpkgV3(cb.spec_id.clone()),
                    max_blobs,
                )?;
            }
            state.closure_terms.push((c_path, cb));
            state.queue.push_back(cb);
        }
    }
    Ok(())
}

fn index_snapshot_terms_by_root(
    snap: &NamespaceSnapshot,
) -> BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>> {
    let mut paths_by_root: BTreeMap<&Blake3Hex32, Vec<(&str, &TermBinding)>> = BTreeMap::new();
    for (p, binding) in &snap.terms {
        paths_by_root
            .entry(&binding.dag_root)
            .or_default()
            .push((p.as_str(), binding));
    }
    paths_by_root
}

fn collect_term_closure_blobs<'a>(
    snap_digest: &Blake3Hex32,
    snap: &'a NamespaceSnapshot,
    root_path: &'a str,
    root_binding: &'a TermBinding,
) -> Result<
    (
        BTreeMap<Blake3Hex32, SyncBlobKind>,
        Vec<(&'a str, &'a TermBinding)>,
    ),
    String,
> {
    let paths_by_root = index_snapshot_terms_by_root(snap);
    let max_blobs = MAX_UCM_CLOSURE_BLOBS.saturating_add(1);
    let mut state = ClosureExpansionState {
        refs: BTreeMap::new(),
        visited_roots: BTreeSet::new(),
        queue: VecDeque::new(),
        closure_terms: vec![(root_path, root_binding)],
    };
    insert_sync_blob_ref(
        &mut state.refs,
        snap_digest.clone(),
        SyncBlobKind::Snapshot,
        max_blobs,
    )?;
    insert_sync_blob_ref(
        &mut state.refs,
        root_binding.dag_blob.clone(),
        SyncBlobKind::Nfd1(root_binding.dag_root.clone()),
        max_blobs,
    )?;
    if let Some(ref npkg) = root_binding.npkg_v3_blob {
        insert_sync_blob_ref(
            &mut state.refs,
            npkg.clone(),
            SyncBlobKind::NpkgV3(root_binding.spec_id.clone()),
            max_blobs,
        )?;
    }
    let _ = state.visited_roots.insert(root_binding.dag_root.clone());
    state.queue.push_back(root_binding);

    let mut steps = 0usize;
    while let Some(curr) = state.queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_UCM_TRAVERSAL_STEPS {
            return Err(format!(
                "{E_UCM_CAPACITY_EXCEEDED}: remote closure traversal exceeded \
                 {MAX_UCM_TRAVERSAL_STEPS} steps"
            ));
        }
        expand_callee_roots(&paths_by_root, curr, max_blobs, &mut state)?;
    }
    Ok((state.refs, state.closure_terms))
}

fn compute_remote_exec_attestation(
    branch: &UcmBranchName,
    snapshot_digest: &Blake3Hex32,
    term_path: &UcmPath,
    binding: &TermBinding,
    closure_blobs: &[Blake3Hex32],
) -> Blake3Hex32 {
    let mut hasher = blake3::Hasher::new();
    hasher.update(UCM_REMOTE_EXEC_ATTESTATION_DOMAIN);
    hasher.update(&(branch.as_str().len() as u64).to_le_bytes());
    hasher.update(branch.as_str().as_bytes());
    hasher.update(snapshot_digest.as_bytes());
    hasher.update(&(term_path.as_str().len() as u64).to_le_bytes());
    hasher.update(term_path.as_str().as_bytes());
    hasher.update(binding.dag_blob.as_bytes());
    hasher.update(binding.dag_root.as_bytes());
    match binding.npkg_v3_blob {
        Some(ref npkg) => {
            hasher.update(&[0x01u8]);
            hasher.update(npkg.as_bytes());
        }
        None => {
            hasher.update(&[0x00u8]);
        }
    }
    hasher.update(&(closure_blobs.len() as u64).to_le_bytes());
    for digest in closure_blobs {
        hasher.update(digest.as_bytes());
    }
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

// ---------------------------------------------------------------------------
// Framing & Peer Address Helpers
// ---------------------------------------------------------------------------

fn validate_peer_addr_for_ucm_profile(
    peer_addr: &EndpointAddr,
    profile: &TransportBindProfile,
) -> Result<(), String> {
    validate_peer_addr_for_profile(peer_addr, profile).map_err(|e| match profile {
        TransportBindProfile::LoopbackOnly => format!("{E_UCM_REMOTE_TAMPER}: {e}"),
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

async fn write_ucm_err(send: &mut iroh::endpoint::SendStream, msg: &str) -> Result<(), CoreError> {
    write_frame(send, UCM_RESP_STATUS_ERR, msg.as_bytes()).await
}

async fn read_ucm_request_header(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<(u8, usize), String> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| format!("read UCM request header failed: {e}"))?;
    let kind = header[0];
    let max_bytes = match kind {
        UCM_REQ_KIND_CONTROL => MAX_UCM_WIRE_REQ_BYTES,
        UCM_REQ_KIND_PUSH => MAX_UCM_WIRE_RESP_BYTES,
        other => {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unknown UCM request frame kind 0x{other:02x}"
            ));
        }
    };
    let len_u32 = u32::from_be_bytes([header[1], header[2], header[3], header[4]]);
    let len = usize::try_from(len_u32)
        .map_err(|_| format!("{E_UCM_WIRE_LIMIT_EXCEEDED}: request length overflows usize"))?;
    if len > max_bytes {
        return Err(format!(
            "{E_UCM_WIRE_LIMIT_EXCEEDED}: request frame {len} bytes exceeds cap {max_bytes}"
        ));
    }
    Ok((kind, len))
}

async fn read_ucm_request_body(
    recv: &mut iroh::endpoint::RecvStream,
    len: usize,
) -> Result<Vec<u8>, String> {
    let payload = read_exact_chunked(recv, len)
        .await
        .map_err(|e| e.to_string())?;
    ensure_stream_eof(recv).await.map_err(|e| e.to_string())?;
    Ok(payload)
}

// ---------------------------------------------------------------------------
// IrohUcmSyncServer
// ---------------------------------------------------------------------------

pub(crate) struct UcmSyncAccessPolicy {
    pub(crate) allowed_peers: LiveAllowedPeers,
    pub(crate) push_policy: UcmPushPolicy,
}

pub(crate) fn validate_authenticated_access_pair(
    allowed_peers: &BTreeSet<EndpointId>,
    push_policy: &UcmPushPolicy,
) -> Result<(), CoreError> {
    if allowed_peers.is_empty() {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind requires a non-empty allowed_peers \
             allowlist"
        )));
    }
    match push_policy {
        UcmPushPolicy::AllowLoopbackFastForward => Err(CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind forbids AllowLoopbackFastForward \
             push policy; use ReadOnly or AllowAuthorizedPeers"
        ))),
        UcmPushPolicy::AllowAuthorizedPeers(push_peers) => {
            if push_peers.is_empty() || !push_peers.is_subset(allowed_peers) {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: AuthenticatedBind requires \
                     AllowAuthorizedPeers push_peers to be non-empty and a subset of allowed_peers"
                )));
            }
            Ok(())
        }
        UcmPushPolicy::ReadOnly => Ok(()),
    }
}

pub(crate) fn access_allows_peer(
    lock: &Arc<RwLock<UcmSyncAccessPolicy>>,
    peer_id: &EndpointId,
) -> bool {
    match lock.read() {
        Ok(guard) => live_allows_peer(&guard.allowed_peers, peer_id),
        Err(_) => false,
    }
}

pub(crate) fn access_allowed_peer_count(lock: &Arc<RwLock<UcmSyncAccessPolicy>>) -> usize {
    match lock.read() {
        Ok(guard) => live_allowed_peer_count(&guard.allowed_peers),
        Err(_) => 0,
    }
}

pub(crate) fn access_push_policy_snapshot(
    lock: &Arc<RwLock<UcmSyncAccessPolicy>>,
) -> UcmPushPolicy {
    match lock.read() {
        Ok(guard) => guard.push_policy.clone(),
        Err(_) => UcmPushPolicy::ReadOnly,
    }
}

pub(crate) fn access_bind_profile_snapshot(
    initial: &TransportBindProfile,
    lock: &Arc<RwLock<UcmSyncAccessPolicy>>,
) -> TransportBindProfile {
    match lock.read() {
        Ok(guard) => live_bind_profile_snapshot(initial, &guard.allowed_peers),
        Err(_) => live_bind_profile_snapshot(initial, &None),
    }
}

fn verify_peer_push_still_authorized(
    access_policy: &Arc<RwLock<UcmSyncAccessPolicy>>,
    remote_id: &EndpointId,
    cancelled: &AtomicBool,
) -> Result<(), String> {
    if cancelled.load(Ordering::Acquire) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: UCM push cancelled after revocation or timeout"
        ));
    }
    let guard = access_policy
        .read()
        .map_err(|_| format!("{E_TRANSPORT_AUTH_REQUIRED}: access_policy lock poisoned"))?;
    if !live_allows_peer(&guard.allowed_peers, remote_id) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{remote_id}` revoked before \
             PushBranch commit"
        ));
    }
    if !guard.push_policy.authorizes_peer(remote_id) {
        return Err(format!(
            "{E_UCM_PUSH_UNAUTHORIZED}: remote peer `{remote_id}` push authorization revoked \
             before PushBranch commit"
        ));
    }
    Ok(())
}

/// Real Iroh QUIC server exposing a local UCM store over `NOBLE_UCM_SYNC_ALPN` with 4 KiB Bao
/// streaming verification, explicit [`UcmPushPolicy`], cryptographic fast-forward branch head
/// commits, and loopback-only default with opt-in [`TransportBindProfile::AuthenticatedBind`].
#[derive(Clone)]
pub struct IrohUcmSyncServer {
    endpoint: Endpoint,
    store_dir: Arc<PathBuf>,
    bind_profile: Arc<TransportBindProfile>,
    access_policy: Arc<RwLock<UcmSyncAccessPolicy>>,
    served_requests: Arc<AtomicU64>,
    rejected_unauthorized_peers: Arc<AtomicU64>,
    blobs_served: Arc<AtomicU64>,
    bytes_served: Arc<AtomicU64>,
}

impl IrohUcmSyncServer {
    /// Bind a real `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`)
    /// with default [`UcmPushPolicy::AllowLoopbackFastForward`].
    pub async fn bind_loopback(store_dir: PathBuf) -> Result<Self, CoreError> {
        Self::bind_loopback_with_policy(store_dir, UcmPushPolicy::AllowLoopbackFastForward).await
    }

    /// Bind a real `iroh::Endpoint` strictly on loopback (`127.0.0.1:0`, `presets::Minimal`)
    /// enforcing an explicit [`UcmPushPolicy`].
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

    /// Bind a real `iroh::Endpoint` under an explicit [`TransportBindProfile`]
    /// (`LoopbackOnly` or opt-in `AuthenticatedBind` requiring persisted key + allowlist).
    pub async fn bind_with_profile(
        store_dir: PathBuf,
        push_policy: UcmPushPolicy,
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
        let endpoint =
            bind_endpoint_with_profile(vec![NOBLE_UCM_SYNC_ALPN.to_vec()], secret_key, &profile)
                .await?;
        let allowed_peers = init_live_allowed_peers(&profile);
        let access_policy = Arc::new(RwLock::new(UcmSyncAccessPolicy {
            allowed_peers,
            push_policy,
        }));
        Ok(Self {
            endpoint,
            store_dir: Arc::new(resolved),
            bind_profile: Arc::new(profile),
            access_policy,
            served_requests: Arc::new(AtomicU64::new(0)),
            rejected_unauthorized_peers: Arc::new(AtomicU64::new(0)),
            blobs_served: Arc::new(AtomicU64::new(0)),
            bytes_served: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Return a live up-to-date [`TransportBindProfile`] snapshot reflecting rotated allowlists.
    #[must_use]
    pub fn bind_profile(&self) -> TransportBindProfile {
        access_bind_profile_snapshot(&self.bind_profile, &self.access_policy)
    }

    /// Atomically replace BOTH the active transport peer allowlist AND [`UcmPushPolicy`] on an
    /// `AuthenticatedBind` server for zero-downtime key rotation (including push-authorized keys).
    pub fn reload_access_policy(
        &self,
        next_allowed: BTreeSet<EndpointId>,
        next_push: UcmPushPolicy,
    ) -> Result<(), CoreError> {
        if matches!(*self.bind_profile, TransportBindProfile::LoopbackOnly) {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_access_policy requires AuthenticatedBind"
            )));
        }
        validate_authenticated_access_pair(&next_allowed, &next_push)?;
        let mut guard = self.access_policy.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: access_policy lock poisoned"
            ))
        })?;
        swap_live_allowed_peers(&guard.allowed_peers, next_allowed)?;
        guard.push_policy = next_push;
        Ok(())
    }

    /// Atomically replace the active peer allowlist on an `AuthenticatedBind` server for
    /// zero-downtime key rotation.
    ///
    /// Fails closed with `E_TRANSPORT_AUTH_REQUIRED` if the server is `LoopbackOnly`, if `next`
    /// is empty, or if `UcmPushPolicy::AllowAuthorizedPeers(push_peers)` is not a subset of `next`.
    pub fn reload_allowed_peers(&self, next: BTreeSet<EndpointId>) -> Result<(), CoreError> {
        if matches!(*self.bind_profile, TransportBindProfile::LoopbackOnly) {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires AuthenticatedBind"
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
        Ok(())
    }

    /// Return a live snapshot of operational health & metrics counters for this server.
    #[must_use]
    pub fn metrics_snapshot(&self) -> UcmSyncServerMetricsSnapshot {
        let push_policy = access_push_policy_snapshot(&self.access_policy);
        UcmSyncServerMetricsSnapshot {
            schema: UCM_HEALTH_SCHEMA.to_string(),
            service: "ucm-sync".to_string(),
            endpoint_id: self.endpoint.id().to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            push_policy: push_policy.label().to_string(),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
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
    pub fn push_policy(&self) -> UcmPushPolicy {
        access_push_policy_snapshot(&self.access_policy)
    }

    #[must_use]
    pub fn served_requests(&self) -> u64 {
        self.served_requests.load(Ordering::Acquire)
    }

    /// Spawn an unbounded background QUIC accept loop under strict connection, global stream,
    /// push concurrency, per-peer stream, idle timeout, and per-stream timeout bounds.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        self.spawn_accept_loop_bounded(None)
    }

    /// Spawn a background QUIC accept loop that exits cleanly after `max_requests` bi-stream
    /// requests have been reserved and handled (or runs indefinitely when `max_requests` is `None`).
    pub fn spawn_accept_loop_bounded(&self, max_requests: Option<usize>) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let ctx = Arc::new(UcmAcceptShared {
            endpoint_id: self.endpoint.id(),
            store_dir: Arc::clone(&self.store_dir),
            bind_profile: Arc::clone(&self.bind_profile),
            access_policy: Arc::clone(&self.access_policy),
            served_requests: Arc::clone(&self.served_requests),
            rejected_unauthorized_peers: Arc::clone(&self.rejected_unauthorized_peers),
            blobs_served: Arc::clone(&self.blobs_served),
            bytes_served: Arc::clone(&self.bytes_served),
            reserved_requests: Arc::new(AtomicUsize::new(0)),
            stream_sem: Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS)),
            push_sem: Arc::new(Semaphore::new(MAX_CONCURRENT_PUSH_STREAMS)),
            peer_conn_limiter: PerPeerStreamLimiter::new(
                MAX_CONCURRENT_CONNS_PER_PEER,
                MAX_UCM_TRACKED_STREAM_PEERS,
            ),
            peer_limiter: PerPeerStreamLimiter::new(
                MAX_STREAMS_PER_PEER,
                MAX_UCM_TRACKED_STREAM_PEERS,
            ),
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
                    serve_ucm_connection(incoming, ctx_conn, tx_conn, rx_conn).await;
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

pub(crate) struct UcmAcceptShared {
    pub(crate) endpoint_id: EndpointId,
    pub(crate) store_dir: Arc<PathBuf>,
    pub(crate) bind_profile: Arc<TransportBindProfile>,
    pub(crate) access_policy: Arc<RwLock<UcmSyncAccessPolicy>>,
    pub(crate) served_requests: Arc<AtomicU64>,
    pub(crate) rejected_unauthorized_peers: Arc<AtomicU64>,
    pub(crate) blobs_served: Arc<AtomicU64>,
    pub(crate) bytes_served: Arc<AtomicU64>,
    pub(crate) reserved_requests: Arc<AtomicUsize>,
    pub(crate) stream_sem: Arc<Semaphore>,
    pub(crate) push_sem: Arc<Semaphore>,
    pub(crate) peer_conn_limiter: PerPeerStreamLimiter,
    pub(crate) peer_limiter: PerPeerStreamLimiter,
    pub(crate) max_requests: Option<usize>,
}

impl UcmAcceptShared {
    fn metrics_snapshot(&self) -> UcmSyncServerMetricsSnapshot {
        let push_policy = access_push_policy_snapshot(&self.access_policy);
        UcmSyncServerMetricsSnapshot {
            schema: UCM_HEALTH_SCHEMA.to_string(),
            service: "ucm-sync".to_string(),
            endpoint_id: self.endpoint_id.to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            push_policy: push_policy.label().to_string(),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
            served_requests: self.served_requests.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
            blobs_served: self.blobs_served.load(Ordering::Acquire),
            bytes_served: self.bytes_served.load(Ordering::Acquire),
        }
    }
}

pub(crate) struct UcmStreamPermits {
    _stream_permit: OwnedSemaphorePermit,
    _peer_guard: PerPeerStreamGuard,
}

impl UcmStreamPermits {
    pub(crate) fn new(stream_permit: OwnedSemaphorePermit, peer_guard: PerPeerStreamGuard) -> Self {
        Self {
            _stream_permit: stream_permit,
            _peer_guard: peer_guard,
        }
    }
}

fn spawn_ucm_stream_task(
    stream_tasks: &mut JoinSet<()>,
    ctx: &Arc<UcmAcceptShared>,
    remote_id: EndpointId,
    mut send: iroh::endpoint::SendStream,
    mut recv: iroh::endpoint::RecvStream,
    permits: Arc<UcmStreamPermits>,
) {
    let cancelled = Arc::new(AtomicBool::new(false));
    let ctx_stream = Arc::clone(ctx);
    stream_tasks.spawn(async move {
        let timed = tokio::time::timeout(
            UCM_STREAM_TIMEOUT,
            handle_ucm_bi_stream(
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

enum UcmStreamPermitResult {
    Acquired(Arc<UcmStreamPermits>),
    Saturated,
    MaxRequestsReached,
}

fn acquire_ucm_stream_permits(
    ctx: &UcmAcceptShared,
    remote_id: EndpointId,
    shutdown_tx: &watch::Sender<bool>,
) -> UcmStreamPermitResult {
    let Ok(stream_permit) = Arc::clone(&ctx.stream_sem).try_acquire_owned() else {
        return UcmStreamPermitResult::Saturated;
    };
    let Some(peer_guard) = ctx.peer_limiter.try_acquire(remote_id) else {
        drop(stream_permit);
        return UcmStreamPermitResult::Saturated;
    };
    if !reserve_ucm_request(&ctx.reserved_requests, ctx.max_requests, shutdown_tx) {
        drop(peer_guard);
        drop(stream_permit);
        return UcmStreamPermitResult::MaxRequestsReached;
    }
    UcmStreamPermitResult::Acquired(Arc::new(UcmStreamPermits {
        _stream_permit: stream_permit,
        _peer_guard: peer_guard,
    }))
}

async fn serve_ucm_connection(
    incoming: iroh::endpoint::Incoming,
    ctx: Arc<UcmAcceptShared>,
    shutdown_tx: watch::Sender<bool>,
    mut shutdown_rx: watch::Receiver<bool>,
) {
    let Ok(Ok(conn)) = tokio::time::timeout(UCM_STREAM_TIMEOUT, incoming).await else {
        return;
    };
    let remote_id = conn.remote_id();
    if !access_allows_peer(&ctx.access_policy, &remote_id) {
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
        if accepted_streams >= MAX_STREAMS_PER_CONN {
            close_reason = Some((3u32, b"max streams per conn"));
            break;
        }
        let accepted = tokio::select! {
            changed = shutdown_rx.changed() => match changed {
                Ok(()) if *shutdown_rx.borrow() => break,
                Ok(()) => continue,
                Err(_) => break,
            },
            res = tokio::time::timeout(UCM_CONN_IDLE_TIMEOUT, conn.accept_bi()) => match res {
                Ok(Ok(pair)) => pair,
                Ok(Err(_)) => break,
                Err(_) => {
                    close_reason = Some((2u32, b"idle timeout"));
                    break;
                }
            },
        };
        if !access_allows_peer(&ctx.access_policy, &remote_id) {
            ctx.rejected_unauthorized_peers
                .fetch_add(1, Ordering::AcqRel);
            conn.close(4u32.into(), E_TRANSPORT_PEER_UNAUTHORIZED.as_bytes());
            drop(accepted);
            break;
        }
        accepted_streams = accepted_streams.saturating_add(1);
        while stream_tasks.try_join_next().is_some() {}
        match acquire_ucm_stream_permits(&ctx, remote_id, &shutdown_tx) {
            UcmStreamPermitResult::Acquired(permits) => {
                spawn_ucm_stream_task(
                    &mut stream_tasks,
                    &ctx,
                    remote_id,
                    accepted.0,
                    accepted.1,
                    permits,
                );
            }
            UcmStreamPermitResult::Saturated => continue,
            UcmStreamPermitResult::MaxRequestsReached => break,
        }
    }
    while stream_tasks.join_next().await.is_some() {}
    let shutting_down = *shutdown_rx.borrow();
    finish_bounded_connection(&conn, close_reason, shutting_down).await;
}

pub(crate) fn reserve_ucm_request(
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

fn acquire_push_permit_if_needed(
    ctx: &UcmAcceptShared,
    push_policy: &UcmPushPolicy,
    remote_id: EndpointId,
    kind: u8,
) -> Result<Option<OwnedSemaphorePermit>, String> {
    if kind != UCM_REQ_KIND_PUSH {
        return Ok(None);
    }
    if !push_policy.authorizes_peer(&remote_id) {
        return Err(format!(
            "{E_UCM_PUSH_UNAUTHORIZED}: peer `{remote_id}` is not authorized to push under \
             policy `{}`",
            push_policy.label()
        ));
    }
    let Ok(permit) = Arc::clone(&ctx.push_sem).try_acquire_owned() else {
        return Err(format!(
            "{E_UCM_WIRE_LIMIT_EXCEEDED}: concurrent PushBranch limit \
             ({MAX_CONCURRENT_PUSH_STREAMS}) reached"
        ));
    };
    Ok(Some(permit))
}

fn validate_request_kind_and_policy(
    req: &UcmWireRequest,
    kind: u8,
    policy: &UcmPushPolicy,
    remote_id: EndpointId,
) -> Result<(), String> {
    let kind_ok = match req {
        UcmWireRequest::GetHealth
        | UcmWireRequest::GetBranchHead { branch: _ }
        | UcmWireRequest::HaveBlobs { digests: _ }
        | UcmWireRequest::FetchBlobBao { digest_hex: _ } => kind == UCM_REQ_KIND_CONTROL,
        UcmWireRequest::PushBranch {
            branch: _,
            head_digest_hex: _,
            blobs: _,
        } => kind == UCM_REQ_KIND_PUSH,
    };
    if !kind_ok {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: request op disagrees with frame kind"
        ));
    }
    if matches!(
        req,
        UcmWireRequest::PushBranch {
            branch: _,
            head_digest_hex: _,
            blobs: _,
        }
    ) && !policy.authorizes_peer(&remote_id)
    {
        return Err(format!(
            "{E_UCM_PUSH_UNAUTHORIZED}: peer `{remote_id}` rejected by push policy `{}`",
            policy.label()
        ));
    }
    Ok(())
}

async fn write_ucm_response_bounded(
    send: &mut iroh::endpoint::SendStream,
    resp: &UcmWireResponse,
    served_blob_bytes: Option<u64>,
    blobs_served: &AtomicU64,
    bytes_served: &AtomicU64,
) -> Result<(), CoreError> {
    let resp_bytes = serde_json::to_vec(resp)
        .map_err(|e| CoreError::Transport(format!("encode UCM response failed: {e}")))?;
    if resp_bytes.len() > MAX_UCM_WIRE_RESP_BYTES {
        return write_ucm_err(
            send,
            &format!(
                "{E_UCM_WIRE_LIMIT_EXCEEDED}: response {} bytes exceeds {MAX_UCM_WIRE_RESP_BYTES}",
                resp_bytes.len()
            ),
        )
        .await;
    }
    write_frame(send, UCM_RESP_STATUS_OK, &resp_bytes).await?;
    if let Some(blob_len) = served_blob_bytes {
        blobs_served.fetch_add(1, Ordering::AcqRel);
        bytes_served.fetch_add(blob_len, Ordering::AcqRel);
    }
    Ok(())
}

async fn dispatch_ucm_request_async(
    ctx: &UcmAcceptShared,
    remote_id: EndpointId,
    req: UcmWireRequest,
    permits: Arc<UcmStreamPermits>,
    push_permit: Option<OwnedSemaphorePermit>,
    cancelled: Arc<AtomicBool>,
) -> Result<Result<(UcmWireResponse, Option<u64>), String>, CoreError> {
    if matches!(req, UcmWireRequest::GetHealth) {
        return Ok(Ok((UcmWireResponse::Health(ctx.metrics_snapshot()), None)));
    }
    let store_path = (*ctx.store_dir).clone();
    let access_policy = Arc::clone(&ctx.access_policy);
    tokio::task::spawn_blocking(move || {
        let _keep_permits = permits;
        let _keep_push_permit = push_permit;
        let auth = PushAuthContext {
            access_policy: &access_policy,
            remote_id,
            cancelled: &cancelled,
        };
        dispatch_ucm_request(&store_path, req, &auth)
    })
    .await
    .map_err(|e| CoreError::Transport(format!("UCM request worker join failed: {e}")))
}

async fn read_and_validate_ucm_stream_request(
    ctx: &UcmAcceptShared,
    push_policy: &UcmPushPolicy,
    remote_id: EndpointId,
    recv: &mut iroh::endpoint::RecvStream,
    cancelled: &AtomicBool,
) -> Result<(UcmWireRequest, Option<OwnedSemaphorePermit>), String> {
    check_cancelled(cancelled)?;
    let (kind, body_len) = read_ucm_request_header(recv).await?;
    check_cancelled(cancelled)?;
    let push_permit = acquire_push_permit_if_needed(ctx, push_policy, remote_id, kind)?;
    let req_buf = read_ucm_request_body(recv, body_len).await?;
    check_cancelled(cancelled)?;
    reject_duplicate_json_keys(&req_buf).map_err(|e| e.to_string())?;
    let req: UcmWireRequest =
        serde_json::from_slice(&req_buf).map_err(|e| format!("bad UCM request JSON: {e}"))?;
    drop(req_buf);
    validate_request_kind_and_policy(&req, kind, push_policy, remote_id)?;
    Ok((req, push_permit))
}

pub(crate) async fn handle_ucm_bi_stream(
    ctx: Arc<UcmAcceptShared>,
    remote_id: EndpointId,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
    permits: Arc<UcmStreamPermits>,
    cancelled: Arc<AtomicBool>,
) -> Result<(), CoreError> {
    if cancelled.load(Ordering::Acquire) || !access_allows_peer(&ctx.access_policy, &remote_id) {
        ctx.rejected_unauthorized_peers
            .fetch_add(1, Ordering::AcqRel);
        return write_ucm_err(
            send,
            &format!(
                "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{remote_id}` is not in allowed_peers"
            ),
        )
        .await;
    }
    let push_policy = access_push_policy_snapshot(&ctx.access_policy);
    ctx.served_requests.fetch_add(1, Ordering::AcqRel);
    let (req, push_permit) =
        match read_and_validate_ucm_stream_request(&ctx, &push_policy, remote_id, recv, &cancelled)
            .await
        {
            Ok(pair) => pair,
            Err(msg) => return write_ucm_err(send, &msg).await,
        };
    if cancelled.load(Ordering::Acquire) || !access_allows_peer(&ctx.access_policy, &remote_id) {
        ctx.rejected_unauthorized_peers
            .fetch_add(1, Ordering::AcqRel);
        return write_ucm_err(
            send,
            &format!(
                "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{remote_id}` revoked during request"
            ),
        )
        .await;
    }
    let (resp, served_blob_bytes) =
        match dispatch_ucm_request_async(&ctx, remote_id, req, permits, push_permit, cancelled)
            .await?
        {
            Ok(pair) => pair,
            Err(msg) => return write_ucm_err(send, &msg).await,
        };
    write_ucm_response_bounded(
        send,
        &resp,
        served_blob_bytes,
        &ctx.blobs_served,
        &ctx.bytes_served,
    )
    .await
}

struct PushAuthContext<'a> {
    access_policy: &'a Arc<RwLock<UcmSyncAccessPolicy>>,
    remote_id: EndpointId,
    cancelled: &'a AtomicBool,
}

impl PushAuthContext<'_> {
    fn verify_still_authorized(&self) -> Result<(), String> {
        verify_peer_push_still_authorized(self.access_policy, &self.remote_id, self.cancelled)
    }
}

fn dispatch_ucm_request(
    store_dir: &Path,
    req: UcmWireRequest,
    auth: &PushAuthContext<'_>,
) -> Result<(UcmWireResponse, Option<u64>), String> {
    check_cancelled(auth.cancelled)?;
    match req {
        UcmWireRequest::GetHealth => Err("GetHealth handled inline".to_string()),
        UcmWireRequest::GetBranchHead { branch } => {
            handle_get_branch_head(store_dir, &branch).map(|r| (r, None))
        }
        UcmWireRequest::HaveBlobs { digests } => {
            handle_have_blobs(store_dir, &digests, auth.cancelled).map(|r| (r, None))
        }
        UcmWireRequest::FetchBlobBao { digest_hex } => {
            handle_fetch_blob_bao(store_dir, &digest_hex)
        }
        UcmWireRequest::PushBranch {
            branch,
            head_digest_hex,
            blobs,
        } => {
            handle_push_branch(store_dir, &branch, &head_digest_hex, blobs, auth).map(|r| (r, None))
        }
    }
}

fn handle_get_branch_head(store_dir: &Path, branch_raw: &str) -> Result<UcmWireResponse, String> {
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let head_opt = read_ucm_branch_head(store_dir, &branch).map_err(|e| e.to_string())?;
    let Some(head) = head_opt else {
        return Ok(UcmWireResponse::BranchHead {
            head_digest_hex: None,
            generation: None,
        });
    };
    let Some(store) = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?
    else {
        return Err(format!(
            "{E_UCM_SNAPSHOT_NOT_FOUND}: branch `{}` head `{}` exists without blob store",
            branch.as_str(),
            head.to_hex()
        ));
    };
    let snap = get_snapshot(&store, &head).map_err(|e| e.to_string())?;
    Ok(UcmWireResponse::BranchHead {
        head_digest_hex: Some(head.to_hex()),
        generation: Some(snap.generation),
    })
}

fn handle_have_blobs(
    store_dir: &Path,
    digests: &[String],
    cancelled: &AtomicBool,
) -> Result<UcmWireResponse, String> {
    if digests.len() > MAX_UCM_SYNC_BLOBS {
        return Err(format!(
            "{E_UCM_WIRE_LIMIT_EXCEEDED}: HaveBlobs query count {} exceeds {MAX_UCM_SYNC_BLOBS}",
            digests.len()
        ));
    }
    let existing = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?;
    let mut seen: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut missing: Vec<String> = Vec::new();
    for hex in digests {
        check_cancelled(cancelled)?;
        let digest = Blake3Hex32::parse_hex(hex).map_err(|e| e.to_string())?;
        if !seen.insert(digest.clone()) {
            continue;
        }
        let has_it = match existing.as_ref() {
            Some(store) => store
                .blobs()
                .contains_blob(&BundleHash::from_digest(digest.clone()))
                .map_err(|e| e.to_string())?,
            None => false,
        };
        if !has_it {
            missing.push(digest.to_hex());
        }
    }
    Ok(UcmWireResponse::HaveBlobsResp { missing })
}

fn handle_fetch_blob_bao(
    store_dir: &Path,
    digest_hex: &str,
) -> Result<(UcmWireResponse, Option<u64>), String> {
    let digest = Blake3Hex32::parse_hex(digest_hex).map_err(|e| e.to_string())?;
    let Some(store) = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?
    else {
        return Ok((UcmWireResponse::NotFound, None));
    };
    let Some(raw) = store.get_blob(&digest).map_err(|e| e.to_string())? else {
        return Ok((UcmWireResponse::NotFound, None));
    };
    let raw_len_u64 = u64::try_from(raw.len())
        .map_err(|_| format!("{E_UCM_WIRE_LIMIT_EXCEEDED}: blob length overflows u64"))?;
    let bao_stream = encode_bao_stream(&raw).map_err(|e| e.to_string())?;
    let bao_json =
        serde_json::to_string(&bao_stream).map_err(|e| format!("encode Bao stream JSON: {e}"))?;
    Ok((UcmWireResponse::BlobBao { bao_json }, Some(raw_len_u64)))
}

fn extract_and_decode_push_head(
    store_dir: &Path,
    head_digest: &Blake3Hex32,
    blobs: &mut Vec<UcmWireBaoBlob>,
    incoming: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    total_bytes: &mut usize,
    cancelled: &AtomicBool,
) -> Result<NamespaceSnapshot, String> {
    check_cancelled(cancelled)?;
    let mut head_idx: Option<usize> = None;
    for (idx, item) in blobs.iter().enumerate() {
        let parsed = Blake3Hex32::parse_hex(&item.digest_hex).map_err(|e| e.to_string())?;
        if &parsed == head_digest {
            if head_idx.is_some() {
                return Err(format!(
                    "{E_UCM_REMOTE_TAMPER}: duplicate head blob `{}` in PushBranch batch",
                    head_digest.to_hex()
                ));
            }
            head_idx = Some(idx);
        }
    }

    if let Some(idx) = head_idx {
        let UcmWireBaoBlob {
            digest_hex: _,
            bao_json,
        } = blobs.swap_remove(idx);
        let head_bytes =
            verify_bao_json_for_digest(&bao_json, head_digest).map_err(|e| e.to_string())?;
        *total_bytes = total_bytes
            .checked_add(head_bytes.len())
            .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
            .ok_or_else(|| {
                format!(
                    "{E_UCM_WIRE_LIMIT_EXCEEDED}: PushBranch decoded bytes exceed \
                     {MAX_UCM_SYNC_TOTAL_BYTES}"
                )
            })?;
        validate_sync_blob_in_memory(head_digest, &SyncBlobKind::Snapshot, &head_bytes)?;
        let snap = NamespaceSnapshot::decode_wire(&head_bytes).map_err(|e| e.to_string())?;
        let _ = incoming.insert(head_digest.clone(), head_bytes);
        return Ok(snap);
    }

    let existing_ro = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?;
    let Some(store) = existing_ro else {
        return Err(format!(
            "{E_UCM_CLOSURE_BLOB_MISSING}: pushed head snapshot `{}` missing",
            head_digest.to_hex()
        ));
    };
    let Some(head_bytes) = store.get_blob(head_digest).map_err(|e| e.to_string())? else {
        return Err(format!(
            "{E_UCM_CLOSURE_BLOB_MISSING}: pushed head snapshot `{}` missing",
            head_digest.to_hex()
        ));
    };
    validate_sync_blob_in_memory(head_digest, &SyncBlobKind::Snapshot, &head_bytes)?;
    NamespaceSnapshot::decode_wire(&head_bytes).map_err(|e| e.to_string())
}

fn decode_incoming_push_blobs(
    blobs: Vec<UcmWireBaoBlob>,
    incoming: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    total_bytes: &mut usize,
    cancelled: &AtomicBool,
) -> Result<(), String> {
    for item in blobs {
        check_cancelled(cancelled)?;
        let UcmWireBaoBlob {
            digest_hex,
            bao_json,
        } = item;
        let digest = Blake3Hex32::parse_hex(&digest_hex).map_err(|e| e.to_string())?;
        if incoming.contains_key(&digest) {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: duplicate blob `{}` in PushBranch batch",
                digest.to_hex()
            ));
        }
        let verified = verify_bao_json_for_digest(&bao_json, &digest).map_err(|e| e.to_string())?;
        *total_bytes = total_bytes
            .checked_add(verified.len())
            .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
            .ok_or_else(|| {
                format!(
                    "{E_UCM_WIRE_LIMIT_EXCEEDED}: PushBranch decoded bytes exceed \
                     {MAX_UCM_SYNC_TOTAL_BYTES}"
                )
            })?;
        let _ = incoming.insert(digest, verified);
    }
    Ok(())
}

fn stage_verified_push_writes(
    existing_ro: Option<&LocalOfflineStore>,
    incoming_map: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    ref_blobs: &BTreeMap<Blake3Hex32, SyncBlobKind>,
    cancelled: &AtomicBool,
) -> Result<(Vec<(Blake3Hex32, Vec<u8>)>, usize), String> {
    for incoming_digest in incoming_map.keys() {
        if !ref_blobs.contains_key(incoming_digest) {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unsolicited unreferenced blob `{}` in PushBranch batch",
                incoming_digest.to_hex()
            ));
        }
    }
    let mut pending_writes: Vec<(Blake3Hex32, Vec<u8>)> = Vec::new();
    let mut already_present_blobs = 0usize;
    for (digest, kind) in ref_blobs {
        check_cancelled(cancelled)?;
        let on_disk = match existing_ro {
            Some(store) => store.get_blob(digest).map_err(|e| e.to_string())?,
            None => None,
        };
        if let Some(raw) = on_disk {
            validate_sync_blob_in_memory(digest, kind, &raw)?;
            let _ = incoming_map.remove(digest);
            already_present_blobs = already_present_blobs.saturating_add(1);
        } else {
            let Some(raw) = incoming_map.remove(digest) else {
                return Err(format!(
                    "{E_UCM_CLOSURE_BLOB_MISSING}: referenced closure blob `{}` missing",
                    digest.to_hex()
                ));
            };
            validate_sync_blob_in_memory(digest, kind, &raw)?;
            pending_writes.push((digest.clone(), raw));
        }
    }
    Ok((pending_writes, already_present_blobs))
}

fn precheck_push_head_monotonicity(
    store_dir: &Path,
    branch: &UcmBranchName,
    head_digest: &Blake3Hex32,
    incoming_generation: u64,
) -> Result<(), String> {
    check_snapshot_generation_valid(branch, head_digest, incoming_generation)?;
    if let Some(pre_head) = read_ucm_branch_head(store_dir, branch).map_err(|e| e.to_string())? {
        let Some(pre_store) =
            open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?
        else {
            return Err(format!(
                "{E_UCM_SNAPSHOT_NOT_FOUND}: branch `{}` head `{}` exists without store",
                branch.as_str(),
                pre_head.to_hex()
            ));
        };
        let pre_snap = get_snapshot(&pre_store, &pre_head).map_err(|e| e.to_string())?;
        check_monotonic_generation(
            branch,
            &pre_head,
            pre_snap.generation,
            head_digest,
            incoming_generation,
        )?;
    }
    Ok(())
}

fn collect_push_ancestors_under_lock(
    branch: &UcmBranchName,
    head_digest: &Blake3Hex32,
    incoming_snap: &NamespaceSnapshot,
    current_head: &Blake3Hex32,
    cur_store: Option<&LocalOfflineStore>,
    incoming_map: &BTreeMap<Blake3Hex32, Vec<u8>>,
    cancelled: &AtomicBool,
) -> Result<Vec<Blake3Hex32>, String> {
    let Some(store_ref) = cur_store else {
        return Err(format!(
            "{E_UCM_SNAPSHOT_NOT_FOUND}: branch `{}` head `{}` exists without store",
            branch.as_str(),
            current_head.to_hex()
        ));
    };
    let cur_snap = get_snapshot(store_ref, current_head).map_err(|e| e.to_string())?;
    let target = AncestryTarget {
        branch,
        incoming_head: head_digest,
        incoming_snap,
        target_ancestor: current_head,
        target_generation: cur_snap.generation,
    };
    verify_fast_forward_ancestry_sync(
        &target,
        |d| match incoming_map.get(d) {
            Some(raw) => Ok(Some(raw.clone())),
            None => store_ref.get_blob(d).map_err(|e| e.to_string()),
        },
        Some(cancelled),
    )
}

fn validate_staged_push_callees(
    incoming_snap: &NamespaceSnapshot,
    pending_writes: &[(Blake3Hex32, Vec<u8>)],
    cur_store: Option<&LocalOfflineStore>,
    cancelled: &AtomicBool,
) -> Result<(), String> {
    let pending_index: BTreeMap<&Blake3Hex32, &[u8]> = pending_writes
        .iter()
        .map(|(d, raw)| (d, raw.as_slice()))
        .collect();
    let all_terms: Vec<(&str, &TermBinding)> = incoming_snap
        .terms
        .iter()
        .map(|(p, b)| (p.as_str(), b))
        .collect();
    validate_terms_callee_consistency(
        incoming_snap,
        &all_terms,
        |d| {
            if pending_index.contains_key(d) {
                return Ok(true);
            }
            match cur_store {
                Some(s) => s
                    .blobs()
                    .contains_blob(&BundleHash::from_digest(d.clone()))
                    .map_err(|e| e.to_string()),
                None => Ok(false),
            }
        },
        |d| {
            if let Some(&raw) = pending_index.get(d) {
                return Ok(Some(Cow::Borrowed(raw)));
            }
            match cur_store {
                Some(s) => Ok(s.get_blob(d).map_err(|e| e.to_string())?.map(Cow::Owned)),
                None => Ok(None),
            }
        },
        Some(cancelled),
    )
}

fn verify_and_commit_push_under_lock(
    store_dir: &Path,
    branch: &UcmBranchName,
    head_digest: &Blake3Hex32,
    incoming_snap: &NamespaceSnapshot,
    incoming_map: &mut BTreeMap<Blake3Hex32, Vec<u8>>,
    ref_blobs: &mut BTreeMap<Blake3Hex32, SyncBlobKind>,
    auth: &PushAuthContext<'_>,
) -> Result<(usize, usize), String> {
    auth.verify_still_authorized()?;
    let lock = UcmBranchHeadLock::acquire(store_dir, branch).map_err(|e| e.to_string())?;
    auth.verify_still_authorized()?;
    check_snapshot_generation_valid(branch, head_digest, incoming_snap.generation)?;

    let cur_store = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?;
    let current_head_opt = read_ucm_branch_head(store_dir, branch).map_err(|e| e.to_string())?;
    if let Some(ref current_head) = current_head_opt {
        let intermediates = collect_push_ancestors_under_lock(
            branch,
            head_digest,
            incoming_snap,
            current_head,
            cur_store.as_ref(),
            incoming_map,
            auth.cancelled,
        )?;
        for anc in intermediates {
            insert_sync_blob_ref(ref_blobs, anc, SyncBlobKind::Snapshot, MAX_UCM_SYNC_BLOBS)?;
        }
    }

    let (pending_writes, already_present_blobs) =
        stage_verified_push_writes(cur_store.as_ref(), incoming_map, ref_blobs, auth.cancelled)?;
    validate_staged_push_callees(
        incoming_snap,
        &pending_writes,
        cur_store.as_ref(),
        auth.cancelled,
    )?;

    persist_staged_push_writes(
        store_dir,
        branch,
        &lock,
        head_digest,
        current_head_opt.as_ref(),
        &pending_writes,
        auth,
    )
    .map(|persisted| (persisted, already_present_blobs))
}

fn persist_staged_push_writes(
    store_dir: &Path,
    branch: &UcmBranchName,
    lock: &UcmBranchHeadLock,
    head_digest: &Blake3Hex32,
    current_head_opt: Option<&Blake3Hex32>,
    pending_writes: &[(Blake3Hex32, Vec<u8>)],
    auth: &PushAuthContext<'_>,
) -> Result<usize, String> {
    auth.verify_still_authorized()?;
    let mut blobs_persisted = 0usize;
    if !pending_writes.is_empty() || current_head_opt.is_none() {
        let mut store =
            LocalOfflineStore::open(store_dir.to_path_buf()).map_err(|e| e.to_string())?;
        for (digest, raw) in pending_writes {
            auth.verify_still_authorized()?;
            store
                .put_blob_verified(digest, raw)
                .map_err(|e| e.to_string())?;
            blobs_persisted = blobs_persisted.saturating_add(1);
        }
    }
    if current_head_opt != Some(head_digest) {
        auth.verify_still_authorized()?;
        write_ucm_branch_head_locked(store_dir, branch, lock, head_digest)
            .map_err(|e| e.to_string())?;
    }
    Ok(blobs_persisted)
}

fn handle_push_branch(
    store_dir: &Path,
    branch_raw: &str,
    head_digest_hex: &str,
    mut blobs: Vec<UcmWireBaoBlob>,
    auth: &PushAuthContext<'_>,
) -> Result<UcmWireResponse, String> {
    auth.verify_still_authorized()?;
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let head_digest = Blake3Hex32::parse_hex(head_digest_hex).map_err(|e| e.to_string())?;
    if blobs.len() > MAX_UCM_SYNC_BLOBS {
        return Err(format!(
            "{E_UCM_WIRE_LIMIT_EXCEEDED}: PushBranch batch count {} exceeds {MAX_UCM_SYNC_BLOBS}",
            blobs.len()
        ));
    }

    let mut incoming_map: BTreeMap<Blake3Hex32, Vec<u8>> = BTreeMap::new();
    let mut total_bytes = 0usize;
    let incoming_snap = extract_and_decode_push_head(
        store_dir,
        &head_digest,
        &mut blobs,
        &mut incoming_map,
        &mut total_bytes,
        auth.cancelled,
    )?;
    precheck_push_head_monotonicity(store_dir, &branch, &head_digest, incoming_snap.generation)?;

    decode_incoming_push_blobs(blobs, &mut incoming_map, &mut total_bytes, auth.cancelled)?;
    let mut ref_blobs = collect_snapshot_sync_blobs(&head_digest, &incoming_snap)?;
    let (blobs_persisted, already_present_blobs) = verify_and_commit_push_under_lock(
        store_dir,
        &branch,
        &head_digest,
        &incoming_snap,
        &mut incoming_map,
        &mut ref_blobs,
        auth,
    )?;

    Ok(UcmWireResponse::PushBranchAck {
        branch: branch.as_str().to_string(),
        head_digest_hex: head_digest.to_hex(),
        generation: incoming_snap.generation,
        blobs_persisted,
        already_present_blobs,
    })
}

fn validate_ucm_health_snapshot(
    snap: &UcmSyncServerMetricsSnapshot,
    expected_peer_id: &EndpointId,
) -> Result<(), String> {
    if snap.schema != UCM_HEALTH_SCHEMA {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: GetHealth schema `{}` != `{UCM_HEALTH_SCHEMA}`",
            snap.schema
        ));
    }
    if snap.service != "ucm-sync" {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: GetHealth service `{}` != `ucm-sync`",
            snap.service
        ));
    }
    if snap.endpoint_id != expected_peer_id.to_string() {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: GetHealth endpoint_id `{}` disagrees with dialed peer `{expected_peer_id}`",
            snap.endpoint_id
        ));
    }
    if !TransportBindProfile::is_valid_label(&snap.bind_mode) {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: GetHealth unknown bind_mode `{}`",
            snap.bind_mode
        ));
    }
    if !matches!(
        snap.push_policy.as_str(),
        "read_only" | "allow_loopback_fast_forward" | "allow_authorized_peers"
    ) {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: GetHealth unknown push_policy `{}`",
            snap.push_policy
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// IrohUcmSyncClient
// ---------------------------------------------------------------------------

struct IrohUcmSyncClient {
    endpoint: Endpoint,
    peer_addr: EndpointAddr,
    rpc_timeout: Duration,
    wire_fetches: AtomicUsize,
    cached_conn: AsyncMutex<Option<(Arc<ManagedQuicConn>, usize)>>,
}

impl IrohUcmSyncClient {
    async fn bind_with_profile(
        peer_addr: EndpointAddr,
        secret_key: Option<SecretKey>,
        profile: &TransportBindProfile,
    ) -> Result<Self, String> {
        validate_peer_addr_for_ucm_profile(&peer_addr, profile)?;
        let endpoint = bind_endpoint_with_profile(Vec::new(), secret_key, profile)
            .await
            .map_err(|e| e.to_string())?;
        Ok(Self {
            endpoint,
            peer_addr,
            rpc_timeout: UCM_STREAM_TIMEOUT,
            wire_fetches: AtomicUsize::new(0),
            cached_conn: AsyncMutex::new(None),
        })
    }

    fn wire_fetches(&self) -> usize {
        self.wire_fetches.load(Ordering::Acquire)
    }

    async fn close(self) {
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
            NOBLE_UCM_SYNC_ALPN,
            MAX_STREAMS_PER_CONN,
            "UCM",
            active_conn,
        )
        .await
    }

    async fn rpc_ucm(
        &self,
        req_kind: u8,
        req: &UcmWireRequest,
        max_req_bytes: usize,
        max_resp_bytes: usize,
    ) -> Result<UcmWireResponse, String> {
        let req_bytes =
            serde_json::to_vec(req).map_err(|e| format!("encode UCM request failed: {e}"))?;
        if req_bytes.len() > max_req_bytes {
            return Err(format!(
                "{E_UCM_WIRE_LIMIT_EXCEEDED}: outbound request {} bytes exceeds {max_req_bytes}",
                req_bytes.len()
            ));
        }
        let mut active_conn: Option<Arc<ManagedQuicConn>> = None;
        let rpc_fut = async {
            let (managed, mut send, mut recv) = self.open_bi_stream(&mut active_conn).await?;
            if let Err(err) = write_frame(&mut send, req_kind, &req_bytes).await {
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
            if status != UCM_RESP_STATUS_OK {
                let msg = String::from_utf8_lossy(&payload).into_owned();
                return Err(format!("remote peer rejected UCM RPC: {msg}"));
            }
            reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
            serde_json::from_slice(&payload)
                .map_err(|e| format!("malformed UCM response JSON: {e}"))
        };
        match tokio::time::timeout(self.rpc_timeout, rpc_fut).await {
            Ok(res) => res,
            Err(_) => {
                if let Some(managed) = active_conn {
                    self.evict_cached_conn(&managed).await;
                }
                Err("UCM QUIC RPC timed out".to_string())
            }
        }
    }

    async fn get_health(&self) -> Result<UcmSyncServerMetricsSnapshot, String> {
        let resp = self
            .rpc_ucm(
                UCM_REQ_KIND_CONTROL,
                &UcmWireRequest::GetHealth,
                MAX_UCM_WIRE_REQ_BYTES,
                MAX_UCM_WIRE_REQ_BYTES,
            )
            .await?;
        match resp {
            UcmWireResponse::Health(snap) => {
                validate_ucm_health_snapshot(&snap, &self.peer_addr.id)?;
                Ok(snap)
            }
            UcmWireResponse::BranchHead {
                head_digest_hex: _,
                generation: _,
            }
            | UcmWireResponse::HaveBlobsResp { missing: _ }
            | UcmWireResponse::BlobBao { bao_json: _ }
            | UcmWireResponse::NotFound
            | UcmWireResponse::PushBranchAck {
                branch: _,
                head_digest_hex: _,
                generation: _,
                blobs_persisted: _,
                already_present_blobs: _,
            } => Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unexpected response variant to GetHealth"
            )),
        }
    }

    async fn get_branch_head(
        &self,
        branch: &UcmBranchName,
    ) -> Result<(Option<Blake3Hex32>, Option<u64>), String> {
        let req = UcmWireRequest::GetBranchHead {
            branch: branch.as_str().to_string(),
        };
        let resp = self
            .rpc_ucm(
                UCM_REQ_KIND_CONTROL,
                &req,
                MAX_UCM_WIRE_REQ_BYTES,
                MAX_UCM_WIRE_REQ_BYTES,
            )
            .await?;
        match resp {
            UcmWireResponse::BranchHead {
                head_digest_hex,
                generation,
            } => {
                let head = match head_digest_hex {
                    Some(hex) => Some(Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?),
                    None => None,
                };
                if head.is_some() != generation.is_some() {
                    return Err(format!(
                        "{E_UCM_REMOTE_TAMPER}: BranchHead response has inconsistent \
                         head/generation presence"
                    ));
                }
                Ok((head, generation))
            }
            UcmWireResponse::Health(_)
            | UcmWireResponse::HaveBlobsResp { missing: _ }
            | UcmWireResponse::BlobBao { bao_json: _ }
            | UcmWireResponse::NotFound
            | UcmWireResponse::PushBranchAck {
                branch: _,
                head_digest_hex: _,
                generation: _,
                blobs_persisted: _,
                already_present_blobs: _,
            } => Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unexpected response variant to GetBranchHead"
            )),
        }
    }

    async fn have_blobs_chunk(&self, chunk: &[Blake3Hex32]) -> Result<Vec<Blake3Hex32>, String> {
        let hex_list: Vec<String> = chunk.iter().map(Blake3Hex32::to_hex).collect();
        let req = UcmWireRequest::HaveBlobs { digests: hex_list };
        let resp = self
            .rpc_ucm(
                UCM_REQ_KIND_CONTROL,
                &req,
                MAX_UCM_WIRE_REQ_BYTES,
                MAX_UCM_WIRE_RESP_BYTES,
            )
            .await?;
        match resp {
            UcmWireResponse::HaveBlobsResp { missing } => {
                if missing.len() > chunk.len() {
                    return Err(format!(
                        "{E_UCM_REMOTE_TAMPER}: HaveBlobsResp returned {} missing > {} queried",
                        missing.len(),
                        chunk.len()
                    ));
                }
                let allowed: BTreeSet<&Blake3Hex32> = chunk.iter().collect();
                let mut seen: BTreeSet<Blake3Hex32> = BTreeSet::new();
                let mut parsed_missing: Vec<Blake3Hex32> = Vec::with_capacity(missing.len());
                for hex in missing {
                    let d = Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?;
                    if !allowed.contains(&d) {
                        return Err(format!(
                            "{E_UCM_REMOTE_TAMPER}: HaveBlobsResp returned unqueried digest `{}`",
                            d.to_hex()
                        ));
                    }
                    if !seen.insert(d.clone()) {
                        return Err(format!(
                            "{E_UCM_REMOTE_TAMPER}: HaveBlobsResp returned duplicate digest `{}`",
                            d.to_hex()
                        ));
                    }
                    parsed_missing.push(d);
                }
                Ok(parsed_missing)
            }
            UcmWireResponse::Health(_)
            | UcmWireResponse::BranchHead {
                head_digest_hex: _,
                generation: _,
            }
            | UcmWireResponse::BlobBao { bao_json: _ }
            | UcmWireResponse::NotFound
            | UcmWireResponse::PushBranchAck {
                branch: _,
                head_digest_hex: _,
                generation: _,
                blobs_persisted: _,
                already_present_blobs: _,
            } => Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unexpected response variant to HaveBlobs"
            )),
        }
    }

    async fn have_blobs(&self, digests: &[Blake3Hex32]) -> Result<Vec<Blake3Hex32>, String> {
        if digests.len() > MAX_UCM_SYNC_BLOBS {
            return Err(format!(
                "{E_UCM_WIRE_LIMIT_EXCEEDED}: HaveBlobs digest count {} exceeds \
                 {MAX_UCM_SYNC_BLOBS}",
                digests.len()
            ));
        }
        let mut all_missing: Vec<Blake3Hex32> = Vec::new();
        let mut seen: BTreeSet<Blake3Hex32> = BTreeSet::new();
        for chunk in digests.chunks(HAVE_BLOBS_CHUNK_SIZE) {
            let chunk_missing = self.have_blobs_chunk(chunk).await?;
            for d in chunk_missing {
                if seen.insert(d.clone()) {
                    all_missing.push(d);
                }
            }
        }
        Ok(all_missing)
    }

    async fn fetch_blob_bao_verified(&self, digest: &Blake3Hex32) -> Result<Vec<u8>, String> {
        self.wire_fetches.fetch_add(1, Ordering::AcqRel);
        let req = UcmWireRequest::FetchBlobBao {
            digest_hex: digest.to_hex(),
        };
        let resp = self
            .rpc_ucm(
                UCM_REQ_KIND_CONTROL,
                &req,
                MAX_UCM_WIRE_REQ_BYTES,
                MAX_UCM_WIRE_RESP_BYTES,
            )
            .await?;
        match resp {
            UcmWireResponse::BlobBao { bao_json } => {
                verify_bao_json_for_digest(&bao_json, digest).map_err(|e| e.to_string())
            }
            UcmWireResponse::NotFound => Err(format!(
                "{E_UCM_CLOSURE_BLOB_MISSING}: remote peer does not have blob `{}`",
                digest.to_hex()
            )),
            UcmWireResponse::Health(_)
            | UcmWireResponse::BranchHead {
                head_digest_hex: _,
                generation: _,
            }
            | UcmWireResponse::HaveBlobsResp { missing: _ }
            | UcmWireResponse::PushBranchAck {
                branch: _,
                head_digest_hex: _,
                generation: _,
                blobs_persisted: _,
                already_present_blobs: _,
            } => Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unexpected response variant to FetchBlobBao"
            )),
        }
    }

    async fn push_branch(
        &self,
        branch: &UcmBranchName,
        head_digest: &Blake3Hex32,
        blobs: Vec<UcmWireBaoBlob>,
    ) -> Result<(u64, usize, usize), String> {
        let req = UcmWireRequest::PushBranch {
            branch: branch.as_str().to_string(),
            head_digest_hex: head_digest.to_hex(),
            blobs,
        };
        let resp = self
            .rpc_ucm(
                UCM_REQ_KIND_PUSH,
                &req,
                MAX_UCM_WIRE_RESP_BYTES,
                MAX_UCM_WIRE_REQ_BYTES,
            )
            .await?;
        match resp {
            UcmWireResponse::PushBranchAck {
                branch: ack_branch,
                head_digest_hex,
                generation,
                blobs_persisted,
                already_present_blobs,
            } => {
                if ack_branch != branch.as_str() || head_digest_hex != head_digest.to_hex() {
                    return Err(format!(
                        "{E_UCM_REMOTE_TAMPER}: PushBranchAck mismatch \
                         (expected branch={} head={}, got branch={ack_branch} \
                         head={head_digest_hex})",
                        branch.as_str(),
                        head_digest.to_hex()
                    ));
                }
                Ok((generation, blobs_persisted, already_present_blobs))
            }
            UcmWireResponse::Health(_)
            | UcmWireResponse::BranchHead {
                head_digest_hex: _,
                generation: _,
            }
            | UcmWireResponse::HaveBlobsResp { missing: _ }
            | UcmWireResponse::BlobBao { bao_json: _ }
            | UcmWireResponse::NotFound => Err(format!(
                "{E_UCM_REMOTE_TAMPER}: unexpected response variant to PushBranch"
            )),
        }
    }
}

// ---------------------------------------------------------------------------
// Blocking Local-Disk Helpers (Never Run Directly on Async Worker Threads)
// ---------------------------------------------------------------------------

async fn run_blocking<T, F>(f: F) -> Result<T, String>
where
    T: Send + 'static,
    F: FnOnce() -> Result<T, String> + Send + 'static,
{
    tokio::task::spawn_blocking(f)
        .await
        .map_err(|e| format!("UCM blocking disk task join failed: {e}"))?
}

async fn read_local_blob_async(
    store_dir: &Path,
    digest: &Blake3Hex32,
) -> Result<Option<Vec<u8>>, String> {
    let dir = store_dir.to_path_buf();
    let d = digest.clone();
    run_blocking(move || {
        let Some(store) = open_existing_local_store_if_present(&dir).map_err(|e| e.to_string())?
        else {
            return Ok(None);
        };
        store.get_blob(&d).map_err(|e| e.to_string())
    })
    .await
}

async fn load_local_blobs_for_refs(
    store_dir: &Path,
    ref_blobs: &BTreeMap<Blake3Hex32, SyncBlobKind>,
    preloaded_keys: &BTreeSet<Blake3Hex32>,
) -> Result<BTreeMap<Blake3Hex32, Vec<u8>>, String> {
    let dir = store_dir.to_path_buf();
    let targets: Vec<(Blake3Hex32, SyncBlobKind)> = ref_blobs
        .iter()
        .filter(|(d, _)| !preloaded_keys.contains(*d))
        .map(|(d, k)| (d.clone(), k.clone()))
        .collect();
    run_blocking(move || {
        let Some(store) = open_existing_local_store_if_present(&dir).map_err(|e| e.to_string())?
        else {
            return Ok(BTreeMap::new());
        };
        let mut found: BTreeMap<Blake3Hex32, Vec<u8>> = BTreeMap::new();
        for (digest, kind) in targets {
            if let Some(raw) = store.get_blob(&digest).map_err(|e| e.to_string())? {
                validate_sync_blob_in_memory(&digest, &kind, &raw)?;
                let _ = found.insert(digest, raw);
            }
        }
        Ok(found)
    })
    .await
}

// ---------------------------------------------------------------------------
// High-Level Async P2P APIs: Pull, Push, Remote-Exec
// ---------------------------------------------------------------------------

async fn pull_missing_blobs_over_quic(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    ref_blobs: &BTreeMap<Blake3Hex32, SyncBlobKind>,
    mut preloaded: BTreeMap<Blake3Hex32, (Vec<u8>, bool)>,
) -> Result<
    (
        Vec<(Blake3Hex32, Vec<u8>)>,
        BTreeMap<Blake3Hex32, Vec<u8>>,
        usize,
        usize,
    ),
    String,
> {
    let preloaded_keys: BTreeSet<Blake3Hex32> = preloaded.keys().cloned().collect();
    let mut local_verified =
        load_local_blobs_for_refs(local_store_dir, ref_blobs, &preloaded_keys).await?;

    let mut pending_writes: Vec<(Blake3Hex32, Vec<u8>)> = Vec::new();
    let mut all_verified: BTreeMap<Blake3Hex32, Vec<u8>> = BTreeMap::new();
    let mut already_present_blobs = 0usize;
    let mut bytes_transferred = 0usize;

    for (digest, kind) in ref_blobs {
        if let Some((pre_bytes, was_on_disk)) = preloaded.remove(digest) {
            validate_sync_blob_in_memory(digest, kind, &pre_bytes)?;
            if was_on_disk {
                already_present_blobs = already_present_blobs.saturating_add(1);
                let _ = all_verified.insert(digest.clone(), pre_bytes);
            } else {
                bytes_transferred = bytes_transferred
                    .checked_add(pre_bytes.len())
                    .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
                    .ok_or_else(|| {
                        format!(
                            "{E_UCM_WIRE_LIMIT_EXCEEDED}: pulled bytes exceed \
                             {MAX_UCM_SYNC_TOTAL_BYTES}"
                        )
                    })?;
                pending_writes.push((digest.clone(), pre_bytes.clone()));
                let _ = all_verified.insert(digest.clone(), pre_bytes);
            }
            continue;
        }
        if let Some(raw) = local_verified.remove(digest) {
            let _ = all_verified.insert(digest.clone(), raw);
            already_present_blobs = already_present_blobs.saturating_add(1);
        } else {
            let fetched = client.fetch_blob_bao_verified(digest).await?;
            bytes_transferred = bytes_transferred
                .checked_add(fetched.len())
                .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
                .ok_or_else(|| {
                    format!(
                        "{E_UCM_WIRE_LIMIT_EXCEEDED}: pulled bytes exceed \
                         {MAX_UCM_SYNC_TOTAL_BYTES}"
                    )
                })?;
            validate_sync_blob_in_memory(digest, kind, &fetched)?;
            let _ = all_verified.insert(digest.clone(), fetched.clone());
            pending_writes.push((digest.clone(), fetched));
        }
    }
    Ok((
        pending_writes,
        all_verified,
        already_present_blobs,
        bytes_transferred,
    ))
}

async fn fetch_remote_head_snapshot(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    branch: &UcmBranchName,
) -> Result<(Blake3Hex32, NamespaceSnapshot, Vec<u8>, bool), String> {
    let (remote_head_opt, reported_gen_opt) = client.get_branch_head(branch).await?;
    let Some(remote_head) = remote_head_opt else {
        return Err(format!(
            "{E_UCM_SNAPSHOT_NOT_FOUND}: remote peer has no head for branch `{}`",
            branch.as_str()
        ));
    };
    let local_snap_opt = read_local_blob_async(local_store_dir, &remote_head).await?;
    let (snap_bytes, snap_was_on_disk) = match local_snap_opt {
        Some(raw) => (raw, true),
        None => (client.fetch_blob_bao_verified(&remote_head).await?, false),
    };
    validate_sync_blob_in_memory(&remote_head, &SyncBlobKind::Snapshot, &snap_bytes)?;
    let remote_snap = NamespaceSnapshot::decode_wire(&snap_bytes).map_err(|e| e.to_string())?;
    check_snapshot_generation_valid(branch, &remote_head, remote_snap.generation)?;
    if let Some(reported_gen) = reported_gen_opt {
        if reported_gen != remote_snap.generation {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: remote reported generation {reported_gen} != decoded \
                 snapshot generation {}",
                remote_snap.generation
            ));
        }
    }
    Ok((remote_head, remote_snap, snap_bytes, snap_was_on_disk))
}

async fn load_or_fetch_ancestor_bytes(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    local_head: &Blake3Hex32,
    parent_digest: &Blake3Hex32,
    fetched_bytes: &mut usize,
) -> Result<(Vec<u8>, bool), String> {
    if let Some(raw) = read_local_blob_async(local_store_dir, parent_digest).await? {
        return Ok((raw, true));
    }
    let fetched = client
        .fetch_blob_bao_verified(parent_digest)
        .await
        .map_err(|e| {
            format!(
                "{E_UCM_GENERATION_REGRESSION}: cannot verify fast-forward ancestry to local \
                 head `{}` (fetch ancestor `{}` failed: {e})",
                local_head.to_hex(),
                parent_digest.to_hex()
            )
        })?;
    *fetched_bytes = fetched_bytes
        .checked_add(fetched.len())
        .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
        .ok_or_else(|| {
            format!(
                "{E_UCM_WIRE_LIMIT_EXCEEDED}: pulled ancestor snapshots exceed \
                 {MAX_UCM_SYNC_TOTAL_BYTES}"
            )
        })?;
    Ok((fetched, false))
}

async fn fetch_and_verify_pull_ancestry(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    target: &AncestryTarget<'_>,
    preloaded: &mut BTreeMap<Blake3Hex32, (Vec<u8>, bool)>,
) -> Result<Vec<Blake3Hex32>, String> {
    check_monotonic_generation(
        target.branch,
        target.target_ancestor,
        target.target_generation,
        target.incoming_head,
        target.incoming_snap.generation,
    )?;
    if target.incoming_head == target.target_ancestor {
        return Ok(Vec::new());
    }

    let mut visited: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let _ = visited.insert(target.incoming_head.clone());
    let mut intermediates: Vec<Blake3Hex32> = Vec::new();
    let mut cur_gen = target.incoming_snap.generation;
    let mut next_parent_opt = target.incoming_snap.parent_snapshot.clone();
    let mut fetched_bytes = 0usize;

    for _hop in 0..MAX_UCM_SYNC_BLOBS {
        let parent_digest =
            match evaluate_ancestry_hop(target, next_parent_opt, cur_gen, &mut visited)? {
                AncestryHopDecision::ReachedTarget => return Ok(intermediates),
                AncestryHopDecision::LoadIntermediate(d) => d,
            };
        let (parent_bytes, was_on_disk) = load_or_fetch_ancestor_bytes(
            client,
            local_store_dir,
            target.target_ancestor,
            &parent_digest,
            &mut fetched_bytes,
        )
        .await?;
        let parent_snap = decode_and_check_intermediate_ancestor(
            target.branch,
            target.incoming_head,
            target.target_ancestor,
            target.target_generation,
            cur_gen,
            &parent_digest,
            &parent_bytes,
        )?;
        let _ = preloaded.insert(parent_digest.clone(), (parent_bytes, was_on_disk));
        intermediates.push(parent_digest);
        cur_gen = parent_snap.generation;
        next_parent_opt = parent_snap.parent_snapshot;
    }

    Err(format!(
        "{E_UCM_GENERATION_REGRESSION}: pull fast-forward ancestry walk exceeded \
         {MAX_UCM_SYNC_BLOBS} hops without reaching local head {}",
        target.target_ancestor.to_hex()
    ))
}

async fn commit_pulled_branch_blocking(
    local_store_dir: &Path,
    branch: &UcmBranchName,
    expected_head: Option<Blake3Hex32>,
    next_head: Blake3Hex32,
    pending_writes: Vec<(Blake3Hex32, Vec<u8>)>,
) -> Result<(), String> {
    let dir_commit = local_store_dir.to_path_buf();
    let branch_commit = branch.clone();
    run_blocking(move || {
        let lock =
            UcmBranchHeadLock::acquire(&dir_commit, &branch_commit).map_err(|e| e.to_string())?;
        let current_head =
            read_ucm_branch_head(&dir_commit, &branch_commit).map_err(|e| e.to_string())?;
        if current_head.as_ref() != expected_head.as_ref() {
            return Err(format!(
                "{E_UCM_BRANCH_CAS_MISMATCH}: local branch `{}` changed concurrently during pull",
                branch_commit.as_str()
            ));
        }
        if !pending_writes.is_empty() || expected_head.is_none() {
            let mut store =
                LocalOfflineStore::open(dir_commit.clone()).map_err(|e| e.to_string())?;
            for (digest, raw) in &pending_writes {
                store
                    .put_blob_verified(digest, raw)
                    .map_err(|e| e.to_string())?;
            }
        }
        if expected_head.as_ref() != Some(&next_head) {
            write_ucm_branch_head_locked(&dir_commit, &branch_commit, &lock, &next_head)
                .map_err(|e| e.to_string())?;
        }
        Ok(())
    })
    .await
}

/// Pull missing UCM branch closure blobs over live loopback Iroh QUIC + 4 KiB Bao into
/// `local_store_dir`, verifying every blob (`NUCM`, `NFD1` root & callees, `.npkg` v3 +
/// `spec_id`) and cryptographic fast-forward ancestry in memory before persisting and
/// atomically advancing `<local_store_dir>/ucm-branches/<branch>.head`.
pub async fn ucm_pull_over_quic_bao(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
) -> Result<UcmQuicSyncReport, String> {
    ucm_pull_over_quic_bao_with_profile(
        local_store_dir,
        peer_addr,
        branch_raw,
        None,
        &TransportBindProfile::LoopbackOnly,
    )
    .await
}

/// Pull missing UCM branch closure blobs over live Iroh QUIC + 4 KiB Bao using an explicit
/// [`TransportBindProfile`] and optional persisted Ed25519 `SecretKey`.
pub async fn ucm_pull_over_quic_bao_with_profile(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmQuicSyncReport, String> {
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let client = IrohUcmSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?;

    let dir_init = local_store_dir.to_path_buf();
    let branch_init = branch.clone();
    let local_state_res = run_blocking(move || {
        let local_ro =
            open_existing_local_store_if_present(&dir_init).map_err(|e| e.to_string())?;
        let local_head_opt =
            read_ucm_branch_head(&dir_init, &branch_init).map_err(|e| e.to_string())?;
        let local_gen_opt = match (&local_ro, &local_head_opt) {
            (Some(store), Some(lh)) => Some(
                get_snapshot(store, lh)
                    .map_err(|e| e.to_string())?
                    .generation,
            ),
            (None, Some(lh)) => {
                return Err(format!(
                    "{E_UCM_SNAPSHOT_NOT_FOUND}: local branch `{}` head `{}` exists without store",
                    branch_init.as_str(),
                    lh.to_hex()
                ));
            }
            (_, None) => None,
        };
        Ok((local_head_opt, local_gen_opt))
    })
    .await;

    let (local_head_opt, local_gen_opt) = match local_state_res {
        Ok(pair) => pair,
        Err(err) => {
            client.close().await;
            return Err(err);
        }
    };

    let outcome = ucm_pull_with_client(
        &client,
        local_store_dir,
        &branch,
        local_head_opt.as_ref(),
        local_gen_opt,
    )
    .await;
    client.close().await;
    outcome
}

async fn ucm_pull_with_client(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    branch: &UcmBranchName,
    local_head_opt: Option<&Blake3Hex32>,
    local_gen_opt: Option<u64>,
) -> Result<UcmQuicSyncReport, String> {
    let (remote_head, remote_snap, snap_bytes, snap_was_on_disk) =
        fetch_remote_head_snapshot(client, local_store_dir, branch).await?;

    let mut preloaded: BTreeMap<Blake3Hex32, (Vec<u8>, bool)> = BTreeMap::new();
    let _ = preloaded.insert(remote_head.clone(), (snap_bytes, snap_was_on_disk));

    let mut ref_blobs = collect_snapshot_sync_blobs(&remote_head, &remote_snap)?;
    if let (Some(lh), Some(lg)) = (local_head_opt, local_gen_opt) {
        let target = AncestryTarget {
            branch,
            incoming_head: &remote_head,
            incoming_snap: &remote_snap,
            target_ancestor: lh,
            target_generation: lg,
        };
        let ancestors =
            fetch_and_verify_pull_ancestry(client, local_store_dir, &target, &mut preloaded)
                .await?;
        for anc in ancestors {
            insert_sync_blob_ref(
                &mut ref_blobs,
                anc,
                SyncBlobKind::Snapshot,
                MAX_UCM_SYNC_BLOBS,
            )?;
        }
    }

    let (pending_writes, all_verified, already_present_blobs, bytes_transferred) =
        pull_missing_blobs_over_quic(client, local_store_dir, &ref_blobs, preloaded).await?;
    let all_terms: Vec<(&str, &TermBinding)> = remote_snap
        .terms
        .iter()
        .map(|(p, b)| (p.as_str(), b))
        .collect();
    validate_terms_callee_consistency(
        &remote_snap,
        &all_terms,
        |d| Ok(all_verified.contains_key(d)),
        |d| Ok(all_verified.get(d).map(|v| Cow::Borrowed(v.as_slice()))),
        None,
    )?;

    let blobs_transferred = pending_writes.len();
    commit_pulled_branch_blocking(
        local_store_dir,
        branch,
        local_head_opt.cloned(),
        remote_head.clone(),
        pending_writes,
    )
    .await?;

    Ok(UcmQuicSyncReport {
        branch: branch.as_str().to_string(),
        old_head: local_head_opt.cloned(),
        new_head: remote_head,
        new_generation: remote_snap.generation,
        blobs_transferred,
        already_present_blobs,
        bytes_transferred,
        wire_fetches: client.wire_fetches(),
        bao_verified: true,
        execution_admitted: false,
    })
}

fn load_and_validate_push_closure(
    local_store: &LocalOfflineStore,
    local_snap: &NamespaceSnapshot,
    ref_blobs: &BTreeMap<Blake3Hex32, SyncBlobKind>,
) -> Result<BTreeMap<Blake3Hex32, Vec<u8>>, String> {
    let mut local_raw_blobs: BTreeMap<Blake3Hex32, Vec<u8>> = BTreeMap::new();
    let mut total_local_bytes = 0usize;
    for (digest, kind) in ref_blobs {
        let Some(raw) = local_store.get_blob(digest).map_err(|e| e.to_string())? else {
            return Err(format!(
                "{E_UCM_CLOSURE_BLOB_MISSING}: local blob `{}` missing before push",
                digest.to_hex()
            ));
        };
        validate_sync_blob_in_memory(digest, kind, &raw)?;
        total_local_bytes = total_local_bytes
            .checked_add(raw.len())
            .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
            .ok_or_else(|| {
                format!(
                    "{E_UCM_WIRE_LIMIT_EXCEEDED}: push closure exceeds {MAX_UCM_SYNC_TOTAL_BYTES}"
                )
            })?;
        let _ = local_raw_blobs.insert(digest.clone(), raw);
    }
    let all_terms: Vec<(&str, &TermBinding)> = local_snap
        .terms
        .iter()
        .map(|(p, b)| (p.as_str(), b))
        .collect();
    validate_terms_callee_consistency(
        local_snap,
        &all_terms,
        |d| Ok(local_raw_blobs.contains_key(d)),
        |d| Ok(local_raw_blobs.get(d).map(|v| Cow::Borrowed(v.as_slice()))),
        None,
    )?;
    Ok(local_raw_blobs)
}

struct StagedLocalPush {
    local_head: Blake3Hex32,
    local_generation: u64,
    min_head_closure_len: usize,
    local_raw_blobs: BTreeMap<Blake3Hex32, Vec<u8>>,
}

async fn stage_local_push_closure_blocking(
    local_store_dir: &Path,
    branch: &UcmBranchName,
    remote_head_opt: Option<Blake3Hex32>,
    remote_gen_opt: Option<u64>,
) -> Result<StagedLocalPush, String> {
    let dir_local = local_store_dir.to_path_buf();
    let branch_local = branch.clone();
    run_blocking(move || {
        let Some(local_store) =
            open_existing_local_store_if_present(&dir_local).map_err(|e| e.to_string())?
        else {
            return Err(format!(
                "{E_UCM_SNAPSHOT_NOT_FOUND}: local store `{}` not initialized",
                dir_local.display()
            ));
        };
        let Some(local_head) =
            read_ucm_branch_head(&dir_local, &branch_local).map_err(|e| e.to_string())?
        else {
            return Err(format!(
                "{E_UCM_SNAPSHOT_NOT_FOUND}: local branch `{}` has no committed head",
                branch_local.as_str()
            ));
        };
        let local_snap = get_snapshot(&local_store, &local_head).map_err(|e| e.to_string())?;
        check_snapshot_generation_valid(&branch_local, &local_head, local_snap.generation)?;

        let mut ref_blobs = collect_snapshot_sync_blobs(&local_head, &local_snap)?;
        let min_head_closure_len = ref_blobs.len();
        if let (Some(rh), Some(rg)) = (remote_head_opt.as_ref(), remote_gen_opt) {
            let target = AncestryTarget {
                branch: &branch_local,
                incoming_head: &local_head,
                incoming_snap: &local_snap,
                target_ancestor: rh,
                target_generation: rg,
            };
            let intermediates = verify_fast_forward_ancestry_sync(
                &target,
                |d| local_store.get_blob(d).map_err(|e| e.to_string()),
                None,
            )?;
            for anc in intermediates {
                insert_sync_blob_ref(
                    &mut ref_blobs,
                    anc,
                    SyncBlobKind::Snapshot,
                    MAX_UCM_SYNC_BLOBS,
                )?;
            }
        }
        let local_raw_blobs =
            load_and_validate_push_closure(&local_store, &local_snap, &ref_blobs)?;
        Ok(StagedLocalPush {
            local_head,
            local_generation: local_snap.generation,
            min_head_closure_len,
            local_raw_blobs,
        })
    })
    .await
}

/// Push ONLY missing UCM branch closure blobs (including any missing intermediate ancestor
/// snapshots needed to prove cryptographic fast-forward ancestry) over live loopback Iroh
/// QUIC + 4 KiB Bao from `local_store_dir` to `peer_addr`.
pub async fn ucm_push_over_quic_bao(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
) -> Result<UcmQuicSyncReport, String> {
    ucm_push_over_quic_bao_with_key(local_store_dir, peer_addr, branch_raw, None).await
}

/// Push ONLY missing UCM branch closure blobs over live loopback Iroh QUIC + 4 KiB Bao using
/// an optional explicit Ed25519 `iroh::SecretKey` (required when the remote server enforces
/// [`UcmPushPolicy::AllowAuthorizedPeers`]).
pub async fn ucm_push_over_quic_bao_with_key(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
    secret_key: Option<SecretKey>,
) -> Result<UcmQuicSyncReport, String> {
    ucm_push_over_quic_bao_with_profile(
        local_store_dir,
        peer_addr,
        branch_raw,
        secret_key,
        &TransportBindProfile::LoopbackOnly,
    )
    .await
}

/// Push ONLY missing UCM branch closure blobs over live Iroh QUIC + 4 KiB Bao using an explicit
/// [`TransportBindProfile`] and optional persisted Ed25519 `SecretKey`.
pub async fn ucm_push_over_quic_bao_with_profile(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmQuicSyncReport, String> {
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let client = IrohUcmSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?;

    let (remote_head_opt, remote_gen_opt) = match client.get_branch_head(&branch).await {
        Ok(pair) => pair,
        Err(err) => {
            client.close().await;
            return Err(err);
        }
    };
    let staged = match stage_local_push_closure_blocking(
        local_store_dir,
        &branch,
        remote_head_opt.clone(),
        remote_gen_opt,
    )
    .await
    {
        Ok(s) => s,
        Err(err) => {
            client.close().await;
            return Err(err);
        }
    };

    let outcome = ucm_push_with_client(&client, &branch, remote_head_opt, &staged).await;
    client.close().await;
    outcome
}

fn encode_missing_push_blobs(
    missing_digests: &[Blake3Hex32],
    local_raw_blobs: &BTreeMap<Blake3Hex32, Vec<u8>>,
) -> Result<(Vec<UcmWireBaoBlob>, usize), String> {
    let mut wire_blobs: Vec<UcmWireBaoBlob> = Vec::with_capacity(missing_digests.len());
    let mut bytes_transferred = 0usize;
    for digest in missing_digests {
        let Some(raw) = local_raw_blobs.get(digest) else {
            return Err(format!(
                "{E_UCM_CLOSURE_BLOB_MISSING}: missing digest `{}` absent from staged map",
                digest.to_hex()
            ));
        };
        let bao_stream = encode_bao_stream(raw).map_err(|e| e.to_string())?;
        let bao_json = serde_json::to_string(&bao_stream)
            .map_err(|e| format!("encode outbound Bao stream JSON: {e}"))?;
        bytes_transferred = bytes_transferred
            .checked_add(raw.len())
            .filter(|&sum| sum <= MAX_UCM_SYNC_TOTAL_BYTES)
            .ok_or_else(|| {
                format!(
                    "{E_UCM_WIRE_LIMIT_EXCEEDED}: outbound push exceeds \
                     {MAX_UCM_SYNC_TOTAL_BYTES}"
                )
            })?;
        wire_blobs.push(UcmWireBaoBlob {
            digest_hex: digest.to_hex(),
            bao_json,
        });
    }
    Ok((wire_blobs, bytes_transferred))
}

async fn ucm_push_with_client(
    client: &IrohUcmSyncClient,
    branch: &UcmBranchName,
    remote_head_opt: Option<Blake3Hex32>,
    staged: &StagedLocalPush,
) -> Result<UcmQuicSyncReport, String> {
    let all_digests: Vec<Blake3Hex32> = staged.local_raw_blobs.keys().cloned().collect();
    let missing_digests = client.have_blobs(&all_digests).await?;
    let already_present_blobs = all_digests.len().saturating_sub(missing_digests.len());
    let (wire_blobs, bytes_transferred) =
        encode_missing_push_blobs(&missing_digests, &staged.local_raw_blobs)?;

    let blobs_sent = wire_blobs.len();
    let (ack_gen, blobs_persisted, ack_already_present) = client
        .push_branch(branch, &staged.local_head, wire_blobs)
        .await?;
    if ack_gen != staged.local_generation {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: PushBranchAck generation {ack_gen} != local {}",
            staged.local_generation
        ));
    }
    let total_ack = blobs_persisted
        .checked_add(ack_already_present)
        .ok_or_else(|| {
            format!("{E_UCM_REMOTE_TAMPER}: PushBranchAck blob counts overflowed usize")
        })?;
    if blobs_persisted > blobs_sent
        || !(staged.min_head_closure_len..=staged.local_raw_blobs.len()).contains(&total_ack)
    {
        return Err(format!(
            "{E_UCM_REMOTE_TAMPER}: PushBranchAck counts inconsistent \
             (persisted={blobs_persisted}, already_present={ack_already_present}, \
             total_ack={total_ack}, sent={blobs_sent}, expected_range={}..={})",
            staged.min_head_closure_len,
            staged.local_raw_blobs.len()
        ));
    }

    Ok(UcmQuicSyncReport {
        branch: branch.as_str().to_string(),
        old_head: remote_head_opt,
        new_head: staged.local_head.clone(),
        new_generation: staged.local_generation,
        blobs_transferred: blobs_persisted,
        already_present_blobs: already_present_blobs.max(ack_already_present),
        bytes_transferred,
        wire_fetches: client.wire_fetches(),
        bao_verified: true,
        execution_admitted: false,
    })
}

/// Pull a term's transitive `NUCM` + `NFD1` + optional `.npkg` v3 closure over live loopback Iroh
/// QUIC + 4 KiB Bao into `local_store_dir`, verifying `NFD1` DAG roots, `sw_callees`, and
/// `.npkg` v3 structural integrity + `spec_id` binding via `build_remote_closure_plan` +
/// `verify_remote_closure_blobs`, and always reporting honest `execution_admitted: false`.
pub async fn ucm_remote_exec_over_quic_bao(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
    term_selector: &str,
    mode: RemoteExecMode,
) -> Result<UcmRemoteExecReport, String> {
    ucm_remote_exec_over_quic_bao_with_profile(
        local_store_dir,
        peer_addr,
        branch_raw,
        term_selector,
        mode,
        None,
        &TransportBindProfile::LoopbackOnly,
    )
    .await
}

/// Pull a term's transitive `NUCM` + `NFD1` + optional `.npkg` v3 closure over live Iroh QUIC +
/// 4 KiB Bao using an explicit [`TransportBindProfile`] and optional persisted Ed25519
/// `SecretKey`, always reporting honest `execution_admitted: false`.
pub async fn ucm_remote_exec_over_quic_bao_with_profile(
    local_store_dir: &Path,
    peer_addr: EndpointAddr,
    branch_raw: &str,
    term_selector: &str,
    mode: RemoteExecMode,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmRemoteExecReport, String> {
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let client = IrohUcmSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?;
    let outcome =
        ucm_remote_exec_with_client(&client, local_store_dir, &branch, term_selector, mode).await;
    client.close().await;
    outcome
}

fn verify_in_memory_remote_closure(
    remote_snap: &NamespaceSnapshot,
    term_path: &UcmPath,
    root_binding: &TermBinding,
    closure_terms: &[(&str, &TermBinding)],
    all_verified: &BTreeMap<Blake3Hex32, Vec<u8>>,
) -> Result<(), String> {
    let mut mem_store = InMemorySlotStorage::new();
    for (digest, raw) in all_verified {
        mem_store
            .put_blob_verified(digest, raw)
            .map_err(|e| e.to_string())?;
    }
    validate_terms_callee_consistency(
        remote_snap,
        closure_terms,
        |d| Ok(all_verified.contains_key(d)),
        |d| Ok(all_verified.get(d).map(|v| Cow::Borrowed(v.as_slice()))),
        None,
    )?;
    if let Some(ref npkg_digest) = root_binding.npkg_v3_blob {
        let plan =
            build_remote_closure_plan(&mem_store, remote_snap, term_path, npkg_digest.clone())
                .map_err(|e| e.to_string())?;
        if plan.execution_admitted() {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: remote closure plan reported execution_admitted=true"
            ));
        }
        let _ = verify_remote_closure_blobs(&mem_store, &plan).map_err(|e| e.to_string())?;
        if let Some(ref expected_spec_id) = root_binding.spec_id {
            let raw = all_verified.get(npkg_digest).ok_or_else(|| {
                format!(
                    "{E_UCM_CLOSURE_BLOB_MISSING}: primary .npkg v3 blob `{}` absent",
                    npkg_digest.to_hex()
                )
            })?;
            let view = verify_npkg_v3_structural_bytes(raw).map_err(|e| {
                format!("{E_UCM_REMOTE_TAMPER}: .npkg v3 structural verification failed: {e}")
            })?;
            if view.spec_id() != expected_spec_id.as_bytes() {
                return Err(format!(
                    "{E_UCM_REMOTE_TAMPER}: .npkg v3 blob `{}` spec_id `{}` disagrees with \
                     TermBinding spec_id `{}`",
                    npkg_digest.to_hex(),
                    Blake3Hex32::from_bytes(*view.spec_id()).to_hex(),
                    expected_spec_id.to_hex()
                ));
            }
        }
    }
    Ok(())
}

async fn persist_remote_exec_blobs_blocking(
    local_store_dir: &Path,
    pending_writes: Vec<(Blake3Hex32, Vec<u8>)>,
) -> Result<(), String> {
    if pending_writes.is_empty() {
        return Ok(());
    }
    let dir_persist = local_store_dir.to_path_buf();
    run_blocking(move || {
        let mut store = LocalOfflineStore::open(dir_persist).map_err(|e| e.to_string())?;
        for (digest, raw) in &pending_writes {
            store
                .put_blob_verified(digest, raw)
                .map_err(|e| e.to_string())?;
        }
        Ok(())
    })
    .await
}

async fn ucm_remote_exec_with_client(
    client: &IrohUcmSyncClient,
    local_store_dir: &Path,
    branch: &UcmBranchName,
    term_selector: &str,
    mode: RemoteExecMode,
) -> Result<UcmRemoteExecReport, String> {
    let (remote_head, remote_snap, snap_bytes, snap_was_on_disk) =
        fetch_remote_head_snapshot(client, local_store_dir, branch).await?;
    let (term_path, root_binding) = resolve_term_selector(&remote_snap, term_selector)?;
    let (closure_refs, closure_terms) =
        collect_term_closure_blobs(&remote_head, &remote_snap, term_path.as_str(), root_binding)?;

    let mut preloaded: BTreeMap<Blake3Hex32, (Vec<u8>, bool)> = BTreeMap::new();
    let _ = preloaded.insert(remote_head.clone(), (snap_bytes, snap_was_on_disk));
    let (pending_writes, all_verified, already_present_blobs, bytes_transferred) =
        pull_missing_blobs_over_quic(client, local_store_dir, &closure_refs, preloaded).await?;
    verify_in_memory_remote_closure(
        &remote_snap,
        &term_path,
        root_binding,
        &closure_terms,
        &all_verified,
    )?;

    let closure_blobs: Vec<Blake3Hex32> = closure_refs.keys().cloned().collect();
    let attestation = compute_remote_exec_attestation(
        branch,
        &remote_head,
        &term_path,
        root_binding,
        &closure_blobs,
    );
    let blobs_transferred = pending_writes.len();
    if matches!(mode, RemoteExecMode::PersistVerified) {
        persist_remote_exec_blobs_blocking(local_store_dir, pending_writes).await?;
    }

    Ok(UcmRemoteExecReport {
        branch: branch.as_str().to_string(),
        snapshot_digest: remote_head,
        snapshot_generation: remote_snap.generation,
        term_path: term_path.as_str().to_string(),
        term_spec_id: root_binding.spec_id.clone(),
        dag_blob: root_binding.dag_blob.clone(),
        dag_root: root_binding.dag_root.clone(),
        npkg_v3_blob: root_binding.npkg_v3_blob.clone(),
        closure_blobs,
        closure_attestation_blake3: attestation,
        blobs_transferred,
        already_present_blobs,
        bytes_transferred,
        wire_fetches: client.wire_fetches(),
        dry_run: mode.is_dry_run(),
        bao_verified: true,
        closure_verified: true,
        execution_admitted: false,
        boundary_note: UCM_REMOTE_EXEC_BOUNDARY_NOTE.to_string(),
    })
}

/// Query a live [`IrohUcmSyncServer`]'s operational health & metrics snapshot over loopback QUIC.
pub async fn ucm_health_over_quic(
    peer_addr: EndpointAddr,
) -> Result<UcmSyncServerMetricsSnapshot, String> {
    ucm_health_over_quic_with_profile(peer_addr, None, &TransportBindProfile::LoopbackOnly).await
}

/// Query a live [`IrohUcmSyncServer`]'s operational health & metrics snapshot over QUIC using an
/// explicit [`TransportBindProfile`] and optional persisted Ed25519 `SecretKey`.
pub async fn ucm_health_over_quic_with_profile(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmSyncServerMetricsSnapshot, String> {
    let client = IrohUcmSyncClient::bind_with_profile(peer_addr, secret_key, profile).await?;
    let outcome = client.get_health().await;
    client.close().await;
    outcome
}
