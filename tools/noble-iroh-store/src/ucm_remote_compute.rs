#![forbid(unsafe_code)]
//! Live Gate-17 Verified Remote Compute & 64-Byte Linear Continuation Teleport over Iroh QUIC + 4 KiB Bao.
//!
//! Strictly outside Noble's Trusted Computing Base (`noble-pcc`, `noble-pcc-core`,
//! `noble-witness-check`, `noble-ssa`):
//! - Delegates `.npkg` v3 Gate-17 admission and Verus W^X RX sealing strictly through
//!   `noble_embed::spec_hotswap::SpecHandle` + `RevocableInMemoryExecPort`.
//! - Enforces 64-byte POD linear single-use continuation tokens (`NCON`) with cryptographic
//!   BLAKE3 integrity tags bound to `(spec_id, dag_root)` and zero split-brain consumption.
//! - Enforces loopback-only Iroh QUIC (`ALPN = b"noble-ucm-compute/v1"`) with bounded
//!   connections, streams, per-peer quotas, idle/stream timeouts, and fail-closed JSON decoding.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use std::time::Duration;

use iroh::{Endpoint, EndpointAddr, EndpointId, SecretKey, TransportAddr};
use noble_embed::spec_hotswap::{
    verify_bao_stream_4k_incremental, FrozenSpecId, RevocableInMemoryExecPort, SpecBaoChunkPacket,
    SpecBaoStream, SpecHandle, SpecHotSwapReceipt, E_BAO_LENGTH_MISMATCH, E_BAO_ROOT_MISMATCH,
    E_SPEC_HOTSWAP_ABI_MISMATCH, E_SPEC_HOTSWAP_CONTRACT_MISMATCH, E_SPEC_HOTSWAP_FUEL_WIDENED,
    E_SPEC_HOTSWAP_SPEC_ID_MISMATCH, E_SPEC_HOTSWAP_STACK_WIDENED,
};
use noble_store_core::core::{
    reject_duplicate_json_keys, Blake3Hex32, CoreError, MAX_BUNDLE_BYTES,
};
use noble_store_core::flat_dag_store::E_FLAT_DAG_ROOT_MISMATCH;
use noble_store_core::local_disk::{
    open_existing_local_store_if_present, read_proof_cache_root_file, read_ucm_branch_head,
    ProofCacheRootLock, ShardedDiskBlobStore, UcmBranchName,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_store_core::ucm_namespace::{
    get_snapshot, UcmPath, E_UCM_CLOSURE_BLOB_MISSING, E_UCM_SNAPSHOT_NOT_FOUND,
};
use noble_store_core::ucm_proof_cache::{
    get_proof_cache_entry, put_proof_cache_entry, validate_cache_isa_tag, ProofCacheEntry,
    ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3_reflective, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits,
    ReflectiveCodeLayout, BYTEARRAY_REF_MAX_CIC_STEPS, BYTEARRAY_REF_MAX_CODE_BYTES,
};
use noble_verify_core::npkg_v3_core::{
    NpkgV3AdmissionPolicy, NpkgV3Auth, ReleaseKeyCustodyProfile,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::{
    ct_root_eq, encode_hex, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature,
};
use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, ReconstructedStoreWorldProg};
use noble_verify_ext::noble_ssa_ast::{
    parse_store_world_ssa, ScalarBinOp, StoreWorldStmt, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract;
use serde::{Deserialize, Serialize};
use tokio::sync::{watch, OwnedSemaphorePermit, Semaphore};
use tokio::task::{JoinHandle, JoinSet};

use crate::bao_stream_verify::{chunk_count_for_len, BaoEncodedStream};
use crate::fleet_registry::{
    parse_udp_port_flag, resolve_fleet_client_target, FleetClientPeerInput,
};
use crate::iroh_transport::{
    bind_endpoint_with_profile, ensure_stream_eof, format_error_chain, init_live_allowed_peers,
    live_allows_peer, live_bind_profile_snapshot, load_secret_key_file, query_execd_health,
    read_bounded_payload, read_exact_chunked, truncate_utf8_bytes, validate_peer_addr_for_profile,
    write_frame, LiveAllowedPeers, PerPeerStreamGuard, PerPeerStreamLimiter, TransportBindProfile,
    E_TRANSPORT_ADDR_FORBIDDEN, E_TRANSPORT_AUTH_REQUIRED, E_TRANSPORT_PEER_UNAUTHORIZED,
    MAX_CONCURRENT_CONNS_PER_PEER, MAX_PEER_NODE_CONCURRENT_CONNS,
    MAX_PEER_NODE_CONCURRENT_STREAMS, MAX_STREAMS_PER_PEER,
};
use crate::ucm_sync::{
    access_allowed_peer_count, access_allows_peer, resolve_term_selector,
    ucm_remote_exec_over_quic_bao_with_profile, RemoteExecMode, UcmPushPolicy, UcmSyncAccessPolicy,
    DEFAULT_UCM_BRANCH,
};

/// ALPN protocol identifier for live Gate-17 verified remote compute & continuation teleport.
pub const NOBLE_UCM_COMPUTE_ALPN: &[u8] = b"noble-ucm-compute/v1";

/// Canonical alias for the 3rd multiplexed fleet compute ALPN (`noble-ucm-compute/v1`).
pub const UCM_COMPUTE_ALPN: &[u8] = NOBLE_UCM_COMPUTE_ALPN;

/// Canonical health schema string for [`UcmComputeServerMetricsSnapshot`].
pub const UCM_COMPUTE_HEALTH_SCHEMA: &str = "noble.ucm-health.v1";

/// Wire frame kind byte for multiplexed `ComputeWireRequest` (`GetHealth` / `EvalPureTerm`).
pub const COMPUTE_EVAL_REQ_KIND: u8 = 0x02;

/// Hard wire cap on inbound `ComputeWireRequest` payloads (`128 KiB`).
pub const MAX_COMPUTE_EVAL_REQ_BYTES: usize = 128 * 1024;

/// Hard cap on argument count accepted by `ComputeWireRequest::EvalPureTerm`.
pub const MAX_COMPUTE_EVAL_ARGS: usize = 16;

/// Hard cap on loop iterations in deterministic StoreWorld pure evaluation.
pub const MAX_EVAL_FOR_ITERS: u64 = 1 << 20;

/// Hard cap on total executed statements in deterministic StoreWorld pure evaluation.
pub const MAX_EVAL_TOTAL_STEPS: u64 = 4_000_000;

/// Canonical `checker_id` recorded in `NPC1` `PureTest` entries written by fleet compute.
pub const UCM_COMPUTE_CHECKER_ID: &str = "noble-ucm-compute/store-world-v1";

/// Default canonical `isa_tag` used by `ucm-compute` CLI when `--isa-tag` is omitted.
pub const DEFAULT_COMPUTE_ISA_TAG: &str = "x86_64-baseline";

/// Fail-closed error code: pure StoreWorld term evaluation failed (arity, bounds, fuel, or format).
pub const E_COMPUTE_EVAL_FAILED: &str = "E_COMPUTE_EVAL_FAILED";

/// Fail-closed error code: term attempted impure memory or external call during `EvalPureTerm`.
pub const E_COMPUTE_EVAL_IMPURE: &str = "E_COMPUTE_EVAL_IMPURE";

/// Fail-closed error code: remote evolve candidate failed differential equivalence or parsing.
pub const E_REMOTE_EVOLVE_CANDIDATE_UNSOUND: &str = "E_EVOLVE_CANDIDATE_UNSOUND";

/// Fail-closed error code: remote evolve frozen `spec_id` disagreed with submitted spec `.nssa`.
pub const E_REMOTE_EVOLVE_SPEC_ID_MISMATCH: &str = "E_EVOLVE_SPEC_ID_MISMATCH";

/// Hard cap on `.nssa` source length accepted by `ComputeWireRequest::EvolveCandidate` (64 KiB).
pub const MAX_REMOTE_EVOLVE_NSSA_BYTES: usize = 64 * 1024;

/// Hard cap on differential test vectors accepted by `ComputeWireRequest::EvolveCandidate`.
pub const MAX_REMOTE_EVOLVE_DIFF_VECTORS: usize = 64;

/// Canonical `checker_id` recorded in `NPC1` `PureTest` entries written by remote evolve.
pub const UCM_REMOTE_EVOLVE_CHECKER_ID: &str = "noble-ucm-compute/evolve-bytearray-ref-v1";

/// Honest evaluation kind reported for `ComputeWireRequest::EvolveCandidate`: deterministic
/// StoreWorld AST differential precheck + O(1) `ByteArrayRef` check over the canonical `NFD1`
/// payload (never claiming lowered target machine bytes or synthetic ELF64 stubs).
pub const REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK: &str = "ast_differential_precheck";

/// Exact wire byte length of a 64-byte POD linear continuation token.
pub const LINEAR_CONT_TOKEN_BYTES: usize = 64;

/// 4-byte ASCII magic header for Noble linear continuation tokens.
pub const LINEAR_CONT_MAGIC: [u8; 4] = *b"NCON";

/// Current wire version for 64-byte linear continuation tokens.
pub const LINEAR_CONT_VERSION_V1: u8 = 1;

/// Wire state flag denoting a suspended linear continuation.
pub const LINEAR_CONT_STATE_SUSPENDED: u8 = 1;

/// Hard upper bound on tracked linear continuations in [`LinearContinuationTable`].
pub const MAX_TRACKED_CONTINUATIONS: usize = 4096;

/// Hard wire cap on inbound `TeleportContinuation` request envelopes (20 MiB).
pub const MAX_COMPUTE_WIRE_REQ_BYTES: usize = 20 * 1024 * 1024;

/// Hard wire cap on `TeleportResumeAck` response envelopes (128 KiB).
pub const MAX_COMPUTE_WIRE_RESP_BYTES: usize = 128 * 1024;

/// Hard wire cap on outbound remote-compute error frame payloads (4 KiB <= `MAX_COMPUTE_WIRE_RESP_BYTES`).
pub const MAX_COMPUTE_ERR_PAYLOAD_BYTES: usize = 4096;

/// Strict wall-clock timeout enforced on each remote compute QUIC bi-stream.
pub const COMPUTE_STREAM_TIMEOUT: Duration = Duration::from_secs(10);

/// Strict idle timeout enforced on open inbound QUIC connections waiting for `accept_bi()`.
pub const COMPUTE_CONN_IDLE_TIMEOUT: Duration = Duration::from_secs(15);

/// Hard cap on accepted bi-streams per single QUIC connection.
pub const MAX_COMPUTE_STREAMS_PER_CONN: usize = 1024;

/// Hard cap on per-slot revocable W^X executable memory pool bytes (1 MiB).
pub const MAX_REMOTE_EXEC_MEM_BYTES: usize = 1024 * 1024;

/// Hard cap on `--peer-addr-json` CLI argument byte length (64 KiB).
pub const MAX_CLI_PEER_ADDR_JSON_BYTES: usize = 64 * 1024;

/// Honest W^X backend identifier reported in [`TeleportResumeAck::wx_backend`].
pub const REMOTE_COMPUTE_WX_BACKEND: &str = "simulated_revocable_wx_port";

/// Honest step transition identifier reported in [`TeleportResumeAck::step_transition_kind`].
pub const REMOTE_COMPUTE_STEP_TRANSITION_KIND: &str = "deterministic_reference_gated_by_spechandle";

/// Wire frame kind byte for `TeleportContinuation` requests.
pub const COMPUTE_REQ_KIND_TELEPORT: u8 = 0x01;

/// Wire frame status byte for successful remote compute responses.
pub const COMPUTE_RESP_STATUS_OK: u8 = 0x00;

/// Wire frame status byte for fail-closed remote compute errors.
pub const COMPUTE_RESP_STATUS_ERR: u8 = 0x01;

/// Fail-closed error code: malformed 64-byte linear continuation token header or encoding.
pub const E_CONT_INVALID_TOKEN: &str = "E_CONT_INVALID_TOKEN";

/// Fail-closed error code: 64-byte continuation token failed cryptographic integrity verification.
pub const E_CONT_TAMPERED: &str = "E_CONT_TAMPERED";

/// Fail-closed error code: linear continuation already teleported or consumed (zero split-brain).
pub const E_CONT_ALREADY_CONSUMED: &str = "E_CONT_ALREADY_CONSUMED";

/// Fail-closed error code: continuation table reached `MAX_TRACKED_CONTINUATIONS`.
pub const E_CONT_CAPACITY_EXCEEDED: &str = "E_CONT_CAPACITY_EXCEEDED";

/// Fail-closed error code: attempted teleport of an unknown or non-suspended continuation.
pub const E_CONT_UNKNOWN_TOKEN: &str = "E_CONT_UNKNOWN_TOKEN";

/// Fail-closed error code: requested target step precedes suspended step index.
pub const E_CONT_STEP_REGRESSION: &str = "E_CONT_STEP_REGRESSION";

/// Fail-closed error code: non-loopback or relay-bearing peer address rejected (Gate 5).
pub const E_COMPUTE_NON_LOOPBACK_PEER: &str = "E_COMPUTE_NON_LOOPBACK_PEER";

/// Fail-closed error code: wire request or response exceeded hard byte cap.
pub const E_COMPUTE_WIRE_LIMIT_EXCEEDED: &str = "E_COMPUTE_WIRE_LIMIT_EXCEEDED";

/// Fail-closed error code: remote peer returned inconsistent or tampered compute response.
pub const E_COMPUTE_REMOTE_TAMPER: &str = "E_COMPUTE_REMOTE_TAMPER";

/// Fail-closed error code: requested step delta exceeds consumer fuel bound.
pub const E_COMPUTE_FUEL_EXCEEDED: &str = "E_COMPUTE_FUEL_EXCEEDED";

/// Fail-closed error code: contract stack bound exceeds consumer stack ceiling.
pub const E_COMPUTE_STACK_EXCEEDED: &str = "E_COMPUTE_STACK_EXCEEDED";

/// Fail-closed error code: inbound peer EndpointId is not in `policy.allowed_source_peers`.
pub const E_COMPUTE_PEER_UNAUTHORIZED: &str = "E_COMPUTE_PEER_UNAUTHORIZED";

/// Fail-closed error code: wire request branch or term_path disagrees with consumer-pinned policy.
pub const E_COMPUTE_POLICY_MISMATCH: &str = "E_COMPUTE_POLICY_MISMATCH";

const MAX_COMPUTE_TRACKED_STREAM_PEERS: usize = 512;
const LINEAR_CONT_TAG_DOMAIN: &[u8] = b"noble-linear-cont/v1\0";
const LINEAR_CONT_DIGEST_DOMAIN: &[u8] = b"noble-linear-cont-digest/v1\0";
const COMPUTE_STEP_DOMAIN: &[u8] = b"noble-ucm-compute-step/v1\0";
const COMPUTE_ACK_DOMAIN: &[u8] = b"noble-ucm-compute-ack/v1\0";
const CLI_GATE17_BOUNDARY_NOTE: &str =
    "Closure verified over Iroh QUIC + 4 KiB Bao; Gate-17 executable RX admission requires a \
     consumer-owned NpkgV3AdmissionPolicy + noble-embed SpecHandle (not supplied on CLI).";

// ---------------------------------------------------------------------------
// 64-Byte POD Linear Continuation Token & Linear Single-Use Consumption Table
// ---------------------------------------------------------------------------

/// Origin ISA tag encoded in byte `[5]` of a 64-byte [`LinearContinuationToken`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ContinuationIsaTag {
    X86_64 = 1,
    Aarch64 = 2,
    Wasm32 = 3,
    Riscv64 = 4,
}

impl ContinuationIsaTag {
    /// Encode as the canonical 1-byte wire tag.
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
            Self::Wasm32 => 3,
            Self::Riscv64 => 4,
        }
    }

    /// Decode strictly from a 1-byte wire tag.
    pub const fn from_u8(raw: u8) -> Result<Self, &'static str> {
        match raw {
            1 => Ok(Self::X86_64),
            2 => Ok(Self::Aarch64),
            3 => Ok(Self::Wasm32),
            4 => Ok(Self::Riscv64),
            _ => Err(E_CONT_INVALID_TOKEN),
        }
    }

    /// Return the ISA tag for the host architecture compiling this binary.
    #[must_use]
    pub const fn host_native() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self::Aarch64
        }
        #[cfg(target_arch = "riscv64")]
        {
            Self::Riscv64
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self::Wasm32
        }
        #[cfg(not(any(
            target_arch = "aarch64",
            target_arch = "riscv64",
            target_arch = "wasm32"
        )))]
        {
            Self::X86_64
        }
    }
}

fn ct_eq_8(lhs: &[u8; 8], rhs: &[u8; 8]) -> bool {
    let mut diff = 0u8;
    let mut idx = 0usize;
    while idx < 8 {
        diff |= lhs[idx] ^ rhs[idx];
        idx = idx.saturating_add(1);
    }
    diff == 0
}

fn prefix_8(digest: &[u8; 32]) -> [u8; 8] {
    [
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ]
}

/// Consumer-pinned cryptographic binding context for 64-byte linear continuation tokens.
#[derive(Clone, Copy, Debug)]
pub struct ContinuationBinding<'a> {
    pub mac_key: &'a [u8; 32],
    pub spec_id: &'a [u8; 32],
    pub dag_root: &'a [u8; 32],
    pub branch: &'a str,
    pub term_path: &'a str,
}

fn compute_continuation_tag(body_56: &[u8; 56], binding: &ContinuationBinding<'_>) -> [u8; 8] {
    let ContinuationBinding {
        mac_key,
        spec_id,
        dag_root,
        branch,
        term_path,
    } = binding;
    let mut hasher = blake3::Hasher::new_keyed(mac_key);
    hasher.update(LINEAR_CONT_TAG_DOMAIN);
    hasher.update(body_56);
    hasher.update(*spec_id);
    hasher.update(*dag_root);
    hasher.update(&(branch.len() as u64).to_le_bytes());
    hasher.update(branch.as_bytes());
    hasher.update(&(term_path.len() as u64).to_le_bytes());
    hasher.update(term_path.as_bytes());
    let digest = hasher.finalize();
    prefix_8(digest.as_bytes())
}

fn compute_token_digest_32(raw: &[u8; LINEAR_CONT_TOKEN_BYTES]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(LINEAR_CONT_DIGEST_DOMAIN);
    hasher.update(raw);
    *hasher.finalize().as_bytes()
}

/// Exact 64-byte POD linear continuation token (`NCON`).
///
/// Move-only linear handle (intentionally implements neither `Clone` nor `Copy`) whose fields are
/// private so external callers cannot forge unauthenticated tokens:
///
/// ```compile_fail,E0451
/// use noble_iroh_store::ucm_remote_compute::{ContinuationIsaTag, LinearContinuationToken};
/// let _forged = LinearContinuationToken {
///     version: 1,
///     isa_origin: ContinuationIsaTag::X86_64,
///     state_flags: 1,
///     spec_id_prefix: [0u8; 8],
///     dag_root_prefix: [0u8; 8],
///     step_index: 0,
///     acc0: 0,
///     acc1: 0,
///     nonce: 1,
///     integrity_tag: [0u8; 8],
/// };
/// ```
///
/// Layout (`LINEAR_CONT_TOKEN_BYTES == 64`):
/// - `[0..4]`: magic `b"NCON"`
/// - `[4]`: version (`1u8`)
/// - `[5]`: `isa_origin_tag` (`1=x86_64`, `2=aarch64`, `3=wasm32`, `4=riscv64`)
/// - `[6]`: `state_flags` (`1=SUSPENDED`)
/// - `[7]`: `reserved` (`0u8`)
/// - `[8..16]`: `spec_id_prefix` (first 8 bytes of `FrozenSpecId`)
/// - `[16..24]`: `dag_root_prefix` (first 8 bytes of `dag_root`)
/// - `[24..32]`: `step_index: u64` (LE)
/// - `[32..40]`: `acc0: u64` (LE)
/// - `[40..48]`: `acc1: u64` (LE)
/// - `[48..56]`: `nonce: u64` (LE)
/// - `[56..64]`: `integrity_tag` (first 8 bytes of keyed BLAKE3 MAC)
#[derive(Debug, PartialEq, Eq)]
pub struct LinearContinuationToken {
    version: u8,
    isa_origin: ContinuationIsaTag,
    state_flags: u8,
    spec_id_prefix: [u8; 8],
    dag_root_prefix: [u8; 8],
    step_index: u64,
    acc0: u64,
    acc1: u64,
    nonce: u64,
    integrity_tag: [u8; 8],
}

impl LinearContinuationToken {
    /// Mint a fresh keyed-MAC 64-byte suspended continuation token bound to
    /// `(mac_key, spec_id, dag_root, branch, term_path)`.
    #[must_use]
    pub fn mint(
        binding: &ContinuationBinding<'_>,
        isa_origin: ContinuationIsaTag,
        step_index: u64,
        acc0: u64,
        acc1: u64,
        nonce: u64,
    ) -> Self {
        let spec_id_prefix = prefix_8(binding.spec_id);
        let dag_root_prefix = prefix_8(binding.dag_root);
        let body_56 = encode_continuation_body_56(&ContinuationBodyFields {
            version: LINEAR_CONT_VERSION_V1,
            isa_origin,
            state_flags: LINEAR_CONT_STATE_SUSPENDED,
            spec_id_prefix: &spec_id_prefix,
            dag_root_prefix: &dag_root_prefix,
            step_index,
            acc0,
            acc1,
            nonce,
        });
        let integrity_tag = compute_continuation_tag(&body_56, binding);
        Self {
            version: LINEAR_CONT_VERSION_V1,
            isa_origin,
            state_flags: LINEAR_CONT_STATE_SUSPENDED,
            spec_id_prefix,
            dag_root_prefix,
            step_index,
            acc0,
            acc1,
            nonce,
            integrity_tag,
        }
    }

    #[must_use]
    pub const fn version(&self) -> u8 {
        self.version
    }

    #[must_use]
    pub const fn isa_origin(&self) -> ContinuationIsaTag {
        self.isa_origin
    }

    #[must_use]
    pub const fn state_flags(&self) -> u8 {
        self.state_flags
    }

    #[must_use]
    pub const fn spec_id_prefix(&self) -> &[u8; 8] {
        &self.spec_id_prefix
    }

    #[must_use]
    pub const fn dag_root_prefix(&self) -> &[u8; 8] {
        &self.dag_root_prefix
    }

    #[must_use]
    pub const fn step_index(&self) -> u64 {
        self.step_index
    }

    #[must_use]
    pub const fn acc0(&self) -> u64 {
        self.acc0
    }

    #[must_use]
    pub const fn acc1(&self) -> u64 {
        self.acc1
    }

    #[must_use]
    pub const fn nonce(&self) -> u64 {
        self.nonce
    }

    #[must_use]
    pub const fn integrity_tag(&self) -> &[u8; 8] {
        &self.integrity_tag
    }

    /// Serialize into the exact 64-byte POD wire representation.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; LINEAR_CONT_TOKEN_BYTES] {
        let body_56 = encode_continuation_body_56(&ContinuationBodyFields {
            version: self.version,
            isa_origin: self.isa_origin,
            state_flags: self.state_flags,
            spec_id_prefix: &self.spec_id_prefix,
            dag_root_prefix: &self.dag_root_prefix,
            step_index: self.step_index,
            acc0: self.acc0,
            acc1: self.acc1,
            nonce: self.nonce,
        });
        let mut out = [0u8; LINEAR_CONT_TOKEN_BYTES];
        out[0..56].copy_from_slice(&body_56);
        out[56..64].copy_from_slice(&self.integrity_tag);
        out
    }

    /// Serialize the 64-byte token as 128 lowercase hex characters.
    #[must_use]
    pub fn to_hex(&self) -> String {
        hex::encode(self.to_bytes())
    }

    /// Decode and cryptographically verify a 64-byte token against consumer-pinned `binding`.
    /// Fails closed on any structural or bit-level tamper.
    pub fn decode_verified(
        raw: &[u8; LINEAR_CONT_TOKEN_BYTES],
        binding: &ContinuationBinding<'_>,
    ) -> Result<Self, String> {
        let (version, isa_origin, state_flags) = validate_token_header(raw)?;
        let wire_tag = verify_token_integrity_tag(raw, binding)?;
        let (spec_id_prefix, dag_root_prefix) =
            verify_token_prefixes(raw, binding.spec_id, binding.dag_root)?;
        let (step_index, acc0, acc1, nonce) = parse_token_u64_fields(raw);
        Ok(Self {
            version,
            isa_origin,
            state_flags,
            spec_id_prefix,
            dag_root_prefix,
            step_index,
            acc0,
            acc1,
            nonce,
            integrity_tag: wire_tag,
        })
    }

    /// Decode a 128-char hex string into exact 64 bytes and verify cryptographically.
    pub fn decode_verified_hex(
        token_hex: &str,
        binding: &ContinuationBinding<'_>,
    ) -> Result<Self, String> {
        let raw = decode_token_hex_64(token_hex)?;
        Self::decode_verified(&raw, binding)
    }
}

struct ContinuationBodyFields<'a> {
    version: u8,
    isa_origin: ContinuationIsaTag,
    state_flags: u8,
    spec_id_prefix: &'a [u8; 8],
    dag_root_prefix: &'a [u8; 8],
    step_index: u64,
    acc0: u64,
    acc1: u64,
    nonce: u64,
}

fn encode_continuation_body_56(fields: &ContinuationBodyFields<'_>) -> [u8; 56] {
    let ContinuationBodyFields {
        version,
        isa_origin,
        state_flags,
        spec_id_prefix,
        dag_root_prefix,
        step_index,
        acc0,
        acc1,
        nonce,
    } = fields;
    let mut body = [0u8; 56];
    body[0..4].copy_from_slice(&LINEAR_CONT_MAGIC);
    body[4] = *version;
    body[5] = isa_origin.to_u8();
    body[6] = *state_flags;
    body[7] = 0u8;
    body[8..16].copy_from_slice(*spec_id_prefix);
    body[16..24].copy_from_slice(*dag_root_prefix);
    body[24..32].copy_from_slice(&step_index.to_le_bytes());
    body[32..40].copy_from_slice(&acc0.to_le_bytes());
    body[40..48].copy_from_slice(&acc1.to_le_bytes());
    body[48..56].copy_from_slice(&nonce.to_le_bytes());
    body
}

fn validate_token_header(
    raw: &[u8; LINEAR_CONT_TOKEN_BYTES],
) -> Result<(u8, ContinuationIsaTag, u8), String> {
    let magic = [raw[0], raw[1], raw[2], raw[3]];
    if magic != LINEAR_CONT_MAGIC {
        return Err(format!(
            "{E_CONT_INVALID_TOKEN}: continuation magic mismatch"
        ));
    }
    let version = raw[4];
    if version != LINEAR_CONT_VERSION_V1 {
        return Err(format!(
            "{E_CONT_INVALID_TOKEN}: unsupported continuation version {version}"
        ));
    }
    let isa_origin = ContinuationIsaTag::from_u8(raw[5])
        .map_err(|code| format!("{code}: unsupported continuation isa_origin_tag {}", raw[5]))?;
    let state_flags = raw[6];
    if state_flags != LINEAR_CONT_STATE_SUSPENDED {
        return Err(format!(
            "{E_CONT_INVALID_TOKEN}: invalid continuation state_flags {state_flags}"
        ));
    }
    let reserved = raw[7];
    if reserved != 0 {
        return Err(format!(
            "{E_CONT_INVALID_TOKEN}: nonzero continuation reserved byte {reserved}"
        ));
    }
    Ok((version, isa_origin, state_flags))
}

fn verify_token_integrity_tag(
    raw: &[u8; LINEAR_CONT_TOKEN_BYTES],
    binding: &ContinuationBinding<'_>,
) -> Result<[u8; 8], String> {
    let mut body_56 = [0u8; 56];
    body_56.copy_from_slice(&raw[0..56]);
    let wire_tag = [
        raw[56], raw[57], raw[58], raw[59], raw[60], raw[61], raw[62], raw[63],
    ];
    let expected_tag = compute_continuation_tag(&body_56, binding);
    if !ct_eq_8(&wire_tag, &expected_tag) {
        return Err(format!(
            "{E_CONT_TAMPERED}: 64-byte linear continuation keyed MAC mismatch"
        ));
    }
    Ok(wire_tag)
}

fn verify_token_prefixes(
    raw: &[u8; LINEAR_CONT_TOKEN_BYTES],
    expected_spec_id: &[u8; 32],
    expected_dag_root: &[u8; 32],
) -> Result<([u8; 8], [u8; 8]), String> {
    let spec_id_prefix = [
        raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15],
    ];
    let dag_root_prefix = [
        raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23],
    ];
    if !ct_eq_8(&spec_id_prefix, &prefix_8(expected_spec_id)) {
        return Err(format!(
            "{E_CONT_TAMPERED}: continuation spec_id_prefix mismatch"
        ));
    }
    if !ct_eq_8(&dag_root_prefix, &prefix_8(expected_dag_root)) {
        return Err(format!(
            "{E_CONT_TAMPERED}: continuation dag_root_prefix mismatch"
        ));
    }
    Ok((spec_id_prefix, dag_root_prefix))
}

fn parse_token_u64_fields(raw: &[u8; LINEAR_CONT_TOKEN_BYTES]) -> (u64, u64, u64, u64) {
    let step_index = u64::from_le_bytes([
        raw[24], raw[25], raw[26], raw[27], raw[28], raw[29], raw[30], raw[31],
    ]);
    let acc0 = u64::from_le_bytes([
        raw[32], raw[33], raw[34], raw[35], raw[36], raw[37], raw[38], raw[39],
    ]);
    let acc1 = u64::from_le_bytes([
        raw[40], raw[41], raw[42], raw[43], raw[44], raw[45], raw[46], raw[47],
    ]);
    let nonce = u64::from_le_bytes([
        raw[48], raw[49], raw[50], raw[51], raw[52], raw[53], raw[54], raw[55],
    ]);
    (step_index, acc0, acc1, nonce)
}

fn decode_token_hex_64(token_hex: &str) -> Result<[u8; LINEAR_CONT_TOKEN_BYTES], String> {
    if token_hex.len() != LINEAR_CONT_TOKEN_BYTES.saturating_mul(2) {
        return Err(format!(
            "{E_CONT_INVALID_TOKEN}: continuation token hex length {} != {}",
            token_hex.len(),
            LINEAR_CONT_TOKEN_BYTES.saturating_mul(2)
        ));
    }
    let decoded = hex::decode(token_hex)
        .map_err(|e| format!("{E_CONT_INVALID_TOKEN}: invalid continuation hex: {e}"))?;
    let raw: [u8; LINEAR_CONT_TOKEN_BYTES] = decoded.try_into().map_err(|_| {
        format!("{E_CONT_INVALID_TOKEN}: continuation byte length != {LINEAR_CONT_TOKEN_BYTES}")
    })?;
    Ok(raw)
}

/// Lifecycle state tracked per `(spec_id, dag_root, nonce)` key in [`LinearContinuationTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContinuationLifecycleState {
    Running,
    Suspended([u8; 32]),
    Teleported,
    Consumed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ContinuationKey {
    spec_id: [u8; 32],
    dag_root: [u8; 32],
    nonce: u64,
}

/// Verified linear resumed continuation state returned SOLELY by
/// [`LinearContinuationTable::consume_and_resume`].
///
/// Intentionally keeps private fields, zero `Default`, zero `Deserialize`, and zero `Clone`:
///
/// ```compile_fail,E0451
/// use noble_iroh_store::ucm_remote_compute::{ContinuationIsaTag, ResumedContinuation};
/// let _forged = ResumedContinuation {
///     isa_origin: ContinuationIsaTag::X86_64,
///     spec_id: [0u8; 32],
///     dag_root: [0u8; 32],
///     step_index: 0,
///     acc0: 0,
///     acc1: 0,
///     nonce: 1,
/// };
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct ResumedContinuation {
    isa_origin: ContinuationIsaTag,
    spec_id: [u8; 32],
    dag_root: [u8; 32],
    step_index: u64,
    acc0: u64,
    acc1: u64,
    nonce: u64,
}

impl ResumedContinuation {
    #[must_use]
    pub const fn isa_origin(&self) -> ContinuationIsaTag {
        self.isa_origin
    }

    #[must_use]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    #[must_use]
    pub const fn dag_root(&self) -> &[u8; 32] {
        &self.dag_root
    }

    #[must_use]
    pub const fn step_index(&self) -> u64 {
        self.step_index
    }

    #[must_use]
    pub const fn acc0(&self) -> u64 {
        self.acc0
    }

    #[must_use]
    pub const fn acc1(&self) -> u64 {
        self.acc1
    }

    #[must_use]
    pub const fn nonce(&self) -> u64 {
        self.nonce
    }
}

/// Bounded linear single-use continuation consumption table (`MAX_TRACKED_CONTINUATIONS = 4096`).
///
/// Enforces strict state transitions `Running -> Suspended -> Teleported | Consumed` with zero
/// split-brain replay on either source or target peer.
#[derive(Debug)]
pub struct LinearContinuationTable {
    entries: BTreeMap<ContinuationKey, ContinuationLifecycleState>,
}

impl LinearContinuationTable {
    /// Construct an empty linear continuation table.
    #[must_use]
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    /// Number of tracked continuation entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True iff no continuation entries are tracked.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Query the current lifecycle state of `(spec_id, dag_root, nonce)`.
    #[must_use]
    pub fn state_of(
        &self,
        spec_id: &[u8; 32],
        dag_root: &[u8; 32],
        nonce: u64,
    ) -> Option<ContinuationLifecycleState> {
        let key = ContinuationKey {
            spec_id: *spec_id,
            dag_root: *dag_root,
            nonce,
        };
        self.entries.get(&key).copied()
    }

    /// Register a fresh continuation key in the `Running` state.
    pub fn begin_running(
        &mut self,
        spec_id: [u8; 32],
        dag_root: [u8; 32],
        nonce: u64,
    ) -> Result<(), String> {
        let key = ContinuationKey {
            spec_id,
            dag_root,
            nonce,
        };
        if self.entries.contains_key(&key) {
            return Err(format!(
                "{E_CONT_ALREADY_CONSUMED}: continuation nonce {nonce} already registered"
            ));
        }
        if self.entries.len() >= MAX_TRACKED_CONTINUATIONS {
            return Err(format!(
                "{E_CONT_CAPACITY_EXCEEDED}: continuation table reached {MAX_TRACKED_CONTINUATIONS}"
            ));
        }
        let _ = self
            .entries
            .insert(key, ContinuationLifecycleState::Running);
        Ok(())
    }

    /// Suspend a continuation (`None | Running -> Suspended(token_digest)`) and mint its 64-byte POD token.
    pub fn suspend(
        &mut self,
        binding: &ContinuationBinding<'_>,
        isa_origin: ContinuationIsaTag,
        step_index: u64,
        acc0: u64,
        acc1: u64,
        nonce: u64,
    ) -> Result<LinearContinuationToken, String> {
        let key = ContinuationKey {
            spec_id: *binding.spec_id,
            dag_root: *binding.dag_root,
            nonce,
        };
        match self.entries.get(&key).copied() {
            None => {
                if self.entries.len() >= MAX_TRACKED_CONTINUATIONS {
                    return Err(format!(
                        "{E_CONT_CAPACITY_EXCEEDED}: continuation table reached \
                         {MAX_TRACKED_CONTINUATIONS}"
                    ));
                }
            }
            Some(ContinuationLifecycleState::Running) => {}
            Some(
                ContinuationLifecycleState::Suspended(_)
                | ContinuationLifecycleState::Teleported
                | ContinuationLifecycleState::Consumed,
            ) => {
                return Err(format!(
                    "{E_CONT_ALREADY_CONSUMED}: continuation nonce {nonce} cannot be suspended twice"
                ));
            }
        }
        let token =
            LinearContinuationToken::mint(binding, isa_origin, step_index, acc0, acc1, nonce);
        let token_digest = compute_token_digest_32(&token.to_bytes());
        let _ = self
            .entries
            .insert(key, ContinuationLifecycleState::Suspended(token_digest));
        Ok(token)
    }

    /// Consume a locally suspended [`LinearContinuationToken`] by value and transition
    /// `Suspended(token_digest) -> Teleported`.
    /// Rejects mismatched local tokens (`E_CONT_TAMPERED`) and double-teleport (`E_CONT_ALREADY_CONSUMED`).
    pub fn mark_teleported(
        &mut self,
        token: LinearContinuationToken,
        binding: &ContinuationBinding<'_>,
    ) -> Result<(), String> {
        let raw = token.to_bytes();
        let verified = LinearContinuationToken::decode_verified(&raw, binding)?;
        let token_digest = compute_token_digest_32(&raw);
        let key = ContinuationKey {
            spec_id: *binding.spec_id,
            dag_root: *binding.dag_root,
            nonce: verified.nonce(),
        };
        match self.entries.get(&key).copied() {
            Some(ContinuationLifecycleState::Suspended(expected_digest)) => {
                if !ct_root_eq(&token_digest, &expected_digest) {
                    return Err(format!(
                        "{E_CONT_TAMPERED}: local suspended continuation token digest mismatch"
                    ));
                }
                let _ = self
                    .entries
                    .insert(key, ContinuationLifecycleState::Teleported);
                Ok(())
            }
            Some(ContinuationLifecycleState::Teleported | ContinuationLifecycleState::Consumed) => {
                Err(format!(
                    "{E_CONT_ALREADY_CONSUMED}: continuation nonce {} already teleported/consumed",
                    verified.nonce()
                ))
            }
            Some(ContinuationLifecycleState::Running) | None => Err(format!(
                "{E_CONT_UNKNOWN_TOKEN}: continuation nonce {} is not in Suspended state",
                verified.nonce()
            )),
        }
    }

    /// Read-only O(1) check verifying that `(spec_id, dag_root, nonce)` can be resumed without
    /// mutating the table (used BEFORE expensive 20 MiB Bao parsing & Gate-17 CIC replay).
    fn check_resumable_readonly(
        &self,
        spec_id: &[u8; 32],
        dag_root: &[u8; 32],
        nonce: u64,
        token_digest: &[u8; 32],
    ) -> Result<(), String> {
        let key = ContinuationKey {
            spec_id: *spec_id,
            dag_root: *dag_root,
            nonce,
        };
        match self.entries.get(&key).copied() {
            None => {
                if self.entries.len() >= MAX_TRACKED_CONTINUATIONS {
                    return Err(format!(
                        "{E_CONT_CAPACITY_EXCEEDED}: continuation table reached \
                         {MAX_TRACKED_CONTINUATIONS}"
                    ));
                }
                Ok(())
            }
            Some(ContinuationLifecycleState::Suspended(expected_digest)) => {
                if !ct_root_eq(token_digest, &expected_digest) {
                    return Err(format!(
                        "{E_CONT_TAMPERED}: local suspended continuation token digest mismatch"
                    ));
                }
                Ok(())
            }
            Some(ContinuationLifecycleState::Running) => Err(format!(
                "{E_CONT_INVALID_TOKEN}: continuation nonce {nonce} is still Running"
            )),
            Some(ContinuationLifecycleState::Teleported | ContinuationLifecycleState::Consumed) => {
                Err(format!(
                    "{E_CONT_ALREADY_CONSUMED}: continuation nonce {nonce} already \
                     teleported/consumed"
                ))
            }
        }
    }

    /// Cryptographically verify a 64-byte continuation token, enforce single-use consumption
    /// (`E_CONT_ALREADY_CONSUMED` on any replay or post-teleport local resume), enforce local
    /// suspended token digest equality (`E_CONT_TAMPERED`), mark `Consumed`, and return the
    /// verified [`ResumedContinuation`].
    pub fn consume_and_resume(
        &mut self,
        token_bytes: &[u8; LINEAR_CONT_TOKEN_BYTES],
        binding: &ContinuationBinding<'_>,
    ) -> Result<ResumedContinuation, String> {
        let verified = LinearContinuationToken::decode_verified(token_bytes, binding)?;
        let token_digest = compute_token_digest_32(token_bytes);
        self.check_resumable_readonly(
            binding.spec_id,
            binding.dag_root,
            verified.nonce(),
            &token_digest,
        )?;
        let key = ContinuationKey {
            spec_id: *binding.spec_id,
            dag_root: *binding.dag_root,
            nonce: verified.nonce(),
        };
        let _ = self
            .entries
            .insert(key, ContinuationLifecycleState::Consumed);
        Ok(ResumedContinuation {
            isa_origin: verified.isa_origin(),
            spec_id: *binding.spec_id,
            dag_root: *binding.dag_root,
            step_index: verified.step_index(),
            acc0: verified.acc0(),
            acc1: verified.acc1(),
            nonce: verified.nonce(),
        })
    }
}

/// Pure, ISA-independent deterministic step transition bound to `(spec_id, dag_root, step)`.
///
/// Running `0..k` on Peer A and teleporting `(k, acc0, acc1)` to Peer B for `k..n` yields
/// bit-identical `(acc0, acc1)` to uninterrupted execution `0..n`.
pub fn execute_deterministic_compute_steps(
    spec_id: &[u8; 32],
    dag_root: &[u8; 32],
    from_step: u64,
    to_step: u64,
    init_acc0: u64,
    init_acc1: u64,
    fuel_bound: u64,
) -> Result<(u64, u64), String> {
    execute_deterministic_compute_steps_inner(
        &StepExecParams {
            spec_id,
            dag_root,
            from_step,
            to_step,
            init_acc0,
            init_acc1,
            fuel_bound,
        },
        None,
    )
}

struct StepExecParams<'a> {
    spec_id: &'a [u8; 32],
    dag_root: &'a [u8; 32],
    from_step: u64,
    to_step: u64,
    init_acc0: u64,
    init_acc1: u64,
    fuel_bound: u64,
}

fn execute_deterministic_compute_steps_inner(
    params: &StepExecParams<'_>,
    cancelled: Option<&AtomicBool>,
) -> Result<(u64, u64), String> {
    let StepExecParams {
        spec_id,
        dag_root,
        from_step,
        to_step,
        init_acc0,
        init_acc1,
        fuel_bound,
    } = params;
    if to_step < from_step {
        return Err(format!(
            "{E_CONT_STEP_REGRESSION}: target_steps {to_step} < from_step {from_step}"
        ));
    }
    let delta = to_step.saturating_sub(*from_step);
    if delta > *fuel_bound {
        return Err(format!(
            "{E_COMPUTE_FUEL_EXCEEDED}: requested {delta} steps exceeds fuel_bound {fuel_bound}"
        ));
    }
    let mut acc0 = *init_acc0;
    let mut acc1 = *init_acc1;
    let mut step = *from_step;
    while step < *to_step {
        if let Some(flag) = cancelled {
            check_not_cancelled(flag)?;
        }
        let mut hasher = blake3::Hasher::new();
        hasher.update(COMPUTE_STEP_DOMAIN);
        hasher.update(*spec_id);
        hasher.update(*dag_root);
        hasher.update(&step.to_le_bytes());
        hasher.update(&acc0.to_le_bytes());
        hasher.update(&acc1.to_le_bytes());
        let h = hasher.finalize();
        let b = h.as_bytes();
        let next0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let next1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        acc0 = acc0.wrapping_add(next0).rotate_left(7) ^ step;
        acc1 = acc1.wrapping_add(next1).rotate_right(11) ^ acc0;
        step = step.saturating_add(1);
    }
    Ok((acc0, acc1))
}

// ---------------------------------------------------------------------------
// Consumer-Owned Gate-17 Admission via Registered `noble-embed` `SpecHandle`
// ---------------------------------------------------------------------------

/// Consumer-owned Gate-17 admission parameters for remote compute `.npkg` v3 execution.
///
/// Every field is supplied exclusively by the local consumer — NEVER by an untrusted peer.
pub struct RemoteComputeAdmissionBundle<'a> {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub v3_auth: NpkgV3Auth<'a>,
    pub policy: NpkgV3AdmissionPolicy<'a>,
    pub callee_contract: RefinementCalleeContract,
    pub fuel_bound: u64,
    pub max_stack_bytes: u64,
}

/// `'static`-friendly reference to a consumer-pinned Lean 4.35 `BaseEnvCheckpoint`.
#[derive(Clone)]
pub enum BaseCheckpointRef {
    Static(&'static BaseEnvCheckpoint),
    Shared(Arc<BaseEnvCheckpoint>),
}

impl BaseCheckpointRef {
    #[must_use]
    pub fn as_checkpoint(&self) -> &BaseEnvCheckpoint {
        match self {
            Self::Static(cp) => cp,
            Self::Shared(arc) => arc.as_ref(),
        }
    }
}

/// Owned authentication configuration used to construct [`NpkgV3Auth`] inside async peer handlers.
#[derive(Clone, Debug)]
pub enum OwnedRemoteComputeAuth {
    ProofReplayWithOptionalPins {
        expected_spec_id: Option<[u8; 32]>,
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignatureV3 {
        pubkey: LmsPublicKey,
        signature: LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedHssSignatureV3 {
        pubkey: HssPublicKey,
        signature: HssSignature,
        custody: ReleaseKeyCustodyProfile,
    },
}

impl OwnedRemoteComputeAuth {
    #[must_use]
    pub fn as_v3_auth(&self) -> NpkgV3Auth<'_> {
        match self {
            Self::ProofReplayWithOptionalPins {
                expected_spec_id,
                expected_exec_text_blake3,
                expected_artifact_blake3,
            } => NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: *expected_spec_id,
                expected_exec_text_blake3: *expected_exec_text_blake3,
                expected_artifact_blake3: *expected_artifact_blake3,
            },
            Self::PinnedLmsSignatureV3 {
                pubkey,
                signature,
                custody,
            } => NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey,
                signature,
                custody: *custody,
            },
            Self::PinnedHssSignatureV3 {
                pubkey,
                signature,
                custody,
            } => NpkgV3Auth::PinnedHssSignatureV3 {
                pubkey,
                signature,
                custody: *custody,
            },
        }
    }
}

/// Consumer-pinned expectation for the remote compute execution backend in [`TeleportResumeAck`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpectedComputeBackend {
    SimulatedOnly,
    DaemonAdmitOnly { backend_id: String },
    NativeRx { backend_id: String },
    AnyHonest,
}

/// Owned `'static` consumer policy held by [`IrohUcmComputePeer`] to mint borrowed
/// [`RemoteComputeAdmissionBundle`] views during live QUIC request handling.
#[derive(Clone)]
pub struct OwnedRemoteComputePolicy {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub expected_dag_root: [u8; 32],
    pub expected_bao_root: [u8; 32],
    pub expected_branch: String,
    pub expected_term_path: String,
    pub cont_mac_key: [u8; 32],
    pub allowed_source_peers: BTreeSet<EndpointId>,
    pub auth: OwnedRemoteComputeAuth,
    pub base_checkpoint: BaseCheckpointRef,
    pub expected_symbol_spec_ids: Option<BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
    pub callee_contract: RefinementCalleeContract,
    pub fuel_bound: u64,
    pub max_stack_bytes: u64,
    pub expected_backend: ExpectedComputeBackend,
}

impl OwnedRemoteComputePolicy {
    /// Borrow the consumer-pinned keyed MAC binding context for 64-byte continuation tokens.
    #[must_use]
    pub fn continuation_binding(&self) -> ContinuationBinding<'_> {
        ContinuationBinding {
            mac_key: &self.cont_mac_key,
            spec_id: self.expected_spec_id.as_bytes(),
            dag_root: &self.expected_dag_root,
            branch: &self.expected_branch,
            term_path: &self.expected_term_path,
        }
    }

    /// Borrow a consumer-owned [`RemoteComputeAdmissionBundle`] from this owned policy.
    #[must_use]
    pub fn as_admission_bundle(&self) -> RemoteComputeAdmissionBundle<'_> {
        RemoteComputeAdmissionBundle {
            expected_spec_id: self.expected_spec_id,
            expected_contract_id: self.expected_contract_id,
            expected_abi_id: self.expected_abi_id,
            v3_auth: self.auth.as_v3_auth(),
            policy: NpkgV3AdmissionPolicy {
                base_checkpoint: self.base_checkpoint.as_checkpoint(),
                expected_symbol_spec_ids: self.expected_symbol_spec_ids.as_ref(),
                expected_statements: &self.expected_statements,
                symbol_bindings: &self.symbol_bindings,
                limits: self.limits,
            },
            callee_contract: self.callee_contract.clone(),
            fuel_bound: self.fuel_bound,
            max_stack_bytes: self.max_stack_bytes,
        }
    }
}

/// Sealed Gate-17 remote compute execution slot minted SOLELY by
/// [`admit_and_seal_ucm_npkg_v3_via_spec_handle`].
///
/// Intentionally keeps private fields, zero `Default`, zero `Deserialize`, and zero `Clone`:
///
/// ```compile_fail,E0451
/// use noble_embed::spec_hotswap::{RevocableInMemoryExecPort, SpecHandle};
/// use noble_iroh_store::ucm_remote_compute::AdmittedRemoteComputeSlot;
/// fn forge(handle: SpecHandle, mem: RevocableInMemoryExecPort) -> AdmittedRemoteComputeSlot {
///     AdmittedRemoteComputeSlot {
///         handle,
///         mem,
///         wx_generation: 1,
///         wx_epoch: 1,
///         rx_vaddr: 0,
///         npkg_blake3: [0u8; 32],
///         artifact_blake3: [0u8; 32],
///         exec_text_blake3: [0u8; 32],
///         admitted_npkg_bytes: Vec::new(),
///         replayed_symbol_count: 1,
///         execution_admitted: true,
///         fuel_bound: 100,
///         max_stack_bytes: 64,
///     }
/// }
/// ```
pub struct AdmittedRemoteComputeSlot {
    handle: SpecHandle,
    mem: RevocableInMemoryExecPort,
    wx_generation: u64,
    wx_epoch: u64,
    rx_vaddr: u64,
    npkg_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    admitted_npkg_bytes: Vec<u8>,
    replayed_symbol_count: usize,
    execution_admitted: bool,
    fuel_bound: u64,
    max_stack_bytes: u64,
}

impl AdmittedRemoteComputeSlot {
    #[must_use]
    pub const fn wx_generation(&self) -> u64 {
        self.wx_generation
    }

    #[must_use]
    pub const fn wx_epoch(&self) -> u64 {
        self.wx_epoch
    }

    #[must_use]
    pub const fn rx_vaddr(&self) -> u64 {
        self.rx_vaddr
    }

    #[must_use]
    pub const fn npkg_blake3(&self) -> &[u8; 32] {
        &self.npkg_blake3
    }

    #[must_use]
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    #[must_use]
    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    #[must_use]
    pub fn admitted_npkg_bytes(&self) -> &[u8] {
        &self.admitted_npkg_bytes
    }

    #[must_use]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    #[must_use]
    pub const fn fuel_bound(&self) -> u64 {
        self.fuel_bound
    }

    #[must_use]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    /// Effective step fuel ceiling bounded by BOTH `self.fuel_bound` and the active
    /// `SpecHandle` contract `max_insn_bound`.
    #[must_use]
    pub fn effective_fuel_bound(&self) -> u64 {
        self.fuel_bound
            .min(self.handle.active_callee_contract().max_insn_bound)
    }

    #[must_use]
    pub const fn spec_id(&self) -> FrozenSpecId {
        self.handle.spec_id()
    }

    #[must_use]
    pub fn active_rx_region_count(&self) -> usize {
        self.mem.active_rx_region_count()
    }

    #[must_use]
    pub fn revoked_rx_region_count(&self) -> usize {
        self.mem.revoked_rx_region_count()
    }

    /// Execute deterministic compute steps `[from_step..to_step)` strictly inside
    /// `SpecHandle::execute` (enforcing Verus `wx_can_execute`, `admitted()`, and
    /// `effective_fuel_bound()`).
    pub fn execute_steps(
        &self,
        dag_root: &[u8; 32],
        from_step: u64,
        to_step: u64,
        init_acc0: u64,
        init_acc1: u64,
    ) -> Result<(u64, u64), String> {
        self.execute_steps_with_cancel(dag_root, from_step, to_step, init_acc0, init_acc1, None)
    }

    fn execute_steps_with_cancel(
        &self,
        dag_root: &[u8; 32],
        from_step: u64,
        to_step: u64,
        init_acc0: u64,
        init_acc1: u64,
        cancelled: Option<&AtomicBool>,
    ) -> Result<(u64, u64), String> {
        let fuel_bound = self.effective_fuel_bound();
        let inner = self
            .handle
            .execute(|view| {
                execute_deterministic_compute_steps_inner(
                    &StepExecParams {
                        spec_id: view.spec_id.as_bytes(),
                        dag_root,
                        from_step,
                        to_step,
                        init_acc0,
                        init_acc1,
                        fuel_bound,
                    },
                    cancelled,
                )
            })
            .map_err(|e| e.to_string())?;
        inner
    }

    /// Hot-swap this admitted slot to a newer `.npkg` v3 over a 4 KiB Bao stream via
    /// `SpecHandle::hotswap_from_bao_stream`, enforcing identity preservation and
    /// non-widening fuel/stack ceilings while revoking the previous RX region.
    pub fn upgrade_bao_stream(
        &mut self,
        expected_bao_root: &[u8; 32],
        bao_stream: &BaoEncodedStream,
        bundle: &RemoteComputeAdmissionBundle<'_>,
    ) -> Result<SpecHotSwapReceipt, String> {
        validate_upgrade_bundle_non_widening(self, bundle)?;
        let spec_stream = bao_stream_to_spec_stream(bao_stream);
        let new_npkg_bytes = verify_bao_stream_4k_incremental(expected_bao_root, &spec_stream)
            .map_err(|e| e.to_string())?;
        let receipt = self
            .handle
            .hotswap_from_bao_stream(
                &mut self.mem,
                expected_bao_root,
                &spec_stream,
                bundle.callee_contract.clone(),
                &bundle.v3_auth,
                &bundle.policy,
            )
            .map_err(|e| e.to_string())?;
        self.wx_generation = self.handle.generation();
        self.wx_epoch = self.handle.wx_epoch();
        self.rx_vaddr = self.handle.active_wx_slot().base_vaddr();
        self.npkg_blake3 = *self.handle.active_binding().npkg_blake3();
        self.artifact_blake3 = *self.handle.active_binding().artifact_blake3();
        self.exec_text_blake3 = *self.handle.active_binding().exec_text_blake3();
        self.admitted_npkg_bytes = new_npkg_bytes;
        self.replayed_symbol_count = self.handle.active_binding().replayed_symbol_count();
        self.execution_admitted = self.handle.active_binding().admitted();
        self.fuel_bound = bundle.fuel_bound;
        self.max_stack_bytes = bundle.max_stack_bytes;
        Ok(receipt)
    }
}

fn validate_upgrade_bundle_non_widening(
    slot: &AdmittedRemoteComputeSlot,
    bundle: &RemoteComputeAdmissionBundle<'_>,
) -> Result<(), String> {
    if !ct_root_eq(
        bundle.expected_spec_id.as_bytes(),
        slot.handle.spec_id().as_bytes(),
    ) {
        return Err(format!(
            "{E_SPEC_HOTSWAP_SPEC_ID_MISMATCH}: upgrade bundle spec_id disagrees with active handle"
        ));
    }
    if !ct_root_eq(&bundle.expected_contract_id, slot.handle.contract_id()) {
        return Err(format!(
            "{E_SPEC_HOTSWAP_CONTRACT_MISMATCH}: upgrade bundle contract_id disagrees with active handle"
        ));
    }
    if !ct_root_eq(&bundle.expected_abi_id, slot.handle.abi_id()) {
        return Err(format!(
            "{E_SPEC_HOTSWAP_ABI_MISMATCH}: upgrade bundle abi_id disagrees with active handle"
        ));
    }
    if bundle.fuel_bound > slot.fuel_bound {
        return Err(format!(
            "{E_SPEC_HOTSWAP_FUEL_WIDENED}: upgrade fuel_bound {} > active {}",
            bundle.fuel_bound, slot.fuel_bound
        ));
    }
    if bundle.max_stack_bytes > slot.max_stack_bytes {
        return Err(format!(
            "{E_SPEC_HOTSWAP_STACK_WIDENED}: upgrade max_stack_bytes {} > active {}",
            bundle.max_stack_bytes, slot.max_stack_bytes
        ));
    }
    if bundle.callee_contract.max_stack_bytes > bundle.max_stack_bytes {
        return Err(format!(
            "{E_COMPUTE_STACK_EXCEEDED}: contract max_stack_bytes {} > bundle ceiling {}",
            bundle.callee_contract.max_stack_bytes, bundle.max_stack_bytes
        ));
    }
    if bundle.callee_contract.max_insn_bound > bundle.fuel_bound {
        return Err(format!(
            "{E_COMPUTE_FUEL_EXCEEDED}: contract max_insn_bound {} > bundle fuel_bound {}",
            bundle.callee_contract.max_insn_bound, bundle.fuel_bound
        ));
    }
    Ok(())
}

/// Convert a wire [`BaoEncodedStream`] into a `noble-embed` [`SpecBaoStream`].
#[must_use]
pub fn bao_stream_to_spec_stream(stream: &BaoEncodedStream) -> SpecBaoStream {
    let BaoEncodedStream {
        root_hash,
        total_len,
        chunk_count,
        packets,
    } = stream;
    SpecBaoStream {
        root_hash: *root_hash,
        total_len: *total_len,
        chunk_count: *chunk_count,
        packets: packets
            .iter()
            .map(|p| SpecBaoChunkPacket {
                chunk_index: p.chunk_index,
                data: p.data.clone(),
                auth_path: p.auth_path.clone(),
            })
            .collect(),
    }
}

/// Parse a bounded JSON-encoded 4 KiB [`BaoEncodedStream`], rejecting duplicate keys
/// and enforcing exact packet-count and chunk-count bounds before stream allocation.
pub fn parse_bao_stream_json(bao_json: &str) -> Result<BaoEncodedStream, String> {
    if bao_json.len() > MAX_COMPUTE_WIRE_REQ_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: Bao JSON {} bytes exceeds cap {}",
            bao_json.len(),
            MAX_COMPUTE_WIRE_REQ_BYTES
        ));
    }
    reject_duplicate_json_keys(bao_json.as_bytes()).map_err(|e| e.to_string())?;
    let stream: BaoEncodedStream = serde_json::from_str(bao_json)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: malformed Bao stream JSON: {e}"))?;
    if stream.total_len > (MAX_BUNDLE_BYTES as u64) {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: Bao stream total_len {} exceeds {MAX_BUNDLE_BYTES}",
            stream.total_len
        ));
    }
    let expected_chunks = chunk_count_for_len(stream.total_len);
    if stream.chunk_count != expected_chunks {
        return Err(format!(
            "{E_BAO_LENGTH_MISMATCH}: Bao stream chunk_count {} != expected {expected_chunks}",
            stream.chunk_count
        ));
    }
    if (stream.packets.len() as u64) != expected_chunks {
        return Err(format!(
            "{E_BAO_LENGTH_MISMATCH}: Bao stream packets.len() {} != expected {expected_chunks}",
            stream.packets.len()
        ));
    }
    Ok(stream)
}

/// Verify a 4 KiB Bao-encoded `.npkg` v3 stream incrementally, then admit & W^X-seal it strictly
/// through registered Gate-17 `noble_embed::spec_hotswap::SpecHandle` + `RevocableInMemoryExecPort`.
pub fn admit_and_seal_ucm_npkg_v3_via_spec_handle(
    expected_bao_root: &[u8; 32],
    bao_stream: &BaoEncodedStream,
    bundle: &RemoteComputeAdmissionBundle<'_>,
) -> Result<AdmittedRemoteComputeSlot, String> {
    if bundle.callee_contract.max_stack_bytes > bundle.max_stack_bytes {
        return Err(format!(
            "{E_COMPUTE_STACK_EXCEEDED}: contract max_stack_bytes {} > bundle ceiling {}",
            bundle.callee_contract.max_stack_bytes, bundle.max_stack_bytes
        ));
    }
    if bundle.callee_contract.max_insn_bound > bundle.fuel_bound {
        return Err(format!(
            "{E_COMPUTE_FUEL_EXCEEDED}: contract max_insn_bound {} > bundle fuel_bound {}",
            bundle.callee_contract.max_insn_bound, bundle.fuel_bound
        ));
    }

    let spec_stream = bao_stream_to_spec_stream(bao_stream);
    let npkg_bytes = verify_bao_stream_4k_incremental(expected_bao_root, &spec_stream)
        .map_err(|e| e.to_string())?;

    let mut mem = RevocableInMemoryExecPort::new(MAX_REMOTE_EXEC_MEM_BYTES);
    let handle = SpecHandle::bind_initial(
        &mut mem,
        bundle.expected_spec_id,
        bundle.expected_contract_id,
        bundle.expected_abi_id,
        &npkg_bytes,
        bundle.callee_contract.clone(),
        &bundle.v3_auth,
        &bundle.policy,
    )
    .map_err(|e| e.to_string())?;

    let binding = handle.active_binding();
    if !binding.admitted() || !binding.spec_verified() {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: SpecHandle binding did not achieve Gate-17 admission"
        ));
    }

    let wx_generation = handle.generation();
    let wx_epoch = handle.wx_epoch();
    let rx_vaddr = handle.active_wx_slot().base_vaddr();
    let npkg_blake3 = *binding.npkg_blake3();
    let artifact_blake3 = *binding.artifact_blake3();
    let exec_text_blake3 = *binding.exec_text_blake3();
    let replayed_symbol_count = binding.replayed_symbol_count();

    Ok(AdmittedRemoteComputeSlot {
        handle,
        mem,
        wx_generation,
        wx_epoch,
        rx_vaddr,
        npkg_blake3,
        artifact_blake3,
        exec_text_blake3,
        admitted_npkg_bytes: npkg_bytes,
        replayed_symbol_count,
        execution_admitted: true,
        fuel_bound: bundle.fuel_bound,
        max_stack_bytes: bundle.max_stack_bytes,
    })
}

// ---------------------------------------------------------------------------
// Pluggable Safe Hexagonal Native RX Execution Port
// ---------------------------------------------------------------------------

/// Verified execution report returned by a [`RemoteNativeExecBridge`] after running a
/// Gate-17 `SpecHandle`-admitted `.npkg` v3 payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RemoteNativeExecOutcome {
    pub observed_exec_text_blake3: [u8; 32],
    pub execution_digest_hex: String,
    pub steps_executed: u64,
}

/// Safe (`#![forbid(unsafe_code)]`) hexagonal execution port invoked strictly AFTER
/// Gate-17 `SpecHandle` verification succeeds on an inbound `.npkg` v3 container.
pub trait RemoteNativeExecBridge: Send + Sync {
    /// Honest backend identifier propagated into `TeleportResumeAck::wx_backend`.
    fn wx_backend_id(&self) -> &'static str;

    /// Honest native-OS RX disclosure propagated into `TeleportResumeAck::native_rx_invoked`.
    fn is_native_os_rx(&self) -> bool;

    /// Execute an already Gate-17 `SpecHandle`-admitted `.npkg` v3 package.
    fn execute_admitted_npkg(
        &self,
        npkg_bytes: &[u8],
        expected_exec_text_blake3: &[u8; 32],
        step_delta: u64,
    ) -> Result<RemoteNativeExecOutcome, CoreError>;
}

// ---------------------------------------------------------------------------
// Wire Protocol, Loopback WAN Guard, & Digest Helpers
// ---------------------------------------------------------------------------

/// Gate-5 loopback WAN guard: reject any peer address with zero transport addresses,
/// relay URLs, custom addresses, or any non-loopback IP address fail-fast.
pub fn validate_loopback_peer_addr(peer_addr: &EndpointAddr) -> Result<(), String> {
    if peer_addr.addrs.is_empty() {
        return Err(format!(
            "{E_COMPUTE_NON_LOOPBACK_PEER}: remote compute requires at least one loopback IP"
        ));
    }
    for addr in &peer_addr.addrs {
        match addr {
            TransportAddr::Ip(sa) if sa.ip().is_loopback() && sa.port() != 0 => {}
            TransportAddr::Ip(sa) => {
                return Err(format!(
                    "{E_COMPUTE_NON_LOOPBACK_PEER}: remote compute refuses non-loopback or \
                     port-0 peer `{sa}`"
                ));
            }
            TransportAddr::Relay(_) => {
                return Err(format!(
                    "{E_COMPUTE_NON_LOOPBACK_PEER}: remote compute refuses peer address carrying \
                     relay URLs"
                ));
            }
            TransportAddr::Custom(_) => {
                return Err(format!(
                    "{E_COMPUTE_NON_LOOPBACK_PEER}: remote compute refuses custom transport \
                     addresses"
                ));
            }
            other => {
                return Err(format!(
                    "{E_COMPUTE_NON_LOOPBACK_PEER}: remote compute refuses unsupported transport \
                     address `{other:?}`"
                ));
            }
        }
    }
    Ok(())
}

/// Request envelope sent over `NOBLE_UCM_COMPUTE_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum UcmComputeWireRequest {
    TeleportContinuation {
        branch: String,
        term_path: String,
        token_hex: String,
        npkg_bao_json: String,
        target_steps: u64,
    },
}

/// Digested response returned after Gate-17 admission, linear continuation consumption, and execution.
///
/// Explicitly discloses the honest execution backend (`wx_backend`, `native_rx_invoked`,
/// `step_transition_kind`) and binds every field into keyed BLAKE3 `result_blake3`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeleportResumeAck {
    pub branch: String,
    pub term_path: String,
    pub resumed_from_step: u64,
    pub completed_step: u64,
    pub final_acc0: u64,
    pub final_acc1: u64,
    pub wx_generation: u64,
    pub wx_epoch: u64,
    pub rx_vaddr: u64,
    pub npkg_blake3_hex: String,
    pub artifact_blake3_hex: String,
    pub replayed_symbol_count: usize,
    pub gate17_admitted: bool,
    pub wx_backend: String,
    pub native_rx_invoked: bool,
    pub native_execution_digest_hex: Option<String>,
    pub step_transition_kind: String,
    pub result_blake3: String,
}

/// Response envelope returned over `NOBLE_UCM_COMPUTE_ALPN` QUIC bi-streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum UcmComputeWireResponse {
    TeleportResumeAck(TeleportResumeAck),
}

/// Inputs bound into keyed [`compute_teleport_ack_digest`].
pub struct TeleportAckDigestInputs<'a> {
    pub mac_key: &'a [u8; 32],
    pub spec_id: &'a [u8; 32],
    pub dag_root: &'a [u8; 32],
    pub nonce: u64,
    pub branch: &'a str,
    pub term_path: &'a str,
    pub resumed_from_step: u64,
    pub completed_step: u64,
    pub final_acc0: u64,
    pub final_acc1: u64,
    pub wx_generation: u64,
    pub wx_epoch: u64,
    pub rx_vaddr: u64,
    pub npkg_blake3: &'a [u8; 32],
    pub artifact_blake3: &'a [u8; 32],
    pub replayed_symbol_count: usize,
    pub gate17_admitted: bool,
    pub wx_backend: &'a str,
    pub native_rx_invoked: bool,
    pub native_execution_digest: Option<&'a [u8; 32]>,
    pub step_transition_kind: &'a str,
}

/// Compute the canonical keyed domain-separated BLAKE3 MAC digest over a [`TeleportResumeAck`].
#[must_use]
pub fn compute_teleport_ack_digest(inputs: &TeleportAckDigestInputs<'_>) -> Blake3Hex32 {
    let TeleportAckDigestInputs {
        mac_key,
        spec_id,
        dag_root,
        nonce,
        branch,
        term_path,
        resumed_from_step,
        completed_step,
        final_acc0,
        final_acc1,
        wx_generation,
        wx_epoch,
        rx_vaddr,
        npkg_blake3,
        artifact_blake3,
        replayed_symbol_count,
        gate17_admitted,
        wx_backend,
        native_rx_invoked,
        native_execution_digest,
        step_transition_kind,
    } = inputs;
    let mut hasher = blake3::Hasher::new_keyed(mac_key);
    hasher.update(COMPUTE_ACK_DOMAIN);
    hasher.update(*spec_id);
    hasher.update(*dag_root);
    hasher.update(&nonce.to_le_bytes());
    hasher.update(&(branch.len() as u64).to_le_bytes());
    hasher.update(branch.as_bytes());
    hasher.update(&(term_path.len() as u64).to_le_bytes());
    hasher.update(term_path.as_bytes());
    hasher.update(&resumed_from_step.to_le_bytes());
    hasher.update(&completed_step.to_le_bytes());
    hasher.update(&final_acc0.to_le_bytes());
    hasher.update(&final_acc1.to_le_bytes());
    hasher.update(&wx_generation.to_le_bytes());
    hasher.update(&wx_epoch.to_le_bytes());
    hasher.update(&rx_vaddr.to_le_bytes());
    hasher.update(*npkg_blake3);
    hasher.update(*artifact_blake3);
    hasher.update(&(*replayed_symbol_count as u64).to_le_bytes());
    hasher.update(&[u8::from(*gate17_admitted)]);
    hasher.update(&(wx_backend.len() as u64).to_le_bytes());
    hasher.update(wx_backend.as_bytes());
    hasher.update(&[u8::from(*native_rx_invoked)]);
    match native_execution_digest {
        Some(exec_digest) => {
            hasher.update(&[1u8]);
            hasher.update(*exec_digest);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    hasher.update(&(step_transition_kind.len() as u64).to_le_bytes());
    hasher.update(step_transition_kind.as_bytes());
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

// ---------------------------------------------------------------------------
// Live 2-Peer Iroh QUIC Continuation Teleport Server & Client (`IrohUcmComputePeer`)
// ---------------------------------------------------------------------------

fn live_source_allows_peer(lock: &Arc<RwLock<BTreeSet<EndpointId>>>, peer_id: &EndpointId) -> bool {
    match lock.read() {
        Ok(guard) => guard.contains(peer_id),
        Err(_) => false,
    }
}

/// Live Iroh QUIC peer serving Gate-17 verified remote compute and 64-byte linear
/// continuation teleport over `NOBLE_UCM_COMPUTE_ALPN` (strictly loopback-only by default,
/// with explicit opt-in [`TransportBindProfile::AuthenticatedBind`]).
#[derive(Clone)]
pub struct IrohUcmComputePeer {
    endpoint: Endpoint,
    policy: Arc<OwnedRemoteComputePolicy>,
    bind_profile: Arc<TransportBindProfile>,
    allowed_peers: LiveAllowedPeers,
    live_source_peers: Arc<RwLock<BTreeSet<EndpointId>>>,
    native_exec_bridge: Option<Arc<dyn RemoteNativeExecBridge>>,
    cont_table: Arc<Mutex<LinearContinuationTable>>,
    admitted_count: Arc<AtomicUsize>,
    rejected_count: Arc<AtomicUsize>,
    served_requests: Arc<AtomicU64>,
}

struct ComputeAcceptShared {
    policy: Arc<OwnedRemoteComputePolicy>,
    allowed_peers: LiveAllowedPeers,
    live_source_peers: Arc<RwLock<BTreeSet<EndpointId>>>,
    native_exec_bridge: Option<Arc<dyn RemoteNativeExecBridge>>,
    cont_table: Arc<Mutex<LinearContinuationTable>>,
    admitted_count: Arc<AtomicUsize>,
    rejected_count: Arc<AtomicUsize>,
    served_requests: Arc<AtomicU64>,
    reserved_requests: Arc<AtomicUsize>,
    stream_sem: Arc<Semaphore>,
    peer_conn_limiter: PerPeerStreamLimiter,
    peer_limiter: PerPeerStreamLimiter,
    max_requests: Option<usize>,
}

struct ComputeStreamPermits {
    _stream_permit: OwnedSemaphorePermit,
    _peer_guard: PerPeerStreamGuard,
}

impl IrohUcmComputePeer {
    /// Bind a loopback-only Iroh QUIC compute peer pinned to consumer `policy`.
    pub async fn bind_loopback(policy: OwnedRemoteComputePolicy) -> Result<Self, String> {
        Self::bind_loopback_with_key(policy, None).await
    }

    /// Bind a loopback-only Iroh QUIC compute peer with an optional explicit Ed25519 `SecretKey`.
    pub async fn bind_loopback_with_key(
        policy: OwnedRemoteComputePolicy,
        secret_key: Option<SecretKey>,
    ) -> Result<Self, String> {
        Self::bind_with_profile(policy, secret_key, TransportBindProfile::LoopbackOnly).await
    }

    /// Bind an Iroh QUIC compute peer under an explicit [`TransportBindProfile`]
    /// (`LoopbackOnly` or opt-in `AuthenticatedBind` requiring persisted key + allowlist).
    pub async fn bind_with_profile(
        policy: OwnedRemoteComputePolicy,
        secret_key: Option<SecretKey>,
        profile: TransportBindProfile,
    ) -> Result<Self, String> {
        let endpoint =
            bind_endpoint_with_profile(vec![NOBLE_UCM_COMPUTE_ALPN.to_vec()], secret_key, &profile)
                .await
                .map_err(|e| e.to_string())?;
        let allowed_peers = init_live_allowed_peers(&profile);
        let live_source_peers = Arc::new(RwLock::new(policy.allowed_source_peers.clone()));
        Ok(Self {
            endpoint,
            policy: Arc::new(policy),
            bind_profile: Arc::new(profile),
            allowed_peers,
            live_source_peers,
            native_exec_bridge: None,
            cont_table: Arc::new(Mutex::new(LinearContinuationTable::new())),
            admitted_count: Arc::new(AtomicUsize::new(0)),
            rejected_count: Arc::new(AtomicUsize::new(0)),
            served_requests: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Atomically replace BOTH the active transport peer allowlist AND `live_source_peers` on an
    /// `AuthenticatedBind` compute peer for zero-downtime key rotation.
    ///
    /// Fails closed with `E_TRANSPORT_AUTH_REQUIRED` if the peer is `LoopbackOnly` or `next`
    /// is empty.
    pub fn reload_allowed_peers(&self, next: BTreeSet<EndpointId>) -> Result<(), CoreError> {
        let Some(ref transport_lock) = self.allowed_peers else {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires AuthenticatedBind"
            )));
        };
        if next.is_empty() {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires a non-empty allowlist"
            )));
        }
        let mut transport_guard = transport_lock.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: allowed_peers lock poisoned"
            ))
        })?;
        let mut source_guard = self.live_source_peers.write().map_err(|_| {
            CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: live_source_peers lock poisoned"
            ))
        })?;
        *transport_guard = next.clone();
        *source_guard = next;
        Ok(())
    }

    /// Attach a pluggable safe [`RemoteNativeExecBridge`] invoked strictly AFTER Gate-17
    /// `SpecHandle` verification succeeds on an inbound `.npkg` v3 payload.
    #[must_use]
    pub fn with_native_exec_bridge(mut self, bridge: Arc<dyn RemoteNativeExecBridge>) -> Self {
        self.native_exec_bridge = Some(bridge);
        self
    }

    /// Return a live up-to-date [`TransportBindProfile`] snapshot reflecting rotated allowlists.
    #[must_use]
    pub fn bind_profile(&self) -> TransportBindProfile {
        live_bind_profile_snapshot(&self.bind_profile, &self.allowed_peers)
    }

    #[must_use]
    pub fn endpoint_addr(&self) -> EndpointAddr {
        self.endpoint.addr()
    }

    #[must_use]
    pub fn endpoint_id(&self) -> EndpointId {
        self.endpoint.id()
    }

    #[must_use]
    pub fn served_requests(&self) -> u64 {
        self.served_requests.load(Ordering::Acquire)
    }

    #[must_use]
    pub fn admitted_count(&self) -> usize {
        self.admitted_count.load(Ordering::Acquire)
    }

    #[must_use]
    pub fn rejected_count(&self) -> usize {
        self.rejected_count.load(Ordering::Acquire)
    }

    /// Number of continuations tracked in this peer's linear consumption table.
    pub fn tracked_continuations(&self) -> Result<usize, String> {
        let guard = self
            .cont_table
            .lock()
            .map_err(|_| "continuation table lock poisoned".to_string())?;
        Ok(guard.len())
    }

    /// Suspend a local execution on this peer and mint a 64-byte [`LinearContinuationToken`].
    pub fn suspend_local(
        &self,
        isa_origin: ContinuationIsaTag,
        step_index: u64,
        acc0: u64,
        acc1: u64,
        nonce: u64,
    ) -> Result<LinearContinuationToken, String> {
        let mut guard = self
            .cont_table
            .lock()
            .map_err(|_| "continuation table lock poisoned".to_string())?;
        let binding = self.policy.continuation_binding();
        guard.suspend(&binding, isa_origin, step_index, acc0, acc1, nonce)
    }

    /// Attempt to consume and resume a 64-byte token locally on this peer.
    /// Fails closed with `E_CONT_ALREADY_CONSUMED` if already teleported or consumed.
    pub fn resume_local(
        &self,
        token_bytes: &[u8; LINEAR_CONT_TOKEN_BYTES],
    ) -> Result<ResumedContinuation, String> {
        let mut guard = self
            .cont_table
            .lock()
            .map_err(|_| "continuation table lock poisoned".to_string())?;
        let binding = self.policy.continuation_binding();
        guard.consume_and_resume(token_bytes, &binding)
    }

    /// Teleport a locally suspended 64-byte linear continuation + 4 KiB Bao `.npkg` v3 stream
    /// over live loopback Iroh QUIC to `target_peer_addr`.
    ///
    /// Performs ALL pre-burn validations (loopback address, policy branch/term match, step
    /// monotonicity, effective fuel bound, Bao root + integrity check, wire size cap) BEFORE
    /// transitioning the local token `Suspended -> Teleported` (zero split-brain).
    pub async fn teleport_continuation_to_peer(
        &self,
        target_peer_addr: EndpointAddr,
        branch_raw: &str,
        term_path_raw: &str,
        token: LinearContinuationToken,
        npkg_bao_json: &str,
        target_steps: u64,
    ) -> Result<TeleportResumeAck, String> {
        validate_target_peer_for_live_compute_profile(
            &target_peer_addr,
            self.bind_profile.as_ref(),
            &self.allowed_peers,
        )?;
        let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
        let term_path = UcmPath::parse(term_path_raw).map_err(|e| e.to_string())?;
        verify_policy_branch_and_term(&self.policy, &branch, &term_path)?;

        let token_step = token.step_index();
        let token_nonce = token.nonce();
        let effective_fuel_bound = self
            .policy
            .fuel_bound
            .min(self.policy.callee_contract.max_insn_bound);
        validate_step_range(token_step, target_steps, effective_fuel_bound)?;

        let bao_stream = parse_bao_stream_json(npkg_bao_json)?;
        verify_pinned_bao_root(&bao_stream.root_hash, &self.policy.expected_bao_root)?;
        let spec_stream = bao_stream_to_spec_stream(&bao_stream);
        let npkg_bytes =
            verify_bao_stream_4k_incremental(&self.policy.expected_bao_root, &spec_stream)
                .map_err(|e| e.to_string())?;
        let expected_npkg_blake3 = *blake3::hash(&npkg_bytes).as_bytes();

        let req = UcmComputeWireRequest::TeleportContinuation {
            branch: branch.as_str().to_string(),
            term_path: term_path.as_str().to_string(),
            token_hex: token.to_hex(),
            npkg_bao_json: npkg_bao_json.to_string(),
            target_steps,
        };
        let req_bytes = encode_bounded_compute_request(&req)?;

        {
            let mut guard = self
                .cont_table
                .lock()
                .map_err(|_| "continuation table lock poisoned".to_string())?;
            let binding = self.policy.continuation_binding();
            guard.mark_teleported(token, &binding)?;
        }

        let ack =
            send_teleport_bytes_via_endpoint(&self.endpoint, target_peer_addr, &req_bytes).await?;
        verify_teleport_ack_fields(
            &ack,
            &self.policy,
            &TeleportAckExpectation {
                branch: branch.as_str(),
                term_path: term_path.as_str(),
                token_step_index: token_step,
                token_nonce,
                target_steps,
                expected_npkg_blake3: &expected_npkg_blake3,
            },
        )?;
        Ok(ack)
    }

    /// Spawn an unbounded background QUIC accept loop with strict connection/stream/timeout caps.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        self.spawn_accept_loop_bounded(None)
    }

    /// Spawn a background QUIC accept loop exiting cleanly after `max_requests` bi-streams.
    pub fn spawn_accept_loop_bounded(&self, max_requests: Option<usize>) -> JoinHandle<()> {
        let endpoint = self.endpoint.clone();
        let ctx = Arc::new(ComputeAcceptShared {
            policy: Arc::clone(&self.policy),
            allowed_peers: self.allowed_peers.clone(),
            live_source_peers: Arc::clone(&self.live_source_peers),
            native_exec_bridge: self.native_exec_bridge.clone(),
            cont_table: Arc::clone(&self.cont_table),
            admitted_count: Arc::clone(&self.admitted_count),
            rejected_count: Arc::clone(&self.rejected_count),
            served_requests: Arc::clone(&self.served_requests),
            reserved_requests: Arc::new(AtomicUsize::new(0)),
            stream_sem: Arc::new(Semaphore::new(MAX_PEER_NODE_CONCURRENT_STREAMS)),
            peer_conn_limiter: PerPeerStreamLimiter::new(
                MAX_CONCURRENT_CONNS_PER_PEER,
                MAX_COMPUTE_TRACKED_STREAM_PEERS,
            ),
            peer_limiter: PerPeerStreamLimiter::new(
                MAX_STREAMS_PER_PEER,
                MAX_COMPUTE_TRACKED_STREAM_PEERS,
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
                    serve_compute_connection(incoming, ctx_conn, tx_conn, rx_conn).await;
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

/// Send a raw [`UcmComputeWireRequest`] over a fresh loopback Iroh QUIC endpoint to `target_peer_addr`.
///
/// Enforces Gate-5 loopback validation fail-fast before binding any socket.
pub async fn send_raw_teleport_request_over_quic(
    target_peer_addr: EndpointAddr,
    req: &UcmComputeWireRequest,
) -> Result<TeleportResumeAck, String> {
    send_raw_teleport_request_over_quic_with_key(target_peer_addr, None, req).await
}

/// Send a raw [`UcmComputeWireRequest`] over a loopback Iroh QUIC endpoint bound with an
/// explicit optional Ed25519 `SecretKey` (so authorized peer identities can be presented).
pub async fn send_raw_teleport_request_over_quic_with_key(
    target_peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    req: &UcmComputeWireRequest,
) -> Result<TeleportResumeAck, String> {
    validate_loopback_peer_addr(&target_peer_addr)?;
    send_raw_teleport_request_over_quic_with_profile(
        target_peer_addr,
        secret_key,
        &TransportBindProfile::LoopbackOnly,
        req,
    )
    .await
}

fn validate_target_peer_for_live_compute_profile(
    target_peer_addr: &EndpointAddr,
    profile: &TransportBindProfile,
    live_allowed: &LiveAllowedPeers,
) -> Result<(), String> {
    match (profile, live_allowed) {
        (TransportBindProfile::LoopbackOnly, _) => validate_loopback_peer_addr(target_peer_addr),
        (
            TransportBindProfile::AuthenticatedBind {
                bind_addr,
                allowed_peers: _,
            },
            Some(lock),
        ) => {
            let current = lock
                .read()
                .map_err(|_| "allowed_peers lock poisoned".to_string())?
                .clone();
            let live_profile = TransportBindProfile::AuthenticatedBind {
                bind_addr: *bind_addr,
                allowed_peers: current,
            };
            validate_peer_addr_for_profile(target_peer_addr, &live_profile)
                .map_err(|e| e.to_string())
        }
        (
            TransportBindProfile::AuthenticatedRelayBind {
                bind_addr,
                allowed_peers: _,
                relay_url,
            },
            Some(lock),
        ) => {
            let current = lock
                .read()
                .map_err(|_| "allowed_peers lock poisoned".to_string())?
                .clone();
            let live_profile = TransportBindProfile::AuthenticatedRelayBind {
                bind_addr: *bind_addr,
                allowed_peers: current,
                relay_url: relay_url.clone(),
            };
            validate_peer_addr_for_profile(target_peer_addr, &live_profile)
                .map_err(|e| e.to_string())
        }
        (
            TransportBindProfile::AuthenticatedBind {
                bind_addr: _,
                allowed_peers: _,
            }
            | TransportBindProfile::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers: _,
                relay_url: _,
            },
            None,
        ) => validate_peer_addr_for_profile(target_peer_addr, profile).map_err(|e| e.to_string()),
    }
}

fn validate_target_peer_for_compute_profile(
    target_peer_addr: &EndpointAddr,
    profile: &TransportBindProfile,
) -> Result<(), String> {
    match profile {
        TransportBindProfile::LoopbackOnly => validate_loopback_peer_addr(target_peer_addr),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers: _,
        }
        | TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers: _,
            relay_url: _,
        } => validate_peer_addr_for_profile(target_peer_addr, profile).map_err(|e| e.to_string()),
    }
}

/// Send a raw [`UcmComputeWireRequest`] over an Iroh QUIC endpoint bound with an explicit
/// [`TransportBindProfile`] and optional persisted Ed25519 `SecretKey`.
pub async fn send_raw_teleport_request_over_quic_with_profile(
    target_peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
    req: &UcmComputeWireRequest,
) -> Result<TeleportResumeAck, String> {
    validate_target_peer_for_compute_profile(&target_peer_addr, profile)?;
    let req_bytes = encode_bounded_compute_request(req)?;
    let endpoint = bind_endpoint_with_profile(Vec::new(), secret_key, profile)
        .await
        .map_err(|e| e.to_string())?;
    let outcome = send_teleport_bytes_via_endpoint(&endpoint, target_peer_addr, &req_bytes).await;
    endpoint.close().await;
    outcome
}

fn encode_bounded_compute_request(req: &UcmComputeWireRequest) -> Result<Vec<u8>, String> {
    let req_bytes = serde_json::to_vec(req)
        .map_err(|e| format!("encode remote compute request failed: {e}"))?;
    if req_bytes.len() > MAX_COMPUTE_WIRE_REQ_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: outbound request {} bytes exceeds cap {}",
            req_bytes.len(),
            MAX_COMPUTE_WIRE_REQ_BYTES
        ));
    }
    Ok(req_bytes)
}

async fn send_teleport_bytes_via_endpoint(
    endpoint: &Endpoint,
    target_peer_addr: EndpointAddr,
    req_bytes: &[u8],
) -> Result<TeleportResumeAck, String> {
    let rpc_fut = async {
        let conn = endpoint
            .connect(target_peer_addr, NOBLE_UCM_COMPUTE_ALPN)
            .await
            .map_err(|e| format!("iroh compute connect failed: {}", format_error_chain(&e)))?;
        let (mut send, mut recv) = conn
            .open_bi()
            .await
            .map_err(|e| format!("iroh compute open_bi failed: {}", format_error_chain(&e)))?;
        write_frame(&mut send, COMPUTE_REQ_KIND_TELEPORT, req_bytes)
            .await
            .map_err(|e| e.to_string())?;
        let (status, payload) = read_bounded_payload(&mut recv, MAX_COMPUTE_WIRE_RESP_BYTES)
            .await
            .map_err(|e| e.to_string())?;
        conn.close(0u32.into(), b"done");

        if status != COMPUTE_RESP_STATUS_OK {
            let msg = String::from_utf8_lossy(&payload).into_owned();
            return Err(format!("remote compute peer rejected teleport: {msg}"));
        }
        reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
        let resp: UcmComputeWireResponse = serde_json::from_slice(&payload)
            .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: malformed response JSON: {e}"))?;
        match resp {
            UcmComputeWireResponse::TeleportResumeAck(ack) => Ok(ack),
        }
    };

    tokio::time::timeout(COMPUTE_STREAM_TIMEOUT, rpc_fut)
        .await
        .map_err(|_| "remote compute QUIC teleport RPC timed out".to_string())?
}

struct TeleportAckExpectation<'a> {
    branch: &'a str,
    term_path: &'a str,
    token_step_index: u64,
    token_nonce: u64,
    target_steps: u64,
    expected_npkg_blake3: &'a [u8; 32],
}

fn verify_teleport_ack_backend(
    ack: &TeleportResumeAck,
    expected_backend: &ExpectedComputeBackend,
) -> Result<(), String> {
    if ack.wx_backend.is_empty()
        || ack.wx_backend.len() > 128
        || !ack.wx_backend.bytes().all(|b| b.is_ascii_graphic())
        || ack.step_transition_kind != REMOTE_COMPUTE_STEP_TRANSITION_KIND
    {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck backend disclosure mismatch"
        ));
    }
    let backend_ok = match expected_backend {
        ExpectedComputeBackend::SimulatedOnly => {
            !ack.native_rx_invoked
                && ack.wx_backend == REMOTE_COMPUTE_WX_BACKEND
                && ack.native_execution_digest_hex.is_none()
        }
        ExpectedComputeBackend::DaemonAdmitOnly { backend_id } => {
            !ack.native_rx_invoked
                && ack.wx_backend == *backend_id
                && ack.wx_backend != REMOTE_COMPUTE_WX_BACKEND
                && ack.native_execution_digest_hex.is_some()
        }
        ExpectedComputeBackend::NativeRx { backend_id } => {
            ack.native_rx_invoked
                && ack.wx_backend == *backend_id
                && ack.wx_backend != REMOTE_COMPUTE_WX_BACKEND
                && ack.native_execution_digest_hex.is_some()
        }
        ExpectedComputeBackend::AnyHonest => {
            if ack.wx_backend == REMOTE_COMPUTE_WX_BACKEND {
                !ack.native_rx_invoked && ack.native_execution_digest_hex.is_none()
            } else {
                ack.native_execution_digest_hex.is_some()
            }
        }
    };
    if !backend_ok {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck backend `{}` (native_rx_invoked={}) \
             violates consumer expected_backend policy",
            ack.wx_backend, ack.native_rx_invoked
        ));
    }
    Ok(())
}

fn verify_teleport_ack_metadata(
    ack: &TeleportResumeAck,
    expected_backend: &ExpectedComputeBackend,
    expected: &TeleportAckExpectation<'_>,
) -> Result<(), String> {
    if !ack.gate17_admitted {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck reported gate17_admitted=false"
        ));
    }
    verify_teleport_ack_backend(ack, expected_backend)?;
    if ack.branch != expected.branch || ack.term_path != expected.term_path {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck branch/term mismatch"
        ));
    }
    if ack.resumed_from_step != expected.token_step_index
        || ack.completed_step != expected.target_steps
    {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck step range mismatch"
        ));
    }
    if ack.wx_generation < 1 || ack.wx_epoch < 1 || ack.replayed_symbol_count < 1 {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck W^X or replay metadata invalid"
        ));
    }
    Ok(())
}

fn parse_ack_native_exec_digest(ack: &TeleportResumeAck) -> Result<Option<Blake3Hex32>, String> {
    let is_simulated = ack.wx_backend == REMOTE_COMPUTE_WX_BACKEND;
    match (
        is_simulated,
        ack.native_rx_invoked,
        &ack.native_execution_digest_hex,
    ) {
        (true, false, None) => Ok(None),
        (false, _, Some(hex)) => Ok(Some(Blake3Hex32::parse_hex(hex).map_err(|e| {
            format!(
                "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck invalid \
                 native_execution_digest_hex: {e}"
            )
        })?)),
        (true, true, _) | (true, false, Some(_)) | (false, _, None) => Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck native_execution_digest_hex \
             presence disagrees with wx_backend/native_rx_invoked"
        )),
    }
}

fn verify_teleport_ack_fields(
    ack: &TeleportResumeAck,
    policy: &OwnedRemoteComputePolicy,
    expected: &TeleportAckExpectation<'_>,
) -> Result<(), String> {
    verify_teleport_ack_metadata(ack, &policy.expected_backend, expected)?;
    let native_exec_digest = parse_ack_native_exec_digest(ack)?;
    let npkg_digest = Blake3Hex32::parse_hex(&ack.npkg_blake3_hex).map_err(|e| e.to_string())?;
    if !ct_root_eq(npkg_digest.as_bytes(), expected.expected_npkg_blake3) {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck npkg_blake3_hex disagrees with sent .npkg"
        ));
    }
    let art_digest = Blake3Hex32::parse_hex(&ack.artifact_blake3_hex).map_err(|e| e.to_string())?;
    if let OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
        expected_spec_id: _,
        expected_exec_text_blake3: _,
        expected_artifact_blake3: Some(pinned_art),
    } = &policy.auth
    {
        if !ct_root_eq(art_digest.as_bytes(), pinned_art) {
            return Err(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck artifact_blake3_hex disagrees with pin"
            ));
        }
    }
    let expected_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &policy.cont_mac_key,
        spec_id: policy.expected_spec_id.as_bytes(),
        dag_root: &policy.expected_dag_root,
        nonce: expected.token_nonce,
        branch: expected.branch,
        term_path: expected.term_path,
        resumed_from_step: ack.resumed_from_step,
        completed_step: ack.completed_step,
        final_acc0: ack.final_acc0,
        final_acc1: ack.final_acc1,
        wx_generation: ack.wx_generation,
        wx_epoch: ack.wx_epoch,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: npkg_digest.as_bytes(),
        artifact_blake3: art_digest.as_bytes(),
        replayed_symbol_count: ack.replayed_symbol_count,
        gate17_admitted: ack.gate17_admitted,
        wx_backend: &ack.wx_backend,
        native_rx_invoked: ack.native_rx_invoked,
        native_execution_digest: native_exec_digest.as_ref().map(Blake3Hex32::as_bytes),
        step_transition_kind: &ack.step_transition_kind,
    });
    let ack_digest = Blake3Hex32::parse_hex(&ack.result_blake3).map_err(|e| e.to_string())?;
    if !ct_root_eq(ack_digest.as_bytes(), expected_digest.as_bytes()) {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: TeleportResumeAck keyed result_blake3 mismatch"
        ));
    }
    Ok(())
}

async fn read_compute_request_frame(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<Vec<u8>, String> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| format!("read compute request header failed: {e}"))?;
    let kind = header[0];
    if kind != COMPUTE_REQ_KIND_TELEPORT {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: unknown compute request frame kind 0x{kind:02x}"
        ));
    }
    let len_u32 = u32::from_be_bytes([header[1], header[2], header[3], header[4]]);
    let len = usize::try_from(len_u32)
        .map_err(|_| format!("{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: request length overflows usize"))?;
    if len > MAX_COMPUTE_WIRE_REQ_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: request {len} bytes exceeds cap \
             {MAX_COMPUTE_WIRE_REQ_BYTES}"
        ));
    }
    let payload = read_exact_chunked(recv, len)
        .await
        .map_err(|e| e.to_string())?;
    ensure_stream_eof(recv).await.map_err(|e| e.to_string())?;
    Ok(payload)
}

fn reserve_compute_request(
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
                let _ = shutdown_tx.send(true);
            }
            true
        }
        Err(_) => {
            let _ = shutdown_tx.send(true);
            false
        }
    }
}

async fn write_compute_frame_and_flush(
    send: &mut iroh::endpoint::SendStream,
    status: u8,
    payload: &[u8],
) {
    if write_frame(send, status, payload).await.is_ok() {
        let _ = tokio::time::timeout(Duration::from_secs(2), send.stopped()).await;
    }
}

enum StreamPermitOutcome {
    Acquired(Arc<ComputeStreamPermits>),
    Saturated,
    MaxRequestsReached,
}

fn acquire_stream_permits_and_reserve(
    ctx: &ComputeAcceptShared,
    remote_id: EndpointId,
    shutdown_tx: &watch::Sender<bool>,
) -> StreamPermitOutcome {
    let Ok(stream_permit) = Arc::clone(&ctx.stream_sem).try_acquire_owned() else {
        return StreamPermitOutcome::Saturated;
    };
    let Some(peer_guard) = ctx.peer_limiter.try_acquire(remote_id) else {
        drop(stream_permit);
        return StreamPermitOutcome::Saturated;
    };
    if !reserve_compute_request(&ctx.reserved_requests, ctx.max_requests, shutdown_tx) {
        drop(peer_guard);
        drop(stream_permit);
        return StreamPermitOutcome::MaxRequestsReached;
    }
    StreamPermitOutcome::Acquired(Arc::new(ComputeStreamPermits {
        _stream_permit: stream_permit,
        _peer_guard: peer_guard,
    }))
}

fn reject_unauthorized_peer_connection(
    conn: &iroh::endpoint::Connection,
    ctx: &ComputeAcceptShared,
    reason_code: &'static str,
) {
    ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
    conn.close(4u32.into(), reason_code.as_bytes());
}

fn check_compute_peer_authorized(
    ctx: &ComputeAcceptShared,
    remote_id: &EndpointId,
) -> Option<&'static str> {
    if !live_allows_peer(&ctx.allowed_peers, remote_id) {
        return Some(E_TRANSPORT_PEER_UNAUTHORIZED);
    }
    if !live_source_allows_peer(&ctx.live_source_peers, remote_id) {
        return Some(E_COMPUTE_PEER_UNAUTHORIZED);
    }
    None
}

async fn serve_compute_connection(
    incoming: iroh::endpoint::Incoming,
    ctx: Arc<ComputeAcceptShared>,
    shutdown_tx: watch::Sender<bool>,
    mut shutdown_rx: watch::Receiver<bool>,
) {
    let Ok(Ok(conn)) = tokio::time::timeout(COMPUTE_STREAM_TIMEOUT, incoming).await else {
        return;
    };
    let remote_id = conn.remote_id();
    if let Some(reason_code) = check_compute_peer_authorized(&ctx, &remote_id) {
        reject_unauthorized_peer_connection(&conn, &ctx, reason_code);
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
        if accepted_streams >= MAX_COMPUTE_STREAMS_PER_CONN {
            close_reason = Some((3u32, b"max streams per conn"));
            break;
        }
        let accepted = tokio::select! {
            changed = shutdown_rx.changed() => match changed {
                Ok(()) if *shutdown_rx.borrow() => break,
                Ok(()) => continue,
                Err(_) => break,
            },
            res = tokio::time::timeout(COMPUTE_CONN_IDLE_TIMEOUT, conn.accept_bi()) => match res {
                Ok(Ok(pair)) => pair,
                Ok(Err(_)) => break,
                Err(_) => {
                    close_reason = Some((2u32, b"idle timeout"));
                    break;
                }
            },
        };
        if let Some(reason_code) = check_compute_peer_authorized(&ctx, &remote_id) {
            ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
            conn.close(4u32.into(), reason_code.as_bytes());
            drop(accepted);
            break;
        }
        while stream_tasks.try_join_next().is_some() {}
        accepted_streams = accepted_streams.saturating_add(1);
        match acquire_stream_permits_and_reserve(&ctx, remote_id, &shutdown_tx) {
            StreamPermitOutcome::Acquired(permits) => {
                spawn_compute_stream_task(
                    &mut stream_tasks,
                    &ctx,
                    remote_id,
                    accepted.0,
                    accepted.1,
                    permits,
                );
            }
            StreamPermitOutcome::Saturated => continue,
            StreamPermitOutcome::MaxRequestsReached => break,
        }
    }

    while stream_tasks.join_next().await.is_some() {}
    if let Some((code, msg)) = close_reason {
        conn.close(code.into(), msg);
    }
}

fn spawn_compute_stream_task(
    stream_tasks: &mut JoinSet<()>,
    ctx: &Arc<ComputeAcceptShared>,
    remote_id: EndpointId,
    mut send: iroh::endpoint::SendStream,
    mut recv: iroh::endpoint::RecvStream,
    permits: Arc<ComputeStreamPermits>,
) {
    let cancelled = Arc::new(AtomicBool::new(false));
    let ctx_stream = Arc::clone(ctx);
    stream_tasks.spawn(async move {
        let timed = tokio::time::timeout(
            COMPUTE_STREAM_TIMEOUT,
            handle_compute_bi_stream(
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

async fn read_and_decode_compute_request(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<UcmComputeWireRequest, String> {
    let payload = read_compute_request_frame(recv).await?;
    reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
    serde_json::from_slice(&payload)
        .map_err(|err| format!("{E_COMPUTE_REMOTE_TAMPER}: malformed compute request JSON: {err}"))
}

async fn write_compute_err_frame_bounded(send: &mut iroh::endpoint::SendStream, err: &str) {
    let capped = truncate_utf8_bytes(err, MAX_COMPUTE_ERR_PAYLOAD_BYTES);
    write_compute_frame_and_flush(send, COMPUTE_RESP_STATUS_ERR, capped.as_bytes()).await;
}

async fn write_compute_stream_outcome(
    ctx: &ComputeAcceptShared,
    send: &mut iroh::endpoint::SendStream,
    outcome: Result<TeleportResumeAck, String>,
) {
    match outcome {
        Ok(ack) => {
            ctx.admitted_count.fetch_add(1, Ordering::AcqRel);
            let resp = UcmComputeWireResponse::TeleportResumeAck(ack);
            match serde_json::to_vec(&resp) {
                Ok(bytes) => {
                    write_compute_frame_and_flush(send, COMPUTE_RESP_STATUS_OK, &bytes).await;
                }
                Err(err) => {
                    let msg = format!("encode compute response failed: {err}");
                    write_compute_err_frame_bounded(send, &msg).await;
                }
            }
        }
        Err(err) => {
            ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
            write_compute_err_frame_bounded(send, &err).await;
        }
    }
}

async fn handle_compute_bi_stream(
    ctx: Arc<ComputeAcceptShared>,
    remote_id: EndpointId,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
    permits: Arc<ComputeStreamPermits>,
    cancelled: Arc<AtomicBool>,
) {
    if !live_allows_peer(&ctx.allowed_peers, &remote_id) {
        ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
        let msg = format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer {remote_id} is not in allowed_peers"
        );
        write_compute_err_frame_bounded(send, &msg).await;
        return;
    }
    if !live_source_allows_peer(&ctx.live_source_peers, &remote_id) {
        ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
        let msg = format!(
            "{E_COMPUTE_PEER_UNAUTHORIZED}: remote peer {remote_id} is not in allowed_source_peers"
        );
        write_compute_err_frame_bounded(send, &msg).await;
        return;
    }
    ctx.served_requests.fetch_add(1, Ordering::AcqRel);
    let req = match read_and_decode_compute_request(recv).await {
        Ok(r) => r,
        Err(err) => {
            ctx.rejected_count.fetch_add(1, Ordering::AcqRel);
            write_compute_err_frame_bounded(send, &err).await;
            return;
        }
    };

    let policy = Arc::clone(&ctx.policy);
    let cont_table = Arc::clone(&ctx.cont_table);
    let native_bridge = ctx.native_exec_bridge.clone();
    let cancel_flag = Arc::clone(&cancelled);
    let blocking_permits = Arc::clone(&permits);
    let blocking_res = tokio::task::spawn_blocking(move || {
        let _held_permits = blocking_permits;
        process_teleport_request_sync(
            &policy,
            &cont_table,
            native_bridge.as_deref(),
            req,
            &cancel_flag,
        )
    })
    .await;

    let outcome = match blocking_res {
        Ok(inner) => inner,
        Err(join_err) => Err(format!("compute blocking task join failed: {join_err}")),
    };
    write_compute_stream_outcome(&ctx, send, outcome).await;
}

fn check_not_cancelled(cancelled: &AtomicBool) -> Result<(), String> {
    if cancelled.load(Ordering::Acquire) {
        return Err("remote compute request cancelled after stream timeout".to_string());
    }
    Ok(())
}

fn verify_policy_branch_and_term(
    policy: &OwnedRemoteComputePolicy,
    branch: &UcmBranchName,
    term_path: &UcmPath,
) -> Result<(), String> {
    if branch.as_str() != policy.expected_branch || term_path.as_str() != policy.expected_term_path
    {
        return Err(format!(
            "{E_COMPUTE_POLICY_MISMATCH}: wire branch/term `{}/{}` disagrees with pinned `{}/{}`",
            branch.as_str(),
            term_path.as_str(),
            policy.expected_branch,
            policy.expected_term_path
        ));
    }
    Ok(())
}

fn verify_pinned_bao_root(wire_root: &[u8; 32], expected_root: &[u8; 32]) -> Result<(), String> {
    if !ct_root_eq(wire_root, expected_root) {
        return Err(format!(
            "{E_BAO_ROOT_MISMATCH}: inbound Bao stream root_hash disagrees with consumer-pinned expected_bao_root"
        ));
    }
    Ok(())
}

fn validate_step_range(from_step: u64, target_steps: u64, fuel_bound: u64) -> Result<(), String> {
    if target_steps < from_step {
        return Err(format!(
            "{E_CONT_STEP_REGRESSION}: target_steps {target_steps} < from_step {from_step}"
        ));
    }
    let delta = target_steps.saturating_sub(from_step);
    if delta > fuel_bound {
        return Err(format!(
            "{E_COMPUTE_FUEL_EXCEEDED}: requested {delta} steps exceeds fuel_bound {fuel_bound}"
        ));
    }
    Ok(())
}

struct AckBackendDisclosure {
    wx_backend: &'static str,
    native_rx_invoked: bool,
    native_execution_digest: Option<Blake3Hex32>,
}

struct TeleportAckBuildContext<'a> {
    policy: &'a OwnedRemoteComputePolicy,
    branch: &'a UcmBranchName,
    term_path: &'a UcmPath,
    slot: &'a AdmittedRemoteComputeSlot,
    resumed: &'a ResumedContinuation,
    target_steps: u64,
    final_acc: (u64, u64),
    disclosure: AckBackendDisclosure,
}

fn build_teleport_resume_ack(ctx: TeleportAckBuildContext<'_>) -> TeleportResumeAck {
    let TeleportAckBuildContext {
        policy,
        branch,
        term_path,
        slot,
        resumed,
        target_steps,
        final_acc: (final_acc0, final_acc1),
        disclosure:
            AckBackendDisclosure {
                wx_backend,
                native_rx_invoked,
                native_execution_digest,
            },
    } = ctx;
    let npkg_hex = Blake3Hex32::from_bytes(*slot.npkg_blake3()).to_hex();
    let art_hex = Blake3Hex32::from_bytes(*slot.artifact_blake3()).to_hex();
    let gate17_admitted = slot.execution_admitted();
    let result_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &policy.cont_mac_key,
        spec_id: policy.expected_spec_id.as_bytes(),
        dag_root: &policy.expected_dag_root,
        nonce: resumed.nonce(),
        branch: branch.as_str(),
        term_path: term_path.as_str(),
        resumed_from_step: resumed.step_index(),
        completed_step: target_steps,
        final_acc0,
        final_acc1,
        wx_generation: slot.wx_generation(),
        wx_epoch: slot.wx_epoch(),
        rx_vaddr: slot.rx_vaddr(),
        npkg_blake3: slot.npkg_blake3(),
        artifact_blake3: slot.artifact_blake3(),
        replayed_symbol_count: slot.replayed_symbol_count(),
        gate17_admitted,
        wx_backend,
        native_rx_invoked,
        native_execution_digest: native_execution_digest.as_ref().map(Blake3Hex32::as_bytes),
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    TeleportResumeAck {
        branch: branch.as_str().to_string(),
        term_path: term_path.as_str().to_string(),
        resumed_from_step: resumed.step_index(),
        completed_step: target_steps,
        final_acc0,
        final_acc1,
        wx_generation: slot.wx_generation(),
        wx_epoch: slot.wx_epoch(),
        rx_vaddr: slot.rx_vaddr(),
        npkg_blake3_hex: npkg_hex,
        artifact_blake3_hex: art_hex,
        replayed_symbol_count: slot.replayed_symbol_count(),
        gate17_admitted,
        wx_backend: wx_backend.to_string(),
        native_rx_invoked,
        native_execution_digest_hex: native_execution_digest.map(|d| d.to_hex()),
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND.to_string(),
        result_blake3: result_digest.to_hex(),
    }
}

fn prevalidate_continuation_readonly(
    policy: &OwnedRemoteComputePolicy,
    cont_table: &Mutex<LinearContinuationTable>,
    token_hex: &str,
    target_steps: u64,
    cancelled: &AtomicBool,
) -> Result<(), String> {
    check_not_cancelled(cancelled)?;
    let raw_token = decode_token_hex_64(token_hex)?;
    let binding = policy.continuation_binding();
    let verified = LinearContinuationToken::decode_verified(&raw_token, &binding)?;
    let effective_fuel_bound = policy.fuel_bound.min(policy.callee_contract.max_insn_bound);
    validate_step_range(verified.step_index(), target_steps, effective_fuel_bound)?;
    let token_digest = compute_token_digest_32(&raw_token);
    let guard = cont_table
        .lock()
        .map_err(|_| "continuation table lock poisoned".to_string())?;
    guard.check_resumable_readonly(
        policy.expected_spec_id.as_bytes(),
        &policy.expected_dag_root,
        verified.nonce(),
        &token_digest,
    )
}

fn prevalidate_and_consume_continuation(
    policy: &OwnedRemoteComputePolicy,
    cont_table: &Mutex<LinearContinuationTable>,
    token_hex: &str,
    target_steps: u64,
    effective_fuel_bound: u64,
    cancelled: &AtomicBool,
) -> Result<ResumedContinuation, String> {
    let raw_token = decode_token_hex_64(token_hex)?;
    let binding = policy.continuation_binding();
    let verified = LinearContinuationToken::decode_verified(&raw_token, &binding)?;
    check_not_cancelled(cancelled)?;
    validate_step_range(verified.step_index(), target_steps, effective_fuel_bound)?;
    let mut guard = cont_table
        .lock()
        .map_err(|_| "continuation table lock poisoned".to_string())?;
    guard.consume_and_resume(&raw_token, &binding)
}

fn invoke_optional_native_bridge(
    bridge_opt: Option<&dyn RemoteNativeExecBridge>,
    slot: &AdmittedRemoteComputeSlot,
    step_delta: u64,
) -> Result<AckBackendDisclosure, String> {
    let Some(bridge) = bridge_opt else {
        return Ok(AckBackendDisclosure {
            wx_backend: REMOTE_COMPUTE_WX_BACKEND,
            native_rx_invoked: false,
            native_execution_digest: None,
        });
    };
    let expected_exec_text_blake3 = slot.exec_text_blake3();
    let outcome = bridge
        .execute_admitted_npkg(
            slot.admitted_npkg_bytes(),
            expected_exec_text_blake3,
            step_delta,
        )
        .map_err(|e| e.to_string())?;
    if !ct_root_eq(
        &outcome.observed_exec_text_blake3,
        expected_exec_text_blake3,
    ) {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: native exec bridge observed_exec_text_blake3 mismatch"
        ));
    }
    let effective_fuel_bound = slot.effective_fuel_bound();
    if outcome.steps_executed > effective_fuel_bound {
        return Err(format!(
            "{E_COMPUTE_FUEL_EXCEEDED}: native exec bridge steps_executed {} exceeds \
             effective_fuel_bound {effective_fuel_bound}",
            outcome.steps_executed
        ));
    }
    if outcome.steps_executed != step_delta {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: native exec bridge steps_executed {} != expected \
             step_delta {step_delta}",
            outcome.steps_executed
        ));
    }
    let exec_digest = Blake3Hex32::parse_hex(&outcome.execution_digest_hex).map_err(|e| {
        format!(
            "{E_COMPUTE_REMOTE_TAMPER}: native exec bridge returned invalid \
             execution_digest_hex: {e}"
        )
    })?;
    let wx_backend = bridge.wx_backend_id();
    let native_rx_invoked = bridge.is_native_os_rx();
    if wx_backend.is_empty()
        || wx_backend.len() > 128
        || !wx_backend.bytes().all(|b| b.is_ascii_graphic())
        || wx_backend == REMOTE_COMPUTE_WX_BACKEND
    {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: native exec bridge returned invalid backend disclosure"
        ));
    }
    Ok(AckBackendDisclosure {
        wx_backend,
        native_rx_invoked,
        native_execution_digest: Some(exec_digest),
    })
}

fn process_teleport_request_sync(
    policy: &OwnedRemoteComputePolicy,
    cont_table: &Mutex<LinearContinuationTable>,
    native_bridge: Option<&dyn RemoteNativeExecBridge>,
    req: UcmComputeWireRequest,
    cancelled: &AtomicBool,
) -> Result<TeleportResumeAck, String> {
    check_not_cancelled(cancelled)?;
    let UcmComputeWireRequest::TeleportContinuation {
        branch: branch_raw,
        term_path: term_path_raw,
        token_hex,
        npkg_bao_json,
        target_steps,
    } = req;

    let branch = UcmBranchName::parse(&branch_raw).map_err(|e| e.to_string())?;
    let term_path = UcmPath::parse(&term_path_raw).map_err(|e| e.to_string())?;
    verify_policy_branch_and_term(policy, &branch, &term_path)?;

    // O(1) read-only token MAC / step / replay pre-check BEFORE 20 MiB Bao parse & CIC replay.
    prevalidate_continuation_readonly(policy, cont_table, &token_hex, target_steps, cancelled)?;

    let bao_stream = parse_bao_stream_json(&npkg_bao_json)?;
    verify_pinned_bao_root(&bao_stream.root_hash, &policy.expected_bao_root)?;
    check_not_cancelled(cancelled)?;

    let bundle = policy.as_admission_bundle();
    let slot = admit_and_seal_ucm_npkg_v3_via_spec_handle(
        &policy.expected_bao_root,
        &bao_stream,
        &bundle,
    )?;

    let resumed = prevalidate_and_consume_continuation(
        policy,
        cont_table,
        &token_hex,
        target_steps,
        slot.effective_fuel_bound(),
        cancelled,
    )?;

    let step_delta = target_steps.saturating_sub(resumed.step_index());
    let disclosure = invoke_optional_native_bridge(native_bridge, &slot, step_delta)?;

    let final_acc = slot.execute_steps_with_cancel(
        &policy.expected_dag_root,
        resumed.step_index(),
        target_steps,
        resumed.acc0(),
        resumed.acc1(),
        Some(cancelled),
    )?;

    Ok(build_teleport_resume_ack(TeleportAckBuildContext {
        policy,
        branch: &branch,
        term_path: &term_path,
        slot: &slot,
        resumed: &resumed,
        target_steps,
        final_acc,
        disclosure,
    }))
}

// ---------------------------------------------------------------------------
// Multiplexed Fleet Pure Compute Protocol (`noble-ucm-compute/v1` 3rd ALPN)
// ---------------------------------------------------------------------------

const COMPUTE_PURE_INPUT_DOMAIN: &[u8] = b"noble-ucm-compute-input/v1\0";
const COMPUTE_PURE_ARGS_ABI_DOMAIN: &[u8] = b"noble-ucm-compute-pure-args/v1\0";
const COMPUTE_PURE_OUTPUT_DOMAIN: &[u8] = b"noble-ucm-compute-output/v1\0";

/// Explicit persistence policy for `NPC1` `PureTest` entries computed by `EvalPureTerm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComputeCacheWritePolicy {
    /// Compute deterministically without mutating local disk (`cache_written = false`).
    ReadOnly,
    /// Persist verified `NPC1` `PureTest` entries into CAS and update `ucm-proof-cache.root`.
    AllowCacheWrite,
}

impl ComputeCacheWritePolicy {
    /// Derive default compute cache-write policy from a server's [`UcmPushPolicy`].
    #[must_use]
    pub const fn from_push_policy(policy: &UcmPushPolicy) -> Self {
        match policy {
            UcmPushPolicy::ReadOnly => Self::ReadOnly,
            UcmPushPolicy::AllowLoopbackFastForward | UcmPushPolicy::AllowAuthorizedPeers(_) => {
                Self::AllowCacheWrite
            }
        }
    }

    /// Stable machine-readable label for CLI banners and logs.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::ReadOnly => "read_only",
            Self::AllowCacheWrite => "allow_cache_write",
        }
    }
}

/// Closed live per-peer authorization rule controlling `NPC1` cache writes in `EvalPureTerm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComputeCacheWriteRule {
    /// Always suppress disk persistence (`cache_written = false`), even if `UcmPushPolicy` allows
    /// pushes.
    ForceReadOnly,
    /// Authorize compute cache writes strictly for peers authorized by the live `UcmPushPolicy`.
    FollowPushPolicyPerPeer,
    /// Authorize compute cache writes for any peer permitted by the live transport allowlist.
    AllowAllAuthorizedPeers,
}

impl ComputeCacheWriteRule {
    /// Map an explicit [`ComputeCacheWritePolicy`] to its corresponding live authorization rule.
    #[must_use]
    pub const fn from_explicit_policy(policy: ComputeCacheWritePolicy) -> Self {
        match policy {
            ComputeCacheWritePolicy::ReadOnly => Self::ForceReadOnly,
            ComputeCacheWritePolicy::AllowCacheWrite => Self::AllowAllAuthorizedPeers,
        }
    }

    /// Project this live rule alongside the live [`UcmPushPolicy`] to [`ComputeCacheWritePolicy`].
    #[must_use]
    pub const fn effective_policy(self, push_policy: &UcmPushPolicy) -> ComputeCacheWritePolicy {
        match self {
            Self::ForceReadOnly => ComputeCacheWritePolicy::ReadOnly,
            Self::AllowAllAuthorizedPeers => ComputeCacheWritePolicy::AllowCacheWrite,
            Self::FollowPushPolicyPerPeer => ComputeCacheWritePolicy::from_push_policy(push_policy),
        }
    }
}

/// Live operational health & metrics snapshot returned by `ComputeWireRequest::GetHealth`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmComputeServerMetricsSnapshot {
    pub schema: String,
    pub service: String,
    pub endpoint_id: String,
    pub bind_mode: String,
    pub allowed_peer_count: usize,
    pub served_requests: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub rejected_unauthorized_peers: u64,
}

/// Bounded request envelope sent over the multiplexed `noble-ucm-compute/v1` ALPN.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum ComputeWireRequest {
    GetHealth,
    EvalPureTerm {
        branch: String,
        selector: String,
        args: Vec<u64>,
        isa_tag: String,
    },
    EvolveCandidate {
        spec_id: String,
        spec_nssa_source: String,
        candidate_nssa_source: String,
        isa_tag: String,
        profile: String,
        diff_vectors: Vec<Vec<u64>>,
    },
}

/// Bounded response envelope returned over the multiplexed `noble-ucm-compute/v1` ALPN.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ComputeWireResponse {
    Health(UcmComputeServerMetricsSnapshot),
    EvalResult {
        ok: bool,
        cache_hit: bool,
        cache_written: bool,
        output_digest: String,
        return_value: Option<u64>,
        step_count: u64,
        dag_root: String,
        cache_root: Option<String>,
        execution_admitted: bool,
    },
    EvolveCandidateResult {
        passed: bool,
        error_code: Option<String>,
        spec_id: String,
        isa_tag: String,
        profile: String,
        eval_kind: String,
        code_bytes: u64,
        cic_steps: u64,
        code_blake3: String,
        npkg_v3_blake3: Option<String>,
        vectors_tested: u64,
        vectors_passed: u64,
        counterexample: Option<Vec<(String, i64)>>,
        cache_written: bool,
        cache_root: Option<String>,
        execution_admitted: bool,
        result_blake3: String,
    },
}

/// Client request parameters for [`ucm_compute_evolve_candidate_over_quic_with_profile`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComputeEvolveClientRequest {
    pub spec_id: String,
    pub spec_nssa_source: String,
    pub candidate_nssa_source: String,
    pub isa_tag: String,
    pub profile: String,
    pub diff_vectors: Vec<Vec<u64>>,
}

/// Sealed client-verified report returned SOLELY by [`verify_remote_evolve_candidate_response`]
/// and [`ucm_compute_evolve_candidate_over_quic_with_profile`].
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_iroh_store::ucm_remote_compute::UcmRemoteEvolveReport;
///
/// fn forge() -> UcmRemoteEvolveReport {
///     UcmRemoteEvolveReport {
///         passed: true,
///         error_code: None,
///         spec_id: String::new(),
///         isa_tag: String::new(),
///         profile: String::new(),
///         eval_kind: String::new(),
///         code_bytes: 128,
///         cic_steps: 148,
///         code_blake3: String::new(),
///         npkg_v3_blake3: None,
///         vectors_tested: 8,
///         vectors_passed: 8,
///         counterexample: None,
///         cache_written: false,
///         cache_root: None,
///         execution_admitted: false,
///         result_blake3: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UcmRemoteEvolveReport {
    passed: bool,
    error_code: Option<String>,
    spec_id: String,
    isa_tag: String,
    profile: String,
    eval_kind: String,
    code_bytes: u64,
    cic_steps: u64,
    code_blake3: String,
    npkg_v3_blake3: Option<String>,
    vectors_tested: u64,
    vectors_passed: u64,
    counterexample: Option<Vec<(String, i64)>>,
    cache_written: bool,
    cache_root: Option<String>,
    execution_admitted: bool,
    result_blake3: String,
}

impl UcmRemoteEvolveReport {
    #[must_use]
    pub const fn passed(&self) -> bool {
        self.passed
    }

    #[must_use]
    pub fn error_code(&self) -> Option<&str> {
        self.error_code.as_deref()
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.isa_tag
    }

    #[must_use]
    pub fn profile(&self) -> &str {
        &self.profile
    }

    #[must_use]
    pub fn eval_kind(&self) -> &str {
        &self.eval_kind
    }

    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.code_bytes
    }

    #[must_use]
    pub const fn cic_steps(&self) -> u64 {
        self.cic_steps
    }

    #[must_use]
    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    #[must_use]
    pub fn npkg_v3_blake3(&self) -> Option<&str> {
        self.npkg_v3_blake3.as_deref()
    }

    #[must_use]
    pub const fn vectors_tested(&self) -> u64 {
        self.vectors_tested
    }

    #[must_use]
    pub const fn vectors_passed(&self) -> u64 {
        self.vectors_passed
    }

    #[must_use]
    pub fn counterexample(&self) -> Option<&[(String, i64)]> {
        self.counterexample.as_deref()
    }

    #[must_use]
    pub const fn cache_written(&self) -> bool {
        self.cache_written
    }

    #[must_use]
    pub fn cache_root(&self) -> Option<&str> {
        self.cache_root.as_deref()
    }

    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    #[must_use]
    pub fn result_blake3(&self) -> &str {
        &self.result_blake3
    }
}

/// Client request parameters for [`ucm_compute_eval_over_quic_with_profile`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComputeEvalClientRequest {
    pub branch: String,
    pub selector: String,
    pub args: Vec<u64>,
    pub isa_tag: String,
}

/// Client-verified report returned by [`ucm_compute_eval_over_quic_with_profile`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UcmComputeEvalReport {
    pub ok: bool,
    pub branch: String,
    pub selector: String,
    pub isa_tag: String,
    pub cache_hit: bool,
    pub cache_written: bool,
    pub output_digest: String,
    pub return_value: Option<u64>,
    pub step_count: u64,
    pub dag_root: String,
    pub cache_root: Option<String>,
    pub execution_admitted: bool,
}

/// Compute canonical domain-separated BLAKE3 digest of `EvalPureTerm` input arguments.
#[must_use]
pub fn compute_pure_eval_input_digest(args: &[u64]) -> Blake3Hex32 {
    let mut h = blake3::Hasher::new();
    h.update(COMPUTE_PURE_INPUT_DOMAIN);
    h.update(&(args.len() as u64).to_le_bytes());
    for &arg in args {
        h.update(&arg.to_le_bytes());
    }
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

/// Compute canonical domain-separated BLAKE3 `output_digest` for a pure StoreWorld evaluation.
#[must_use]
pub fn compute_pure_eval_output_digest(
    dag_root: &Blake3Hex32,
    input_digest: &Blake3Hex32,
    return_value: u64,
    step_count: u64,
) -> Blake3Hex32 {
    let mut h = blake3::Hasher::new();
    h.update(COMPUTE_PURE_OUTPUT_DOMAIN);
    h.update(dag_root.as_bytes());
    h.update(input_digest.as_bytes());
    h.update(&return_value.to_le_bytes());
    h.update(&step_count.to_le_bytes());
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

fn derive_pure_eval_abi_id(
    signature_digest: &Blake3Hex32,
    input_digest: &Blake3Hex32,
) -> Blake3Hex32 {
    let mut h = blake3::Hasher::new();
    h.update(COMPUTE_PURE_ARGS_ABI_DOMAIN);
    h.update(signature_digest.as_bytes());
    h.update(input_digest.as_bytes());
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

fn eval_scalar_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    let shift = u32::from(b.to_le_bytes()[0] & 63);
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(shift),
        ScalarBinOp::Shr => a.wrapping_shr(shift),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => {
            u64::from(i64::from_le_bytes(a.to_le_bytes()) < i64::from_le_bytes(b.to_le_bytes()))
        }
        ScalarBinOp::Sle => {
            u64::from(i64::from_le_bytes(a.to_le_bytes()) <= i64::from_le_bytes(b.to_le_bytes()))
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PureEvalFlow {
    Continue,
    Break,
}

struct PureEvalState<'a> {
    slots: Vec<u64>,
    steps: u64,
    cancelled: &'a AtomicBool,
}

impl PureEvalState<'_> {
    fn tick(&mut self) -> Result<(), String> {
        if self.cancelled.load(Ordering::Acquire) {
            return Err(format!(
                "{E_COMPUTE_EVAL_FAILED}: evaluation cancelled after stream timeout or revocation"
            ));
        }
        self.steps = self.steps.saturating_add(1);
        if self.steps > MAX_EVAL_TOTAL_STEPS {
            return Err(format!(
                "{E_COMPUTE_EVAL_FAILED}: step count exceeded MAX_EVAL_TOTAL_STEPS \
                 ({MAX_EVAL_TOTAL_STEPS})"
            ));
        }
        Ok(())
    }

    fn read_slot(&self, idx: usize) -> Result<u64, String> {
        self.slots
            .get(idx)
            .copied()
            .ok_or_else(|| format!("{E_COMPUTE_EVAL_FAILED}: slot index {idx} out of bounds"))
    }

    fn write_slot(&mut self, idx: usize, val: u64) -> Result<(), String> {
        let Some(slot) = self.slots.get_mut(idx) else {
            return Err(format!(
                "{E_COMPUTE_EVAL_FAILED}: destination slot index {idx} out of bounds"
            ));
        };
        *slot = val;
        Ok(())
    }
}

fn reject_impure_or_internal_stmt(stmt: &StoreWorldStmt) -> Result<PureEvalFlow, String> {
    match stmt {
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => Err(format!(
            "{E_COMPUTE_EVAL_IMPURE}: memory load/store operations are forbidden in EvalPureTerm"
        )),
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => Err(format!(
            "{E_COMPUTE_EVAL_IMPURE}: external/callee calls are forbidden in standalone EvalPureTerm"
        )),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body: _,
            else_body: _,
        }
        | StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        }
        | StoreWorldStmt::Pair(_, _)
        | StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: internal control-flow dispatch mismatch"
        )),
    }
}

fn eval_pure_stmt_leaf(
    stmt: &StoreWorldStmt,
    state: &mut PureEvalState<'_>,
) -> Result<PureEvalFlow, String> {
    state.tick()?;
    match stmt {
        StoreWorldStmt::Nop => Ok(PureEvalFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            state.write_slot(*dst, *imm)?;
            Ok(PureEvalFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            let v = state.read_slot(*src)?;
            state.write_slot(*dst, v)?;
            Ok(PureEvalFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let lv = state.read_slot(*lhs)?;
            let rv = state.read_slot(*rhs)?;
            state.write_slot(*dst, eval_scalar_binop(*op, lv, rv))?;
            Ok(PureEvalFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if state.read_slot(*cond_slot)? != 0 {
                Ok(PureEvalFlow::Break)
            } else {
                Ok(PureEvalFlow::Continue)
            }
        }
        other => reject_impure_or_internal_stmt(other),
    }
}

fn eval_pure_stmt(
    root_stmt: &StoreWorldStmt,
    state: &mut PureEvalState<'_>,
    cf_depth: usize,
) -> Result<PureEvalFlow, String> {
    if cf_depth > MAX_SW_NESTING_DEPTH {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: control-flow depth exceeded {MAX_SW_NESTING_DEPTH}"
        ));
    }
    let mut work: Vec<&StoreWorldStmt> = vec![root_stmt];
    while let Some(stmt) = work.pop() {
        match stmt {
            StoreWorldStmt::Pair(first, second) => {
                work.push(second.as_ref());
                work.push(first.as_ref());
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                state.tick()?;
                let branch_stmt = if state.read_slot(*cond)? != 0 {
                    then_body.as_ref()
                } else {
                    else_body.as_ref()
                };
                if eval_pure_stmt(branch_stmt, state, cf_depth.saturating_add(1))?
                    == PureEvalFlow::Break
                {
                    return Ok(PureEvalFlow::Break);
                }
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                state.tick()?;
                let cnt = state.read_slot(*count_slot)?;
                if cnt > MAX_EVAL_FOR_ITERS {
                    return Err(format!(
                        "{E_COMPUTE_EVAL_FAILED}: loop trip count {cnt} exceeds \
                         MAX_EVAL_FOR_ITERS ({MAX_EVAL_FOR_ITERS})"
                    ));
                }
                state.write_slot(*iter_slot, 0)?;
                for iter in 0..cnt {
                    match eval_pure_stmt(body.as_ref(), state, cf_depth.saturating_add(1))? {
                        PureEvalFlow::Continue => {
                            state.write_slot(*iter_slot, iter.wrapping_add(1))?;
                        }
                        PureEvalFlow::Break => break,
                    }
                }
            }
            leaf => {
                if eval_pure_stmt_leaf(leaf, state)? == PureEvalFlow::Break {
                    return Ok(PureEvalFlow::Break);
                }
            }
        }
    }
    Ok(PureEvalFlow::Continue)
}

/// Deterministically evaluate a pure [`ReconstructedStoreWorldProg`] with zero side effects and
/// bounded loop/step budgets (`MAX_EVAL_FOR_ITERS`, `MAX_EVAL_TOTAL_STEPS`).
pub fn eval_pure_store_world_prog(
    prog: &ReconstructedStoreWorldProg,
    args: &[u64],
    cancelled: &AtomicBool,
) -> Result<(u64, u64), String> {
    if args.len() > MAX_COMPUTE_EVAL_ARGS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: arg count {} exceeds cap {MAX_COMPUTE_EVAL_ARGS}",
            args.len()
        ));
    }
    if args.len() != prog.arity {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: expected {} argument(s), got {}",
            prog.arity,
            args.len()
        ));
    }
    if prog.num_slots == 0 || prog.num_slots > MAX_SW_SLOTS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: num_slots {} outside 1..={MAX_SW_SLOTS}",
            prog.num_slots
        ));
    }
    if prog.arity > prog.num_slots || prog.ret_slot >= prog.num_slots {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: invalid arity/ret_slot for num_slots {}",
            prog.num_slots
        ));
    }
    if !prog.callees.is_empty() || !prog.sw_callees.is_empty() || !prog.sw_imports.is_empty() {
        return Err(format!(
            "{E_COMPUTE_EVAL_IMPURE}: pure EvalPureTerm rejects terms declaring external callees \
             or imports"
        ));
    }
    let mut slots = vec![0u64; prog.num_slots];
    for (idx, &arg) in args.iter().enumerate() {
        slots[idx] = arg;
    }
    let mut state = PureEvalState {
        slots,
        steps: 0,
        cancelled,
    };
    let _ = eval_pure_stmt(&prog.body, &mut state, 0)?;
    let ret_val = state.read_slot(prog.ret_slot)?;
    let step_count = state.steps.max(1);
    Ok((ret_val, step_count))
}

const MAX_COMPUTE_RETURN_VALUE_MEMO_ENTRIES: usize = 4096;

pub(crate) struct MultiplexComputeAcceptShared {
    pub(crate) endpoint_id: EndpointId,
    pub(crate) store_dir: Arc<PathBuf>,
    pub(crate) bind_profile: Arc<TransportBindProfile>,
    pub(crate) access_policy: Arc<RwLock<UcmSyncAccessPolicy>>,
    pub(crate) cache_write_rule: Arc<RwLock<ComputeCacheWriteRule>>,
    pub(crate) served_requests: Arc<AtomicU64>,
    pub(crate) cache_hits: Arc<AtomicU64>,
    pub(crate) cache_misses: Arc<AtomicU64>,
    pub(crate) return_value_memo: Arc<RwLock<BTreeMap<Blake3Hex32, u64>>>,
    pub(crate) rejected_unauthorized_peers: Arc<AtomicU64>,
}

impl MultiplexComputeAcceptShared {
    fn metrics_snapshot(&self) -> UcmComputeServerMetricsSnapshot {
        UcmComputeServerMetricsSnapshot {
            schema: UCM_COMPUTE_HEALTH_SCHEMA.to_string(),
            service: "ucm-compute".to_string(),
            endpoint_id: self.endpoint_id.to_string(),
            bind_mode: self.bind_profile.label().to_string(),
            allowed_peer_count: access_allowed_peer_count(&self.access_policy),
            served_requests: self.served_requests.load(Ordering::Acquire),
            cache_hits: self.cache_hits.load(Ordering::Acquire),
            cache_misses: self.cache_misses.load(Ordering::Acquire),
            rejected_unauthorized_peers: self.rejected_unauthorized_peers.load(Ordering::Acquire),
        }
    }
}

pub(crate) struct MultiplexComputeStreamPermits {
    _stream_permit: OwnedSemaphorePermit,
    _peer_guard: PerPeerStreamGuard,
}

impl MultiplexComputeStreamPermits {
    pub(crate) fn new(stream_permit: OwnedSemaphorePermit, peer_guard: PerPeerStreamGuard) -> Self {
        Self {
            _stream_permit: stream_permit,
            _peer_guard: peer_guard,
        }
    }
}

async fn read_multiplex_compute_request(
    recv: &mut iroh::endpoint::RecvStream,
) -> Result<ComputeWireRequest, String> {
    let mut header = [0u8; 5];
    recv.read_exact(&mut header)
        .await
        .map_err(|e| format!("read compute request header failed: {e}"))?;
    let kind = header[0];
    if kind != COMPUTE_EVAL_REQ_KIND {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: unknown multiplex compute frame kind 0x{kind:02x}"
        ));
    }
    let len_u32 = u32::from_be_bytes([header[1], header[2], header[3], header[4]]);
    let len = usize::try_from(len_u32)
        .map_err(|_| format!("{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: request length overflows usize"))?;
    if len > MAX_COMPUTE_EVAL_REQ_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: request {len} bytes exceeds cap \
             {MAX_COMPUTE_EVAL_REQ_BYTES}"
        ));
    }
    let payload = read_exact_chunked(recv, len)
        .await
        .map_err(|e| e.to_string())?;
    ensure_stream_eof(recv).await.map_err(|e| e.to_string())?;
    reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
    serde_json::from_slice(&payload)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: malformed compute request JSON: {e}"))
}

async fn ensure_multiplex_compute_peer_authorized(
    ctx: &MultiplexComputeAcceptShared,
    remote_id: &EndpointId,
    cancelled: &AtomicBool,
    send: &mut iroh::endpoint::SendStream,
) -> Result<bool, CoreError> {
    if !cancelled.load(Ordering::Acquire) && access_allows_peer(&ctx.access_policy, remote_id) {
        return Ok(true);
    }
    ctx.rejected_unauthorized_peers
        .fetch_add(1, Ordering::AcqRel);
    let msg = format!(
        "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{remote_id}` is not in allowed_peers"
    );
    let capped = truncate_utf8_bytes(&msg, MAX_COMPUTE_ERR_PAYLOAD_BYTES);
    write_frame(send, COMPUTE_RESP_STATUS_ERR, capped.as_bytes()).await?;
    Ok(false)
}

struct PureEvalExecutionContext<'a> {
    store_dir: &'a Path,
    access_policy: &'a Arc<RwLock<UcmSyncAccessPolicy>>,
    cache_write_rule: &'a Arc<RwLock<ComputeCacheWriteRule>>,
    remote_id: EndpointId,
    cache_hits: &'a AtomicU64,
    cache_misses: &'a AtomicU64,
    return_value_memo: &'a Arc<RwLock<BTreeMap<Blake3Hex32, u64>>>,
    cancelled: &'a AtomicBool,
}

fn remember_pure_eval_return_value(
    memo: &Arc<RwLock<BTreeMap<Blake3Hex32, u64>>>,
    output_digest: &Blake3Hex32,
    return_value: u64,
) {
    if let Ok(mut guard) = memo.write() {
        if guard.len() >= MAX_COMPUTE_RETURN_VALUE_MEMO_ENTRIES
            && !guard.contains_key(output_digest)
        {
            let _ = guard.pop_first();
        }
        guard.insert(output_digest.clone(), return_value);
    }
}

fn lookup_pure_eval_return_value(
    memo: &Arc<RwLock<BTreeMap<Blake3Hex32, u64>>>,
    output_digest: &Blake3Hex32,
) -> Option<u64> {
    memo.read().ok().and_then(|g| g.get(output_digest).copied())
}

fn load_and_verify_nfd1_for_selector(
    store_dir: &Path,
    branch_raw: &str,
    selector: &str,
) -> Result<(FlatDagArena, Blake3Hex32, Blake3Hex32, Option<Blake3Hex32>), String> {
    let branch = UcmBranchName::parse(branch_raw).map_err(|e| e.to_string())?;
    let Some(head) = read_ucm_branch_head(store_dir, &branch).map_err(|e| e.to_string())? else {
        return Err(format!(
            "{E_UCM_SNAPSHOT_NOT_FOUND}: branch `{}` has no committed head",
            branch.as_str()
        ));
    };
    let Some(store) = open_existing_local_store_if_present(store_dir).map_err(|e| e.to_string())?
    else {
        return Err(format!(
            "{E_UCM_SNAPSHOT_NOT_FOUND}: branch `{}` head `{}` exists without store",
            branch.as_str(),
            head.to_hex()
        ));
    };
    let snap = get_snapshot(&store, &head).map_err(|e| e.to_string())?;
    let (_term_path, binding) = resolve_term_selector(&snap, selector)?;
    let Some(dag_raw) = store
        .get_blob(&binding.dag_blob)
        .map_err(|e| e.to_string())?
    else {
        return Err(format!(
            "{E_UCM_CLOSURE_BLOB_MISSING}: NFD1 blob `{}` missing from store",
            binding.dag_blob.to_hex()
        ));
    };
    let actual_blob = Blake3Hex32::of_bytes(&dag_raw);
    if actual_blob != binding.dag_blob {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: NFD1 blob `{}` BLAKE3 integrity mismatch",
            binding.dag_blob.to_hex()
        ));
    }
    let arena = FlatDagArena::decode_nfd1(&dag_raw).map_err(|e| e.to_string())?;
    let expected_root =
        DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(|e| e.to_string())?;
    if arena.root_digest() != expected_root {
        return Err(format!(
            "{E_FLAT_DAG_ROOT_MISMATCH}: NFD1 root `{}` disagrees with binding `{}`",
            arena.root_digest().to_hex(),
            binding.dag_root.to_hex()
        ));
    }
    Ok((
        arena,
        binding.dag_root.clone(),
        binding.signature_digest.clone(),
        binding.spec_id.clone(),
    ))
}

fn try_lookup_pure_eval_cache(
    store_dir: &Path,
    key: &ProofCacheKey,
    input_digest: &Blake3Hex32,
) -> Result<Option<(Blake3Hex32, u64, Blake3Hex32)>, String> {
    let Some(cache_root) = read_proof_cache_root_file(store_dir).map_err(|e| e.to_string())? else {
        return Ok(None);
    };
    let blobs_dir = store_dir.join("blobs");
    let store = ShardedDiskBlobStore::open_existing(blobs_dir).map_err(|e| e.to_string())?;
    let Some(entry) =
        get_proof_cache_entry(&store, Some(&cache_root), key).map_err(|e| e.to_string())?
    else {
        return Ok(None);
    };
    if entry.execution_admitted() {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: cached NPC1 entry asserted execution_admitted=true"
        ));
    }
    match entry.payload() {
        ProofCachePayload::PureTest {
            input_digest: cached_input,
            output_digest,
            passed: true,
            step_count,
        } if cached_input == input_digest => {
            Ok(Some((output_digest.clone(), *step_count, cache_root)))
        }
        ProofCachePayload::PureTest {
            input_digest: _,
            output_digest: _,
            passed: _,
            step_count: _,
        }
        | ProofCachePayload::OptionBProof {
            npkg_v3_blob: _,
            proof_nld1_blob: _,
            semantics_blake3: _,
            nanoda_stack_bytes: _,
            con_ron_verified: _,
            leanchecker_verified: _,
            proven_step_bound: _,
            proven_stack_bytes: _,
        }
        | ProofCachePayload::SiliconFuzz {
            calls_executed: _,
            guard_page_prot_none: _,
            stack_poison_pattern: _,
            mismatches: _,
        } => Ok(None),
    }
}

fn peer_authorized_for_compute_cache_write(
    access_policy: &Arc<RwLock<UcmSyncAccessPolicy>>,
    cache_write_rule: &Arc<RwLock<ComputeCacheWriteRule>>,
    remote_id: &EndpointId,
) -> bool {
    let Ok(access_guard) = access_policy.read() else {
        return false;
    };
    if !live_allows_peer(&access_guard.allowed_peers, remote_id) {
        return false;
    }
    let Ok(rule_guard) = cache_write_rule.read() else {
        return false;
    };
    match *rule_guard {
        ComputeCacheWriteRule::ForceReadOnly => false,
        ComputeCacheWriteRule::AllowAllAuthorizedPeers => true,
        ComputeCacheWriteRule::FollowPushPolicyPerPeer => {
            access_guard.push_policy.authorizes_peer(remote_id)
        }
    }
}

fn persist_pure_eval_cache_entry(
    ctx: &PureEvalExecutionContext<'_>,
    entry: &ProofCacheEntry,
) -> Result<(bool, Option<String>), String> {
    check_not_cancelled(ctx.cancelled)?;
    if !access_allows_peer(ctx.access_policy, &ctx.remote_id) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: peer `{}` revoked before cache write",
            ctx.remote_id
        ));
    }
    if !peer_authorized_for_compute_cache_write(
        ctx.access_policy,
        ctx.cache_write_rule,
        &ctx.remote_id,
    ) {
        let existing = read_proof_cache_root_file(ctx.store_dir).map_err(|e| e.to_string())?;
        return Ok((false, existing.map(|r| r.to_hex())));
    }
    let lock = ProofCacheRootLock::acquire_existing(ctx.store_dir).map_err(|e| e.to_string())?;
    check_not_cancelled(ctx.cancelled)?;
    if !access_allows_peer(ctx.access_policy, &ctx.remote_id) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: peer `{}` revoked under cache lock",
            ctx.remote_id
        ));
    }
    if !peer_authorized_for_compute_cache_write(
        ctx.access_policy,
        ctx.cache_write_rule,
        &ctx.remote_id,
    ) {
        let existing = read_proof_cache_root_file(ctx.store_dir).map_err(|e| e.to_string())?;
        return Ok((false, existing.map(|r| r.to_hex())));
    }
    let current_root = read_proof_cache_root_file(ctx.store_dir).map_err(|e| e.to_string())?;
    let mut blobs = ShardedDiskBlobStore::open_existing(ctx.store_dir.join("blobs"))
        .map_err(|e| e.to_string())?;
    let receipt = put_proof_cache_entry(&mut blobs, current_root.as_ref(), entry)
        .map_err(|e| e.to_string())?;
    lock.write_root(receipt.new_cache_root())
        .map_err(|e| e.to_string())?;
    Ok((true, Some(receipt.new_cache_root().to_hex())))
}

fn eval_and_cache_pure_term_miss(
    ctx: &PureEvalExecutionContext<'_>,
    arena: &FlatDagArena,
    dag_root: &Blake3Hex32,
    input_digest: Blake3Hex32,
    cache_key: ProofCacheKey,
    args: &[u64],
) -> Result<ComputeWireResponse, String> {
    let prog = arena.to_store_world_prog().map_err(|e| e.to_string())?;
    let (return_value, step_count) = eval_pure_store_world_prog(&prog, args, ctx.cancelled)?;
    let output_digest =
        compute_pure_eval_output_digest(dag_root, &input_digest, return_value, step_count);
    remember_pure_eval_return_value(ctx.return_value_memo, &output_digest, return_value);
    let entry = ProofCacheEntry::new(
        cache_key,
        ProofCachePayload::PureTest {
            input_digest,
            output_digest: output_digest.clone(),
            passed: true,
            step_count,
        },
    )
    .map_err(|e| e.to_string())?;
    ctx.cache_misses.fetch_add(1, Ordering::AcqRel);
    let (cache_written, cache_root) = persist_pure_eval_cache_entry(ctx, &entry)?;
    Ok(ComputeWireResponse::EvalResult {
        ok: true,
        cache_hit: false,
        cache_written,
        output_digest: output_digest.to_hex(),
        return_value: Some(return_value),
        step_count,
        dag_root: dag_root.to_hex(),
        cache_root,
        execution_admitted: false,
    })
}

fn dispatch_eval_pure_term_sync(
    ctx: &PureEvalExecutionContext<'_>,
    branch: String,
    selector: String,
    args: Vec<u64>,
    isa_tag: String,
) -> Result<ComputeWireResponse, String> {
    check_not_cancelled(ctx.cancelled)?;
    if !access_allows_peer(ctx.access_policy, &ctx.remote_id) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{}` is not in allowed_peers",
            ctx.remote_id
        ));
    }
    if args.len() > MAX_COMPUTE_EVAL_ARGS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: argument count {} exceeds cap {MAX_COMPUTE_EVAL_ARGS}",
            args.len()
        ));
    }
    validate_cache_isa_tag(&isa_tag).map_err(|e| e.to_string())?;

    let (arena, dag_root, signature_digest, spec_id_opt) =
        load_and_verify_nfd1_for_selector(ctx.store_dir, &branch, &selector)?;
    let input_digest = compute_pure_eval_input_digest(&args);
    let cache_key = ProofCacheKey {
        dag_root: dag_root.clone(),
        spec_id: spec_id_opt.unwrap_or_else(|| dag_root.clone()),
        abi_id: derive_pure_eval_abi_id(&signature_digest, &input_digest),
        checker_id: UCM_COMPUTE_CHECKER_ID.to_string(),
        isa_tag,
        kind: ProofCacheKind::PureTest,
    };

    if let Some((output_digest, step_count, cache_root)) =
        try_lookup_pure_eval_cache(ctx.store_dir, &cache_key, &input_digest)?
    {
        let verified_ret =
            match lookup_pure_eval_return_value(ctx.return_value_memo, &output_digest) {
                Some(rv)
                    if compute_pure_eval_output_digest(
                        &dag_root,
                        &input_digest,
                        rv,
                        step_count,
                    ) == output_digest =>
                {
                    rv
                }
                _ => {
                    // Recover `return_value` on cold process restart and verify it matches the cached
                    // `NPC1` `(output_digest, step_count)` so clients can always verify `output_digest`.
                    let prog = arena.to_store_world_prog().map_err(|e| e.to_string())?;
                    let (rv, eval_steps) = eval_pure_store_world_prog(&prog, &args, ctx.cancelled)?;
                    if eval_steps != step_count
                        || compute_pure_eval_output_digest(&dag_root, &input_digest, rv, step_count)
                            != output_digest
                    {
                        return Err(format!(
                            "{E_COMPUTE_REMOTE_TAMPER}: cached NPC1 PureTest entry disagrees with \
                         re-evaluated pure StoreWorld output_digest"
                        ));
                    }
                    remember_pure_eval_return_value(ctx.return_value_memo, &output_digest, rv);
                    rv
                }
            };
        ctx.cache_hits.fetch_add(1, Ordering::AcqRel);
        return Ok(ComputeWireResponse::EvalResult {
            ok: true,
            cache_hit: true,
            cache_written: false,
            output_digest: output_digest.to_hex(),
            return_value: Some(verified_ret),
            step_count,
            dag_root: dag_root.to_hex(),
            cache_root: Some(cache_root.to_hex()),
            execution_admitted: false,
        });
    }
    eval_and_cache_pure_term_miss(ctx, &arena, &dag_root, input_digest, cache_key, &args)
}

const COMPUTE_REMOTE_EVOLVE_SPEC_DOMAIN: &[u8] = b"noble-remote-evolve-spec/v1\0";
const COMPUTE_REMOTE_EVOLVE_RESULT_DOMAIN: &[u8] = b"noble-remote-evolve-result/v1\0";
const REMOTE_EVOLVE_NLD1_PAYLOAD_DOMAIN: &[u8] = b"noble-lean-delta-export/v1\0";
const REMOTE_EVOLVE_SPEC_DEF: &str = "NobleRemoteEvolve.codeSpec";
const REMOTE_EVOLVE_CODE_DEF: &str = "NobleRemoteEvolve.kernelCodeRef";
const REMOTE_EVOLVE_TARGET_ROOT: &str = "NobleRemoteEvolve.bytearray_ref_ok";

struct RemoteEvolveBaseEnv {
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
}

fn remote_evolve_kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 100_000,
    }
}

fn remote_evolve_expected_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const(REMOTE_EVOLVE_SPEC_DEF.to_string()),
        OptionBNoStdExprAst::Const(REMOTE_EVOLVE_CODE_DEF.to_string()),
    )
}

fn push_remote_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_remote_str(out: &mut Vec<u8>, s: &str) {
    push_remote_var_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn find_remote_evolve_lean_bin_dir() -> Option<PathBuf> {
    for var in ["NOBLE_LEAN_BIN_DIR", "NOBLE_TOOLCHAIN_DIR"] {
        if let Some(dir) = std::env::var_os(var).filter(|v| !v.is_empty()) {
            let p = PathBuf::from(dir);
            if p.join("lean").is_file() && p.join("leanexport").is_file() {
                return Some(p);
            }
        }
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            if dir.join("lean").is_file() && dir.join("leanexport").is_file() {
                return Some(dir);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".local/share/noble-lean-4.35.0/bin");
        if candidate.join("lean").is_file() && candidate.join("leanexport").is_file() {
            return Some(candidate);
        }
    }
    None
}

fn find_remote_evolve_proofs_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("NOBLE_PROOFS_DIR").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(dir);
        if p.join("NobleByteArrayReflectSem.lean").is_file() {
            return Some(p);
        }
    }
    let manifest_rel =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
    if manifest_rel.join("NobleByteArrayReflectSem.lean").is_file() {
        return Some(manifest_rel);
    }
    if let Ok(cwd) = std::env::current_dir() {
        let cwd_rel = cwd.join("verification/gpu-lower/proofs");
        if cwd_rel.join("NobleByteArrayReflectSem.lean").is_file() {
            return Some(cwd_rel);
        }
    }
    None
}

fn export_real_lean435_remote_evolve_base_ndjson() -> Result<String, String> {
    if let Some(path) =
        std::env::var_os("NOBLE_BYTEARRAY_REF_BASE_NDJSON").filter(|v| !v.is_empty())
    {
        return std::fs::read_to_string(&path).map_err(|e| {
            format!(
                "read NOBLE_BYTEARRAY_REF_BASE_NDJSON `{}` failed: {e}",
                PathBuf::from(path).display()
            )
        });
    }
    let bin = find_remote_evolve_lean_bin_dir().ok_or_else(|| {
        "Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, or PATH".to_string()
    })?;
    let proofs_dir = find_remote_evolve_proofs_dir().ok_or_else(|| {
        "NobleByteArrayReflectSem.lean not found via NOBLE_PROOFS_DIR or verification/gpu-lower/proofs".to_string()
    })?;
    let src_path = proofs_dir.join("NobleByteArrayReflectSem.lean");
    let pid = std::process::id();
    let tag_dig = blake3::hash(format!("noble-remote-evolve-bref-{pid}").as_bytes());
    let tmp_dir =
        std::env::temp_dir().join(format!("noble-rem-bref-{pid}-{}", &tag_dig.to_hex()[..12]));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("create temp dir for ByteArrayRef base export failed: {e}"))?;
    let olean_path = tmp_dir.join("NobleByteArrayReflectSem.olean");
    let path_env = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let c_out = std::process::Command::new(bin.join("lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output();
    let compile_ok = match c_out {
        Ok(o) if o.status.success() => Ok(()),
        Ok(o) => Err(format!(
            "lean 4.35 compile NobleByteArrayReflectSem.lean failed: {}",
            String::from_utf8_lossy(&o.stderr)
        )),
        Err(e) => Err(format!("spawn lean 4.35 failed: {e}")),
    };
    if let Err(err) = compile_ok {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        return Err(err);
    }
    let e_out = std::process::Command::new(bin.join("leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("NobleByteArrayReflectSem")
        .arg("--")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor_eq")
        .output();
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let out = e_out.map_err(|e| format!("spawn leanexport 4.35 failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "leanexport 4.35 failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("leanexport UTF-8 error: {e}"))
}

fn encode_remote_evolve_bref_nld1(
    checkpoint: &BaseEnvCheckpoint,
    len_str: &str,
    hex_str: &str,
) -> Result<Vec<u8>, String> {
    let mut body: Vec<u8> = Vec::with_capacity(384);
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "NobleByteArrayReflect", // 2
        "ByteArrayRef",          // 3
        "mk",                    // 4
        "NobleRemoteEvolve",     // 5
        "codeSpec",              // 6
        "kernelCodeRef",         // 7
        "bytearray_ref_ok",      // 8
        "r",                     // 9
        len_str,                 // 10
        hex_str,                 // 11
    ];
    for s in strs {
        push_remote_str(&mut body, s);
    }
    let names: [(u32, u32); 10] = [
        (0, 0), // 1: Eq
        (1, 1), // 2: Eq.refl
        (0, 2), // 3: NobleByteArrayReflect
        (3, 3), // 4: NobleByteArrayReflect.ByteArrayRef
        (4, 4), // 5: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 5), // 6: NobleRemoteEvolve
        (6, 6), // 7: NobleRemoteEvolve.codeSpec
        (6, 7), // 8: NobleRemoteEvolve.kernelCodeRef
        (6, 8), // 9: NobleRemoteEvolve.bytearray_ref_ok
        (0, 9), // 10: r
    ];
    for (pre, si) in names {
        body.push(1u8);
        push_remote_var_u32(&mut body, pre);
        push_remote_var_u32(&mut body, si);
    }
    // Levels: 1 = Succ(0)
    body.push(1u8);
    push_remote_var_u32(&mut body, 0);

    // Exprs 0..20
    body.push(1);
    push_remote_var_u32(&mut body, 0); // 0: Prop
    body.push(0);
    push_remote_var_u32(&mut body, 0); // 1: b0
    body.push(2);
    push_remote_var_u32(&mut body, 4);
    push_remote_var_u32(&mut body, 0); // 2: Const ByteArrayRef []
    body.push(2);
    push_remote_var_u32(&mut body, 5);
    push_remote_var_u32(&mut body, 0); // 3: Const ByteArrayRef.mk []
    body.push(2);
    push_remote_var_u32(&mut body, 1);
    push_remote_var_u32(&mut body, 1);
    push_remote_var_u32(&mut body, 1); // 4: Const Eq [1]
    body.push(2);
    push_remote_var_u32(&mut body, 2);
    push_remote_var_u32(&mut body, 1);
    push_remote_var_u32(&mut body, 1); // 5: Const Eq.refl [1]
    body.push(5);
    push_remote_var_u32(&mut body, 10);
    body.push(0);
    push_remote_var_u32(&mut body, 2);
    push_remote_var_u32(&mut body, 0); // 6: ByteArrayRef -> Prop
    body.push(3);
    push_remote_var_u32(&mut body, 4);
    push_remote_var_u32(&mut body, 2); // 7: Eq ByteArrayRef
    body.push(3);
    push_remote_var_u32(&mut body, 7);
    push_remote_var_u32(&mut body, 1); // 8: Eq ByteArrayRef b0
    body.push(3);
    push_remote_var_u32(&mut body, 8);
    push_remote_var_u32(&mut body, 1); // 9: Eq ByteArrayRef b0 b0
    body.push(4);
    push_remote_var_u32(&mut body, 10);
    body.push(0);
    push_remote_var_u32(&mut body, 2);
    push_remote_var_u32(&mut body, 9); // 10: fun r => Eq ByteArrayRef r r
    body.push(7);
    push_remote_var_u32(&mut body, 10); // 11: NatLit(len_str)
    body.push(8);
    push_remote_var_u32(&mut body, 11); // 12: StrLit(hex_str)
    body.push(3);
    push_remote_var_u32(&mut body, 3);
    push_remote_var_u32(&mut body, 11); // 13: ByteArrayRef.mk len
    body.push(3);
    push_remote_var_u32(&mut body, 13);
    push_remote_var_u32(&mut body, 12); // 14: ByteArrayRef.mk len hex
    body.push(2);
    push_remote_var_u32(&mut body, 7);
    push_remote_var_u32(&mut body, 0); // 15: Const codeSpec []
    body.push(2);
    push_remote_var_u32(&mut body, 8);
    push_remote_var_u32(&mut body, 0); // 16: Const kernelCodeRef []
    body.push(3);
    push_remote_var_u32(&mut body, 15);
    push_remote_var_u32(&mut body, 16); // 17: codeSpec kernelCodeRef
    body.push(3);
    push_remote_var_u32(&mut body, 5);
    push_remote_var_u32(&mut body, 2); // 18: Eq.refl ByteArrayRef
    body.push(3);
    push_remote_var_u32(&mut body, 18);
    push_remote_var_u32(&mut body, 16); // 19: Eq.refl ByteArrayRef kernelCodeRef

    // Decl 0: Def NobleRemoteEvolve.codeSpec
    body.push(1);
    push_remote_var_u32(&mut body, 7);
    push_remote_var_u32(&mut body, 0);
    push_remote_var_u32(&mut body, 6);
    push_remote_var_u32(&mut body, 10);
    body.push(1);
    // Decl 1: Def NobleRemoteEvolve.kernelCodeRef
    body.push(1);
    push_remote_var_u32(&mut body, 8);
    push_remote_var_u32(&mut body, 0);
    push_remote_var_u32(&mut body, 2);
    push_remote_var_u32(&mut body, 14);
    body.push(1);
    // Decl 2: Thm NobleRemoteEvolve.bytearray_ref_ok
    body.push(2);
    push_remote_var_u32(&mut body, 9);
    push_remote_var_u32(&mut body, 0);
    push_remote_var_u32(&mut body, 17);
    push_remote_var_u32(&mut body, 19);

    let base_count = u32::try_from(checkpoint.base_decl_count())
        .map_err(|_| "remote evolve base_decl_count overflow".to_string())?;
    let mut wire = Vec::with_capacity(96 + body.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&checkpoint.closure_blake3());
    wire.extend_from_slice(&base_count.to_le_bytes());
    wire.extend_from_slice(&3u32.to_le_bytes());
    wire.extend_from_slice(&(strs.len() as u32).to_le_bytes());
    wire.extend_from_slice(&(names.len() as u32).to_le_bytes());
    wire.extend_from_slice(&1u32.to_le_bytes());
    wire.extend_from_slice(&20u32.to_le_bytes());
    let mut h = blake3::Hasher::new();
    h.update(REMOTE_EVOLVE_NLD1_PAYLOAD_DOMAIN);
    h.update(&wire);
    h.update(&body);
    wire.extend_from_slice(h.finalize().as_bytes());
    wire.extend_from_slice(&body);
    Ok(wire)
}

fn remote_evolve_base_env() -> Result<&'static RemoteEvolveBaseEnv, String> {
    static BASE: OnceLock<Result<RemoteEvolveBaseEnv, String>> = OnceLock::new();
    match BASE.get_or_init(|| {
        let limits = remote_evolve_kernel_limits();
        let base_ndjson = export_real_lean435_remote_evolve_base_ndjson()?;
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .map_err(|e| {
            format!(
                "remote evolve ByteArrayRef base checkpoint failed: {}",
                e.message
            )
        })?;
        let placeholder =
            encode_remote_evolve_bref_nld1(&checkpoint, "0", &encode_hex(&[0x11u8; 32]))?;
        let meaning_pin = derive_delta_meaning_closure_blake3_reflective(
            &checkpoint,
            &placeholder,
            &remote_evolve_expected_stmt(),
            REMOTE_EVOLVE_CODE_DEF,
            ReflectiveCodeLayout::Blake3ByteArrayRef,
            limits,
        )
        .map_err(|e| {
            format!(
                "remote evolve ByteArrayRef meaning pin failed: {}",
                e.message
            )
        })?;
        Ok(RemoteEvolveBaseEnv {
            checkpoint,
            meaning_pin,
        })
    }) {
        Ok(env) => Ok(env),
        Err(msg) => Err(msg.clone()),
    }
}

/// Compute canonical frozen `spec_id` for a pure StoreWorld `.nssa` source submitted over
/// `ComputeWireRequest::EvolveCandidate`.
pub fn compute_remote_evolve_spec_id(spec_nssa_source: &str) -> Result<Blake3Hex32, String> {
    if spec_nssa_source.len() > MAX_REMOTE_EVOLVE_NSSA_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: spec_nssa_source ({} B) exceeds cap ({MAX_REMOTE_EVOLVE_NSSA_BYTES} B)",
            spec_nssa_source.len()
        ));
    }
    let prog = parse_store_world_ssa(spec_nssa_source)
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: spec parse failed: {e}"))?;
    let arena = FlatDagArena::from_store_world_prog(&prog)
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: spec DAG build failed: {e}"))?;
    let mut h = blake3::Hasher::new();
    h.update(COMPUTE_REMOTE_EVOLVE_SPEC_DOMAIN);
    h.update(arena.root_digest().as_bytes());
    h.update(&(prog.arity() as u64).to_le_bytes());
    Ok(Blake3Hex32::from_bytes(*h.finalize().as_bytes()))
}

/// Inputs covered by [`compute_remote_evolve_result_digest`].
#[derive(Clone, Copy, Debug)]
pub struct RemoteEvolveResultDigestInputs<'a> {
    pub passed: bool,
    pub error_code: Option<&'a str>,
    pub spec_id: &'a str,
    pub isa_tag: &'a str,
    pub profile: &'a str,
    pub eval_kind: &'a str,
    pub code_bytes: u64,
    pub cic_steps: u64,
    pub code_blake3: &'a str,
    pub npkg_v3_blake3: Option<&'a str>,
    pub vectors_tested: u64,
    pub vectors_passed: u64,
    pub counterexample: Option<&'a [(String, i64)]>,
    pub cache_written: bool,
    pub cache_root: Option<&'a str>,
    pub execution_admitted: bool,
}

/// Compute canonical domain-separated BLAKE3 digest over ALL fields of
/// `ComputeWireResponse::EvolveCandidateResult` (zero wildcards).
#[must_use]
pub fn compute_remote_evolve_result_digest(
    inp: &RemoteEvolveResultDigestInputs<'_>,
) -> Blake3Hex32 {
    let RemoteEvolveResultDigestInputs {
        passed,
        error_code,
        spec_id,
        isa_tag,
        profile,
        eval_kind,
        code_bytes,
        cic_steps,
        code_blake3,
        npkg_v3_blake3,
        vectors_tested,
        vectors_passed,
        counterexample,
        cache_written,
        cache_root,
        execution_admitted,
    } = inp;
    let mut h = blake3::Hasher::new();
    h.update(COMPUTE_REMOTE_EVOLVE_RESULT_DOMAIN);
    let put_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    h.update(&[u8::from(*passed)]);
    put_str(&mut h, error_code.unwrap_or(""));
    put_str(&mut h, spec_id);
    put_str(&mut h, isa_tag);
    put_str(&mut h, profile);
    put_str(&mut h, eval_kind);
    h.update(&code_bytes.to_le_bytes());
    h.update(&cic_steps.to_le_bytes());
    put_str(&mut h, code_blake3);
    put_str(&mut h, npkg_v3_blake3.unwrap_or(""));
    h.update(&vectors_tested.to_le_bytes());
    h.update(&vectors_passed.to_le_bytes());
    match counterexample {
        Some(items) => {
            h.update(&[1u8]);
            h.update(&(items.len() as u64).to_le_bytes());
            for (k, v) in *items {
                put_str(&mut h, k);
                h.update(&v.to_le_bytes());
            }
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&[u8::from(*cache_written)]);
    put_str(&mut h, cache_root.unwrap_or(""));
    h.update(&[u8::from(*execution_admitted)]);
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

fn default_remote_evolve_vectors(arity: usize) -> Vec<Vec<u64>> {
    let seeds: [u64; 8] = [0, 1, 2, 7, 15, 64, 255, 1024];
    seeds
        .iter()
        .enumerate()
        .map(|(row, &base)| {
            (0..arity)
                .map(|col| base.wrapping_add((col as u64).wrapping_mul(3).wrapping_add(row as u64)))
                .collect()
        })
        .collect()
}

fn dispatch_evolve_candidate_sync(
    ctx: &PureEvalExecutionContext<'_>,
    req: ComputeEvolveClientRequest,
) -> Result<ComputeWireResponse, String> {
    check_not_cancelled(ctx.cancelled)?;
    if !access_allows_peer(ctx.access_policy, &ctx.remote_id) {
        return Err(format!(
            "{E_TRANSPORT_PEER_UNAUTHORIZED}: remote peer `{}` is not in allowed_peers",
            ctx.remote_id
        ));
    }
    validate_cache_isa_tag(&req.isa_tag).map_err(|e| e.to_string())?;
    if req.spec_nssa_source.len() > MAX_REMOTE_EVOLVE_NSSA_BYTES
        || req.candidate_nssa_source.len() > MAX_REMOTE_EVOLVE_NSSA_BYTES
    {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: evolve .nssa source exceeds cap ({MAX_REMOTE_EVOLVE_NSSA_BYTES} B)"
        ));
    }
    if req.diff_vectors.len() > MAX_REMOTE_EVOLVE_DIFF_VECTORS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: diff_vectors length {} exceeds cap {MAX_REMOTE_EVOLVE_DIFF_VECTORS}",
            req.diff_vectors.len()
        ));
    }
    if req.profile.is_empty() || req.profile.len() > 128 {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: profile length must be in 1..=128"
        ));
    }

    let expected_spec_id = Blake3Hex32::parse_hex(&req.spec_id)
        .map_err(|e| format!("{E_REMOTE_EVOLVE_SPEC_ID_MISMATCH}: invalid spec_id hex: {e}"))?;
    let actual_spec_id = compute_remote_evolve_spec_id(&req.spec_nssa_source)?;
    if actual_spec_id != expected_spec_id {
        return Err(format!(
            "{E_REMOTE_EVOLVE_SPEC_ID_MISMATCH}: submitted spec_id `{}` != computed `{}`",
            expected_spec_id.to_hex(),
            actual_spec_id.to_hex()
        ));
    }

    let spec_ast = parse_store_world_ssa(&req.spec_nssa_source)
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: spec parse failed: {e}"))?;
    let spec_arena = FlatDagArena::from_store_world_prog(&spec_ast)
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: spec DAG failed: {e}"))?;
    let spec_prog = spec_arena
        .to_store_world_prog()
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: spec reconstruct failed: {e}"))?;

    let vectors = if req.diff_vectors.is_empty() {
        default_remote_evolve_vectors(spec_prog.arity)
    } else {
        req.diff_vectors.clone()
    };

    let make_unsound = |code_bytes: u64,
                        code_blake3: String,
                        vectors_passed: u64,
                        cex: Vec<(String, i64)>|
     -> ComputeWireResponse {
        let error_code = Some(E_REMOTE_EVOLVE_CANDIDATE_UNSOUND.to_string());
        let counterexample = Some(cex);
        let result_blake3 = compute_remote_evolve_result_digest(&RemoteEvolveResultDigestInputs {
            passed: false,
            error_code: error_code.as_deref(),
            spec_id: &req.spec_id,
            isa_tag: &req.isa_tag,
            profile: &req.profile,
            eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK,
            code_bytes,
            cic_steps: 0,
            code_blake3: &code_blake3,
            npkg_v3_blake3: None,
            vectors_tested: vectors.len() as u64,
            vectors_passed,
            counterexample: counterexample.as_deref(),
            cache_written: false,
            cache_root: None,
            execution_admitted: false,
        })
        .to_hex();
        ComputeWireResponse::EvolveCandidateResult {
            passed: false,
            error_code,
            spec_id: req.spec_id.clone(),
            isa_tag: req.isa_tag.clone(),
            profile: req.profile.clone(),
            eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK.to_string(),
            code_bytes,
            cic_steps: 0,
            code_blake3,
            npkg_v3_blake3: None,
            vectors_tested: vectors.len() as u64,
            vectors_passed,
            counterexample,
            cache_written: false,
            cache_root: None,
            execution_admitted: false,
            result_blake3,
        }
    };

    let cand_src_digest = Blake3Hex32::of_bytes(req.candidate_nssa_source.as_bytes()).to_hex();
    let cand_ast = match parse_store_world_ssa(&req.candidate_nssa_source) {
        Ok(p) => p,
        Err(_) => {
            return Ok(make_unsound(
                0,
                cand_src_digest,
                0,
                vec![("parse_error".to_string(), 1)],
            ));
        }
    };
    let cand_arena = match FlatDagArena::from_store_world_prog(&cand_ast) {
        Ok(a) => a,
        Err(_) => {
            return Ok(make_unsound(
                0,
                cand_src_digest,
                0,
                vec![("dag_error".to_string(), 1)],
            ));
        }
    };
    let cand_prog = match cand_arena.to_store_world_prog() {
        Ok(p) => p,
        Err(_) => {
            return Ok(make_unsound(
                0,
                cand_src_digest,
                0,
                vec![("reconstruct_error".to_string(), 1)],
            ));
        }
    };
    if cand_prog.arity != spec_prog.arity {
        return Ok(make_unsound(
            0,
            cand_src_digest,
            0,
            vec![
                ("expected_arity".to_string(), spec_prog.arity as i64),
                ("observed_arity".to_string(), cand_prog.arity as i64),
            ],
        ));
    }

    let mut vectors_passed = 0u64;
    let mut total_eval_steps = 0u64;
    for (v_idx, args) in vectors.iter().enumerate() {
        let (exp_ret, _) = eval_pure_store_world_prog(&spec_prog, args, ctx.cancelled)?;
        match eval_pure_store_world_prog(&cand_prog, args, ctx.cancelled) {
            Ok((obs_ret, steps)) => {
                total_eval_steps = total_eval_steps.saturating_add(steps);
                if obs_ret != exp_ret {
                    let mut cex: Vec<(String, i64)> = args
                        .iter()
                        .enumerate()
                        .map(|(i, &a)| (format!("arg{i}"), i64::from_le_bytes(a.to_le_bytes())))
                        .collect();
                    cex.push(("vector_index".to_string(), v_idx as i64));
                    cex.push((
                        "expected_rc".to_string(),
                        i64::from_le_bytes(exp_ret.to_le_bytes()),
                    ));
                    cex.push((
                        "observed_rc".to_string(),
                        i64::from_le_bytes(obs_ret.to_le_bytes()),
                    ));
                    return Ok(make_unsound(0, cand_src_digest, vectors_passed, cex));
                }
                vectors_passed = vectors_passed.saturating_add(1);
            }
            Err(_) => {
                let mut cex: Vec<(String, i64)> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (format!("arg{i}"), i64::from_le_bytes(a.to_le_bytes())))
                    .collect();
                cex.push(("vector_index".to_string(), v_idx as i64));
                cex.push(("eval_error".to_string(), 1));
                return Ok(make_unsound(0, cand_src_digest, vectors_passed, cex));
            }
        }
    }

    // All differential checks passed: run honest O(1) ByteArrayRef binding directly over the
    // canonical NFD1 AST payload (`eval_kind = "ast_differential_precheck"`, `npkg_v3_blake3 = None`)
    // without fabricating any synthetic ELF64 stub or claiming lowered target machine bytes.
    let code_payload = cand_arena
        .encode_nfd1()
        .map_err(|e| format!("{E_COMPUTE_EVAL_FAILED}: encode candidate NFD1 failed: {e}"))?;
    if (code_payload.len() as u64) > BYTEARRAY_REF_MAX_CODE_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: candidate code payload exceeds ByteArrayRef cap"
        ));
    }
    let code_bytes = code_payload.len() as u64;
    let code_blake3_hex = Blake3Hex32::of_bytes(&code_payload).to_hex();
    let base_env = remote_evolve_base_env()?;
    let nld1_bytes = encode_remote_evolve_bref_nld1(
        &base_env.checkpoint,
        &code_payload.len().to_string(),
        &code_blake3_hex,
    )?;

    let abi_id = *blake3::hash(req.isa_tag.as_bytes()).as_bytes();
    let mut dpol = DeltaVerifyPolicy::for_target_root(REMOTE_EVOLVE_TARGET_ROOT);
    dpol.expected_statement = Some(remote_evolve_expected_stmt());
    dpol.limits = remote_evolve_kernel_limits();
    let kernel = NoStdLeanKernel::default();
    let kernel_report = kernel
        .verify_binary_delta_export_with_bytearray_ref(
            &base_env.checkpoint,
            &nld1_bytes,
            &dpol,
            REMOTE_EVOLVE_CODE_DEF.to_string(),
            base_env.meaning_pin,
            &code_payload,
        )
        .map_err(|e| {
            format!(
                "{E_COMPUTE_EVAL_FAILED}: ByteArrayRef replay failed: {}: {}",
                e.code, e.message
            )
        })?;
    let cic_steps = kernel_report.steps_used();
    if cic_steps >= BYTEARRAY_REF_MAX_CIC_STEPS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: ByteArrayRef CIC steps {cic_steps} exceeded cap \
             {BYTEARRAY_REF_MAX_CIC_STEPS}"
        ));
    }
    let npkg_v3_blake3: Option<String> = None;

    // Optional NPC1 cache persistence strictly gated by ComputeCacheWriteRule
    // (`execution_admitted=false`, output_digest bound to canonical NFD1 AST payload).
    let (cache_written, cache_root) = if ctx.store_dir.join("blobs").is_dir() {
        let cand_dag_root = Blake3Hex32::from_bytes(*cand_arena.root_digest().as_bytes());
        let input_digest = Blake3Hex32::of_bytes(req.candidate_nssa_source.as_bytes());
        let output_digest = Blake3Hex32::of_bytes(&code_payload);
        let cache_key = ProofCacheKey {
            dag_root: cand_dag_root,
            spec_id: expected_spec_id.clone(),
            abi_id: Blake3Hex32::from_bytes(abi_id),
            checker_id: UCM_REMOTE_EVOLVE_CHECKER_ID.to_string(),
            isa_tag: req.isa_tag.clone(),
            kind: ProofCacheKind::PureTest,
        };
        let entry = ProofCacheEntry::new(
            cache_key,
            ProofCachePayload::PureTest {
                input_digest,
                output_digest,
                passed: true,
                step_count: total_eval_steps.max(1),
            },
        )
        .map_err(|e| e.to_string())?;
        persist_pure_eval_cache_entry(ctx, &entry)?
    } else {
        (false, None)
    };

    let result_blake3 = compute_remote_evolve_result_digest(&RemoteEvolveResultDigestInputs {
        passed: true,
        error_code: None,
        spec_id: &req.spec_id,
        isa_tag: &req.isa_tag,
        profile: &req.profile,
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK,
        code_bytes,
        cic_steps,
        code_blake3: &code_blake3_hex,
        npkg_v3_blake3: npkg_v3_blake3.as_deref(),
        vectors_tested: vectors.len() as u64,
        vectors_passed,
        counterexample: None,
        cache_written,
        cache_root: cache_root.as_deref(),
        execution_admitted: false,
    })
    .to_hex();

    Ok(ComputeWireResponse::EvolveCandidateResult {
        passed: true,
        error_code: None,
        spec_id: req.spec_id,
        isa_tag: req.isa_tag,
        profile: req.profile,
        eval_kind: REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK.to_string(),
        code_bytes,
        cic_steps,
        code_blake3: code_blake3_hex,
        npkg_v3_blake3,
        vectors_tested: vectors.len() as u64,
        vectors_passed,
        counterexample: None,
        cache_written,
        cache_root,
        execution_admitted: false,
        result_blake3,
    })
}

async fn run_evolve_candidate_blocking(
    ctx: &MultiplexComputeAcceptShared,
    remote_id: EndpointId,
    permits: Arc<MultiplexComputeStreamPermits>,
    cancelled: Arc<AtomicBool>,
    req: ComputeEvolveClientRequest,
) -> Result<Result<ComputeWireResponse, String>, CoreError> {
    let store_dir = (*ctx.store_dir).clone();
    let access_policy = Arc::clone(&ctx.access_policy);
    let cache_write_rule = Arc::clone(&ctx.cache_write_rule);
    let cache_hits = Arc::clone(&ctx.cache_hits);
    let cache_misses = Arc::clone(&ctx.cache_misses);
    let return_value_memo = Arc::clone(&ctx.return_value_memo);
    tokio::task::spawn_blocking(move || {
        let _held = permits;
        let eval_ctx = PureEvalExecutionContext {
            store_dir: &store_dir,
            access_policy: &access_policy,
            cache_write_rule: &cache_write_rule,
            remote_id,
            cache_hits: &cache_hits,
            cache_misses: &cache_misses,
            return_value_memo: &return_value_memo,
            cancelled: &cancelled,
        };
        dispatch_evolve_candidate_sync(&eval_ctx, req)
    })
    .await
    .map_err(|e| CoreError::Transport(format!("compute evolve worker join failed: {e}")))
}

async fn write_multiplex_compute_err(
    send: &mut iroh::endpoint::SendStream,
    msg: &str,
) -> Result<(), CoreError> {
    let capped = truncate_utf8_bytes(msg, MAX_COMPUTE_ERR_PAYLOAD_BYTES);
    write_frame(send, COMPUTE_RESP_STATUS_ERR, capped.as_bytes()).await
}

async fn run_eval_pure_term_blocking(
    ctx: &MultiplexComputeAcceptShared,
    remote_id: EndpointId,
    permits: Arc<MultiplexComputeStreamPermits>,
    cancelled: Arc<AtomicBool>,
    req: ComputeEvalClientRequest,
) -> Result<Result<ComputeWireResponse, String>, CoreError> {
    let store_dir = (*ctx.store_dir).clone();
    let access_policy = Arc::clone(&ctx.access_policy);
    let cache_write_rule = Arc::clone(&ctx.cache_write_rule);
    let cache_hits = Arc::clone(&ctx.cache_hits);
    let cache_misses = Arc::clone(&ctx.cache_misses);
    let return_value_memo = Arc::clone(&ctx.return_value_memo);
    tokio::task::spawn_blocking(move || {
        let _held = permits;
        let eval_ctx = PureEvalExecutionContext {
            store_dir: &store_dir,
            access_policy: &access_policy,
            cache_write_rule: &cache_write_rule,
            remote_id,
            cache_hits: &cache_hits,
            cache_misses: &cache_misses,
            return_value_memo: &return_value_memo,
            cancelled: &cancelled,
        };
        dispatch_eval_pure_term_sync(&eval_ctx, req.branch, req.selector, req.args, req.isa_tag)
    })
    .await
    .map_err(|e| CoreError::Transport(format!("compute eval worker join failed: {e}")))
}

pub(crate) async fn handle_multiplex_compute_bi_stream(
    ctx: Arc<MultiplexComputeAcceptShared>,
    remote_id: EndpointId,
    send: &mut iroh::endpoint::SendStream,
    recv: &mut iroh::endpoint::RecvStream,
    permits: Arc<MultiplexComputeStreamPermits>,
    cancelled: Arc<AtomicBool>,
) -> Result<(), CoreError> {
    if !ensure_multiplex_compute_peer_authorized(&ctx, &remote_id, &cancelled, send).await? {
        return Ok(());
    }
    ctx.served_requests.fetch_add(1, Ordering::AcqRel);
    let req = match read_multiplex_compute_request(recv).await {
        Ok(r) => r,
        Err(msg) => return write_multiplex_compute_err(send, &msg).await,
    };
    if !ensure_multiplex_compute_peer_authorized(&ctx, &remote_id, &cancelled, send).await? {
        return Ok(());
    }
    let resp = match req {
        ComputeWireRequest::GetHealth => ComputeWireResponse::Health(ctx.metrics_snapshot()),
        ComputeWireRequest::EvalPureTerm {
            branch,
            selector,
            args,
            isa_tag,
        } => {
            let client_req = ComputeEvalClientRequest {
                branch,
                selector,
                args,
                isa_tag,
            };
            match run_eval_pure_term_blocking(&ctx, remote_id, permits, cancelled, client_req)
                .await?
            {
                Ok(r) => r,
                Err(msg) => return write_multiplex_compute_err(send, &msg).await,
            }
        }
        ComputeWireRequest::EvolveCandidate {
            spec_id,
            spec_nssa_source,
            candidate_nssa_source,
            isa_tag,
            profile,
            diff_vectors,
        } => {
            let client_req = ComputeEvolveClientRequest {
                spec_id,
                spec_nssa_source,
                candidate_nssa_source,
                isa_tag,
                profile,
                diff_vectors,
            };
            match run_evolve_candidate_blocking(&ctx, remote_id, permits, cancelled, client_req)
                .await?
            {
                Ok(r) => r,
                Err(msg) => return write_multiplex_compute_err(send, &msg).await,
            }
        }
    };
    let resp_bytes = serde_json::to_vec(&resp)
        .map_err(|e| CoreError::Transport(format!("encode compute response failed: {e}")))?;
    if resp_bytes.len() > MAX_COMPUTE_WIRE_RESP_BYTES {
        let msg = format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: response {} bytes exceeds \
             {MAX_COMPUTE_WIRE_RESP_BYTES}",
            resp_bytes.len()
        );
        return write_multiplex_compute_err(send, &msg).await;
    }
    write_frame(send, COMPUTE_RESP_STATUS_OK, &resp_bytes).await
}

async fn send_multiplex_compute_rpc(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
    req: &ComputeWireRequest,
) -> Result<ComputeWireResponse, String> {
    validate_target_peer_for_compute_profile(&peer_addr, profile)?;
    let req_bytes =
        serde_json::to_vec(req).map_err(|e| format!("encode compute request failed: {e}"))?;
    if req_bytes.len() > MAX_COMPUTE_EVAL_REQ_BYTES {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: outbound compute request {} bytes exceeds cap \
             {MAX_COMPUTE_EVAL_REQ_BYTES}",
            req_bytes.len()
        ));
    }
    let endpoint = bind_endpoint_with_profile(Vec::new(), secret_key, profile)
        .await
        .map_err(|e| e.to_string())?;
    let rpc_fut = async {
        let conn = endpoint
            .connect(peer_addr, UCM_COMPUTE_ALPN)
            .await
            .map_err(|e| format!("iroh compute connect failed: {}", format_error_chain(&e)))?;
        let (mut send, mut recv) = conn
            .open_bi()
            .await
            .map_err(|e| format!("iroh compute open_bi failed: {}", format_error_chain(&e)))?;
        write_frame(&mut send, COMPUTE_EVAL_REQ_KIND, &req_bytes)
            .await
            .map_err(|e| e.to_string())?;
        let (status, payload) = read_bounded_payload(&mut recv, MAX_COMPUTE_WIRE_RESP_BYTES)
            .await
            .map_err(|e| e.to_string())?;
        conn.close(0u32.into(), b"done");
        if status != COMPUTE_RESP_STATUS_OK {
            let msg = String::from_utf8_lossy(&payload).into_owned();
            return Err(format!("remote compute peer rejected request: {msg}"));
        }
        reject_duplicate_json_keys(&payload).map_err(|e| e.to_string())?;
        serde_json::from_slice(&payload)
            .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: malformed compute response JSON: {e}"))
    };
    let outcome = tokio::time::timeout(COMPUTE_STREAM_TIMEOUT, rpc_fut)
        .await
        .map_err(|_| "remote compute QUIC RPC timed out".to_string())?;
    endpoint.close().await;
    outcome
}

fn validate_compute_health_snapshot(
    snap: &UcmComputeServerMetricsSnapshot,
    expected_peer_id: &EndpointId,
) -> Result<(), String> {
    if snap.schema != UCM_COMPUTE_HEALTH_SCHEMA {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: GetHealth schema `{}` != `{UCM_COMPUTE_HEALTH_SCHEMA}`",
            snap.schema
        ));
    }
    if snap.service != "ucm-compute" {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: GetHealth service `{}` != `ucm-compute`",
            snap.service
        ));
    }
    if snap.endpoint_id != expected_peer_id.to_string() {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: GetHealth endpoint_id `{}` disagrees with dialed peer \
             `{expected_peer_id}`",
            snap.endpoint_id
        ));
    }
    if !TransportBindProfile::is_valid_label(&snap.bind_mode) {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: GetHealth unknown bind_mode `{}`",
            snap.bind_mode
        ));
    }
    Ok(())
}

/// Query a live [`crate::ucm_multiplex::IrohUcmMultiplexServer`]'s `noble-ucm-compute/v1` health
/// & metrics snapshot over QUIC using an explicit [`TransportBindProfile`].
pub async fn ucm_compute_health_over_quic_with_profile(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
) -> Result<UcmComputeServerMetricsSnapshot, String> {
    let expected_peer = peer_addr.id;
    let resp = send_multiplex_compute_rpc(
        peer_addr,
        secret_key,
        profile,
        &ComputeWireRequest::GetHealth,
    )
    .await?;
    match resp {
        ComputeWireResponse::Health(snap) => {
            validate_compute_health_snapshot(&snap, &expected_peer)?;
            Ok(snap)
        }
        ComputeWireResponse::EvalResult {
            ok: _,
            cache_hit: _,
            cache_written: _,
            output_digest: _,
            return_value: _,
            step_count: _,
            dag_root: _,
            cache_root: _,
            execution_admitted: _,
        }
        | ComputeWireResponse::EvolveCandidateResult {
            passed: _,
            error_code: _,
            spec_id: _,
            isa_tag: _,
            profile: _,
            eval_kind: _,
            code_bytes: _,
            cic_steps: _,
            code_blake3: _,
            npkg_v3_blake3: _,
            vectors_tested: _,
            vectors_passed: _,
            counterexample: _,
            cache_written: _,
            cache_root: _,
            execution_admitted: _,
            result_blake3: _,
        } => Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: unexpected non-Health response to GetHealth"
        )),
    }
}

struct EvalResultDigestCheck<'a> {
    args: &'a [u64],
    cache_hit: bool,
    cache_written: bool,
    output_digest: &'a str,
    return_value: Option<u64>,
    step_count: u64,
    dag_root: &'a str,
    cache_root: Option<&'a str>,
}

fn verify_eval_result_digests(chk: &EvalResultDigestCheck<'_>) -> Result<(), String> {
    let parsed_output = Blake3Hex32::parse_hex(chk.output_digest)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid output_digest hex: {e}"))?;
    let parsed_dag_root = Blake3Hex32::parse_hex(chk.dag_root)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid dag_root hex: {e}"))?;
    if let Some(root_hex) = chk.cache_root {
        let _ = Blake3Hex32::parse_hex(root_hex)
            .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid cache_root hex: {e}"))?;
    }
    if chk.cache_hit && chk.cache_written {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvalPureTerm cache_hit=true cannot set cache_written=true"
        ));
    }
    let Some(ret_val) = chk.return_value else {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvalPureTerm response missing return_value \
             (cannot verify output_digest for cache_hit={})",
            chk.cache_hit
        ));
    };
    let input_digest = compute_pure_eval_input_digest(chk.args);
    let expected_output =
        compute_pure_eval_output_digest(&parsed_dag_root, &input_digest, ret_val, chk.step_count);
    if parsed_output != expected_output {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvalPureTerm output_digest disagrees with \
             (dag_root, input_digest, return_value, step_count)"
        ));
    }
    Ok(())
}

/// Fail-closed client verification of a [`ComputeWireResponse`] to an `EvalPureTerm` request.
///
/// Enforces `execution_admitted == false`, `ok == true`, `step_count > 0`, forbids
/// `cache_hit && cache_written`, and ALWAYS requires `return_value: Some(_)` so `output_digest`
/// is cryptographically recomputed and checked for BOTH cache misses AND cache hits.
pub fn verify_remote_eval_response(
    req: &ComputeEvalClientRequest,
    resp: ComputeWireResponse,
) -> Result<UcmComputeEvalReport, String> {
    validate_eval_result_response(req, resp)
}

fn validate_eval_result_response(
    req: &ComputeEvalClientRequest,
    resp: ComputeWireResponse,
) -> Result<UcmComputeEvalReport, String> {
    let ComputeWireResponse::EvalResult {
        ok,
        cache_hit,
        cache_written,
        output_digest,
        return_value,
        step_count,
        dag_root,
        cache_root,
        execution_admitted,
    } = resp
    else {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: unexpected Health response to EvalPureTerm"
        ));
    };
    if execution_admitted {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvalPureTerm response forged execution_admitted=true"
        ));
    }
    if !ok || step_count == 0 {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvalPureTerm response invalid (ok={ok}, step_count={step_count})"
        ));
    }
    verify_eval_result_digests(&EvalResultDigestCheck {
        args: &req.args,
        cache_hit,
        cache_written,
        output_digest: &output_digest,
        return_value,
        step_count,
        dag_root: &dag_root,
        cache_root: cache_root.as_deref(),
    })?;
    Ok(UcmComputeEvalReport {
        ok,
        branch: req.branch.clone(),
        selector: req.selector.clone(),
        isa_tag: req.isa_tag.clone(),
        cache_hit,
        cache_written,
        output_digest,
        return_value,
        step_count,
        dag_root,
        cache_root,
        execution_admitted: false,
    })
}

/// Evaluate a pure StoreWorld `.nssa` term on a remote fleet peer over `noble-ucm-compute/v1`
/// with O(1) server-side `NPC1` memoization and honest `execution_admitted: false`.
pub async fn ucm_compute_eval_over_quic_with_profile(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
    req: ComputeEvalClientRequest,
) -> Result<UcmComputeEvalReport, String> {
    let _ = UcmBranchName::parse(&req.branch).map_err(|e| e.to_string())?;
    validate_cache_isa_tag(&req.isa_tag).map_err(|e| e.to_string())?;
    if req.args.len() > MAX_COMPUTE_EVAL_ARGS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: argument count {} exceeds cap {MAX_COMPUTE_EVAL_ARGS}",
            req.args.len()
        ));
    }
    let wire_req = ComputeWireRequest::EvalPureTerm {
        branch: req.branch.clone(),
        selector: req.selector.clone(),
        args: req.args.clone(),
        isa_tag: req.isa_tag.clone(),
    };
    let resp = send_multiplex_compute_rpc(peer_addr, secret_key, profile, &wire_req).await?;
    validate_eval_result_response(&req, resp)
}

/// Fail-closed client verification of a [`ComputeWireResponse`] to an `EvolveCandidate` request.
///
/// Enforces `execution_admitted == false`, `eval_kind == "ast_differential_precheck"`,
/// `npkg_v3_blake3 == None`, strict `isa_tag` validation, exact `spec_id`/`isa_tag`/`profile`
/// binding, canonical `result_blake3` digest recomputation over all fields, O(1) `cic_steps < 500`
/// on passing candidates, and exact `vectors_passed == vectors_tested`.
pub fn verify_remote_evolve_candidate_response(
    req: &ComputeEvolveClientRequest,
    resp: ComputeWireResponse,
) -> Result<UcmRemoteEvolveReport, String> {
    validate_cache_isa_tag(&req.isa_tag).map_err(|e| e.to_string())?;
    let ComputeWireResponse::EvolveCandidateResult {
        passed,
        error_code,
        spec_id,
        isa_tag,
        profile,
        eval_kind,
        code_bytes,
        cic_steps,
        code_blake3,
        npkg_v3_blake3,
        vectors_tested,
        vectors_passed,
        counterexample,
        cache_written,
        cache_root,
        execution_admitted,
        result_blake3,
    } = resp
    else {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: unexpected non-EvolveCandidateResult response"
        ));
    };
    if execution_admitted {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvolveCandidate response forged execution_admitted=true"
        ));
    }
    if eval_kind != REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvolveCandidate unexpected eval_kind `{eval_kind}` \
             (expected `{REMOTE_EVOLVE_EVAL_KIND_AST_PRECHECK}`)"
        ));
    }
    if npkg_v3_blake3.is_some() {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: ast_differential_precheck cannot report a lowered \
             npkg_v3_blake3"
        ));
    }
    if spec_id != req.spec_id || isa_tag != req.isa_tag || profile != req.profile {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvolveCandidate metadata mismatch (spec_id/isa_tag/profile)"
        ));
    }
    let _ = Blake3Hex32::parse_hex(&code_blake3)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid code_blake3 hex: {e}"))?;
    if let Some(ref root_hex) = cache_root {
        let _ = Blake3Hex32::parse_hex(root_hex)
            .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid cache_root hex: {e}"))?;
    }
    let parsed_result = Blake3Hex32::parse_hex(&result_blake3)
        .map_err(|e| format!("{E_COMPUTE_REMOTE_TAMPER}: invalid result_blake3 hex: {e}"))?;
    let expected_result = compute_remote_evolve_result_digest(&RemoteEvolveResultDigestInputs {
        passed,
        error_code: error_code.as_deref(),
        spec_id: &spec_id,
        isa_tag: &isa_tag,
        profile: &profile,
        eval_kind: &eval_kind,
        code_bytes,
        cic_steps,
        code_blake3: &code_blake3,
        npkg_v3_blake3: npkg_v3_blake3.as_deref(),
        vectors_tested,
        vectors_passed,
        counterexample: counterexample.as_deref(),
        cache_written,
        cache_root: cache_root.as_deref(),
        execution_admitted,
    });
    if parsed_result != expected_result {
        return Err(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: EvolveCandidate result_blake3 digest mismatch"
        ));
    }
    if passed {
        if cic_steps == 0 || cic_steps >= BYTEARRAY_REF_MAX_CIC_STEPS {
            return Err(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: passing EvolveCandidate reported out-of-range \
                 cic_steps={cic_steps}"
            ));
        }
        if code_bytes == 0 {
            return Err(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: passing EvolveCandidate missing canonical NFD1 \
                 code_bytes"
            ));
        }
        if vectors_tested == 0 || vectors_passed != vectors_tested {
            return Err(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: passing EvolveCandidate vector count mismatch \
                 ({vectors_passed}/{vectors_tested})"
            ));
        }
    }
    Ok(UcmRemoteEvolveReport {
        passed,
        error_code,
        spec_id,
        isa_tag,
        profile,
        eval_kind,
        code_bytes,
        cic_steps,
        code_blake3,
        npkg_v3_blake3: None,
        vectors_tested,
        vectors_passed,
        counterexample,
        cache_written,
        cache_root,
        execution_admitted: false,
        result_blake3,
    })
}

/// Dispatch an untrusted `.nssa` candidate against a frozen `spec_id` to a remote fleet peer
/// over the existing 3rd ALPN (`noble-ucm-compute/v1`) for differential + O(1) `ByteArrayRef`
/// `.npkg` v3 code-binding verification with honest `execution_admitted: false`.
pub async fn ucm_compute_evolve_candidate_over_quic_with_profile(
    peer_addr: EndpointAddr,
    secret_key: Option<SecretKey>,
    profile: &TransportBindProfile,
    req: ComputeEvolveClientRequest,
) -> Result<UcmRemoteEvolveReport, String> {
    validate_cache_isa_tag(&req.isa_tag).map_err(|e| e.to_string())?;
    let _ = Blake3Hex32::parse_hex(&req.spec_id)
        .map_err(|e| format!("{E_REMOTE_EVOLVE_SPEC_ID_MISMATCH}: invalid spec_id hex: {e}"))?;
    if req.spec_nssa_source.len() > MAX_REMOTE_EVOLVE_NSSA_BYTES
        || req.candidate_nssa_source.len() > MAX_REMOTE_EVOLVE_NSSA_BYTES
    {
        return Err(format!(
            "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: evolve .nssa source exceeds cap ({MAX_REMOTE_EVOLVE_NSSA_BYTES} B)"
        ));
    }
    if req.diff_vectors.len() > MAX_REMOTE_EVOLVE_DIFF_VECTORS {
        return Err(format!(
            "{E_COMPUTE_EVAL_FAILED}: diff_vectors length {} exceeds cap {MAX_REMOTE_EVOLVE_DIFF_VECTORS}",
            req.diff_vectors.len()
        ));
    }
    let wire_req = ComputeWireRequest::EvolveCandidate {
        spec_id: req.spec_id.clone(),
        spec_nssa_source: req.spec_nssa_source.clone(),
        candidate_nssa_source: req.candidate_nssa_source.clone(),
        isa_tag: req.isa_tag.clone(),
        profile: req.profile.clone(),
        diff_vectors: req.diff_vectors.clone(),
    };
    let resp = send_multiplex_compute_rpc(peer_addr, secret_key, profile, &wire_req).await?;
    verify_remote_evolve_candidate_response(&req, resp)
}

// ---------------------------------------------------------------------------
// CLI Handler (`noble-iroh-store ucm-remote-compute`)
// ---------------------------------------------------------------------------

fn print_cli_usage() {
    println!(
        "Usage: noble-iroh-store ucm-remote-compute --store-dir <DIR> \
         (--peer-addr-json <FILE|JSON> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
         --term <path|#hash> [--branch <main>] [--port <PORT>] [--relay-url <URL>] \
         [--bind-addr <IP:PORT>] [--secret-key-file <PATH>] [--allow-peer <ID>...] \
         [--verify-only] [--execd-socket <PATH>]\n\n\
         Pulls and verifies a term's NFD1 + .npkg v3 closure over live Iroh QUIC + 4 KiB Bao.\n\
         Optional `--execd-socket <PATH>` runs a fail-closed `noble-execd-rpc/v2` Health preflight.\n\
         Gate-17 executable RX admission and 64-byte linear continuation teleport require a \
         consumer-owned NpkgV3AdmissionPolicy + noble-embed SpecHandle."
    );
}

struct RawRemoteComputeCliFlags {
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
    term_selector: Option<String>,
    branch: Option<String>,
    execd_socket: Option<String>,
    verify_only: bool,
}

enum ParsedCliAction {
    Help,
    Run {
        store_dir: PathBuf,
        peer_addr: EndpointAddr,
        bind_profile: TransportBindProfile,
        secret_key_file: Option<PathBuf>,
        term_selector: String,
        branch: String,
        verify_only: bool,
        execd_socket: Option<PathBuf>,
    },
}

fn assign_remote_compute_flag_once(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("ucm-remote-compute: duplicate flag `{flag}`"));
    }
    if val.is_empty() || val.starts_with('-') {
        return Err(format!(
            "ucm-remote-compute: flag `{flag}` received missing or flag-like value `{val}`"
        ));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn push_remote_compute_allow_peer(
    peers: &mut BTreeSet<EndpointId>,
    val: &str,
) -> Result<(), String> {
    if val.is_empty() || val.starts_with('-') {
        return Err(format!(
            "ucm-remote-compute: flag `--allow-peer` received missing or flag-like value `{val}`"
        ));
    }
    let id: EndpointId = val
        .trim()
        .parse()
        .map_err(|e| format!("ucm-remote-compute: invalid --allow-peer `{val}`: {e}"))?;
    let _ = peers.insert(id);
    Ok(())
}

fn apply_remote_compute_flag_pair(
    raw: &mut RawRemoteComputeCliFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" => assign_remote_compute_flag_once(&mut raw.store_dir, val, flag)?,
        "--peer-addr-json" => assign_remote_compute_flag_once(&mut raw.peer_raw, val, flag)?,
        "--peer-host" => assign_remote_compute_flag_once(&mut raw.peer_host, val, flag)?,
        "--peer" => assign_remote_compute_flag_once(&mut raw.peer_id_raw, val, flag)?,
        "--fleet-json" => assign_remote_compute_flag_once(&mut raw.fleet_json_raw, val, flag)?,
        "--port" => assign_remote_compute_flag_once(&mut raw.port_raw, val, flag)?,
        "--relay-url" => assign_remote_compute_flag_once(&mut raw.relay_url_raw, val, flag)?,
        "--bind-addr" => assign_remote_compute_flag_once(&mut raw.bind_addr_raw, val, flag)?,
        "--secret-key-file" => assign_remote_compute_flag_once(&mut raw.secret_key_raw, val, flag)?,
        "--allow-peer" => push_remote_compute_allow_peer(&mut raw.allowed_peers, val)?,
        "--term" => assign_remote_compute_flag_once(&mut raw.term_selector, val, flag)?,
        "--branch" => assign_remote_compute_flag_once(&mut raw.branch, val, flag)?,
        "--execd-socket" => assign_remote_compute_flag_once(&mut raw.execd_socket, val, flag)?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_remote_compute_cli_flags(
    raw: RawRemoteComputeCliFlags,
) -> Result<ParsedCliAction, String> {
    let store_dir = raw
        .store_dir
        .ok_or_else(|| "ucm-remote-compute: missing required flag `--store-dir`".to_string())?;
    let term_selector = raw
        .term_selector
        .ok_or_else(|| "ucm-remote-compute: missing required flag `--term`".to_string())?;
    if let Some(ref peer_raw) = raw.peer_raw {
        if peer_raw.len() > MAX_CLI_PEER_ADDR_JSON_BYTES {
            return Err(format!(
                "{E_COMPUTE_WIRE_LIMIT_EXCEEDED}: --peer-addr-json {} bytes exceeds cap \
                 {MAX_CLI_PEER_ADDR_JSON_BYTES}",
                peer_raw.len()
            ));
        }
    }
    let udp_port = match raw.port_raw.as_deref() {
        Some(p) => Some(parse_udp_port_flag(p, "ucm-remote-compute")?),
        None => None,
    };
    let is_loopback_peer_json_only = raw.peer_raw.is_some()
        && raw.fleet_json_raw.is_none()
        && raw.relay_url_raw.is_none()
        && raw.bind_addr_raw.is_none();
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
        "ucm-remote-compute",
    )
    .map_err(|err| {
        if is_loopback_peer_json_only && err.contains(E_TRANSPORT_ADDR_FORBIDDEN) {
            format!("{E_COMPUTE_NON_LOOPBACK_PEER}: {err}")
        } else {
            err
        }
    })?
    .into_parts();
    if matches!(bind_profile, TransportBindProfile::LoopbackOnly) {
        validate_loopback_peer_addr(&peer_addr)?;
    }

    Ok(ParsedCliAction::Run {
        store_dir: PathBuf::from(store_dir),
        peer_addr,
        bind_profile,
        secret_key_file,
        term_selector,
        branch: raw.branch.unwrap_or_else(|| DEFAULT_UCM_BRANCH.to_string()),
        verify_only: raw.verify_only,
        execd_socket: raw.execd_socket.map(PathBuf::from),
    })
}

fn parse_cli_args(args: &[String]) -> Result<ParsedCliAction, String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        return Ok(ParsedCliAction::Help);
    }
    let mut raw = RawRemoteComputeCliFlags {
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
        term_selector: None,
        branch: None,
        execd_socket: None,
        verify_only: false,
    };
    let mut idx = 0usize;
    while idx < args.len() {
        let arg = args[idx].as_str();
        if arg == "--verify-only" {
            if raw.verify_only {
                return Err("ucm-remote-compute: duplicate flag `--verify-only`".to_string());
            }
            raw.verify_only = true;
            idx = idx.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_remote_compute_flag_pair(&mut raw, flag, val)? {
                idx = idx.saturating_add(1);
                continue;
            }
            return Err(format!(
                "ucm-remote-compute: unknown or unexpected argument `{arg}`"
            ));
        }
        let Some(val) = args.get(idx.saturating_add(1)) else {
            return match arg {
                "--store-dir" | "--peer-addr-json" | "--peer-host" | "--peer" | "--fleet-json"
                | "--port" | "--relay-url" | "--bind-addr" | "--secret-key-file"
                | "--allow-peer" | "--term" | "--branch" | "--execd-socket" => {
                    Err(format!("ucm-remote-compute: flag `{arg}` requires a value"))
                }
                _ => Err(format!(
                    "ucm-remote-compute: unknown or unexpected argument `{arg}`"
                )),
            };
        };
        if !apply_remote_compute_flag_pair(&mut raw, arg, val)? {
            return Err(format!(
                "ucm-remote-compute: unknown or unexpected argument `{arg}`"
            ));
        }
        idx = idx.saturating_add(2);
    }
    finalize_remote_compute_cli_flags(raw)
}

fn build_remote_compute_cli_json(
    store_dir: &std::path::Path,
    bind_profile: &TransportBindProfile,
    report: &crate::ucm_sync::UcmRemoteExecReport,
    verify_only: bool,
    execd_health: Option<serde_json::Value>,
) -> serde_json::Value {
    let closure_hex: Vec<String> = report
        .closure_blobs
        .iter()
        .map(Blake3Hex32::to_hex)
        .collect();
    serde_json::json!({
        "status": "ucm_remote_compute_closure_verified_policy_required_for_rx",
        "bind_profile": bind_profile.label(),
        "store_dir": store_dir.display().to_string(),
        "branch": report.branch,
        "snapshot_digest": report.snapshot_digest.to_hex(),
        "snapshot_generation": report.snapshot_generation,
        "term_path": report.term_path,
        "term_spec_id": report.term_spec_id.as_ref().map(Blake3Hex32::to_hex),
        "dag_blob": report.dag_blob.to_hex(),
        "dag_root": report.dag_root.to_hex(),
        "npkg_v3_blob": report.npkg_v3_blob.as_ref().map(Blake3Hex32::to_hex),
        "closure_blobs": closure_hex,
        "closure_attestation_blake3": report.closure_attestation_blake3.to_hex(),
        "blobs_transferred": report.blobs_transferred,
        "already_present_blobs": report.already_present_blobs,
        "bytes_transferred": report.bytes_transferred,
        "wire_fetches": report.wire_fetches,
        "verify_only": verify_only,
        "bao_verified": report.bao_verified,
        "closure_verified": report.closure_verified,
        "execd_health": execd_health,
        "gate17_rx_admitted": false,
        "execution_admitted": false,
        "boundary_note": CLI_GATE17_BOUNDARY_NOTE,
    })
}

/// CLI entrypoint for `noble-iroh-store ucm-remote-compute`.
pub async fn cmd_ucm_remote_compute(args: &[String]) -> Result<(), String> {
    let ParsedCliAction::Run {
        store_dir,
        peer_addr,
        bind_profile,
        secret_key_file,
        term_selector,
        branch,
        verify_only,
        execd_socket,
    } = parse_cli_args(args)?
    else {
        print_cli_usage();
        return Ok(());
    };
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };

    let execd_health = match execd_socket {
        Some(sock_path) => {
            let res = tokio::task::spawn_blocking(move || query_execd_health(&sock_path))
                .await
                .map_err(|e| format!("ucm-remote-compute: execd health task join failed: {e}"))?
                .map_err(|e| e.to_string())?;
            Some(res)
        }
        None => None,
    };

    let mode = if verify_only {
        RemoteExecMode::DryRun
    } else {
        RemoteExecMode::PersistVerified
    };

    let report = ucm_remote_exec_over_quic_bao_with_profile(
        &store_dir,
        peer_addr,
        &branch,
        &term_selector,
        mode,
        secret_key,
        &bind_profile,
    )
    .await?;

    let out = build_remote_compute_cli_json(
        &store_dir,
        &bind_profile,
        &report,
        verify_only,
        execd_health,
    );
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}
