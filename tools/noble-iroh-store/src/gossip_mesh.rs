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

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, EndpointId};
use serde::{Deserialize, Serialize};
use tokio::sync::Semaphore;
use tokio::task::{JoinHandle, JoinSet};

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort,
    AuthorId, Blake3Hex32, BlobStorePort, BundleHash, ContractId, CoreError, DocIndexEntry,
    DocIndexPort, ImplBundle, SlotTablePort, SpecId, SwapOutcome, VerifiedImplSlot,
    WorldStoreSyncEngine, MAX_BUNDLE_BYTES,
};
use crate::disk_store::{
    gc_unreferenced_blobs, load_or_create_node_secret_key, DataDirLayout, DiskBlobStore,
    DiskDocIndex, DiskPeerBook, GcReport, MAX_GOSSIP_INV_ENTRIES,
};
use crate::fs_slot::{AtomicFsSlotTable, SlotDirRecoveryReport};
use crate::iroh_transport::{
    fetch_blob_via_endpoint, handle_world_store_bi_stream, read_bounded_payload, write_frame,
    PerPeerStreamLimiter, MAX_STREAMS_PER_PEER, NOBLE_WORLD_STORE_ALPN, WORLD_STORE_STREAM_TIMEOUT,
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
/// Hard cap on concurrent inbound QUIC connections handled by `spawn_accept_loop`.
pub const MAX_CONCURRENT_QUIC_CONNS: usize = 64;
/// Hard cap on concurrent inbound gossip QUIC bidirectional streams across all connections.
pub const MAX_CONCURRENT_QUIC_STREAMS: usize = 256;
/// Hard cap on concurrent inbound world-store QUIC bidirectional streams (isolated from gossip).
pub const MAX_CONCURRENT_WORLD_STORE_STREAMS: usize = 128;
/// Hard cap on concurrent blocking `AdmissionVerifierPort` subprocess jobs.
pub const MAX_CONCURRENT_VERIFIER_JOBS: usize = 8;
/// Hard cap on concurrent in-flight announcement fetch/verify operations.
pub const MAX_IN_FLIGHT_ANNOUNCES: usize = 256;
/// Hard cap on transitive non-seed peers accepted from any single peer `EndpointId`.
pub const MAX_LEARNED_PEERS_PER_SENDER: usize = 8;
/// Number of invalid/malicious announcements from one peer before strike backoff triggers.
pub const MAX_PEER_STRIKES_BEFORE_BACKOFF: u32 = 4;
/// Hard cap on tracked per-peer strike/intake state records.
pub const MAX_TRACKED_PEER_RECORDS: usize = 512;
/// Default production per-peer message limit per rate-limiting window.
pub const DEFAULT_PEER_QUOTA_MAX_MESSAGES: u32 = 128;
/// Default production per-peer byte limit per rate-limiting window (8 MiB).
pub const DEFAULT_PEER_QUOTA_MAX_BYTES: u64 = 8 * 1024 * 1024;
/// Default production per-peer rate-limiting window length in seconds.
pub const DEFAULT_PEER_QUOTA_WINDOW_SECS: u64 = 60;
/// Default production maximum tracked peers in `PeerQuotaTracker`.
pub const DEFAULT_PEER_QUOTA_MAX_TRACKED_PEERS: usize = MAX_TRACKED_PEER_RECORDS;
/// Hard cap on pinned `(spec_id, contract_id, abi_id)` bindings per node.
pub const MAX_SUBSCRIBED_SPEC_BINDINGS: usize = 4096;
/// Fail-closed error code when an admitted/incoming bundle mismatches a pinned `(spec_id, contract_id, abi_id)` slot binding.
pub const E_GOSSIP_SPEC_BINDING_MISMATCH: &str = "E_GOSSIP_SPEC_BINDING_MISMATCH";
/// Fail-closed error code when two conflicting `(spec_id, contract_id)` bindings target the same `abi_id`.
pub const E_GOSSIP_SPEC_BINDING_CONFLICT: &str = "E_GOSSIP_SPEC_BINDING_CONFLICT";

/// Closed fail-closed mismatch reason when verifying a bundle or receipt against a pinned [`SubscribedSpecBinding`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecBindingMismatch {
    AbiIdMismatch {
        expected: AbiId,
        actual: AbiId,
    },
    SpecIdMismatch {
        abi_id: AbiId,
        expected: SpecId,
        actual: SpecId,
    },
    ContractIdMismatch {
        abi_id: AbiId,
        expected: ContractId,
        actual: ContractId,
    },
}

impl fmt::Display for SpecBindingMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AbiIdMismatch { expected, actual } => write!(
                f,
                "abi_id mismatch: expected {}, got {}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::SpecIdMismatch {
                abi_id,
                expected,
                actual,
            } => write!(
                f,
                "spec_id mismatch for abi_id {}: expected {}, got {}",
                abi_id.to_hex(),
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::ContractIdMismatch {
                abi_id,
                expected,
                actual,
            } => write!(
                f,
                "contract_id mismatch for abi_id {}: expected {}, got {}",
                abi_id.to_hex(),
                expected.to_hex(),
                actual.to_hex()
            ),
        }
    }
}

impl std::error::Error for SpecBindingMismatch {}

/// Pinned 3-layer caller identity `(spec_id, contract_id, abi_id)` bound to a subscribed
/// gossip slot.
///
/// Whenever an `abi_id` has a [`SubscribedSpecBinding`], BOTH local `publish_and_gossip`
/// admission and remote gossip intake enforce exact equality on `spec_id`, `contract_id`,
/// and `abi_id` fail-closed, quarantining `(bundle_hash, abi_id)` on any mismatch.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SubscribedSpecBinding {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
}

impl SubscribedSpecBinding {
    #[must_use]
    pub const fn new(spec_id: SpecId, contract_id: ContractId, abi_id: AbiId) -> Self {
        Self {
            spec_id,
            contract_id,
            abi_id,
        }
    }

    pub fn parse_hex(spec_hex: &str, contract_hex: &str, abi_hex: &str) -> Result<Self, CoreError> {
        Ok(Self {
            spec_id: SpecId::parse_hex(spec_hex)?,
            contract_id: ContractId::parse_hex(contract_hex)?,
            abi_id: AbiId::parse_hex(abi_hex)?,
        })
    }

    /// Parse a colon-separated triple `<spec_id>:<contract_id>:<abi_id>` (64 lowercase hex each).
    pub fn parse_colon_triple(raw: &str) -> Result<Self, CoreError> {
        let mut parts = raw.split(':');
        let Some(spec_hex) = parts.next() else {
            return Err(CoreError::InvalidDigest(
                "expected <spec_id>:<contract_id>:<abi_id>".to_string(),
            ));
        };
        let Some(contract_hex) = parts.next() else {
            return Err(CoreError::InvalidDigest(
                "expected <spec_id>:<contract_id>:<abi_id>".to_string(),
            ));
        };
        let Some(abi_hex) = parts.next() else {
            return Err(CoreError::InvalidDigest(
                "expected <spec_id>:<contract_id>:<abi_id>".to_string(),
            ));
        };
        if parts.next().is_some() {
            return Err(CoreError::InvalidDigest(
                "expected exactly 3 colon-separated digests <spec_id>:<contract_id>:<abi_id>"
                    .to_string(),
            ));
        }
        Self::parse_hex(spec_hex, contract_hex, abi_hex)
    }

    #[must_use]
    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    #[must_use]
    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    #[must_use]
    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    /// Fail-closed check that `bundle`'s `(abi_id, spec_id, contract_id)` exactly match this pinned binding.
    pub fn verify_bundle_identity(&self, bundle: &ImplBundle) -> Result<(), SpecBindingMismatch> {
        let Self {
            spec_id,
            contract_id,
            abi_id,
        } = self;
        if bundle.abi_id() != abi_id {
            return Err(SpecBindingMismatch::AbiIdMismatch {
                expected: abi_id.clone(),
                actual: bundle.abi_id().clone(),
            });
        }
        if bundle.spec_id() != spec_id {
            return Err(SpecBindingMismatch::SpecIdMismatch {
                abi_id: abi_id.clone(),
                expected: spec_id.clone(),
                actual: bundle.spec_id().clone(),
            });
        }
        if bundle.contract_id() != contract_id {
            return Err(SpecBindingMismatch::ContractIdMismatch {
                abi_id: abi_id.clone(),
                expected: contract_id.clone(),
                actual: bundle.contract_id().clone(),
            });
        }
        Ok(())
    }

    /// Fail-closed check that a verifier-minted `AdmissionReceipt`'s `(abi_id, spec_id, contract_id)`
    /// exactly match this pinned binding.
    pub fn verify_receipt_identity(
        &self,
        receipt: &AdmissionReceipt,
    ) -> Result<(), SpecBindingMismatch> {
        let Self {
            spec_id,
            contract_id,
            abi_id,
        } = self;
        if receipt.abi_id() != abi_id {
            return Err(SpecBindingMismatch::AbiIdMismatch {
                expected: abi_id.clone(),
                actual: receipt.abi_id().clone(),
            });
        }
        if receipt.spec_id() != spec_id {
            return Err(SpecBindingMismatch::SpecIdMismatch {
                abi_id: abi_id.clone(),
                expected: spec_id.clone(),
                actual: receipt.spec_id().clone(),
            });
        }
        if receipt.contract_id() != contract_id {
            return Err(SpecBindingMismatch::ContractIdMismatch {
                abi_id: abi_id.clone(),
                expected: contract_id.clone(),
                actual: receipt.contract_id().clone(),
            });
        }
        Ok(())
    }
}

fn insert_spec_binding(
    table: &mut BTreeMap<AbiId, SubscribedSpecBinding>,
    binding: SubscribedSpecBinding,
) -> Result<(), CoreError> {
    if let Some(existing) = table.get(&binding.abi_id) {
        if existing == &binding {
            return Ok(());
        }
        return Err(CoreError::Transport(format!(
            "{E_GOSSIP_SPEC_BINDING_CONFLICT}: abi_id {} already pinned to (spec_id={}, contract_id={}), refusing conflicting binding (spec_id={}, contract_id={})",
            binding.abi_id.to_hex(),
            existing.spec_id.to_hex(),
            existing.contract_id.to_hex(),
            binding.spec_id.to_hex(),
            binding.contract_id.to_hex(),
        )));
    }
    if table.len() >= MAX_SUBSCRIBED_SPEC_BINDINGS {
        return Err(CoreError::Transport(format!(
            "{E_GOSSIP_SPEC_BINDING_CONFLICT}: pinned spec binding capacity ({MAX_SUBSCRIBED_SPEC_BINDINGS}) exceeded"
        )));
    }
    table.insert(binding.abi_id.clone(), binding);
    Ok(())
}

/// Per-peer DoS rate-limiting and byte-volume quota policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeerQuotaPolicy {
    pub max_messages_per_window: u32,
    pub max_bytes_per_window: u64,
    pub window_secs: u64,
    pub max_tracked_peers: usize,
}

impl PeerQuotaPolicy {
    /// Production default per-peer quota policy.
    #[must_use]
    pub const fn default_production() -> Self {
        Self {
            max_messages_per_window: DEFAULT_PEER_QUOTA_MAX_MESSAGES,
            max_bytes_per_window: DEFAULT_PEER_QUOTA_MAX_BYTES,
            window_secs: DEFAULT_PEER_QUOTA_WINDOW_SECS,
            max_tracked_peers: DEFAULT_PEER_QUOTA_MAX_TRACKED_PEERS,
        }
    }

    /// Strictly validate every quota bound via Verus-verified `gossip_peer_core`.
    pub fn validate(&self) -> Result<(), PeerQuotaRejection> {
        let Self {
            max_messages_per_window,
            max_bytes_per_window,
            window_secs,
            max_tracked_peers,
        } = *self;
        let cfg = noble_pcc_core::gossip_peer_core::PeerQuotaConfig {
            max_messages_per_window,
            max_bytes_per_window,
            window_secs,
            max_tracked_peers,
        };
        noble_pcc_core::gossip_peer_core::validate_peer_quota_config(cfg).map_err(|err| match err {
            noble_pcc_core::gossip_peer_core::PeerQuotaError::InvalidMaxMessages => {
                PeerQuotaRejection::InvalidPolicy("max_messages_per_window must be >= 1")
            }
            noble_pcc_core::gossip_peer_core::PeerQuotaError::InvalidMaxBytes => {
                PeerQuotaRejection::InvalidPolicy("max_bytes_per_window must be >= 1")
            }
            noble_pcc_core::gossip_peer_core::PeerQuotaError::InvalidWindowSecs => {
                PeerQuotaRejection::InvalidPolicy("window_secs must be >= 1")
            }
            noble_pcc_core::gossip_peer_core::PeerQuotaError::InvalidMaxTrackedPeers
            | noble_pcc_core::gossip_peer_core::PeerQuotaError::MessageLimitExceeded
            | noble_pcc_core::gossip_peer_core::PeerQuotaError::ByteLimitExceeded
            | noble_pcc_core::gossip_peer_core::PeerQuotaError::TrackedPeerCapacityExceeded => {
                PeerQuotaRejection::InvalidPolicy("max_tracked_peers must be >= 1")
            }
        })
    }
}

/// Closed fail-closed rejection reason from [`PeerQuotaTracker`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeerQuotaRejection {
    MessageLimitExceeded {
        peer_id: EndpointId,
        messages_in_window: u32,
        max_messages_per_window: u32,
    },
    ByteLimitExceeded {
        peer_id: EndpointId,
        bytes_in_window: u64,
        max_bytes_per_window: u64,
    },
    TrackedPeerCapacityExceeded {
        peer_id: EndpointId,
        max_tracked_peers: usize,
    },
    InvalidPolicy(&'static str),
}

impl fmt::Display for PeerQuotaRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MessageLimitExceeded {
                peer_id,
                messages_in_window,
                max_messages_per_window,
            } => write!(
                f,
                "peer {peer_id} exceeded message quota ({messages_in_window}/{max_messages_per_window} msgs/window)"
            ),
            Self::ByteLimitExceeded {
                peer_id,
                bytes_in_window,
                max_bytes_per_window,
            } => write!(
                f,
                "peer {peer_id} exceeded byte quota ({bytes_in_window}/{max_bytes_per_window} bytes/window)"
            ),
            Self::TrackedPeerCapacityExceeded {
                peer_id,
                max_tracked_peers,
            } => write!(
                f,
                "peer {peer_id} rejected: tracked peer quota table full (max {max_tracked_peers})"
            ),
            Self::InvalidPolicy(msg) => write!(f, "invalid peer quota policy: {msg}"),
        }
    }
}

impl std::error::Error for PeerQuotaRejection {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PeerWindowUsage {
    window_start_secs: u64,
    messages: u32,
    bytes: u64,
}

/// Pure deterministic FCIS per-peer DoS rate-limiting & byte-quota tracker.
///
/// Zero ambient wall-clock calls: callers supply explicit monotonic `now_secs: u64`.
/// Tracks peers in a strictly bounded `BTreeMap` (`<= policy.max_tracked_peers`) and fails closed
/// on floods or table exhaustion without evicting active rate-limited peers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerQuotaTracker {
    policy: PeerQuotaPolicy,
    peers: BTreeMap<EndpointId, PeerWindowUsage>,
    rejections_total: u64,
}

impl PeerQuotaTracker {
    /// Construct a validated bounded [`PeerQuotaTracker`].
    pub fn new(policy: PeerQuotaPolicy) -> Result<Self, PeerQuotaRejection> {
        policy.validate()?;
        Ok(Self {
            policy,
            peers: BTreeMap::new(),
            rejections_total: 0,
        })
    }

    #[must_use]
    pub const fn policy(&self) -> PeerQuotaPolicy {
        self.policy
    }

    #[must_use]
    pub fn tracked_peer_count(&self) -> usize {
        self.peers.len()
    }

    #[must_use]
    pub const fn rejections_total(&self) -> u64 {
        self.rejections_total
    }

    /// Inspect current `(messages, bytes, window_start_secs)` recorded for `peer_id`.
    #[must_use]
    pub fn peer_usage(&self, peer_id: &EndpointId) -> Option<(u32, u64, u64)> {
        self.peers
            .get(peer_id)
            .map(|u| (u.messages, u.bytes, u.window_start_secs))
    }

    /// Check and record one inbound message of `message_bytes` from `peer_id` at deterministic
    /// monotonic timestamp `now_secs`. Fails closed and increments `rejections_total` on violation.
    pub fn check_and_record(
        &mut self,
        peer_id: EndpointId,
        message_bytes: u64,
        now_secs: u64,
    ) -> Result<(), PeerQuotaRejection> {
        let PeerQuotaPolicy {
            max_messages_per_window,
            max_bytes_per_window,
            window_secs,
            max_tracked_peers,
        } = self.policy;
        let core_cfg = noble_pcc_core::gossip_peer_core::PeerQuotaConfig {
            max_messages_per_window,
            max_bytes_per_window,
            window_secs,
            max_tracked_peers,
        };

        if let Some(usage) = self.peers.get_mut(&peer_id) {
            let prev_state = noble_pcc_core::gossip_peer_core::PeerWindowState {
                window_start_secs: usage.window_start_secs,
                messages: usage.messages,
                bytes: usage.bytes,
            };
            match noble_pcc_core::gossip_peer_core::evaluate_existing_peer_quota(
                core_cfg,
                prev_state,
                message_bytes,
                now_secs,
            ) {
                Ok(next) => {
                    usage.window_start_secs = next.window_start_secs;
                    usage.messages = next.messages;
                    usage.bytes = next.bytes;
                    return Ok(());
                }
                Err(noble_pcc_core::gossip_peer_core::PeerQuotaError::MessageLimitExceeded) => {
                    let messages_in_window =
                        if now_secs.saturating_sub(usage.window_start_secs) >= window_secs {
                            0
                        } else {
                            usage.messages
                        };
                    self.rejections_total = self.rejections_total.saturating_add(1);
                    return Err(PeerQuotaRejection::MessageLimitExceeded {
                        peer_id,
                        messages_in_window,
                        max_messages_per_window,
                    });
                }
                Err(noble_pcc_core::gossip_peer_core::PeerQuotaError::ByteLimitExceeded) => {
                    let bytes_in_window =
                        if now_secs.saturating_sub(usage.window_start_secs) >= window_secs {
                            0
                        } else {
                            usage.bytes
                        };
                    self.rejections_total = self.rejections_total.saturating_add(1);
                    return Err(PeerQuotaRejection::ByteLimitExceeded {
                        peer_id,
                        bytes_in_window,
                        max_bytes_per_window,
                    });
                }
                Err(_) => {
                    self.rejections_total = self.rejections_total.saturating_add(1);
                    return Err(PeerQuotaRejection::InvalidPolicy("invalid peer quota policy"));
                }
            }
        }

        // New peer: prune only expired windows first; NEVER evict active tracked peers.
        if self.peers.len() >= max_tracked_peers {
            self.peers
                .retain(|_, st| now_secs.saturating_sub(st.window_start_secs) < window_secs);
        }
        match noble_pcc_core::gossip_peer_core::evaluate_new_peer_quota(
            core_cfg,
            self.peers.len(),
            message_bytes,
            now_secs,
        ) {
            Ok(next) => {
                self.peers.insert(
                    peer_id,
                    PeerWindowUsage {
                        window_start_secs: next.window_start_secs,
                        messages: next.messages,
                        bytes: next.bytes,
                    },
                );
                Ok(())
            }
            Err(noble_pcc_core::gossip_peer_core::PeerQuotaError::TrackedPeerCapacityExceeded) => {
                self.rejections_total = self.rejections_total.saturating_add(1);
                Err(PeerQuotaRejection::TrackedPeerCapacityExceeded {
                    peer_id,
                    max_tracked_peers,
                })
            }
            Err(noble_pcc_core::gossip_peer_core::PeerQuotaError::MessageLimitExceeded) => {
                self.rejections_total = self.rejections_total.saturating_add(1);
                Err(PeerQuotaRejection::MessageLimitExceeded {
                    peer_id,
                    messages_in_window: 0,
                    max_messages_per_window,
                })
            }
            Err(noble_pcc_core::gossip_peer_core::PeerQuotaError::ByteLimitExceeded) => {
                self.rejections_total = self.rejections_total.saturating_add(1);
                Err(PeerQuotaRejection::ByteLimitExceeded {
                    peer_id,
                    bytes_in_window: 0,
                    max_bytes_per_window,
                })
            }
            Err(_) => {
                self.rejections_total = self.rejections_total.saturating_add(1);
                Err(PeerQuotaRejection::InvalidPolicy("invalid peer quota policy"))
            }
        }
    }
}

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
    pub quota_rejections: u64,
}

/// Summary of one periodic gossip maintenance round.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GossipRoundReport {
    pub peers_contacted: usize,
    pub peers_discovered: usize,
    pub bundles_reannounced: usize,
}

/// Configuration for initializing a persistent `GossipMeshNode`.
///
/// For first-class pinned `(spec_id, contract_id, abi_id)` slot admission, call
/// [`GossipMeshConfig::with_spec_bindings`] or construct [`PinnedGossipMeshConfig`]
/// directly and pass it to [`GossipMeshNode::open_and_bind_pinned`].
#[derive(Debug, Clone)]
pub struct GossipMeshConfig {
    pub data_dir: PathBuf,
    pub subscribed_abis: Vec<AbiId>,
    pub seed_peers: Vec<EndpointAddr>,
    pub peer_exchange: PeerExchangePolicy,
}

impl GossipMeshConfig {
    /// Attach explicit pinned `(spec_id, contract_id, abi_id)` slot bindings to this config.
    #[must_use]
    pub fn with_spec_bindings(
        self,
        subscribed_spec_bindings: Vec<SubscribedSpecBinding>,
    ) -> PinnedGossipMeshConfig {
        let Self {
            data_dir,
            subscribed_abis,
            seed_peers,
            peer_exchange,
        } = self;
        PinnedGossipMeshConfig {
            data_dir,
            subscribed_abis,
            subscribed_spec_bindings,
            seed_peers,
            peer_exchange,
        }
    }
}

/// Configuration for initializing a persistent `GossipMeshNode` with mandatory pinned
/// `(spec_id, contract_id, abi_id)` slot admission bindings.
#[derive(Debug, Clone)]
pub struct PinnedGossipMeshConfig {
    pub data_dir: PathBuf,
    pub subscribed_abis: Vec<AbiId>,
    pub subscribed_spec_bindings: Vec<SubscribedSpecBinding>,
    pub seed_peers: Vec<EndpointAddr>,
    pub peer_exchange: PeerExchangePolicy,
}

impl From<GossipMeshConfig> for PinnedGossipMeshConfig {
    fn from(config: GossipMeshConfig) -> Self {
        config.with_spec_bindings(Vec::new())
    }
}

type AnnounceDedupKey = (BundleHash, AbiId, u64, u64);
type QuarantineKey = (BundleHash, AbiId);

/// Bounded FIFO-evicting map for per-peer strike and transitive intake tracking.
#[derive(Debug, Clone)]
struct BoundedPeerMap<V> {
    capacity: usize,
    map: BTreeMap<EndpointId, V>,
    order: VecDeque<EndpointId>,
}

impl<V> BoundedPeerMap<V> {
    fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            map: BTreeMap::new(),
            order: VecDeque::new(),
        }
    }

    fn get(&self, id: &EndpointId) -> Option<&V> {
        self.map.get(id)
    }

    fn get_mut(&mut self, id: &EndpointId) -> Option<&mut V> {
        self.map.get_mut(id)
    }

    fn insert(&mut self, id: EndpointId, value: V) {
        if let std::collections::btree_map::Entry::Occupied(mut e) = self.map.entry(id) {
            e.insert(value);
            return;
        }
        while self.map.len() >= self.capacity {
            if let Some(oldest) = self.order.pop_front() {
                self.map.remove(&oldest);
            } else {
                break;
            }
        }
        self.map.insert(id, value);
        self.order.push_back(id);
    }
}

#[derive(Debug, Clone, Copy)]
struct PeerStrikeRecord {
    strikes: u32,
    blocked_until_epoch: u64,
}

struct MeshInnerState {
    peer_book: DiskPeerBook,
    seen_announces: BoundedKeySet<AnnounceDedupKey>,
    in_flight_announces: BTreeSet<AnnounceDedupKey>,
    quarantined: BoundedKeySet<QuarantineKey>,
    peer_strikes: BoundedPeerMap<PeerStrikeRecord>,
    peer_quota: PeerQuotaTracker,
    world_store_peer_quota: PeerQuotaTracker,
    learned_peers_by_sender: BoundedPeerMap<usize>,
    backoff_epoch: u64,
    subscribed_spec_bindings: BTreeMap<AbiId, SubscribedSpecBinding>,
    engine: WorldStoreSyncEngine,
    slots: AtomicFsSlotTable,
    peer_exchange: PeerExchangePolicy,
    announces_received: u64,
    announces_forwarded: u64,
    announces_quarantined: u64,
    announces_deduped: u64,
    slots_admitted_or_swapped: u64,
}

impl MeshInnerState {
    fn is_peer_rate_limited(&self, peer_id: &EndpointId) -> bool {
        match self.peer_strikes.get(peer_id) {
            Some(rec) => rec.blocked_until_epoch > self.backoff_epoch,
            None => false,
        }
    }

    fn record_peer_strike(&mut self, peer_id: EndpointId) -> u32 {
        let next_strikes = self
            .peer_strikes
            .get(&peer_id)
            .map(|r| r.strikes.saturating_add(1))
            .unwrap_or(1);
        let blocked_until_epoch = if next_strikes >= MAX_PEER_STRIKES_BEFORE_BACKOFF {
            let exp = next_strikes
                .saturating_sub(MAX_PEER_STRIKES_BEFORE_BACKOFF)
                .min(6);
            let rounds = 2u64.saturating_pow(exp);
            self.backoff_epoch.saturating_add(rounds)
        } else {
            0
        };
        self.peer_strikes.insert(
            peer_id,
            PeerStrikeRecord {
                strikes: next_strikes,
                blocked_until_epoch,
            },
        );
        next_strikes
    }

    fn try_learn_transitive_peer(&mut self, sender_id: EndpointId, candidate: EndpointAddr) -> bool {
        if self.peer_book.is_seed(&candidate.id) {
            return false;
        }
        if self.peer_book.contains(&candidate.id) {
            return self.peer_book.upsert_learned_peer(candidate);
        }
        let used = self
            .learned_peers_by_sender
            .get(&sender_id)
            .copied()
            .unwrap_or(0);
        if used >= MAX_LEARNED_PEERS_PER_SENDER {
            return false;
        }
        if self.peer_book.upsert_learned_peer(candidate) {
            let next = used.saturating_add(1);
            if let Some(slot) = self.learned_peers_by_sender.get_mut(&sender_id) {
                *slot = next;
            } else {
                self.learned_peers_by_sender.insert(sender_id, next);
            }
            return true;
        }
        false
    }
}

struct InFlightGuard {
    state: Arc<Mutex<MeshInnerState>>,
    key: AnnounceDedupKey,
}

impl Drop for InFlightGuard {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.state.lock() {
            guard.in_flight_announces.remove(&self.key);
        }
    }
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
    started_at: Instant,
    conn_sem: Arc<Semaphore>,
    stream_sem: Arc<Semaphore>,
    world_store_stream_sem: Arc<Semaphore>,
    gossip_peer_streams: PerPeerStreamLimiter,
    world_store_peer_streams: PerPeerStreamLimiter,
    verifier_sem: Arc<Semaphore>,
}

impl GossipMeshNode {
    /// Open `--data-dir`, restore deterministic `node.key` + persisted blobs/docs/peers/slots,
    /// and bind a real `iroh::Endpoint` serving BOTH `noble-world-store/v1` and `noble-world-gossip/v1`
    /// with the default production per-peer quota policy.
    pub async fn open_and_bind(
        config: GossipMeshConfig,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<(Self, SlotDirRecoveryReport), CoreError> {
        Self::open_and_bind_pinned(
            PinnedGossipMeshConfig::from(config),
            PeerQuotaPolicy::default_production(),
            verifier,
        )
        .await
    }

    /// Open `--data-dir` and bind a real `iroh::Endpoint` with mandatory pinned
    /// `(spec_id, contract_id, abi_id)` slot bindings and the default production quota policy.
    pub async fn open_and_bind_with_spec_bindings(
        config: GossipMeshConfig,
        subscribed_spec_bindings: Vec<SubscribedSpecBinding>,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<(Self, SlotDirRecoveryReport), CoreError> {
        Self::open_and_bind_pinned(
            config.with_spec_bindings(subscribed_spec_bindings),
            PeerQuotaPolicy::default_production(),
            verifier,
        )
        .await
    }

    /// Open `--data-dir` and bind a real `iroh::Endpoint` with an explicit [`PeerQuotaPolicy`].
    pub async fn open_and_bind_with_quota(
        config: GossipMeshConfig,
        quota_policy: PeerQuotaPolicy,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<(Self, SlotDirRecoveryReport), CoreError> {
        Self::open_and_bind_pinned(PinnedGossipMeshConfig::from(config), quota_policy, verifier)
            .await
    }

    /// Open `--data-dir` and bind a real `iroh::Endpoint` with explicit [`PinnedGossipMeshConfig`]
    /// and [`PeerQuotaPolicy`].
    ///
    /// Fails closed if `subscribed_spec_bindings` contains conflicting `(spec_id, contract_id)`
    /// entries for the same `abi_id`, or if a recovered on-disk slot conflicts with a pinned binding.
    pub async fn open_and_bind_pinned(
        config: PinnedGossipMeshConfig,
        quota_policy: PeerQuotaPolicy,
        verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
    ) -> Result<(Self, SlotDirRecoveryReport), CoreError> {
        let peer_quota = PeerQuotaTracker::new(quota_policy)
            .map_err(|err| CoreError::Transport(err.to_string()))?;
        let world_store_peer_quota = PeerQuotaTracker::new(PeerQuotaPolicy::default_production())
            .map_err(|err| CoreError::Transport(err.to_string()))?;
        let PinnedGossipMeshConfig {
            data_dir,
            subscribed_abis,
            subscribed_spec_bindings,
            seed_peers,
            peer_exchange,
        } = config;

        let mut pinned_bindings: BTreeMap<AbiId, SubscribedSpecBinding> = BTreeMap::new();
        for binding in subscribed_spec_bindings {
            insert_spec_binding(&mut pinned_bindings, binding)?;
        }

        let layout = DataDirLayout::open(data_dir)?;
        let secret_key = load_or_create_node_secret_key(&layout)?;
        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf())?;
        let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf())?;
        let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf())?;
        let recovery = slots.recover_slot_dir()?;

        for committed in &recovery.valid_committed_slots {
            if let Some(binding) = pinned_bindings.get(&committed.abi_id) {
                if committed.spec_id != binding.spec_id
                    || committed.contract_id != binding.contract_id
                {
                    return Err(CoreError::Transport(format!(
                        "{E_GOSSIP_SPEC_BINDING_MISMATCH}: recovered on-disk slot for abi_id {} has (spec_id={}, contract_id={}), expected pinned (spec_id={}, contract_id={})",
                        committed.abi_id.to_hex(),
                        committed.spec_id.to_hex(),
                        committed.contract_id.to_hex(),
                        binding.spec_id.to_hex(),
                        binding.contract_id.to_hex(),
                    )));
                }
            }
        }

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
            if peer.id != self_id && peer_book.register_seed_peer(peer) {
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
        for abi in pinned_bindings.keys() {
            engine.subscribe(abi.clone());
        }

        let state = Arc::new(Mutex::new(MeshInnerState {
            peer_book,
            seen_announces: BoundedKeySet::new(MAX_GOSSIP_INV_ENTRIES),
            in_flight_announces: BTreeSet::new(),
            quarantined: BoundedKeySet::new(MAX_GOSSIP_INV_ENTRIES),
            peer_strikes: BoundedPeerMap::new(MAX_TRACKED_PEER_RECORDS),
            peer_quota,
            world_store_peer_quota,
            learned_peers_by_sender: BoundedPeerMap::new(MAX_TRACKED_PEER_RECORDS),
            backoff_epoch: 0,
            subscribed_spec_bindings: pinned_bindings,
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
                started_at: Instant::now(),
                conn_sem: Arc::new(Semaphore::new(MAX_CONCURRENT_QUIC_CONNS)),
                stream_sem: Arc::new(Semaphore::new(MAX_CONCURRENT_QUIC_STREAMS)),
                world_store_stream_sem: Arc::new(Semaphore::new(
                    MAX_CONCURRENT_WORLD_STORE_STREAMS,
                )),
                gossip_peer_streams: PerPeerStreamLimiter::new(
                    MAX_STREAMS_PER_PEER,
                    MAX_TRACKED_PEER_RECORDS,
                ),
                world_store_peer_streams: PerPeerStreamLimiter::new(
                    MAX_STREAMS_PER_PEER,
                    MAX_TRACKED_PEER_RECORDS,
                ),
                verifier_sem: Arc::new(Semaphore::new(MAX_CONCURRENT_VERIFIER_JOBS)),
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

    /// Pin an explicit `(spec_id, contract_id, abi_id)` binding in runtime state and
    /// subscribe `abi_id` on the local sync engine.
    ///
    /// Fails closed if a conflicting `(spec_id, contract_id)` is already pinned or committed
    /// in memory for the same `abi_id`.
    pub fn pin_spec_binding(&self, binding: SubscribedSpecBinding) -> Result<(), CoreError> {
        let mut guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        if let Some(slot) = guard.slots.current_slot(&binding.abi_id) {
            if slot.spec_id() != &binding.spec_id || slot.contract_id() != &binding.contract_id {
                return Err(CoreError::Transport(format!(
                    "{E_GOSSIP_SPEC_BINDING_CONFLICT}: active slot for abi_id {} has (spec_id={}, contract_id={}), cannot pin conflicting (spec_id={}, contract_id={})",
                    binding.abi_id.to_hex(),
                    slot.spec_id().to_hex(),
                    slot.contract_id().to_hex(),
                    binding.spec_id.to_hex(),
                    binding.contract_id.to_hex(),
                )));
            }
        }
        let abi = binding.abi_id.clone();
        insert_spec_binding(&mut guard.subscribed_spec_bindings, binding)?;
        guard.engine.subscribe(abi);
        Ok(())
    }

    /// Return all currently pinned `(spec_id, contract_id, abi_id)` bindings sorted by `abi_id`.
    pub fn subscribed_spec_bindings(&self) -> Result<Vec<SubscribedSpecBinding>, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard.subscribed_spec_bindings.values().cloned().collect())
    }

    /// Return the pinned `(spec_id, contract_id, abi_id)` binding for `abi_id`, if any.
    pub fn spec_binding_for_abi(
        &self,
        abi_id: &AbiId,
    ) -> Result<Option<SubscribedSpecBinding>, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard.subscribed_spec_bindings.get(abi_id).cloned())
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

    /// Return current strike count recorded against a remote peer `EndpointId`.
    pub fn peer_strikes(&self, peer_id: &EndpointId) -> Result<u32, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard
            .peer_strikes
            .get(peer_id)
            .map(|r| r.strikes)
            .unwrap_or(0))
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
            quota_rejections: guard.peer_quota.rejections_total(),
        })
    }

    /// Return total inbound gossip messages rejected by per-peer DoS quota enforcement.
    pub fn quota_rejections(&self) -> Result<u64, CoreError> {
        let guard = self
            .state
            .lock()
            .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
        Ok(guard.peer_quota.rejections_total())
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
        let peer_id = peer_addr.id;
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
                    if p.id != self_addr.id
                        && !guard.peer_book.contains(&p.id)
                        && guard.try_learn_transitive_peer(peer_id, p)
                    {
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
    /// If this node has a pinned [`SubscribedSpecBinding`] for `bundle.abi_id()`, BOTH
    /// `bundle.spec_id()` and `bundle.contract_id()` MUST match fail-closed BEFORE the bundle
    /// is persisted, admitted to the local slot, or gossiped. On mismatch, `(bundle_hash, abi_id)`
    /// is quarantined immediately and the committed slot is untouched.
    ///
    /// If this node is subscribed to `bundle.abi_id()`, it also verifies and commits locally
    /// through `AdmissionVerifierPort` -> `AtomicFsSlotTable`.
    pub async fn publish_and_gossip(
        &self,
        author: AuthorId,
        bundle: &ImplBundle,
    ) -> Result<BundleHash, CoreError> {
        let wire_bytes = bundle.to_wire_bytes()?;
        let blob_hash = BundleHash::of_bytes(&wire_bytes);
        let quarantine_key = (blob_hash.clone(), bundle.abi_id().clone());

        // Fail-closed pre-check against pinned `(spec_id, contract_id, abi_id)` binding
        // BEFORE persisting to disk, admitting locally, or gossiping to peers.
        let is_subscribed = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            if let Some(binding) = guard.subscribed_spec_bindings.get(bundle.abi_id()) {
                if let Err(mismatch) = binding.verify_bundle_identity(bundle) {
                    guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                    guard.quarantined.insert(quarantine_key);
                    return Err(CoreError::Transport(format!(
                        "{E_GOSSIP_SPEC_BINDING_MISMATCH}: {mismatch}"
                    )));
                }
            }
            guard.engine.subscribed_abis().contains(bundle.abi_id())
        };

        // If subscribed locally, verify across AdmissionVerifierPort before committing locally.
        if is_subscribed {
            let _verify_permit = tokio::time::timeout(
                GOSSIP_RPC_TIMEOUT,
                Arc::clone(&self.verifier_sem).acquire_owned(),
            )
            .await
            .map_err(|_| CoreError::Verifier("timed out waiting for verifier semaphore".to_string()))?
            .map_err(|_| CoreError::Verifier("verifier semaphore closed".to_string()))?;
            let verifier = Arc::clone(&self.verifier);
            let bundle_clone = bundle.clone();
            let verdict = tokio::task::spawn_blocking(move || verifier.verify_bundle(&bundle_clone))
                .await
                .map_err(|e| CoreError::Verifier(format!("verifier task join error: {e}")))?;
            drop(_verify_permit);
            if let AdmissionVerdict::Verified(receipt) = verdict {
                if receipt.spec_id() != bundle.spec_id()
                    || receipt.contract_id() != bundle.contract_id()
                    || receipt.abi_id() != bundle.abi_id()
                    || receipt.artifact_blake3() != bundle.artifact_blake3()
                    || receipt.bundle_blake3() != bundle.bundle_blake3()
                {
                    let mut guard = self
                        .state
                        .lock()
                        .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                    guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                    guard.quarantined.insert(quarantine_key);
                    return Err(CoreError::Transport(
                        "local verifier receipt identity disagrees with published bundle (quarantined)"
                            .to_string(),
                    ));
                }
                let mut guard = self
                    .state
                    .lock()
                    .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
                let MeshInnerState {
                    peer_book: _,
                    seen_announces: _,
                    in_flight_announces: _,
                    quarantined,
                    peer_strikes: _,
                    peer_quota: _,
                    world_store_peer_quota: _,
                    learned_peers_by_sender: _,
                    backoff_epoch: _,
                    subscribed_spec_bindings,
                    engine,
                    slots,
                    peer_exchange: _,
                    announces_received: _,
                    announces_forwarded: _,
                    announces_quarantined,
                    announces_deduped: _,
                    slots_admitted_or_swapped,
                } = &mut *guard;
                if let Some(binding) = subscribed_spec_bindings.get(bundle.abi_id()) {
                    if let Err(mismatch) = binding
                        .verify_bundle_identity(bundle)
                        .and_then(|()| binding.verify_receipt_identity(&receipt))
                    {
                        *announces_quarantined = announces_quarantined.saturating_add(1);
                        quarantined.insert(quarantine_key);
                        return Err(CoreError::Transport(format!(
                            "{E_GOSSIP_SPEC_BINDING_MISMATCH}: {mismatch}"
                        )));
                    }
                }
                if let Ok(SwapOutcome::InstalledInitial { .. } | SwapOutcome::HotSwapped { .. }) =
                    engine.admit_verified_receipt(bundle.clone(), *receipt, slots)
                {
                    *slots_admitted_or_swapped = slots_admitted_or_swapped.saturating_add(1);
                }
            }
        }

        let stored_hash = self.blobs.put_blob(&wire_bytes)?;
        let entry = DocIndexEntry {
            key: bundle.doc_key(),
            author,
            blob_hash: stored_hash.clone(),
            claimed_len: wire_bytes.len() as u64,
        };
        self.docs.publish_entry(entry)?;

        let dedup_key = (
            stored_hash.clone(),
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
            bundle_hash: stored_hash.to_hex(),
            step_bound: bundle.claimed_step_bound(),
            stack_bytes: bundle.claimed_stack_bytes(),
            hop_ttl: MAX_GOSSIP_HOPS,
        };

        for peer in peers {
            match send_gossip_message(&self.endpoint, peer, &announce).await {
                Ok(_) | Err(_) => {}
            }
        }

        Ok(stored_hash)
    }

    /// Execute one periodic gossip maintenance round: advance strike-backoff epoch,
    /// hello all known peers, evict unreachable non-seed peers, and re-announce valid bundles.
    pub async fn gossip_round(&self) -> Result<GossipRoundReport, CoreError> {
        {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard.backoff_epoch = guard.backoff_epoch.saturating_add(1);
        }
        let peers = self.known_peers()?;
        let mut peers_contacted = 0usize;
        let mut peers_discovered = 0usize;

        let mut evicted_any = false;
        for peer in peers {
            let peer_id = peer.id;
            match self.connect_and_hello(peer).await {
                Ok(new_peers) => {
                    peers_contacted = peers_contacted.saturating_add(1);
                    peers_discovered = peers_discovered.saturating_add(new_peers);
                }
                Err(_) => {
                    if let Ok(mut guard) = self.state.lock() {
                        if guard.peer_book.evict_non_seed_peer(&peer_id) {
                            evicted_any = true;
                        }
                    }
                }
            }
        }
        if evicted_any {
            let guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard.peer_book.save()?;
        }

        let current_peers = self.known_peers()?;
        let pinned_bindings = {
            let guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard.subscribed_spec_bindings.clone()
        };
        let entries = self.docs.list_all_entries()?;
        let mut bundles_reannounced = 0usize;

        for entry in entries.into_iter().take(MAX_GOSSIP_INV_ENTRIES) {
            if let Ok(raw) = self.blobs.get_blob(&entry.blob_hash, MAX_BUNDLE_BYTES) {
                if let Ok(bundle) = ImplBundle::from_wire_bytes(&raw) {
                    if let Some(binding) = pinned_bindings.get(bundle.abi_id()) {
                        if binding.verify_bundle_identity(&bundle).is_err() {
                            continue;
                        }
                    }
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
    /// and `NOBLE_WORLD_GOSSIP_ALPN` under isolated per-ALPN semaphores, per-peer stream
    /// concurrency & rate quotas, and strict stream timeouts.
    pub fn spawn_accept_loop(&self) -> JoinHandle<()> {
        let node = self.clone();
        tokio::spawn(async move {
            let mut conn_tasks: JoinSet<()> = JoinSet::new();
            while let Some(incoming) = node.endpoint.accept().await {
                while conn_tasks.try_join_next().is_some() {}
                let Ok(conn_permit) = Arc::clone(&node.conn_sem).try_acquire_owned() else {
                    drop(incoming);
                    continue;
                };
                let node_conn = node.clone();
                conn_tasks.spawn(async move {
                    let _conn_permit = conn_permit;
                    let Ok(Ok(conn)) =
                        tokio::time::timeout(GOSSIP_RPC_TIMEOUT, incoming).await
                    else {
                        return;
                    };
                    let alpn = conn.alpn().to_vec();
                    let remote_id = conn.remote_id();
                    let mut stream_tasks: JoinSet<()> = JoinSet::new();
                    while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                        while stream_tasks.try_join_next().is_some() {}
                        if alpn.as_slice() == NOBLE_WORLD_STORE_ALPN {
                            let Ok(store_permit) =
                                Arc::clone(&node_conn.world_store_stream_sem).try_acquire_owned()
                            else {
                                continue;
                            };
                            let Some(peer_guard) =
                                node_conn.world_store_peer_streams.try_acquire(remote_id)
                            else {
                                drop(store_permit);
                                continue;
                            };
                            let now_secs = node_conn.started_at.elapsed().as_secs();
                            let quota_ok = node_conn
                                .state
                                .lock()
                                .ok()
                                .map(|mut g| {
                                    g.world_store_peer_quota
                                        .check_and_record(remote_id, 4, now_secs)
                                })
                                .unwrap_or(Ok(()));
                            if let Err(rej) = quota_ok {
                                let msg = format!("world-store peer quota exceeded: {rej}");
                                let _ = tokio::time::timeout(
                                    GOSSIP_RPC_TIMEOUT,
                                    write_frame(&mut send, GOSSIP_STATUS_ERR, msg.as_bytes()),
                                )
                                .await;
                                drop(peer_guard);
                                drop(store_permit);
                                continue;
                            }
                            let node_stream = node_conn.clone();
                            stream_tasks.spawn(async move {
                                let _store_permit = store_permit;
                                let _peer_guard = peer_guard;
                                match tokio::time::timeout(
                                    WORLD_STORE_STREAM_TIMEOUT,
                                    handle_world_store_bi_stream(
                                        &node_stream.blobs,
                                        &node_stream.docs,
                                        &mut send,
                                        &mut recv,
                                    ),
                                )
                                .await
                                {
                                    Ok(Ok(())) | Ok(Err(_)) | Err(_) => {}
                                }
                            });
                        } else if alpn.as_slice() == NOBLE_WORLD_GOSSIP_ALPN {
                            let Ok(gossip_permit) =
                                Arc::clone(&node_conn.stream_sem).try_acquire_owned()
                            else {
                                continue;
                            };
                            let Some(peer_guard) =
                                node_conn.gossip_peer_streams.try_acquire(remote_id)
                            else {
                                drop(gossip_permit);
                                continue;
                            };
                            let node_stream = node_conn.clone();
                            stream_tasks.spawn(async move {
                                let _gossip_permit = gossip_permit;
                                let _peer_guard = peer_guard;
                                match tokio::time::timeout(
                                    GOSSIP_RPC_TIMEOUT.saturating_mul(4),
                                    node_stream.handle_gossip_bi_stream(
                                        remote_id,
                                        &mut send,
                                        &mut recv,
                                    ),
                                )
                                .await
                                {
                                    Ok(Ok(())) | Ok(Err(_)) | Err(_) => {}
                                }
                            });
                        } else {
                            let _ = tokio::time::timeout(
                                GOSSIP_RPC_TIMEOUT,
                                write_frame(&mut send, GOSSIP_STATUS_ERR, b"unsupported alpn"),
                            )
                            .await;
                        }
                    }
                    while stream_tasks.join_next().await.is_some() {}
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
        tokio::time::timeout(GOSSIP_RPC_TIMEOUT, recv.read_exact(&mut len_buf))
            .await
            .map_err(|_| CoreError::Transport("read gossip req len timed out".to_string()))?
            .map_err(|e| CoreError::Transport(format!("read gossip req len failed: {e}")))?;
        let req_len = u32::from_be_bytes(len_buf) as usize;
        if req_len > MAX_GOSSIP_FRAME_BYTES {
            self.record_strike_only(remote_id);
            return write_frame(send, GOSSIP_STATUS_ERR, b"gossip frame exceeds cap").await;
        }
        let frame_bytes = u64::try_from(req_len)
            .unwrap_or(u64::MAX)
            .saturating_add(4);
        let now_secs = self.started_at.elapsed().as_secs();
        let quota_res = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| CoreError::Transport("mesh state lock poisoned".to_string()))?;
            guard
                .peer_quota
                .check_and_record(remote_id, frame_bytes, now_secs)
        };
        if let Err(rej) = quota_res {
            let err_msg = format!("peer quota exceeded: {rej}");
            return write_frame(send, GOSSIP_STATUS_ERR, err_msg.as_bytes()).await;
        }
        let req_buf = tokio::time::timeout(
            GOSSIP_RPC_TIMEOUT,
            crate::iroh_transport::read_exact_chunked(recv, req_len),
        )
        .await
        .map_err(|_| CoreError::Transport("read gossip req body timed out".to_string()))??;

        if let Err(e) = reject_duplicate_json_keys(&req_buf) {
            self.record_strike_only(remote_id);
            return write_frame(send, GOSSIP_STATUS_ERR, e.to_string().as_bytes()).await;
        }

        let msg: GossipWireMessage = match serde_json::from_slice(&req_buf) {
            Ok(m) => m,
            Err(e) => {
                self.record_strike_only(remote_id);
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
                    self.record_strike_only(remote_id);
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
                    self.record_strike_only(remote_id);
                    return write_frame(
                        send,
                        GOSSIP_STATUS_ERR,
                        b"gossip hello list exceeds hard cap",
                    )
                    .await;
                }
                for abi_hex in &subscribed_abis {
                    if let Err(e) = AbiId::parse_hex(abi_hex) {
                        self.record_strike_only(remote_id);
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
                    if sender_addr.id != self_addr.id
                        && !guard.peer_book.is_seed(&sender_addr.id)
                        && guard.peer_book.upsert_learned_peer(sender_addr)
                    {
                        changed = true;
                    }
                    if matches!(guard.peer_exchange, PeerExchangePolicy::FullMeshDiscovery) {
                        for p in known_peers {
                            if p.id != self_addr.id
                                && p.id != remote_id
                                && guard.try_learn_transitive_peer(remote_id, p)
                            {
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
                    self.record_strike_only(remote_id);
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
                            if p.id != self_id
                                && guard.try_learn_transitive_peer(remote_id, p)
                            {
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

        // 1. Enforce per-peer strike backoff, check quarantine/seen/in-flight sets,
        //    and register bounded in-flight guard (NEVER insert `seen_announces` before fetch+verify!).
        let candidate_peers: Vec<EndpointAddr> = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            guard.announces_received = guard.announces_received.saturating_add(1);
            if guard.is_peer_rate_limited(&sender_id) {
                guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                return Err("peer rate-limited after repeated invalid announcements".to_string());
            }
            if guard.quarantined.contains(&quarantine_key) {
                guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                guard.record_peer_strike(sender_id);
                return Err("quarantined bundle rejected".to_string());
            }
            if guard.seen_announces.contains(&dedup_key)
                || guard.in_flight_announces.contains(&dedup_key)
            {
                guard.announces_deduped = guard.announces_deduped.saturating_add(1);
                return Ok(());
            }
            if guard.in_flight_announces.len() >= MAX_IN_FLIGHT_ANNOUNCES {
                return Err("in-flight announce capacity reached".to_string());
            }
            guard.in_flight_announces.insert(dedup_key.clone());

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
        let _in_flight_guard = InFlightGuard {
            state: Arc::clone(&self.state),
            key: dedup_key.clone(),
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
                        // Transient fetch failure / withheld blob: do NOT poison `seen_announces`
                        // or `quarantined` so a later honest peer announcement still succeeds!
                        self.record_quarantine(
                            sender_id,
                            quarantine_key,
                            QuarantineScope::RejectAnnouncementOnly,
                        );
                        return Err("failed fetching announced blob from peers".to_string());
                    }
                }
            }
        };

        // 3. Content-hash check, strict ImplBundle parse, and exact metadata/cost-claim match!
        if BundleHash::of_bytes(&raw_bytes) != bundle_hash {
            // Bytes that do not hash to `bundle_hash` must never quarantine the honest `bundle_hash`.
            self.record_quarantine(
                sender_id,
                quarantine_key,
                QuarantineScope::RejectAnnouncementOnly,
            );
            return Err("fetched blob BLAKE3 mismatch (rejected announcement)".to_string());
        }

        let bundle = match ImplBundle::from_wire_bytes(&raw_bytes) {
            Ok(b) => b,
            Err(e) => {
                self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("invalid ImplBundle (quarantined): {e}"));
            }
        };

        if bundle.abi_id() != &abi_id || bundle.artifact_blake3() != &artifact_blake3 {
            // Forged announcement metadata (e.g. forged artifact_blake3 for an honest bundle):
            // NEVER poison `(bundle_hash, abi_id)` or `seen_announces`; reject announcement & strike sender!
            self.record_quarantine(
                sender_id,
                quarantine_key,
                QuarantineScope::RejectAnnouncementOnly,
            );
            return Err("bundle abi_id/artifact_blake3 disagrees with gossip announce".to_string());
        }

        if bundle.claimed_step_bound() != step_bound || bundle.claimed_stack_bytes() != stack_bytes
        {
            // Forged cost advertisement: do not poison the real bundle hash, just reject & never forward!
            self.record_quarantine(
                sender_id,
                quarantine_key,
                QuarantineScope::RejectAnnouncementOnly,
            );
            return Err("forged cost claim in gossip announce (rejected)".to_string());
        }

        // 3b. Enforce pinned `(spec_id, contract_id, abi_id)` binding BEFORE invoking
        //     verifier, persisting blob/docs, committing slot, or forwarding!
        let pinned_binding_pre = {
            let guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            guard.subscribed_spec_bindings.get(&abi_id).cloned()
        };
        if let Some(binding) = pinned_binding_pre {
            if let Err(mismatch) = binding.verify_bundle_identity(&bundle) {
                self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("{E_GOSSIP_SPEC_BINDING_MISMATCH}: {mismatch}"));
            }
        }

        // 4. Zero-trust verification across AdmissionVerifierPort (bounded concurrency semaphore).
        let _verify_permit = tokio::time::timeout(
            GOSSIP_RPC_TIMEOUT,
            Arc::clone(&self.verifier_sem).acquire_owned(),
        )
        .await
        .map_err(|_| "timed out waiting for verifier semaphore".to_string())?
        .map_err(|_| "verifier semaphore closed".to_string())?;
        let verifier = Arc::clone(&self.verifier);
        let bundle_for_verify = bundle.clone();
        let verdict = tokio::task::spawn_blocking(move || verifier.verify_bundle(&bundle_for_verify))
            .await
            .map_err(|e| format!("verifier task join error: {e}"))?;
        drop(_verify_permit);

        let receipt = match verdict {
            AdmissionVerdict::Verified(r) => *r,
            AdmissionVerdict::ResearchOnly {
                code,
                reason,
                evidence: _,
            } => {
                self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("research-only evidence refused from slot admission ({code}): {reason}"));
            }
            AdmissionVerdict::Rejected { code, reason } => {
                self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("verifier rejected ({code}): {reason}"));
            }
        };

        // Enforce strict 4-layer identity + proven step-bound & stack-bound checks with ZERO u64::MAX exemption!
        if receipt.spec_id() != bundle.spec_id()
            || receipt.contract_id() != bundle.contract_id()
            || receipt.abi_id() != &abi_id
            || receipt.artifact_blake3() != &artifact_blake3
            || receipt.bundle_blake3() != bundle.bundle_blake3()
            || receipt.proven_step_bound_at_min() > step_bound
            || receipt.proven_stack_bytes() > stack_bytes
        {
            self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
            return Err("verifier receipt binding or proven bound mismatch (quarantined)".to_string());
        }

        // Re-check pinned `(spec_id, contract_id, abi_id)` against BOTH bundle and receipt
        // before persisting blobs/docs (closes any race if `pin_spec_binding` ran concurrently).
        let pinned_binding_post = {
            let guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            guard.subscribed_spec_bindings.get(&abi_id).cloned()
        };
        if let Some(binding) = pinned_binding_post {
            if let Err(mismatch) = binding
                .verify_bundle_identity(&bundle)
                .and_then(|()| binding.verify_receipt_identity(&receipt))
            {
                self.record_quarantine(sender_id, quarantine_key, QuarantineScope::RecordBundle);
                return Err(format!("{E_GOSSIP_SPEC_BINDING_MISMATCH}: {mismatch}"));
            }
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

        // 6. Record in `seen_announces` now that verification+persistence succeeded,
        //    commit to local AtomicFsSlotTable if subscribed, and snapshot forward targets.
        let forward_peers = {
            let mut guard = self
                .state
                .lock()
                .map_err(|_| "mesh state lock poisoned".to_string())?;
            if let Some(binding) = guard.subscribed_spec_bindings.get(&abi_id) {
                if let Err(mismatch) = binding
                    .verify_bundle_identity(&bundle)
                    .and_then(|()| binding.verify_receipt_identity(&receipt))
                {
                    guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
                    guard.record_peer_strike(sender_id);
                    guard.quarantined.insert(quarantine_key);
                    return Err(format!("{E_GOSSIP_SPEC_BINDING_MISMATCH}: {mismatch}"));
                }
            }
            guard.seen_announces.insert(dedup_key);
            if guard.engine.subscribed_abis().contains(&abi_id) {
                let MeshInnerState {
                    peer_book: _,
                    seen_announces: _,
                    in_flight_announces: _,
                    quarantined: _,
                    peer_strikes: _,
                    peer_quota: _,
                    world_store_peer_quota: _,
                    learned_peers_by_sender: _,
                    backoff_epoch: _,
                    subscribed_spec_bindings: _,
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

    fn record_strike_only(&self, sender_id: EndpointId) {
        if let Ok(mut guard) = self.state.lock() {
            guard.record_peer_strike(sender_id);
        }
    }

    fn record_quarantine(
        &self,
        sender_id: EndpointId,
        key: QuarantineKey,
        scope: QuarantineScope,
    ) {
        if let Ok(mut guard) = self.state.lock() {
            guard.announces_quarantined = guard.announces_quarantined.saturating_add(1);
            guard.record_peer_strike(sender_id);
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
    use crate::core::AdmissionReceipt;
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

    fn mint_mesh_test_receipt(bundle: &ImplBundle, summary: &str) -> AdmissionReceipt {
        use crate::core::{
            CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, PeakStackBinding,
        };
        use noble_verify_core::evidence::{
            AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
            EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
            ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
            SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
        };
        use noble_verify_core::resource_bound::{
            AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
        };
        let checker = *blake3::hash(b"mesh-test-checker").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).unwrap();
        let dom = InputDomain::new("unit", BTreeMap::new()).unwrap();
        let step_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            BoundExpr::Const(bundle.claimed_step_bound()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "MeshTest.step",
        )
        .unwrap();
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(bundle.claimed_stack_bytes()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "MeshTest.stack",
        )
        .unwrap();
        let thm = |n: &str| {
            TheoremRef::new("MeshTest", n, *blake3::hash(n.as_bytes()).as_bytes()).unwrap()
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let auth = policy
            .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
            .unwrap();
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "mesh_test".to_string(),
                artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                source_ssa_blake3: *blake3::hash(b"mesh_ssa").as_bytes(),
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
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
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
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_b,
                callee_binding: binding,
                checker_summary: summary.to_string(),
            },
        )
        .unwrap()
    }

    struct AcceptTaggedVerifier;
    impl AdmissionVerifierPort for AcceptTaggedVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            if bundle.witness_payload() == "HONEST_OK" {
                AdmissionVerdict::Verified(Box::new(mint_mesh_test_receipt(
                    bundle,
                    "test-honest-ok",
                )))
            } else {
                AdmissionVerdict::Rejected {
                    code: "E_BAD_WITNESS".to_string(),
                    reason: "rejected".to_string(),
                }
            }
        }
    }

    fn build_test_bundle(abi_id: &AbiId, step: u64, stack: u64, bytes: &[u8], witness: &str) -> ImplBundle {
        use crate::core::{ContractId, ImplBundleParams, IsaTarget, SpecId};
        ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"p1-spec")),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"p1-contract")),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: step,
            claimed_stack_bytes: stack,
            artifact_bytes: bytes.to_vec(),
            witness_payload: witness.to_string(),
        })
        .unwrap()
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn forged_artifact_blake3_and_withheld_blob_do_not_censor_honest_bundle() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-anticensorship-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-anticensorship"));
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(AcceptTaggedVerifier);

        let (victim, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("victim"),
                subscribed_abis: vec![abi_id.clone()],
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let victim_task = victim.spawn_accept_loop();

        let (byz, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("byz"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![victim.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let byz_task = byz.spawn_accept_loop();

        let (honest, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("honest"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![victim.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let honest_task = honest.spawn_accept_loop();

        byz.connect_and_hello(victim.endpoint_addr()).await.unwrap();
        honest.connect_and_hello(victim.endpoint_addr()).await.unwrap();

        // Prepare honest bundle b1 (NOT yet stored on honest or byz -> blob withholding attack!)
        let b1 = build_test_bundle(&abi_id, 100, 64, b"\x31\xc0\xc3", "HONEST_OK");
        let b1_wire = b1.to_wire_bytes().unwrap();
        let b1_hash = BundleHash::of_bytes(&b1_wire);

        // Attack A (P1-1b): Byz announces b1's exact dedup_key while withholding the blob!
        let withheld_announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: byz.endpoint_id().to_string(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: b1.artifact_blake3().to_hex(),
            bundle_hash: b1_hash.to_hex(),
            step_bound: 100,
            stack_bytes: 64,
            hop_ttl: MAX_GOSSIP_HOPS,
        };
        assert!(
            send_gossip_message(byz.endpoint(), victim.endpoint_addr(), &withheld_announce)
                .await
                .is_err(),
            "withheld blob announcement must fail fetch"
        );
        assert!(!victim.is_quarantined(&b1_hash, &abi_id).unwrap());

        // Attack B (P1-1a): Store b1 on byz, then Byz announces b1's real (bundle_hash, abi_id)
        // with a FORGED artifact_blake3! Must NOT quarantine (b1_hash, abi_id) or poison seen_announces!
        byz.blobs().put_blob(&b1_wire).unwrap();
        let forged_art_announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: byz.endpoint_id().to_string(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: Blake3Hex32::of_bytes(b"forged-artifact-digest").to_hex(),
            bundle_hash: b1_hash.to_hex(),
            step_bound: 100,
            stack_bytes: 64,
            hop_ttl: MAX_GOSSIP_HOPS,
        };
        assert!(
            send_gossip_message(byz.endpoint(), victim.endpoint_addr(), &forged_art_announce)
                .await
                .is_err(),
            "forged artifact_blake3 announcement must be rejected"
        );
        assert!(
            !victim.is_quarantined(&b1_hash, &abi_id).unwrap(),
            "forged artifact_blake3 must NOT quarantine honest (bundle_hash, abi_id)"
        );

        // Now honest peer publishes & gossips the real b1 -> victim MUST accept & admit it!
        honest
            .publish_and_gossip(AuthorId::parse("honest").unwrap(), &b1)
            .await
            .unwrap();
        let admitted = victim
            .current_slot(&abi_id)
            .unwrap()
            .expect("victim must admit honest b1 after prior withheld + forged-artifact attacks");
        assert_eq!(admitted.artifact_blake3(), b1.artifact_blake3());

        victim_task.abort();
        byz_task.abort();
        honest_task.abort();
        victim.close().await;
        byz.close().await;
        honest.close().await;
        let _ = fs::remove_dir_all(&work);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn peer_strike_cap_and_seed_peer_eclipse_resistance() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-dos-eclipse-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-dos-eclipse"));
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(AcceptTaggedVerifier);

        let seed_addr = EndpointAddr::new(iroh::SecretKey::generate().public());
        let (victim, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("victim"),
                subscribed_abis: vec![abi_id.clone()],
                seed_peers: vec![seed_addr.clone()],
                peer_exchange: PeerExchangePolicy::FullMeshDiscovery,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let victim_task = victim.spawn_accept_loop();

        let (attacker, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("attacker"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![victim.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::FullMeshDiscovery,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let attacker_task = attacker.spawn_accept_loop();

        // 1. Seed-peer eclipse resistance: attacker sends MAX_GOSSIP_PEERS_PER_MSG (64) fake peers in GossipHello.
        let fake_peers: Vec<EndpointAddr> = (0..MAX_GOSSIP_PEERS_PER_MSG)
            .map(|_| EndpointAddr::new(iroh::SecretKey::generate().public()))
            .collect();
        let flood_hello = GossipWireMessage::GossipHello {
            sender_addr: attacker.endpoint_addr(),
            known_peers: fake_peers,
            subscribed_abis: Vec::new(),
        };
        send_gossip_message(attacker.endpoint(), victim.endpoint_addr(), &flood_hello)
            .await
            .unwrap();

        let peers_after = victim.known_peers().unwrap();
        assert!(
            peers_after.iter().any(|p| p.id == seed_addr.id),
            "seed peer must NEVER be evicted by attacker peer flood"
        );
        // Victim should have at most: seed_addr + attacker + MAX_LEARNED_PEERS_PER_SENDER!
        assert!(
            peers_after.len() <= 2 + MAX_LEARNED_PEERS_PER_SENDER,
            "single sender transitive peer intake must be capped at {MAX_LEARNED_PEERS_PER_SENDER}, got {}",
            peers_after.len()
        );

        // 2. Per-peer strike cap: attacker sends bad bundle to populate quarantine, then floods junk announces.
        let bad_bundle = build_test_bundle(&abi_id, 10, 16, b"\xcc\xc3", "BAD_WITNESS");
        let bad_wire = bad_bundle.to_wire_bytes().unwrap();
        let bad_hash = attacker.blobs().put_blob(&bad_wire).unwrap();
        let bad_announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: attacker.endpoint_id().to_string(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: bad_bundle.artifact_blake3().to_hex(),
            bundle_hash: bad_hash.to_hex(),
            step_bound: 10,
            stack_bytes: 16,
            hop_ttl: MAX_GOSSIP_HOPS,
        };
        assert!(
            send_gossip_message(attacker.endpoint(), victim.endpoint_addr(), &bad_announce)
                .await
                .is_err()
        );
        assert!(victim.is_quarantined(&bad_hash, &abi_id).unwrap());

        // Trigger remaining strikes to hit MAX_PEER_STRIKES_BEFORE_BACKOFF, then verify rate-limit fires!
        let mut saw_rate_limit = false;
        for idx in 0..(MAX_PEER_STRIKES_BEFORE_BACKOFF + 3) {
            let junk_hash = BundleHash::of_bytes(&idx.to_le_bytes());
            let junk = GossipWireMessage::GossipAnnounce {
                origin_peer_id: attacker.endpoint_id().to_string(),
                abi_id: abi_id.to_hex(),
                artifact_blake3: Blake3Hex32::of_bytes(&idx.to_le_bytes()).to_hex(),
                bundle_hash: junk_hash.to_hex(),
                step_bound: 1,
                stack_bytes: 1,
                hop_ttl: 1,
            };
            let err = send_gossip_message(attacker.endpoint(), victim.endpoint_addr(), &junk)
                .await
                .unwrap_err();
            if err.to_string().contains("rate-limited") {
                saw_rate_limit = true;
                break;
            }
        }
        assert!(
            saw_rate_limit,
            "attacker must hit per-EndpointId rate-limit backoff after {MAX_PEER_STRIKES_BEFORE_BACKOFF} strikes"
        );
        assert!(victim.peer_strikes(&attacker.endpoint_id()).unwrap() >= MAX_PEER_STRIKES_BEFORE_BACKOFF);
        assert!(
            victim.is_quarantined(&bad_hash, &abi_id).unwrap(),
            "rate-limited attacker must not be able to evict quarantined malicious bundle"
        );

        victim_task.abort();
        attacker_task.abort();
        victim.close().await;
        attacker.close().await;
        let _ = fs::remove_dir_all(&work);
    }

    #[test]
    fn peer_quota_tracker_enforces_message_byte_capacity_and_window_reset() {
        // Invalid policies fail closed.
        for bad in [
            PeerQuotaPolicy {
                max_messages_per_window: 0,
                max_bytes_per_window: 1024,
                window_secs: 10,
                max_tracked_peers: 4,
            },
            PeerQuotaPolicy {
                max_messages_per_window: 2,
                max_bytes_per_window: 0,
                window_secs: 10,
                max_tracked_peers: 4,
            },
            PeerQuotaPolicy {
                max_messages_per_window: 2,
                max_bytes_per_window: 1024,
                window_secs: 0,
                max_tracked_peers: 4,
            },
            PeerQuotaPolicy {
                max_messages_per_window: 2,
                max_bytes_per_window: 1024,
                window_secs: 10,
                max_tracked_peers: 0,
            },
        ] {
            assert!(matches!(
                PeerQuotaTracker::new(bad),
                Err(PeerQuotaRejection::InvalidPolicy(_))
            ));
        }

        let policy = PeerQuotaPolicy {
            max_messages_per_window: 3,
            max_bytes_per_window: 500,
            window_secs: 30,
            max_tracked_peers: 2,
        };
        let mut tracker = PeerQuotaTracker::new(policy).expect("valid policy");
        let peer_a = iroh::SecretKey::generate().public();
        let peer_b = iroh::SecretKey::generate().public();
        let peer_c = iroh::SecretKey::generate().public();

        // Positive path: 3 messages within byte limit accepted.
        assert_eq!(tracker.check_and_record(peer_a, 100, 10), Ok(()));
        assert_eq!(tracker.check_and_record(peer_a, 100, 15), Ok(()));
        assert_eq!(tracker.check_and_record(peer_a, 100, 20), Ok(()));
        assert_eq!(tracker.peer_usage(&peer_a), Some((3, 300, 10)));
        assert_eq!(tracker.rejections_total(), 0);

        // 4th message in same window rejected fail-closed.
        assert_eq!(
            tracker.check_and_record(peer_a, 50, 25),
            Err(PeerQuotaRejection::MessageLimitExceeded {
                peer_id: peer_a,
                messages_in_window: 3,
                max_messages_per_window: 3,
            })
        );
        assert_eq!(tracker.rejections_total(), 1);

        // Byte flood on peer_b rejected fail-closed.
        assert_eq!(tracker.check_and_record(peer_b, 350, 12), Ok(()));
        assert_eq!(
            tracker.check_and_record(peer_b, 200, 13),
            Err(PeerQuotaRejection::ByteLimitExceeded {
                peer_id: peer_b,
                bytes_in_window: 350,
                max_bytes_per_window: 500,
            })
        );
        assert_eq!(tracker.rejections_total(), 2);

        // Bounded BTreeMap capacity: peer_a and peer_b are active -> peer_c fails closed without evicting active peers!
        assert_eq!(tracker.tracked_peer_count(), 2);
        assert_eq!(
            tracker.check_and_record(peer_c, 64, 25),
            Err(PeerQuotaRejection::TrackedPeerCapacityExceeded {
                peer_id: peer_c,
                max_tracked_peers: 2,
            })
        );
        assert_eq!(tracker.rejections_total(), 3);
        assert_eq!(tracker.tracked_peer_count(), 2);

        // Deterministic window reset: at t=40 (10 + 30), peer_a's window resets and succeeds again.
        assert_eq!(tracker.check_and_record(peer_a, 120, 40), Ok(()));
        assert_eq!(tracker.peer_usage(&peer_a), Some((1, 120, 40)));

        // At t=42 (12 + 30), peer_b's window is expired so peer_c prunes peer_b and is admitted cleanly.
        assert_eq!(tracker.check_and_record(peer_c, 64, 42), Ok(()));
        assert_eq!(tracker.tracked_peer_count(), 2);
        assert_eq!(tracker.peer_usage(&peer_b), None);
        assert_eq!(tracker.peer_usage(&peer_c), Some((1, 64, 42)));
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn gossip_mesh_node_rejects_flood_via_peer_quota_policy() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-quota-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(RejectAllVerifier);

        let tight_policy = PeerQuotaPolicy {
            max_messages_per_window: 2,
            max_bytes_per_window: 1024 * 1024,
            window_secs: 60,
            max_tracked_peers: 8,
        };
        let (victim, _) = GossipMeshNode::open_and_bind_with_quota(
            GossipMeshConfig {
                data_dir: work.join("victim"),
                subscribed_abis: Vec::new(),
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            tight_policy,
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let victim_task = victim.spawn_accept_loop();

        let (sender, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("sender"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![victim.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();

        let hello = GossipWireMessage::GossipHello {
            sender_addr: sender.endpoint_addr(),
            known_peers: Vec::new(),
            subscribed_abis: Vec::new(),
        };
        // First 2 messages succeed within quota.
        send_gossip_message(sender.endpoint(), victim.endpoint_addr(), &hello)
            .await
            .expect("msg 1 within quota");
        send_gossip_message(sender.endpoint(), victim.endpoint_addr(), &hello)
            .await
            .expect("msg 2 within quota");
        assert_eq!(victim.quota_rejections().unwrap(), 0);

        // 3rd message in same window is rejected fail-closed by PeerQuotaTracker!
        let err = send_gossip_message(sender.endpoint(), victim.endpoint_addr(), &hello)
            .await
            .expect_err("msg 3 must fail closed on peer quota");
        assert!(
            err.to_string().contains("peer quota exceeded"),
            "expected peer quota exceeded, got: {err}"
        );
        assert_eq!(victim.quota_rejections().unwrap(), 1);
        assert_eq!(victim.stats().unwrap().quota_rejections, 1);

        victim_task.abort();
        victim.close().await;
        sender.close().await;
        let _ = fs::remove_dir_all(&work);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn rogue_idle_world_store_streams_cannot_starve_gossip_or_honest_store_peers() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-stream-iso-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(RejectAllVerifier);

        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"stream-iso-abi"));
        let (victim, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("victim"),
                subscribed_abis: vec![abi_id.clone()],
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        let bundle = ImplBundle::build(crate::core::ImplBundleParams {
            spec_id: crate::core::SpecId::from_digest(Blake3Hex32::of_bytes(b"iso-spec")),
            contract_id: crate::core::ContractId::from_digest(Blake3Hex32::of_bytes(
                b"iso-contract",
            )),
            abi_id: abi_id.clone(),
            isa_required: crate::core::IsaTarget::X86_64Baseline,
            claimed_step_bound: 50,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0x31, 0xc0, 0xc3],
            witness_payload: "iso-ok".to_string(),
        })
        .unwrap();
        let expected_wire = bundle.to_wire_bytes().unwrap();
        let blob_hash = victim
            .publish_and_gossip(AuthorId::parse("victim-pub").unwrap(), &bundle)
            .await
            .unwrap();
        let victim_task = victim.spawn_accept_loop();

        // Rogue peer opens 32 (> MAX_STREAMS_PER_PEER) idle world-store bi-streams and sends NOTHING.
        let rogue_ep = Endpoint::builder(presets::Minimal).bind().await.unwrap();
        let rogue_conn = rogue_ep
            .connect(victim.endpoint_addr(), NOBLE_WORLD_STORE_ALPN)
            .await
            .unwrap();
        let mut held_streams = Vec::new();
        for _ in 0..32 {
            let (mut s, r) = rogue_conn.open_bi().await.unwrap();
            // Send 1 byte so the peer actually observes the stream via accept_bi(), then stall.
            s.write_all(&[0u8]).await.unwrap();
            held_streams.push((s, r));
        }

        // 1. Honest gossip peer MUST still complete GossipHello immediately (isolated semaphore).
        let (honest_gossip, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("honest-gossip"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![victim.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .unwrap();
        tokio::time::timeout(
            Duration::from_secs(3),
            honest_gossip.connect_and_hello(victim.endpoint_addr()),
        )
        .await
        .expect("gossip must not stall under idle world-store stream flood")
        .expect("honest gossip hello must succeed");

        // 2. Honest world-store client MUST still fetch the blob (per-peer stream cap isolates rogue).
        let honest_store_ep = Endpoint::builder(presets::Minimal).bind().await.unwrap();
        let fetched = tokio::time::timeout(
            Duration::from_secs(3),
            fetch_blob_via_endpoint(
                &honest_store_ep,
                victim.endpoint_addr(),
                &blob_hash,
                MAX_BUNDLE_BYTES,
            ),
        )
        .await
        .expect("honest world-store fetch must not stall under rogue idle streams")
        .expect("honest world-store fetch must succeed");
        assert_eq!(fetched, expected_wire);

        drop(held_streams);
        rogue_conn.close(0u32.into(), b"done");
        rogue_ep.close().await;
        honest_store_ep.close().await;
        honest_gossip.close().await;
        victim_task.abort();
        victim.close().await;
        let _ = fs::remove_dir_all(&work);
    }

    fn build_bundle_with_identity(
        spec_id: &SpecId,
        contract_id: &ContractId,
        abi_id: &AbiId,
        step: u64,
        stack: u64,
        bytes: &[u8],
        witness: &str,
    ) -> ImplBundle {
        use crate::core::{ImplBundleParams, IsaTarget};
        ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: step,
            claimed_stack_bytes: stack,
            artifact_bytes: bytes.to_vec(),
            witness_payload: witness.to_string(),
        })
        .expect("build bundle with identity")
    }

    #[test]
    fn subscribed_spec_binding_unit_enforces_exact_three_layer_identity() {
        let spec_ok = SpecId::from_digest(Blake3Hex32::of_bytes(b"unit-spec-ok"));
        let spec_bad = SpecId::from_digest(Blake3Hex32::of_bytes(b"unit-spec-bad"));
        let contract_ok = ContractId::from_digest(Blake3Hex32::of_bytes(b"unit-contract-ok"));
        let contract_bad = ContractId::from_digest(Blake3Hex32::of_bytes(b"unit-contract-bad"));
        let abi_ok = AbiId::from_digest(Blake3Hex32::of_bytes(b"unit-abi-ok"));
        let abi_bad = AbiId::from_digest(Blake3Hex32::of_bytes(b"unit-abi-bad"));

        let triple = format!(
            "{}:{}:{}",
            spec_ok.to_hex(),
            contract_ok.to_hex(),
            abi_ok.to_hex()
        );
        let binding =
            SubscribedSpecBinding::parse_colon_triple(&triple).expect("valid colon triple");
        assert_eq!(binding.spec_id(), &spec_ok);
        assert_eq!(binding.contract_id(), &contract_ok);
        assert_eq!(binding.abi_id(), &abi_ok);

        assert!(SubscribedSpecBinding::parse_colon_triple("too:few").is_err());
        assert!(SubscribedSpecBinding::parse_colon_triple(&format!("{triple}:extra")).is_err());

        let honest = build_bundle_with_identity(
            &spec_ok,
            &contract_ok,
            &abi_ok,
            50,
            64,
            b"\x31\xc0\xc3",
            "HONEST_OK",
        );
        let honest_receipt = mint_mesh_test_receipt(&honest, "honest");
        assert_eq!(binding.verify_bundle_identity(&honest), Ok(()));
        assert_eq!(binding.verify_receipt_identity(&honest_receipt), Ok(()));

        let wrong_spec = build_bundle_with_identity(
            &spec_bad,
            &contract_ok,
            &abi_ok,
            10,
            16,
            b"\x31\xc0\xc3",
            "HONEST_OK",
        );
        let wrong_spec_receipt = mint_mesh_test_receipt(&wrong_spec, "wrong-spec");
        assert_eq!(
            binding.verify_bundle_identity(&wrong_spec),
            Err(SpecBindingMismatch::SpecIdMismatch {
                abi_id: abi_ok.clone(),
                expected: spec_ok.clone(),
                actual: spec_bad.clone(),
            })
        );
        assert_eq!(
            binding.verify_receipt_identity(&wrong_spec_receipt),
            Err(SpecBindingMismatch::SpecIdMismatch {
                abi_id: abi_ok.clone(),
                expected: spec_ok.clone(),
                actual: spec_bad.clone(),
            })
        );

        let wrong_contract = build_bundle_with_identity(
            &spec_ok,
            &contract_bad,
            &abi_ok,
            10,
            16,
            b"\x31\xc0\xc3",
            "HONEST_OK",
        );
        let wrong_contract_receipt = mint_mesh_test_receipt(&wrong_contract, "wrong-contract");
        assert_eq!(
            binding.verify_bundle_identity(&wrong_contract),
            Err(SpecBindingMismatch::ContractIdMismatch {
                abi_id: abi_ok.clone(),
                expected: contract_ok.clone(),
                actual: contract_bad.clone(),
            })
        );
        assert_eq!(
            binding.verify_receipt_identity(&wrong_contract_receipt),
            Err(SpecBindingMismatch::ContractIdMismatch {
                abi_id: abi_ok.clone(),
                expected: contract_ok.clone(),
                actual: contract_bad.clone(),
            })
        );

        let wrong_abi = build_bundle_with_identity(
            &spec_ok,
            &contract_ok,
            &abi_bad,
            10,
            16,
            b"\x31\xc0\xc3",
            "HONEST_OK",
        );
        assert_eq!(
            binding.verify_bundle_identity(&wrong_abi),
            Err(SpecBindingMismatch::AbiIdMismatch {
                expected: abi_ok.clone(),
                actual: abi_bad,
            })
        );

        let mut table = BTreeMap::new();
        insert_spec_binding(&mut table, binding.clone()).expect("first insert");
        insert_spec_binding(&mut table, binding.clone()).expect("idempotent re-insert");
        let conflict = SubscribedSpecBinding::new(spec_bad, contract_ok, abi_ok);
        let err = insert_spec_binding(&mut table, conflict).expect_err("conflict must fail closed");
        assert!(err.to_string().contains(E_GOSSIP_SPEC_BINDING_CONFLICT));
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn local_publish_and_gossip_rejects_and_quarantines_spoofed_spec_or_contract() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-local-pin-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);

        let spec_ok = SpecId::from_digest(Blake3Hex32::of_bytes(b"local-pin-spec-ok"));
        let spec_spoof = SpecId::from_digest(Blake3Hex32::of_bytes(b"local-pin-spec-spoof"));
        let contract_ok = ContractId::from_digest(Blake3Hex32::of_bytes(b"local-pin-contract-ok"));
        let contract_spoof =
            ContractId::from_digest(Blake3Hex32::of_bytes(b"local-pin-contract-spoof"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"local-pin-abi"));
        let binding = SubscribedSpecBinding::new(spec_ok.clone(), contract_ok.clone(), abi_id.clone());
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(AcceptTaggedVerifier);

        // Conflicting startup bindings for the same abi_id must fail closed.
        let conflict_binding =
            SubscribedSpecBinding::new(spec_spoof.clone(), contract_ok.clone(), abi_id.clone());
        let conflict_res = GossipMeshNode::open_and_bind_with_spec_bindings(
            GossipMeshConfig {
                data_dir: work.join("conflict"),
                subscribed_abis: Vec::new(),
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            vec![binding.clone(), conflict_binding.clone()],
            Arc::clone(&verifier),
        )
        .await;
        assert!(
            conflict_res.is_err(),
            "conflicting spec bindings on startup must fail closed"
        );

        let (node, _) = GossipMeshNode::open_and_bind_with_spec_bindings(
            GossipMeshConfig {
                data_dir: work.join("node"),
                subscribed_abis: Vec::new(),
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            vec![binding.clone()],
            Arc::clone(&verifier),
        )
        .await
        .expect("open pinned node");
        assert_eq!(node.subscribed_spec_bindings().unwrap(), vec![binding.clone()]);

        // 1. Honest bundle matching (spec_id, contract_id, abi_id) is admitted locally.
        let honest = build_bundle_with_identity(
            &spec_ok,
            &contract_ok,
            &abi_id,
            100,
            64,
            b"\x48\x31\xc0\xc3",
            "HONEST_OK",
        );
        node.publish_and_gossip(AuthorId::parse("honest").unwrap(), &honest)
            .await
            .expect("honest pinned bundle must admit");
        let committed = node
            .current_slot(&abi_id)
            .unwrap()
            .expect("honest slot committed");
        assert_eq!(committed.artifact_blake3(), honest.artifact_blake3());

        // 2. Spoofed spec_id with valid abi_id and strictly tighter bounds MUST fail closed + quarantine!
        let spoof_spec = build_bundle_with_identity(
            &spec_spoof,
            &contract_ok,
            &abi_id,
            10,
            16,
            b"\xb8\x01\x00\x00\x00\xc3",
            "HONEST_OK",
        );
        let spoof_spec_hash = BundleHash::of_bytes(&spoof_spec.to_wire_bytes().unwrap());
        let err_spec = node
            .publish_and_gossip(AuthorId::parse("attacker").unwrap(), &spoof_spec)
            .await
            .expect_err("spoofed spec_id must fail closed locally");
        assert!(
            err_spec.to_string().contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
            "unexpected error: {err_spec}"
        );
        assert!(node.is_quarantined(&spoof_spec_hash, &abi_id).unwrap());
        assert!(!node.blobs().contains_blob(&spoof_spec_hash).unwrap());
        assert_eq!(
            node.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
            honest.artifact_blake3(),
            "spoofed spec_id must NEVER overwrite committed slot"
        );

        // 3. Spoofed contract_id with valid abi_id + spec_id and tighter bounds MUST fail closed + quarantine!
        let spoof_contract = build_bundle_with_identity(
            &spec_ok,
            &contract_spoof,
            &abi_id,
            5,
            16,
            b"\xb8\x02\x00\x00\x00\xc3",
            "HONEST_OK",
        );
        let spoof_contract_hash = BundleHash::of_bytes(&spoof_contract.to_wire_bytes().unwrap());
        let err_contract = node
            .publish_and_gossip(AuthorId::parse("attacker").unwrap(), &spoof_contract)
            .await
            .expect_err("spoofed contract_id must fail closed locally");
        assert!(
            err_contract.to_string().contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
            "unexpected error: {err_contract}"
        );
        assert!(node.is_quarantined(&spoof_contract_hash, &abi_id).unwrap());
        assert!(!node.blobs().contains_blob(&spoof_contract_hash).unwrap());
        assert_eq!(
            node.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
            honest.artifact_blake3(),
            "spoofed contract_id must NEVER overwrite committed slot"
        );

        // 4. Attempting to re-pin conflicting spec at runtime fails closed.
        let rebind_err = node
            .pin_spec_binding(conflict_binding)
            .expect_err("conflicting runtime pin must fail closed");
        assert!(rebind_err.to_string().contains(E_GOSSIP_SPEC_BINDING_CONFLICT));

        node.close().await;
        let _ = fs::remove_dir_all(&work);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn live_quic_gossip_rejects_quarantines_and_strikes_spoofed_spec_and_contract_ids() {
        let seq = MESH_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let work = std::env::temp_dir().join(format!(
            "noble-iroh-mesh-quic-pin-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&work);

        let spec_ok = SpecId::from_digest(Blake3Hex32::of_bytes(b"quic-pin-spec-ok"));
        let spec_spoof = SpecId::from_digest(Blake3Hex32::of_bytes(b"quic-pin-spec-spoof"));
        let contract_ok = ContractId::from_digest(Blake3Hex32::of_bytes(b"quic-pin-contract-ok"));
        let contract_spoof =
            ContractId::from_digest(Blake3Hex32::of_bytes(b"quic-pin-contract-spoof"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"quic-pin-abi"));
        let binding = SubscribedSpecBinding::new(spec_ok.clone(), contract_ok.clone(), abi_id.clone());
        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(AcceptTaggedVerifier);

        // Consumer B pins (spec_ok, contract_ok, abi_id).
        let (peer_b, _) = GossipMeshNode::open_and_bind_with_spec_bindings(
            GossipMeshConfig {
                data_dir: work.join("peer-b"),
                subscribed_abis: Vec::new(),
                seed_peers: Vec::new(),
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            vec![binding],
            Arc::clone(&verifier),
        )
        .await
        .expect("bind peer B");
        let b_task = peer_b.spawn_accept_loop();

        // Publisher A is unpinned so it can act as an adversarial remote sender over real QUIC.
        let (peer_a, _) = GossipMeshNode::open_and_bind(
            GossipMeshConfig {
                data_dir: work.join("peer-a"),
                subscribed_abis: Vec::new(),
                seed_peers: vec![peer_b.endpoint_addr()],
                peer_exchange: PeerExchangePolicy::DirectPeersOnly,
            },
            Arc::clone(&verifier),
        )
        .await
        .expect("bind peer A");
        let a_task = peer_a.spawn_accept_loop();

        peer_a
            .connect_and_hello(peer_b.endpoint_addr())
            .await
            .expect("A hello B");

        // 1. Peer A gossips honest bundle -> Peer B admits and commits slot.
        let honest_v1 = build_bundle_with_identity(
            &spec_ok,
            &contract_ok,
            &abi_id,
            120,
            64,
            b"\x31\xc0\xc3",
            "HONEST_OK",
        );
        peer_a
            .publish_and_gossip(AuthorId::parse("peer-a").unwrap(), &honest_v1)
            .await
            .expect("A publish honest v1");
        let slot_after_v1 = peer_b
            .current_slot(&abi_id)
            .unwrap()
            .expect("Peer B must commit honest v1");
        assert_eq!(slot_after_v1.artifact_blake3(), honest_v1.artifact_blake3());
        assert_eq!(peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(), 0);

        // 2. Peer A sends matching-abi_id bundle with SPOOFED spec_id (and tighter bounds).
        let spoof_spec = build_bundle_with_identity(
            &spec_spoof,
            &contract_ok,
            &abi_id,
            20,
            16,
            b"\xb8\xde\xad\x00\x00\xc3",
            "HONEST_OK",
        );
        let spoof_spec_wire = spoof_spec.to_wire_bytes().unwrap();
        let spoof_spec_hash = peer_a.blobs().put_blob(&spoof_spec_wire).unwrap();
        let spoof_spec_announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: peer_a.endpoint_id().to_string(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: spoof_spec.artifact_blake3().to_hex(),
            bundle_hash: spoof_spec_hash.to_hex(),
            step_bound: 20,
            stack_bytes: 16,
            hop_ttl: MAX_GOSSIP_HOPS,
        };
        let err_spec =
            send_gossip_message(peer_a.endpoint(), peer_b.endpoint_addr(), &spoof_spec_announce)
                .await
                .expect_err("Peer B must reject spoofed spec_id over live QUIC");
        assert!(
            err_spec.to_string().contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
            "expected {E_GOSSIP_SPEC_BINDING_MISMATCH}, got: {err_spec}"
        );
        assert!(peer_b.is_quarantined(&spoof_spec_hash, &abi_id).unwrap());
        assert_eq!(peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(), 1);
        assert!(!peer_b.blobs().contains_blob(&spoof_spec_hash).unwrap());
        assert_eq!(
            peer_b.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
            honest_v1.artifact_blake3(),
            "committed slot must remain honest v1 after spoofed spec_id"
        );

        // 3. Peer A sends matching-abi_id + matching-spec_id bundle with SPOOFED contract_id.
        let spoof_contract = build_bundle_with_identity(
            &spec_ok,
            &contract_spoof,
            &abi_id,
            15,
            16,
            b"\xb8\xbe\xef\x00\x00\xc3",
            "HONEST_OK",
        );
        let spoof_contract_wire = spoof_contract.to_wire_bytes().unwrap();
        let spoof_contract_hash = peer_a.blobs().put_blob(&spoof_contract_wire).unwrap();
        let spoof_contract_announce = GossipWireMessage::GossipAnnounce {
            origin_peer_id: peer_a.endpoint_id().to_string(),
            abi_id: abi_id.to_hex(),
            artifact_blake3: spoof_contract.artifact_blake3().to_hex(),
            bundle_hash: spoof_contract_hash.to_hex(),
            step_bound: 15,
            stack_bytes: 16,
            hop_ttl: MAX_GOSSIP_HOPS,
        };
        let err_contract = send_gossip_message(
            peer_a.endpoint(),
            peer_b.endpoint_addr(),
            &spoof_contract_announce,
        )
        .await
        .expect_err("Peer B must reject spoofed contract_id over live QUIC");
        assert!(
            err_contract
                .to_string()
                .contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
            "expected {E_GOSSIP_SPEC_BINDING_MISMATCH}, got: {err_contract}"
        );
        assert!(peer_b.is_quarantined(&spoof_contract_hash, &abi_id).unwrap());
        assert_eq!(peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(), 2);
        assert!(!peer_b.blobs().contains_blob(&spoof_contract_hash).unwrap());
        assert_eq!(
            peer_b.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
            honest_v1.artifact_blake3(),
            "committed slot must remain honest v1 after spoofed contract_id"
        );

        // 4. Peer A sends a strictly tighter HONEST v2 matching all 3 layers -> Peer B hot-swaps!
        let honest_v2 = build_bundle_with_identity(
            &spec_ok,
            &contract_ok,
            &abi_id,
            40,
            32,
            b"\x31\xc0\x90\xc3",
            "HONEST_OK",
        );
        peer_a
            .publish_and_gossip(AuthorId::parse("peer-a").unwrap(), &honest_v2)
            .await
            .expect("A publish honest v2");
        let slot_after_v2 = peer_b
            .current_slot(&abi_id)
            .unwrap()
            .expect("Peer B must hot-swap honest v2");
        assert_eq!(slot_after_v2.artifact_blake3(), honest_v2.artifact_blake3());

        a_task.abort();
        b_task.abort();
        peer_a.close().await;
        peer_b.close().await;
        let _ = fs::remove_dir_all(&work);
    }
}
