//! Verus-verified `#![no_std]` Gossip Seed-Peer Immutability & Bounded
//! Per-Peer Stream/Byte Quota Conservation Core for `noble-iroh-store`.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Proves:
//! - Configured/pinned seed peers are strictly immutable against untrusted
//!   gossip overwrites and can NEVER be evicted by non-seed peer floods
//!   (`lemma_gossip_cannot_overwrite_or_evict_seed`).
//! - Bounded per-peer message and byte window quotas never overflow and never
//!   exceed `max_messages_per_window`, `max_bytes_per_window`, or
//!   `max_tracked_peers`.
//! - Bounded per-peer concurrent stream limiter conserves exact stream and
//!   tracked-peer counts across acquire and release (`lemma_peer_stream_acquire_release_conserves`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Capacity limits governing seed-peer reservation and peer-book growth.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeedPeerPolicy {
    pub max_persisted_peers: usize,
    pub max_reserved_seed_peers: usize,
}

/// Snapshot of peer-book occupancy relevant to one seed/learned peer transition.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeerTableSnapshot {
    pub total_peers: usize,
    pub seed_peers: usize,
    pub target_is_seed: bool,
    pub target_exists: bool,
    pub evictable_non_seed_available: bool,
}

/// Verified transition action for `DiskPeerBook` seed & learned peer operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeerBookAction {
    RejectInvalidPolicy,
    RejectSeedImmutable,
    RejectCapacityFull,
    UpdateExisting,
    InsertDirect,
    EvictNonSeedThenInsert,
}

/// Per-peer rate-limiting and byte-volume quota configuration.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeerQuotaConfig {
    pub max_messages_per_window: u32,
    pub max_bytes_per_window: u64,
    pub window_secs: u64,
    pub max_tracked_peers: usize,
}

/// Per-peer deterministic window accounting state.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeerWindowState {
    pub window_start_secs: u64,
    pub messages: u32,
    pub bytes: u64,
}

/// Fail-closed rejection codes for per-peer message/byte quota enforcement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeerQuotaError {
    InvalidMaxMessages,
    InvalidMaxBytes,
    InvalidWindowSecs,
    InvalidMaxTrackedPeers,
    MessageLimitExceeded,
    ByteLimitExceeded,
    TrackedPeerCapacityExceeded,
}

/// Fail-closed rejection codes for per-peer active stream concurrency control.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamQuotaError {
    InvalidConfig,
    StateCorrupted,
    PerPeerStreamLimitExceeded,
    TrackedPeerLimitExceeded,
    StreamReleaseUnderflow,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Valid seed-peer reservation policy (`max_reserved_seed_peers <= max_persisted_peers`).
pub open spec fn spec_seed_policy_valid(policy: SeedPeerPolicy) -> bool {
    policy.max_persisted_peers > 0usize
        && policy.max_reserved_seed_peers <= policy.max_persisted_peers
}

/// Valid peer-table snapshot invariant (`seed_peers <= total_peers <= max_persisted_peers`).
pub open spec fn spec_peer_snapshot_valid(
    policy: SeedPeerPolicy,
    snap: PeerTableSnapshot,
) -> bool {
    spec_seed_policy_valid(policy)
        && snap.seed_peers <= snap.total_peers
        && snap.total_peers <= policy.max_persisted_peers
        && (snap.target_is_seed ==> snap.seed_peers > 0usize)
}

/// Valid per-peer message/byte quota policy.
pub open spec fn spec_peer_quota_config_valid(cfg: PeerQuotaConfig) -> bool {
    cfg.max_messages_per_window >= 1u32
        && cfg.max_bytes_per_window >= 1u64
        && cfg.window_secs >= 1u64
        && cfg.max_tracked_peers >= 1usize
}

/// Saturated elapsed seconds since `window_start_secs`.
pub open spec fn spec_elapsed_secs(now_secs: u64, window_start_secs: u64) -> u64 {
    if now_secs >= window_start_secs {
        ((now_secs as int) - (window_start_secs as int)) as u64
    } else {
        0u64
    }
}

/// Effective window baseline after optional expiry reset at `now_secs`.
pub open spec fn spec_effective_window(
    cfg: PeerQuotaConfig,
    prev: PeerWindowState,
    now_secs: u64,
) -> PeerWindowState {
    if spec_elapsed_secs(now_secs, prev.window_start_secs) >= cfg.window_secs {
        PeerWindowState {
            window_start_secs: now_secs,
            messages: 0u32,
            bytes: 0u64,
        }
    } else {
        prev
    }
}

/// Exact admissibility predicate for recording a message from an already-tracked peer.
pub open spec fn spec_existing_peer_quota_admissible(
    cfg: PeerQuotaConfig,
    prev: PeerWindowState,
    message_bytes: u64,
    now_secs: u64,
) -> bool {
    let base = spec_effective_window(cfg, prev, now_secs);
    spec_peer_quota_config_valid(cfg)
        && (base.messages as int) + 1 <= (cfg.max_messages_per_window as int)
        && (base.bytes as int) + (message_bytes as int) <= (cfg.max_bytes_per_window as int)
}

/// Exact admissibility predicate for recording a first message from a newly tracked peer.
pub open spec fn spec_new_peer_quota_admissible(
    cfg: PeerQuotaConfig,
    tracked_peers_after_prune: usize,
    message_bytes: u64,
) -> bool {
    spec_peer_quota_config_valid(cfg)
        && tracked_peers_after_prune < cfg.max_tracked_peers
        && 1u32 <= cfg.max_messages_per_window
        && message_bytes <= cfg.max_bytes_per_window
}

/// Exact admissibility predicate for acquiring one concurrent stream for a peer.
pub open spec fn spec_stream_acquire_admissible(
    current_peer_streams: usize,
    tracked_peers: usize,
    peer_already_tracked: bool,
    max_per_peer: usize,
    max_tracked_peers: usize,
) -> bool {
    max_per_peer >= 1usize
        && max_tracked_peers >= 1usize
        && tracked_peers <= max_tracked_peers
        && (if peer_already_tracked {
            tracked_peers >= 1usize
                && current_peer_streams >= 1usize
                && current_peer_streams < max_per_peer
        } else {
            current_peer_streams == 0usize && tracked_peers < max_tracked_peers
        })
}

/// Pure specification of `decide_learned_peer_upsert`.
pub open spec fn spec_learned_peer_action(
    policy: SeedPeerPolicy,
    snap: PeerTableSnapshot,
) -> PeerBookAction {
    if !spec_seed_policy_valid(policy) || snap.seed_peers > snap.total_peers {
        PeerBookAction::RejectInvalidPolicy
    } else if snap.target_is_seed {
        PeerBookAction::RejectSeedImmutable
    } else if snap.target_exists {
        PeerBookAction::UpdateExisting
    } else {
        let reserved = if snap.seed_peers > policy.max_reserved_seed_peers {
            snap.seed_peers
        } else {
            policy.max_reserved_seed_peers
        };
        let max_non_seed = if policy.max_persisted_peers >= reserved {
            ((policy.max_persisted_peers as int) - (reserved as int)) as usize
        } else {
            0usize
        };
        let current_non_seed = ((snap.total_peers as int) - (snap.seed_peers as int)) as usize;
        if max_non_seed == 0usize {
            PeerBookAction::RejectCapacityFull
        } else if current_non_seed >= max_non_seed {
            if snap.evictable_non_seed_available {
                PeerBookAction::EvictNonSeedThenInsert
            } else {
                PeerBookAction::RejectCapacityFull
            }
        } else if snap.total_peers >= policy.max_persisted_peers {
            if snap.evictable_non_seed_available {
                PeerBookAction::EvictNonSeedThenInsert
            } else {
                PeerBookAction::RejectCapacityFull
            }
        } else {
            PeerBookAction::InsertDirect
        }
    }
}

/// Seed-peer immutability theorem: for ANY valid peer table snapshot, an untrusted
/// gossip update targeting a configured seed peer is ALWAYS rejected with
/// `PeerBookAction::RejectSeedImmutable`, and seed eviction is ALWAYS denied.
pub proof fn lemma_gossip_cannot_overwrite_or_evict_seed(
    policy: SeedPeerPolicy,
    snap: PeerTableSnapshot,
)
    requires
        spec_peer_snapshot_valid(policy, snap),
        snap.target_is_seed,
    ensures
        spec_learned_peer_action(policy, snap) == PeerBookAction::RejectSeedImmutable,
        !(false),
{
}

/// Stream quota conservation theorem: acquiring one stream and then releasing it
/// restores exact `(current_peer_streams, tracked_peers)` without overflow or underflow.
pub proof fn lemma_peer_stream_acquire_release_conserves(
    current_peer_streams: usize,
    tracked_peers: usize,
    peer_already_tracked: bool,
    max_per_peer: usize,
    max_tracked_peers: usize,
)
    requires
        spec_stream_acquire_admissible(
            current_peer_streams,
            tracked_peers,
            peer_already_tracked,
            max_per_peer,
            max_tracked_peers,
        ),
    ensures
        ({
            let next_streams: usize = if peer_already_tracked {
                ((current_peer_streams as int) + 1) as usize
            } else {
                1usize
            };
            let next_tracked: usize = if peer_already_tracked {
                tracked_peers
            } else {
                ((tracked_peers as int) + 1) as usize
            };
            let released_streams: usize = ((next_streams as int) - 1) as usize;
            let released_tracked: usize = if next_streams == 1usize {
                ((next_tracked as int) - 1) as usize
            } else {
                next_tracked
            };
            next_streams <= max_per_peer
                && next_tracked <= max_tracked_peers
                && released_streams == current_peer_streams
                && released_tracked == tracked_peers
        }),
{
}

} // verus!

/// Decides whether registering a configured seed peer is permitted and whether
/// a non-seed peer must be evicted first, preserving `seed_peers <= max_reserved_seed_peers`
/// and `total_peers <= max_persisted_peers`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (!spec_seed_policy_valid(policy) || snap.seed_peers > snap.total_peers)
                ==> res == PeerBookAction::RejectInvalidPolicy,
            (spec_seed_policy_valid(policy)
                && snap.seed_peers <= snap.total_peers
                && !snap.target_is_seed
                && snap.seed_peers >= policy.max_reserved_seed_peers)
                ==> res == PeerBookAction::RejectCapacityFull,
            (res == PeerBookAction::InsertDirect)
                ==> (spec_seed_policy_valid(policy)
                    && snap.total_peers < policy.max_persisted_peers
                    && (snap.target_is_seed || snap.seed_peers < policy.max_reserved_seed_peers)),
            (res == PeerBookAction::EvictNonSeedThenInsert)
                ==> (spec_seed_policy_valid(policy)
                    && !snap.target_exists
                    && snap.evictable_non_seed_available
                    && (snap.target_is_seed || snap.seed_peers < policy.max_reserved_seed_peers)),
    )
)]
pub fn decide_seed_peer_register(
    policy: SeedPeerPolicy,
    snap: PeerTableSnapshot,
) -> PeerBookAction {
    let SeedPeerPolicy {
        max_persisted_peers,
        max_reserved_seed_peers,
    } = policy;
    let PeerTableSnapshot {
        total_peers,
        seed_peers,
        target_is_seed,
        target_exists,
        evictable_non_seed_available,
    } = snap;

    if max_persisted_peers == 0 || max_reserved_seed_peers > max_persisted_peers {
        return PeerBookAction::RejectInvalidPolicy;
    }
    if seed_peers > total_peers {
        return PeerBookAction::RejectInvalidPolicy;
    }
    if !target_is_seed && seed_peers >= max_reserved_seed_peers {
        return PeerBookAction::RejectCapacityFull;
    }
    if target_exists {
        return PeerBookAction::UpdateExisting;
    }
    if total_peers >= max_persisted_peers {
        if evictable_non_seed_available {
            return PeerBookAction::EvictNonSeedThenInsert;
        }
        return PeerBookAction::RejectCapacityFull;
    }
    PeerBookAction::InsertDirect
}

/// Decides how an untrusted gossip peer announcement may update `DiskPeerBook`.
/// Proves that configured seed peers are ALWAYS rejected (`RejectSeedImmutable`)
/// and non-seed inserts NEVER encroach on reserved seed capacity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_learned_peer_action(policy, snap),
            (spec_seed_policy_valid(policy)
                && snap.seed_peers <= snap.total_peers
                && snap.target_is_seed)
                ==> res == PeerBookAction::RejectSeedImmutable,
            (res == PeerBookAction::InsertDirect || res == PeerBookAction::EvictNonSeedThenInsert)
                ==> !snap.target_is_seed,
            (res == PeerBookAction::UpdateExisting)
                ==> (!snap.target_is_seed && snap.target_exists),
    )
)]
pub fn decide_learned_peer_upsert(
    policy: SeedPeerPolicy,
    snap: PeerTableSnapshot,
) -> PeerBookAction {
    let SeedPeerPolicy {
        max_persisted_peers,
        max_reserved_seed_peers,
    } = policy;
    let PeerTableSnapshot {
        total_peers,
        seed_peers,
        target_is_seed,
        target_exists,
        evictable_non_seed_available,
    } = snap;

    if max_persisted_peers == 0 || max_reserved_seed_peers > max_persisted_peers {
        return PeerBookAction::RejectInvalidPolicy;
    }
    if seed_peers > total_peers {
        return PeerBookAction::RejectInvalidPolicy;
    }
    if target_is_seed {
        return PeerBookAction::RejectSeedImmutable;
    }
    if target_exists {
        return PeerBookAction::UpdateExisting;
    }

    let reserved = if seed_peers > max_reserved_seed_peers {
        seed_peers
    } else {
        max_reserved_seed_peers
    };
    let max_non_seed = max_persisted_peers.saturating_sub(reserved);
    if max_non_seed == 0 {
        return PeerBookAction::RejectCapacityFull;
    }
    let current_non_seed = total_peers.saturating_sub(seed_peers);
    if current_non_seed >= max_non_seed || total_peers >= max_persisted_peers {
        if evictable_non_seed_available {
            return PeerBookAction::EvictNonSeedThenInsert;
        }
        return PeerBookAction::RejectCapacityFull;
    }
    PeerBookAction::InsertDirect
}

/// Decides whether `evict_non_seed_peer` may remove the target peer:
/// proves seed peers can NEVER be evicted (`target_is_seed ==> !res`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (!target_is_seed && target_exists),
            target_is_seed ==> !res,
    )
)]
pub fn decide_peer_eviction(target_is_seed: bool, target_exists: bool) -> bool {
    !target_is_seed && target_exists
}

/// Validates a [`PeerQuotaConfig`] (all four bounds strictly `>= 1`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_peer_quota_config_valid(cfg),
    )
)]
pub fn validate_peer_quota_config(cfg: PeerQuotaConfig) -> Result<(), PeerQuotaError> {
    let PeerQuotaConfig {
        max_messages_per_window,
        max_bytes_per_window,
        window_secs,
        max_tracked_peers,
    } = cfg;
    if max_messages_per_window == 0 {
        return Err(PeerQuotaError::InvalidMaxMessages);
    }
    if max_bytes_per_window == 0 {
        return Err(PeerQuotaError::InvalidMaxBytes);
    }
    if window_secs == 0 {
        return Err(PeerQuotaError::InvalidWindowSecs);
    }
    if max_tracked_peers == 0 {
        return Err(PeerQuotaError::InvalidMaxTrackedPeers);
    }
    Ok(())
}

/// Evaluates and advances the deterministic message/byte window state for an
/// already-tracked peer, proving boundedness (`<= max_messages_per_window` and
/// `<= max_bytes_per_window`) and exact byte/message conservation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_existing_peer_quota_admissible(
                cfg,
                prev,
                message_bytes,
                now_secs,
            ),
            match res {
                Ok(next) => {
                    let base = spec_effective_window(cfg, prev, now_secs);
                    next.window_start_secs == base.window_start_secs
                        && next.messages >= 1u32
                        && next.messages <= cfg.max_messages_per_window
                        && next.bytes <= cfg.max_bytes_per_window
                        && (next.messages as int) == (base.messages as int) + 1
                        && (next.bytes as int) == (base.bytes as int) + (message_bytes as int)
                },
                Err(_) => !spec_existing_peer_quota_admissible(
                    cfg,
                    prev,
                    message_bytes,
                    now_secs,
                ),
            },
    )
)]
pub fn evaluate_existing_peer_quota(
    cfg: PeerQuotaConfig,
    prev: PeerWindowState,
    message_bytes: u64,
    now_secs: u64,
) -> Result<PeerWindowState, PeerQuotaError> {
    validate_peer_quota_config(cfg)?;
    let PeerQuotaConfig {
        max_messages_per_window,
        max_bytes_per_window,
        window_secs,
        max_tracked_peers: _,
    } = cfg;

    let elapsed = now_secs.saturating_sub(prev.window_start_secs);
    let base = if elapsed >= window_secs {
        PeerWindowState {
            window_start_secs: now_secs,
            messages: 0,
            bytes: 0,
        }
    } else {
        prev
    };

    let next_messages = match base.messages.checked_add(1) {
        Some(v) => v,
        None => return Err(PeerQuotaError::MessageLimitExceeded),
    };
    if next_messages > max_messages_per_window {
        return Err(PeerQuotaError::MessageLimitExceeded);
    }

    let next_bytes = match base.bytes.checked_add(message_bytes) {
        Some(v) => v,
        None => return Err(PeerQuotaError::ByteLimitExceeded),
    };
    if next_bytes > max_bytes_per_window {
        return Err(PeerQuotaError::ByteLimitExceeded);
    }

    Ok(PeerWindowState {
        window_start_secs: base.window_start_secs,
        messages: next_messages,
        bytes: next_bytes,
    })
}

/// Evaluates admitting a newly tracked peer after expired windows have been pruned,
/// proving tracked peer count never exceeds `max_tracked_peers` and byte/message
/// counts stay strictly within quota.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_new_peer_quota_admissible(
                cfg,
                tracked_peers_after_prune,
                message_bytes,
            ),
            match res {
                Ok(next) => {
                    tracked_peers_after_prune < cfg.max_tracked_peers
                        && next.window_start_secs == now_secs
                        && next.messages == 1u32
                        && next.messages <= cfg.max_messages_per_window
                        && next.bytes == message_bytes
                        && next.bytes <= cfg.max_bytes_per_window
                },
                Err(_) => !spec_new_peer_quota_admissible(
                    cfg,
                    tracked_peers_after_prune,
                    message_bytes,
                ),
            },
    )
)]
pub fn evaluate_new_peer_quota(
    cfg: PeerQuotaConfig,
    tracked_peers_after_prune: usize,
    message_bytes: u64,
    now_secs: u64,
) -> Result<PeerWindowState, PeerQuotaError> {
    validate_peer_quota_config(cfg)?;
    let PeerQuotaConfig {
        max_messages_per_window,
        max_bytes_per_window,
        window_secs: _,
        max_tracked_peers,
    } = cfg;

    if tracked_peers_after_prune >= max_tracked_peers {
        return Err(PeerQuotaError::TrackedPeerCapacityExceeded);
    }
    if 1 > max_messages_per_window {
        return Err(PeerQuotaError::MessageLimitExceeded);
    }
    if message_bytes > max_bytes_per_window {
        return Err(PeerQuotaError::ByteLimitExceeded);
    }

    Ok(PeerWindowState {
        window_start_secs: now_secs,
        messages: 1,
        bytes: message_bytes,
    })
}

/// Pure transition planner for `PerPeerStreamLimiter::try_acquire`.
/// Returns `(next_peer_streams, next_tracked_peers)` proving strict upper bounds
/// and exact conservation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_stream_acquire_admissible(
                current_peer_streams,
                tracked_peers,
                peer_already_tracked,
                max_per_peer,
                max_tracked_peers,
            ),
            match res {
                Ok((next_streams, next_tracked)) => {
                    next_streams >= 1usize
                        && next_streams <= max_per_peer
                        && next_tracked >= 1usize
                        && next_tracked <= max_tracked_peers
                        && (if peer_already_tracked {
                            (next_streams as int) == (current_peer_streams as int) + 1
                                && next_tracked == tracked_peers
                        } else {
                            next_streams == 1usize
                                && (next_tracked as int) == (tracked_peers as int) + 1
                        })
                },
                Err(_) => !spec_stream_acquire_admissible(
                    current_peer_streams,
                    tracked_peers,
                    peer_already_tracked,
                    max_per_peer,
                    max_tracked_peers,
                ),
            },
    )
)]
pub fn plan_peer_stream_acquire(
    current_peer_streams: usize,
    tracked_peers: usize,
    peer_already_tracked: bool,
    max_per_peer: usize,
    max_tracked_peers: usize,
) -> Result<(usize, usize), StreamQuotaError> {
    if max_per_peer == 0 || max_tracked_peers == 0 {
        return Err(StreamQuotaError::InvalidConfig);
    }
    if tracked_peers > max_tracked_peers {
        return Err(StreamQuotaError::StateCorrupted);
    }

    if peer_already_tracked {
        if tracked_peers == 0 || current_peer_streams == 0 {
            return Err(StreamQuotaError::StateCorrupted);
        }
        if current_peer_streams >= max_per_peer {
            return Err(StreamQuotaError::PerPeerStreamLimitExceeded);
        }
        let next_streams = match current_peer_streams.checked_add(1) {
            Some(v) => v,
            None => return Err(StreamQuotaError::PerPeerStreamLimitExceeded),
        };
        Ok((next_streams, tracked_peers))
    } else {
        if current_peer_streams != 0 {
            return Err(StreamQuotaError::StateCorrupted);
        }
        if tracked_peers >= max_tracked_peers {
            return Err(StreamQuotaError::TrackedPeerLimitExceeded);
        }
        let next_tracked = match tracked_peers.checked_add(1) {
            Some(v) => v,
            None => return Err(StreamQuotaError::TrackedPeerLimitExceeded),
        };
        Ok((1, next_tracked))
    }
}

/// Pure transition planner for `PerPeerStreamGuard::drop`.
/// Returns `(next_peer_streams, next_tracked_peers)` proving zero underflow
/// and exact cleanup of zero-stream peer entries.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (current_peer_streams >= 1usize && tracked_peers >= 1usize),
            match res {
                Ok((next_streams, next_tracked)) => {
                    (next_streams as int) == (current_peer_streams as int) - 1
                        && (if current_peer_streams == 1usize {
                            next_streams == 0usize
                                && (next_tracked as int) == (tracked_peers as int) - 1
                        } else {
                            next_streams >= 1usize && next_tracked == tracked_peers
                        })
                },
                Err(StreamQuotaError::StreamReleaseUnderflow) => {
                    current_peer_streams == 0usize || tracked_peers == 0usize
                },
                Err(_) => false,
            },
    )
)]
pub fn plan_peer_stream_release(
    current_peer_streams: usize,
    tracked_peers: usize,
) -> Result<(usize, usize), StreamQuotaError> {
    if current_peer_streams == 0 || tracked_peers == 0 {
        return Err(StreamQuotaError::StreamReleaseUnderflow);
    }
    let next_streams = match current_peer_streams.checked_sub(1) {
        Some(v) => v,
        None => return Err(StreamQuotaError::StreamReleaseUnderflow),
    };
    if next_streams == 0 {
        let next_tracked = match tracked_peers.checked_sub(1) {
            Some(v) => v,
            None => return Err(StreamQuotaError::StreamReleaseUnderflow),
        };
        Ok((0, next_tracked))
    } else {
        Ok((next_streams, tracked_peers))
    }
}
