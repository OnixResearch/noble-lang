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
use std::fmt;
use std::fs;
use std::future::Future;
use std::io::{Read as _, Write as _};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
#[cfg(unix)]
use std::os::unix::fs::{FileTypeExt as _, OpenOptionsExt as _, PermissionsExt as _};
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{compiler_fence, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use iroh::endpoint::{presets, Connection};
use iroh::{Endpoint, EndpointAddr, EndpointId, RelayMap, RelayMode, RelayUrl, TransportAddr};
use noble_store_core::merkle_world::{
    reconcile_world_from_peer, reconcile_world_from_peer_admitting, MAX_HAMT_REACHABLE_BLOBS,
};
use noble_verify_core::npkg_v3_core::{verify_npkg_v3_structural_bytes, NpkgV3Admitted};
use noble_verify_core::pqc_lms::ct_root_eq;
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
use crate::fs_slot::{
    atomic_write_via_nofollow_temp_mode, next_atomic_write_seq,
    read_regular_file_nofollow_owner_only, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, write_new_nofollow_temp_mode, ReadOwnerOnlyError,
};
use crate::local_disk::{
    ensure_hardened_dir, reject_symlink_dest, AtomicWorldRootRef, ShardedDiskBlobStore,
};
use crate::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};
use crate::ucm_remote_compute::{
    RemoteNativeExecBridge, RemoteNativeExecOutcome, E_COMPUTE_REMOTE_TAMPER,
};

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

/// Validated pinned private relay URL constructible ONLY via [`PinnedRelayUrl::parse`] or
/// [`parse_pinned_relay_url`].
///
/// Enforces:
/// - `https://` scheme, or `http://` strictly for explicit loopback hosts (`127.0.0.1`, `[::1]`,
///   `localhost`).
/// - Zero credentials (`username`/`password`), zero query string, zero fragment.
/// - Non-empty host that is NOT unspecified (`0.0.0.0`/`::`), multicast, broadcast, or link-local
///   (`169.254.0.0/16` / `fe80::/10`, including IPv4-mapped IPv6 equivalents).
/// - Not a public Number 0 relay domain (`iroh.network`, `*.iroh.network`, `iroh.link`,
///   `*.iroh.link`, `n0.computer`, `*.n0.computer`).
/// - Canonical host comparison normalizing a trailing DNS root dot (`relay.onix.internal.` ==
///   `relay.onix.internal`).
#[derive(Clone, Debug)]
pub struct PinnedRelayUrl(RelayUrl);

fn is_ipv6_link_local(v6: Ipv6Addr) -> bool {
    (v6.segments()[0] & 0xffc0) == 0xfe80
}

fn is_forbidden_authenticated_ip(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => {
            v4.is_unspecified() || v4.is_multicast() || v4.is_broadcast() || v4.is_link_local()
        }
        IpAddr::V6(v6) => {
            v6.is_unspecified()
                || v6.is_multicast()
                || is_ipv6_link_local(v6)
                || v6.to_ipv4_mapped().is_some_and(|v4| {
                    v4.is_unspecified()
                        || v4.is_multicast()
                        || v4.is_broadcast()
                        || v4.is_link_local()
                })
        }
    }
}

fn normalize_relay_host_ascii(host: &str) -> String {
    let lower = host.to_ascii_lowercase();
    lower.strip_suffix('.').unwrap_or(&lower).to_string()
}

fn is_forbidden_public_relay_domain(canonical_host: &str) -> bool {
    const FORBIDDEN_DOMAINS: [&str; 3] = ["iroh.network", "iroh.link", "n0.computer"];
    FORBIDDEN_DOMAINS.iter().any(|domain| {
        canonical_host == *domain
            || canonical_host
                .strip_suffix(domain)
                .is_some_and(|prefix| prefix.ends_with('.'))
    })
}

fn validate_relay_host_and_check_loopback(raw_host: &str, raw_url: &str) -> Result<bool, String> {
    if raw_host.starts_with('[') && raw_host.ends_with(']') {
        let inner = &raw_host[1..raw_host.len().saturating_sub(1)];
        let v6: Ipv6Addr = inner.parse().map_err(|e| {
            format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: invalid IPv6 host in --relay-url `{raw_url}`: {e}"
            )
        })?;
        if is_forbidden_authenticated_ip(IpAddr::V6(v6)) {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{raw_url}` forbids unspecified, \
                 multicast, broadcast, or link-local host `{raw_host}`"
            ));
        }
        return Ok(v6 == Ipv6Addr::LOCALHOST);
    }
    if let Ok(v4) = raw_host.parse::<Ipv4Addr>() {
        if is_forbidden_authenticated_ip(IpAddr::V4(v4)) {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{raw_url}` forbids unspecified, \
                 multicast, broadcast, or link-local host `{raw_host}`"
            ));
        }
        return Ok(v4 == Ipv4Addr::LOCALHOST);
    }
    let lower = raw_host.to_ascii_lowercase();
    let canonical = lower.strip_suffix('.').unwrap_or(&lower);
    if canonical.is_empty()
        || canonical.starts_with('.')
        || canonical.ends_with('.')
        || canonical.contains("..")
    {
        return Err(format!(
            "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{raw_url}` has invalid host `{raw_host}`"
        ));
    }
    if is_forbidden_public_relay_domain(canonical) {
        return Err(format!(
            "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{raw_url}` refuses public Number 0 relay \
             domain `{canonical}`"
        ));
    }
    Ok(canonical == "localhost")
}

fn relay_urls_equivalent(a: &RelayUrl, b: &RelayUrl) -> bool {
    if a.scheme() != b.scheme()
        || a.username() != b.username()
        || a.password() != b.password()
        || a.port_or_known_default() != b.port_or_known_default()
        || a.path() != b.path()
        || a.query() != b.query()
        || a.fragment() != b.fragment()
    {
        return false;
    }
    match (a.host_str(), b.host_str()) {
        (Some(ha), Some(hb)) => normalize_relay_host_ascii(ha) == normalize_relay_host_ascii(hb),
        (None, Some(_)) | (Some(_), None) | (None, None) => false,
    }
}

impl PinnedRelayUrl {
    /// Parse and strictly validate a pinned private relay URL.
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url must be non-empty"
            ));
        }
        let url: RelayUrl = trimmed.parse().map_err(|e| {
            format!("{E_TRANSPORT_ADDR_FORBIDDEN}: invalid --relay-url `{trimmed}`: {e}")
        })?;
        if !url.username().is_empty() || url.password().is_some() {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{trimmed}` forbids embedded credentials"
            ));
        }
        if url.query().is_some() || url.fragment().is_some() {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{trimmed}` forbids query strings and \
                 fragments"
            ));
        }
        let Some(raw_host) = url.host_str() else {
            return Err(format!(
                "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{trimmed}` must specify a host"
            ));
        };
        let is_loopback = validate_relay_host_and_check_loopback(raw_host, trimmed)?;
        match url.scheme() {
            "https" => {}
            "http" if is_loopback => {}
            "http" => {
                return Err(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: plaintext http:// --relay-url `{trimmed}` is \
                     permitted only for loopback (127.0.0.1, [::1], localhost)"
                ));
            }
            other => {
                return Err(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: --relay-url `{trimmed}` forbids scheme `{other}`"
                ));
            }
        }
        Ok(Self(url))
    }

    /// Borrow the underlying validated [`RelayUrl`].
    #[must_use]
    pub fn as_relay_url(&self) -> &RelayUrl {
        &self.0
    }

    /// Consume into the underlying validated [`RelayUrl`].
    #[must_use]
    pub fn into_relay_url(self) -> RelayUrl {
        self.0
    }

    /// Return `true` iff `other` refers to the exact same pinned relay URL (normalizing any
    /// trailing DNS root dot in the host).
    #[must_use]
    pub fn matches_relay_url(&self, other: &RelayUrl) -> bool {
        relay_urls_equivalent(&self.0, other)
    }
}

impl PartialEq for PinnedRelayUrl {
    fn eq(&self, other: &Self) -> bool {
        relay_urls_equivalent(&self.0, &other.0)
    }
}

impl Eq for PinnedRelayUrl {}

impl fmt::Display for PinnedRelayUrl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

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
    /// Explicit opt-in multi-host/LAN + pinned private relay bind requiring a persisted Ed25519
    /// `SecretKey`, a non-empty `BTreeSet<EndpointId>` peer allowlist, and a validated
    /// [`PinnedRelayUrl`] (refusing any untrusted relay URL fail-closed).
    AuthenticatedRelayBind {
        bind_addr: SocketAddr,
        allowed_peers: BTreeSet<EndpointId>,
        relay_url: PinnedRelayUrl,
    },
}

/// Parse and validate a pinned private [`PinnedRelayUrl`].
pub fn parse_pinned_relay_url(raw: &str) -> Result<PinnedRelayUrl, String> {
    PinnedRelayUrl::parse(raw)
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
            }
            | Self::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers,
                relay_url: _,
            } => allowed_peers.contains(peer_id),
        }
    }

    /// Return the pinned private relay URL, if configured on this profile.
    #[must_use]
    pub fn relay_url(&self) -> Option<&PinnedRelayUrl> {
        match self {
            Self::LoopbackOnly
            | Self::AuthenticatedBind {
                bind_addr: _,
                allowed_peers: _,
            } => None,
            Self::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers: _,
                relay_url,
            } => Some(relay_url),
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
            Self::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers: _,
                relay_url: _,
            } => "authenticated_relay_bind",
        }
    }

    /// Return `true` iff `label` is a valid machine-readable [`TransportBindProfile::label`].
    #[must_use]
    pub fn is_valid_label(label: &str) -> bool {
        matches!(
            label,
            "loopback_only" | "authenticated_bind" | "authenticated_relay_bind"
        )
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
        }
        | TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers,
            relay_url: _,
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

fn validate_authenticated_transport_addrs(
    peer_addr: &EndpointAddr,
    allowed_peers: &BTreeSet<EndpointId>,
    pinned_relay: Option<&PinnedRelayUrl>,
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
            TransportAddr::Ip(sa) if is_forbidden_authenticated_ip(sa.ip()) || sa.port() == 0 => {
                return Err(CoreError::Transport(format!(
                    "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses unspecified, \
                     multicast, broadcast, link-local, or port-0 peer IP `{sa}`"
                )));
            }
            TransportAddr::Ip(_) => {}
            TransportAddr::Relay(url) => match pinned_relay {
                Some(expected) if expected.matches_relay_url(url) => {}
                Some(expected) => {
                    return Err(CoreError::Transport(format!(
                        "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated relay profile refuses \
                         untrusted relay URL `{url}` (expected pinned `{expected}`)"
                    )));
                }
                None => {
                    return Err(CoreError::Transport(format!(
                        "{E_TRANSPORT_ADDR_FORBIDDEN}: authenticated profile refuses relay URLs"
                    )));
                }
            },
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
/// Rejects empty `addrs`, `TransportAddr::Custom`, any non-loopback IP under
/// [`TransportBindProfile::LoopbackOnly`], any relay URL under `LoopbackOnly` or
/// `AuthenticatedBind`, any non-pinned relay URL under `AuthenticatedRelayBind`, and any
/// non-allowlisted `EndpointId` under authenticated profiles.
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
        } => validate_authenticated_transport_addrs(peer_addr, allowed_peers, None),
        TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers,
            relay_url,
        } => validate_authenticated_transport_addrs(peer_addr, allowed_peers, Some(relay_url)),
    }
}

/// Explicit presence of a persisted Ed25519 `SecretKey` when constructing a [`TransportBindProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecretKeyPresence {
    /// A persisted owner-only `SecretKey` was supplied.
    Present,
    /// No persisted `SecretKey` was supplied.
    Absent,
}

/// Parse CLI `--bind-addr`, `--secret-key-file` presence, and `--allow-peer` allowlist into a
/// fail-closed [`TransportBindProfile`].
pub fn parse_bind_profile_flags(
    bind_addr_raw: Option<&str>,
    has_secret_key: bool,
    allowed_peers: BTreeSet<EndpointId>,
) -> Result<TransportBindProfile, String> {
    let key_presence = if has_secret_key {
        SecretKeyPresence::Present
    } else {
        SecretKeyPresence::Absent
    };
    parse_bind_profile_flags_with_relay(bind_addr_raw, key_presence, allowed_peers, None)
}

/// Parse CLI `--bind-addr`, `--secret-key-file` presence, `--allow-peer` allowlist, and optional
/// pinned private `--relay-url` into a fail-closed [`TransportBindProfile`].
pub fn parse_bind_profile_flags_with_relay(
    bind_addr_raw: Option<&str>,
    secret_key_presence: SecretKeyPresence,
    allowed_peers: BTreeSet<EndpointId>,
    relay_url_raw: Option<&str>,
) -> Result<TransportBindProfile, String> {
    match bind_addr_raw {
        Some(addr_str) => {
            let bind_addr: SocketAddr = addr_str
                .parse()
                .map_err(|e| format!("invalid --bind-addr `{addr_str}`: {e}"))?;
            let has_key = matches!(secret_key_presence, SecretKeyPresence::Present);
            if !has_key || allowed_peers.is_empty() {
                return Err(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: `--bind-addr` requires `--secret-key-file` and \
                     at least one `--allow-peer` (or `--fleet-json`)"
                ));
            }
            match relay_url_raw {
                Some(relay_str) => {
                    let relay_url = parse_pinned_relay_url(relay_str)?;
                    Ok(TransportBindProfile::AuthenticatedRelayBind {
                        bind_addr,
                        allowed_peers,
                        relay_url,
                    })
                }
                None => Ok(TransportBindProfile::AuthenticatedBind {
                    bind_addr,
                    allowed_peers,
                }),
            }
        }
        None => {
            if relay_url_raw.is_some() {
                return Err(format!(
                    "{E_TRANSPORT_AUTH_REQUIRED}: `--relay-url` requires `--bind-addr`, \
                     `--secret-key-file`, and at least one allowed peer"
                ));
            }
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

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NONBLOCK_FLAG: i32 = 0o4_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NONBLOCK_FLAG: i32 = 0x0004;

fn decode_secret_key_bytes(path: &Path, raw: &[u8]) -> Result<iroh::SecretKey, String> {
    let mut key_bytes = ZeroizingSecretKey([0u8; 32]);
    if raw.len() == 32 {
        key_bytes.0.copy_from_slice(raw);
        return Ok(iroh::SecretKey::from_bytes(&key_bytes.0));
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
    hex::decode_to_slice(trimmed.as_bytes(), &mut key_bytes.0).map_err(|e| {
        format!(
            "invalid --secret-key-file `{}` hex encoding: {e}",
            path.display()
        )
    })?;
    Ok(iroh::SecretKey::from_bytes(&key_bytes.0))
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
        Ok(bytes) => ZeroizingSecretBytes(bytes),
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
    decode_secret_key_bytes(path, &raw.0)
}

/// Live-reloadable peer allowlist storage shared between server handle and accept loop.
pub(crate) type LiveAllowedPeers = Option<Arc<RwLock<BTreeSet<EndpointId>>>>;

/// Construct a [`LiveAllowedPeers`] handle from a validated [`TransportBindProfile`].
#[must_use]
pub(crate) fn init_live_allowed_peers(profile: &TransportBindProfile) -> LiveAllowedPeers {
    match profile {
        TransportBindProfile::LoopbackOnly => None,
        TransportBindProfile::AuthenticatedBind {
            bind_addr: _,
            allowed_peers,
        }
        | TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers,
            relay_url: _,
        } => Some(Arc::new(RwLock::new(allowed_peers.clone()))),
    }
}

/// Check whether `peer_id` is currently authorized by `live` (fail-closed on poisoned lock).
#[must_use]
pub(crate) fn live_allows_peer(live: &LiveAllowedPeers, peer_id: &EndpointId) -> bool {
    match live {
        None => true,
        Some(lock) => match lock.read() {
            Ok(guard) => guard.contains(peer_id),
            Err(_) => false,
        },
    }
}

/// Return the current allowlist cardinality (`0` for `LoopbackOnly` or poisoned lock).
#[must_use]
pub(crate) fn live_allowed_peer_count(live: &LiveAllowedPeers) -> usize {
    match live {
        None => 0,
        Some(lock) => match lock.read() {
            Ok(guard) => guard.len(),
            Err(_) => 0,
        },
    }
}

/// Return an up-to-date [`TransportBindProfile`] snapshot reflecting the live allowlist.
#[must_use]
pub(crate) fn live_bind_profile_snapshot(
    initial: &TransportBindProfile,
    live: &LiveAllowedPeers,
) -> TransportBindProfile {
    let read_live = |fallback: &BTreeSet<EndpointId>| -> BTreeSet<EndpointId> {
        match live {
            Some(lock) => match lock.read() {
                Ok(guard) => guard.clone(),
                Err(_) => BTreeSet::new(),
            },
            None => fallback.clone(),
        }
    };
    match initial {
        TransportBindProfile::LoopbackOnly => TransportBindProfile::LoopbackOnly,
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers,
        } => TransportBindProfile::AuthenticatedBind {
            bind_addr: *bind_addr,
            allowed_peers: read_live(allowed_peers),
        },
        TransportBindProfile::AuthenticatedRelayBind {
            bind_addr,
            allowed_peers,
            relay_url,
        } => TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: *bind_addr,
            allowed_peers: read_live(allowed_peers),
            relay_url: relay_url.clone(),
        },
    }
}

/// Atomically replace the active peer allowlist for an `AuthenticatedBind` server.
///
/// Fails closed with `E_TRANSPORT_AUTH_REQUIRED` if the server is `LoopbackOnly` or if `next`
/// is empty.
pub(crate) fn swap_live_allowed_peers(
    live: &LiveAllowedPeers,
    next: BTreeSet<EndpointId>,
) -> Result<(), CoreError> {
    let Some(lock) = live else {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires AuthenticatedBind"
        )));
    };
    if next.is_empty() {
        return Err(CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: reload_allowed_peers requires a non-empty allowlist"
        )));
    }
    let mut guard = lock.write().map_err(|_| {
        CoreError::Transport(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: allowed_peers lock poisoned"
        ))
    })?;
    *guard = next;
    Ok(())
}

struct ZeroizingSecretBytes(Vec<u8>);

impl Drop for ZeroizingSecretBytes {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(self.0.as_slice());
        compiler_fence(Ordering::SeqCst);
    }
}

struct ZeroizingSecretKey([u8; 32]);

impl Drop for ZeroizingSecretKey {
    fn drop(&mut self) {
        for b in &mut self.0 {
            *b = 0;
        }
        let _ = std::hint::black_box(&self.0);
        compiler_fence(Ordering::SeqCst);
    }
}

fn fsync_parent_dir(parent_dir: &Path) -> Result<(), CoreError> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(crate::fs_slot::o_nofollow_flag());
    let dir_handle = opts.open(parent_dir).map_err(|e| {
        CoreError::Transport(format!(
            "open parent directory `{}` for fsync: {e}",
            parent_dir.display()
        ))
    })?;
    let meta = dir_handle.metadata().map_err(|e| {
        CoreError::Transport(format!(
            "stat parent directory `{}` for fsync: {e}",
            parent_dir.display()
        ))
    })?;
    if !meta.is_dir() {
        return Err(CoreError::Transport(format!(
            "parent path `{}` is not a directory",
            parent_dir.display()
        )));
    }
    dir_handle.sync_all().map_err(|e| {
        CoreError::Transport(format!(
            "fsync parent directory `{}`: {e}",
            parent_dir.display()
        ))
    })
}

fn resolve_keygen_destination(out_path: &Path) -> Result<(PathBuf, PathBuf, String), CoreError> {
    if out_path.as_os_str().is_empty() {
        return Err(CoreError::Transport(
            "secret key output path must be non-empty".to_string(),
        ));
    }
    let resolved = resolve_out_dir_path(out_path)?;
    reject_symlink_in_path(&resolved, true)?;
    let parent = resolved.parent().ok_or_else(|| {
        CoreError::Transport(format!(
            "secret key path `{}` has no parent directory",
            resolved.display()
        ))
    })?;
    let file_name = resolved
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| {
            CoreError::Transport(format!(
                "secret key path `{}` must have a valid UTF-8 file name",
                resolved.display()
            ))
        })?
        .to_string();
    let verified_parent = ensure_hardened_dir(parent)?;
    let dest = verified_parent.join(&file_name);
    reject_symlink_dest(&dest)?;
    Ok((verified_parent, dest, file_name))
}

fn verify_written_secret_key_file(
    dest: &Path,
    expected_public: &EndpointId,
) -> Result<(), CoreError> {
    let raw = match read_regular_file_nofollow_owner_only(dest, 128) {
        Ok(bytes) => ZeroizingSecretBytes(bytes),
        Err(ReadOwnerOnlyError::SymlinkAttack(msg)) => {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: secret key `{}` rejected ({msg})",
                dest.display()
            )));
        }
        Err(ReadOwnerOnlyError::PermissionsTooOpen(msg)) => {
            return Err(CoreError::Transport(format!(
                "{E_TRANSPORT_AUTH_REQUIRED}: secret key `{}` permissions too open ({msg})",
                dest.display()
            )));
        }
        Err(ReadOwnerOnlyError::NotFound) => {
            return Err(CoreError::Transport(format!(
                "written secret key `{}` vanished before verification",
                dest.display()
            )));
        }
        Err(ReadOwnerOnlyError::TooLarge) => {
            return Err(CoreError::Transport(format!(
                "written secret key `{}` exceeded 128 bytes",
                dest.display()
            )));
        }
        Err(ReadOwnerOnlyError::Other(msg)) => {
            return Err(CoreError::Transport(format!(
                "verify secret key `{}`: {msg}",
                dest.display()
            )));
        }
    };
    let parsed = decode_secret_key_bytes(dest, &raw.0).map_err(CoreError::Transport)?;
    if parsed.public() != *expected_public {
        return Err(CoreError::Transport(format!(
            "written secret key `{}` public key mismatch after persistence",
            dest.display()
        )));
    }
    Ok(())
}

/// Closed overwrite policy for [`generate_ed25519_secret_key_file`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeygenOverwriteMode {
    /// Fail closed if the destination key file already exists.
    FailIfExists,
    /// Atomically replace an existing key file via `O_NOFOLLOW` temp file + rename.
    Overwrite,
}

/// Verified outcome returned by [`generate_ed25519_secret_key_file`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeygenOutcome {
    pub endpoint_id: EndpointId,
    pub key_fingerprint_blake3: String,
    pub overwritten: bool,
}

/// Generate a fresh CSPRNG Ed25519 `iroh::SecretKey`, write it atomically as 64 lowercase hex
/// characters + `\n` with owner-only `0o600` mode via `O_NOFOLLOW`, and return a
/// [`KeygenOutcome`] reporting the endpoint ID, BLAKE3 pubkey fingerprint, and accurate
/// `overwritten` status.
pub fn generate_ed25519_secret_key_file(
    out_path: &Path,
    mode: KeygenOverwriteMode,
) -> Result<KeygenOutcome, CoreError> {
    const SECRET_KEY_FILE_MODE: u32 = 0o600;
    let (verified_parent, dest, file_name) = resolve_keygen_destination(out_path)?;
    let existed_before = fs::symlink_metadata(&dest).is_ok();
    if matches!(mode, KeygenOverwriteMode::FailIfExists) && existed_before {
        return Err(CoreError::Transport(format!(
            "secret key file `{}` already exists (pass --force to overwrite)",
            dest.display()
        )));
    }
    let key = iroh::SecretKey::generate();
    let endpoint_id = key.public();
    let key_fingerprint_blake3 = Blake3Hex32::of_bytes(endpoint_id.as_bytes()).to_hex();
    let raw_key = ZeroizingSecretKey(key.to_bytes());
    let mut encoded = ZeroizingSecretBytes(vec![0u8; 65]);
    hex::encode_to_slice(&raw_key.0, &mut encoded.0[..64])
        .map_err(|e| CoreError::Transport(format!("hex encode Ed25519 secret key: {e}")))?;
    encoded.0[64] = b'\n';

    let overwritten = match mode {
        KeygenOverwriteMode::Overwrite => {
            let seq = next_atomic_write_seq();
            let tmp_path =
                verified_parent.join(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
            atomic_write_via_nofollow_temp_mode(
                &tmp_path,
                &dest,
                &encoded.0,
                Some(SECRET_KEY_FILE_MODE),
            )
            .map_err(CoreError::Transport)?;
            existed_before
        }
        KeygenOverwriteMode::FailIfExists => {
            write_new_nofollow_temp_mode(&dest, &encoded.0, Some(SECRET_KEY_FILE_MODE))
                .map_err(CoreError::Transport)?;
            fsync_parent_dir(&verified_parent)?;
            false
        }
    };
    verify_written_secret_key_file(&dest, &endpoint_id)?;
    Ok(KeygenOutcome {
        endpoint_id,
        key_fingerprint_blake3,
        overwritten,
    })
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
pub(crate) async fn evict_managed_quic_conn(slot: &ManagedQuicConnSlot, managed: &ManagedQuicConn) {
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
    let (bind_addr, pinned_relay) = match profile {
        TransportBindProfile::LoopbackOnly => (SocketAddr::from((Ipv4Addr::LOCALHOST, 0)), None),
        TransportBindProfile::AuthenticatedBind {
            bind_addr,
            allowed_peers: _,
        } => (*bind_addr, None),
        TransportBindProfile::AuthenticatedRelayBind {
            bind_addr,
            allowed_peers: _,
            relay_url,
        } => (*bind_addr, Some(relay_url.as_relay_url().clone())),
    };
    let mut builder = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(bind_addr)
        .map_err(|e| CoreError::Transport(format!("iroh bind_addr `{bind_addr}` failed: {e}")))?;
    if let Some(relay_url) = pinned_relay {
        builder = builder.relay_mode(RelayMode::Custom(RelayMap::from(relay_url)));
    }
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
        }
        | TransportBindProfile::AuthenticatedRelayBind {
            bind_addr: _,
            allowed_peers: _,
            relay_url: _,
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
        let claimed_len = u64::try_from(wire_bytes.len())
            .map_err(|_| CoreError::Transport("wire bundle length overflows u64".to_string()))?;
        let blob_hash = BundleHash::of_bytes(&wire_bytes);
        let entry = DocIndexEntry {
            key: bundle.doc_key(),
            author,
            blob_hash: blob_hash.clone(),
            claimed_len,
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
    send.write_all(&[status]).await.map_err(|e| {
        CoreError::Transport(format!(
            "QUIC write status failed: {}",
            format_error_chain(&e)
        ))
    })?;
    send.write_all(&len_u32.to_be_bytes()).await.map_err(|e| {
        CoreError::Transport(format!("QUIC write len failed: {}", format_error_chain(&e)))
    })?;
    send.write_all(payload).await.map_err(|e| {
        CoreError::Transport(format!(
            "QUIC write payload failed: {}",
            format_error_chain(&e)
        ))
    })?;
    send.finish().map_err(|e| {
        CoreError::Transport(format!("QUIC finish failed: {}", format_error_chain(&e)))
    })?;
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
        let maybe_n = recv.read(&mut chunk[..to_read]).await.map_err(|e| {
            CoreError::Transport(format!(
                "QUIC chunked read failed: {}",
                format_error_chain(&e)
            ))
        })?;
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
    match recv.read(&mut extra).await.map_err(|e| {
        CoreError::Transport(format!("QUIC EOF check failed: {}", format_error_chain(&e)))
    })? {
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
    recv.read_exact(&mut header).await.map_err(|e| {
        CoreError::Transport(format!(
            "QUIC read header failed: {}",
            format_error_chain(&e)
        ))
    })?;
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

fn validate_bao_stream_bounds(
    total_len: u64,
    chunk_count: u64,
    packet_count: usize,
    verifier_chunk_count: u64,
) -> Result<(), StoreError> {
    let max_bundle_u64 = u64::try_from(MAX_BUNDLE_BYTES)
        .map_err(|_| StoreError::Storage("MAX_BUNDLE_BYTES overflows u64".to_string()))?;
    if total_len > max_bundle_u64 {
        let actual = match usize::try_from(total_len) {
            Ok(v) => v,
            Err(_) => usize::MAX,
        };
        return Err(StoreError::BlobTooLarge {
            actual,
            max: MAX_BUNDLE_BYTES,
        });
    }
    if chunk_count != verifier_chunk_count {
        return Err(StoreError::Storage(format!(
            "{E_BAO_LENGTH_MISMATCH}: stream chunk_count ({chunk_count}) != expected \
             ({verifier_chunk_count})"
        )));
    }
    let packets_len_u64 = u64::try_from(packet_count)
        .map_err(|_| StoreError::Storage("Bao packet count overflows u64".to_string()))?;
    if packets_len_u64 != chunk_count {
        return Err(StoreError::Storage(format!(
            "{E_BAO_LENGTH_MISMATCH}: packet count ({packet_count}) != chunk_count ({chunk_count})"
        )));
    }
    Ok(())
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
    let mut verifier = BaoStreamVerifier::new(root_hash, total_len).map_err(|e| {
        StoreError::Storage(format!(
            "Bao verifier init failed for {}: {e}",
            expected_digest.to_hex()
        ))
    })?;
    validate_bao_stream_bounds(
        total_len,
        chunk_count,
        packets.len(),
        verifier.chunk_count(),
    )?;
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

// ---------------------------------------------------------------------------
// Boundary #2: Production `noble-execd-rpc/v2` Unix-Socket Native RX Bridge
// ---------------------------------------------------------------------------

/// Expected RPC schema string spoken by `noble-execd` over its Unix domain socket.
pub const EXECD_RPC_SCHEMA: &str = "noble-execd-rpc/v2";
/// Honest backend identifier for `ExecdAdmitMode::ExecAdmitAndRun` (real `0o500` ELF execution).
pub const EXECD_BACKEND_NATIVE_EXEC: &str = "noble_execd_native_exec";
/// Honest backend identifier for `ExecdAdmitMode::LibraryAdmit` (daemon Gate-17 library admission).
pub const EXECD_BACKEND_LIBRARY_ADMIT: &str = "noble_execd_library_admit";
/// Maximum outbound `noble-execd-rpc/v2` request frame bytes (64 KiB).
pub const EXECD_MAX_REQUEST_FRAME_BYTES: u32 = 64 * 1024;
/// Maximum inbound `noble-execd-rpc/v2` response frame bytes (4 MiB).
pub const EXECD_MAX_RESPONSE_FRAME_BYTES: u32 = 4 * 1024 * 1024;
/// Maximum stdout bytes captured from a `0o500` cached payload executed via `ExecAdmitAndRun`.
pub const EXECD_MAX_EXEC_STDOUT_BYTES: usize = 64 * 1024;
/// Default socket & child execution timeout for [`ExecdUnixSocketNativeBridge`].
pub const EXECD_DEFAULT_TIMEOUT: Duration = Duration::from_secs(10);

const EXECD_MAX_EXEC_STDERR_BYTES: usize = 4 * 1024;
const EXECD_EXEC_POLL_INTERVAL_MS: u64 = 10;
const EXECD_LIBRARY_ADMIT_DIGEST_DOMAIN: &[u8] = b"noble-execd-library-admit/v1\0";

/// Closed admission mode selector for [`ExecdUnixSocketNativeBridge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecdAdmitMode {
    /// Query `noble-execd` `LibraryAdmit` RPC, verify returned `exec_text_blake3` and `0o500`
    /// cache path, and return a domain-separated library-admission digest.
    LibraryAdmit,
    /// Query `noble-execd` `ExecAdmit` RPC, verify returned `exec_text_blake3` and executable
    /// `0o500` cached payload path, execute it with bounded timeout/stdout, and hash stdout.
    ExecAdmitAndRun,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
enum ExecdRpcRequest {
    ExecAdmit { npkg_path: String },
    LibraryAdmit { npkg_path: String },
    Health,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdSymbolWireEntry {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
    vaddr: u64,
    slice_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdAdmitWirePayload {
    schema: String,
    #[serde(rename = "authenticated")]
    is_authenticated: bool,
    #[serde(rename = "execution_authorized")]
    is_execution_authorized: bool,
    #[serde(rename = "live_replayed")]
    is_live_replayed: bool,
    #[serde(rename = "independent_kernel_verified")]
    is_independent_kernel_verified: bool,
    #[serde(rename = "cache_hit")]
    is_cache_hit: bool,
    #[serde(rename = "fsverity_enabled")]
    is_fsverity_enabled: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: String,
    payload_cache_path: String,
    executable_entry_vaddr: Option<u64>,
    symtab_json: String,
    symbols: Vec<ExecdSymbolWireEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdCacheStatusPayload {
    schema: String,
    cache_dir: String,
    cached_entries: u64,
    verifications_total: u64,
    cache_hits: u64,
    cache_misses: u64,
    denials_total: u64,
    exec_admissions_total: u64,
    library_admissions_total: u64,
    fsverity_mode: String,
    cache_verify_mode: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdHealthPayload {
    schema: String,
    status: String,
    pubkey_blake3: String,
    #[serde(rename = "require_replayed")]
    is_require_replayed: bool,
    fsverity_mode: String,
    cache_verify_mode: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdDeniedPayload {
    schema: String,
    error_code: String,
    message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ExecdRpcResponse {
    Admitted(ExecdAdmitWirePayload),
    CacheStatus(ExecdCacheStatusPayload),
    Health(ExecdHealthPayload),
    Denied(ExecdDeniedPayload),
}

struct TempFileGuard {
    path: PathBuf,
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn validate_execd_dir_mode(dir: &Path, label: &str) -> Result<(), CoreError> {
    let meta = fs::symlink_metadata(dir).map_err(|e| {
        CoreError::Transport(format!("stat noble-execd {label} `{}`: {e}", dir.display()))
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(CoreError::Transport(format!(
            "noble-execd {label} `{}` must be a non-symlink directory",
            dir.display()
        )));
    }
    #[cfg(unix)]
    if (meta.permissions().mode() & 0o022) != 0 {
        return Err(CoreError::Transport(format!(
            "noble-execd {label} `{}` must not be group- or world-writable",
            dir.display()
        )));
    }
    Ok(())
}

fn validate_execd_cache_root(cache_root: &Path) -> Result<PathBuf, CoreError> {
    if cache_root.as_os_str().is_empty() {
        return Err(CoreError::Transport(
            "noble-execd cache_root path must be non-empty".to_string(),
        ));
    }
    let resolved = resolve_out_dir_path(cache_root)?;
    reject_symlink_in_path(&resolved, false)?;
    validate_execd_dir_mode(&resolved, "cache_root")?;
    let canon = fs::canonicalize(&resolved).map_err(|e| {
        CoreError::Transport(format!(
            "canonicalize noble-execd cache_root `{}`: {e}",
            resolved.display()
        ))
    })?;
    reject_symlink_in_path(&canon, false)?;
    validate_execd_dir_mode(&canon, "cache_root")?;
    Ok(canon)
}

fn validate_execd_socket_path(
    socket_path: &Path,
    require_existing_socket: bool,
) -> Result<PathBuf, CoreError> {
    if socket_path.as_os_str().is_empty() {
        return Err(CoreError::Transport(
            "noble-execd socket path must be non-empty".to_string(),
        ));
    }
    let resolved = resolve_out_dir_path(socket_path)?;
    reject_symlink_in_path(&resolved, !require_existing_socket)?;
    let parent = resolved.parent().ok_or_else(|| {
        CoreError::Transport(format!(
            "noble-execd socket `{}` has no parent directory",
            resolved.display()
        ))
    })?;
    validate_execd_dir_mode(parent, "socket parent directory")?;
    if require_existing_socket {
        let meta = fs::symlink_metadata(&resolved).map_err(|e| {
            CoreError::Transport(format!(
                "stat noble-execd socket `{}`: {e}",
                resolved.display()
            ))
        })?;
        if meta.file_type().is_symlink() {
            return Err(CoreError::Transport(format!(
                "noble-execd socket `{}` is a symlink (rejected fail-closed)",
                resolved.display()
            )));
        }
        #[cfg(unix)]
        if !meta.file_type().is_socket() {
            return Err(CoreError::Transport(format!(
                "noble-execd path `{}` is not a Unix domain socket",
                resolved.display()
            )));
        }
        #[cfg(unix)]
        if (meta.permissions().mode() & 0o022) != 0 {
            return Err(CoreError::Transport(format!(
                "noble-execd socket `{}` must not be group- or world-writable",
                resolved.display()
            )));
        }
    }
    Ok(resolved)
}

fn encode_execd_frame(req: &ExecdRpcRequest) -> Result<Vec<u8>, CoreError> {
    let body = serde_json::to_vec(req)
        .map_err(|e| CoreError::Transport(format!("encode noble-execd RPC request: {e}")))?;
    let len_u32 = u32::try_from(body.len()).map_err(|_| {
        CoreError::Transport("noble-execd RPC request length exceeds u32".to_string())
    })?;
    if len_u32 == 0 || len_u32 > EXECD_MAX_REQUEST_FRAME_BYTES {
        return Err(CoreError::Transport(format!(
            "noble-execd RPC request length {len_u32} out of bounds \
             [1..={EXECD_MAX_REQUEST_FRAME_BYTES}]"
        )));
    }
    let total = body
        .len()
        .checked_add(4)
        .ok_or_else(|| CoreError::Transport("noble-execd frame length overflow".to_string()))?;
    let mut framed = Vec::with_capacity(total);
    framed.extend_from_slice(&len_u32.to_be_bytes());
    framed.extend_from_slice(&body);
    Ok(framed)
}

#[cfg(unix)]
fn remaining_execd_deadline(deadline: Instant, op: &str) -> Result<Duration, CoreError> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|d| !d.is_zero())
        .ok_or_else(|| CoreError::Transport(format!("noble-execd RPC timed out during {op}")))
}

#[cfg(unix)]
fn read_execd_exact_chunked_deadline(
    stream: &mut UnixStream,
    expected_len: usize,
    deadline: Instant,
    op: &str,
) -> Result<Vec<u8>, CoreError> {
    let mut out = Vec::with_capacity(expected_len.min(READ_CHUNK_BYTES));
    let mut chunk = [0u8; READ_CHUNK_BYTES];
    let mut remaining = expected_len;
    while remaining > 0 {
        let rem_timeout = remaining_execd_deadline(deadline, op)?;
        stream
            .set_read_timeout(Some(rem_timeout))
            .map_err(|e| CoreError::Transport(format!("set noble-execd read timeout: {e}")))?;
        let to_read = remaining.min(READ_CHUNK_BYTES);
        match stream.read(&mut chunk[..to_read]) {
            Ok(0) => {
                return Err(CoreError::Transport(format!(
                    "noble-execd socket closed after {} of {expected_len} bytes ({op})",
                    out.len()
                )));
            }
            Ok(n) => {
                out.extend_from_slice(&chunk[..n]);
                remaining = remaining.saturating_sub(n);
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(CoreError::Transport(format!("read noble-execd {op}: {e}")));
            }
        }
    }
    Ok(out)
}

#[cfg(unix)]
fn send_execd_rpc_request(
    socket_path: &Path,
    timeout: Duration,
    req: &ExecdRpcRequest,
) -> Result<ExecdRpcResponse, CoreError> {
    let resolved = validate_execd_socket_path(socket_path, true)?;
    let framed = encode_execd_frame(req)?;
    let deadline = Instant::now() + timeout;
    let mut stream = UnixStream::connect(&resolved).map_err(|e| {
        CoreError::Transport(format!(
            "connect noble-execd Unix socket `{}`: {e}",
            resolved.display()
        ))
    })?;
    let write_rem = remaining_execd_deadline(deadline, "request write")?;
    stream
        .set_write_timeout(Some(write_rem))
        .map_err(|e| CoreError::Transport(format!("set noble-execd write timeout: {e}")))?;
    stream
        .write_all(&framed)
        .and_then(|()| stream.flush())
        .map_err(|e| CoreError::Transport(format!("write noble-execd RPC request: {e}")))?;

    let len_bytes = read_execd_exact_chunked_deadline(&mut stream, 4, deadline, "response length")?;
    let resp_len_u32 = u32::from_be_bytes([len_bytes[0], len_bytes[1], len_bytes[2], len_bytes[3]]);
    if resp_len_u32 == 0 || resp_len_u32 > EXECD_MAX_RESPONSE_FRAME_BYTES {
        return Err(CoreError::Transport(format!(
            "noble-execd response length {resp_len_u32} out of bounds \
             [1..={EXECD_MAX_RESPONSE_FRAME_BYTES}]"
        )));
    }
    let resp_len = usize::try_from(resp_len_u32).map_err(|_| {
        CoreError::Transport("noble-execd response length exceeds usize".to_string())
    })?;
    let resp_body =
        read_execd_exact_chunked_deadline(&mut stream, resp_len, deadline, "response body")?;
    reject_duplicate_json_keys(&resp_body)?;
    serde_json::from_slice(&resp_body)
        .map_err(|e| CoreError::Transport(format!("parse noble-execd response JSON: {e}")))
}

#[cfg(not(unix))]
fn send_execd_rpc_request(
    _socket_path: &Path,
    _timeout: Duration,
    _req: &ExecdRpcRequest,
) -> Result<ExecdRpcResponse, CoreError> {
    Err(CoreError::Transport(
        "noble-execd Unix domain socket RPC is only supported on Unix hosts".to_string(),
    ))
}

fn read_bounded_child_stdout<R: std::io::Read>(
    mut reader: R,
    max_bytes: usize,
) -> Result<Vec<u8>, String> {
    let cap_plus_one = max_bytes.saturating_add(1);
    let mut out = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let room = cap_plus_one.saturating_sub(out.len());
                if room > 0 {
                    out.extend_from_slice(&buf[..n.min(room)]);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read cached payload stdout: {e}")),
        }
    }
    Ok(out)
}

fn drain_child_stderr<R: std::io::Read>(
    mut reader: R,
    capture_limit: usize,
) -> Result<Vec<u8>, String> {
    let mut captured = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let room = capture_limit.saturating_sub(captured.len());
                if room > 0 {
                    captured.extend_from_slice(&buf[..n.min(room)]);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read cached payload stderr: {e}")),
        }
    }
    Ok(captured)
}

fn abort_execd_child_detached(
    child: &mut std::process::Child,
    out_h: std::thread::JoinHandle<Result<Vec<u8>, String>>,
    err_h: std::thread::JoinHandle<Result<Vec<u8>, String>>,
) {
    let _ = child.kill();
    let _ = child.wait();
    // Detach reader threads intentionally so a grandchild inheriting stdout/stderr
    // cannot hang this worker thread indefinitely.
    drop(out_h);
    drop(err_h);
}

fn read_fd_blake3_bounded(file: &mut fs::File, resolved: &Path) -> Result<[u8; 32], CoreError> {
    let mut hasher = blake3::Hasher::new();
    let mut total = 0usize;
    let mut buf = [0u8; READ_CHUNK_BYTES];
    loop {
        match file.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                total = total.checked_add(n).ok_or_else(|| {
                    CoreError::Transport(format!(
                        "{E_COMPUTE_REMOTE_TAMPER}: cached payload `{}` length overflow",
                        resolved.display()
                    ))
                })?;
                if total > MAX_BUNDLE_BYTES {
                    return Err(CoreError::Transport(format!(
                        "{E_COMPUTE_REMOTE_TAMPER}: cached payload `{}` exceeds {MAX_BUNDLE_BYTES} bytes",
                        resolved.display()
                    )));
                }
                hasher.update(&buf[..n]);
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "read noble-execd cached payload `{}`: {e}",
                    resolved.display()
                )));
            }
        }
    }
    Ok(*hasher.finalize().as_bytes())
}

fn check_cached_payload_fd_metadata(
    meta: &fs::Metadata,
    resolved: &Path,
    mode: ExecdAdmitMode,
) -> Result<(), CoreError> {
    if !meta.is_file() {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{}` is not a regular file",
            resolved.display()
        )));
    }
    let max_bundle_u64 = u64::try_from(MAX_BUNDLE_BYTES)
        .map_err(|_| CoreError::Transport("MAX_BUNDLE_BYTES overflows u64".to_string()))?;
    if meta.len() > max_bundle_u64 {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{}` exceeds \
             {MAX_BUNDLE_BYTES} bytes",
            resolved.display()
        )));
    }
    #[cfg(unix)]
    {
        let perm = meta.permissions().mode();
        if (perm & 0o6222) != 0 {
            return Err(CoreError::Transport(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{}` has unsafe \
                 writable/SUID/SGID mode 0o{perm:o}",
                resolved.display()
            )));
        }
        if matches!(mode, ExecdAdmitMode::ExecAdmitAndRun) && (perm & 0o111) == 0 {
            return Err(CoreError::Transport(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{}` is not executable",
                resolved.display()
            )));
        }
    }
    Ok(())
}

fn verify_cached_path_confinement(
    raw_path: &str,
    cache_root: &Path,
    expected_artifact_blake3: &Blake3Hex32,
) -> Result<PathBuf, CoreError> {
    let raw = Path::new(raw_path);
    if !raw.is_absolute() {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` must be absolute"
        )));
    }
    reject_symlink_in_path(raw, false).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` rejected: {e}"
        ))
    })?;
    let resolved = resolve_out_dir_path(raw).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` invalid: {e}"
        ))
    })?;
    reject_symlink_in_path(&resolved, false).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` rejected: {e}"
        ))
    })?;
    validate_execd_dir_mode(cache_root, "cache_root")?;

    let parent = resolved.parent().ok_or_else(|| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` has no parent"
        ))
    })?;
    let canon_parent = fs::canonicalize(parent).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: canonicalize payload_cache_path parent `{}`: {e}",
            parent.display()
        ))
    })?;
    if canon_parent != cache_root {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` escapes \
             confined cache_root `{}`",
            cache_root.display()
        )));
    }
    let expected_name = format!("{}.elf", expected_artifact_blake3.to_hex());
    let actual_name = resolved
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| {
            CoreError::Transport(format!(
                "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path `{raw_path}` has \
             non-UTF-8 filename"
            ))
        })?;
    if actual_name != expected_name {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd payload_cache_path filename `{actual_name}` \
             != expected `{expected_name}`"
        )));
    }
    Ok(resolved)
}

fn validate_cached_executable_path(
    raw_path: &str,
    cache_root: &Path,
    expected_artifact_blake3: &Blake3Hex32,
    mode: ExecdAdmitMode,
) -> Result<PathBuf, CoreError> {
    let resolved = verify_cached_path_confinement(raw_path, cache_root, expected_artifact_blake3)?;
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(crate::fs_slot::o_nofollow_flag() | O_NONBLOCK_FLAG);
    let mut file = opts.open(&resolved).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: open noble-execd cached payload `{}` with O_NOFOLLOW: {e}",
            resolved.display()
        ))
    })?;
    let meta = file.metadata().map_err(|e| {
        CoreError::Transport(format!(
            "fstat noble-execd cached payload `{}`: {e}",
            resolved.display()
        ))
    })?;
    check_cached_payload_fd_metadata(&meta, &resolved, mode)?;

    let actual_b3 = read_fd_blake3_bounded(&mut file, &resolved)?;
    if !ct_root_eq(&actual_b3, expected_artifact_blake3.as_bytes()) {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd cached payload `{}` BLAKE3 mismatch",
            resolved.display()
        )));
    }
    Ok(resolved)
}

fn wait_execd_child_bounded(
    child: &mut std::process::Child,
    out_h: std::thread::JoinHandle<Result<Vec<u8>, String>>,
    err_h: std::thread::JoinHandle<Result<Vec<u8>, String>>,
    timeout: Duration,
) -> Result<(std::process::ExitStatus, Vec<u8>), CoreError> {
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    abort_execd_child_detached(child, out_h, err_h);
                    return Err(CoreError::Transport(format!(
                        "noble-execd cached payload timed out after {}ms",
                        timeout.as_millis()
                    )));
                }
                std::thread::sleep(Duration::from_millis(EXECD_EXEC_POLL_INTERVAL_MS));
            }
            Err(e) => {
                abort_execd_child_detached(child, out_h, err_h);
                return Err(CoreError::Transport(format!(
                    "wait on noble-execd cached payload failed: {e}"
                )));
            }
        }
    };
    while !(out_h.is_finished() && err_h.is_finished()) {
        if Instant::now() >= deadline {
            drop(out_h);
            drop(err_h);
            return Err(CoreError::Transport(format!(
                "noble-execd cached payload pipe drain timed out after {}ms (inherited pipe fd)",
                timeout.as_millis()
            )));
        }
        std::thread::sleep(Duration::from_millis(EXECD_EXEC_POLL_INTERVAL_MS));
    }
    let stdout = out_h
        .join()
        .map_err(|_| CoreError::Transport("stdout reader thread panicked".to_string()))?
        .map_err(CoreError::Transport)?;
    let _stderr = err_h
        .join()
        .map_err(|_| CoreError::Transport("stderr reader thread panicked".to_string()))?
        .map_err(CoreError::Transport)?;
    Ok((status, stdout))
}

fn run_cached_payload_bounded(cache_path: &Path, timeout: Duration) -> Result<Vec<u8>, CoreError> {
    let mut cmd = Command::new(cache_path);
    cmd.env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        CoreError::Transport(format!(
            "spawn noble-execd cached payload `{}`: {e}",
            cache_path.display()
        ))
    })?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| {
        CoreError::Transport("missing piped stdout on cached payload".to_string())
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| {
        CoreError::Transport("missing piped stderr on cached payload".to_string())
    })?;
    let out_h = match std::thread::Builder::new()
        .name("execd-stdout".to_string())
        .spawn(move || read_bounded_child_stdout(stdout_pipe, EXECD_MAX_EXEC_STDOUT_BYTES))
    {
        Ok(h) => h,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(CoreError::Transport(format!(
                "spawn stdout reader thread failed: {e}"
            )));
        }
    };
    let err_h = match std::thread::Builder::new()
        .name("execd-stderr".to_string())
        .spawn(move || drain_child_stderr(stderr_pipe, EXECD_MAX_EXEC_STDERR_BYTES))
    {
        Ok(h) => h,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            drop(out_h);
            return Err(CoreError::Transport(format!(
                "spawn stderr reader thread failed: {e}"
            )));
        }
    };
    let (status, stdout) = wait_execd_child_bounded(&mut child, out_h, err_h, timeout)?;
    if stdout.len() > EXECD_MAX_EXEC_STDOUT_BYTES {
        return Err(CoreError::Transport(format!(
            "noble-execd cached payload stdout exceeded {EXECD_MAX_EXEC_STDOUT_BYTES} bytes"
        )));
    }
    if !status.success() {
        return Err(CoreError::Transport(format!(
            "noble-execd cached payload exited with non-zero status {status}"
        )));
    }
    Ok(stdout)
}

fn verify_execd_digest_parity(
    field_name: &str,
    raw_hex: &str,
    expected: &[u8; 32],
) -> Result<Blake3Hex32, CoreError> {
    let parsed = Blake3Hex32::parse_hex(raw_hex).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd invalid {field_name}: {e}"
        ))
    })?;
    if !ct_root_eq(parsed.as_bytes(), expected) {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd {field_name} `{}` disagrees with admitted .npkg",
            parsed.to_hex()
        )));
    }
    Ok(parsed)
}

fn verify_execd_admit_payload(
    payload: &ExecdAdmitWirePayload,
    npkg_bytes: &[u8],
    expected_exec_text_blake3: &[u8; 32],
    mode: ExecdAdmitMode,
) -> Result<(Blake3Hex32, Blake3Hex32, Blake3Hex32), CoreError> {
    if payload.schema != EXECD_RPC_SCHEMA {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd schema `{}` != `{EXECD_RPC_SCHEMA}`",
            payload.schema
        )));
    }
    if !payload.is_authenticated || !payload.is_execution_authorized {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd response not authenticated/authorized"
        )));
    }
    if payload.payload_cache_path.is_empty() {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd returned empty payload_cache_path"
        )));
    }
    if matches!(mode, ExecdAdmitMode::ExecAdmitAndRun) && payload.executable_entry_vaddr.is_none() {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd ExecAdmit response missing \
             executable_entry_vaddr"
        )));
    }
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: admitted .npkg v3 failed structural cross-check: {e}"
        ))
    })?;
    let expected_npkg_b3 = *blake3::hash(npkg_bytes).as_bytes();
    let _ = verify_execd_digest_parity("npkg_blake3", &payload.npkg_blake3, &expected_npkg_b3)?;
    let _ = verify_execd_digest_parity("spec_id", &payload.spec_id, view.spec_id())?;
    let _ = verify_execd_digest_parity("contract_id", &payload.contract_id, view.contract_id())?;
    let _ = verify_execd_digest_parity("abi_id", &payload.abi_id, view.abi_id())?;
    let artifact_digest = verify_execd_digest_parity(
        "artifact_blake3",
        &payload.artifact_blake3,
        view.artifact_blake3(),
    )?;
    let observed_exec = verify_execd_digest_parity(
        "exec_text_blake3",
        &payload.exec_text_blake3,
        expected_exec_text_blake3,
    )?;
    if !ct_root_eq(observed_exec.as_bytes(), view.exec_text_blake3()) {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd exec_text_blake3 disagrees with .npkg view"
        )));
    }
    let header_digest = verify_execd_digest_parity(
        "header_blake3",
        &payload.header_blake3,
        view.header_blake3(),
    )?;
    if payload.exec_text_off != view.exec_text_off()
        || payload.exec_text_len != view.exec_text_len()
    {
        return Err(CoreError::Transport(format!(
            "{E_COMPUTE_REMOTE_TAMPER}: noble-execd exec_text bounds ({}, {}) disagree with .npkg view ({}, {})",
            payload.exec_text_off,
            payload.exec_text_len,
            view.exec_text_off(),
            view.exec_text_len()
        )));
    }
    Ok((header_digest, observed_exec, artifact_digest))
}

fn compute_library_admit_digest(
    header_digest: &Blake3Hex32,
    exec_text_digest: &Blake3Hex32,
    step_delta: u64,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(EXECD_LIBRARY_ADMIT_DIGEST_DOMAIN);
    hasher.update(header_digest.as_bytes());
    hasher.update(exec_text_digest.as_bytes());
    hasher.update(&step_delta.to_le_bytes());
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes()).to_hex()
}

/// Production [`RemoteNativeExecBridge`] speaking exact `noble-execd-rpc/v2` framing over a local
/// Unix domain socket.
///
/// Confines `payload_cache_path` strictly to `<cache_root>/<artifact_blake3>.elf`, verifies
/// single-FD `O_NOFOLLOW | O_NONBLOCK` permissions and BLAKE3 content parity, cross-checks all
/// `.npkg` v3 identity digests against `verify_npkg_v3_structural_bytes`, and honestly reports
/// `is_native_os_rx() == true` only for `ExecAdmitAndRun` (`LibraryAdmit => false`).
#[derive(Clone, Debug)]
pub struct ExecdUnixSocketNativeBridge {
    socket_path: PathBuf,
    cache_root: PathBuf,
    staging_dir: PathBuf,
    mode: ExecdAdmitMode,
    timeout: Duration,
}

impl ExecdUnixSocketNativeBridge {
    /// Construct a hardened `noble-execd-rpc/v2` Unix-socket bridge after verifying zero ancestor
    /// symlinks and hardened permissions on `socket_path`, canonicalizing & validating
    /// `cache_root`, and initializing a `0o700` hardened `staging_dir`.
    pub fn new(
        socket_path: PathBuf,
        cache_root: PathBuf,
        staging_dir: PathBuf,
        mode: ExecdAdmitMode,
    ) -> Result<Self, CoreError> {
        let verified_socket = validate_execd_socket_path(&socket_path, false)?;
        let verified_cache_root = validate_execd_cache_root(&cache_root)?;
        let verified_staging = ensure_hardened_dir(&staging_dir)?;
        #[cfg(unix)]
        fs::set_permissions(&verified_staging, fs::Permissions::from_mode(0o700)).map_err(|e| {
            CoreError::Transport(format!(
                "chmod 0700 staging dir `{}`: {e}",
                verified_staging.display()
            ))
        })?;
        Ok(Self {
            socket_path: verified_socket,
            cache_root: verified_cache_root,
            staging_dir: verified_staging,
            mode,
            timeout: EXECD_DEFAULT_TIMEOUT,
        })
    }

    /// Override the socket and child-process execution timeout.
    #[must_use]
    pub const fn with_timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }

    #[must_use]
    pub fn socket_path(&self) -> &Path {
        self.socket_path.as_path()
    }

    #[must_use]
    pub fn cache_root(&self) -> &Path {
        self.cache_root.as_path()
    }

    #[must_use]
    pub fn staging_dir(&self) -> &Path {
        self.staging_dir.as_path()
    }

    #[must_use]
    pub const fn mode(&self) -> ExecdAdmitMode {
        self.mode
    }
}

impl RemoteNativeExecBridge for ExecdUnixSocketNativeBridge {
    fn wx_backend_id(&self) -> &'static str {
        match self.mode {
            ExecdAdmitMode::ExecAdmitAndRun => EXECD_BACKEND_NATIVE_EXEC,
            ExecdAdmitMode::LibraryAdmit => EXECD_BACKEND_LIBRARY_ADMIT,
        }
    }

    fn is_native_os_rx(&self) -> bool {
        match self.mode {
            ExecdAdmitMode::ExecAdmitAndRun => true,
            ExecdAdmitMode::LibraryAdmit => false,
        }
    }

    fn execute_admitted_npkg(
        &self,
        npkg_bytes: &[u8],
        expected_exec_text_blake3: &[u8; 32],
        step_delta: u64,
    ) -> Result<RemoteNativeExecOutcome, CoreError> {
        verify_existing_dir_no_symlinks(&self.staging_dir)?;
        let seq = next_atomic_write_seq();
        let staged_path = self
            .staging_dir
            .join(format!("execd-staged-{}-{seq}.npkg", std::process::id()));
        write_new_nofollow_temp_mode(&staged_path, npkg_bytes, Some(0o600))
            .map_err(CoreError::Transport)?;
        let _temp_guard = TempFileGuard {
            path: staged_path.clone(),
        };
        let npkg_path = staged_path
            .to_str()
            .ok_or_else(|| {
                CoreError::Transport("staged .npkg path is not valid UTF-8".to_string())
            })?
            .to_string();
        let req = match self.mode {
            ExecdAdmitMode::LibraryAdmit => ExecdRpcRequest::LibraryAdmit { npkg_path },
            ExecdAdmitMode::ExecAdmitAndRun => ExecdRpcRequest::ExecAdmit { npkg_path },
        };
        let resp = send_execd_rpc_request(&self.socket_path, self.timeout, &req)?;
        let payload = match resp {
            ExecdRpcResponse::Admitted(p) => p,
            ExecdRpcResponse::Denied(d) => {
                return Err(CoreError::Transport(format!(
                    "noble-execd denied admission ({}): {}",
                    d.error_code, d.message
                )));
            }
            ExecdRpcResponse::CacheStatus(_) | ExecdRpcResponse::Health(_) => {
                return Err(CoreError::Transport(format!(
                    "{E_COMPUTE_REMOTE_TAMPER}: unexpected noble-execd RPC response variant"
                )));
            }
        };
        let (header_digest, observed_exec, artifact_digest) =
            verify_execd_admit_payload(&payload, npkg_bytes, expected_exec_text_blake3, self.mode)?;
        let cache_path = validate_cached_executable_path(
            &payload.payload_cache_path,
            &self.cache_root,
            &artifact_digest,
            self.mode,
        )?;
        let execution_digest_hex = match self.mode {
            ExecdAdmitMode::LibraryAdmit => {
                compute_library_admit_digest(&header_digest, &observed_exec, step_delta)
            }
            ExecdAdmitMode::ExecAdmitAndRun => {
                let stdout = run_cached_payload_bounded(&cache_path, self.timeout)?;
                Blake3Hex32::of_bytes(&stdout).to_hex()
            }
        };
        Ok(RemoteNativeExecOutcome {
            observed_exec_text_blake3: *expected_exec_text_blake3,
            execution_digest_hex,
            steps_executed: step_delta,
        })
    }
}

/// Query a live `noble-execd` daemon's `Health` RPC over `socket_path` (`noble-execd-rpc/v2`),
/// verifying zero ancestor symlinks, hardened socket permissions, schema parity, `status == "ok"`,
/// and duplicate-key rejection.
pub fn query_execd_health(socket_path: &Path) -> Result<serde_json::Value, CoreError> {
    let resp =
        send_execd_rpc_request(socket_path, EXECD_DEFAULT_TIMEOUT, &ExecdRpcRequest::Health)?;
    match resp {
        ExecdRpcResponse::Health(health) => {
            if health.schema != EXECD_RPC_SCHEMA {
                return Err(CoreError::Transport(format!(
                    "noble-execd health schema `{}` != `{EXECD_RPC_SCHEMA}`",
                    health.schema
                )));
            }
            if health.status != "ok" {
                return Err(CoreError::Transport(format!(
                    "noble-execd health status `{}` != `ok`",
                    health.status
                )));
            }
            serde_json::to_value(&health)
                .map_err(|e| CoreError::Transport(format!("serialize noble-execd health: {e}")))
        }
        ExecdRpcResponse::Denied(d) => Err(CoreError::Transport(format!(
            "noble-execd health denied ({}): {}",
            d.error_code, d.message
        ))),
        ExecdRpcResponse::Admitted(_) | ExecdRpcResponse::CacheStatus(_) => Err(
            CoreError::Transport("unexpected noble-execd response to Health RPC".to_string()),
        ),
    }
}

const HEALTH_NPKG_V3_MAGIC_PREFIX: [u8; 8] = *b"NPKG\x03\x00\x00\x00";
const MAX_HEALTH_BLOB_SCAN_ENTRIES: usize = 65_536;
static HEALTH_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub(crate) fn monotonic_now() -> Instant {
    Instant::now()
}

fn is_npkg_v3_file(path: &Path) -> bool {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(crate::fs_slot::o_nofollow_flag() | O_NONBLOCK_FLAG);
    let Ok(mut f) = opts.open(path) else {
        return false;
    };
    let Ok(meta) = f.metadata() else {
        return false;
    };
    if !meta.file_type().is_file() {
        return false;
    }
    let mut magic = [0u8; 8];
    f.read_exact(&mut magic).is_ok() && magic == HEALTH_NPKG_V3_MAGIC_PREFIX
}

fn count_store_npkg_v3_blobs(store_dir: &Path) -> u64 {
    let blobs_root = store_dir.join("blobs");
    let Ok(root_meta) = fs::symlink_metadata(&blobs_root) else {
        return 0;
    };
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return 0;
    }
    let Ok(shards) = fs::read_dir(&blobs_root) else {
        return 0;
    };
    let mut scanned = 0usize;
    let mut count = 0u64;
    for shard_entry in shards.flatten() {
        if scanned >= MAX_HEALTH_BLOB_SCAN_ENTRIES {
            break;
        }
        let shard_path = shard_entry.path();
        let Ok(meta) = fs::symlink_metadata(&shard_path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.file_type().is_file() {
            scanned = scanned.saturating_add(1);
            count = count.saturating_add(u64::from(is_npkg_v3_file(&shard_path)));
            continue;
        }
        if !meta.file_type().is_dir() {
            continue;
        }
        let Ok(files) = fs::read_dir(&shard_path) else {
            continue;
        };
        for file_entry in files.flatten() {
            if scanned >= MAX_HEALTH_BLOB_SCAN_ENTRIES {
                break;
            }
            let file_path = file_entry.path();
            let Ok(fmeta) = fs::symlink_metadata(&file_path) else {
                continue;
            };
            if fmeta.file_type().is_symlink() || !fmeta.file_type().is_file() {
                continue;
            }
            scanned = scanned.saturating_add(1);
            count = count.saturating_add(u64::from(is_npkg_v3_file(&file_path)));
        }
    }
    count
}

fn resolve_health_snapshot_target(path: &Path) -> Result<(PathBuf, String, PathBuf), CoreError> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .ok_or_else(|| {
            CoreError::Transport(format!(
                "health snapshot path `{}` must have a parent directory",
                path.display()
            ))
        })?;
    let file_name = path.file_name().and_then(|s| s.to_str()).ok_or_else(|| {
        CoreError::Transport(format!(
            "health snapshot path `{}` must have a valid UTF-8 filename",
            path.display()
        ))
    })?;
    if file_name.is_empty() || file_name == "." || file_name == ".." {
        return Err(CoreError::Transport(format!(
            "invalid health snapshot filename `{file_name}`"
        )));
    }
    let resolved_parent = resolve_out_dir_path(parent)?;
    reject_symlink_in_path(&resolved_parent, true)?;
    let target = resolved_parent.join(file_name);
    if target.exists() || fs::symlink_metadata(&target).is_ok() {
        reject_symlink_in_path(&target, false)?;
    }
    Ok((resolved_parent, file_name.to_string(), target))
}

fn write_atomic_json_file(
    resolved_parent: &Path,
    file_name: &str,
    target: &Path,
    payload: &[u8],
) -> Result<(), CoreError> {
    let seq = HEALTH_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = resolved_parent.join(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
    let write_res = (|| -> Result<(), CoreError> {
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.mode(0o600)
            .custom_flags(crate::fs_slot::o_nofollow_flag());
        let mut file = opts.open(&tmp_path).map_err(|e| {
            CoreError::Transport(format!(
                "create temp health file `{}`: {e}",
                tmp_path.display()
            ))
        })?;
        file.write_all(payload).map_err(|e| {
            CoreError::Transport(format!(
                "write temp health file `{}`: {e}",
                tmp_path.display()
            ))
        })?;
        file.write_all(b"\n").map_err(|e| {
            CoreError::Transport(format!("write newline to `{}`: {e}", tmp_path.display()))
        })?;
        file.sync_all().map_err(|e| {
            CoreError::Transport(format!(
                "fsync temp health file `{}`: {e}",
                tmp_path.display()
            ))
        })?;
        drop(file);
        fs::rename(&tmp_path, target).map_err(|e| {
            CoreError::Transport(format!(
                "atomic rename `{}` -> `{}`: {e}",
                tmp_path.display(),
                target.display()
            ))
        })?;
        Ok(())
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
        return write_res;
    }
    fsync_parent_dir(resolved_parent)
}

async fn refresh_health_snapshot_blocking(
    server: &crate::ucm_multiplex::IrohUcmMultiplexServer,
    path: &Path,
) {
    let srv = server.clone();
    let target = path.to_path_buf();
    let res = tokio::task::spawn_blocking(move || srv.write_health_snapshot_atomic(&target)).await;
    match res {
        Ok(Ok(_)) => {}
        Ok(Err(err)) => {
            eprintln!(
                "noble-iroh-store: health snapshot refresh failed for `{}`: {err}",
                path.display()
            );
        }
        Err(join_err) => {
            eprintln!(
                "noble-iroh-store: health snapshot refresh task panicked/cancelled for `{}`: {join_err}",
                path.display()
            );
        }
    }
}

impl crate::ucm_multiplex::IrohUcmMultiplexServer {
    /// Return a complete production `/health` status JSON snapshot covering all 3 active ALPNs,
    /// store `.npkg` v3 blob count, cache hits/misses, peer allowlist count, uptime, and version.
    #[must_use]
    pub fn daemon_health_snapshot(&self) -> crate::ucm_multiplex::UcmDaemonHealthSnapshot {
        let uptime = self.started_at().elapsed();
        let snapshot_unix_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0u64, |d| d.as_secs());
        let npkg_v3_blob_count = count_store_npkg_v3_blobs(self.store_dir());
        self.daemon_health_snapshot_at(npkg_v3_blob_count, uptime, snapshot_unix_secs)
    }

    /// Atomically persist [`crate::ucm_multiplex::UcmDaemonHealthSnapshot`] JSON to `path` via
    /// sibling temp-file + `fsync` + `rename` + parent-dir `fsync` (rejecting symlinks fail-closed).
    pub fn write_health_snapshot_atomic(
        &self,
        path: &Path,
    ) -> Result<crate::ucm_multiplex::UcmDaemonHealthSnapshot, CoreError> {
        let (resolved_parent, file_name, target) = resolve_health_snapshot_target(path)?;
        let snap = self.daemon_health_snapshot();
        let payload = serde_json::to_vec_pretty(&snap)
            .map_err(|e| CoreError::Transport(format!("serialize health snapshot json: {e}")))?;
        write_atomic_json_file(&resolved_parent, &file_name, &target, &payload)?;
        Ok(snap)
    }

    /// Spawn a background periodic atomic `/health` snapshot refresher until `stop_rx` signals true.
    /// Runs all blocking filesystem scans and `fsync` I/O on Tokio's blocking pool and logs errors.
    pub fn spawn_health_snapshot_loop(
        &self,
        path: PathBuf,
        interval: Duration,
        mut stop_rx: watch::Receiver<bool>,
    ) -> JoinHandle<()> {
        let server = self.clone();
        tokio::spawn(async move {
            let mut ticker = tokio::time::interval(interval);
            ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
            let _ = ticker.tick().await;
            loop {
                tokio::select! {
                    changed = stop_rx.changed() => {
                        match changed {
                            Ok(()) if *stop_rx.borrow() => break,
                            Ok(()) => {}
                            Err(_) => break,
                        }
                    }
                    _ = ticker.tick() => {
                        refresh_health_snapshot_blocking(&server, &path).await;
                    }
                }
            }
            refresh_health_snapshot_blocking(&server, &path).await;
        })
    }
}
