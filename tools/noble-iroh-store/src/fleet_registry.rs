#![forbid(unsafe_code)]
//! Native `/etc/kiln/iroh-fleet.json` Fleet Registry & Peer Resolver (strictly outside Noble TCB).
//!
//! Reads the fleet registry via `O_NOFOLLOW` bounded regular-file I/O (`MAX_FLEET_JSON_BYTES`)
//! with duplicate-key rejection (`reject_duplicate_json_keys`) and resolves peers by hostname
//! (`--peer-host`) or bare `EndpointId` (`--peer`) with optional pinned private relay URL.

use core::net::{Ipv4Addr, SocketAddr};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use iroh::{EndpointAddr, EndpointId, TransportAddr};
use noble_store_core::core::reject_duplicate_json_keys;
use noble_store_core::fs_slot::{
    read_regular_file_nofollow_if_present, read_regular_file_nofollow_or_immutable_system_etc,
    reject_symlink_in_path, resolve_out_dir_path, ReadRegularFileError,
};
use serde::Deserialize;

use crate::iroh_transport::{
    parse_bind_profile_flags, parse_bind_profile_flags_with_relay, parse_pinned_relay_url,
    validate_peer_addr_for_profile, PinnedRelayUrl, SecretKeyPresence, TransportBindProfile,
};

/// Default system path for the Kiln/OnixOS Iroh fleet registry JSON.
pub const DEFAULT_FLEET_JSON_PATH: &str = "/etc/kiln/iroh-fleet.json";

/// Default UDP port for Noble UCM multiplexed Iroh QUIC endpoints.
pub const DEFAULT_UCM_UDP_PORT: u16 = 9441;

/// Hard upper bound on fleet registry JSON size (`256 KiB`).
pub const MAX_FLEET_JSON_BYTES: usize = 256 * 1024;

/// Hard upper bound on peer records in a single fleet registry file.
pub const MAX_FLEET_PEERS: usize = 256;

/// Hard upper bound on `--peer-addr-json` file reads (`64 KiB`).
const MAX_PEER_ADDR_JSON_BYTES: usize = 64 * 1024;

/// Fail-closed error code: fleet registry file is malformed, symlinked, or violates schema bounds.
pub const E_FLEET_REGISTRY_INVALID: &str = "E_FLEET_REGISTRY_INVALID";

/// Fail-closed error code: requested peer host or `EndpointId` is absent from the fleet registry.
pub const E_FLEET_PEER_NOT_FOUND: &str = "E_FLEET_PEER_NOT_FOUND";

/// Validated peer record parsed from an Iroh fleet registry (`onix.iroh-fleet.v1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FleetPeerRecord {
    pub host: String,
    pub lan_ipv4: Ipv4Addr,
    pub endpoint_id: Option<EndpointId>,
    pub kiln_endpoint_id: Option<EndpointId>,
    pub mantle_endpoint_id: Option<EndpointId>,
}

impl FleetPeerRecord {
    /// Return the explicit UCM `endpoint_id` for this peer (never falls back to informational
    /// `kiln_endpoint_id` or `mantle_endpoint_id` keys).
    #[must_use]
    pub fn primary_endpoint_id(&self) -> Option<EndpointId> {
        self.endpoint_id
    }

    /// Collect the explicit UCM `endpoint_id` for this peer (excluding informational
    /// `kiln_endpoint_id` / `mantle_endpoint_id` cross-service metadata).
    #[must_use]
    pub fn endpoint_ids(&self) -> BTreeSet<EndpointId> {
        let mut out = BTreeSet::new();
        if let Some(id) = self.endpoint_id {
            let _ = out.insert(id);
        }
        out
    }

    /// Return `true` iff `id` matches the explicit UCM `endpoint_id` declared on this peer record.
    #[must_use]
    pub fn matches_endpoint_id(&self, id: &EndpointId) -> bool {
        self.endpoint_id.as_ref() == Some(id)
    }
}

/// Validated in-memory view of `/etc/kiln/iroh-fleet.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrohFleetRegistry {
    pub schema: Option<String>,
    pub local_host: Option<String>,
    pub peers: Vec<FleetPeerRecord>,
}

#[derive(Deserialize)]
struct FleetRegistryWire {
    #[serde(default)]
    schema: Option<String>,
    #[serde(default)]
    host: Option<String>,
    peers: Vec<FleetPeerRecordWire>,
}

#[derive(Deserialize)]
struct FleetPeerRecordWire {
    host: String,
    lan_ipv4: String,
    #[serde(default)]
    endpoint_id: Option<String>,
    #[serde(default)]
    kiln_endpoint_id: Option<String>,
    #[serde(default)]
    mantle_endpoint_id: Option<String>,
}

fn parse_optional_endpoint_id(
    raw: Option<String>,
    field: &str,
    host: &str,
) -> Result<Option<EndpointId>, String> {
    let Some(text) = raw else {
        return Ok(None);
    };
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: peer `{host}` has empty `{field}`"
        ));
    }
    let id: EndpointId = trimmed.parse().map_err(|e| {
        format!("{E_FLEET_REGISTRY_INVALID}: peer `{host}` invalid `{field}` `{trimmed}`: {e}")
    })?;
    Ok(Some(id))
}

fn validate_fleet_ipv4(raw: &str, host: &str) -> Result<Ipv4Addr, String> {
    let ip: Ipv4Addr = raw.trim().parse().map_err(|e| {
        format!("{E_FLEET_REGISTRY_INVALID}: peer `{host}` invalid lan_ipv4 `{raw}`: {e}")
    })?;
    if ip.is_unspecified() || ip.is_multicast() || ip.is_broadcast() || ip.is_link_local() {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: peer `{host}` forbids unspecified/multicast/broadcast/\
             link-local lan_ipv4 `{ip}`"
        ));
    }
    Ok(ip)
}

fn validate_fleet_peer_wire(
    wire: FleetPeerRecordWire,
    seen_hosts: &mut BTreeSet<String>,
    seen_endpoint_ids: &mut BTreeSet<EndpointId>,
) -> Result<FleetPeerRecord, String> {
    let host = wire.host.trim().to_ascii_lowercase();
    if host.is_empty() {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: peer entry has empty `host`"
        ));
    }
    if !seen_hosts.insert(host.clone()) {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: duplicate peer host `{host}` in fleet registry"
        ));
    }
    let lan_ipv4 = validate_fleet_ipv4(&wire.lan_ipv4, &host)?;
    let endpoint_id = parse_optional_endpoint_id(wire.endpoint_id, "endpoint_id", &host)?;
    let kiln_endpoint_id =
        parse_optional_endpoint_id(wire.kiln_endpoint_id, "kiln_endpoint_id", &host)?;
    let mantle_endpoint_id =
        parse_optional_endpoint_id(wire.mantle_endpoint_id, "mantle_endpoint_id", &host)?;
    if endpoint_id.is_none() && kiln_endpoint_id.is_none() && mantle_endpoint_id.is_none() {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: peer `{host}` declares zero EndpointIds"
        ));
    }
    let mut peer_unique_ids = BTreeSet::new();
    if let Some(id) = endpoint_id {
        let _ = peer_unique_ids.insert(id);
    }
    if let Some(id) = kiln_endpoint_id {
        let _ = peer_unique_ids.insert(id);
    }
    if let Some(id) = mantle_endpoint_id {
        let _ = peer_unique_ids.insert(id);
    }
    for id in peer_unique_ids {
        if !seen_endpoint_ids.insert(id) {
            return Err(format!(
                "{E_FLEET_REGISTRY_INVALID}: duplicate EndpointId `{id}` across distinct peers \
                 (conflict on peer `{host}`)"
            ));
        }
    }
    Ok(FleetPeerRecord {
        host,
        lan_ipv4,
        endpoint_id,
        kiln_endpoint_id,
        mantle_endpoint_id,
    })
}

fn build_peer_endpoint_addr(
    id: EndpointId,
    lan_ipv4: Ipv4Addr,
    udp_port: u16,
    relay_url: Option<&PinnedRelayUrl>,
) -> Result<EndpointAddr, String> {
    if udp_port == 0 {
        return Err(format!(
            "{E_FLEET_REGISTRY_INVALID}: UDP port must be non-zero when resolving direct peer IP"
        ));
    }
    let mut addr = EndpointAddr::new(id).with_ip_addr(SocketAddr::from((lan_ipv4, udp_port)));
    if let Some(url) = relay_url {
        addr = addr.with_relay_url(url.as_relay_url().clone());
    }
    Ok(addr)
}

impl IrohFleetRegistry {
    /// Load and validate a fleet registry JSON file using `O_NOFOLLOW` bounded regular-file I/O
    /// (`MAX_FLEET_JSON_BYTES`) and duplicate JSON key rejection (permitting root-owned immutable
    /// `/etc/*` system symlinks such as OnixOS `/etc/kiln/iroh-fleet.json`).
    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let bytes =
            match read_regular_file_nofollow_or_immutable_system_etc(path, MAX_FLEET_JSON_BYTES) {
                Ok(Some(raw)) => raw,
                Ok(None) => {
                    return Err(format!(
                        "{E_FLEET_REGISTRY_INVALID}: fleet registry `{}` not found",
                        path.display()
                    ));
                }
                Err(ReadRegularFileError::SymlinkAttack(msg)) => {
                    return Err(format!(
                    "{E_FLEET_REGISTRY_INVALID}: symlink rejected for fleet registry `{}`: {msg}",
                    path.display()
                ));
                }
                Err(ReadRegularFileError::Other) => {
                    return Err(format!(
                        "{E_FLEET_REGISTRY_INVALID}: failed reading fleet registry `{}` within \
                         {MAX_FLEET_JSON_BYTES} bytes",
                        path.display()
                    ));
                }
            };
        Self::from_json_bytes(&bytes)
    }

    /// Parse and validate a fleet registry from raw JSON bytes.
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, String> {
        if raw.len() > MAX_FLEET_JSON_BYTES {
            return Err(format!(
                "{E_FLEET_REGISTRY_INVALID}: fleet registry {} bytes exceeds cap \
                 {MAX_FLEET_JSON_BYTES}",
                raw.len()
            ));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|e| format!("{E_FLEET_REGISTRY_INVALID}: duplicate JSON key: {e}"))?;
        let wire: FleetRegistryWire = serde_json::from_slice(raw)
            .map_err(|e| format!("{E_FLEET_REGISTRY_INVALID}: malformed fleet JSON: {e}"))?;
        if wire.peers.len() > MAX_FLEET_PEERS {
            return Err(format!(
                "{E_FLEET_REGISTRY_INVALID}: fleet peer count {} exceeds cap {MAX_FLEET_PEERS}",
                wire.peers.len()
            ));
        }
        let mut seen_hosts = BTreeSet::new();
        let mut seen_endpoint_ids = BTreeSet::new();
        let mut peers = Vec::with_capacity(wire.peers.len());
        for peer_wire in wire.peers {
            peers.push(validate_fleet_peer_wire(
                peer_wire,
                &mut seen_hosts,
                &mut seen_endpoint_ids,
            )?);
        }
        Ok(Self {
            schema: wire.schema,
            local_host: wire.host,
            peers,
        })
    }

    /// Collect all valid `EndpointId`s declared across all peers in the registry.
    #[must_use]
    pub fn all_allowed_endpoint_ids(&self) -> BTreeSet<EndpointId> {
        let mut allowed = BTreeSet::new();
        for peer in &self.peers {
            allowed.extend(peer.endpoint_ids());
        }
        allowed
    }

    /// Collect all valid peer `EndpointId`s, optionally excluding `self_id`.
    #[must_use]
    pub fn allowed_endpoint_ids_excluding(
        &self,
        self_id: Option<EndpointId>,
    ) -> BTreeSet<EndpointId> {
        let mut allowed = self.all_allowed_endpoint_ids();
        if let Some(id) = self_id {
            let _ = allowed.remove(&id);
        }
        allowed
    }

    /// Resolve a peer [`EndpointAddr`] by fleet hostname (`host`) using `lan_ipv4:udp_port` and
    /// optional pinned `relay_url`.
    pub fn resolve_peer_by_host(
        &self,
        host: &str,
        udp_port: u16,
        relay_url: Option<&PinnedRelayUrl>,
    ) -> Result<EndpointAddr, String> {
        let target = host.trim().to_ascii_lowercase();
        let Some(peer) = self.peers.iter().find(|p| p.host == target) else {
            return Err(format!(
                "{E_FLEET_PEER_NOT_FOUND}: peer host `{target}` not found in fleet registry"
            ));
        };
        let Some(id) = peer.primary_endpoint_id() else {
            return Err(format!(
                "{E_FLEET_REGISTRY_INVALID}: peer host `{target}` has no explicit UCM endpoint_id"
            ));
        };
        build_peer_endpoint_addr(id, peer.lan_ipv4, udp_port, relay_url)
    }

    /// Resolve a peer [`EndpointAddr`] by [`EndpointId`]: returns `lan_ipv4:udp_port` (plus
    /// optional `relay_url`) if present in the registry, or a relay-only `EndpointAddr` when
    /// `relay_url` is set.
    pub fn resolve_peer_by_id(
        &self,
        id: EndpointId,
        udp_port: u16,
        relay_url: Option<&PinnedRelayUrl>,
    ) -> Result<EndpointAddr, String> {
        if let Some(peer) = self.peers.iter().find(|p| p.matches_endpoint_id(&id)) {
            return build_peer_endpoint_addr(id, peer.lan_ipv4, udp_port, relay_url);
        }
        if let Some(url) = relay_url {
            return Ok(EndpointAddr::new(id).with_relay_url(url.as_relay_url().clone()));
        }
        Err(format!(
            "{E_FLEET_PEER_NOT_FOUND}: EndpointId `{id}` not found in fleet registry and no \
             pinned relay URL configured"
        ))
    }
}

/// Parse a CLI `--port` flag into a non-zero UDP port.
pub fn parse_udp_port_flag(raw: &str, sub: &str) -> Result<u16, String> {
    let port: u16 = raw
        .trim()
        .parse()
        .map_err(|e| format!("invalid --port `{raw}` for `{sub}`: {e}"))?;
    if port == 0 {
        return Err(format!("invalid --port `0` for `{sub}`: must be >= 1"));
    }
    Ok(port)
}

/// Parse an `--peer-addr-json` argument (inline JSON or symlink-hardened regular JSON file).
pub fn parse_peer_addr_json_strict(raw: &str) -> Result<EndpointAddr, String> {
    let trimmed = raw.trim();
    let json_bytes = if trimmed.starts_with('{') {
        if raw.len() > MAX_PEER_ADDR_JSON_BYTES {
            return Err(format!(
                "inline --peer-addr-json ({} bytes) exceeds cap {MAX_PEER_ADDR_JSON_BYTES}",
                raw.len()
            ));
        }
        trimmed.as_bytes().to_vec()
    } else {
        let resolved = resolve_out_dir_path(Path::new(trimmed)).map_err(|e| e.to_string())?;
        reject_symlink_in_path(&resolved, false).map_err(|e| e.to_string())?;
        match read_regular_file_nofollow_if_present(&resolved, MAX_PEER_ADDR_JSON_BYTES) {
            Ok(Some(bytes)) => bytes,
            Ok(None) => {
                return Err(format!("peer address JSON file `{trimmed}` not found"));
            }
            Err(ReadRegularFileError::SymlinkAttack(msg)) => {
                return Err(format!(
                    "symlink rejected for peer address file `{trimmed}`: {msg}"
                ));
            }
            Err(ReadRegularFileError::Other) => {
                return Err(format!(
                    "failed reading peer address file `{trimmed}` within \
                     {MAX_PEER_ADDR_JSON_BYTES} bytes"
                ));
            }
        }
    };
    reject_duplicate_json_keys(&json_bytes)
        .map_err(|e| format!("invalid peer EndpointAddr JSON: {e}"))?;
    serde_json::from_slice(&json_bytes).map_err(|e| format!("invalid peer EndpointAddr JSON: {e}"))
}

/// CLI peer-target and transport inputs shared across `ucm-pull`, `ucm-push`, `ucm-health`, and
/// `ucm-cache-sync pull`.
#[derive(Clone, Debug)]
pub struct FleetClientPeerInput {
    pub peer_addr_json: Option<String>,
    pub peer_host: Option<String>,
    pub peer_id_raw: Option<String>,
    pub fleet_json_path: Option<PathBuf>,
    pub udp_port: Option<u16>,
    pub bind_addr_raw: Option<String>,
    pub has_secret_key: bool,
    pub allowed_peers: BTreeSet<EndpointId>,
    pub relay_url_raw: Option<String>,
}

/// Resolved and profile-validated remote peer [`EndpointAddr`] and client [`TransportBindProfile`].
#[derive(Clone, Debug)]
pub struct ResolvedFleetClientTarget {
    peer_addr: EndpointAddr,
    bind_profile: TransportBindProfile,
}

impl ResolvedFleetClientTarget {
    /// Return the validated remote peer [`EndpointAddr`].
    #[must_use]
    pub fn peer_addr(&self) -> &EndpointAddr {
        &self.peer_addr
    }

    /// Return the validated client [`TransportBindProfile`].
    #[must_use]
    pub fn bind_profile(&self) -> &TransportBindProfile {
        &self.bind_profile
    }

    /// Consume into `(EndpointAddr, TransportBindProfile)`.
    #[must_use]
    pub fn into_parts(self) -> (EndpointAddr, TransportBindProfile) {
        (self.peer_addr, self.bind_profile)
    }
}

fn all_direct_ips_are_loopback(addr: &EndpointAddr) -> bool {
    let mut saw_ip = false;
    for transport in &addr.addrs {
        match transport {
            TransportAddr::Ip(sa) => {
                saw_ip = true;
                if !sa.ip().is_loopback() {
                    return false;
                }
            }
            TransportAddr::Relay(_) | TransportAddr::Custom(_) => return false,
            _ => return false,
        }
    }
    saw_ip
}

fn validate_client_flag_combinations(
    peer_addr_json: Option<&str>,
    peer_host: Option<&str>,
    peer_id_raw: Option<&str>,
    fleet_json_path: Option<&Path>,
    udp_port: Option<u16>,
    sub: &str,
) -> Result<(), String> {
    let count = usize::from(peer_addr_json.is_some())
        + usize::from(peer_host.is_some())
        + usize::from(peer_id_raw.is_some());
    if count == 0 {
        return Err(format!(
            "missing required peer selector for `{sub}`: pass `--peer-addr-json`, \
             `--peer-host`, or `--peer`"
        ));
    }
    if count > 1 {
        return Err(format!(
            "conflicting peer flags for `{sub}`: pass only one of `--peer-addr-json`, \
             `--peer-host`, or `--peer`"
        ));
    }
    if fleet_json_path.is_some() && peer_addr_json.is_some() {
        return Err(format!(
            "conflicting flags for `{sub}`: `--fleet-json` cannot be combined with \
             `--peer-addr-json`"
        ));
    }
    if udp_port == Some(0) {
        return Err(format!("invalid --port `0` for `{sub}`: must be >= 1"));
    }
    if udp_port.is_some() && peer_addr_json.is_some() {
        return Err(format!(
            "conflicting flags for `{sub}`: `--port` cannot be combined with `--peer-addr-json`"
        ));
    }
    if udp_port.is_some() && peer_id_raw.is_some() && fleet_json_path.is_none() {
        return Err(format!(
            "conflicting flags for `{sub}`: `--port` cannot be combined with relay-only \
             `--peer` without `--fleet-json`"
        ));
    }
    Ok(())
}

fn resolve_client_peer_addr(
    peer_addr_json: Option<String>,
    peer_host: Option<String>,
    peer_id_raw: Option<String>,
    registry: Option<&IrohFleetRegistry>,
    udp_port: u16,
    relay_url: Option<&PinnedRelayUrl>,
    sub: &str,
) -> Result<EndpointAddr, String> {
    if let Some(raw) = peer_addr_json {
        return parse_peer_addr_json_strict(&raw);
    }
    if let Some(host) = peer_host {
        let Some(reg) = registry else {
            return Err(format!(
                "`--peer-host` requires `--fleet-json <PATH>` for `{sub}`"
            ));
        };
        return reg.resolve_peer_by_host(&host, udp_port, relay_url);
    }
    let Some(id_raw) = peer_id_raw else {
        return Err(format!("missing peer selector for `{sub}`"));
    };
    let id: EndpointId = id_raw
        .trim()
        .parse()
        .map_err(|e| format!("invalid --peer `{id_raw}` for `{sub}`: {e}"))?;
    if let Some(reg) = registry {
        return reg.resolve_peer_by_id(id, udp_port, relay_url);
    }
    if let Some(url) = relay_url {
        return Ok(EndpointAddr::new(id).with_relay_url(url.as_relay_url().clone()));
    }
    Err(format!(
        "`--peer <EndpointId>` requires `--fleet-json <PATH>` or `--relay-url <URL>` for `{sub}`"
    ))
}

fn build_client_bind_profile(
    peer_addr: &EndpointAddr,
    has_registry: bool,
    relay_url_raw: Option<&str>,
    bind_addr_raw: Option<&str>,
    has_secret_key: bool,
    allowed_peers: BTreeSet<EndpointId>,
) -> Result<TransportBindProfile, String> {
    if !has_registry && relay_url_raw.is_none() {
        return parse_bind_profile_flags(bind_addr_raw, has_secret_key, allowed_peers);
    }
    let ephemeral_default = if relay_url_raw.is_none() && all_direct_ips_are_loopback(peer_addr) {
        "127.0.0.1:0"
    } else {
        "0.0.0.0:0"
    };
    let effective_bind = bind_addr_raw.unwrap_or(ephemeral_default);
    let key_presence = if has_secret_key {
        SecretKeyPresence::Present
    } else {
        SecretKeyPresence::Absent
    };
    parse_bind_profile_flags_with_relay(
        Some(effective_bind),
        key_presence,
        allowed_peers,
        relay_url_raw,
    )
}

/// Resolve CLI client peer target (`--peer-addr-json` | `--peer-host` | `--peer`) plus
/// optional `--fleet-json` and `--relay-url` into a validated [`ResolvedFleetClientTarget`].
pub fn resolve_fleet_client_target(
    input: FleetClientPeerInput,
    sub: &str,
) -> Result<ResolvedFleetClientTarget, String> {
    let FleetClientPeerInput {
        peer_addr_json,
        peer_host,
        peer_id_raw,
        fleet_json_path,
        udp_port,
        bind_addr_raw,
        has_secret_key,
        mut allowed_peers,
        relay_url_raw,
    } = input;

    validate_client_flag_combinations(
        peer_addr_json.as_deref(),
        peer_host.as_deref(),
        peer_id_raw.as_deref(),
        fleet_json_path.as_deref(),
        udp_port,
        sub,
    )?;

    let relay_url = match relay_url_raw.as_deref() {
        Some(raw) => Some(parse_pinned_relay_url(raw)?),
        None => None,
    };
    let registry = match fleet_json_path.as_deref() {
        Some(path) => Some(IrohFleetRegistry::load_from_file(path)?),
        None => None,
    };
    let effective_udp_port = udp_port.unwrap_or(DEFAULT_UCM_UDP_PORT);
    let peer_addr = resolve_client_peer_addr(
        peer_addr_json,
        peer_host,
        peer_id_raw,
        registry.as_ref(),
        effective_udp_port,
        relay_url.as_ref(),
        sub,
    )?;

    // Least-privilege target pinning (H4): if the caller passed explicit `--allow-peer`, keep
    // strictly that explicit set (NEVER union the whole fleet). If `--allow-peer` was omitted
    // and the peer resolved via `--fleet-json`, pin strictly to `{peer_addr.id}`.
    if allowed_peers.is_empty() && registry.is_some() {
        let _ = allowed_peers.insert(peer_addr.id);
    }

    let bind_profile = build_client_bind_profile(
        &peer_addr,
        registry.is_some(),
        relay_url_raw.as_deref(),
        bind_addr_raw.as_deref(),
        has_secret_key,
        allowed_peers,
    )?;
    validate_peer_addr_for_profile(&peer_addr, &bind_profile).map_err(|e| e.to_string())?;
    Ok(ResolvedFleetClientTarget {
        peer_addr,
        bind_profile,
    })
}
