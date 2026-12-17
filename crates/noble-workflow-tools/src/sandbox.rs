#![forbid(unsafe_code)]
//! Pure Noble MicroVM Sandbox Launcher & Loopback-Only UDP WAN Mesh Daemon.
//!
//! Ports `tools/noble-sandbox/wan-mesh-daemon.mjs` and `tools/noble-sandbox/noble-sandbox.mjs`.
//!
//! NON_RELEASE_LOCAL_FIXTURE Disclosure:
//! - The UDP WAN mesh daemon in this module is a loopback-only local test fixture
//!   (`NON_RELEASE_LOCAL_FIXTURE`) and is NOT a production internet transport.
//! - Live daemon startup (`wan-mesh-daemon`) refuses to bind fail-closed with
//!   `E_LOCAL_FIXTURE_OPT_IN_REQUIRED` unless `--allow-local-fixture` is explicitly passed.
//!
//! Security Invariant (TCB Hygiene Gate #5):
//! - WAN mesh test fixtures MUST ONLY bind to IPv4 loopback `127.0.0.1` (`E_WAN_LOOPBACK_ONLY`).
//! - Any non-loopback address (including wildcard or LAN interfaces) is rejected fail-closed
//!   at construction time via the private-constructor `LoopbackBindAddr` newtype.

use std::net::{IpAddr, Ipv4Addr, SocketAddr, UdpSocket};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;
use serde_json::json;

use crate::common::{repo_root_default, resolve_binary, ParsedArgs};

/// Mandatory loopback-only guard error code checked by `scripts/check-tcb-hygiene.sh`.
pub const E_WAN_LOOPBACK_ONLY: &str = "E_WAN_LOOPBACK_ONLY";
/// Explicit fixture disclosure classification tag for the loopback-only WAN mesh prototype.
pub const NON_RELEASE_LOCAL_FIXTURE: &str = "NON_RELEASE_LOCAL_FIXTURE";
/// Fail-closed runtime refusal code when `wan-mesh-daemon` is launched without `--allow-local-fixture`.
pub const E_LOCAL_FIXTURE_OPT_IN_REQUIRED: &str = "E_LOCAL_FIXTURE_OPT_IN_REQUIRED";

pub const DEFAULT_WAN_UDP_PORT: u16 = 4242;
pub const EXPECTED_BOOT_BANNER: &str = "NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8";
pub const MAGIC_NQW1: &[u8; 4] = b"NQW1";
const M51: u64 = 0x0007_ffff_ffff_ffff;

/// Private-constructor validated IPv4 loopback bind address (`127.0.0.1:<port>` ONLY).
/// Makes non-loopback WAN mesh binds unrepresentable at the type level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct LoopbackBindAddr {
    host: Ipv4Addr,
    port: u16,
}

impl LoopbackBindAddr {
    pub fn parse(host: &str, port: u16) -> Result<Self, String> {
        let trimmed = host.trim();
        let parsed_ip: IpAddr = trimmed.parse().map_err(|_| {
            format!(
                "{E_WAN_LOOPBACK_ONLY}: WAN mesh test fixture only allows loopback bind 127.0.0.1 (got {trimmed})"
            )
        })?;
        match parsed_ip {
            IpAddr::V4(v4) if v4 == Ipv4Addr::LOCALHOST => Ok(Self { host: v4, port }),
            _ => Err(format!(
                "{E_WAN_LOOPBACK_ONLY}: WAN mesh test fixture only allows loopback bind 127.0.0.1 (got {trimmed})"
            )),
        }
    }

    pub const fn host(&self) -> Ipv4Addr {
        self.host
    }

    pub const fn port(&self) -> u16 {
        self.port
    }

    pub const fn socket_addr(&self) -> SocketAddr {
        SocketAddr::new(IpAddr::V4(self.host), self.port)
    }
}

/// Supported Pure Noble OS PVH build modes (exhaustive closed enum).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SandboxOsMode {
    Nos3,
    Virtio,
    Nos7,
}

impl SandboxOsMode {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "nos3" => Ok(Self::Nos3),
            "virtio" | "nos4" => Ok(Self::Virtio),
            "nos7" => Ok(Self::Nos7),
            other => Err(format!(
                "Unsupported Pure Noble OS mode: '{other}' (expected nos3, virtio, or nos7)"
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Nos3 => "nos3",
            Self::Virtio => "virtio",
            Self::Nos7 => "nos7",
        }
    }
}

/// Supported VMM backends (exhaustive closed enum).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum VmmKind {
    CloudHypervisor,
    Qemu,
}

impl VmmKind {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "cloud-hypervisor" | "chv" => Ok(Self::CloudHypervisor),
            "qemu" => Ok(Self::Qemu),
            other => Err(format!(
                "Unsupported VMM '{other}' (expected cloud-hypervisor or qemu)"
            )),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct WanMeshConfig {
    pub node_id: u8,
    pub bind_addr: LoopbackBindAddr,
    pub cap_mask: u32,
    pub isa_kind: u8,
}

impl WanMeshConfig {
    pub fn new(node_id: u8, host: &str, port: u16) -> Result<Self, String> {
        if node_id == 0 {
            return Err("WAN mesh node_id must be >= 1".to_string());
        }
        let bind_addr = LoopbackBindAddr::parse(host, port)?;
        Ok(Self {
            node_id,
            bind_addr,
            cap_mask: 0x1f,
            isa_kind: 1,
        })
    }
}

/// Bound loopback-only UDP WAN mesh node.
pub struct WanMeshDaemon {
    config: WanMeshConfig,
    socket: UdpSocket,
    local_addr: SocketAddr,
}

impl WanMeshDaemon {
    pub fn bind(config: WanMeshConfig) -> Result<Self, String> {
        // Re-assert loopback invariant before OS bind (defense in depth).
        if config.bind_addr.host() != Ipv4Addr::LOCALHOST {
            return Err(format!(
                "{E_WAN_LOOPBACK_ONLY}: refusing non-loopback bind {}",
                config.bind_addr.host()
            ));
        }
        let socket = UdpSocket::bind(config.bind_addr.socket_addr())
            .map_err(|e| format!("Failed binding loopback UDP socket: {e}"))?;
        let local_addr = socket
            .local_addr()
            .map_err(|e| format!("Failed reading bound local address: {e}"))?;
        Ok(Self {
            config,
            socket,
            local_addr,
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub fn config(&self) -> &WanMeshConfig {
        &self.config
    }

    pub fn socket(&self) -> &UdpSocket {
        &self.socket
    }
}

/// Exact 256-bit ARX `impl_cert` signature matching `os_curve25519_id.nssa` Op 4 phase 0.
pub fn sign_impl_cert_arx(
    signer_pk4: [u64; 4],
    artifact_hash4: [u64; 4],
    epoch: u64,
    quorum_mask: u64,
) -> [u64; 4] {
    let io_words: [u64; 8] = [
        signer_pk4[0],
        signer_pk4[1],
        signer_pk4[2],
        signer_pk4[3],
        artifact_hash4[0],
        artifact_hash4[1],
        artifact_hash4[2],
        artifact_hash4[3],
    ];
    let mut v0 = M51;
    let mut v1 = 0x4e4f_424c_4550_4b31u64;
    let mut v2 = epoch;
    let mut v3 = quorum_mask;
    let mut sig = [0u64; 4];
    for step in 0u64..32u64 {
        if (4..12).contains(&step) {
            let idx = ((step * 8) & 63) >> 3;
            v0 ^= io_words[idx as usize];
        }
        v3 ^= step;
        v0 = v0.wrapping_add(v1);
        v3 = (v3 ^ v0).rotate_right(32);
        v2 = v2.wrapping_add(v3);
        v1 = (v1 ^ v2).rotate_right(61);
        v0 = v0.wrapping_add(v2);
        if step >= 28 {
            sig[(step - 28) as usize] = v0;
        }
    }
    sig
}

pub fn build_pure_noble_os_image(
    repo_root: &Path,
    mode: SandboxOsMode,
    out_path: &Path,
) -> Result<serde_json::Value, String> {
    let noble_lower = resolve_binary("NOBLE_LOWER_BIN", "noble-lower", repo_root, &[])
        .ok_or_else(|| "noble-lower binary not found (set NOBLE_LOWER_BIN)".to_string())?;
    let mut args = vec!["build-pure-noble-os".to_string()];
    match mode {
        SandboxOsMode::Nos3 => {}
        SandboxOsMode::Virtio => args.push("--virtio".to_string()),
        SandboxOsMode::Nos7 => args.push("--nos7".to_string()),
    }
    args.push("--out".to_string());
    args.push(out_path.to_string_lossy().into_owned());

    let output = Command::new(&noble_lower)
        .args(&args)
        .current_dir(repo_root)
        .output()
        .map_err(|e| format!("Failed invoking {}: {e}", noble_lower.display()))?;
    if !output.status.success() {
        return Err(format!(
            "noble-lower build-pure-noble-os failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|e| format!("Invalid JSON from noble-lower: {e}"))?;
    Ok(json!({
        "schema": "noble-sandbox-image-build/v1",
        "mode": mode.as_str(),
        "out_path": out_path.to_string_lossy(),
        "receipt": receipt,
    }))
}

pub fn run_sandbox_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools sandbox <wan-mesh-daemon|validate-bind|build-image> [flags]"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    match args[0].as_str() {
        "wan-mesh-daemon" | "validate-bind" => {
            let host = parsed.get("host").unwrap_or("127.0.0.1");
            let port_u64 = parsed.get_u64("port")?.unwrap_or(0);
            let port = u16::try_from(port_u64)
                .map_err(|_| format!("Invalid UDP port {port_u64}"))?;
            let node_id_u64 = parsed.get_u64("node-id")?.unwrap_or(1);
            let node_id = u8::try_from(node_id_u64)
                .map_err(|_| format!("Invalid node-id {node_id_u64}"))?;
            let cfg = WanMeshConfig::new(node_id, host, port)?;
            if args[0] == "validate-bind" || parsed.has_flag("dry-run") {
                let out = json!({
                    "schema": "noble-wan-mesh-config/v1",
                    "ok": true,
                    "fixture_classification": NON_RELEASE_LOCAL_FIXTURE,
                    "loopback_only_guard": E_WAN_LOOPBACK_ONLY,
                    "node_id": cfg.node_id,
                    "host": cfg.bind_addr.host().to_string(),
                    "port": cfg.bind_addr.port(),
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).map_err(|e| format!("JSON error: {e}"))?
                );
                return Ok(());
            }
            if !parsed.has_flag("allow-local-fixture") {
                return Err(format!(
                    "{E_LOCAL_FIXTURE_OPT_IN_REQUIRED}: wan-mesh-daemon is a {NON_RELEASE_LOCAL_FIXTURE} loopback prototype (not release transport); pass --allow-local-fixture explicitly to bind"
                ));
            }
            let daemon = WanMeshDaemon::bind(cfg)?;
            let addr = daemon.local_addr();
            let out = json!({
                "schema": "noble-wan-mesh-daemon/v1",
                "ok": true,
                "fixture_classification": NON_RELEASE_LOCAL_FIXTURE,
                "loopback_only_guard": E_WAN_LOOPBACK_ONLY,
                "node_id": daemon.config().node_id,
                "listening": format!("udp://{addr}"),
                "host": addr.ip().to_string(),
                "port": addr.port(),
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "build-image" => {
            let mode = SandboxOsMode::parse(parsed.get("mode").unwrap_or("nos3"))?;
            let out_path = parsed
                .get("out")
                .map(PathBuf::from)
                .ok_or_else(|| "build-image requires --out <path.elf>".to_string())?;
            let repo_root = parsed
                .get("repo-root")
                .map(PathBuf::from)
                .unwrap_or_else(repo_root_default);
            let res = build_pure_noble_os_image(&repo_root, mode, &out_path)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&res).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        other => Err(format!(
            "Unknown sandbox subcommand '{other}' (expected wan-mesh-daemon, validate-bind, or build-image)"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wan_mesh_daemon_refuses_without_allow_local_fixture_opt_in() {
        let args = vec![
            "wan-mesh-daemon".to_string(),
            "--host".to_string(),
            "127.0.0.1".to_string(),
            "--port".to_string(),
            "0".to_string(),
        ];
        let err = run_sandbox_cli(&args).expect_err("must fail closed without --allow-local-fixture");
        assert!(err.contains(E_LOCAL_FIXTURE_OPT_IN_REQUIRED), "got: {err}");
        assert!(err.contains(NON_RELEASE_LOCAL_FIXTURE), "got: {err}");

        let ok_args = vec![
            "wan-mesh-daemon".to_string(),
            "--host".to_string(),
            "127.0.0.1".to_string(),
            "--port".to_string(),
            "0".to_string(),
            "--allow-local-fixture".to_string(),
        ];
        run_sandbox_cli(&ok_args).expect("explicit --allow-local-fixture opt-in succeeds on loopback");
    }
}
