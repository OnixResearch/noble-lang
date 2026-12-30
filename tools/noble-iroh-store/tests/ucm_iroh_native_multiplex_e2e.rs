#![forbid(unsafe_code)]
//! E2E integration tests for Iroh-native single-endpoint multi-ALPN multiplexing
//! (`IrohUcmMultiplexServer` / `ucm-daemon`), `/etc/kiln/iroh-fleet.json` fleet registry
//! (`IrohFleetRegistry`), dial-by-host / dial-by-`EndpointId`, live revocation across both
//! ALPNs, and pinned private relay policy (`TransportBindProfile::AuthenticatedRelayBind`).

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead as _, BufReader};
use std::net::{Ipv4Addr, SocketAddr};
use std::os::unix::fs::{symlink, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, EndpointId, RelayUrl, SecretKey, TransportAddr};
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::fleet_registry::{
    IrohFleetRegistry, E_FLEET_PEER_NOT_FOUND, E_FLEET_REGISTRY_INVALID,
};
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, parse_bind_profile_flags_with_relay,
    parse_pinned_relay_url, validate_bind_profile, validate_peer_addr_for_profile,
    KeygenOverwriteMode, SecretKeyPresence, TransportBindProfile, E_TRANSPORT_ADDR_FORBIDDEN,
    E_TRANSPORT_AUTH_REQUIRED, E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::{LocalOfflineStore, ProofCacheRootLock, ShardedDiskBlobStore};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    sync_proof_cache_over_quic_bao_with_profile, ucm_cache_health_over_quic_with_profile,
    CacheSyncWireRequest, CACHE_SYNC_REQ_KIND, NOBLE_UCM_CACHE_SYNC_ALPN, UCM_CACHE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_multiplex::IrohUcmMultiplexServer;
use noble_iroh_store::ucm_namespace::{
    add_term, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_proof_cache::{
    put_proof_cache_entry, ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_iroh_store::ucm_sync::{
    read_ucm_branch_head, ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    ucm_push_over_quic_bao_with_profile, write_ucm_branch_head_cas, UcmBranchName, UcmPushPolicy,
    UcmWireRequest, NOBLE_UCM_SYNC_ALPN, UCM_HEALTH_SCHEMA, UCM_REQ_KIND_CONTROL,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-multiplex-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct ChildGuard(Child);

impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn peer_set(ids: &[EndpointId]) -> BTreeSet<EndpointId> {
    ids.iter().copied().collect()
}

fn seed_ucm_branch_gen1(store_dir: &Path) -> (Blake3Hex32, NamespaceSnapshot) {
    const NSSA_SRC: &str = "\
fn mpx_add(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(NSSA_SRC, &resolver).expect("parse nssa");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower nfd1");
    let nfd1_wire = arena.encode_nfd1().expect("encode nfd1");
    let dag_blob = Blake3Hex32::of_bytes(&nfd1_wire);
    let dag_root = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());

    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open ucm store");
    store
        .put_blob_verified(&dag_blob, &nfd1_wire)
        .expect("put nfd1 blob");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put gen0 snapshot");
    let binding = TermBinding {
        dag_blob,
        dag_root,
        signature_digest: Blake3Hex32::of_bytes(b"mpx_add(i64,i64)->i64"),
        npkg_v3_blob: None,
        callee_roots: Vec::new(),
        spec_id: None,
        doc_summary: "mpx_add test kernel".to_string(),
    };
    let path = UcmPath::parse("mpx.add").expect("parse path");
    let snap1 = add_term(&snap0, &path, binding).expect("add term gen1");
    let head = put_snapshot(&mut store, &snap1).expect("put gen1 snapshot");
    let branch = UcmBranchName::parse("main").expect("parse branch");
    write_ucm_branch_head_cas(store_dir, &branch, None, &head).expect("commit main gen1");
    (head, snap1)
}

fn commit_ucm_branch_gen2(store_dir: &Path, expected_head: &Blake3Hex32) -> Blake3Hex32 {
    const NSSA_SRC_2: &str = "\
fn mpx_sub(%a: i64, %b: i64) -> i64 {
  %d = i64.sub %a, %b
  ret %d
}
";
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(NSSA_SRC_2, &resolver).expect("parse nssa2");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower nfd1 2");
    let nfd1_wire = arena.encode_nfd1().expect("encode nfd1 2");
    let dag_blob = Blake3Hex32::of_bytes(&nfd1_wire);
    let dag_root = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());

    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open ucm store");
    store
        .put_blob_verified(&dag_blob, &nfd1_wire)
        .expect("put nfd1 blob 2");
    let raw_parent = store
        .get_blob(expected_head)
        .expect("read parent")
        .expect("parent snapshot present");
    let parent_snap = NamespaceSnapshot::decode_wire(&raw_parent).expect("decode parent snap");
    let binding = TermBinding {
        dag_blob,
        dag_root,
        signature_digest: Blake3Hex32::of_bytes(b"mpx_sub(i64,i64)->i64"),
        npkg_v3_blob: None,
        callee_roots: Vec::new(),
        spec_id: None,
        doc_summary: "mpx_sub gen2 kernel".to_string(),
    };
    let path = UcmPath::parse("mpx.sub").expect("parse path 2");
    let snap2 = add_term(&parent_snap, &path, binding).expect("add term gen2");
    let head2 = put_snapshot(&mut store, &snap2).expect("put gen2 snapshot");
    let branch = UcmBranchName::parse("main").expect("parse branch");
    write_ucm_branch_head_cas(store_dir, &branch, Some(expected_head), &head2)
        .expect("commit main gen2");
    head2
}

fn seed_proof_cache_entry(store_dir: &Path) -> Blake3Hex32 {
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open cache blobs");
    let entry = ProofCacheEntry::new(
        ProofCacheKey {
            kind: ProofCacheKind::PureTest,
            dag_root: Blake3Hex32::of_bytes(b"mpx-cache-dag-root"),
            spec_id: Blake3Hex32::of_bytes(b"mpx-cache-spec-id"),
            abi_id: Blake3Hex32::of_bytes(b"mpx-cache-abi-id"),
            isa_tag: "x86_64-baseline".to_string(),
            checker_id: "noble-pcc/4.35".to_string(),
        },
        ProofCachePayload::PureTest {
            input_digest: Blake3Hex32::of_bytes(b"mpx-in-1"),
            output_digest: Blake3Hex32::of_bytes(b"mpx-out-1"),
            passed: true,
            step_count: 19,
        },
    )
    .expect("construct NPC1 entry");
    let receipt = put_proof_cache_entry(&mut blobs, None, &entry).expect("insert NPC1 entry");
    let new_root = receipt.new_cache_root().clone();
    let lock = ProofCacheRootLock::acquire(store_dir).expect("acquire cache root lock");
    lock.write_root(&new_root).expect("write cache root");
    new_root
}

fn write_key_file(dir: &Path, name: &str) -> (PathBuf, SecretKey) {
    let path = dir.join(name);
    let _ = generate_ed25519_secret_key_file(&path, KeygenOverwriteMode::FailIfExists)
        .expect("generate ed25519 key");
    let key = load_secret_key_file(&path).expect("reload ed25519 key");
    (path, key)
}

async fn send_health_probe_on_conn(conn: &iroh::endpoint::Connection, is_cache: bool) {
    let (mut send, mut recv) = conn.open_bi().await.expect("open health bi-stream");
    let (kind, payload) = if is_cache {
        (
            CACHE_SYNC_REQ_KIND,
            serde_json::to_vec(&CacheSyncWireRequest::GetHealth).expect("encode cache health"),
        )
    } else {
        (
            UCM_REQ_KIND_CONTROL,
            serde_json::to_vec(&UcmWireRequest::GetHealth).expect("encode ucm health"),
        )
    };
    let len = u32::try_from(payload.len()).expect("len u32");
    let mut frame = Vec::with_capacity(5 + payload.len());
    frame.push(kind);
    frame.extend_from_slice(&len.to_be_bytes());
    frame.extend_from_slice(&payload);
    send.write_all(&frame).await.expect("write health req");
    send.finish().expect("finish health req");
    let resp = recv.read_to_end(64 * 1024).await.expect("read health resp");
    assert!(resp.len() > 5, "expected framed health response");
    assert_eq!(resp[0], 0x00, "expected OK response status");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn single_endpoint_multiplex_serves_ucm_sync_and_proof_cache_on_one_udp_port() {
    let tmp = TempDirGuard::create("single-endpoint");
    let server_store = tmp.path().join("server-store");
    let client_store = tmp.path().join("client-store");
    fs::create_dir_all(&server_store).expect("mkdir server");
    fs::create_dir_all(&client_store).expect("mkdir client");

    let (gen1_head, _) = seed_ucm_branch_gen1(&server_store);
    let cache_root = seed_proof_cache_entry(&server_store);

    let server_key = SecretKey::generate();
    let client_key = SecretKey::generate();
    let server_id = server_key.public();
    let client_id = client_key.public();

    let server_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_id]),
    };
    let server = IrohUcmMultiplexServer::bind_with_profile(
        server_store.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_id])),
        Some(server_key),
        server_profile,
    )
    .await
    .expect("bind single-endpoint multiplex server");

    let server_addr = server.endpoint_addr();
    assert_eq!(server.endpoint_id(), server_id);
    let bound_ips: Vec<SocketAddr> = server_addr.ip_addrs().copied().collect();
    assert_eq!(bound_ips.len(), 1, "expected ONE UDP socket");

    let accept_task = server.spawn_accept_loop();

    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // 1. Health on BOTH ALPNs hits the exact same EndpointId + UDP port.
    let ucm_health = ucm_health_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("ucm health over multiplex");
    assert_eq!(ucm_health.schema, UCM_HEALTH_SCHEMA);
    assert_eq!(ucm_health.service, "ucm-sync");
    assert_eq!(ucm_health.endpoint_id, server_id.to_string());
    assert_eq!(ucm_health.bind_mode, "authenticated_bind");
    assert_eq!(ucm_health.push_policy, "allow_authorized_peers");

    let cache_health = ucm_cache_health_over_quic_with_profile(
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("cache health over multiplex");
    assert_eq!(cache_health.schema, UCM_CACHE_HEALTH_SCHEMA);
    assert_eq!(cache_health.service, "ucm-cache-sync");
    assert_eq!(cache_health.endpoint_id, server_id.to_string());
    assert_eq!(cache_health.bind_mode, "authenticated_bind");

    // 2. Pull UCM branch via NOBLE_UCM_SYNC_ALPN.
    let pull_rep = ucm_pull_over_quic_bao_with_profile(
        &client_store,
        server_addr.clone(),
        "main",
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("ucm pull over multiplex");
    assert_eq!(pull_rep.new_head, gen1_head);
    assert_eq!(pull_rep.new_generation, 1);
    assert!(pull_rep.bao_verified);
    assert!(!pull_rep.execution_admitted);
    assert!(pull_rep.blobs_transferred >= 2);

    // 3. Push gen-2 fast-forward branch update via NOBLE_UCM_SYNC_ALPN.
    let gen2_head = commit_ucm_branch_gen2(&client_store, &gen1_head);
    let push_rep = ucm_push_over_quic_bao_with_profile(
        &client_store,
        server_addr.clone(),
        "main",
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("ucm push over multiplex");
    assert_eq!(push_rep.new_head, gen2_head);
    assert_eq!(push_rep.new_generation, 2);
    assert!(push_rep.bao_verified);
    assert!(!push_rep.execution_admitted);
    let branch = UcmBranchName::parse("main").expect("branch");
    assert_eq!(
        read_ucm_branch_head(&server_store, &branch).expect("read server head"),
        Some(gen2_head)
    );

    // 4. Pull NPC1 proof-cache via NOBLE_UCM_CACHE_SYNC_ALPN on the EXACT same endpoint/port.
    let cache_rep = sync_proof_cache_over_quic_bao_with_profile(
        &client_store,
        server_addr.clone(),
        Some(client_key.clone()),
        &client_profile,
    )
    .await
    .expect("cache sync over multiplex");
    assert_eq!(cache_rep.new_cache_root, Some(cache_root));
    assert!(cache_rep.bao_verified);
    assert!(!cache_rep.execution_admitted);
    assert!(cache_rep.blobs_transferred >= 1);

    // 5. Unknown ALPN fails closed during TLS ALPN negotiation.
    let probe_ep = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("probe bind_addr")
        .secret_key(client_key)
        .bind()
        .await
        .expect("probe bind");
    let unknown_res = probe_ep
        .connect(server_addr, b"noble-unknown-alpn/v1")
        .await;
    assert!(
        unknown_res.is_err(),
        "unknown ALPN must be rejected fail-closed"
    );
    probe_ep.close().await;

    assert!(server.ucm_metrics_snapshot().served_requests >= 4);
    assert!(server.cache_metrics_snapshot().served_requests >= 2);
    accept_task.abort();
    server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn fleet_registry_ucm_daemon_cli_dial_by_host_and_id_plus_live_revocation() {
    let tmp = TempDirGuard::create("fleet-daemon-revocation");
    let daemon_store = tmp.path().join("daemon-store");
    let client_store = tmp.path().join("client-store");
    fs::create_dir_all(&daemon_store).expect("mkdir daemon store");
    fs::create_dir_all(&client_store).expect("mkdir client store");

    let (gen1_head, _) = seed_ucm_branch_gen1(&daemon_store);
    let cache_root = seed_proof_cache_entry(&daemon_store);

    let (daemon_key_path, daemon_key) = write_key_file(tmp.path(), "daemon.key");
    let (client_key_path, client_key) = write_key_file(tmp.path(), "client.key");
    let (client_b_key_path, client_b_key) = write_key_file(tmp.path(), "client-b.key");
    let (rogue_key_path, _rogue_key) = write_key_file(tmp.path(), "rogue.key");
    let _ = client_b_key_path;

    let daemon_id = daemon_key.public();
    let client_id = client_key.public();
    let client_b_id = client_b_key.public();
    let daemon_mantle_id = SecretKey::generate().public();

    // Real `/etc/kiln/iroh-fleet.json` schema (`onix.iroh-fleet.v1`).
    let fleet_json = serde_json::json!({
        "schema": "onix.iroh-fleet.v1",
        "host": "aspen3-sim",
        "lan_subnet": "192.168.1.0/24",
        "tailscale_required": false,
        "transport_underlay": "direct-lan-iroh",
        "capabilities": {
            "store_blobs_port": 9426,
            "vault_alpn": "/onix/vault/1",
            "verify_kvm": true
        },
        "alpns": [
            {
                "alpn": "noble-ucm-sync/v1",
                "service": "noble-ucm-daemon",
                "udp_port": 9441
            }
        ],
        "peers": [
            {
                "host": "aspen3-sim",
                "lan_ipv4": "127.0.0.1",
                "endpoint_id": daemon_id.to_string(),
                "kiln_endpoint_id": daemon_id.to_string(),
                "mantle_endpoint_id": daemon_mantle_id.to_string(),
                "raft_voter": true,
                "role": "voter+builder",
                "endpoints": {
                    "kiln_rpc": format!("iroh://{daemon_id}@127.0.0.1:9421")
                }
            },
            {
                "host": "aspen1-sim",
                "lan_ipv4": "127.0.0.1",
                "endpoint_id": client_id.to_string(),
                "kiln_endpoint_id": client_id.to_string(),
                "raft_voter": true,
                "role": "voter+builder"
            },
            {
                "host": "aspen2-sim",
                "lan_ipv4": "127.0.0.1",
                "endpoint_id": client_b_id.to_string(),
                "role": "onixos+builder"
            }
        ]
    });
    let fleet_path = tmp.path().join("iroh-fleet.json");
    fs::write(
        &fleet_path,
        serde_json::to_vec_pretty(&fleet_json).expect("serialize fleet"),
    )
    .expect("write fleet json");

    // 1. Validate IrohFleetRegistry API + symlink & duplicate-key fail-closed guards.
    let reg = IrohFleetRegistry::load_from_file(&fleet_path).expect("load fleet registry");
    assert_eq!(reg.schema.as_deref(), Some("onix.iroh-fleet.v1"));
    assert_eq!(reg.peers.len(), 3);
    let allowed = reg.all_allowed_endpoint_ids();
    assert!(allowed.contains(&daemon_id));
    assert!(allowed.contains(&daemon_mantle_id));
    assert!(allowed.contains(&client_id));
    assert!(allowed.contains(&client_b_id));

    let by_host = reg
        .resolve_peer_by_host("aspen3-sim", 9441, None)
        .expect("resolve by host");
    assert_eq!(by_host.id, daemon_id);
    assert!(by_host.addrs.contains(&TransportAddr::Ip(SocketAddr::from((
        Ipv4Addr::LOCALHOST,
        9441
    )))));
    let missing_host = reg
        .resolve_peer_by_host("unknown-node", 9441, None)
        .expect_err("unknown host must fail");
    assert!(missing_host.contains(E_FLEET_PEER_NOT_FOUND));

    let by_id = reg
        .resolve_peer_by_id(daemon_mantle_id, 9441, None)
        .expect("resolve by mantle endpoint_id");
    assert_eq!(by_id.id, daemon_mantle_id);

    let fleet_symlink = tmp.path().join("fleet-link.json");
    symlink(&fleet_path, &fleet_symlink).expect("create symlink");
    let sym_err = IrohFleetRegistry::load_from_file(&fleet_symlink)
        .expect_err("user symlinked fleet.json must fail closed");
    assert!(sym_err.contains(E_FLEET_REGISTRY_INVALID));

    // When running on an OnixOS/NixOS host where `/etc/kiln/iroh-fleet.json` is an immutable
    // root-owned system symlink (`/etc/static/...`), loading it directly MUST succeed.
    let system_fleet = Path::new("/etc/kiln/iroh-fleet.json");
    if system_fleet.exists() {
        let sys_reg = IrohFleetRegistry::load_from_file(system_fleet)
            .expect("root-owned immutable /etc/kiln/iroh-fleet.json must load cleanly");
        assert!(
            !sys_reg.peers.is_empty(),
            "system /etc/kiln/iroh-fleet.json must contain fleet peers"
        );
    }

    let dup_err = IrohFleetRegistry::from_json_bytes(br#"{"peers":[],"peers":[]}"#)
        .expect_err("duplicate JSON keys must fail closed");
    assert!(dup_err.contains(E_FLEET_REGISTRY_INVALID));

    // 2. Spawn live `ucm-daemon` CLI with `--fleet-json` and dial WITHOUT `--peer-addr-json`!
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let mut daemon_child = ChildGuard(
        Command::new(bin)
            .args([
                "ucm-daemon",
                "--store-dir",
                daemon_store.to_str().expect("utf8 daemon store"),
                "--bind-addr",
                "127.0.0.1:0",
                "--secret-key-file",
                daemon_key_path.to_str().expect("utf8 daemon key"),
                "--fleet-json",
                fleet_path.to_str().expect("utf8 fleet"),
                "--allow-push-peer",
                &client_id.to_string(),
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn ucm-daemon"),
    );

    let stdout = daemon_child.0.stdout.take().expect("daemon stdout");
    let mut reader = BufReader::new(stdout);
    let mut banner_line = String::new();
    reader
        .read_line(&mut banner_line)
        .expect("read ucm-daemon banner line 1");
    let banner: serde_json::Value =
        serde_json::from_str(banner_line.trim()).expect("parse compact banner JSON");
    assert_eq!(banner["status"], "ucm_multiplex_serving");
    assert_eq!(
        banner["alpns"],
        serde_json::json!(["noble-ucm-sync/v1", "noble-ucm-cache-sync/v1"])
    );
    assert_eq!(banner["endpoint_id"], daemon_id.to_string());
    assert_eq!(banner["bind_profile"], "authenticated_bind");
    assert_eq!(banner["push_policy"], "allow_authorized_peers");
    assert_eq!(banner["execution_admitted"], false);

    let daemon_addr: EndpointAddr =
        serde_json::from_value(banner["endpoint_addr"].clone()).expect("parse banner addr");
    let daemon_port = daemon_addr
        .ip_addrs()
        .next()
        .expect("daemon bound UDP port")
        .port();
    let port_str = daemon_port.to_string();

    // 2a. CLI `ucm-health` dialing by `--fleet-json --peer-host aspen3-sim --port <PORT>` (NO `--peer-addr-json`).
    let health_out = Command::new(bin)
        .args([
            "ucm-health",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_key_path.to_str().expect("client key"),
            "--json",
        ])
        .output()
        .expect("run ucm-health by host");
    assert!(
        health_out.status.success(),
        "ucm-health by host failed: {}",
        String::from_utf8_lossy(&health_out.stderr)
    );
    let health_json: serde_json::Value =
        serde_json::from_slice(&health_out.stdout).expect("parse ucm-health json");
    assert_eq!(health_json["service"], "ucm-sync");
    assert_eq!(health_json["endpoint_id"], daemon_id.to_string());

    // 2b. CLI `ucm-health --cache-server` dialing by bare `--peer <EndpointId> --fleet-json` (NO `--peer-addr-json`).
    let cache_health_out = Command::new(bin)
        .args([
            "ucm-health",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer",
            &daemon_id.to_string(),
            "--port",
            &port_str,
            "--secret-key-file",
            client_key_path.to_str().expect("client key"),
            "--cache-server",
            "--json",
        ])
        .output()
        .expect("run ucm-health --cache-server by id");
    assert!(
        cache_health_out.status.success(),
        "ucm-health --cache-server by id failed: {}",
        String::from_utf8_lossy(&cache_health_out.stderr)
    );
    let cache_health_json: serde_json::Value =
        serde_json::from_slice(&cache_health_out.stdout).expect("parse cache health json");
    assert_eq!(cache_health_json["service"], "ucm-cache-sync");
    assert_eq!(cache_health_json["endpoint_id"], daemon_id.to_string());

    // 2c. CLI `ucm-pull` by `--fleet-json --peer-host`.
    let pull_out = Command::new(bin)
        .args([
            "ucm-pull",
            "--store-dir",
            client_store.to_str().expect("client store"),
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_key_path.to_str().expect("client key"),
        ])
        .output()
        .expect("run ucm-pull by host");
    assert!(
        pull_out.status.success(),
        "ucm-pull by host failed: {}",
        String::from_utf8_lossy(&pull_out.stderr)
    );
    let pull_json: serde_json::Value =
        serde_json::from_slice(&pull_out.stdout).expect("parse ucm-pull json");
    assert_eq!(pull_json["new_head"], gen1_head.to_hex());
    assert_eq!(pull_json["execution_admitted"], false);

    // 2d. CLI `ucm-cache-sync pull` by `--fleet-json --peer-host`.
    let cache_pull_out = Command::new(bin)
        .args([
            "ucm-cache-sync",
            "pull",
            "--store-dir",
            client_store.to_str().expect("client store"),
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_key_path.to_str().expect("client key"),
        ])
        .output()
        .expect("run ucm-cache-sync pull by host");
    assert!(
        cache_pull_out.status.success(),
        "ucm-cache-sync pull failed: {}",
        String::from_utf8_lossy(&cache_pull_out.stderr)
    );
    let cache_pull_json: serde_json::Value =
        serde_json::from_slice(&cache_pull_out.stdout).expect("parse cache pull json");
    assert_eq!(cache_pull_json["new_cache_root"], cache_root.to_hex());
    assert_eq!(cache_pull_json["execution_admitted"], false);

    // 2e. CLI `ucm-push` by bare `--peer <EndpointId> --fleet-json`.
    let gen2_head = commit_ucm_branch_gen2(&client_store, &gen1_head);
    let push_out = Command::new(bin)
        .args([
            "ucm-push",
            "--store-dir",
            client_store.to_str().expect("client store"),
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer",
            &daemon_id.to_string(),
            "--port",
            &port_str,
            "--secret-key-file",
            client_key_path.to_str().expect("client key"),
        ])
        .output()
        .expect("run ucm-push by id");
    assert!(
        push_out.status.success(),
        "ucm-push by id failed: {}",
        String::from_utf8_lossy(&push_out.stderr)
    );
    let push_json: serde_json::Value =
        serde_json::from_slice(&push_out.stdout).expect("parse ucm-push json");
    assert_eq!(push_json["new_head"], gen2_head.to_hex());
    assert_eq!(push_json["new_generation"], 2);

    // 2f. Fail-closed rejection of rogue peer not in fleet.json.
    let rogue_out = Command::new(bin)
        .args([
            "ucm-health",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            rogue_key_path.to_str().expect("rogue key"),
            "--json",
        ])
        .output()
        .expect("run rogue ucm-health");
    assert!(
        !rogue_out.status.success(),
        "rogue peer MUST be rejected fail-closed"
    );
    let rogue_stderr = String::from_utf8_lossy(&rogue_out.stderr);
    assert!(
        rogue_stderr.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {rogue_stderr}"
    );

    drop(daemon_child);

    // 3. Live `reload_allowed_peers` / `reload_access_policy` IMMEDIATELY closes revoked
    //    persistent connections across BOTH ALPNs with code 4 (E_TRANSPORT_PEER_UNAUTHORIZED).
    let srv_key = SecretKey::generate();
    let srv_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_id, client_b_id]),
    };
    let srv = IrohUcmMultiplexServer::bind_with_profile(
        daemon_store.clone(),
        UcmPushPolicy::ReadOnly,
        Some(srv_key),
        srv_profile,
    )
    .await
    .expect("bind revocation server");
    let srv_addr = srv.endpoint_addr();
    let srv_loop = srv.spawn_accept_loop();

    let ep_a = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("ep_a bind_addr")
        .secret_key(client_key)
        .bind()
        .await
        .expect("ep_a bind");
    let ep_b = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("ep_b bind_addr")
        .secret_key(client_b_key)
        .bind()
        .await
        .expect("ep_b bind");

    let conn_a_ucm = ep_a
        .connect(srv_addr.clone(), NOBLE_UCM_SYNC_ALPN)
        .await
        .expect("client_a ucm connect");
    let conn_a_cache = ep_a
        .connect(srv_addr.clone(), NOBLE_UCM_CACHE_SYNC_ALPN)
        .await
        .expect("client_a cache connect");
    let conn_b_ucm = ep_b
        .connect(srv_addr.clone(), NOBLE_UCM_SYNC_ALPN)
        .await
        .expect("client_b ucm connect");

    send_health_probe_on_conn(&conn_a_ucm, false).await;
    send_health_probe_on_conn(&conn_a_cache, true).await;
    send_health_probe_on_conn(&conn_b_ucm, false).await;

    // Revoke client_a live via reload_allowed_peers (zero downtime for client_b).
    srv.reload_allowed_peers(peer_set(&[client_b_id]))
        .expect("live reload_allowed_peers");

    // BOTH persistent connections of client_a MUST close immediately with code 4!
    let close_ucm = tokio::time::timeout(Duration::from_secs(2), conn_a_ucm.closed())
        .await
        .expect("client_a UCM connection must close immediately on revocation");
    let close_cache = tokio::time::timeout(Duration::from_secs(2), conn_a_cache.closed())
        .await
        .expect("client_a cache connection must close immediately on revocation");
    assert!(
        close_ucm
            .to_string()
            .contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED} on UCM conn close, got: {close_ucm}"
    );
    assert!(
        close_cache
            .to_string()
            .contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED} on cache conn close, got: {close_cache}"
    );

    // client_b remains live with zero downtime!
    send_health_probe_on_conn(&conn_b_ucm, false).await;
    assert!(srv.rejected_unauthorized_peers() >= 2);

    // Verify reload_access_policy also works live and enforces subset invariant.
    srv.reload_access_policy(
        peer_set(&[client_b_id]),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_b_id])),
    )
    .expect("live reload_access_policy");
    assert_eq!(srv.push_policy().label(), "allow_authorized_peers");

    ep_a.close().await;
    ep_b.close().await;
    srv_loop.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn pinned_relay_policy_fail_closed_validation_and_bind() {
    let tmp = TempDirGuard::create("pinned-relay");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");

    let pinned_relay: RelayUrl =
        parse_pinned_relay_url("https://relay.onix.internal/").expect("parse pinned relay");
    let foreign_relay: RelayUrl =
        parse_pinned_relay_url("https://evil.relay.example/").expect("parse foreign relay");

    // Non-http(s) relay URLs must fail closed.
    let bad_scheme =
        parse_pinned_relay_url("file:///etc/passwd").expect_err("non-http(s) relay URL must fail");
    assert!(bad_scheme.contains(E_TRANSPORT_ADDR_FORBIDDEN));

    let server_key = SecretKey::generate();
    let client_key = SecretKey::generate();
    let rogue_id = SecretKey::generate().public();
    let server_id = server_key.public();
    let client_id = client_key.public();

    let relay_profile = TransportBindProfile::AuthenticatedRelayBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
        relay_url: pinned_relay.clone(),
    };
    let direct_auth_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // 1. AuthenticatedRelayBind accepts direct IP + pinned relay AND relay-only EndpointAddr!
    let direct_plus_pinned = EndpointAddr::new(server_id)
        .with_ip_addr(SocketAddr::from((Ipv4Addr::new(192, 168, 1, 132), 9441)))
        .with_relay_url(pinned_relay.clone());
    validate_peer_addr_for_profile(&direct_plus_pinned, &relay_profile)
        .expect("direct IP + pinned relay must be accepted");

    let relay_only_pinned = EndpointAddr::new(server_id).with_relay_url(pinned_relay.clone());
    validate_peer_addr_for_profile(&relay_only_pinned, &relay_profile)
        .expect("relay-only pinned EndpointAddr must be accepted");

    // IrohFleetRegistry::resolve_peer_by_id falls back to relay-only when peer is not in LAN list.
    let empty_reg = IrohFleetRegistry::from_json_bytes(br#"{"peers":[]}"#).expect("empty fleet");
    let resolved_relay_only = empty_reg
        .resolve_peer_by_id(server_id, 9441, Some(&pinned_relay))
        .expect("resolve_peer_by_id relay fallback");
    assert_eq!(resolved_relay_only, relay_only_pinned);
    validate_peer_addr_for_profile(&resolved_relay_only, &relay_profile)
        .expect("resolved relay-only addr passes validation");

    // 2. AuthenticatedRelayBind rejects ANY foreign/untrusted relay URL with E_TRANSPORT_ADDR_FORBIDDEN!
    let foreign_only = EndpointAddr::new(server_id).with_relay_url(foreign_relay.clone());
    let err_foreign_only = validate_peer_addr_for_profile(&foreign_only, &relay_profile)
        .expect_err("foreign relay-only must fail");
    assert!(
        err_foreign_only
            .to_string()
            .contains(E_TRANSPORT_ADDR_FORBIDDEN),
        "expected {E_TRANSPORT_ADDR_FORBIDDEN}, got: {err_foreign_only}"
    );

    let mixed_foreign = EndpointAddr::new(server_id)
        .with_ip_addr(SocketAddr::from((Ipv4Addr::new(192, 168, 1, 132), 9441)))
        .with_relay_url(pinned_relay.clone())
        .with_relay_url(foreign_relay);
    let err_mixed = validate_peer_addr_for_profile(&mixed_foreign, &relay_profile)
        .expect_err("mixed pinned + foreign relay must fail");
    assert!(err_mixed.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN));

    // 3. Unauthorized peer or empty addrs still fail closed under AuthenticatedRelayBind.
    let rogue_relay_addr = EndpointAddr::new(rogue_id).with_relay_url(pinned_relay.clone());
    let err_rogue = validate_peer_addr_for_profile(&rogue_relay_addr, &relay_profile)
        .expect_err("rogue peer must fail");
    assert!(err_rogue
        .to_string()
        .contains(E_TRANSPORT_PEER_UNAUTHORIZED));

    let empty_addr = EndpointAddr::new(server_id);
    let err_empty = validate_peer_addr_for_profile(&empty_addr, &relay_profile)
        .expect_err("empty addrs must fail");
    assert!(err_empty.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN));

    // 4. AuthenticatedBind (no relay) and LoopbackOnly MUST still refuse ALL relay URLs!
    let err_auth_relay = validate_peer_addr_for_profile(&relay_only_pinned, &direct_auth_profile)
        .expect_err("AuthenticatedBind must refuse relay URLs");
    assert!(err_auth_relay
        .to_string()
        .contains(E_TRANSPORT_ADDR_FORBIDDEN));

    let err_lo_relay =
        validate_peer_addr_for_profile(&relay_only_pinned, &TransportBindProfile::LoopbackOnly)
            .expect_err("LoopbackOnly must refuse relay URLs");
    assert!(err_lo_relay
        .to_string()
        .contains(E_TRANSPORT_ADDR_FORBIDDEN));

    // 5. Missing secret key or `--relay-url` without `--bind-addr` fails with E_TRANSPORT_AUTH_REQUIRED.
    let err_no_key =
        validate_bind_profile(&relay_profile, false).expect_err("missing key must fail");
    assert!(err_no_key.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));

    let err_cli_no_bind = parse_bind_profile_flags_with_relay(
        None,
        SecretKeyPresence::Present,
        peer_set(&[server_id]),
        Some("https://relay.onix.internal/"),
    )
    .expect_err("--relay-url without --bind-addr must fail");
    assert!(err_cli_no_bind.contains(E_TRANSPORT_AUTH_REQUIRED));

    // 6. Real endpoint bind under AuthenticatedRelayBind configures custom RelayMap and serves LAN QUIC.
    let srv_relay_profile = TransportBindProfile::AuthenticatedRelayBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_id]),
        relay_url: pinned_relay.clone(),
    };
    let server = IrohUcmMultiplexServer::bind_with_profile(
        store_dir,
        UcmPushPolicy::ReadOnly,
        Some(server_key),
        srv_relay_profile,
    )
    .await
    .expect("bind multiplex server with AuthenticatedRelayBind");
    assert_eq!(server.bind_profile().label(), "authenticated_relay_bind");
    assert_eq!(server.bind_profile().relay_url(), Some(&pinned_relay));

    let accept_task = server.spawn_accept_loop();
    let srv_ip = *server
        .endpoint_addr()
        .ip_addrs()
        .next()
        .expect("server bound IP");
    let dial_addr = EndpointAddr::new(server_id)
        .with_ip_addr(srv_ip)
        .with_relay_url(pinned_relay.clone());
    let health = ucm_health_over_quic_with_profile(
        dial_addr.clone(),
        Some(client_key.clone()),
        &relay_profile,
    )
    .await
    .expect("health over AuthenticatedRelayBind");
    assert_eq!(health.bind_mode, "authenticated_relay_bind");
    assert_eq!(health.endpoint_id, server_id.to_string());

    let cache_health =
        ucm_cache_health_over_quic_with_profile(dial_addr, Some(client_key), &relay_profile)
            .await
            .expect("cache health over AuthenticatedRelayBind");
    assert_eq!(cache_health.bind_mode, "authenticated_relay_bind");
    assert_eq!(cache_health.endpoint_id, server_id.to_string());

    accept_task.abort();
    server.close().await;
}
