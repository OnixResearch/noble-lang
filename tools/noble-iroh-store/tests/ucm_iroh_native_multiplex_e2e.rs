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
    parse_peer_addr_json_strict, resolve_fleet_client_target, FleetClientPeerInput,
    IrohFleetRegistry, E_FLEET_PEER_NOT_FOUND, E_FLEET_REGISTRY_INVALID,
};
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, parse_bind_profile_flags_with_relay,
    parse_pinned_relay_url, validate_bind_profile, validate_peer_addr_for_profile,
    KeygenOverwriteMode, PinnedRelayUrl, SecretKeyPresence, TransportBindProfile,
    E_TRANSPORT_ADDR_FORBIDDEN, E_TRANSPORT_AUTH_REQUIRED, E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::{LocalOfflineStore, ProofCacheRootLock, ShardedDiskBlobStore};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    sync_proof_cache_over_quic_bao_with_profile, ucm_cache_health_over_quic_with_profile,
    CacheSyncWireRequest, CACHE_SYNC_REQ_KIND, NOBLE_UCM_CACHE_SYNC_ALPN, UCM_CACHE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_multiplex::{
    ComputeCacheWritePolicy, ComputeCacheWriteRule, IrohUcmMultiplexServer, UCM_COMPUTE_ALPN,
};
use noble_iroh_store::ucm_namespace::{
    add_term, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_proof_cache::{
    put_proof_cache_entry, ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_iroh_store::ucm_remote_compute::{
    ucm_compute_eval_over_quic_with_profile, ComputeEvalClientRequest, ComputeWireRequest,
    COMPUTE_EVAL_REQ_KIND, DEFAULT_COMPUTE_ISA_TAG, UCM_COMPUTE_HEALTH_SCHEMA,
};
use noble_iroh_store::ucm_sync::{
    read_ucm_branch_head, ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    ucm_push_over_quic_bao_with_profile, write_ucm_branch_head_cas, UcmBranchName, UcmPushPolicy,
    UcmWireBaoBlob, UcmWireRequest, E_UCM_PUSH_UNAUTHORIZED, NOBLE_UCM_SYNC_ALPN,
    UCM_HEALTH_SCHEMA, UCM_REQ_KIND_CONTROL, UCM_REQ_KIND_PUSH, UCM_RESP_STATUS_ERR,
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
    assert!(
        !allowed.contains(&daemon_mantle_id),
        "mantle_endpoint_id must NOT be admitted for UCM access (H5)"
    );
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

    let mantle_err = reg
        .resolve_peer_by_id(daemon_mantle_id, 9441, None)
        .expect_err("mantle_endpoint_id must NOT resolve for UCM");
    assert!(mantle_err.contains(E_FLEET_PEER_NOT_FOUND));

    let by_id = reg
        .resolve_peer_by_id(client_id, 9441, None)
        .expect("resolve by explicit UCM endpoint_id");
    assert_eq!(by_id.id, client_id);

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
        serde_json::json!([
            "noble-ucm-sync/v1",
            "noble-ucm-cache-sync/v1",
            "noble-ucm-compute/v1"
        ])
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

    let pinned_relay: PinnedRelayUrl =
        parse_pinned_relay_url("https://relay.onix.internal/").expect("parse pinned relay");
    let foreign_relay: PinnedRelayUrl =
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
        .with_relay_url(pinned_relay.as_relay_url().clone());
    validate_peer_addr_for_profile(&direct_plus_pinned, &relay_profile)
        .expect("direct IP + pinned relay must be accepted");

    let relay_only_pinned =
        EndpointAddr::new(server_id).with_relay_url(pinned_relay.as_relay_url().clone());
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
    let foreign_only =
        EndpointAddr::new(server_id).with_relay_url(foreign_relay.as_relay_url().clone());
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
        .with_relay_url(pinned_relay.as_relay_url().clone())
        .with_relay_url(foreign_relay.into_relay_url());
    let err_mixed = validate_peer_addr_for_profile(&mixed_foreign, &relay_profile)
        .expect_err("mixed pinned + foreign relay must fail");
    assert!(err_mixed.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN));

    // 3. Unauthorized peer or empty addrs still fail closed under AuthenticatedRelayBind.
    let rogue_relay_addr =
        EndpointAddr::new(rogue_id).with_relay_url(pinned_relay.as_relay_url().clone());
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
        .with_relay_url(pinned_relay.as_relay_url().clone());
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

#[test]
fn h4_l3_client_peer_pinning_conflict_refusal_oversized_inline_and_cli_help() {
    let tmp = TempDirGuard::create("h4-l3");
    let peer_a = SecretKey::generate().public();
    let peer_b = SecretKey::generate().public();
    let wrong_id = SecretKey::generate().public();

    let fleet_json = serde_json::json!({
        "schema": "onix.iroh-fleet.v1",
        "peers": [
            { "host": "aspen3", "lan_ipv4": "192.168.1.132", "endpoint_id": peer_a.to_string() },
            { "host": "aspen1", "lan_ipv4": "192.168.1.131", "endpoint_id": peer_b.to_string() }
        ]
    });
    let fleet_path = tmp.path().join("fleet.json");
    fs::write(
        &fleet_path,
        serde_json::to_vec_pretty(&fleet_json).expect("serialize fleet"),
    )
    .expect("write fleet");

    // H4.1: Explicit `--allow-peer <WRONG_ID>` with `--fleet-json` + `--peer-host` MUST fail closed!
    let err_wrong_pin = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: None,
            peer_host: Some("aspen3".to_string()),
            peer_id_raw: None,
            fleet_json_path: Some(fleet_path.clone()),
            udp_port: None,
            bind_addr_raw: None,
            has_secret_key: true,
            allowed_peers: peer_set(&[wrong_id]),
            relay_url_raw: None,
        },
        "ucm-health",
    )
    .expect_err("wrong --allow-peer pin must NOT be defeated by --fleet-json");
    assert!(
        err_wrong_pin.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_wrong_pin}"
    );

    // H4.2: Omitting `--allow-peer` with `--fleet-json` pins strictly to `{peer_addr.id}` (not full fleet).
    let resolved = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: None,
            peer_host: Some("aspen3".to_string()),
            peer_id_raw: None,
            fleet_json_path: Some(fleet_path.clone()),
            udp_port: None,
            bind_addr_raw: None,
            has_secret_key: true,
            allowed_peers: BTreeSet::new(),
            relay_url_raw: None,
        },
        "ucm-health",
    )
    .expect("fleet host resolution must succeed");
    assert_eq!(resolved.peer_addr().id, peer_a);
    assert!(resolved.bind_profile().allows_peer(&peer_a));
    assert!(
        !resolved.bind_profile().allows_peer(&peer_b),
        "client target pin must NOT admit unrelated fleet peer"
    );

    // H4.3: `--fleet-json` combined with `--peer-addr-json` rejected.
    let inline_addr = serde_json::to_string(
        &EndpointAddr::new(peer_a).with_ip_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 9441))),
    )
    .expect("encode inline addr");
    let err_fleet_and_json = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: Some(inline_addr.clone()),
            peer_host: None,
            peer_id_raw: None,
            fleet_json_path: Some(fleet_path),
            udp_port: None,
            bind_addr_raw: None,
            has_secret_key: true,
            allowed_peers: BTreeSet::new(),
            relay_url_raw: None,
        },
        "ucm-pull",
    )
    .expect_err("--fleet-json + --peer-addr-json must fail");
    assert!(
        err_fleet_and_json.contains("conflicting flags"),
        "expected conflict error, got: {err_fleet_and_json}"
    );

    // H4.4: `--port` combined with `--peer-addr-json` rejected.
    let err_port_and_json = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: Some(inline_addr),
            peer_host: None,
            peer_id_raw: None,
            fleet_json_path: None,
            udp_port: Some(9441),
            bind_addr_raw: None,
            has_secret_key: false,
            allowed_peers: BTreeSet::new(),
            relay_url_raw: None,
        },
        "ucm-pull",
    )
    .expect_err("--port + --peer-addr-json must fail");
    assert!(
        err_port_and_json.contains("conflicting flags"),
        "expected conflict error, got: {err_port_and_json}"
    );

    // H4.5: `--port` combined with relay-only `--peer <ID> --relay-url <URL>` (no `--fleet-json`) rejected.
    let err_port_relay_only = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: None,
            peer_host: None,
            peer_id_raw: Some(peer_a.to_string()),
            fleet_json_path: None,
            udp_port: Some(9441),
            bind_addr_raw: None,
            has_secret_key: true,
            allowed_peers: peer_set(&[peer_a]),
            relay_url_raw: Some("https://relay.onix.internal/".to_string()),
        },
        "ucm-pull",
    )
    .expect_err("--port + relay-only --peer must fail");
    assert!(
        err_port_relay_only.contains("conflicting flags"),
        "expected conflict error, got: {err_port_relay_only}"
    );

    // L3.1: Oversized inline `--peer-addr-json` (> 64 KiB) rejected.
    let oversized_inline = format!("{{{}}}", " ".repeat(70 * 1024));
    let err_oversized = parse_peer_addr_json_strict(&oversized_inline)
        .expect_err("oversized inline --peer-addr-json must fail");
    assert!(
        err_oversized.contains("exceeds cap"),
        "expected cap error, got: {err_oversized}"
    );

    // L3.2: `ucm-pull --help` and `ucm-push --help` exit 0.
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    for sub in ["ucm-pull", "ucm-push"] {
        let out = Command::new(bin)
            .args([sub, "--help"])
            .output()
            .expect("run subcommand --help");
        assert!(
            out.status.success(),
            "`{sub} --help` must exit 0, stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains(sub),
            "`{sub} --help` usage must mention `{sub}`, got: {stdout}"
        );
    }
}

#[test]
fn h5_m4_daemon_self_exclusion_strict_ucm_id_duplicates_and_no_loopback_degrade() {
    let tmp = TempDirGuard::create("h5-m4");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let (daemon_key_path, daemon_key) = write_key_file(tmp.path(), "daemon.key");
    let daemon_id = daemon_key.public();
    let other_id = SecretKey::generate().public();
    let kiln_only_id = SecretKey::generate().public();
    let mantle_only_id = SecretKey::generate().public();

    // H5.1: `kiln_endpoint_id` and `mantle_endpoint_id` are informational only — NOT admitted for UCM.
    let cross_svc_json = serde_json::json!({
        "peers": [
            {
                "host": "aspen3",
                "lan_ipv4": "192.168.1.132",
                "endpoint_id": daemon_id.to_string(),
                "kiln_endpoint_id": kiln_only_id.to_string(),
                "mantle_endpoint_id": mantle_only_id.to_string()
            },
            {
                "host": "kiln-only-box",
                "lan_ipv4": "192.168.1.133",
                "kiln_endpoint_id": other_id.to_string()
            }
        ]
    });
    let reg = IrohFleetRegistry::from_json_bytes(
        &serde_json::to_vec(&cross_svc_json).expect("serialize cross-svc"),
    )
    .expect("cross-svc fleet parses cleanly");
    let ucm_ids = reg.all_allowed_endpoint_ids();
    assert_eq!(ucm_ids, peer_set(&[daemon_id]));
    assert!(!ucm_ids.contains(&kiln_only_id));
    assert!(!ucm_ids.contains(&mantle_only_id));
    assert!(!ucm_ids.contains(&other_id));
    let no_ucm_err = reg
        .resolve_peer_by_host("kiln-only-box", 9441, None)
        .expect_err("peer without explicit endpoint_id must not resolve for UCM");
    assert!(no_ucm_err.contains(E_FLEET_REGISTRY_INVALID));

    // M4.1: Duplicate EndpointId across distinct hosts rejected.
    let dup_id_json = serde_json::json!({
        "peers": [
            { "host": "aspen1", "lan_ipv4": "192.168.1.131", "endpoint_id": daemon_id.to_string() },
            { "host": "aspen2", "lan_ipv4": "192.168.1.132", "endpoint_id": daemon_id.to_string() }
        ]
    });
    let dup_id_err = IrohFleetRegistry::from_json_bytes(
        &serde_json::to_vec(&dup_id_json).expect("serialize dup id"),
    )
    .expect_err("duplicate EndpointId across hosts must fail");
    assert!(dup_id_err.contains(E_FLEET_REGISTRY_INVALID));

    // M4.2: Case-variant duplicate hostnames (`aspen3` vs `ASPEN3`) rejected.
    let dup_case_json = serde_json::json!({
        "peers": [
            { "host": "aspen3", "lan_ipv4": "192.168.1.132", "endpoint_id": daemon_id.to_string() },
            { "host": "ASPEN3", "lan_ipv4": "192.168.1.133", "endpoint_id": other_id.to_string() }
        ]
    });
    let dup_case_err = IrohFleetRegistry::from_json_bytes(
        &serde_json::to_vec(&dup_case_json).expect("serialize dup case"),
    )
    .expect_err("case-variant duplicate hostnames must fail");
    assert!(dup_case_err.contains(E_FLEET_REGISTRY_INVALID));

    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");

    // H5.2: `ucm-daemon` excludes its own EndpointId -> self-only fleet.json fails closed!
    let self_only_path = tmp.path().join("self-only-fleet.json");
    let self_only_json = serde_json::json!({
        "peers": [
            { "host": "aspen3", "lan_ipv4": "127.0.0.1", "endpoint_id": daemon_id.to_string() }
        ]
    });
    fs::write(
        &self_only_path,
        serde_json::to_vec(&self_only_json).expect("serialize self-only"),
    )
    .expect("write self-only fleet");
    let self_only_out = Command::new(bin)
        .args([
            "ucm-daemon",
            "--store-dir",
            store_dir.to_str().expect("store"),
            "--bind-addr",
            "127.0.0.1:0",
            "--secret-key-file",
            daemon_key_path.to_str().expect("key"),
            "--fleet-json",
            self_only_path.to_str().expect("self-only"),
        ])
        .output()
        .expect("run self-only ucm-daemon");
    assert!(
        !self_only_out.status.success(),
        "self-only fleet.json MUST fail closed after excluding self"
    );
    let self_only_stderr = String::from_utf8_lossy(&self_only_out.stderr);
    assert!(
        self_only_stderr.contains(E_TRANSPORT_AUTH_REQUIRED),
        "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {self_only_stderr}"
    );

    // M4.3: `ucm-daemon --fleet-json empty.json` WITHOUT `--bind-addr` fails closed (NEVER degrades to LoopbackOnly!).
    let empty_fleet_path = tmp.path().join("empty-fleet.json");
    fs::write(&empty_fleet_path, br#"{"peers":[]}"#).expect("write empty fleet");
    let empty_out = Command::new(bin)
        .args([
            "ucm-daemon",
            "--store-dir",
            store_dir.to_str().expect("store"),
            "--fleet-json",
            empty_fleet_path.to_str().expect("empty fleet"),
        ])
        .output()
        .expect("run ucm-daemon --fleet-json empty.json without --bind-addr");
    assert!(
        !empty_out.status.success(),
        "ucm-daemon --fleet-json without --bind-addr MUST fail closed"
    );
    let empty_stderr = String::from_utf8_lossy(&empty_out.stderr);
    assert!(
        empty_stderr.contains(E_TRANSPORT_AUTH_REQUIRED),
        "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {empty_stderr}"
    );
}

#[test]
fn m3_l5_pinned_relay_url_strict_validation_and_link_local_ip_rejection() {
    let invalid_relays = [
        "http://relay.onix.internal/",
        "https://user:pass@relay.onix.internal/",
        "https://user@relay.onix.internal/",
        "https://relay.onix.internal/?token=secret",
        "https://relay.onix.internal/#frag",
        "https://0.0.0.0/",
        "https://[::]/",
        "https://169.254.169.254/",
        "https://[fe80::1]/",
        "https://224.0.0.1/",
        "https://255.255.255.255/",
        "https://use1-1.relay.n0.iroh-canary.iroh.link/",
        "https://iroh.network/",
        "https://eu.relay.iroh.network/",
        "https://iroh.link/",
        "https://n0.computer/",
        "https://relay.n0.computer./",
    ];
    for raw in invalid_relays {
        let err = PinnedRelayUrl::parse(raw)
            .expect_err(&format!("PinnedRelayUrl::parse must reject `{raw}`"));
        assert!(
            err.contains(E_TRANSPORT_ADDR_FORBIDDEN),
            "expected {E_TRANSPORT_ADDR_FORBIDDEN} for `{raw}`, got: {err}"
        );
    }

    // Explicit loopback plaintext http:// is allowed.
    for lo in [
        "http://127.0.0.1:3340/",
        "http://[::1]:3340/",
        "http://localhost:3340/",
    ] {
        let _ = PinnedRelayUrl::parse(lo)
            .expect(&format!("explicit loopback http relay `{lo}` must succeed"));
    }

    // L5: Trailing DNS root dot normalization.
    let with_dot =
        PinnedRelayUrl::parse("https://relay.onix.internal./").expect("parse trailing dot relay");
    let without_dot =
        PinnedRelayUrl::parse("https://relay.onix.internal/").expect("parse canonical relay");
    assert_eq!(with_dot, without_dot);

    let peer_id = SecretKey::generate().public();
    let profile = TransportBindProfile::AuthenticatedRelayBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[peer_id]),
        relay_url: without_dot,
    };
    let dot_raw_url: RelayUrl = "https://relay.onix.internal./"
        .parse()
        .expect("raw trailing-dot RelayUrl");
    let peer_with_dot_relay = EndpointAddr::new(peer_id).with_relay_url(dot_raw_url);
    validate_peer_addr_for_profile(&peer_with_dot_relay, &profile)
        .expect("trailing DNS root dot must match pinned relay URL");

    // Link-local IPv4 and IPv6 rejected in validate_peer_addr_for_profile.
    let auth_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[peer_id]),
    };
    let ll_v4 = EndpointAddr::new(peer_id)
        .with_ip_addr(SocketAddr::from((Ipv4Addr::new(169, 254, 169, 254), 9441)));
    let err_v4 = validate_peer_addr_for_profile(&ll_v4, &auth_profile)
        .expect_err("link-local IPv4 must fail");
    assert!(err_v4.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN));

    let ll_v6 = EndpointAddr::new(peer_id).with_ip_addr(SocketAddr::from((
        std::net::Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 1),
        9441,
    )));
    let err_v6 = validate_peer_addr_for_profile(&ll_v6, &auth_profile)
        .expect_err("link-local IPv6 must fail");
    assert!(err_v6.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN));
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn m2_l4_live_revocation_cancels_inflight_and_blocks_late_push_branch_commit() {
    let tmp = TempDirGuard::create("m2-live-push-revoke");
    let server_store = tmp.path().join("server-store");
    let client_store = tmp.path().join("client-store");
    fs::create_dir_all(&server_store).expect("mkdir server");
    fs::create_dir_all(&client_store).expect("mkdir client");

    let (gen1_head, _) = seed_ucm_branch_gen1(&server_store);
    let _ = seed_ucm_branch_gen1(&client_store);
    let gen2_head = commit_ucm_branch_gen2(&client_store, &gen1_head);

    // Build a valid gen2 PushBranch wire frame from client_store.
    let c_store = LocalOfflineStore::open(client_store.clone()).expect("open client store");
    let snap2_raw = c_store
        .get_blob(&gen2_head)
        .expect("get gen2")
        .expect("gen2 present");
    let snap2 = NamespaceSnapshot::decode_wire(&snap2_raw).expect("decode snap2");
    let mut blobs_wire = vec![UcmWireBaoBlob {
        digest_hex: gen2_head.to_hex(),
        bao_json: serde_json::to_string(
            &noble_iroh_store::bao_stream_verify::encode_bao_stream(&snap2_raw).expect("bao snap2"),
        )
        .expect("bao json snap2"),
    }];
    for binding in snap2.terms.values() {
        let raw = c_store
            .get_blob(&binding.dag_blob)
            .expect("get dag")
            .expect("dag present");
        let bao = noble_iroh_store::bao_stream_verify::encode_bao_stream(&raw).expect("bao dag");
        blobs_wire.push(UcmWireBaoBlob {
            digest_hex: binding.dag_blob.to_hex(),
            bao_json: serde_json::to_string(&bao).expect("bao json dag"),
        });
    }
    let push_req = UcmWireRequest::PushBranch {
        branch: "main".to_string(),
        head_digest_hex: gen2_head.to_hex(),
        blobs: blobs_wire,
    };
    let payload = serde_json::to_vec(&push_req).expect("encode push req");
    let len_u32 = u32::try_from(payload.len()).expect("len u32");
    let mut frame = Vec::with_capacity(5 + payload.len());
    frame.push(UCM_REQ_KIND_PUSH);
    frame.extend_from_slice(&len_u32.to_be_bytes());
    frame.extend_from_slice(&payload);
    let split_at = 5 + (payload.len() / 2);

    let server_key = SecretKey::generate();
    let client_a_key = SecretKey::generate();
    let client_b_key = SecretKey::generate();
    let client_a_id = client_a_key.public();
    let client_b_id = client_b_key.public();

    let server_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[client_a_id, client_b_id]),
    };
    let server = IrohUcmMultiplexServer::bind_with_profile(
        server_store.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_a_id, client_b_id])),
        Some(server_key),
        server_profile,
    )
    .await
    .expect("bind multiplex server");
    let server_addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();

    let ep_a = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("ep_a bind_addr")
        .secret_key(client_a_key)
        .bind()
        .await
        .expect("ep_a bind");

    // Case 1: Push-only revocation mid-stream (client_a stays in allowed_peers, push revoked -> ReadOnly).
    // Server has already passed initial `acquire_push_permit_if_needed`; under-lock re-verify MUST reject!
    let conn_1 = ep_a
        .connect(server_addr.clone(), NOBLE_UCM_SYNC_ALPN)
        .await
        .expect("connect 1");
    let (mut send_1, mut recv_1) = conn_1.open_bi().await.expect("open bi 1");
    send_1
        .write_all(&frame[..split_at])
        .await
        .expect("write first half");
    tokio::time::sleep(Duration::from_millis(60)).await;

    server
        .reload_access_policy(
            peer_set(&[client_a_id, client_b_id]),
            UcmPushPolicy::ReadOnly,
        )
        .expect("demote to ReadOnly");
    send_1
        .write_all(&frame[split_at..])
        .await
        .expect("write second half");
    send_1.finish().expect("finish send 1");

    let resp_1 = recv_1.read_to_end(64 * 1024).await.expect("read resp 1");
    assert!(resp_1.len() > 5, "expected framed error response");
    assert_eq!(resp_1[0], UCM_RESP_STATUS_ERR);
    let err_text = String::from_utf8_lossy(&resp_1[5..]);
    assert!(
        err_text.contains(E_UCM_PUSH_UNAUTHORIZED),
        "expected {E_UCM_PUSH_UNAUTHORIZED}, got: {err_text}"
    );
    let branch = UcmBranchName::parse("main").expect("branch");
    assert_eq!(
        read_ucm_branch_head(&server_store, &branch).expect("read head after push revoke"),
        Some(gen1_head.clone()),
        "revoked push MUST NOT advance branch head"
    );

    // Case 2: Full peer revocation mid-stream flips conn_revoked and kills in-flight PushBranch.
    server
        .reload_access_policy(
            peer_set(&[client_a_id, client_b_id]),
            UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_a_id, client_b_id])),
        )
        .expect("re-enable push");
    let (mut send_2, mut recv_2) = conn_1.open_bi().await.expect("open bi 2");
    send_2
        .write_all(&frame[..split_at])
        .await
        .expect("write first half 2");
    tokio::time::sleep(Duration::from_millis(60)).await;

    // Revoke client_a completely across BOTH ALPNs (single shared allowlist lock — L4).
    server
        .reload_access_policy(
            peer_set(&[client_b_id]),
            UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[client_b_id])),
        )
        .expect("revoke client_a completely");
    assert_eq!(server.ucm_metrics_snapshot().allowed_peer_count, 1);
    assert_eq!(server.cache_metrics_snapshot().allowed_peer_count, 1);

    let close_err = tokio::time::timeout(Duration::from_secs(2), conn_1.closed())
        .await
        .expect("revoked conn must close immediately");
    assert!(close_err
        .to_string()
        .contains(E_TRANSPORT_PEER_UNAUTHORIZED));
    let _ = send_2.write_all(&frame[split_at..]).await;
    let _ = send_2.finish();
    let _ = recv_2.read_to_end(64 * 1024).await;

    tokio::time::sleep(Duration::from_millis(50)).await;
    assert_eq!(
        read_ucm_branch_head(&server_store, &branch).expect("read head after full revoke"),
        Some(gen1_head),
        "fully revoked in-flight PushBranch MUST NOT advance branch head"
    );

    ep_a.close().await;
    accept_task.abort();
    server.close().await;
}

async fn send_compute_health_probe_on_conn(conn: &iroh::endpoint::Connection) {
    let (mut send, mut recv) = conn.open_bi().await.expect("open compute health bi-stream");
    let payload =
        serde_json::to_vec(&ComputeWireRequest::GetHealth).expect("encode compute health");
    let len = u32::try_from(payload.len()).expect("len u32");
    let mut frame = Vec::with_capacity(5 + payload.len());
    frame.push(COMPUTE_EVAL_REQ_KIND);
    frame.extend_from_slice(&len.to_be_bytes());
    frame.extend_from_slice(&payload);
    send.write_all(&frame)
        .await
        .expect("write compute health req");
    send.finish().expect("finish compute health req");
    let resp = recv
        .read_to_end(64 * 1024)
        .await
        .expect("read compute health resp");
    assert!(resp.len() > 5, "expected framed compute health response");
    assert_eq!(resp[0], 0x00, "expected OK compute health status");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn track2_three_alpns_fleet_compute_memoized_cache_and_fleet_cli_pins() {
    let tmp = TempDirGuard::create("track2-compute-fleet");
    let daemon_store = tmp.path().join("daemon-store");
    let client_a_store = tmp.path().join("client-a-store");
    let client_b_store = tmp.path().join("client-b-store");
    fs::create_dir_all(&daemon_store).expect("mkdir daemon store");
    fs::create_dir_all(&client_a_store).expect("mkdir client-a store");
    fs::create_dir_all(&client_b_store).expect("mkdir client-b store");

    let (_gen1_head, snap1) = seed_ucm_branch_gen1(&daemon_store);
    let add_binding = snap1.terms.get("mpx.add").expect("mpx.add binding");
    let hash_prefix = format!("#{}", &add_binding.dag_root.to_hex()[..12]);

    let (daemon_key_path, daemon_key) = write_key_file(tmp.path(), "daemon.key");
    let (client_a_key_path, client_a_key) = write_key_file(tmp.path(), "client-a.key");
    let (client_b_key_path, client_b_key) = write_key_file(tmp.path(), "client-b.key");
    let (rogue_key_path, rogue_key) = write_key_file(tmp.path(), "rogue.key");

    let daemon_id = daemon_key.public();
    let client_a_id = client_a_key.public();
    let client_b_id = client_b_key.public();
    let rogue_id = rogue_key.public();

    let fleet_json = serde_json::json!({
        "schema": "onix.iroh-fleet.v1",
        "host": "aspen3-sim",
        "peers": [
            { "host": "aspen3-sim", "lan_ipv4": "127.0.0.1", "endpoint_id": daemon_id.to_string() },
            { "host": "aspen1-sim", "lan_ipv4": "127.0.0.1", "endpoint_id": client_a_id.to_string() },
            { "host": "aspen2-sim", "lan_ipv4": "127.0.0.1", "endpoint_id": client_b_id.to_string() }
        ]
    });
    let fleet_path = tmp.path().join("iroh-fleet.json");
    fs::write(
        &fleet_path,
        serde_json::to_vec_pretty(&fleet_json).expect("serialize fleet"),
    )
    .expect("write fleet");

    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let mut daemon_child = ChildGuard(
        Command::new(bin)
            .args([
                "ucm-daemon",
                "--store-dir",
                daemon_store.to_str().expect("daemon store"),
                "--bind-addr",
                "127.0.0.1:0",
                "--secret-key-file",
                daemon_key_path.to_str().expect("daemon key"),
                "--fleet-json",
                fleet_path.to_str().expect("fleet"),
                "--allow-cache-write",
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
        .expect("read banner line");
    let banner: serde_json::Value =
        serde_json::from_str(banner_line.trim()).expect("parse banner json");
    assert_eq!(
        banner["alpns"],
        serde_json::json!([
            "noble-ucm-sync/v1",
            "noble-ucm-cache-sync/v1",
            "noble-ucm-compute/v1"
        ])
    );
    assert_eq!(banner["push_policy"], "read_only");
    assert_eq!(banner["compute_cache_write_policy"], "allow_cache_write");
    assert_eq!(banner["execution_admitted"], false);

    let daemon_addr: EndpointAddr =
        serde_json::from_value(banner["endpoint_addr"].clone()).expect("parse banner addr");
    let port_str = daemon_addr
        .ip_addrs()
        .next()
        .expect("daemon bound UDP port")
        .port()
        .to_string();

    // 1. ALL 3 ALPN health checks hit ONE EndpointId / ONE UDP port.
    let compute_h = Command::new(bin)
        .args([
            "ucm-health",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_a_key_path.to_str().expect("client-a key"),
            "--compute-server",
            "--json",
        ])
        .output()
        .expect("run ucm-health --compute-server");
    assert!(
        compute_h.status.success(),
        "ucm-health --compute-server failed: {}",
        String::from_utf8_lossy(&compute_h.stderr)
    );
    let compute_h_json: serde_json::Value =
        serde_json::from_slice(&compute_h.stdout).expect("parse compute health json");
    assert_eq!(compute_h_json["schema"], UCM_COMPUTE_HEALTH_SCHEMA);
    assert_eq!(compute_h_json["service"], "ucm-compute");
    assert_eq!(compute_h_json["endpoint_id"], daemon_id.to_string());
    assert_eq!(compute_h_json["bind_mode"], "authenticated_bind");
    assert_eq!(compute_h_json["allowed_peer_count"], 2);

    // 2. Cold `ucm-compute` call from Peer A -> cache miss + exact result + NPC1 persisted.
    let cold_out = Command::new(bin)
        .args([
            "ucm-compute",
            "--term",
            "mpx.add",
            "--args",
            "19,23",
            "--branch",
            "main",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_a_key_path.to_str().expect("client-a key"),
            "--json",
        ])
        .output()
        .expect("run cold ucm-compute");
    assert!(
        cold_out.status.success(),
        "cold ucm-compute failed: {}",
        String::from_utf8_lossy(&cold_out.stderr)
    );
    let cold_json: serde_json::Value =
        serde_json::from_slice(&cold_out.stdout).expect("parse cold compute json");
    assert_eq!(cold_json["ok"], true);
    assert_eq!(cold_json["cache_hit"], false);
    assert_eq!(cold_json["cache_written"], true);
    assert_eq!(cold_json["return_value"], 42);
    assert_eq!(cold_json["dag_root"], add_binding.dag_root.to_hex());
    assert_eq!(cold_json["execution_admitted"], false);
    let cold_digest = cold_json["output_digest"]
        .as_str()
        .expect("cold output_digest")
        .to_string();
    let cold_cache_root = cold_json["cache_root"]
        .as_str()
        .expect("cold cache_root")
        .to_string();

    // 3. 2nd `ucm-compute` call from DIFFERENT authorized fleet peer (Peer B) -> O(1) cache_hit!
    let warm_out = Command::new(bin)
        .args([
            "ucm-compute",
            "--term",
            "mpx.add",
            "--args",
            "19,23",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_b_key_path.to_str().expect("client-b key"),
            "--json",
        ])
        .output()
        .expect("run warm ucm-compute from peer B");
    assert!(
        warm_out.status.success(),
        "warm ucm-compute failed: {}",
        String::from_utf8_lossy(&warm_out.stderr)
    );
    let warm_json: serde_json::Value =
        serde_json::from_slice(&warm_out.stdout).expect("parse warm compute json");
    assert_eq!(warm_json["ok"], true);
    assert_eq!(warm_json["cache_hit"], true);
    assert_eq!(warm_json["cache_written"], false);
    assert_eq!(warm_json["return_value"], 42);
    assert_eq!(warm_json["output_digest"], cold_digest);
    assert_eq!(warm_json["dag_root"], add_binding.dag_root.to_hex());
    assert_eq!(warm_json["cache_root"], cold_cache_root);
    assert_eq!(warm_json["execution_admitted"], false);

    // 3b. `#hash` selector hits the exact same NPC1 cache entry in O(1).
    let hash_hit_out = Command::new(bin)
        .args([
            "ucm-compute",
            "--term",
            &hash_prefix,
            "--args",
            "19,23",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_b_key_path.to_str().expect("client-b key"),
            "--json",
        ])
        .output()
        .expect("run #hash ucm-compute");
    assert!(hash_hit_out.status.success());
    let hash_hit_json: serde_json::Value =
        serde_json::from_slice(&hash_hit_out.stdout).expect("parse #hash compute json");
    assert_eq!(hash_hit_json["cache_hit"], true);
    assert_eq!(hash_hit_json["output_digest"], cold_digest);

    // 3c. Distinct args (100,250) compute fresh without colliding with (19,23).
    let other_args_out = Command::new(bin)
        .args([
            "ucm-compute",
            "--term",
            "mpx.add",
            "--args",
            "100,250",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_b_key_path.to_str().expect("client-b key"),
            "--json",
        ])
        .output()
        .expect("run distinct args ucm-compute");
    assert!(other_args_out.status.success());
    let other_args_json: serde_json::Value =
        serde_json::from_slice(&other_args_out.stdout).expect("parse distinct args json");
    assert_eq!(other_args_json["cache_hit"], false);
    assert_eq!(other_args_json["cache_written"], true);
    assert_eq!(other_args_json["return_value"], 350);
    assert_ne!(other_args_json["output_digest"], cold_digest);
    let latest_cache_root = other_args_json["cache_root"]
        .as_str()
        .expect("latest cache_root")
        .to_string();

    // 3d. Health metrics confirm cache_hits=2, cache_misses=2 on noble-ucm-compute/v1.
    let compute_h2 = Command::new(bin)
        .args([
            "ucm-health",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_a_key_path.to_str().expect("client-a key"),
            "--compute-server",
            "--json",
        ])
        .output()
        .expect("run 2nd compute health");
    assert!(compute_h2.status.success());
    let compute_h2_json: serde_json::Value =
        serde_json::from_slice(&compute_h2.stdout).expect("parse 2nd compute health");
    assert_eq!(compute_h2_json["cache_hits"], 2);
    assert_eq!(compute_h2_json["cache_misses"], 2);

    // 3e. Peer B can sync the newly cached NPC1 compute entries over noble-ucm-cache-sync/v1!
    let cache_sync_out = Command::new(bin)
        .args([
            "ucm-cache-sync",
            "pull",
            "--store-dir",
            client_b_store.to_str().expect("client-b store"),
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_b_key_path.to_str().expect("client-b key"),
        ])
        .output()
        .expect("sync compute NPC1 entries via ucm-cache-sync");
    assert!(
        cache_sync_out.status.success(),
        "ucm-cache-sync pull failed: {}",
        String::from_utf8_lossy(&cache_sync_out.stderr)
    );
    let cache_sync_json: serde_json::Value =
        serde_json::from_slice(&cache_sync_out.stdout).expect("parse cache sync json");
    assert_eq!(cache_sync_json["new_cache_root"], latest_cache_root);

    // 4. `ucm-remote-exec` & `ucm-remote-compute` dial cleanly via `--fleet-json --peer-host`
    //    (ZERO `--peer-addr-json`!) AND fail closed on wrong `--allow-peer` pin!
    let rexec_out = Command::new(bin)
        .args([
            "ucm-remote-exec",
            "--store-dir",
            client_a_store.to_str().expect("client-a store"),
            "--term",
            "mpx.add",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_a_key_path.to_str().expect("client-a key"),
        ])
        .output()
        .expect("run fleet ucm-remote-exec");
    assert!(
        rexec_out.status.success(),
        "fleet ucm-remote-exec failed: {}",
        String::from_utf8_lossy(&rexec_out.stderr)
    );
    let rexec_json: serde_json::Value =
        serde_json::from_slice(&rexec_out.stdout).expect("parse ucm-remote-exec json");
    assert_eq!(rexec_json["bind_profile"], "authenticated_bind");
    assert_eq!(rexec_json["closure_verified"], true);
    assert_eq!(rexec_json["execution_admitted"], false);

    let rcomp_store = tmp.path().join("client-b-rcomp-store");
    fs::create_dir_all(&rcomp_store).expect("mkdir client-b rcomp store");
    let rcomp_out = Command::new(bin)
        .args([
            "ucm-remote-compute",
            "--store-dir",
            rcomp_store.to_str().expect("client-b rcomp store"),
            "--term",
            "mpx.add",
            "--verify-only",
            "--fleet-json",
            fleet_path.to_str().expect("fleet"),
            "--peer-host",
            "aspen3-sim",
            "--port",
            &port_str,
            "--secret-key-file",
            client_b_key_path.to_str().expect("client-b key"),
        ])
        .output()
        .expect("run fleet ucm-remote-compute");
    assert!(
        rcomp_out.status.success(),
        "fleet ucm-remote-compute failed: {}",
        String::from_utf8_lossy(&rcomp_out.stderr)
    );
    let rcomp_json: serde_json::Value =
        serde_json::from_slice(&rcomp_out.stdout).expect("parse ucm-remote-compute json");
    assert_eq!(rcomp_json["bind_profile"], "authenticated_bind");
    assert_eq!(rcomp_json["closure_verified"], true);
    assert_eq!(rcomp_json["gate17_rx_admitted"], false);
    assert_eq!(rcomp_json["execution_admitted"], false);

    // Wrong `--allow-peer` pin MUST fail closed on BOTH `ucm-remote-exec` and `ucm-remote-compute`!
    for sub in ["ucm-remote-exec", "ucm-remote-compute"] {
        let bad_pin = Command::new(bin)
            .args([
                sub,
                "--store-dir",
                client_a_store.to_str().expect("client-a store"),
                "--term",
                "mpx.add",
                "--fleet-json",
                fleet_path.to_str().expect("fleet"),
                "--peer-host",
                "aspen3-sim",
                "--port",
                &port_str,
                "--allow-peer",
                &rogue_id.to_string(),
                "--secret-key-file",
                client_a_key_path.to_str().expect("client-a key"),
            ])
            .output()
            .expect("run wrong-pin fleet cli");
        assert!(!bad_pin.status.success(), "{sub} wrong pin must fail");
        let stderr = String::from_utf8_lossy(&bad_pin.stderr);
        assert!(
            stderr.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
            "{sub} expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {stderr}"
        );
    }

    // 5. Unauthorized peer fails closed on `noble-ucm-compute/v1`!
    let rogue_compute = Command::new(bin)
        .args([
            "ucm-compute",
            "--term",
            "mpx.add",
            "--args",
            "1,2",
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
        .expect("run rogue ucm-compute");
    assert!(
        !rogue_compute.status.success(),
        "rogue peer MUST fail on noble-ucm-compute/v1"
    );
    let rogue_stderr = String::from_utf8_lossy(&rogue_compute.stderr);
    assert!(
        rogue_stderr.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {rogue_stderr}"
    );

    // 6. `--help` exits 0 on `ucm-compute`, `ucm-remote-exec`, `ucm-remote-compute`.
    for sub in ["ucm-compute", "ucm-remote-exec", "ucm-remote-compute"] {
        let out = Command::new(bin)
            .args([sub, "--help"])
            .output()
            .expect("run --help");
        assert!(
            out.status.success(),
            "`{sub} --help` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains(sub));
    }

    drop(daemon_child);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn track2_read_only_daemon_no_disk_write_and_live_revocation_on_compute_alpn() {
    let tmp = TempDirGuard::create("track2-ro-revoke");
    let daemon_store = tmp.path().join("daemon-ro-store");
    fs::create_dir_all(&daemon_store).expect("mkdir ro store");
    let _ = seed_ucm_branch_gen1(&daemon_store);

    let (daemon_key_path, daemon_key) = write_key_file(tmp.path(), "daemon.key");
    let (client_a_key_path, client_a_key) = write_key_file(tmp.path(), "client-a.key");
    let (_client_b_key_path, client_b_key) = write_key_file(tmp.path(), "client-b.key");

    let daemon_id = daemon_key.public();
    let client_a_id = client_a_key.public();
    let client_b_id = client_b_key.public();

    let fleet_json = serde_json::json!({
        "schema": "onix.iroh-fleet.v1",
        "peers": [
            { "host": "aspen3-ro", "lan_ipv4": "127.0.0.1", "endpoint_id": daemon_id.to_string() },
            { "host": "aspen1-ro", "lan_ipv4": "127.0.0.1", "endpoint_id": client_a_id.to_string() },
            { "host": "aspen2-ro", "lan_ipv4": "127.0.0.1", "endpoint_id": client_b_id.to_string() }
        ]
    });
    let fleet_path = tmp.path().join("fleet-ro.json");
    fs::write(
        &fleet_path,
        serde_json::to_vec_pretty(&fleet_json).expect("serialize ro fleet"),
    )
    .expect("write ro fleet");

    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");

    // Conflicting `--read-only --allow-cache-write` MUST fail closed.
    let conflict = Command::new(bin)
        .args([
            "ucm-daemon",
            "--store-dir",
            daemon_store.to_str().expect("store"),
            "--read-only",
            "--allow-cache-write",
        ])
        .output()
        .expect("run conflicting daemon flags");
    assert!(!conflict.status.success());
    assert!(String::from_utf8_lossy(&conflict.stderr).contains("conflicting flags"));

    // Spawn strict `--read-only` daemon.
    let mut daemon_child = ChildGuard(
        Command::new(bin)
            .args([
                "ucm-daemon",
                "--store-dir",
                daemon_store.to_str().expect("store"),
                "--bind-addr",
                "127.0.0.1:0",
                "--secret-key-file",
                daemon_key_path.to_str().expect("daemon key"),
                "--fleet-json",
                fleet_path.to_str().expect("fleet"),
                "--read-only",
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn ro ucm-daemon"),
    );

    let stdout = daemon_child.0.stdout.take().expect("ro daemon stdout");
    let mut reader = BufReader::new(stdout);
    let mut banner_line = String::new();
    reader.read_line(&mut banner_line).expect("read ro banner");
    let banner: serde_json::Value =
        serde_json::from_str(banner_line.trim()).expect("parse ro banner");
    assert_eq!(banner["push_policy"], "read_only");
    assert_eq!(banner["compute_cache_write_policy"], "read_only");
    let daemon_addr: EndpointAddr =
        serde_json::from_value(banner["endpoint_addr"].clone()).expect("parse ro addr");
    let port_str = daemon_addr
        .ip_addrs()
        .next()
        .expect("ro bound port")
        .port()
        .to_string();

    // Two consecutive calls on `--read-only` daemon both return exact value without writing disk.
    for _ in 0..2 {
        let out = Command::new(bin)
            .args([
                "ucm-compute",
                "--term",
                "mpx.add",
                "--args",
                "7,8",
                "--fleet-json",
                fleet_path.to_str().expect("fleet"),
                "--peer-host",
                "aspen3-ro",
                "--port",
                &port_str,
                "--secret-key-file",
                client_a_key_path.to_str().expect("client-a key"),
                "--json",
            ])
            .output()
            .expect("run ro ucm-compute");
        assert!(
            out.status.success(),
            "ro ucm-compute failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse ro json");
        assert_eq!(j["ok"], true);
        assert_eq!(j["cache_hit"], false);
        assert_eq!(j["cache_written"], false);
        assert_eq!(j["return_value"], 15);
        assert!(j["cache_root"].is_null());
        assert_eq!(j["execution_admitted"], false);
    }
    assert!(
        !daemon_store.join("ucm-proof-cache.root").exists(),
        "--read-only daemon MUST NOT create ucm-proof-cache.root on disk"
    );
    drop(daemon_child);

    // Live revocation closes persistent `noble-ucm-compute/v1` connection immediately with code 4!
    let srv_key = SecretKey::generate();
    let srv = IrohUcmMultiplexServer::bind_with_profile(
        daemon_store.clone(),
        UcmPushPolicy::ReadOnly,
        Some(srv_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
            allowed_peers: peer_set(&[client_a_id, client_b_id]),
        },
    )
    .await
    .expect("bind 3-alpn revocation server");
    let srv_addr = srv.endpoint_addr();
    let srv_loop = srv.spawn_accept_loop();

    let ep_a = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("ep_a bind_addr")
        .secret_key(client_a_key)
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

    let conn_a_compute = ep_a
        .connect(srv_addr.clone(), UCM_COMPUTE_ALPN)
        .await
        .expect("client_a compute connect");
    let conn_b_compute = ep_b
        .connect(srv_addr, UCM_COMPUTE_ALPN)
        .await
        .expect("client_b compute connect");

    send_compute_health_probe_on_conn(&conn_a_compute).await;
    send_compute_health_probe_on_conn(&conn_b_compute).await;

    srv.reload_allowed_peers(peer_set(&[client_b_id]))
        .expect("revoke client_a on 3-alpn server");
    let closed_err = tokio::time::timeout(Duration::from_secs(2), conn_a_compute.closed())
        .await
        .expect("client_a compute conn must close immediately on revocation");
    assert!(
        closed_err
            .to_string()
            .contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {closed_err}"
    );
    send_compute_health_probe_on_conn(&conn_b_compute).await;
    assert_eq!(srv.compute_metrics_snapshot().allowed_peer_count, 1);

    ep_a.close().await;
    ep_b.close().await;
    srv_loop.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn redteam_force_read_only_cache_policy_blocks_disk_writes_under_loopback_push() {
    let tmp = TempDirGuard::create("redteam-force-ro");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let _ = seed_ucm_branch_gen1(&store_dir);

    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_policy(
        store_dir.clone(),
        UcmPushPolicy::AllowLoopbackFastForward,
        ComputeCacheWritePolicy::ReadOnly,
        None,
        TransportBindProfile::LoopbackOnly,
    )
    .await
    .expect("bind loopback server with explicit ReadOnly compute cache policy");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::ForceReadOnly
    );
    assert_eq!(
        server.compute_cache_write_policy(),
        ComputeCacheWritePolicy::ReadOnly
    );

    let addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();

    let rep = ucm_compute_eval_over_quic_with_profile(
        addr,
        None,
        &TransportBindProfile::LoopbackOnly,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![11, 31],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("eval under ForceReadOnly");

    assert!(rep.ok);
    assert!(!rep.cache_hit);
    assert!(
        !rep.cache_written,
        "ForceReadOnly MUST suppress cache writes even under AllowLoopbackFastForward"
    );
    assert_eq!(rep.return_value, Some(42));
    assert!(rep.cache_root.is_none());
    assert!(!rep.execution_admitted);
    assert!(
        !store_dir.join("ucm-proof-cache.root").exists(),
        "ForceReadOnly MUST NOT create ucm-proof-cache.root on disk"
    );
    assert!(
        !store_dir.join(".ucm-proof-cache.lock").exists(),
        "ForceReadOnly MUST NOT create .ucm-proof-cache.lock on disk"
    );

    accept_task.abort();
    server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn redteam_follow_push_policy_per_peer_isolates_read_only_peer_from_push_peer() {
    let tmp = TempDirGuard::create("redteam-per-peer-cache");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let _ = seed_ucm_branch_gen1(&store_dir);

    let server_key = SecretKey::generate();
    let peer_p_key = SecretKey::generate();
    let peer_q_key = SecretKey::generate();
    let server_id = server_key.public();
    let peer_p_id = peer_p_key.public();
    let peer_q_id = peer_q_key.public();

    // Default `bind_with_profile` uses `FollowPushPolicyPerPeer`:
    // allowed_peers = {P, Q}, push_policy = AllowAuthorizedPeers({P}).
    let server = IrohUcmMultiplexServer::bind_with_profile(
        store_dir.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[peer_p_id])),
        Some(server_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
            allowed_peers: peer_set(&[peer_p_id, peer_q_id]),
        },
    )
    .await
    .expect("bind authenticated server with AllowAuthorizedPeers({P})");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::FollowPushPolicyPerPeer
    );

    let addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // Read-only peer Q MUST NOT be permitted to write NPC1 cache entries.
    let rep_q = ucm_compute_eval_over_quic_with_profile(
        addr.clone(),
        Some(peer_q_key),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![20, 22],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("read-only peer Q eval");
    assert!(rep_q.ok);
    assert!(!rep_q.cache_hit);
    assert!(
        !rep_q.cache_written,
        "read-only peer Q MUST get cache_written=false under AllowAuthorizedPeers({{P}})"
    );
    assert_eq!(rep_q.return_value, Some(42));
    assert!(rep_q.cache_root.is_none());
    assert!(
        !store_dir.join("ucm-proof-cache.root").exists(),
        "read-only peer Q MUST NOT create ucm-proof-cache.root"
    );

    // Authorized push peer P MUST be permitted to write NPC1 cache entries.
    let rep_p = ucm_compute_eval_over_quic_with_profile(
        addr,
        Some(peer_p_key),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![20, 22],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("authorized push peer P eval");
    assert!(rep_p.ok);
    assert!(!rep_p.cache_hit);
    assert!(
        rep_p.cache_written,
        "authorized push peer P MUST get cache_written=true"
    );
    assert_eq!(rep_p.return_value, Some(42));
    assert!(rep_p.cache_root.is_some());
    assert!(store_dir.join("ucm-proof-cache.root").exists());

    accept_task.abort();
    server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn redteam_reload_access_policy_read_only_immediately_disables_allow_cache_write() {
    let tmp = TempDirGuard::create("redteam-reload-lockdown");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let _ = seed_ucm_branch_gen1(&store_dir);

    let server_key = SecretKey::generate();
    let peer_key = SecretKey::generate();
    let server_id = server_key.public();
    let peer_id = peer_key.public();

    // Start with explicit AllowCacheWrite under ReadOnly push policy (maps to AllowAllAuthorizedPeers).
    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_policy(
        store_dir.clone(),
        UcmPushPolicy::ReadOnly,
        ComputeCacheWritePolicy::AllowCacheWrite,
        Some(server_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
            allowed_peers: peer_set(&[peer_id]),
        },
    )
    .await
    .expect("bind server with AllowCacheWrite");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::AllowAllAuthorizedPeers
    );
    assert_eq!(
        server.compute_cache_write_policy(),
        ComputeCacheWritePolicy::AllowCacheWrite
    );

    let addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    // Before lockdown: peer writes cache entry cleanly.
    let rep_before = ucm_compute_eval_over_quic_with_profile(
        addr.clone(),
        Some(peer_key.clone()),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![3, 4],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("eval before lockdown");
    assert!(rep_before.ok);
    assert!(!rep_before.cache_hit);
    assert!(rep_before.cache_written);
    assert_eq!(rep_before.return_value, Some(7));
    let root_before = rep_before
        .cache_root
        .clone()
        .expect("cache_root before lockdown");

    // Live lockdown via reload_access_policy(..., UcmPushPolicy::ReadOnly) MUST downgrade
    // ComputeCacheWriteRule to ForceReadOnly immediately!
    server
        .reload_access_policy(peer_set(&[peer_id]), UcmPushPolicy::ReadOnly)
        .expect("live reload_access_policy lockdown to ReadOnly");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::ForceReadOnly
    );
    assert_eq!(
        server.compute_cache_write_policy(),
        ComputeCacheWritePolicy::ReadOnly
    );

    // After lockdown: fresh args MUST evaluate without writing to disk (cache_written = false).
    let rep_after = ucm_compute_eval_over_quic_with_profile(
        addr,
        Some(peer_key),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![100, 200],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("eval after ReadOnly lockdown");
    assert!(rep_after.ok);
    assert!(!rep_after.cache_hit);
    assert!(
        !rep_after.cache_written,
        "reload_access_policy(..., ReadOnly) MUST immediately disable compute cache writes"
    );
    assert_eq!(rep_after.return_value, Some(300));
    assert_eq!(
        rep_after.cache_root.as_deref(),
        Some(root_before.as_str()),
        "cache root MUST remain unchanged after ReadOnly lockdown"
    );

    accept_task.abort();
    server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn l3_reload_access_policy_force_read_only_latch_is_strictly_one_way() {
    let tmp = TempDirGuard::create("l3-force-readonly-latch");
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let _ = seed_ucm_branch_gen1(&store_dir);

    let server_key = SecretKey::generate();
    let peer_key = SecretKey::generate();
    let server_id = server_key.public();
    let peer_id = peer_key.public();

    // Bind initially with per-peer push policy authorizing peer_id for cache writes.
    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_rule(
        store_dir.clone(),
        UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[peer_id])),
        ComputeCacheWriteRule::FollowPushPolicyPerPeer,
        Some(server_key),
        TransportBindProfile::AuthenticatedBind {
            bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
            allowed_peers: peer_set(&[peer_id]),
        },
    )
    .await
    .expect("bind server with FollowPushPolicyPerPeer");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::FollowPushPolicyPerPeer
    );

    // Step 1: Emergency ReadOnly lockdown latches ComputeCacheWriteRule to ForceReadOnly.
    server
        .reload_access_policy(peer_set(&[peer_id]), UcmPushPolicy::ReadOnly)
        .expect("lockdown to ReadOnly");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::ForceReadOnly
    );

    // Step 2: Re-allowing push via reload_access_policy(..., AllowAuthorizedPeers) MUST NOT
    // silently clear the ForceReadOnly lockdown latch (intentional one-way fail-closed latch).
    server
        .reload_access_policy(
            peer_set(&[peer_id]),
            UcmPushPolicy::AllowAuthorizedPeers(peer_set(&[peer_id])),
        )
        .expect("reload back to AllowAuthorizedPeers");
    assert_eq!(
        server.compute_cache_write_rule(),
        ComputeCacheWriteRule::ForceReadOnly,
        "ForceReadOnly lockdown latch MUST remain engaged after subsequent reload_access_policy"
    );

    let addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: peer_set(&[server_id]),
    };

    let rep = ucm_compute_eval_over_quic_with_profile(
        addr,
        Some(peer_key),
        &client_profile,
        ComputeEvalClientRequest {
            branch: "main".to_string(),
            selector: "mpx.add".to_string(),
            args: vec![11, 22],
            isa_tag: DEFAULT_COMPUTE_ISA_TAG.to_string(),
        },
    )
    .await
    .expect("eval under latched ForceReadOnly");
    assert!(rep.ok);
    assert!(!rep.cache_hit);
    assert!(
        !rep.cache_written,
        "latched ForceReadOnly MUST keep compute cache writes disabled"
    );
    assert_eq!(rep.return_value, Some(33));

    accept_task.abort();
    server.close().await;
}
