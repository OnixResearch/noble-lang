#![forbid(unsafe_code)]
//! Live QUIC scale soak, connection rotation, reachable-only HAMT persistence,
//! authenticated multi-host bind profile, and pluggable `RemoteNativeExecBridge` E2E tests.

use std::collections::BTreeSet;
use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use iroh::{EndpointAddr, EndpointId, SecretKey, TransportAddr};
use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_embed::spec_hotswap::FrozenSpecId;
use noble_iroh_store::bao_stream_verify::encode_bao_stream;
use noble_iroh_store::core::{Blake3Hex32, CoreError};
use noble_iroh_store::iroh_transport::{
    load_secret_key_file, validate_bind_profile, validate_peer_addr_for_profile,
    TransportBindProfile, E_TRANSPORT_ADDR_FORBIDDEN, E_TRANSPORT_AUTH_REQUIRED,
    E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::{
    write_file_atomic_nofollow, LocalOfflineStore, ShardedDiskBlobStore,
};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    cmd_ucm_cache_sync, sync_proof_cache_over_quic_bao,
    sync_proof_cache_over_quic_bao_with_profile, IrohUcmCacheSyncServer,
    MAX_CACHE_SYNC_STREAMS_PER_CONN, PROOF_CACHE_ROOT_FILENAME,
};
use noble_iroh_store::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_iroh_store::ucm_proof_cache::{
    collect_proof_cache_stats, get_proof_cache_entry, put_proof_cache_entry, ProofCacheEntry,
    ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_iroh_store::ucm_remote_compute::{
    compute_teleport_ack_digest, send_raw_teleport_request_over_quic_with_key, BaseCheckpointRef,
    ContinuationIsaTag, ExpectedComputeBackend, IrohUcmComputePeer, OwnedRemoteComputeAuth,
    OwnedRemoteComputePolicy, RemoteNativeExecBridge, RemoteNativeExecOutcome,
    TeleportAckDigestInputs, UcmComputeWireRequest, E_COMPUTE_FUEL_EXCEEDED,
    E_COMPUTE_REMOTE_TAMPER, REMOTE_COMPUTE_STEP_TRANSITION_KIND,
};
use noble_iroh_store::ucm_sync::{
    read_ucm_branch_head, ucm_pull_over_quic_bao, ucm_pull_over_quic_bao_with_profile,
    ucm_push_over_quic_bao, write_ucm_branch_head_locked, IrohUcmSyncServer, UcmBranchHeadLock,
    UcmBranchName, UcmPushPolicy, MAX_STREAMS_PER_CONN,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::merkle_world::hamt_collect_reachable;
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, E_NPKG_V3_CODE_BINDING_MISMATCH,
};
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

static SOAK_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = SOAK_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-quic-soak-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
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

fn digest_of(tag: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(tag.as_bytes())
}

fn make_pure_test_entry(tag: &str, step_count: u64) -> (ProofCacheKey, ProofCacheEntry) {
    let key = ProofCacheKey {
        dag_root: digest_of(&format!("dag:{tag}")),
        spec_id: digest_of(&format!("spec:{tag}")),
        abi_id: digest_of(&format!("abi:{tag}")),
        checker_id: "noble-pcc/4.35".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let entry = ProofCacheEntry::new(
        key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of(&format!("in:{tag}")),
            output_digest: digest_of(&format!("out:{tag}")),
            passed: true,
            step_count,
        },
    )
    .expect("build PureTest entry");
    (key, entry)
}

fn write_cache_root_file(store_dir: &Path, root: &Blake3Hex32) {
    let path = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    write_file_atomic_nofollow(&path, format!("{}\n", root.to_hex()).as_bytes())
        .expect("write cache root file");
}

fn count_disk_blob_files(dir: &Path) -> usize {
    let mut total = 0usize;
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    for entry in entries {
        let path = entry.expect("dir entry").path();
        if path.is_dir() {
            total = total.saturating_add(count_disk_blob_files(&path));
        } else if path.is_file() {
            total = total.saturating_add(1);
        }
    }
    total
}

fn lower_nssa_to_nfd1(source: &str) -> (Blake3Hex32, Blake3Hex32, Vec<u8>) {
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(source, &resolver).expect("parse StoreWorld");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower to FlatDagArena");
    let wire = arena.encode_nfd1().expect("encode NFD1");
    let blob_digest = Blake3Hex32::of_bytes(&wire);
    let root_digest = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());
    (blob_digest, root_digest, wire)
}

fn seed_local_ucm_branch(store_dir: &Path, branch_str: &str, fn_name: &str) -> Blake3Hex32 {
    let src = format!(
        "fn {fn_name}(%a: i64, %b: i64) -> i64 {{\n  %s = i64.add %a, %b\n  ret %s\n}}\n"
    );
    let (dag_blob, dag_root, dag_wire) = lower_nssa_to_nfd1(&src);
    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open local store");
    store
        .put_blob_verified(&dag_blob, &dag_wire)
        .expect("put NFD1 blob");
    let mut snap = NamespaceSnapshot::empty();
    let path = UcmPath::parse(&format!("soak.{fn_name}")).expect("parse path");
    let binding = TermBinding {
        dag_root,
        dag_blob,
        signature_digest: digest_of(&format!("sig:{fn_name}")),
        npkg_v3_blob: None,
        callee_roots: Vec::new(),
        spec_id: None,
        doc_summary: String::new(),
    };
    snap = add_term(&snap, &path, binding).expect("add term");
    let head = put_snapshot(&mut store, &snap).expect("put snapshot");
    let branch = UcmBranchName::parse(branch_str).expect("branch name");
    let lock = UcmBranchHeadLock::acquire(store_dir, &branch).expect("acquire branch lock");
    write_ucm_branch_head_locked(store_dir, &branch, &lock, &head).expect("write branch head");
    head
}

// ---------------------------------------------------------------------------
// Test 1: Large NPC1 Sync > 1,024 RPCs (550 PureTest entries -> > 1,100 blobs)
// Proves R2-P2-1 (zero dead intermediate HAMT blobs persisted to disk) and
// R2-P2-2 (seamless QUIC connection rotation across MAX_CACHE_SYNC_STREAMS_PER_CONN).
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test1_large_npc1_sync_over_1024_rpcs_rotation_and_zero_dead_hamt_blobs() {
    let dir = TempDirGuard::create("scale_550");
    let peer_a_dir = dir.path().join("peer_a");
    let peer_b_dir = dir.path().join("peer_b");

    const ENTRY_COUNT: usize = 550;
    let mut store_a =
        ShardedDiskBlobStore::open(peer_a_dir.join("blobs")).expect("open peer A blobs");
    let mut root_a: Option<Blake3Hex32> = None;
    let mut expected_entries: Vec<(ProofCacheKey, ProofCacheEntry)> =
        Vec::with_capacity(ENTRY_COUNT);

    for idx in 0..ENTRY_COUNT {
        let (key, entry) =
            make_pure_test_entry(&format!("soak_entry_{idx:04}"), (idx + 1) as u64);
        let receipt =
            put_proof_cache_entry(&mut store_a, root_a.as_ref(), &entry).expect("put cache entry");
        root_a = Some(receipt.new_cache_root().clone());
        expected_entries.push((key, entry));
    }
    let root_a = root_a.expect("non-empty root A");
    write_cache_root_file(&peer_a_dir, &root_a);

    let mut expected_reachable: BTreeSet<Blake3Hex32> = BTreeSet::new();
    hamt_collect_reachable(&store_a, &root_a, &mut expected_reachable)
        .expect("collect reachable on A");
    assert!(
        expected_reachable.len() > 1100,
        "expected > 1100 reachable blobs for 550 entries, got {}",
        expected_reachable.len()
    );
    assert!(
        expected_reachable.len() > MAX_CACHE_SYNC_STREAMS_PER_CONN,
        "expected reachable blobs {} > MAX_CACHE_SYNC_STREAMS_PER_CONN ({MAX_CACHE_SYNC_STREAMS_PER_CONN})",
        expected_reachable.len()
    );

    let server_a = IrohUcmCacheSyncServer::bind_loopback(peer_a_dir.clone())
        .await
        .expect("bind Peer A cache server");
    let accept_task = server_a.spawn_accept_loop();

    let report = sync_proof_cache_over_quic_bao(&peer_b_dir, server_a.endpoint_addr())
        .await
        .expect("large >1024-RPC cache sync must rotate QUIC connections cleanly");
    assert_eq!(report.old_cache_root, None);
    assert_eq!(report.new_cache_root, Some(root_a.clone()));
    assert!(report.bao_verified);
    assert!(!report.execution_admitted);
    assert!(
        report.wire_fetches > MAX_CACHE_SYNC_STREAMS_PER_CONN,
        "expected wire_fetches ({}) > MAX_CACHE_SYNC_STREAMS_PER_CONN ({MAX_CACHE_SYNC_STREAMS_PER_CONN})",
        report.wire_fetches
    );

    // R2-P2-1: Exact reachable-only disk persistence (ZERO dead intermediate HAMT nodes!).
    let disk_blob_count = count_disk_blob_files(&peer_b_dir.join("blobs"));
    assert_eq!(
        disk_blob_count,
        expected_reachable.len(),
        "Peer B disk blob count ({disk_blob_count}) must equal exact reachable count ({}) \
         with zero dead intermediate HAMT nodes",
        expected_reachable.len()
    );

    // Verify 100% of all 550 entries are readable and intact on Peer B.
    let store_b =
        ShardedDiskBlobStore::open_existing(peer_b_dir.join("blobs")).expect("open Peer B blobs");
    let stats_b = collect_proof_cache_stats(&store_b, Some(&root_a)).expect("stats B");
    assert_eq!(stats_b.total_entries, ENTRY_COUNT);
    assert_eq!(stats_b.pure_tests, ENTRY_COUNT);
    for (key, expected_entry) in &expected_entries {
        let got = get_proof_cache_entry(&store_b, Some(&root_a), key).expect("lookup on B");
        assert_eq!(got.as_ref(), Some(expected_entry));
    }

    server_a.close().await;
    let _ = accept_task.await;
}

// ---------------------------------------------------------------------------
// Test 2: Concurrent `ucm-cache-sync` + `ucm-push` Stress
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn test2_concurrent_cache_sync_and_ucm_push_stress() {
    let dir = TempDirGuard::create("concurrent_stress");

    // 2A: 4 concurrent `sync_proof_cache_over_quic_bao` clients merging disjoint remote servers
    // into one shared local store (synchronized by ProofCacheRootLock, zero dropped updates).
    const NUM_PEERS: usize = 4;
    const ENTRIES_PER_PEER: usize = 15;
    let merged_local_dir = dir.path().join("merged_cache");
    let mut servers = Vec::with_capacity(NUM_PEERS);
    let mut server_tasks = Vec::with_capacity(NUM_PEERS);
    let mut all_expected: Vec<(ProofCacheKey, ProofCacheEntry)> =
        Vec::with_capacity(NUM_PEERS * ENTRIES_PER_PEER);

    for peer_idx in 0..NUM_PEERS {
        let peer_dir = dir.path().join(format!("cache_peer_{peer_idx}"));
        let mut store =
            ShardedDiskBlobStore::open(peer_dir.join("blobs")).expect("open remote cache blobs");
        let mut root: Option<Blake3Hex32> = None;
        for item_idx in 0..ENTRIES_PER_PEER {
            let tag = format!("conc_p{peer_idx}_i{item_idx:02}");
            let (k, e) = make_pure_test_entry(&tag, (peer_idx * 100 + item_idx + 1) as u64);
            let r = put_proof_cache_entry(&mut store, root.as_ref(), &e).expect("put entry");
            root = Some(r.new_cache_root().clone());
            all_expected.push((k, e));
        }
        write_cache_root_file(&peer_dir, &root.expect("non-empty root"));
        let srv = IrohUcmCacheSyncServer::bind_loopback(peer_dir)
            .await
            .expect("bind remote cache server");
        let task = srv.spawn_accept_loop();
        servers.push(srv);
        server_tasks.push(task);
    }

    let mut sync_handles = Vec::with_capacity(NUM_PEERS);
    for srv in &servers {
        let addr = srv.endpoint_addr();
        let target_dir = merged_local_dir.clone();
        sync_handles.push(tokio::spawn(async move {
            sync_proof_cache_over_quic_bao(&target_dir, addr).await
        }));
    }
    for handle in sync_handles {
        let report = handle
            .await
            .expect("join concurrent cache sync")
            .expect("concurrent cache sync must succeed");
        assert!(report.bao_verified);
        assert!(!report.execution_admitted);
    }

    let merged_root = noble_iroh_store::local_disk::read_proof_cache_root_file(&merged_local_dir)
        .expect("read merged root")
        .expect("merged root present");
    let merged_store = ShardedDiskBlobStore::open_existing(merged_local_dir.join("blobs"))
        .expect("open merged blobs");
    let merged_stats =
        collect_proof_cache_stats(&merged_store, Some(&merged_root)).expect("merged stats");
    assert_eq!(merged_stats.total_entries, NUM_PEERS * ENTRIES_PER_PEER);
    for (k, expected) in &all_expected {
        assert_eq!(
            get_proof_cache_entry(&merged_store, Some(&merged_root), k).expect("read merged"),
            Some(expected.clone())
        );
    }

    for srv in servers {
        srv.close().await;
    }
    for task in server_tasks {
        let _ = task.await;
    }

    // 2B: 4 concurrent `ucm_push_over_quic_bao` clients pushing disjoint branches into one live
    // `IrohUcmSyncServer` with zero dropped updates or corrupt branch roots.
    let ucm_srv_dir = dir.path().join("ucm_srv");
    let ucm_srv = IrohUcmSyncServer::bind_loopback(ucm_srv_dir.clone())
        .await
        .expect("bind live UCM server");
    let ucm_addr = ucm_srv.endpoint_addr();
    let ucm_task = ucm_srv.spawn_accept_loop();

    let mut expected_heads: Vec<(String, Blake3Hex32)> = Vec::with_capacity(NUM_PEERS);
    let mut push_handles = Vec::with_capacity(NUM_PEERS);
    for idx in 0..NUM_PEERS {
        let client_dir = dir.path().join(format!("ucm_client_{idx}"));
        let branch = format!("soak-branch-{idx}");
        let fn_name = format!("soak_fn_{idx}");
        let head = seed_local_ucm_branch(&client_dir, &branch, &fn_name);
        expected_heads.push((branch.clone(), head));
        let addr_clone = ucm_addr.clone();
        push_handles.push(tokio::spawn(async move {
            ucm_push_over_quic_bao(&client_dir, addr_clone, &branch).await
        }));
    }
    for handle in push_handles {
        let report = handle
            .await
            .expect("join concurrent push")
            .expect("concurrent UCM push must succeed");
        assert!(report.bao_verified);
        assert!(!report.execution_admitted);
    }

    let srv_store =
        LocalOfflineStore::open_existing(ucm_srv_dir.clone()).expect("open UCM server store");
    for (branch_str, expected_head) in &expected_heads {
        let branch = UcmBranchName::parse(branch_str).expect("branch name");
        let got_head = read_ucm_branch_head(&ucm_srv_dir, &branch)
            .expect("read server head")
            .expect("server head present");
        assert_eq!(&got_head, expected_head);
        let snap = get_snapshot(&srv_store, &got_head).expect("decode pushed snapshot");
        assert_eq!(snap.terms.len(), 1);
    }

    ucm_srv.close().await;
    let _ = ucm_task.await;
}

// ---------------------------------------------------------------------------
// Test 3: Opt-In Authenticated Multi-Host Profile (`TransportBindProfile::AuthenticatedBind`)
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test3_authenticated_multihost_bind_profile_e2e() {
    let dir = TempDirGuard::create("auth_profile");
    let cache_srv_dir = dir.path().join("cache_srv");
    let cache_client_ok_dir = dir.path().join("cache_client_ok");
    let cache_client_rogue_dir = dir.path().join("cache_client_rogue");
    let ucm_srv_dir = dir.path().join("ucm_srv");
    let ucm_client_ok_dir = dir.path().join("ucm_client_ok");
    let ucm_client_rogue_dir = dir.path().join("ucm_client_rogue");

    let server_key = SecretKey::from_bytes(&[0x31; 32]);
    let allowed_client_key = SecretKey::from_bytes(&[0x32; 32]);
    let rogue_client_key = SecretKey::from_bytes(&[0x33; 32]);
    let bind_addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));

    // 3a: Fail-closed E_TRANSPORT_AUTH_REQUIRED on empty allowed_peers OR missing SecretKey.
    let empty_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: BTreeSet::new(),
    };
    let err_empty = validate_bind_profile(&empty_profile, true)
        .expect_err("empty allowed_peers must fail closed");
    assert!(
        err_empty.to_string().contains(E_TRANSPORT_AUTH_REQUIRED),
        "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {err_empty}"
    );

    let mut allowed_set: BTreeSet<EndpointId> = BTreeSet::new();
    let _ = allowed_set.insert(allowed_client_key.public());
    let valid_srv_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: allowed_set,
    };
    let err_no_key = validate_bind_profile(&valid_srv_profile, false)
        .expect_err("missing persisted secret key must fail closed");
    assert!(
        err_no_key.to_string().contains(E_TRANSPORT_AUTH_REQUIRED),
        "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {err_no_key}"
    );

    let err_bind_empty = IrohUcmCacheSyncServer::bind_with_profile(
        cache_srv_dir.clone(),
        Some(server_key.clone()),
        empty_profile.clone(),
    )
    .await
    .err()
    .expect("cache server bind with empty allowlist must fail");
    assert!(err_bind_empty.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));

    let err_bind_no_key = IrohUcmSyncServer::bind_with_profile(
        ucm_srv_dir.clone(),
        UcmPushPolicy::ReadOnly,
        None,
        valid_srv_profile.clone(),
    )
    .await
    .err()
    .expect("UCM server bind without SecretKey must fail");
    assert!(err_bind_no_key.to_string().contains(E_TRANSPORT_AUTH_REQUIRED));

    // P1-1: (AuthenticatedBind, AllowLoopbackFastForward) MUST fail closed E_TRANSPORT_AUTH_REQUIRED!
    let err_auth_loopback_push = IrohUcmSyncServer::bind_with_profile(
        ucm_srv_dir.clone(),
        UcmPushPolicy::AllowLoopbackFastForward,
        Some(server_key.clone()),
        valid_srv_profile.clone(),
    )
    .await
    .err()
    .expect("AuthenticatedBind with AllowLoopbackFastForward must fail closed");
    assert!(
        err_auth_loopback_push
            .to_string()
            .contains(E_TRANSPORT_AUTH_REQUIRED),
        "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {err_auth_loopback_push}"
    );

    // P3-1: validate_peer_addr_for_profile rejects unspecified, multicast, and port-0 peer IPs!
    for bad_sa in [
        SocketAddr::from((Ipv4Addr::UNSPECIFIED, 4433)),
        SocketAddr::from((Ipv4Addr::new(224, 0, 0, 1), 4433)),
        SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
    ] {
        let bad_peer = EndpointAddr::from_parts(allowed_client_key.public(), [TransportAddr::Ip(bad_sa)]);
        let err_auth_ip = validate_peer_addr_for_profile(&bad_peer, &valid_srv_profile)
            .expect_err("bad authenticated peer IP must fail");
        assert!(
            err_auth_ip.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN),
            "expected {E_TRANSPORT_ADDR_FORBIDDEN} for {bad_sa}, got: {err_auth_ip}"
        );
    }
    let port0_loopback = EndpointAddr::from_parts(
        allowed_client_key.public(),
        [TransportAddr::Ip(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))],
    );
    let err_loopback_p0 =
        validate_peer_addr_for_profile(&port0_loopback, &TransportBindProfile::LoopbackOnly)
            .expect_err("port-0 loopback peer IP must fail");
    assert!(
        err_loopback_p0.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN),
        "expected {E_TRANSPORT_ADDR_FORBIDDEN}, got: {err_loopback_p0}"
    );

    // P2-2: load_secret_key_file rejects 0o644 key file and symlinked parent dir, accepts 0o600!
    #[cfg(unix)]
    {
        use std::os::unix::fs::{symlink, PermissionsExt as _};
        let key_real_dir = dir.path().join("key_real");
        fs::create_dir_all(&key_real_dir).expect("create key_real dir");
        let key_file = key_real_dir.join("server.key");
        fs::write(&key_file, hex::encode(server_key.to_bytes())).expect("write key");

        fs::set_permissions(&key_file, fs::Permissions::from_mode(0o644)).expect("chmod 644");
        let err_mode =
            load_secret_key_file(&key_file).expect_err("0o644 secret key file must fail closed");
        assert!(
            err_mode.contains(E_TRANSPORT_AUTH_REQUIRED),
            "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {err_mode}"
        );

        fs::set_permissions(&key_file, fs::Permissions::from_mode(0o600)).expect("chmod 600");
        let loaded = load_secret_key_file(&key_file).expect("0o600 secret key file must load");
        assert_eq!(loaded.public(), server_key.public());

        let symlink_parent = dir.path().join("key_symlink_parent");
        symlink(&key_real_dir, &symlink_parent).expect("create parent symlink");
        let err_sym = load_secret_key_file(&symlink_parent.join("server.key"))
            .expect_err("symlinked parent dir for secret key must fail closed");
        assert!(
            err_sym.contains("symlink"),
            "expected symlink error, got: {err_sym}"
        );
    }

    let err_cli = cmd_ucm_cache_sync(&[
        "serve".to_string(),
        "--store-dir".to_string(),
        cache_srv_dir.display().to_string(),
        "--bind-addr".to_string(),
        "127.0.0.1:0".to_string(),
    ])
    .await
    .expect_err("CLI --bind-addr without --secret-key-file and --allow-peer must fail");
    assert!(err_cli.contains(E_TRANSPORT_AUTH_REQUIRED));

    // 3b: Seed 1 entry on authenticated cache-sync server (exact 3 RPCs for 1 full pull:
    // GetCacheRoot + FetchBlob(leaf) + FetchBlob(npc1)).
    let mut store_a =
        ShardedDiskBlobStore::open(cache_srv_dir.join("blobs")).expect("open cache srv blobs");
    let (k1, e1) = make_pure_test_entry("auth_bind_entry", 42);
    let r1 = put_proof_cache_entry(&mut store_a, None, &e1).expect("put entry");
    write_cache_root_file(&cache_srv_dir, r1.new_cache_root());

    let cache_srv = IrohUcmCacheSyncServer::bind_with_profile(
        cache_srv_dir.clone(),
        Some(server_key.clone()),
        valid_srv_profile.clone(),
    )
    .await
    .expect("bind authenticated cache-sync server");
    assert_eq!(cache_srv.endpoint_id(), server_key.public());
    let cache_task = cache_srv.spawn_accept_loop_bounded(Some(3));

    let mut client_allow_srv: BTreeSet<EndpointId> = BTreeSet::new();
    let _ = client_allow_srv.insert(server_key.public());
    let client_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: client_allow_srv,
    };

    // Non-allowlisted peer rejected immediately with E_TRANSPORT_PEER_UNAUTHORIZED and 0 burned requests!
    let err_rogue = sync_proof_cache_over_quic_bao_with_profile(
        &cache_client_rogue_dir,
        cache_srv.endpoint_addr(),
        Some(rogue_client_key.clone()),
        &client_profile,
    )
    .await
    .expect_err("rogue peer must be rejected by AuthenticatedBind");
    assert!(
        err_rogue.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_rogue}"
    );
    assert_eq!(
        cache_srv.served_requests(),
        0,
        "unauthorized peer must NOT burn max_requests"
    );

    // Allowlisted peer succeeds cleanly over live Iroh QUIC!
    let ok_report = sync_proof_cache_over_quic_bao_with_profile(
        &cache_client_ok_dir,
        cache_srv.endpoint_addr(),
        Some(allowed_client_key.clone()),
        &client_profile,
    )
    .await
    .expect("allowlisted peer must sync cleanly");
    assert_eq!(ok_report.new_cache_root, Some(r1.new_cache_root().clone()));
    let client_store = ShardedDiskBlobStore::open_existing(cache_client_ok_dir.join("blobs"))
        .expect("open client blobs");
    assert_eq!(
        get_proof_cache_entry(&client_store, Some(r1.new_cache_root()), &k1).expect("read k1"),
        Some(e1)
    );

    cache_task.await.expect("join bounded cache server");
    cache_srv.close().await;

    // 3c: Same authenticated allowlist verification on `IrohUcmSyncServer`!
    let expected_head = seed_local_ucm_branch(&ucm_srv_dir, "main", "auth_ucm_fn");
    let ucm_srv = IrohUcmSyncServer::bind_with_profile(
        ucm_srv_dir.clone(),
        UcmPushPolicy::ReadOnly,
        Some(server_key.clone()),
        valid_srv_profile,
    )
    .await
    .expect("bind authenticated UCM server");
    // 1 full pull of 1-term branch = 3 RPCs (GetBranchHead + FetchBlobBao(snap) + FetchBlobBao(nfd1)).
    let ucm_task = ucm_srv.spawn_accept_loop_bounded(Some(3));

    let err_ucm_rogue = ucm_pull_over_quic_bao_with_profile(
        &ucm_client_rogue_dir,
        ucm_srv.endpoint_addr(),
        "main",
        Some(rogue_client_key),
        &client_profile,
    )
    .await
    .expect_err("rogue peer must be rejected by authenticated UCM server");
    assert!(
        err_ucm_rogue.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_ucm_rogue}"
    );
    assert_eq!(ucm_srv.served_requests(), 0);

    let ucm_report = ucm_pull_over_quic_bao_with_profile(
        &ucm_client_ok_dir,
        ucm_srv.endpoint_addr(),
        "main",
        Some(allowed_client_key),
        &client_profile,
    )
    .await
    .expect("allowlisted peer must pull from authenticated UCM server");
    assert_eq!(ucm_report.new_head, expected_head);

    ucm_task.await.expect("join bounded UCM server");
    ucm_srv.close().await;
}

// ---------------------------------------------------------------------------
// Test 4: Custom `RemoteNativeExecBridge` + Tamper Rejection E2E
// ---------------------------------------------------------------------------

const BRIDGE_SYMBOL: &str = "noble_bridge_compute_fn";
const BRIDGE_MAC_KEY: [u8; 32] = [0x8b; 32];

fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
    assert!(ro_end >= 4096 && ro_end % 4096 == 0);
    let mut buf = vec![0u8; ro_end + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..ro_end].fill(payload_tag);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_bridge_npkg_v3(
    fx: &CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
    proof_code: &[u8],
    payload_tag: u8,
) -> Vec<u8> {
    let payload = build_bound_x86_64_elf64(exec_text, 8192, payload_tag);
    let syms = [NpkgV3BuildSymbol {
        name: BRIDGE_SYMBOL,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: &fx.proof_for(proof_code).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build bridge .npkg v3")
}

fn make_bridge_policy(
    fx: &'static CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    dag_root: [u8; 32],
    expected_bao_root: [u8; 32],
    allowed_peer: EndpointId,
    npkg_bytes: &[u8],
) -> OwnedRemoteComputePolicy {
    let view = verify_npkg_v3_structural_bytes(npkg_bytes).expect("structural v3");
    let (expected_statements, symbol_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), BRIDGE_SYMBOL)]);
    let mut allowed_source_peers = BTreeSet::new();
    let _ = allowed_source_peers.insert(allowed_peer);
    OwnedRemoteComputePolicy {
        expected_spec_id: spec_id,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
        expected_dag_root: dag_root,
        expected_bao_root,
        expected_branch: "main".to_string(),
        expected_term_path: "compute.bridge".to_string(),
        cont_mac_key: BRIDGE_MAC_KEY,
        allowed_source_peers,
        auth: OwnedRemoteComputeAuth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*view.spec_id()),
            expected_exec_text_blake3: Some(*view.exec_text_blake3()),
            expected_artifact_blake3: Some(*view.artifact_blake3()),
        },
        base_checkpoint: BaseCheckpointRef::Static(&fx.checkpoint),
        expected_symbol_spec_ids: None,
        expected_statements,
        symbol_bindings,
        limits: fx.limits,
        callee_contract: RefinementCalleeContract {
            param_types: vec![
                parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000").expect("in"),
            ],
            return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 1000")
                .expect("out"),
            max_stack_bytes: 128,
            max_insn_bound: 1000,
        },
        fuel_bound: 1000,
        max_stack_bytes: 128,
        expected_backend: ExpectedComputeBackend::NativeRx {
            backend_id: "test_native_os_rx_bridge".to_string(),
        },
    }
}

enum BridgeFault {
    None,
    TamperObservedHash,
    WrongStepsDelta,
    ExceedFuelSteps,
    InvalidExecDigestHex,
    SpoofWrongBackendId,
}

struct RecordingNativeBridge {
    invocations: Arc<AtomicUsize>,
    fault: BridgeFault,
}

impl RemoteNativeExecBridge for RecordingNativeBridge {
    fn wx_backend_id(&self) -> &'static str {
        match self.fault {
            BridgeFault::None
            | BridgeFault::WrongStepsDelta
            | BridgeFault::ExceedFuelSteps
            | BridgeFault::InvalidExecDigestHex => "test_native_os_rx_bridge",
            BridgeFault::TamperObservedHash => "tampered_native_rx_bridge",
            BridgeFault::SpoofWrongBackendId => "spoofed_other_rx_backend",
        }
    }

    fn is_native_os_rx(&self) -> bool {
        true
    }

    fn execute_admitted_npkg(
        &self,
        npkg_bytes: &[u8],
        expected_exec_text_blake3: &[u8; 32],
        step_delta: u64,
    ) -> Result<RemoteNativeExecOutcome, CoreError> {
        let _ = self.invocations.fetch_add(1, Ordering::AcqRel);
        assert!(!npkg_bytes.is_empty(), "admitted npkg_bytes must be non-empty");
        let mut observed = *expected_exec_text_blake3;
        if matches!(self.fault, BridgeFault::TamperObservedHash) {
            observed[0] ^= 0x01;
        }
        let execution_digest_hex = if matches!(self.fault, BridgeFault::InvalidExecDigestHex) {
            "not-valid-hex".to_string()
        } else {
            Blake3Hex32::of_bytes(&observed).to_hex()
        };
        let steps_executed = match self.fault {
            BridgeFault::WrongStepsDelta => step_delta.saturating_add(1),
            BridgeFault::ExceedFuelSteps => 10_000,
            BridgeFault::None
            | BridgeFault::TamperObservedHash
            | BridgeFault::InvalidExecDigestHex
            | BridgeFault::SpoofWrongBackendId => step_delta,
        };
        Ok(RemoteNativeExecOutcome {
            observed_exec_text_blake3: observed,
            execution_digest_hex,
            steps_executed,
        })
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test4_custom_remote_native_exec_bridge_and_tamper_rejection_e2e() {
    let fx = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes([0x51; 32]);
    let contract_id = [0x62; 32];
    let abi_id = [0x73; 32];
    let dag_root = [0x84; 32];
    let key_a = SecretKey::from_bytes(&[0x55; 32]);

    // 4a: Tampered .npkg v3 (swapped machine code) MUST fail Gate-17 SpecHandle BEFORE bridge runs!
    let swapped_npkg = build_bridge_npkg_v3(
        fx,
        spec_id,
        contract_id,
        abi_id,
        X86_ZERO_RET_FORMS[1],
        X86_ZERO_RET_FORMS[0],
        0x11,
    );
    let swapped_bao = encode_bao_stream(&swapped_npkg).expect("encode swapped Bao");
    let swapped_bao_json = serde_json::to_string(&swapped_bao).expect("serialize swapped Bao");
    let swapped_policy = make_bridge_policy(
        fx,
        spec_id,
        contract_id,
        abi_id,
        dag_root,
        swapped_bao.root_hash,
        key_a.public(),
        &swapped_npkg,
    );
    let swapped_calls = Arc::new(AtomicUsize::new(0));
    let peer_swap = IrohUcmComputePeer::bind_loopback(swapped_policy.clone())
        .await
        .expect("bind swap peer")
        .with_native_exec_bridge(Arc::new(RecordingNativeBridge {
            invocations: Arc::clone(&swapped_calls),
            fault: BridgeFault::None,
        }));
    let srv_swap = peer_swap.spawn_accept_loop_bounded(Some(1));
    let tok_swap = peer_swap
        .suspend_local(ContinuationIsaTag::X86_64, 0, 1, 2, 9001)
        .expect("mint token");
    let err_swap = send_raw_teleport_request_over_quic_with_key(
        peer_swap.endpoint_addr(),
        Some(key_a.clone()),
        &UcmComputeWireRequest::TeleportContinuation {
            branch: "main".to_string(),
            term_path: "compute.bridge".to_string(),
            token_hex: tok_swap.to_hex(),
            npkg_bao_json: swapped_bao_json,
            target_steps: 4,
        },
    )
    .await
    .expect_err("swapped machine code must fail Gate-17 SpecHandle");
    assert!(
        err_swap.contains(E_NPKG_V3_CODE_BINDING_MISMATCH),
        "expected {E_NPKG_V3_CODE_BINDING_MISMATCH}, got: {err_swap}"
    );
    assert_eq!(
        swapped_calls.load(Ordering::Acquire),
        0,
        "bridge MUST NEVER be invoked when Gate-17 SpecHandle fails"
    );
    srv_swap.await.expect("join swap server");
    peer_swap.close().await;

    // 4b: Valid .npkg v3 invokes bridge AFTER Gate-17 SpecHandle, propagating wx_backend +
    // native_rx_invoked=true into keyed BLAKE3 result_blake3!
    let valid_code = x86_nop_padded(32);
    let valid_npkg = build_bridge_npkg_v3(
        fx,
        spec_id,
        contract_id,
        abi_id,
        &valid_code,
        &valid_code,
        0x22,
    );
    let valid_bao = encode_bao_stream(&valid_npkg).expect("encode valid Bao");
    let valid_bao_json = serde_json::to_string(&valid_bao).expect("serialize valid Bao");
    let valid_policy = make_bridge_policy(
        fx,
        spec_id,
        contract_id,
        abi_id,
        dag_root,
        valid_bao.root_hash,
        key_a.public(),
        &valid_npkg,
    );

    let ok_calls = Arc::new(AtomicUsize::new(0));
    let peer_a = IrohUcmComputePeer::bind_loopback_with_key(valid_policy.clone(), Some(key_a.clone()))
        .await
        .expect("bind Peer A");
    let peer_b = IrohUcmComputePeer::bind_loopback(valid_policy.clone())
        .await
        .expect("bind Peer B")
        .with_native_exec_bridge(Arc::new(RecordingNativeBridge {
            invocations: Arc::clone(&ok_calls),
            fault: BridgeFault::None,
        }));
    let srv_b = peer_b.spawn_accept_loop_bounded(Some(1));

    let tok_ok = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 2, 100, 200, 9002)
        .expect("suspend Peer A token");
    let ack = peer_a
        .teleport_continuation_to_peer(
            peer_b.endpoint_addr(),
            "main",
            "compute.bridge",
            tok_ok,
            &valid_bao_json,
            7,
        )
        .await
        .expect("teleport with custom RemoteNativeExecBridge must succeed");

    assert_eq!(ok_calls.load(Ordering::Acquire), 1);
    assert!(ack.gate17_admitted);
    assert_eq!(ack.wx_backend, "test_native_os_rx_bridge");
    assert!(ack.native_rx_invoked);

    let npkg_b3 = *blake3::hash(&valid_npkg).as_bytes();
    let struct_view = verify_npkg_v3_structural_bytes(&valid_npkg).expect("structural");
    let art_b3 = *struct_view.artifact_blake3();
    let expected_exec_digest = Blake3Hex32::of_bytes(struct_view.exec_text_blake3());
    assert_eq!(
        ack.native_execution_digest_hex.as_deref(),
        Some(expected_exec_digest.to_hex().as_str())
    );
    let expected_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &BRIDGE_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 9002,
        branch: "main",
        term_path: "compute.bridge",
        resumed_from_step: 2,
        completed_step: 7,
        final_acc0: ack.final_acc0,
        final_acc1: ack.final_acc1,
        wx_generation: ack.wx_generation,
        wx_epoch: ack.wx_epoch,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: ack.replayed_symbol_count,
        gate17_admitted: true,
        wx_backend: "test_native_os_rx_bridge",
        native_rx_invoked: true,
        native_execution_digest: Some(expected_exec_digest.as_bytes()),
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_eq!(ack.result_blake3, expected_digest.to_hex());

    let flipped_flag_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &BRIDGE_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 9002,
        branch: "main",
        term_path: "compute.bridge",
        resumed_from_step: 2,
        completed_step: 7,
        final_acc0: ack.final_acc0,
        final_acc1: ack.final_acc1,
        wx_generation: ack.wx_generation,
        wx_epoch: ack.wx_epoch,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: ack.replayed_symbol_count,
        gate17_admitted: true,
        wx_backend: "test_native_os_rx_bridge",
        native_rx_invoked: false,
        native_execution_digest: Some(expected_exec_digest.as_bytes()),
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(ack.result_blake3, flipped_flag_digest.to_hex());

    let missing_exec_digest = compute_teleport_ack_digest(&TeleportAckDigestInputs {
        mac_key: &BRIDGE_MAC_KEY,
        spec_id: spec_id.as_bytes(),
        dag_root: &dag_root,
        nonce: 9002,
        branch: "main",
        term_path: "compute.bridge",
        resumed_from_step: 2,
        completed_step: 7,
        final_acc0: ack.final_acc0,
        final_acc1: ack.final_acc1,
        wx_generation: ack.wx_generation,
        wx_epoch: ack.wx_epoch,
        rx_vaddr: ack.rx_vaddr,
        npkg_blake3: &npkg_b3,
        artifact_blake3: &art_b3,
        replayed_symbol_count: ack.replayed_symbol_count,
        gate17_admitted: true,
        wx_backend: "test_native_os_rx_bridge",
        native_rx_invoked: true,
        native_execution_digest: None,
        step_transition_kind: REMOTE_COMPUTE_STEP_TRANSITION_KIND,
    });
    assert_ne!(ack.result_blake3, missing_exec_digest.to_hex());

    srv_b.await.expect("join Peer B");
    peer_b.close().await;

    // 4c: Bridge returning a mismatched observed_exec_text_blake3 fails closed E_COMPUTE_REMOTE_TAMPER!
    let tamper_calls = Arc::new(AtomicUsize::new(0));
    let peer_c = IrohUcmComputePeer::bind_loopback(valid_policy.clone())
        .await
        .expect("bind Peer C")
        .with_native_exec_bridge(Arc::new(RecordingNativeBridge {
            invocations: Arc::clone(&tamper_calls),
            fault: BridgeFault::TamperObservedHash,
        }));
    let srv_c = peer_c.spawn_accept_loop_bounded(Some(1));

    let tok_tamper = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 2, 100, 200, 9003)
        .expect("suspend Peer A token 2");
    let err_tamper = peer_a
        .teleport_continuation_to_peer(
            peer_c.endpoint_addr(),
            "main",
            "compute.bridge",
            tok_tamper,
            &valid_bao_json,
            7,
        )
        .await
        .expect_err("bridge returning mismatched observed_exec_text_blake3 must fail closed");
    assert!(
        err_tamper.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_tamper}"
    );
    assert_eq!(tamper_calls.load(Ordering::Acquire), 1);
    assert_eq!(peer_c.admitted_count(), 0);
    assert_eq!(peer_c.rejected_count(), 1);

    srv_c.await.expect("join Peer C");
    peer_c.close().await;

    // 4d (P1-2): Bridge returning wrong steps_executed (delta mismatch, fuel exceed) or invalid
    // execution_digest_hex fails closed!
    for (nonce, fault, expected_code) in [
        (9004u64, BridgeFault::WrongStepsDelta, E_COMPUTE_REMOTE_TAMPER),
        (9005u64, BridgeFault::ExceedFuelSteps, E_COMPUTE_FUEL_EXCEEDED),
        (9006u64, BridgeFault::InvalidExecDigestHex, E_COMPUTE_REMOTE_TAMPER),
    ] {
        let calls = Arc::new(AtomicUsize::new(0));
        let peer_fault = IrohUcmComputePeer::bind_loopback(valid_policy.clone())
            .await
            .expect("bind fault peer")
            .with_native_exec_bridge(Arc::new(RecordingNativeBridge {
                invocations: Arc::clone(&calls),
                fault,
            }));
        let srv_fault = peer_fault.spawn_accept_loop_bounded(Some(1));
        let tok = peer_a
            .suspend_local(ContinuationIsaTag::X86_64, 2, 100, 200, nonce)
            .expect("suspend fault token");
        let err = peer_a
            .teleport_continuation_to_peer(
                peer_fault.endpoint_addr(),
                "main",
                "compute.bridge",
                tok,
                &valid_bao_json,
                7,
            )
            .await
            .expect_err("faulty bridge outcome must fail closed");
        assert!(
            err.contains(expected_code),
            "expected {expected_code}, got: {err}"
        );
        assert_eq!(calls.load(Ordering::Acquire), 1);
        assert_eq!(peer_fault.admitted_count(), 0);
        assert_eq!(peer_fault.rejected_count(), 1);
        srv_fault.await.expect("join fault server");
        peer_fault.close().await;
    }

    // 4e (P1-3): Client expecting NativeRx { backend_id: "test_native_os_rx_bridge" } rejects BOTH
    // a simulated downgrade (server with NO bridge) AND a spoofed wrong backend_id!
    let peer_sim = IrohUcmComputePeer::bind_loopback(valid_policy.clone())
        .await
        .expect("bind simulated-downgrade peer");
    let srv_sim = peer_sim.spawn_accept_loop_bounded(Some(1));
    let tok_sim = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 2, 100, 200, 9007)
        .expect("suspend sim token");
    let err_downgrade = peer_a
        .teleport_continuation_to_peer(
            peer_sim.endpoint_addr(),
            "main",
            "compute.bridge",
            tok_sim,
            &valid_bao_json,
            7,
        )
        .await
        .expect_err("client expecting NativeRx must reject simulated downgrade");
    assert!(
        err_downgrade.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_downgrade}"
    );
    srv_sim.await.expect("join sim server");
    peer_sim.close().await;

    let spoof_calls = Arc::new(AtomicUsize::new(0));
    let peer_spoof = IrohUcmComputePeer::bind_loopback(valid_policy)
        .await
        .expect("bind spoof-backend peer")
        .with_native_exec_bridge(Arc::new(RecordingNativeBridge {
            invocations: Arc::clone(&spoof_calls),
            fault: BridgeFault::SpoofWrongBackendId,
        }));
    let srv_spoof = peer_spoof.spawn_accept_loop_bounded(Some(1));
    let tok_spoof = peer_a
        .suspend_local(ContinuationIsaTag::X86_64, 2, 100, 200, 9008)
        .expect("suspend spoof token");
    let err_spoof = peer_a
        .teleport_continuation_to_peer(
            peer_spoof.endpoint_addr(),
            "main",
            "compute.bridge",
            tok_spoof,
            &valid_bao_json,
            7,
        )
        .await
        .expect_err("client expecting NativeRx must reject spoofed wrong backend_id");
    assert!(
        err_spoof.contains(E_COMPUTE_REMOTE_TAMPER),
        "expected {E_COMPUTE_REMOTE_TAMPER}, got: {err_spoof}"
    );
    srv_spoof.await.expect("join spoof server");
    peer_spoof.close().await;
    peer_a.close().await;
}

// ---------------------------------------------------------------------------
// Test 5 (P2-1): UCM Sync Pull > 1,024 Blobs Across Connection Rotation
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test5_ucm_sync_pull_over_1024_blobs_connection_rotation() {
    let dir = TempDirGuard::create("ucm_rotate_1050");
    let srv_dir = dir.path().join("ucm_srv");
    let dst_dir = dir.path().join("ucm_dst");

    const TERM_COUNT: usize = 1050;
    let mut store = LocalOfflineStore::open(srv_dir.clone()).expect("open srv store");
    let mut snap = NamespaceSnapshot::empty();
    for idx in 0..TERM_COUNT {
        let src = format!(
            "fn rot_{idx:04}(%a: i64) -> i64 {{\n  %k = const {idx}\n  %s = i64.add %a, %k\n  ret %s\n}}\n"
        );
        let (dag_blob, dag_root, dag_wire) = lower_nssa_to_nfd1(&src);
        store
            .put_blob_verified(&dag_blob, &dag_wire)
            .expect("put NFD1 blob");
        let path = UcmPath::parse(&format!("rot.t{idx:04}")).expect("parse path");
        let binding = TermBinding {
            dag_root,
            dag_blob,
            signature_digest: digest_of(&format!("sig:rot:{idx}")),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            spec_id: None,
            doc_summary: String::new(),
        };
        snap = add_term(&snap, &path, binding).expect("add term");
    }
    let expected_head = put_snapshot(&mut store, &snap).expect("put snapshot");
    let branch = UcmBranchName::parse("main").expect("branch name");
    let lock = UcmBranchHeadLock::acquire(&srv_dir, &branch).expect("acquire branch lock");
    write_ucm_branch_head_locked(&srv_dir, &branch, &lock, &expected_head)
        .expect("write branch head");

    let server = IrohUcmSyncServer::bind_loopback(srv_dir.clone())
        .await
        .expect("bind UCM server");
    let accept_task = server.spawn_accept_loop();

    let report = ucm_pull_over_quic_bao(&dst_dir, server.endpoint_addr(), "main")
        .await
        .expect("1050-blob UCM pull must rotate QUIC connections cleanly");
    assert_eq!(report.new_head, expected_head);
    assert_eq!(report.blobs_transferred, TERM_COUNT + 1);
    assert!(
        report.wire_fetches > MAX_STREAMS_PER_CONN,
        "expected wire_fetches ({}) > MAX_STREAMS_PER_CONN ({MAX_STREAMS_PER_CONN})",
        report.wire_fetches
    );
    assert!(report.bao_verified);
    assert!(!report.execution_admitted);

    let dst_store = LocalOfflineStore::open_existing(dst_dir.clone()).expect("open dst store");
    let pulled_snap = get_snapshot(&dst_store, &expected_head).expect("load pulled snapshot");
    assert_eq!(pulled_snap.terms.len(), TERM_COUNT);

    server.close().await;
    let _ = accept_task.await;
}

// ---------------------------------------------------------------------------
// Test 6 (P1-1 / P2-3 / P2-4): `ucm-serve` Strict Parser + Default ReadOnly +
// `ucm-pull` / `ucm-push` Authenticated Multi-Host CLI Flags
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test6_ucm_cli_strict_serve_parser_readonly_default_and_authenticated_pull() {
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let dir = TempDirGuard::create("ucm_cli_auth");
    let srv_dir = dir.path().join("srv");
    let dst_dir = dir.path().join("dst");

    let srv_key = SecretKey::from_bytes(&[0x71; 32]);
    let client_key = SecretKey::from_bytes(&[0x72; 32]);
    let srv_key_path = dir.path().join("srv.key");
    let client_key_path = dir.path().join("client.key");
    fs::write(&srv_key_path, hex::encode(srv_key.to_bytes())).expect("write srv key");
    fs::write(&client_key_path, hex::encode(client_key.to_bytes())).expect("write client key");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&srv_key_path, fs::Permissions::from_mode(0o600)).expect("chmod srv");
        fs::set_permissions(&client_key_path, fs::Permissions::from_mode(0o600))
            .expect("chmod client");
    }

    // Strict single-pass parser rejects unknown, duplicate, and flag-like values on ucm-serve.
    for bad_args in [
        vec!["ucm-serve", "--store-dir", "/tmp/x", "--bogus-flag", "1"],
        vec!["ucm-serve", "--store-dir", "/tmp/a", "--store-dir", "/tmp/b"],
        vec!["ucm-serve", "--store-dir", "--read-only"],
        vec!["ucm-serve", "--store-dir=/tmp/a", "--read-only", "--read-only"],
    ] {
        let out = std::process::Command::new(bin)
            .args(&bad_args)
            .output()
            .expect("run ucm-serve bad args");
        assert!(
            !out.status.success(),
            "expected ucm-serve to reject {bad_args:?}"
        );
    }

    // AuthenticatedBind without --read-only / --allow-push-peer defaults to ReadOnly (not
    // AllowLoopbackFastForward) and serves an authenticated `ucm-pull` cleanly!
    let expected_head = seed_local_ucm_branch(&srv_dir, "main", "cli_auth_fn");
    let mut child = std::process::Command::new(bin)
        .args([
            "ucm-serve",
            "--store-dir",
            &srv_dir.display().to_string(),
            "--max-requests=3",
            "--bind-addr=127.0.0.1:0",
            "--secret-key-file",
            &srv_key_path.display().to_string(),
            "--allow-peer",
            &client_key.public().to_string(),
        ])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn authenticated ucm-serve");

    use std::io::BufRead as _;
    let stdout = child.stdout.take().expect("take stdout");
    let mut reader = std::io::BufReader::new(stdout);
    let mut banner_line = String::new();
    reader.read_line(&mut banner_line).expect("read banner");
    let banner: serde_json::Value =
        serde_json::from_str(banner_line.trim()).expect("parse ucm-serve banner JSON");
    assert_eq!(banner["bind_profile"], "authenticated_bind");
    assert_eq!(banner["push_policy"], "read_only");
    let addr_json = banner["endpoint_addr_json"]
        .as_str()
        .expect("endpoint_addr_json")
        .to_string();

    let pull_out = std::process::Command::new(bin)
        .args([
            "ucm-pull",
            "--store-dir",
            &dst_dir.display().to_string(),
            "--peer-addr-json",
            &addr_json,
            "--branch=main",
            "--bind-addr=127.0.0.1:0",
            "--secret-key-file",
            &client_key_path.display().to_string(),
            "--allow-peer",
            &srv_key.public().to_string(),
        ])
        .output()
        .expect("run authenticated ucm-pull");
    assert!(
        pull_out.status.success(),
        "authenticated ucm-pull failed:\n{}",
        String::from_utf8_lossy(&pull_out.stderr)
    );
    let pull_json: serde_json::Value =
        serde_json::from_slice(&pull_out.stdout).expect("parse ucm-pull JSON");
    assert_eq!(pull_json["bind_profile"], "authenticated_bind");
    assert_eq!(pull_json["new_head"], expected_head.to_hex());

    let srv_status = child.wait().expect("wait bounded ucm-serve");
    assert!(srv_status.success(), "ucm-serve exited abnormally");
}

// ---------------------------------------------------------------------------
// Test 7 (P3-1 / P3-2): IPv4 Broadcast & IPv4-Mapped IPv6 Rejection +
// AuthenticatedBind Startup Subset Invariant for UcmPushPolicy
// ---------------------------------------------------------------------------

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test7_authenticated_ip_broadcast_mapped_v6_and_push_subset_rejected() {
    let dir = TempDirGuard::create("p3_ip_and_push_subset");
    let srv_dir = dir.path().join("ucm_srv");

    let server_key = SecretKey::from_bytes(&[0x91; 32]);
    let peer_a_key = SecretKey::from_bytes(&[0x92; 32]);
    let peer_b_key = SecretKey::from_bytes(&[0x93; 32]);
    let bind_addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));

    let mut allowed_a: BTreeSet<EndpointId> = BTreeSet::new();
    let _ = allowed_a.insert(peer_a_key.public());
    let profile_a = TransportBindProfile::AuthenticatedBind {
        bind_addr,
        allowed_peers: allowed_a.clone(),
    };

    // P3-1: IPv4 broadcast and IPv4-mapped IPv6 unspecified/multicast/broadcast MUST fail
    // closed with E_TRANSPORT_ADDR_FORBIDDEN under AuthenticatedBind!
    for addr_str in [
        "255.255.255.255:4433",
        "[::ffff:0.0.0.0]:4433",
        "[::ffff:224.0.0.1]:4433",
        "[::ffff:255.255.255.255]:4433",
        "[::]:4433",
        "[ff02::1]:4433",
    ] {
        let sa: SocketAddr = addr_str.parse().expect("parse forbidden test SocketAddr");
        let peer = EndpointAddr::from_parts(peer_a_key.public(), [TransportAddr::Ip(sa)]);
        let err = validate_peer_addr_for_profile(&peer, &profile_a)
            .expect_err("forbidden authenticated peer IP must fail closed");
        assert!(
            err.to_string().contains(E_TRANSPORT_ADDR_FORBIDDEN),
            "expected {E_TRANSPORT_ADDR_FORBIDDEN} for `{addr_str}`, got: {err}"
        );
    }

    // Valid unicast IPv4-mapped IPv6 peer address with non-zero port remains accepted.
    let valid_v6_sa: SocketAddr = "[::ffff:192.0.2.1]:4433"
        .parse()
        .expect("parse valid unicast v4-mapped v6");
    let valid_v6_peer =
        EndpointAddr::from_parts(peer_a_key.public(), [TransportAddr::Ip(valid_v6_sa)]);
    validate_peer_addr_for_profile(&valid_v6_peer, &profile_a)
        .expect("valid unicast IPv4-mapped IPv6 address must be allowed");

    // P3-2: Under AuthenticatedBind { allowed_peers: {A} }, empty, disjoint {B}, or superset
    // {A, B} AllowAuthorizedPeers push policies MUST fail closed at bind_with_profile!
    let mut push_b: BTreeSet<EndpointId> = BTreeSet::new();
    let _ = push_b.insert(peer_b_key.public());
    let mut push_ab: BTreeSet<EndpointId> = BTreeSet::new();
    let _ = push_ab.insert(peer_a_key.public());
    let _ = push_ab.insert(peer_b_key.public());

    for (label, bad_push_peers) in [
        ("empty", BTreeSet::new()),
        ("disjoint_B", push_b),
        ("superset_AB", push_ab),
    ] {
        let err = IrohUcmSyncServer::bind_with_profile(
            srv_dir.clone(),
            UcmPushPolicy::AllowAuthorizedPeers(bad_push_peers),
            Some(server_key.clone()),
            profile_a.clone(),
        )
        .await
        .err()
        .expect("invalid push_peers under AuthenticatedBind must fail closed");
        assert!(
            err.to_string().contains(E_TRANSPORT_AUTH_REQUIRED),
            "expected {E_TRANSPORT_AUTH_REQUIRED} for push_peers={label}, got: {err}"
        );
    }

    // Valid non-empty subset {A} <= {A} binds cleanly.
    let ok_srv = IrohUcmSyncServer::bind_with_profile(
        srv_dir,
        UcmPushPolicy::AllowAuthorizedPeers(allowed_a),
        Some(server_key),
        profile_a,
    )
    .await
    .expect("subset push_peers under AuthenticatedBind must succeed");
    ok_srv.close().await;
}
