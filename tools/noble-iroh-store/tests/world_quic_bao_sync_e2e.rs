#![forbid(unsafe_code)]
//! Live End-to-End Iroh QUIC + 4 KiB Bao Subtree Sync tests against `noble_store_core::merkle_world`,
//! `ShardedDiskBlobStore`, and `AtomicWorldRootRef`.
//!
//! Proves:
//! 1. O(log N + delta) Merkle subtree reconciliation over real loopback Iroh QUIC with 4 KiB Bao
//!    streaming skips unchanged HAMT subtrees across 100 shared Pareto entries and syncs 3 new
//!    entries in far fewer than 40 wire fetches.
//! 2. Any 1-byte wire tamper (in Bao chunk data OR forged re-encoded Bao stream) fails closed
//!    BEFORE returning bytes or advancing Peer B's `AtomicWorldRootRef`.

use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use iroh::endpoint::presets;
use iroh::Endpoint;
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, E_BAO_ROOT_MISMATCH};
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    sync_world_over_quic_bao, IrohPeerNode, IrohRemoteClient, IrohWorldSyncClient,
    IrohWorldSyncServer, WorldMerkleRequest, WorldMerkleResponse, NOBLE_WORLD_MERKLE_ALPN,
};
use noble_iroh_store::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_store_core::merkle_world::{
    commit_world_root, encode_nmd1_node, insert_pareto_candidate, load_world_root,
    resolve_pareto_optimal, ParetoCandidate, ParetoCandidateInput, WorldNodeKind,
    WorldRootCommitInput, E_MERKLE_WORLD_BLOB_NOT_FOUND, E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE, NPKG_V3_MAGIC,
};

static WORLD_SYNC_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

fn make_temp_store_dir(label: &str) -> PathBuf {
    let seq = WORLD_SYNC_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-world-quic-bao-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp store dir");
    dir
}

fn spec_digest_for(idx: u64) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(format!("noble-world-quic-spec-{idx:04}").as_bytes())
}

fn npkg_bytes_for(idx: u64) -> Vec<u8> {
    let mut bytes = Vec::from(NPKG_V3_MAGIC);
    bytes.extend_from_slice(format!("npkg-{idx:04}").as_bytes());
    bytes
}

fn proof_bytes_for(idx: u64) -> Vec<u8> {
    format!("proof-{idx:04}").into_bytes()
}

fn make_pareto_candidate(idx: u64) -> ParetoCandidate {
    let npkg = npkg_bytes_for(idx);
    let proof = proof_bytes_for(idx);
    ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_digest_for(idx),
        isa_tag: "x86_64_avx2".to_string(),
        npkg_blob_blake3: Blake3Hex32::of_bytes(&npkg),
        proof_blob_blake3: Blake3Hex32::of_bytes(&proof),
        step_bound: 1000 + idx,
        stack_bytes: 256,
        code_bytes: 512,
        ct_level: 2,
        dep_cut_mask: 0,
    })
    .expect("valid ParetoCandidate")
}

fn store_and_make_pareto_candidate<S: SlotStoragePort>(
    storage: &mut S,
    idx: u64,
) -> ParetoCandidate {
    let npkg = npkg_bytes_for(idx);
    let npkg_digest = Blake3Hex32::of_bytes(&npkg);
    storage
        .put_blob_verified(&npkg_digest, &npkg)
        .expect("store npkg v3");
    let proof = proof_bytes_for(idx);
    let proof_digest = Blake3Hex32::of_bytes(&proof);
    storage
        .put_blob_verified(&proof_digest, &proof)
        .expect("store proof");
    make_pareto_candidate(idx)
}

#[derive(Clone, Copy)]
enum TamperMode {
    FlipBaoChunkByte,
    ForgeReencodedBaoPayload,
}

async fn spawn_hostile_world_server(
    store: Arc<ShardedDiskBlobStore>,
    world_root: Blake3Hex32,
    mode: TamperMode,
) -> (iroh::EndpointAddr, Endpoint, tokio::task::JoinHandle<()>) {
    let endpoint = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind loopback addr")
        .alpns(vec![NOBLE_WORLD_MERKLE_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind hostile loopback endpoint");
    let addr = endpoint.addr();
    let ep_task = endpoint.clone();

    let handle = tokio::spawn(async move {
        while let Some(incoming) = ep_task.accept().await {
            let Ok(conn) = incoming.await else {
                continue;
            };
            let store_conn = Arc::clone(&store);
            let root_conn = world_root.clone();
            tokio::spawn(async move {
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let mut len_buf = [0u8; 4];
                    if recv.read_exact(&mut len_buf).await.is_err() {
                        break;
                    }
                    let req_len = u32::from_be_bytes(len_buf) as usize;
                    let mut req_buf = vec![0u8; req_len];
                    if recv.read_exact(&mut req_buf).await.is_err() {
                        break;
                    }
                    let Ok(req) = serde_json::from_slice::<WorldMerkleRequest>(&req_buf) else {
                        break;
                    };
                    let resp = match req {
                        WorldMerkleRequest::GetWorldRoot => WorldMerkleResponse::WorldRoot {
                            root_hex: Some(root_conn.to_hex()),
                        },
                        WorldMerkleRequest::GetBlobBao { hash_hex } => {
                            let digest = Blake3Hex32::parse_hex(&hash_hex).expect("valid hex");
                            match SlotStoragePort::get_blob(store_conn.as_ref(), &digest)
                                .expect("read peer A blob")
                            {
                                Some(mut bytes) => {
                                    let bao_stream = match mode {
                                        TamperMode::FlipBaoChunkByte => {
                                            let mut s = encode_bao_stream(&bytes)
                                                .expect("encode valid bao stream");
                                            s.packets[0].data[0] ^= 0x01;
                                            s
                                        }
                                        TamperMode::ForgeReencodedBaoPayload => {
                                            bytes[0] ^= 0x01;
                                            encode_bao_stream(&bytes)
                                                .expect("encode tampered payload")
                                        }
                                    };
                                    let bao_json = serde_json::to_string(&bao_stream)
                                        .expect("serialize tampered bao stream");
                                    WorldMerkleResponse::BlobBao { bao_json }
                                }
                                None => WorldMerkleResponse::NotFound,
                            }
                        }
                    };
                    let resp_bytes = serde_json::to_vec(&resp).expect("serialize hostile resp");
                    let len_u32 = u32::try_from(resp_bytes.len()).expect("len u32");
                    if send.write_all(&[0x00u8]).await.is_err()
                        || send.write_all(&len_u32.to_be_bytes()).await.is_err()
                        || send.write_all(&resp_bytes).await.is_err()
                    {
                        break;
                    }
                    let _ = send.finish();
                }
            });
        }
    });

    (addr, endpoint, handle)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_merkle_subtree_sync_skips_unchanged_subtrees() {
    let dir_a = make_temp_store_dir("peer-a");
    let dir_b = make_temp_store_dir("peer-b");

    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open peer A blobs");
    let ref_a = AtomicWorldRootRef::open(dir_a.clone()).expect("open peer A root ref");

    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open peer B blobs");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open peer B root ref");

    // Populate Peer A and Peer B with 100 identical shared Pareto frontier entries.
    let mut pareto_a: Option<Blake3Hex32> = None;
    let mut pareto_b: Option<Blake3Hex32> = None;
    for idx in 0u64..100u64 {
        let cand_a = store_and_make_pareto_candidate(&mut store_a, idx);
        let rec_a = insert_pareto_candidate(&mut store_a, pareto_a.as_ref(), cand_a)
            .expect("insert shared candidate into Peer A");
        pareto_a = Some(rec_a.new_pareto_root().clone());

        let cand_b = store_and_make_pareto_candidate(&mut store_b, idx);
        let rec_b = insert_pareto_candidate(&mut store_b, pareto_b.as_ref(), cand_b)
            .expect("insert shared candidate into Peer B");
        pareto_b = Some(rec_b.new_pareto_root().clone());
    }
    assert_eq!(
        pareto_a, pareto_b,
        "shared 100-entry HAMT root must be identical"
    );

    let shared_snap_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, pareto_a.clone(), None, None),
    )
    .expect("commit shared genesis on Peer A");
    ref_a
        .swap_atomic(&shared_snap_a)
        .expect("swap Peer A shared root");

    let shared_snap_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, pareto_b.clone(), None, None),
    )
    .expect("commit shared genesis on Peer B");
    ref_b
        .swap_atomic(&shared_snap_b)
        .expect("swap Peer B shared root");
    assert_eq!(
        shared_snap_a.world_root_blake3(),
        shared_snap_b.world_root_blake3()
    );

    // Add 3 new entries ONLY on Peer A and commit a new monotonic WorldRootSnapshot.
    for idx in 100u64..103u64 {
        let cand_a = store_and_make_pareto_candidate(&mut store_a, idx);
        let rec_a = insert_pareto_candidate(&mut store_a, pareto_a.as_ref(), cand_a)
            .expect("insert new candidate into Peer A");
        pareto_a = Some(rec_a.new_pareto_root().clone());
    }
    let next_snap_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&shared_snap_a, None, pareto_a.clone(), None, None)
            .expect("next_from input"),
    )
    .expect("commit delta snapshot on Peer A");
    let peer_a_root = next_snap_a.world_root_blake3().clone();
    ref_a
        .swap_atomic(&next_snap_a)
        .expect("swap Peer A delta root");
    assert_ne!(&peer_a_root, shared_snap_b.world_root_blake3());

    // Start real loopback IrohWorldSyncServer on Peer A and reconcile Peer B over QUIC + Bao.
    let server = IrohWorldSyncServer::bind_loopback(Arc::new(store_a), ref_a)
        .await
        .expect("bind Peer A world sync server");
    let peer_a_addr = server.endpoint_addr();
    let accept_handle = server.spawn_accept_loop();

    let report = sync_world_over_quic_bao(&mut store_b, &ref_b, peer_a_addr)
        .expect("live QUIC+Bao Merkle subtree sync must succeed");

    eprintln!(
        "QUIC+Bao sync report (100 shared + 3 delta): wire_fetches={}, blobs_transferred={}, subtrees_skipped={}, nodes_visited={}",
        report.wire_fetches,
        report.blobs_transferred,
        report.subtrees_skipped,
        report.nodes_visited
    );

    assert_eq!(
        report.old_world_root.as_ref(),
        Some(shared_snap_b.world_root_blake3())
    );
    assert_eq!(report.new_world_root, peer_a_root);
    assert!(
        report.subtrees_skipped > 0,
        "expected unchanged HAMT subtrees to be skipped"
    );
    assert!(
        report.wire_fetches > 0 && report.wire_fetches < 40,
        "expected O(log N + delta) wire fetches < 40, got {}",
        report.wire_fetches
    );
    assert!(report.bao_verified);
    assert_eq!(
        ref_b.read_current().expect("read Peer B root"),
        Some(peer_a_root.clone())
    );

    // Verify all 3 new entries AND sampled shared entries resolve on Peer B.
    let synced_snap_b = load_world_root(&store_b, &peer_a_root).expect("load synced Peer B root");
    for idx in [0u64, 50, 99, 100, 101, 102] {
        let resolved = resolve_pareto_optimal(
            &store_b,
            synced_snap_b.pareto_egraph_root(),
            &spec_digest_for(idx),
            "x86_64_avx2",
            u64::MAX,
            0,
        )
        .expect("resolve Pareto candidate on Peer B")
        .expect("expected Pareto candidate to be present on Peer B");
        let expected = make_pareto_candidate(idx);
        assert_eq!(resolved.step_bound(), expected.step_bound());
        assert_eq!(resolved.npkg_blob_blake3(), expected.npkg_blob_blake3());
        assert!(
            SlotStoragePort::get_blob(&store_b, resolved.npkg_blob_blake3())
                .expect("read synced npkg v3")
                .is_some(),
            "transitive .npkg v3 blob for idx {idx} must be present on Peer B"
        );
        assert!(
            SlotStoragePort::get_blob(&store_b, resolved.proof_blob_blake3())
                .expect("read synced proof")
                .is_some(),
            "transitive proof blob for idx {idx} must be present on Peer B"
        );
    }

    accept_handle.abort();
    server.close().await;
    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_rejects_one_byte_wire_tamper_fail_closed() {
    let dir_a = make_temp_store_dir("tamper-a");
    let dir_b = make_temp_store_dir("tamper-b");

    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open Peer A blobs");
    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open Peer B blobs");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open Peer B root ref");

    let cand0_a = store_and_make_pareto_candidate(&mut store_a, 0);
    let rec0_a = insert_pareto_candidate(&mut store_a, None, cand0_a)
        .expect("insert genesis candidate Peer A");
    let cand0_b = store_and_make_pareto_candidate(&mut store_b, 0);
    let rec0_b = insert_pareto_candidate(&mut store_b, None, cand0_b)
        .expect("insert genesis candidate Peer B");

    let snap0_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(rec0_a.new_pareto_root().clone()), None, None),
    )
    .expect("commit genesis Peer A");
    let snap0_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, Some(rec0_b.new_pareto_root().clone()), None, None),
    )
    .expect("commit genesis Peer B");
    let initial_b_root = snap0_b.world_root_blake3().clone();
    ref_b
        .swap_atomic(&snap0_b)
        .expect("set Peer B initial root");

    let cand1_a = store_and_make_pareto_candidate(&mut store_a, 1);
    let rec1_a = insert_pareto_candidate(&mut store_a, Some(rec0_a.new_pareto_root()), cand1_a)
        .expect("insert new candidate on Peer A");
    let snap1_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &snap0_a,
            None,
            Some(rec1_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("next_from Peer A"),
    )
    .expect("commit Peer A delta");
    let peer_a_root = snap1_a.world_root_blake3().clone();
    let store_a_arc = Arc::new(store_a);

    // Attack 1: Hostile peer flips 1 byte in a Bao chunk packet payload -> E_BAO_ROOT_MISMATCH.
    let (hostile_addr_1, ep_1, h_1) = spawn_hostile_world_server(
        Arc::clone(&store_a_arc),
        peer_a_root.clone(),
        TamperMode::FlipBaoChunkByte,
    )
    .await;
    let err_1 = sync_world_over_quic_bao(&mut store_b, &ref_b, hostile_addr_1)
        .expect_err("1-byte Bao chunk tamper MUST fail closed");
    assert!(
        err_1.contains(E_BAO_ROOT_MISMATCH),
        "expected {E_BAO_ROOT_MISMATCH}, got: {err_1}"
    );
    assert_eq!(
        ref_b
            .read_current()
            .expect("read Peer B root after attack 1"),
        Some(initial_b_root.clone()),
        "Peer B AtomicWorldRootRef must remain untouched after Bao tamper"
    );
    assert!(
        SlotStoragePort::get_blob(&store_b, &peer_a_root)
            .expect("query Peer B blobs")
            .is_none(),
        "tampered world root blob must never be persisted to Peer B"
    );
    h_1.abort();
    ep_1.close().await;

    // Attack 2: Hostile peer flips 1 byte AND re-encodes a self-consistent Bao root -> BLAKE3 mismatch.
    let (hostile_addr_2, ep_2, h_2) = spawn_hostile_world_server(
        Arc::clone(&store_a_arc),
        peer_a_root.clone(),
        TamperMode::ForgeReencodedBaoPayload,
    )
    .await;
    let err_2 = sync_world_over_quic_bao(&mut store_b, &ref_b, hostile_addr_2)
        .expect_err("re-encoded forged Bao payload MUST fail closed on BLAKE3 digest mismatch");
    assert!(
        err_2.contains("digest mismatch"),
        "expected BLAKE3 digest mismatch error, got: {err_2}"
    );
    assert_eq!(
        ref_b
            .read_current()
            .expect("read Peer B root after attack 2"),
        Some(initial_b_root),
        "Peer B AtomicWorldRootRef must remain untouched after forged Bao payload"
    );
    assert!(
        SlotStoragePort::get_blob(&store_b, &peer_a_root)
            .expect("query Peer B blobs")
            .is_none(),
        "forged world root blob must never be persisted to Peer B"
    );
    h_2.abort();
    ep_2.close().await;

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn p1_1_bind_loopback_binds_strictly_loopback_ips_only() {
    let dir = make_temp_store_dir("loopback-only");
    let store = Arc::new(ShardedDiskBlobStore::open(dir.join("blobs")).expect("open blobs"));
    let root_ref = AtomicWorldRootRef::open(dir.clone()).expect("open ref");

    let peer_node = IrohPeerNode::bind_loopback().await.expect("peer bind");
    let peer_ips: Vec<SocketAddr> = peer_node.endpoint_addr().ip_addrs().copied().collect();
    assert!(!peer_ips.is_empty());
    assert!(
        peer_ips.iter().all(|sa| sa.ip().is_loopback()),
        "IrohPeerNode bound non-loopback IP: {peer_ips:?}"
    );

    let world_server = IrohWorldSyncServer::bind_loopback(store, root_ref)
        .await
        .expect("world server bind");
    let srv_ips: Vec<SocketAddr> = world_server.endpoint_addr().ip_addrs().copied().collect();
    assert!(!srv_ips.is_empty());
    assert!(
        srv_ips.iter().all(|sa| sa.ip().is_loopback()),
        "IrohWorldSyncServer bound non-loopback IP: {srv_ips:?}"
    );

    let remote_client = IrohRemoteClient::bind_loopback(vec![peer_node.endpoint_addr()])
        .await
        .expect("remote client bind");
    let world_client = IrohWorldSyncClient::bind_loopback(world_server.endpoint_addr())
        .await
        .expect("world client bind");

    world_client.close().await;
    remote_client.close().await;
    world_server.close().await;
    peer_node.close().await;
    let _ = fs::remove_dir_all(&dir);
}

async fn spawn_raw_world_root_server(
    store: Arc<ShardedDiskBlobStore>,
    advertised_root: Blake3Hex32,
) -> (iroh::EndpointAddr, Endpoint, tokio::task::JoinHandle<()>) {
    let endpoint = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind loopback addr")
        .alpns(vec![NOBLE_WORLD_MERKLE_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind raw world server");
    let addr = endpoint.addr();
    let ep_task = endpoint.clone();

    let handle = tokio::spawn(async move {
        while let Some(incoming) = ep_task.accept().await {
            let Ok(conn) = incoming.await else {
                continue;
            };
            let store_conn = Arc::clone(&store);
            let root_conn = advertised_root.clone();
            tokio::spawn(async move {
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let mut len_buf = [0u8; 4];
                    if recv.read_exact(&mut len_buf).await.is_err() {
                        break;
                    }
                    let req_len = u32::from_be_bytes(len_buf) as usize;
                    let mut req_buf = vec![0u8; req_len];
                    if recv.read_exact(&mut req_buf).await.is_err() {
                        break;
                    }
                    let Ok(req) = serde_json::from_slice::<WorldMerkleRequest>(&req_buf) else {
                        break;
                    };
                    let resp = match req {
                        WorldMerkleRequest::GetWorldRoot => WorldMerkleResponse::WorldRoot {
                            root_hex: Some(root_conn.to_hex()),
                        },
                        WorldMerkleRequest::GetBlobBao { hash_hex } => {
                            let digest = Blake3Hex32::parse_hex(&hash_hex).expect("valid hex");
                            match SlotStoragePort::get_blob(store_conn.as_ref(), &digest)
                                .expect("read blob")
                            {
                                Some(bytes) => {
                                    let bao = encode_bao_stream(&bytes).expect("encode bao");
                                    let bao_json = serde_json::to_string(&bao).expect("json");
                                    WorldMerkleResponse::BlobBao { bao_json }
                                }
                                None => WorldMerkleResponse::NotFound,
                            }
                        }
                    };
                    let resp_bytes = serde_json::to_vec(&resp).expect("ser");
                    let len_u32 = u32::try_from(resp_bytes.len()).expect("len u32");
                    if send.write_all(&[0x00u8]).await.is_err()
                        || send.write_all(&len_u32.to_be_bytes()).await.is_err()
                        || send.write_all(&resp_bytes).await.is_err()
                    {
                        break;
                    }
                    let _ = send.finish();
                }
            });
        }
    });

    (addr, endpoint, handle)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_rejects_u64_max_downgrade_diverged_and_missing_npkg() {
    let dir_a = make_temp_store_dir("byz-a");
    let dir_b = make_temp_store_dir("byz-b");
    let mut store_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open A");
    let mut store_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open B");
    let ref_b = AtomicWorldRootRef::open(dir_b.clone()).expect("open ref B");

    // Set Peer B to legitimate Gen-2 (parent Gen-1).
    let c0_b = store_and_make_pareto_candidate(&mut store_b, 0);
    let r0_b = insert_pareto_candidate(&mut store_b, None, c0_b).expect("r0_b");
    let g1_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::genesis(None, Some(r0_b.new_pareto_root().clone()), None, None),
    )
    .expect("g1_b");
    let c1_b = store_and_make_pareto_candidate(&mut store_b, 1);
    let r1_b =
        insert_pareto_candidate(&mut store_b, Some(r0_b.new_pareto_root()), c1_b).expect("r1_b");
    let g2_b = commit_world_root(
        &mut store_b,
        WorldRootCommitInput::next_from(
            &g1_b,
            None,
            Some(r1_b.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("next g2_b"),
    )
    .expect("g2_b");
    ref_b.swap_atomic(&g2_b).expect("set B gen2");

    // Populate Peer A with:
    // (1) u64::MAX lockout root
    let mut max_payload = Vec::new();
    max_payload.extend_from_slice(&u64::MAX.to_le_bytes());
    max_payload.extend_from_slice(&[0u8; 5]);
    let max_wire = encode_nmd1_node(WorldNodeKind::WorldRoot, &max_payload).expect("encode max");
    let max_root = Blake3Hex32::of_bytes(&max_wire);
    store_a
        .put_blob_verified(&max_root, &max_wire)
        .expect("put max");

    // (2) Gen-1 downgrade root (identical to g1_b)
    let c0_a = store_and_make_pareto_candidate(&mut store_a, 0);
    let r0_a = insert_pareto_candidate(&mut store_a, None, c0_a).expect("r0_a");
    let g1_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(r0_a.new_pareto_root().clone()), None, None),
    )
    .expect("g1_a");

    // (3) Divergent Gen-3 branch
    let alt_c = store_and_make_pareto_candidate(&mut store_a, 999);
    let alt_r = insert_pareto_candidate(&mut store_a, None, alt_c).expect("alt_r");
    let alt_g1 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::genesis(None, Some(alt_r.new_pareto_root().clone()), None, None),
    )
    .expect("alt_g1");
    let alt_g2 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&alt_g1, None, None, None, None).expect("alt_g2"),
    )
    .expect("alt_g2");
    let alt_g3 = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(&alt_g2, None, None, None, None).expect("alt_g3"),
    )
    .expect("alt_g3");

    // (4) Valid Gen-3 descending from g2_b, then delete its new .npkg blob on Peer A!
    let c1_a = store_and_make_pareto_candidate(&mut store_a, 1);
    let r1_a =
        insert_pareto_candidate(&mut store_a, Some(r0_a.new_pareto_root()), c1_a).expect("r1_a");
    let g2_a = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &g1_a,
            None,
            Some(r1_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("g2_a"),
    )
    .expect("g2_a");
    assert_eq!(g2_a.world_root_blake3(), g2_b.world_root_blake3());
    let c2_a = store_and_make_pareto_candidate(&mut store_a, 2);
    let missing_npkg = c2_a.npkg_blob_blake3().clone();
    let r2_a =
        insert_pareto_candidate(&mut store_a, Some(r1_a.new_pareto_root()), c2_a).expect("r2_a");
    let g3_missing_npkg = commit_world_root(
        &mut store_a,
        WorldRootCommitInput::next_from(
            &g2_a,
            None,
            Some(r2_a.new_pareto_root().clone()),
            None,
            None,
        )
        .expect("g3_missing"),
    )
    .expect("g3_missing");
    let missing_npkg_path = store_a.sharded_blob_path(
        &noble_iroh_store::core::BundleHash::from_digest(missing_npkg),
    );
    fs::remove_file(&missing_npkg_path).expect("delete npkg on hostile peer");

    let store_a_arc = Arc::new(store_a);
    let cases = [
        (max_root, E_MERKLE_WORLD_INVALID_GENERATION),
        (
            g1_a.world_root_blake3().clone(),
            E_MERKLE_WORLD_MVCC_DOWNGRADE,
        ),
        (
            alt_g3.world_root_blake3().clone(),
            E_MERKLE_WORLD_MVCC_DIVERGED,
        ),
        (
            g3_missing_npkg.world_root_blake3().clone(),
            E_MERKLE_WORLD_BLOB_NOT_FOUND,
        ),
    ];

    for (adv_root, expected_code) in cases {
        let (addr, ep, h) = spawn_raw_world_root_server(Arc::clone(&store_a_arc), adv_root).await;
        let err = sync_world_over_quic_bao(&mut store_b, &ref_b, addr)
            .expect_err("byzantine sync must fail closed");
        assert!(
            err.contains(expected_code),
            "expected error `{expected_code}`, got: {err}"
        );
        assert_eq!(
            ref_b.read_current().expect("read ref_b"),
            Some(g2_b.world_root_blake3().clone()),
            "Peer B root must stay untouched after {expected_code}"
        );
        h.abort();
        ep.close().await;
    }

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}
