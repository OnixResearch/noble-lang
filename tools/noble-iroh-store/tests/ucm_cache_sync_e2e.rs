#![forbid(unsafe_code)]
//! Live 2-peer Iroh QUIC + 4 KiB Bao P2P sync tests for `NPC1` content-addressed
//! proof, silicon-fuzz, and pure-test receipt caches (`ucm_cache_sync`).

use std::collections::BTreeSet;
use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, SecretKey, TransportAddr};
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, BaoEncodedStream};
use noble_iroh_store::core::Blake3Hex32;
use noble_iroh_store::iroh_transport::{
    TransportBindProfile, E_TRANSPORT_AUTH_REQUIRED, E_TRANSPORT_PEER_UNAUTHORIZED,
};
use noble_iroh_store::local_disk::{
    read_proof_cache_root_file, write_file_atomic_nofollow, ShardedDiskBlobStore,
};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_cache_sync::{
    cmd_ucm_cache_sync, sync_proof_cache_over_quic_bao, CacheSyncWireRequest,
    CacheSyncWireResponse, IrohUcmCacheSyncClient, IrohUcmCacheSyncServer, CACHE_SYNC_REQ_KIND,
    CACHE_SYNC_RESP_STATUS_OK, E_CACHE_SYNC_REMOTE_TAMPER, MAX_CACHE_SYNC_STREAMS_PER_CONN,
    NOBLE_UCM_CACHE_SYNC_ALPN, PROOF_CACHE_ROOT_FILENAME,
};
use noble_iroh_store::ucm_proof_cache::{
    cache_hamt_key, collect_proof_cache_stats, get_proof_cache_entry, put_proof_cache_entry,
    ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload, E_NPC1_INVALID_NANODA_STACK,
    E_NPC1_INVALID_NLD1, E_NPC1_INVALID_NPKG, E_NPC1_WIRE_MAGIC, NANODA_STRICT_STACK_BYTES,
    NPC1_MAGIC,
};
use noble_store_core::merkle_world::{encode_nmd1_node, hamt_insert, WorldNodeKind};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-cache-sync-e2e-{label}-{}-{id}",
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

fn build_minimal_nld1_delta(root_name: &str) -> Vec<u8> {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    let base_decl_names: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
    let mut full = String::from(base_ndjson);
    let mut prev_id: u32 = 0;
    for (step, seg) in root_name.split('.').enumerate() {
        let next_id = 10u32 + (step as u32);
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
    }
    full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
        .expect("encode NLD1 delta")
}

fn build_valid_structural_npkg_v3(tag: &str) -> (Vec<u8>, Vec<u8>) {
    let code = [0x90u8, 0x90u8, 0x90u8, 0xc3u8];
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(&code);

    let spec = *digest_of(&format!("spec:{tag}")).as_bytes();
    let contract = *digest_of(&format!("contract:{tag}")).as_bytes();
    let abi = *digest_of(&format!("abi:{tag}")).as_bytes();
    let target_root = format!("Noble.Sync.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_sync_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec,
        contract_id: contract,
        abi_id: abi,
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build structural .npkg v3");
    (npkg, nld1)
}

fn make_key(tag: &str, kind: ProofCacheKind) -> ProofCacheKey {
    ProofCacheKey {
        dag_root: digest_of(&format!("dag:{tag}")),
        spec_id: digest_of(&format!("spec:{tag}")),
        abi_id: digest_of(&format!("abi:{tag}")),
        checker_id: "noble-pcc/4.35".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind,
    }
}

fn write_root_file(store_dir: &Path, root: &Blake3Hex32) {
    let path = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    write_file_atomic_nofollow(&path, format!("{}\n", root.to_hex()).as_bytes())
        .expect("write root file");
}

async fn write_rogue_response(
    send: &mut iroh::endpoint::SendStream,
    resp: &CacheSyncWireResponse,
) {
    let body = serde_json::to_vec(resp).expect("encode rogue resp");
    let len = u32::try_from(body.len()).expect("u32 len");
    send.write_all(&[CACHE_SYNC_RESP_STATUS_OK])
        .await
        .expect("write status");
    send.write_all(&len.to_be_bytes())
        .await
        .expect("write len");
    send.write_all(&body).await.expect("write body");
    send.finish().expect("finish");
}

async fn read_rogue_request(recv: &mut iroh::endpoint::RecvStream) -> CacheSyncWireRequest {
    let mut hdr = [0u8; 5];
    recv.read_exact(&mut hdr).await.expect("read req hdr");
    assert_eq!(hdr[0], CACHE_SYNC_REQ_KIND);
    let len = u32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
    let mut body = vec![0u8; len];
    recv.read_exact(&mut body).await.expect("read req body");
    serde_json::from_slice(&body).expect("parse req")
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_two_peer_quic_bao_delta_sync_and_zero_blob_resync() {
    let dir = TempDirGuard::create("delta_sync");
    let peer_a_dir = dir.path().join("peer_a");
    let peer_b_dir = dir.path().join("peer_b");

    // Populate Peer A with OptionBProof + SiliconFuzz + PureTest
    let mut store_a =
        ShardedDiskBlobStore::open(peer_a_dir.join("blobs")).expect("open peer A blobs");
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("p2p_blake3");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);
    store_a
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    store_a
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("put nld1");

    let proof_key = make_key("p2p_blake3", ProofCacheKind::OptionBProof);
    let proof_entry = ProofCacheEntry::new(
        proof_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: nld1_digest.clone(),
            semantics_blake3: digest_of("sem:p2p"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 370,
            proven_stack_bytes: 128,
        },
    )
    .expect("proof entry");
    let r1 = put_proof_cache_entry(&mut store_a, None, &proof_entry).expect("put proof");

    let fuzz_key = make_key("p2p_blake3", ProofCacheKind::SiliconFuzz);
    let fuzz_entry = ProofCacheEntry::new(
        fuzz_key.clone(),
        ProofCachePayload::SiliconFuzz {
            calls_executed: 5_500,
            guard_page_prot_none: true,
            stack_poison_pattern: 0xA5A5_5A5A_1234_5678u64,
            mismatches: 0,
        },
    )
    .expect("fuzz entry");
    let r2 = put_proof_cache_entry(&mut store_a, Some(r1.new_cache_root()), &fuzz_entry)
        .expect("put fuzz");

    let test_key = make_key("p2p_blake3", ProofCacheKind::PureTest);
    let test_entry = ProofCacheEntry::new(
        test_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:1"),
            output_digest: digest_of("out:1"),
            passed: true,
            step_count: 25,
        },
    )
    .expect("test entry");
    let r3 = put_proof_cache_entry(&mut store_a, Some(r2.new_cache_root()), &test_entry)
        .expect("put test");
    let root_v1 = r3.new_cache_root().clone();
    write_root_file(&peer_a_dir, &root_v1);

    // Start Peer A live loopback QUIC server
    let server = IrohUcmCacheSyncServer::bind_loopback(peer_a_dir.clone())
        .await
        .expect("bind peer A server");
    let server_addr = server.endpoint_addr();
    let accept_task = server.spawn_accept_loop();

    // 1st sync: Peer B pulls everything verified over 4 KiB Bao + QUIC
    let report1 = sync_proof_cache_over_quic_bao(&peer_b_dir, server_addr.clone())
        .await
        .expect("1st sync Peer A -> Peer B");
    assert_eq!(report1.old_cache_root, None);
    assert_eq!(report1.new_cache_root, Some(root_v1.clone()));
    assert!(report1.blobs_transferred >= 7); // HAMT nodes + 3 NPC1 entries + npkg + nld1
    assert!(report1.bao_verified);
    assert!(!report1.execution_admitted);

    // Verify Peer B has all 3 entries AND referenced OptionBProof CAS blobs locally!
    let store_b =
        ShardedDiskBlobStore::open_existing(peer_b_dir.join("blobs")).expect("open peer B");
    assert_eq!(
        get_proof_cache_entry(&store_b, Some(&root_v1), &proof_key).expect("get proof B"),
        Some(proof_entry)
    );
    assert_eq!(
        get_proof_cache_entry(&store_b, Some(&root_v1), &fuzz_key).expect("get fuzz B"),
        Some(fuzz_entry)
    );
    assert_eq!(
        get_proof_cache_entry(&store_b, Some(&root_v1), &test_key).expect("get test B"),
        Some(test_entry)
    );
    assert!(store_b
        .get_blob(&npkg_digest)
        .expect("get npkg B")
        .is_some());
    assert!(store_b
        .get_blob(&nld1_digest)
        .expect("get nld1 B")
        .is_some());
    let stats_b = collect_proof_cache_stats(&store_b, Some(&root_v1)).expect("stats B");
    assert_eq!(stats_b.total_entries, 3);
    assert_eq!(stats_b.option_b_proofs, 1);
    assert_eq!(stats_b.silicon_fuzz, 1);
    assert_eq!(stats_b.pure_tests, 1);
    assert!(!stats_b.execution_admitted);

    // 2nd sync on identical cache transfers ZERO blobs and skips the entire subtree!
    let report2 = sync_proof_cache_over_quic_bao(&peer_b_dir, server_addr.clone())
        .await
        .expect("2nd sync identical");
    assert_eq!(report2.blobs_transferred, 0);
    assert_eq!(report2.bytes_transferred, 0);
    assert_eq!(report2.wire_fetches, 0);
    assert!(report2.subtrees_skipped > 0);
    assert_eq!(report2.new_cache_root, Some(root_v1.clone()));
    assert!(!report2.execution_admitted);

    // 3rd sync: Peer A adds one more PureTest entry -> Peer B pulls ONLY the delta!
    let test2_key = make_key("p2p_delta_extra", ProofCacheKind::PureTest);
    let test2_entry = ProofCacheEntry::new(
        test2_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:2"),
            output_digest: digest_of("out:2"),
            passed: false,
            step_count: 9,
        },
    )
    .expect("test2 entry");
    let r4 = put_proof_cache_entry(&mut store_a, Some(&root_v1), &test2_entry)
        .expect("put test2 on A");
    let root_v2 = r4.new_cache_root().clone();
    write_root_file(&peer_a_dir, &root_v2);

    let report3 = sync_proof_cache_over_quic_bao(&peer_b_dir, server_addr)
        .await
        .expect("3rd delta sync");
    assert_eq!(report3.old_cache_root, Some(root_v1));
    assert_eq!(report3.new_cache_root, Some(root_v2.clone()));
    assert!(report3.blobs_transferred > 0);
    assert!(report3.blobs_transferred < report1.blobs_transferred);
    assert!(report3.subtrees_skipped > 0);
    assert_eq!(
        get_proof_cache_entry(&store_b, Some(&root_v2), &test2_key).expect("get test2 B"),
        Some(test2_entry)
    );

    server.close().await;
    let _ = accept_task.await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn one_bit_bao_tamper_rejected_leaving_peer_b_clean() {
    let dir = TempDirGuard::create("bao_tamper");
    let peer_b_dir = dir.path().join("peer_b");

    // Prepare a valid leaf + NPC1 blob
    let key = make_key("tamper_bao", ProofCacheKind::PureTest);
    let entry = ProofCacheEntry::new(
        key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:bao"),
            output_digest: digest_of("out:bao"),
            passed: true,
            step_count: 7,
        },
    )
    .expect("valid entry");
    let npc1_wire = entry.encode_npc1().expect("encode");
    let npc1_digest = Blake3Hex32::of_bytes(&npc1_wire);
    let hamt_key = cache_hamt_key(&key).expect("hamt key");
    let mut leaf_payload = Vec::with_capacity(64);
    leaf_payload.extend_from_slice(hamt_key.as_bytes());
    leaf_payload.extend_from_slice(npc1_digest.as_bytes());
    let root_wire = encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_payload).expect("encode leaf");
    let root_digest = Blake3Hex32::of_bytes(&root_wire);

    // Bind a rogue loopback peer that flips 1 bit inside the Bao packet payload!
    let rogue = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind addr")
        .alpns(vec![NOBLE_UCM_CACHE_SYNC_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind rogue endpoint");
    let rogue_addr = rogue.addr();

    let root_hex = root_digest.to_hex();
    let root_wire_clone = root_wire.clone();
    let rogue_ep = rogue.clone();
    let server_task = tokio::spawn(async move {
        if let Some(incoming) = rogue_ep.accept().await {
            let conn = incoming.await.expect("accept conn");
            while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                let req = read_rogue_request(&mut recv).await;
                match req {
                    CacheSyncWireRequest::GetCacheRoot => {
                        write_rogue_response(
                            &mut send,
                            &CacheSyncWireResponse::CacheRoot {
                                root_hex: Some(root_hex.clone()),
                            },
                        )
                        .await;
                    }
                    CacheSyncWireRequest::FetchCacheBlobBao { digest_hex: _ } => {
                        let mut stream: BaoEncodedStream =
                            encode_bao_stream(&root_wire_clone).expect("encode bao");
                        // Flip 1 bit in the first Bao packet's data!
                        stream.packets[0].data[0] ^= 0x01;
                        let bao_json = serde_json::to_string(&stream).expect("json");
                        write_rogue_response(
                            &mut send,
                            &CacheSyncWireResponse::BlobBao { bao_json },
                        )
                        .await;
                    }
                    CacheSyncWireRequest::DiffCacheBlobs {
                        local_root_hex: _,
                        have_digests: _,
                    }
                    | CacheSyncWireRequest::GetHealth => {
                        write_rogue_response(&mut send, &CacheSyncWireResponse::NotFound).await;
                    }
                }
            }
        }
    });

    let err = sync_proof_cache_over_quic_bao(&peer_b_dir, rogue_addr)
        .await
        .unwrap_err();
    assert!(
        err.contains("Bao") || err.contains("mismatch") || err.contains("digest"),
        "expected Bao verification failure, got: {err}"
    );
    assert!(
        !peer_b_dir.join(PROOF_CACHE_ROOT_FILENAME).exists(),
        "Peer B must not persist cache root after Bao tamper"
    );
    assert!(
        !peer_b_dir.join("blobs").exists(),
        "Peer B must not persist blobs after Bao tamper"
    );

    rogue.close().await;
    let _ = server_task.await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn tampered_npc1_nanoda_stack_256mib_rejected_fail_closed() {
    let dir = TempDirGuard::create("tamper_npc1");
    let peer_b_dir = dir.path().join("peer_b");

    // Craft a syntactically complete NPC1 OptionBProof blob whose nanoda_stack_bytes = 256 MiB
    // (violating Never-Regress #6 strict 8 MiB stack!) wrapped in valid Bao + valid NMD1 leaf!
    let key = make_key("bad_stack_peer", ProofCacheKind::OptionBProof);
    let hamt_key = cache_hamt_key(&key).expect("hamt key");

    let mut bad_npc1: Vec<u8> = Vec::new();
    bad_npc1.extend_from_slice(&NPC1_MAGIC);
    bad_npc1.push(0x00); // execution_admitted = false
    bad_npc1.push(ProofCacheKind::OptionBProof.tag());
    bad_npc1.extend_from_slice(key.dag_root.as_bytes());
    bad_npc1.extend_from_slice(key.spec_id.as_bytes());
    bad_npc1.extend_from_slice(key.abi_id.as_bytes());
    bad_npc1.extend_from_slice(&(key.checker_id.len() as u32).to_le_bytes());
    bad_npc1.extend_from_slice(key.checker_id.as_bytes());
    bad_npc1.extend_from_slice(&(key.isa_tag.len() as u32).to_le_bytes());
    bad_npc1.extend_from_slice(key.isa_tag.as_bytes());
    bad_npc1.push(ProofCacheKind::OptionBProof.tag());
    bad_npc1.extend_from_slice(digest_of("npkg").as_bytes());
    bad_npc1.extend_from_slice(digest_of("nld1").as_bytes());
    bad_npc1.extend_from_slice(digest_of("sem").as_bytes());
    bad_npc1.extend_from_slice(&(256u64 * 1024 * 1024).to_le_bytes()); // TAMPERED 256 MiB!
    bad_npc1.push(0x01); // con_ron_verified
    bad_npc1.push(0x01); // leanchecker_verified
    bad_npc1.extend_from_slice(&100u64.to_le_bytes());
    bad_npc1.extend_from_slice(&64u64.to_le_bytes());

    let bad_npc1_digest = Blake3Hex32::of_bytes(&bad_npc1);
    let mut leaf_payload = Vec::with_capacity(64);
    leaf_payload.extend_from_slice(hamt_key.as_bytes());
    leaf_payload.extend_from_slice(bad_npc1_digest.as_bytes());
    let root_wire = encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_payload).expect("encode leaf");
    let root_digest = Blake3Hex32::of_bytes(&root_wire);

    let rogue = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind addr")
        .alpns(vec![NOBLE_UCM_CACHE_SYNC_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind rogue endpoint");
    let rogue_addr = rogue.addr();

    let root_hex = root_digest.to_hex();
    let bad_npc1_hex = bad_npc1_digest.to_hex();
    let rogue_ep = rogue.clone();
    let server_task = tokio::spawn(async move {
        if let Some(incoming) = rogue_ep.accept().await {
            let conn = incoming.await.expect("accept conn");
            while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                let req = read_rogue_request(&mut recv).await;
                match req {
                    CacheSyncWireRequest::GetCacheRoot => {
                        write_rogue_response(
                            &mut send,
                            &CacheSyncWireResponse::CacheRoot {
                                root_hex: Some(root_hex.clone()),
                            },
                        )
                        .await;
                    }
                    CacheSyncWireRequest::FetchCacheBlobBao { digest_hex } => {
                        let bytes = if digest_hex == root_hex {
                            &root_wire
                        } else if digest_hex == bad_npc1_hex {
                            &bad_npc1
                        } else {
                            write_rogue_response(&mut send, &CacheSyncWireResponse::NotFound).await;
                            continue;
                        };
                        let stream = encode_bao_stream(bytes).expect("encode bao");
                        let bao_json = serde_json::to_string(&stream).expect("json");
                        write_rogue_response(
                            &mut send,
                            &CacheSyncWireResponse::BlobBao { bao_json },
                        )
                        .await;
                    }
                    CacheSyncWireRequest::DiffCacheBlobs {
                        local_root_hex: _,
                        have_digests: _,
                    }
                    | CacheSyncWireRequest::GetHealth => {
                        write_rogue_response(&mut send, &CacheSyncWireResponse::NotFound).await;
                    }
                }
            }
        }
    });

    let err = sync_proof_cache_over_quic_bao(&peer_b_dir, rogue_addr)
        .await
        .unwrap_err();
    assert!(
        err.contains(E_NPC1_INVALID_NANODA_STACK),
        "expected {E_NPC1_INVALID_NANODA_STACK}, got: {err}"
    );
    assert!(
        !peer_b_dir.join(PROOF_CACHE_ROOT_FILENAME).exists(),
        "Peer B must stay clean after tampered NPC1 entry"
    );
    assert!(
        !peer_b_dir.join("blobs").exists(),
        "Peer B must not persist blobs after tampered NPC1 entry"
    );

    rogue.close().await;
    let _ = server_task.await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn non_loopback_peer_addr_rejected_fail_closed() {
    let dir = TempDirGuard::create("wan_guard");
    let peer_b_dir = dir.path().join("peer_b");

    let secret = SecretKey::from_bytes(&[7u8; 32]);
    let wan_addr = EndpointAddr::from_parts(
        secret.public(),
        [TransportAddr::Ip(SocketAddr::from((
            Ipv4Addr::new(198, 51, 100, 42),
            4433,
        )))],
    );
    let err = sync_proof_cache_over_quic_bao(&peer_b_dir, wan_addr)
        .await
        .unwrap_err();
    assert!(
        err.contains(E_CACHE_SYNC_REMOTE_TAMPER),
        "expected {E_CACHE_SYNC_REMOTE_TAMPER}, got: {err}"
    );
    assert!(!peer_b_dir.exists());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn monotonic_union_merge_preserves_local_entries_and_resists_subset_wipe() {
    let dir = TempDirGuard::create("union_merge");
    let peer_a_dir = dir.path().join("peer_a");
    let peer_b_dir = dir.path().join("peer_b");
    let peer_stale_dir = dir.path().join("peer_stale");

    // Peer B starts with local entry E_B
    let mut store_b =
        ShardedDiskBlobStore::open(peer_b_dir.join("blobs")).expect("open peer B blobs");
    let key_b = make_key("local_entry_b", ProofCacheKind::PureTest);
    let entry_b = ProofCacheEntry::new(
        key_b.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:b"),
            output_digest: digest_of("out:b"),
            passed: true,
            step_count: 11,
        },
    )
    .expect("entry_b");
    let rb = put_proof_cache_entry(&mut store_b, None, &entry_b).expect("put E_B");
    let root_b_only = rb.new_cache_root().clone();
    write_root_file(&peer_b_dir, &root_b_only);

    // Peer A has disjoint entry E_A (OptionBProof)
    let mut store_a =
        ShardedDiskBlobStore::open(peer_a_dir.join("blobs")).expect("open peer A blobs");
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("remote_entry_a");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);
    store_a
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    store_a
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("put nld1");
    let key_a = make_key("remote_entry_a", ProofCacheKind::OptionBProof);
    let entry_a = ProofCacheEntry::new(
        key_a.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest,
            proof_nld1_blob: nld1_digest,
            semantics_blake3: digest_of("sem:a"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 400,
            proven_stack_bytes: 128,
        },
    )
    .expect("entry_a");
    let ra = put_proof_cache_entry(&mut store_a, None, &entry_a).expect("put E_A");
    let root_a_only = ra.new_cache_root().clone();
    write_root_file(&peer_a_dir, &root_a_only);

    // Sync Peer B <- Peer A: MUST produce L ∪ R containing BOTH E_A AND E_B!
    let server_a = IrohUcmCacheSyncServer::bind_loopback(peer_a_dir.clone())
        .await
        .expect("bind A");
    let task_a = server_a.spawn_accept_loop();
    let report_union = sync_proof_cache_over_quic_bao(&peer_b_dir, server_a.endpoint_addr())
        .await
        .expect("union sync B <- A");
    let merged_root = report_union
        .new_cache_root
        .clone()
        .expect("merged root present");
    assert_eq!(report_union.old_cache_root, Some(root_b_only.clone()));
    assert_ne!(merged_root, root_a_only);
    assert_ne!(merged_root, root_b_only);

    let store_b_after =
        ShardedDiskBlobStore::open_existing(peer_b_dir.join("blobs")).expect("open B after");
    assert_eq!(
        get_proof_cache_entry(&store_b_after, Some(&merged_root), &key_a).expect("get E_A"),
        Some(entry_a.clone())
    );
    assert_eq!(
        get_proof_cache_entry(&store_b_after, Some(&merged_root), &key_b).expect("get E_B"),
        Some(entry_b.clone())
    );
    let stats_union =
        collect_proof_cache_stats(&store_b_after, Some(&merged_root)).expect("stats union");
    assert_eq!(stats_union.total_entries, 2);
    assert_eq!(stats_union.option_b_proofs, 1);
    assert_eq!(stats_union.pure_tests, 1);

    server_a.close().await;
    let _ = task_a.await;

    // Now rogue/stale peer advertises a smaller 1-entry subset root (ONLY E_B with altered output
    // OR only E_B) -> MUST NEVER wipe E_A or overwrite E_B!
    let mut store_stale =
        ShardedDiskBlobStore::open(peer_stale_dir.join("blobs")).expect("open stale blobs");
    let stale_b = ProofCacheEntry::new(
        key_b.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:b_stale"),
            output_digest: digest_of("out:b_stale"),
            passed: false,
            step_count: 1,
        },
    )
    .expect("stale_b");
    let r_stale = put_proof_cache_entry(&mut store_stale, None, &stale_b).expect("put stale");
    write_root_file(&peer_stale_dir, r_stale.new_cache_root());

    let server_stale = IrohUcmCacheSyncServer::bind_loopback(peer_stale_dir.clone())
        .await
        .expect("bind stale");
    let task_stale = server_stale.spawn_accept_loop();
    let report_stale = sync_proof_cache_over_quic_bao(&peer_b_dir, server_stale.endpoint_addr())
        .await
        .expect("sync from stale subset peer");
    assert_eq!(report_stale.old_cache_root, Some(merged_root.clone()));
    assert_eq!(report_stale.new_cache_root, Some(merged_root.clone()));
    assert_eq!(
        read_proof_cache_root_file(&peer_b_dir).expect("read root"),
        Some(merged_root.clone())
    );
    // Both E_A and original local E_B are untouched!
    assert_eq!(
        get_proof_cache_entry(&store_b_after, Some(&merged_root), &key_a).expect("still has E_A"),
        Some(entry_a)
    );
    assert_eq!(
        get_proof_cache_entry(&store_b_after, Some(&merged_root), &key_b)
            .expect("still has local E_B"),
        Some(entry_b)
    );

    server_stale.close().await;
    let _ = task_stale.await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn shared_cas_non_npc1_hamt_root_rejected_without_touching_peer_b_root() {
    let dir = TempDirGuard::create("p0_2_shared_cas");
    let peer_a_dir = dir.path().join("peer_a");
    let peer_b_dir = dir.path().join("peer_b");

    // Peer B starts with a valid cache root R_B
    let mut store_b =
        ShardedDiskBlobStore::open(peer_b_dir.join("blobs")).expect("open peer B blobs");
    let key_b = make_key("peer_b_clean", ProofCacheKind::PureTest);
    let entry_b = ProofCacheEntry::new(
        key_b.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:clean"),
            output_digest: digest_of("out:clean"),
            passed: true,
            step_count: 13,
        },
    )
    .expect("entry_b");
    let rb = put_proof_cache_entry(&mut store_b, None, &entry_b).expect("put E_B");
    let root_b = rb.new_cache_root().clone();
    write_root_file(&peer_b_dir, &root_b);

    // Seed a pre-existing merkle_world non-NPC1 HAMT root directly into Peer B's shared
    // <store>/blobs AND advertise it from Peer A!
    let mut fake_spec_payload = Vec::with_capacity(96);
    fake_spec_payload.extend_from_slice(digest_of("dag_x").as_bytes());
    fake_spec_payload.extend_from_slice(digest_of("nfd1_x").as_bytes());
    fake_spec_payload.extend_from_slice(digest_of("proof_x").as_bytes());
    let nmd1_val_wire =
        encode_nmd1_node(WorldNodeKind::SpecNfd1, &fake_spec_payload).expect("SpecNfd1");
    let nmd1_val_digest = Blake3Hex32::of_bytes(&nmd1_val_wire);
    store_b
        .put_blob_verified(&nmd1_val_digest, &nmd1_val_wire)
        .expect("seed non-NPC1 val into Peer B shared CAS");
    let foreign_hamt_root = hamt_insert(
        &mut store_b,
        None,
        &digest_of("foreign_key"),
        &nmd1_val_digest,
    )
    .expect("seed foreign HAMT leaf into Peer B shared CAS");

    let mut store_a =
        ShardedDiskBlobStore::open(peer_a_dir.join("blobs")).expect("open peer A blobs");
    store_a
        .put_blob_verified(&nmd1_val_digest, &nmd1_val_wire)
        .expect("seed non-NPC1 val on Peer A");
    let foreign_hamt_root_a = hamt_insert(
        &mut store_a,
        None,
        &digest_of("foreign_key"),
        &nmd1_val_digest,
    )
    .expect("seed foreign HAMT leaf on Peer A");
    assert_eq!(foreign_hamt_root, foreign_hamt_root_a);
    write_root_file(&peer_a_dir, &foreign_hamt_root_a);

    let server_a = IrohUcmCacheSyncServer::bind_loopback(peer_a_dir.clone())
        .await
        .expect("bind A");
    let task_a = server_a.spawn_accept_loop();

    let err = sync_proof_cache_over_quic_bao(&peer_b_dir, server_a.endpoint_addr())
        .await
        .unwrap_err();
    assert!(
        err.contains(E_NPC1_WIRE_MAGIC),
        "expected {E_NPC1_WIRE_MAGIC} on pre-existing shared-CAS non-NPC1 HAMT root, got: {err}"
    );
    // Peer B's ucm-proof-cache.root MUST remain completely untouched!
    assert_eq!(
        read_proof_cache_root_file(&peer_b_dir).expect("read B root"),
        Some(root_b.clone())
    );
    assert_eq!(
        get_proof_cache_entry(&store_b, Some(&root_b), &key_b).expect("E_B intact"),
        Some(entry_b)
    );

    server_a.close().await;
    let _ = task_a.await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sync_rejects_mismatched_npkg_spec_and_garbage_nld1_fail_closed() {
    let dir = TempDirGuard::create("p1_sync_bind");
    let peer_a_dir = dir.path().join("peer_a");
    let peer_b_dir = dir.path().join("peer_b");

    // Case 1: Rogue Peer A has an OptionBProof whose npkg spec_id disagrees with key.spec_id
    let mut store_a =
        ShardedDiskBlobStore::open(peer_a_dir.join("blobs")).expect("open peer A blobs");
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("mismatch_case");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);
    store_a
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");
    store_a
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("put nld1");

    let mut bad_key = make_key("mismatch_case", ProofCacheKind::OptionBProof);
    bad_key.spec_id = digest_of("spec:attacker_spoofed");
    let bad_entry = ProofCacheEntry::new(
        bad_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: nld1_digest,
            semantics_blake3: digest_of("sem:bad"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 100,
            proven_stack_bytes: 64,
        },
    )
    .expect("bad_entry");
    let bad_wire = bad_entry.encode_npc1().expect("encode bad_entry");
    let bad_digest = Blake3Hex32::of_bytes(&bad_wire);
    store_a
        .put_blob_verified(&bad_digest, &bad_wire)
        .expect("put bad entry");
    let bad_hamt_key = cache_hamt_key(&bad_key).expect("bad_hamt_key");
    let bad_root = hamt_insert(&mut store_a, None, &bad_hamt_key, &bad_digest).expect("insert");
    write_root_file(&peer_a_dir, &bad_root);

    let server_a = IrohUcmCacheSyncServer::bind_loopback(peer_a_dir.clone())
        .await
        .expect("bind A");
    let task_a = server_a.spawn_accept_loop();
    let err_spec = sync_proof_cache_over_quic_bao(&peer_b_dir, server_a.endpoint_addr())
        .await
        .unwrap_err();
    assert!(
        err_spec.contains(E_NPC1_INVALID_NPKG),
        "expected {E_NPC1_INVALID_NPKG}, got: {err_spec}"
    );
    assert!(!peer_b_dir.join(PROOF_CACHE_ROOT_FILENAME).exists());

    // Case 2: 1-byte garbage proof_nld1_blob -> E_NPC1_INVALID_NLD1
    let garbage_proof = vec![0xFFu8];
    let garbage_digest = Blake3Hex32::of_bytes(&garbage_proof);
    store_a
        .put_blob_verified(&garbage_digest, &garbage_proof)
        .expect("put garbage proof");
    let good_key = make_key("mismatch_case", ProofCacheKind::OptionBProof);
    let bad_nld1_entry = ProofCacheEntry::new(
        good_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest,
            proof_nld1_blob: garbage_digest,
            semantics_blake3: digest_of("sem:bad"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 100,
            proven_stack_bytes: 64,
        },
    )
    .expect("bad_nld1_entry");
    let bad_nld1_wire = bad_nld1_entry.encode_npc1().expect("encode");
    let bad_nld1_digest = Blake3Hex32::of_bytes(&bad_nld1_wire);
    store_a
        .put_blob_verified(&bad_nld1_digest, &bad_nld1_wire)
        .expect("put bad_nld1");
    let good_hamt_key = cache_hamt_key(&good_key).expect("good_hamt_key");
    let bad_nld1_root =
        hamt_insert(&mut store_a, None, &good_hamt_key, &bad_nld1_digest).expect("insert");
    write_root_file(&peer_a_dir, &bad_nld1_root);

    let err_nld1 = sync_proof_cache_over_quic_bao(&peer_b_dir, server_a.endpoint_addr())
        .await
        .unwrap_err();
    assert!(
        err_nld1.contains(E_NPC1_INVALID_NLD1),
        "expected {E_NPC1_INVALID_NLD1}, got: {err_nld1}"
    );
    assert!(!peer_b_dir.join(PROOF_CACHE_ROOT_FILENAME).exists());

    server_a.close().await;
    let _ = task_a.await;
}

#[tokio::test]
async fn cmd_ucm_cache_sync_rejects_unknown_duplicate_and_flag_like_args() {
    let cases: &[&[&str]] = &[
        &["serve", "--store-dir", "/tmp/a", "--unknown-flag", "1"],
        &["serve", "--store-dir", "/tmp/a", "--store-dir", "/tmp/b"],
        &["serve", "--store-dir", "--max-requests"],
        &["serve", "--store-dir", "/tmp/a", "--bind-addr", "127.0.0.1:0"],
        &["pull", "--store-dir", "/tmp/a", "--peer-addr-json", "--store-dir"],
        &["pull", "--store-dir", "/tmp/a", "--peer-addr-json", "{}", "--extra"],
        &["pull", "--store-dir", "/tmp/a", "--peer-addr-json", "{}", "--peer-addr-json", "{}"],
    ];
    for raw in cases {
        let args: Vec<String> = raw.iter().map(|s| (*s).to_string()).collect();
        assert!(
            cmd_ucm_cache_sync(&args).await.is_err(),
            "expected strict CLI parser to reject {args:?}"
        );
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cmd_ucm_cache_sync_pull_authenticates_to_authenticated_bind_server() {
    let dir = TempDirGuard::create("cli_auth_pull");
    let srv_dir = dir.path().join("srv");
    let client_ok_dir = dir.path().join("client_ok");
    let client_rogue_dir = dir.path().join("client_rogue");

    let srv_key = SecretKey::from_bytes(&[0x61; 32]);
    let client_key = SecretKey::from_bytes(&[0x62; 32]);
    let rogue_key = SecretKey::from_bytes(&[0x63; 32]);

    // Seed 1 cache entry on server
    let mut store_a =
        ShardedDiskBlobStore::open(srv_dir.join("blobs")).expect("open srv blobs");
    let k1 = make_key("cli_auth_entry", ProofCacheKind::PureTest);
    let e1 = ProofCacheEntry::new(
        k1.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:cli_auth"),
            output_digest: digest_of("out:cli_auth"),
            passed: true,
            step_count: 17,
        },
    )
    .expect("entry");
    let r1 = put_proof_cache_entry(&mut store_a, None, &e1).expect("put entry");
    write_root_file(&srv_dir, r1.new_cache_root());

    let mut srv_allowed = BTreeSet::new();
    let _ = srv_allowed.insert(client_key.public());
    let srv_profile = TransportBindProfile::AuthenticatedBind {
        bind_addr: SocketAddr::from((Ipv4Addr::LOCALHOST, 0)),
        allowed_peers: srv_allowed,
    };
    let server = IrohUcmCacheSyncServer::bind_with_profile(
        srv_dir.clone(),
        Some(srv_key.clone()),
        srv_profile,
    )
    .await
    .expect("bind authenticated cache server");
    let addr_json = serde_json::to_string(&server.endpoint_addr()).expect("serialize addr");
    let accept_task = server.spawn_accept_loop_bounded(Some(3));

    // Write client and rogue secret keys to disk with strict 0o600 permissions (Unix).
    let client_key_path = dir.path().join("client.key");
    let rogue_key_path = dir.path().join("rogue.key");
    fs::write(&client_key_path, hex::encode(client_key.to_bytes())).expect("write client key");
    fs::write(&rogue_key_path, hex::encode(rogue_key.to_bytes())).expect("write rogue key");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        // First verify overly permissive 0o644 key file is rejected fail-closed.
        fs::set_permissions(&client_key_path, fs::Permissions::from_mode(0o644))
            .expect("chmod 644");
        let err_perm = cmd_ucm_cache_sync(&[
            "pull".to_string(),
            "--store-dir".to_string(),
            client_ok_dir.display().to_string(),
            "--peer-addr-json".to_string(),
            addr_json.clone(),
            "--bind-addr".to_string(),
            "127.0.0.1:0".to_string(),
            "--secret-key-file".to_string(),
            client_key_path.display().to_string(),
            "--allow-peer".to_string(),
            srv_key.public().to_string(),
        ])
        .await
        .expect_err("0o644 secret key file must be rejected");
        assert!(
            err_perm.contains(E_TRANSPORT_AUTH_REQUIRED),
            "expected {E_TRANSPORT_AUTH_REQUIRED}, got: {err_perm}"
        );
        fs::set_permissions(&client_key_path, fs::Permissions::from_mode(0o600))
            .expect("chmod 600 client");
        fs::set_permissions(&rogue_key_path, fs::Permissions::from_mode(0o600))
            .expect("chmod 600 rogue");
    }

    // Rogue peer key rejected with E_TRANSPORT_PEER_UNAUTHORIZED and 0 served requests.
    let err_rogue = cmd_ucm_cache_sync(&[
        "pull".to_string(),
        "--store-dir".to_string(),
        client_rogue_dir.display().to_string(),
        "--peer-addr-json".to_string(),
        addr_json.clone(),
        "--bind-addr".to_string(),
        "127.0.0.1:0".to_string(),
        "--secret-key-file".to_string(),
        rogue_key_path.display().to_string(),
        "--allow-peer".to_string(),
        srv_key.public().to_string(),
    ])
    .await
    .expect_err("rogue CLI pull must fail");
    assert!(
        err_rogue.contains(E_TRANSPORT_PEER_UNAUTHORIZED),
        "expected {E_TRANSPORT_PEER_UNAUTHORIZED}, got: {err_rogue}"
    );
    assert_eq!(server.served_requests(), 0);

    // Allowlisted client CLI pull succeeds cleanly!
    cmd_ucm_cache_sync(&[
        "pull".to_string(),
        "--store-dir".to_string(),
        client_ok_dir.display().to_string(),
        "--peer-addr-json".to_string(),
        addr_json,
        "--bind-addr".to_string(),
        "127.0.0.1:0".to_string(),
        "--secret-key-file".to_string(),
        client_key_path.display().to_string(),
        "--allow-peer".to_string(),
        srv_key.public().to_string(),
    ])
    .await
    .expect("allowlisted CLI ucm-cache-sync pull must succeed");

    let client_store =
        ShardedDiskBlobStore::open_existing(client_ok_dir.join("blobs")).expect("open client");
    assert_eq!(
        get_proof_cache_entry(&client_store, Some(r1.new_cache_root()), &k1).expect("read k1"),
        Some(e1)
    );

    accept_task.await.expect("join bounded server");
    server.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn concurrent_shared_cache_client_cold_start_and_rotation_no_aborts() {
    // Phase 1 (P2-2): Multiple concurrent tasks racing on a cold `IrohUcmCacheSyncClient`
    // (`cached_conn == None`) each dial and replace the cached `Arc<ManagedQuicConn>`.
    // With a 60ms server-side response delay, replacing the cached entry MUST NOT close
    // the previous connection while sibling in-flight RPCs are still reading their responses.
    let expected_root = digest_of("concurrent_cold_start_root");
    let expected_hex = expected_root.to_hex();

    let delayed_ep = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind addr")
        .alpns(vec![NOBLE_UCM_CACHE_SYNC_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind delayed server endpoint");
    let delayed_addr = delayed_ep.addr();
    let delayed_ep_srv = delayed_ep.clone();
    let delayed_hex = expected_hex.clone();
    let delayed_task = tokio::spawn(async move {
        let mut conn_tasks = tokio::task::JoinSet::new();
        while let Some(incoming) = delayed_ep_srv.accept().await {
            let root_hex = delayed_hex.clone();
            conn_tasks.spawn(async move {
                let Ok(conn) = incoming.await else {
                    return;
                };
                let mut stream_tasks = tokio::task::JoinSet::new();
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let resp_hex = root_hex.clone();
                    stream_tasks.spawn(async move {
                        let req = read_rogue_request(&mut recv).await;
                        assert_eq!(req, CacheSyncWireRequest::GetCacheRoot);
                        tokio::time::sleep(Duration::from_millis(60)).await;
                        write_rogue_response(
                            &mut send,
                            &CacheSyncWireResponse::CacheRoot {
                                root_hex: Some(resp_hex),
                            },
                        )
                        .await;
                    });
                }
                while stream_tasks.join_next().await.is_some() {}
            });
        }
        while conn_tasks.join_next().await.is_some() {}
    });

    const CONCURRENT_COLD_TASKS: usize = 8;
    let cold_client = Arc::new(
        IrohUcmCacheSyncClient::bind_loopback(delayed_addr)
            .await
            .expect("bind shared cold client"),
    );
    let barrier = Arc::new(tokio::sync::Barrier::new(CONCURRENT_COLD_TASKS));
    let mut cold_handles = Vec::with_capacity(CONCURRENT_COLD_TASKS);
    for _ in 0..CONCURRENT_COLD_TASKS {
        let c = Arc::clone(&cold_client);
        let b = Arc::clone(&barrier);
        cold_handles.push(tokio::spawn(async move {
            let _ = b.wait().await;
            c.get_cache_root().await
        }));
    }
    for (idx, h) in cold_handles.into_iter().enumerate() {
        let got = h
            .await
            .expect("join cold-start task")
            .unwrap_or_else(|e| panic!("cold-start concurrent RPC {idx} aborted: {e}"));
        assert_eq!(got, Some(expected_root.clone()));
    }
    let owned_cold = Arc::try_unwrap(cold_client)
        .ok()
        .expect("sole remaining cold client Arc");
    owned_cold.close().await;
    delayed_ep.close().await;
    let _ = delayed_task.await;

    // Phase 2 (P2-2): 8 concurrent tasks sharing one `IrohUcmCacheSyncClient` crossing the
    // `MAX_CACHE_SYNC_STREAMS_PER_CONN` rotation threshold against a live `IrohUcmCacheSyncServer`
    // must complete 100% of RPCs with zero premature `conn.close()` aborts.
    let dir = TempDirGuard::create("conc_shared_rotate");
    let srv_dir = dir.path().join("srv");
    let mut store = ShardedDiskBlobStore::open(srv_dir.join("blobs")).expect("open srv blobs");
    let key = make_key("conc_rotate_entry", ProofCacheKind::PureTest);
    let entry = ProofCacheEntry::new(
        key,
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:rot"),
            output_digest: digest_of("out:rot"),
            passed: true,
            step_count: 5,
        },
    )
    .expect("entry");
    let receipt = put_proof_cache_entry(&mut store, None, &entry).expect("put entry");
    let live_root = receipt.new_cache_root().clone();
    write_root_file(&srv_dir, &live_root);

    let server = IrohUcmCacheSyncServer::bind_loopback(srv_dir)
        .await
        .expect("bind live cache server");
    let accept_task = server.spawn_accept_loop();
    let shared_client = Arc::new(
        IrohUcmCacheSyncClient::bind_loopback(server.endpoint_addr())
            .await
            .expect("bind shared rotation client"),
    );

    const WORKERS: usize = 8;
    const RPCS_PER_WORKER: usize = (MAX_CACHE_SYNC_STREAMS_PER_CONN / WORKERS) + 12;
    let mut rot_handles = Vec::with_capacity(WORKERS);
    for worker_idx in 0..WORKERS {
        let c = Arc::clone(&shared_client);
        let root_check = live_root.clone();
        rot_handles.push(tokio::spawn(async move {
            for call_idx in 0..RPCS_PER_WORKER {
                let got = c.get_cache_root().await.unwrap_or_else(|e| {
                    panic!("worker {worker_idx} rpc {call_idx} failed across rotation: {e}")
                });
                assert_eq!(got, Some(root_check.clone()));
            }
        }));
    }
    for h in rot_handles {
        h.await.expect("join rotation worker");
    }

    let owned_rot = Arc::try_unwrap(shared_client)
        .ok()
        .expect("sole remaining rotation client Arc");
    owned_rot.close().await;
    server.close().await;
    let _ = accept_task.await;
}
