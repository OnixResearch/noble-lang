#![forbid(unsafe_code)]
//! Live 2-peer loopback Iroh QUIC + 4 KiB Bao E2E integration tests for
//! `noble_iroh_store::ucm_sync` (`NOBLE_UCM_SYNC_ALPN = b"noble-ucm-sync/v1"`).

use std::collections::BTreeSet;
use std::fs;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use iroh::endpoint::presets;
use iroh::{Endpoint, EndpointAddr, SecretKey, TransportAddr};
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, E_BAO_ROOT_MISMATCH};
use noble_iroh_store::core::{Blake3Hex32, BundleHash};
use noble_iroh_store::local_disk::LocalOfflineStore;
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
    E_UCM_CLOSURE_BLOB_MISSING, E_UCM_GENERATION_REGRESSION,
};
use noble_iroh_store::ucm_sync::{
    read_ucm_branch_head, ucm_pull_over_quic_bao, ucm_push_over_quic_bao,
    ucm_push_over_quic_bao_with_key, ucm_remote_exec_over_quic_bao, write_ucm_branch_head_cas,
    write_ucm_branch_head_locked, IrohUcmSyncServer, RemoteExecMode, UcmBranchHeadLock,
    UcmBranchName, UcmPushPolicy, UcmWireBaoBlob, UcmWireRequest, UcmWireResponse,
    E_UCM_AMBIGUOUS_HASH, E_UCM_BRANCH_CAS_MISMATCH, E_UCM_BRANCH_LOCK_TIMEOUT,
    E_UCM_PUSH_UNAUTHORIZED, E_UCM_REMOTE_TAMPER, MAX_UCM_GENERATION_JUMP_PER_HOP,
    NOBLE_UCM_SYNC_ALPN, UCM_REQ_KIND_PUSH, UCM_RESP_STATUS_ERR, UCM_RESP_STATUS_OK,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static UCM_P2P_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = UCM_P2P_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-iroh-p2p-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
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

const NSSA_LEAF: &str = "\
fn leaf_add(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_CALLER: &str = "\
fn caller_sum(%x: i64, %y: i64) -> i64 {
  %t = i64.add %x, %y
  %r = i64.add %t, %x
  ret %r
}
";

const NSSA_MUL: &str = "\
fn mul_val(%a: i64, %b: i64) -> i64 {
  %p = i64.mul %a, %b
  ret %p
}
";

const NSSA_ALT: &str = "\
fn alt_sub(%a: i64, %b: i64) -> i64 {
  %d = i64.sub %a, %b
  ret %d
}
";

fn lower_nssa_to_nfd1(source: &str) -> (Blake3Hex32, Blake3Hex32, Vec<u8>) {
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(source, &resolver).expect("parse StoreWorld");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower to FlatDagArena");
    let wire = arena.encode_nfd1().expect("encode NFD1");
    let blob_digest = Blake3Hex32::of_bytes(&wire);
    let root_digest = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());
    (blob_digest, root_digest, wire)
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

fn build_structural_npkg_v3(tag: &str) -> (Blake3Hex32, Vec<u8>) {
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

    let spec = *Blake3Hex32::of_bytes(format!("spec:{tag}").as_bytes()).as_bytes();
    let contract = *Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes()).as_bytes();
    let abi = *Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes()).as_bytes();
    let target_root = format!("Noble.UcmP2p.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "ucm_p2p_kernel",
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
    let digest = Blake3Hex32::of_bytes(&npkg);
    (digest, npkg)
}

fn branch_name(raw: &str) -> UcmBranchName {
    UcmBranchName::parse(raw).expect("valid test branch name")
}

struct SeededBranch {
    gen1_head: Blake3Hex32,
    gen2_head: Blake3Hex32,
    leaf_blob: Blake3Hex32,
    caller_blob: Blake3Hex32,
    caller_root: Blake3Hex32,
    npkg_digest: Blake3Hex32,
}

fn seed_two_term_branch(store_dir: &Path, branch: &str) -> SeededBranch {
    let mut store = LocalOfflineStore::open(store_dir.to_path_buf()).expect("open store");
    let (leaf_blob, leaf_root, leaf_wire) = lower_nssa_to_nfd1(NSSA_LEAF);
    let (caller_blob, caller_root, caller_wire) = lower_nssa_to_nfd1(NSSA_CALLER);
    let (npkg_digest, npkg_bytes) = build_structural_npkg_v3("caller_v1");

    store
        .put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf NFD1");
    store
        .put_blob_verified(&caller_blob, &caller_wire)
        .expect("put caller NFD1");
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg v3");

    let snap0 = NamespaceSnapshot::empty();
    let _d0 = put_snapshot(&mut store, &snap0).expect("put gen0");

    let snap1 = add_term(
        &snap0,
        &UcmPath::parse("math.leaf").expect("valid path"),
        TermBinding {
            dag_blob: leaf_blob.clone(),
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "leaf addition kernel".to_string(),
        },
    )
    .expect("add math.leaf");
    let gen1_head = put_snapshot(&mut store, &snap1).expect("put gen1");

    let snap2 = add_term(
        &snap1,
        &UcmPath::parse("math.caller").expect("valid path"),
        TermBinding {
            dag_blob: caller_blob.clone(),
            dag_root: caller_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: Some(Blake3Hex32::of_bytes(b"spec:caller_v1")),
            npkg_v3_blob: Some(npkg_digest.clone()),
            callee_roots: vec![leaf_root.clone()],
            doc_summary: "caller invoking math.leaf".to_string(),
        },
    )
    .expect("add math.caller");
    let gen2_head = put_snapshot(&mut store, &snap2).expect("put gen2");
    write_ucm_branch_head_cas(store_dir, &branch_name(branch), None, &gen2_head)
        .expect("write branch head");

    SeededBranch {
        gen1_head,
        gen2_head,
        leaf_blob,
        caller_blob,
        caller_root,
        npkg_digest,
    }
}

#[derive(Clone, Copy)]
enum HostileBaoMode {
    FlipBaoChunkBit,
    ForgeReencodedPayload,
}

async fn spawn_hostile_ucm_server(
    store_dir: PathBuf,
    branch_head: Blake3Hex32,
    generation: u64,
    tamper_digest: Blake3Hex32,
    mode: HostileBaoMode,
) -> (iroh::EndpointAddr, Endpoint, tokio::task::JoinHandle<()>) {
    let endpoint = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind hostile loopback")
        .alpns(vec![NOBLE_UCM_SYNC_ALPN.to_vec()])
        .bind()
        .await
        .expect("bind hostile endpoint");
    let addr = endpoint.addr();
    let ep_task = endpoint.clone();

    let handle = tokio::spawn(async move {
        while let Some(incoming) = ep_task.accept().await {
            let Ok(conn) = incoming.await else {
                continue;
            };
            let dir_conn = store_dir.clone();
            let head_conn = branch_head.clone();
            let tamper_conn = tamper_digest.clone();
            tokio::spawn(async move {
                while let Ok((mut send, mut recv)) = conn.accept_bi().await {
                    let mut hdr = [0u8; 5];
                    if recv.read_exact(&mut hdr).await.is_err() {
                        break;
                    }
                    let req_len = u32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
                    let mut req_buf = vec![0u8; req_len];
                    if recv.read_exact(&mut req_buf).await.is_err() {
                        break;
                    }
                    let Ok(req) = serde_json::from_slice::<UcmWireRequest>(&req_buf) else {
                        break;
                    };
                    let store =
                        LocalOfflineStore::open_existing(dir_conn.clone()).expect("open hostile");
                    let resp = match req {
                        UcmWireRequest::GetBranchHead { .. } => UcmWireResponse::BranchHead {
                            head_digest_hex: Some(head_conn.to_hex()),
                            generation: Some(generation),
                        },
                        UcmWireRequest::FetchBlobBao { digest_hex } => {
                            let d = Blake3Hex32::parse_hex(&digest_hex).expect("hex");
                            match store.get_blob(&d).expect("read blob") {
                                Some(mut raw) => {
                                    let bao = if d == tamper_conn {
                                        match mode {
                                            HostileBaoMode::FlipBaoChunkBit => {
                                                let mut s = encode_bao_stream(&raw)
                                                    .expect("encode valid bao");
                                                s.packets[0].data[0] ^= 0x01;
                                                s
                                            }
                                            HostileBaoMode::ForgeReencodedPayload => {
                                                raw[0] ^= 0x01;
                                                encode_bao_stream(&raw)
                                                    .expect("encode forged bao")
                                            }
                                        }
                                    } else {
                                        encode_bao_stream(&raw).expect("encode bao")
                                    };
                                    let bao_json =
                                        serde_json::to_string(&bao).expect("serialize bao");
                                    UcmWireResponse::BlobBao { bao_json }
                                }
                                None => UcmWireResponse::NotFound,
                            }
                        }
                        UcmWireRequest::HaveBlobs { digests } => {
                            UcmWireResponse::HaveBlobsResp { missing: digests }
                        }
                        UcmWireRequest::PushBranch { .. } | UcmWireRequest::GetHealth => {
                            UcmWireResponse::NotFound
                        }
                    };
                    let resp_bytes = serde_json::to_vec(&resp).expect("encode hostile resp");
                    let len_u32 = u32::try_from(resp_bytes.len()).expect("len u32");
                    if send.write_all(&[UCM_RESP_STATUS_OK]).await.is_err()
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
async fn live_quic_bao_ucm_push_delta_only_peer_a_to_peer_b() {
    let dir_a = TempDirGuard::create("push-a");
    let dir_b = TempDirGuard::create("push-b");

    let seeded = seed_two_term_branch(dir_a.path(), "main");

    let server_b = IrohUcmSyncServer::bind_loopback(dir_b.path().to_path_buf())
        .await
        .expect("bind Peer B UCM server");
    let addr_b = server_b.endpoint_addr();
    let accept_b = server_b.spawn_accept_loop();

    // First push: transfers all 4 blobs (NUCM snapshot + leaf NFD1 + caller NFD1 + .npkg v3).
    let report1 = ucm_push_over_quic_bao(dir_a.path(), addr_b.clone(), "main")
        .await
        .expect("initial ucm_push_over_quic_bao must succeed");
    assert_eq!(report1.branch, "main");
    assert_eq!(report1.old_head, None);
    assert_eq!(report1.new_head, seeded.gen2_head);
    assert_eq!(report1.new_generation, 2);
    assert_eq!(report1.blobs_transferred, 4);
    assert_eq!(report1.already_present_blobs, 0);
    assert!(report1.bytes_transferred > 0);
    assert!(report1.bao_verified);
    assert!(!report1.execution_admitted);
    assert_eq!(
        read_ucm_branch_head(dir_b.path(), &branch_name("main")).expect("read Peer B head"),
        Some(seeded.gen2_head.clone())
    );

    // Second push of identical state: strictly delta-only (0 blobs transferred!).
    let report2 = ucm_push_over_quic_bao(dir_a.path(), addr_b.clone(), "main")
        .await
        .expect("idempotent second ucm_push must succeed");
    assert_eq!(report2.old_head, Some(seeded.gen2_head.clone()));
    assert_eq!(report2.new_head, seeded.gen2_head);
    assert_eq!(report2.blobs_transferred, 0);
    assert_eq!(report2.already_present_blobs, 4);
    assert_eq!(report2.bytes_transferred, 0);
    assert!(report2.bao_verified);
    assert!(!report2.execution_admitted);

    // Add 1 new term on Peer A (gen 3) -> delta push sends ONLY 2 new blobs (new NUCM + mul NFD1).
    let mut store_a = LocalOfflineStore::open(dir_a.path().to_path_buf()).expect("open Peer A");
    let snap2 = get_snapshot(&store_a, &seeded.gen2_head).expect("load snap2");
    let (mul_blob, mul_root, mul_wire) = lower_nssa_to_nfd1(NSSA_MUL);
    store_a
        .put_blob_verified(&mul_blob, &mul_wire)
        .expect("put mul NFD1");
    let snap3 = add_term(
        &snap2,
        &UcmPath::parse("math.mul").expect("valid path"),
        TermBinding {
            dag_blob: mul_blob.clone(),
            dag_root: mul_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "mul kernel".to_string(),
        },
    )
    .expect("add math.mul");
    let gen3_head = put_snapshot(&mut store_a, &snap3).expect("put snap3");
    write_ucm_branch_head_cas(
        dir_a.path(),
        &branch_name("main"),
        Some(&seeded.gen2_head),
        &gen3_head,
    )
    .expect("advance Peer A to gen3");

    let report3 = ucm_push_over_quic_bao(dir_a.path(), addr_b, "main")
        .await
        .expect("delta gen3 push must succeed");
    assert_eq!(report3.new_head, gen3_head);
    assert_eq!(report3.new_generation, 3);
    assert_eq!(report3.blobs_transferred, 2);
    assert_eq!(report3.already_present_blobs, 3);
    assert!(report3.bao_verified);
    assert!(!report3.execution_admitted);
    assert_eq!(
        read_ucm_branch_head(dir_b.path(), &branch_name("main")).expect("read Peer B gen3 head"),
        Some(gen3_head)
    );

    accept_b.abort();
    server_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_ucm_pull_delta_only_peer_b_to_peer_c() {
    let dir_b = TempDirGuard::create("pull-b");
    let dir_c = TempDirGuard::create("pull-c");

    let seeded = seed_two_term_branch(dir_b.path(), "main");

    // Pre-populate Peer C with ONLY the leaf NFD1 blob to verify delta skipping on pull.
    let store_b = LocalOfflineStore::open_existing(dir_b.path().to_path_buf()).expect("open B");
    let leaf_bytes = store_b
        .get_blob(&seeded.leaf_blob)
        .expect("get leaf")
        .expect("leaf present");
    let mut store_c_init = LocalOfflineStore::open(dir_c.path().to_path_buf()).expect("open C");
    store_c_init
        .put_blob_verified(&seeded.leaf_blob, &leaf_bytes)
        .expect("seed shared leaf on Peer C");

    let server_b = IrohUcmSyncServer::bind_loopback(dir_b.path().to_path_buf())
        .await
        .expect("bind Peer B server");
    let addr_b = server_b.endpoint_addr();
    let accept_b = server_b.spawn_accept_loop();

    let pull1 = ucm_pull_over_quic_bao(dir_c.path(), addr_b.clone(), "main")
        .await
        .expect("ucm_pull_over_quic_bao must succeed");
    assert_eq!(pull1.old_head, None);
    assert_eq!(pull1.new_head, seeded.gen2_head);
    assert_eq!(pull1.new_generation, 2);
    assert_eq!(pull1.blobs_transferred, 3);
    assert_eq!(pull1.already_present_blobs, 1);
    assert_eq!(pull1.wire_fetches, 3);
    assert!(pull1.bao_verified);
    assert!(!pull1.execution_admitted);
    assert_eq!(
        read_ucm_branch_head(dir_c.path(), &branch_name("main")).expect("read Peer C head"),
        Some(seeded.gen2_head.clone())
    );

    // Verify snapshot + NFD1 + .npkg v3 blobs on Peer C match Peer B bit-for-bit.
    let store_c = LocalOfflineStore::open_existing(dir_c.path().to_path_buf()).expect("open C ro");
    let snap_b = get_snapshot(&store_b, &seeded.gen2_head).expect("snap B");
    let snap_c = get_snapshot(&store_c, &seeded.gen2_head).expect("snap C");
    assert_eq!(snap_b, snap_c);
    for digest in [&seeded.leaf_blob, &seeded.caller_blob, &seeded.npkg_digest] {
        assert_eq!(
            store_b.get_blob(digest).expect("B blob"),
            store_c.get_blob(digest).expect("C blob")
        );
    }

    // Second pull: 0 missing blobs, 0 wire blob fetches!
    let pull2 = ucm_pull_over_quic_bao(dir_c.path(), addr_b, "main")
        .await
        .expect("idempotent second pull must succeed");
    assert_eq!(pull2.blobs_transferred, 0);
    assert_eq!(pull2.already_present_blobs, 4);
    assert_eq!(pull2.wire_fetches, 0);
    assert!(pull2.bao_verified);

    accept_b.abort();
    server_b.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_ucm_rejects_generation_regression_on_push_and_pull() {
    let dir_gen1 = TempDirGuard::create("reg-gen1");
    let dir_gen2 = TempDirGuard::create("reg-gen2");
    let dir_divergent = TempDirGuard::create("reg-div");

    let seeded2 = seed_two_term_branch(dir_gen2.path(), "main");

    // Seed dir_gen1 with gen 1 only.
    let mut s1 = LocalOfflineStore::open(dir_gen1.path().to_path_buf()).expect("open gen1");
    let (leaf_blob, leaf_root, leaf_wire) = lower_nssa_to_nfd1(NSSA_LEAF);
    s1.put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf");
    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut s1, &snap0).expect("put gen0");
    let snap1 = add_term(
        &snap0,
        &UcmPath::parse("math.leaf").expect("path"),
        TermBinding {
            dag_blob: leaf_blob.clone(),
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "leaf".to_string(),
        },
    )
    .expect("add leaf");
    let gen1_head = put_snapshot(&mut s1, &snap1).expect("put gen1");
    write_ucm_branch_head_cas(dir_gen1.path(), &branch_name("main"), None, &gen1_head)
        .expect("head gen1");

    // Seed dir_divergent with a conflicting gen 2 (same generation, different head + unique blob).
    let mut sd = LocalOfflineStore::open(dir_divergent.path().to_path_buf()).expect("open div");
    let (alt_blob, alt_root, alt_wire) = lower_nssa_to_nfd1(NSSA_ALT);
    sd.put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf");
    sd.put_blob_verified(&alt_blob, &alt_wire)
        .expect("put alt");
    let _ = put_snapshot(&mut sd, &snap0).expect("put gen0");
    let _ = put_snapshot(&mut sd, &snap1).expect("put gen1");
    let snap2_div = add_term(
        &snap1,
        &UcmPath::parse("math.alt").expect("path"),
        TermBinding {
            dag_blob: alt_blob.clone(),
            dag_root: alt_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "divergent alt".to_string(),
        },
    )
    .expect("add alt");
    let div_head = put_snapshot(&mut sd, &snap2_div).expect("put div gen2");
    assert_ne!(div_head, seeded2.gen2_head);
    write_ucm_branch_head_cas(dir_divergent.path(), &branch_name("main"), None, &div_head)
        .expect("head div");

    let srv_gen2 = IrohUcmSyncServer::bind_loopback(dir_gen2.path().to_path_buf())
        .await
        .expect("bind gen2");
    let addr_gen2 = srv_gen2.endpoint_addr();
    let acc_gen2 = srv_gen2.spawn_accept_loop();

    let srv_gen1 = IrohUcmSyncServer::bind_loopback(dir_gen1.path().to_path_buf())
        .await
        .expect("bind gen1");
    let addr_gen1 = srv_gen1.endpoint_addr();
    let acc_gen1 = srv_gen1.spawn_accept_loop();

    let srv_div = IrohUcmSyncServer::bind_loopback(dir_divergent.path().to_path_buf())
        .await
        .expect("bind div");
    let addr_div = srv_div.endpoint_addr();
    let acc_div = srv_div.spawn_accept_loop();

    // 1. Push gen1 -> gen2 MUST fail with E_UCM_GENERATION_REGRESSION.
    let err_push_old = ucm_push_over_quic_bao(dir_gen1.path(), addr_gen2.clone(), "main")
        .await
        .expect_err("stale push gen1 -> gen2 must fail");
    assert!(
        err_push_old.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_push_old}"
    );

    // 2. Pull gen1 into gen2 MUST fail with E_UCM_GENERATION_REGRESSION.
    let err_pull_old = ucm_pull_over_quic_bao(dir_gen2.path(), addr_gen1, "main")
        .await
        .expect_err("stale pull gen1 -> gen2 must fail");
    assert!(
        err_pull_old.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_pull_old}"
    );

    // 3. Push conflicting same-gen2 -> gen2 MUST fail without polluting gen2 blobs or head.
    let err_push_div = ucm_push_over_quic_bao(dir_divergent.path(), addr_gen2, "main")
        .await
        .expect_err("conflicting same-gen push must fail");
    assert!(
        err_push_div.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_push_div}"
    );

    // 4. Pull conflicting same-gen2 into gen2 MUST fail without polluting gen2 blobs or head.
    let err_pull_div = ucm_pull_over_quic_bao(dir_gen2.path(), addr_div, "main")
        .await
        .expect_err("conflicting same-gen pull must fail");
    assert!(
        err_pull_div.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_pull_div}"
    );

    // Verify dir_gen2 head is untouched and divergent alt_blob was NOT written to dir_gen2.
    assert_eq!(
        read_ucm_branch_head(dir_gen2.path(), &branch_name("main")).expect("read gen2 head"),
        Some(seeded2.gen2_head)
    );
    let store_gen2 = LocalOfflineStore::open_existing(dir_gen2.path().to_path_buf()).expect("ro");
    assert!(
        store_gen2
            .get_blob(&alt_blob)
            .expect("check alt")
            .is_none(),
        "divergent blob must NOT pollute target store on rejected sync"
    );

    acc_gen2.abort();
    acc_gen1.abort();
    acc_div.abort();
    srv_gen2.close().await;
    srv_gen1.close().await;
    srv_div.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_ucm_rejects_one_bit_bao_corruption_tamper() {
    let dir_src = TempDirGuard::create("tamper-src");
    let seeded = seed_two_term_branch(dir_src.path(), "main");

    // Case A: Hostile peer flips 1 bit inside a Bao chunk packet over real QUIC.
    {
        let dir_dst = TempDirGuard::create("tamper-dst-chunk");
        let (addr, ep, handle) = spawn_hostile_ucm_server(
            dir_src.path().to_path_buf(),
            seeded.gen2_head.clone(),
            2,
            seeded.caller_blob.clone(),
            HostileBaoMode::FlipBaoChunkBit,
        )
        .await;

        let err = ucm_pull_over_quic_bao(dir_dst.path(), addr, "main")
            .await
            .expect_err("1-bit Bao chunk flip MUST fail closed");
        assert!(
            err.contains(E_BAO_ROOT_MISMATCH),
            "expected {E_BAO_ROOT_MISMATCH}, got: {err}"
        );
        assert_eq!(
            read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("read clean head"),
            None,
            "branch head must remain clean after Bao tamper"
        );
        assert!(
            !dir_dst.path().join("blobs").exists(),
            "local blob store must remain untouched after Bao tamper"
        );

        handle.abort();
        ep.close().await;
    }

    // Case B: Hostile peer flips 1 bit in payload and re-encodes a forged Bao stream.
    {
        let dir_dst = TempDirGuard::create("tamper-dst-forged");
        let (addr, ep, handle) = spawn_hostile_ucm_server(
            dir_src.path().to_path_buf(),
            seeded.gen2_head.clone(),
            2,
            seeded.caller_blob.clone(),
            HostileBaoMode::ForgeReencodedPayload,
        )
        .await;

        let err = ucm_pull_over_quic_bao(dir_dst.path(), addr, "main")
            .await
            .expect_err("forged re-encoded Bao payload MUST fail BLAKE3 binding");
        assert!(
            err.contains("mismatch") || err.contains("Mismatch"),
            "expected BLAKE3 mismatch error, got: {err}"
        );
        assert_eq!(
            read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("read clean head"),
            None
        );
        assert!(!dir_dst.path().join("blobs").exists());

        handle.abort();
        ep.close().await;
    }

    // Case C: Tamper a stored .blob file on disk on an honest IrohUcmSyncServer.
    {
        let dir_corrupt = TempDirGuard::create("tamper-disk-src");
        let dir_dst = TempDirGuard::create("tamper-disk-dst");
        let seeded_c = seed_two_term_branch(dir_corrupt.path(), "main");

        let store_c =
            LocalOfflineStore::open_existing(dir_corrupt.path().to_path_buf()).expect("open");
        let blob_path = store_c
            .blobs()
            .blob_path(&BundleHash::from_digest(seeded_c.caller_blob.clone()));
        let mut raw = fs::read(&blob_path).expect("read stored blob");
        raw[0] ^= 0x01;
        fs::write(&blob_path, &raw).expect("corrupt stored blob on disk");

        let srv = IrohUcmSyncServer::bind_loopback(dir_corrupt.path().to_path_buf())
            .await
            .expect("bind honest server");
        let addr = srv.endpoint_addr();
        let acc = srv.spawn_accept_loop();

        let err = ucm_pull_over_quic_bao(dir_dst.path(), addr, "main")
            .await
            .expect_err("on-disk tampered blob MUST fail closed");
        assert!(
            err.contains("mismatch") || err.contains("Mismatch") || err.contains("rejected"),
            "expected tamper rejection, got: {err}"
        );
        assert_eq!(
            read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("read clean head"),
            None
        );
        assert!(!dir_dst.path().join("blobs").exists());

        acc.abort();
        srv.close().await;
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_ucm_remote_exec_verifies_closure_and_rejects_tamper() {
    let dir_a = TempDirGuard::create("rexec-a");
    let dir_b = TempDirGuard::create("rexec-b");
    let dir_dry = TempDirGuard::create("rexec-dry");

    let seeded = seed_two_term_branch(dir_a.path(), "main");

    // Add an unrelated term (`math.mul`) so we prove remote-exec pulls ONLY `math.caller`'s
    // transitive closure (`NUCM` + `caller` + `leaf` + `.npkg` v3 = 4 blobs, NOT `math.mul`).
    let mut store_a = LocalOfflineStore::open(dir_a.path().to_path_buf()).expect("open A");
    let snap2 = get_snapshot(&store_a, &seeded.gen2_head).expect("snap2");
    let (mul_blob, mul_root, mul_wire) = lower_nssa_to_nfd1(NSSA_MUL);
    store_a
        .put_blob_verified(&mul_blob, &mul_wire)
        .expect("put mul");
    let snap3 = add_term(
        &snap2,
        &UcmPath::parse("math.mul").expect("path"),
        TermBinding {
            dag_blob: mul_blob.clone(),
            dag_root: mul_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "unrelated mul".to_string(),
        },
    )
    .expect("add mul");
    let gen3_head = put_snapshot(&mut store_a, &snap3).expect("put gen3");
    write_ucm_branch_head_cas(
        dir_a.path(),
        &branch_name("main"),
        Some(&seeded.gen2_head),
        &gen3_head,
    )
    .expect("advance to gen3");

    let srv_a = IrohUcmSyncServer::bind_loopback(dir_a.path().to_path_buf())
        .await
        .expect("bind A");
    let addr_a = srv_a.endpoint_addr();
    let acc_a = srv_a.spawn_accept_loop();

    // Dry-run verifies full closure without writing anything to disk.
    let dry_rep = ucm_remote_exec_over_quic_bao(
        dir_dry.path(),
        addr_a.clone(),
        "main",
        "math.caller",
        RemoteExecMode::DryRun,
    )
    .await
    .expect("dry-run remote-exec must succeed");
    assert!(dry_rep.dry_run);
    assert!(dry_rep.closure_verified);
    assert!(dry_rep.bao_verified);
    assert!(!dry_rep.execution_admitted);
    assert_eq!(dry_rep.dag_root, seeded.caller_root);
    assert_eq!(dry_rep.npkg_v3_blob, Some(seeded.npkg_digest.clone()));
    assert_eq!(dry_rep.closure_blobs.len(), 4);
    assert!(!dir_dry.path().join("blobs").exists());

    // Live pull + verify for `math.caller`.
    let rep = ucm_remote_exec_over_quic_bao(
        dir_b.path(),
        addr_a.clone(),
        "main",
        "math.caller",
        RemoteExecMode::PersistVerified,
    )
    .await
    .expect("live remote-exec must succeed");
    assert!(!rep.dry_run);
    assert!(rep.closure_verified);
    assert!(rep.bao_verified);
    assert!(!rep.execution_admitted);
    assert_eq!(rep.term_path, "math.caller");
    assert_eq!(rep.snapshot_digest, gen3_head);
    assert_eq!(rep.snapshot_generation, 3);
    assert_eq!(rep.dag_blob, seeded.caller_blob);
    assert_eq!(rep.dag_root, seeded.caller_root);
    assert_eq!(rep.npkg_v3_blob, Some(seeded.npkg_digest.clone()));
    assert_eq!(rep.blobs_transferred, 4);
    assert_eq!(rep.closure_attestation_blake3, dry_rep.closure_attestation_blake3);

    // Unrelated `math.mul` blob was NOT pulled into dir_b.
    let store_b = LocalOfflineStore::open_existing(dir_b.path().to_path_buf()).expect("open B");
    assert!(store_b.get_blob(&mul_blob).expect("check mul").is_none());

    // Hash-prefix selector `#<12-hex>` resolves identically with 0 new blob transfers.
    let hash_sel = format!("#{}", &seeded.caller_root.to_hex()[..12]);
    let rep_hash = ucm_remote_exec_over_quic_bao(
        dir_b.path(),
        addr_a.clone(),
        "main",
        &hash_sel,
        RemoteExecMode::PersistVerified,
    )
    .await
    .expect("hash-selector remote-exec must succeed");
    assert_eq!(rep_hash.term_path, "math.caller");
    assert_eq!(rep_hash.blobs_transferred, 0);
    assert_eq!(rep_hash.already_present_blobs, 4);
    assert!(!rep_hash.execution_admitted);

    acc_a.abort();
    srv_a.close().await;

    // Negative control 1: tampered closure blob over QUIC rejects fail-closed.
    {
        let dir_bad = TempDirGuard::create("rexec-tamper");
        let (bad_addr, bad_ep, bad_handle) = spawn_hostile_ucm_server(
            dir_a.path().to_path_buf(),
            gen3_head.clone(),
            3,
            seeded.npkg_digest.clone(),
            HostileBaoMode::FlipBaoChunkBit,
        )
        .await;
        let err = ucm_remote_exec_over_quic_bao(
            dir_bad.path(),
            bad_addr,
            "main",
            "math.caller",
            RemoteExecMode::PersistVerified,
        )
        .await
        .expect_err("tampered .npkg v3 Bao chunk must fail remote-exec");
        assert!(
            err.contains(E_BAO_ROOT_MISMATCH),
            "expected {E_BAO_ROOT_MISMATCH}, got: {err}"
        );
        assert!(!dir_bad.path().join("blobs").exists());
        bad_handle.abort();
        bad_ep.close().await;
    }

    // Negative control 2: missing callee closure blob on remote server rejects fail-closed.
    {
        let dir_miss_src = TempDirGuard::create("rexec-miss-src");
        let dir_miss_dst = TempDirGuard::create("rexec-miss-dst");
        let seeded_m = seed_two_term_branch(dir_miss_src.path(), "main");
        let store_m =
            LocalOfflineStore::open_existing(dir_miss_src.path().to_path_buf()).expect("open");
        let leaf_path = store_m
            .blobs()
            .blob_path(&BundleHash::from_digest(seeded_m.leaf_blob));
        fs::remove_file(&leaf_path).expect("delete callee leaf blob on server");

        let srv_m = IrohUcmSyncServer::bind_loopback(dir_miss_src.path().to_path_buf())
            .await
            .expect("bind missing-blob server");
        let addr_m = srv_m.endpoint_addr();
        let acc_m = srv_m.spawn_accept_loop();

        let err = ucm_remote_exec_over_quic_bao(
            dir_miss_dst.path(),
            addr_m,
            "main",
            "math.caller",
            RemoteExecMode::PersistVerified,
        )
        .await
        .expect_err("missing callee blob must fail remote-exec");
        assert!(
            err.contains(E_UCM_CLOSURE_BLOB_MISSING),
            "expected {E_UCM_CLOSURE_BLOB_MISSING}, got: {err}"
        );
        assert!(!dir_miss_dst.path().join("blobs").exists());

        acc_m.abort();
        srv_m.close().await;
    }
}

async fn send_raw_ucm_push_frame(
    peer_addr: EndpointAddr,
    req: &UcmWireRequest,
) -> (u8, String) {
    let ep = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .bind_addr(SocketAddr::from((Ipv4Addr::LOCALHOST, 0)))
        .expect("bind raw client")
        .bind()
        .await
        .expect("bind raw ep");
    let conn = ep
        .connect(peer_addr, NOBLE_UCM_SYNC_ALPN)
        .await
        .expect("connect raw");
    let (mut send, mut recv) = conn.open_bi().await.expect("open_bi raw");
    let req_bytes = serde_json::to_vec(req).expect("serialize raw push");
    let len_u32 = u32::try_from(req_bytes.len()).expect("len u32");
    send.write_all(&[UCM_REQ_KIND_PUSH])
        .await
        .expect("write kind");
    send.write_all(&len_u32.to_be_bytes())
        .await
        .expect("write len");
    send.write_all(&req_bytes).await.expect("write body");
    let _ = send.finish();

    let mut hdr = [0u8; 5];
    recv.read_exact(&mut hdr).await.expect("read resp hdr");
    let status = hdr[0];
    let resp_len = u32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
    let mut buf = vec![0u8; resp_len];
    recv.read_exact(&mut buf).await.expect("read resp body");
    conn.close(0u32.into(), b"done");
    ep.close().await;
    (status, String::from_utf8_lossy(&buf).into_owned())
}

fn wire_bao_blob(raw: &[u8]) -> UcmWireBaoBlob {
    let digest = Blake3Hex32::of_bytes(raw);
    let stream = encode_bao_stream(raw).expect("encode bao");
    let bao_json = serde_json::to_string(&stream).expect("serialize bao");
    UcmWireBaoBlob {
        digest_hex: digest.to_hex(),
        bao_json,
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_push_rejects_u64_max_and_unlinked_parent_history() {
    let dir_srv = TempDirGuard::create("adv-anc-srv");
    let seeded = seed_two_term_branch(dir_srv.path(), "main");

    let srv = IrohUcmSyncServer::bind_loopback(dir_srv.path().to_path_buf())
        .await
        .expect("bind server");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    // 1. Forge a snapshot with generation = u64::MAX linked to current head -> MUST reject.
    let mut max_snap = NamespaceSnapshot::empty();
    max_snap.generation = u64::MAX;
    max_snap.parent_snapshot = Some(seeded.gen2_head.clone());
    let max_wire = max_snap.encode_wire().expect("encode max snap");
    let max_digest = Blake3Hex32::of_bytes(&max_wire);
    let (status_max, body_max) = send_raw_ucm_push_frame(
        addr.clone(),
        &UcmWireRequest::PushBranch {
            branch: "main".to_string(),
            head_digest_hex: max_digest.to_hex(),
            blobs: vec![wire_bao_blob(&max_wire)],
        },
    )
    .await;
    assert_eq!(status_max, UCM_RESP_STATUS_ERR);
    assert!(
        body_max.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {body_max}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_srv.path(), &branch_name("main")).expect("read head"),
        Some(seeded.gen2_head.clone())
    );

    // 2. Also reject u64::MAX on a brand-new empty branch so attacker cannot lock it forever.
    let (status_empty_max, body_empty_max) = send_raw_ucm_push_frame(
        addr.clone(),
        &UcmWireRequest::PushBranch {
            branch: "fresh-branch".to_string(),
            head_digest_hex: max_digest.to_hex(),
            blobs: vec![wire_bao_blob(&max_wire)],
        },
    )
    .await;
    assert_eq!(status_empty_max, UCM_RESP_STATUS_ERR);
    assert!(
        body_empty_max.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {body_empty_max}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_srv.path(), &branch_name("fresh-branch")).expect("read fresh"),
        None
    );

    // 3. Forge an unlinked higher-generation snapshot (gen 5 -> unrelated genesis) -> MUST reject.
    let unrelated_genesis = NamespaceSnapshot::empty();
    let gen0_wire = unrelated_genesis.encode_wire().expect("encode gen0");
    let gen0_digest = Blake3Hex32::of_bytes(&gen0_wire);
    let mut unlinked_snap = NamespaceSnapshot::empty();
    unlinked_snap.generation = 5;
    unlinked_snap.parent_snapshot = Some(gen0_digest);
    let unlinked_wire = unlinked_snap.encode_wire().expect("encode unlinked");
    let unlinked_digest = Blake3Hex32::of_bytes(&unlinked_wire);
    let (status_unlinked, body_unlinked) = send_raw_ucm_push_frame(
        addr.clone(),
        &UcmWireRequest::PushBranch {
            branch: "main".to_string(),
            head_digest_hex: unlinked_digest.to_hex(),
            blobs: vec![wire_bao_blob(&unlinked_wire), wire_bao_blob(&gen0_wire)],
        },
    )
    .await;
    assert_eq!(status_unlinked, UCM_RESP_STATUS_ERR);
    assert!(
        body_unlinked.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {body_unlinked}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_srv.path(), &branch_name("main")).expect("head preserved"),
        Some(seeded.gen2_head.clone())
    );

    // 4. Multi-hop legitimate fast-forward push (gen 1 -> gen 3 skipping gen 2) MUST succeed!
    let dir_src = TempDirGuard::create("adv-ff-src");
    let dir_dst = TempDirGuard::create("adv-ff-dst");
    let src_seeded = seed_two_term_branch(dir_src.path(), "main");
    let mut store_src = LocalOfflineStore::open(dir_src.path().to_path_buf()).expect("open src");
    let snap2 = get_snapshot(&store_src, &src_seeded.gen2_head).expect("snap2");
    let (mul_blob, mul_root, mul_wire) = lower_nssa_to_nfd1(NSSA_MUL);
    store_src
        .put_blob_verified(&mul_blob, &mul_wire)
        .expect("put mul");
    let snap3 = add_term(
        &snap2,
        &UcmPath::parse("math.mul").expect("path"),
        TermBinding {
            dag_blob: mul_blob,
            dag_root: mul_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "mul".to_string(),
        },
    )
    .expect("add mul");
    let gen3_head = put_snapshot(&mut store_src, &snap3).expect("put gen3");
    write_ucm_branch_head_cas(
        dir_src.path(),
        &branch_name("main"),
        Some(&src_seeded.gen2_head),
        &gen3_head,
    )
    .expect("advance src to gen3");

    // Seed dir_dst at gen1_head only (missing gen2_head!).
    let mut store_dst = LocalOfflineStore::open(dir_dst.path().to_path_buf()).expect("open dst");
    let leaf_raw = store_src
        .get_blob(&src_seeded.leaf_blob)
        .expect("get leaf")
        .expect("leaf");
    let gen1_raw = store_src
        .get_blob(&src_seeded.gen1_head)
        .expect("get gen1")
        .expect("gen1");
    store_dst
        .put_blob_verified(&src_seeded.leaf_blob, &leaf_raw)
        .expect("put dst leaf");
    store_dst
        .put_blob_verified(&src_seeded.gen1_head, &gen1_raw)
        .expect("put dst gen1");
    write_ucm_branch_head_cas(dir_dst.path(), &branch_name("main"), None, &src_seeded.gen1_head)
        .expect("set dst to gen1");

    let srv_dst = IrohUcmSyncServer::bind_loopback(dir_dst.path().to_path_buf())
        .await
        .expect("bind dst");
    let addr_dst = srv_dst.endpoint_addr();
    let acc_dst = srv_dst.spawn_accept_loop();

    let ff_rep = ucm_push_over_quic_bao(dir_src.path(), addr_dst, "main")
        .await
        .expect("multi-hop fast-forward gen1->gen3 must succeed");
    assert_eq!(ff_rep.new_head, gen3_head);
    assert_eq!(ff_rep.new_generation, 3);
    assert_eq!(
        read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("dst head gen3"),
        Some(gen3_head)
    );

    acc_dst.abort();
    srv_dst.close().await;
    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_push_rejects_unsolicited_extra_blob_smuggling() {
    let dir_srv = TempDirGuard::create("adv-smuggle-srv");
    let srv = IrohUcmSyncServer::bind_loopback(dir_srv.path().to_path_buf())
        .await
        .expect("bind server");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    let snap0 = NamespaceSnapshot::empty();
    let snap0_wire = snap0.encode_wire().expect("encode snap0");
    let snap0_digest = Blake3Hex32::of_bytes(&snap0_wire);
    let smuggled_bytes = b"unsolicited smuggled payload".to_vec();
    let smuggled_digest = Blake3Hex32::of_bytes(&smuggled_bytes);

    let (status, body) = send_raw_ucm_push_frame(
        addr,
        &UcmWireRequest::PushBranch {
            branch: "main".to_string(),
            head_digest_hex: snap0_digest.to_hex(),
            blobs: vec![wire_bao_blob(&snap0_wire), wire_bao_blob(&smuggled_bytes)],
        },
    )
    .await;
    assert_eq!(status, UCM_RESP_STATUS_ERR);
    assert!(
        body.contains(E_UCM_REMOTE_TAMPER),
        "expected {E_UCM_REMOTE_TAMPER}, got: {body}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_srv.path(), &branch_name("main")).expect("head empty"),
        None
    );
    assert!(!dir_srv.path().join("blobs").exists());
    let _ = smuggled_digest;

    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_rejects_spec_id_mismatch_against_npkg_v3() {
    let dir_src = TempDirGuard::create("adv-spec-src");
    let dir_dst = TempDirGuard::create("adv-spec-dst");
    let mut store = LocalOfflineStore::open(dir_src.path().to_path_buf()).expect("open src");

    let (leaf_blob, leaf_root, leaf_wire) = lower_nssa_to_nfd1(NSSA_LEAF);
    let (npkg_digest, npkg_bytes) = build_structural_npkg_v3("real_spec_tag");
    store
        .put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf");
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("put npkg");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put snap0");
    let snap1 = add_term(
        &snap0,
        &UcmPath::parse("math.mismatched").expect("path"),
        TermBinding {
            dag_blob: leaf_blob,
            dag_root: leaf_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: Some(Blake3Hex32::of_bytes(b"spec:WRONG_SPEC_ID")),
            npkg_v3_blob: Some(npkg_digest),
            callee_roots: Vec::new(),
            doc_summary: "mismatched spec_id binding".to_string(),
        },
    )
    .expect("add mismatched");
    let head1 = put_snapshot(&mut store, &snap1).expect("put snap1");
    write_ucm_branch_head_cas(dir_src.path(), &branch_name("main"), None, &head1)
        .expect("write head");

    let srv = IrohUcmSyncServer::bind_loopback(dir_src.path().to_path_buf())
        .await
        .expect("bind src");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    let pull_err = ucm_pull_over_quic_bao(dir_dst.path(), addr.clone(), "main")
        .await
        .expect_err("pull MUST reject TermBinding::spec_id != .npkg v3 spec_id");
    assert!(
        pull_err.contains(E_UCM_REMOTE_TAMPER),
        "expected {E_UCM_REMOTE_TAMPER}, got: {pull_err}"
    );
    assert!(!dir_dst.path().join("blobs").exists());

    let rexec_err = ucm_remote_exec_over_quic_bao(
        dir_dst.path(),
        addr,
        "main",
        "math.mismatched",
        RemoteExecMode::DryRun,
    )
    .await
    .expect_err("remote-exec MUST reject TermBinding::spec_id != .npkg v3 spec_id");
    assert!(
        rexec_err.contains(E_UCM_REMOTE_TAMPER),
        "expected {E_UCM_REMOTE_TAMPER}, got: {rexec_err}"
    );

    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_rejects_ambiguous_hash_with_divergent_npkg_blob() {
    let dir_src = TempDirGuard::create("adv-ambig-src");
    let dir_dst = TempDirGuard::create("adv-ambig-dst");
    let mut store = LocalOfflineStore::open(dir_src.path().to_path_buf()).expect("open src");

    let (leaf_blob, leaf_root, leaf_wire) = lower_nssa_to_nfd1(NSSA_LEAF);
    let (npkg_a, npkg_a_bytes) = build_structural_npkg_v3("alias_a");
    let (npkg_b, npkg_b_bytes) = build_structural_npkg_v3("alias_b");
    store
        .put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf");
    store
        .put_blob_verified(&npkg_a, &npkg_a_bytes)
        .expect("put npkg_a");
    store
        .put_blob_verified(&npkg_b, &npkg_b_bytes)
        .expect("put npkg_b");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put snap0");
    let snap1 = add_term(
        &snap0,
        &UcmPath::parse("math.alias_a").expect("path"),
        TermBinding {
            dag_blob: leaf_blob.clone(),
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: Some(Blake3Hex32::of_bytes(b"spec:alias_a")),
            npkg_v3_blob: Some(npkg_a),
            callee_roots: Vec::new(),
            doc_summary: "alias A".to_string(),
        },
    )
    .expect("add alias_a");
    let _ = put_snapshot(&mut store, &snap1).expect("put snap1");
    let snap2 = add_term(
        &snap1,
        &UcmPath::parse("math.alias_b").expect("path"),
        TermBinding {
            dag_blob: leaf_blob,
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: Some(Blake3Hex32::of_bytes(b"spec:alias_b")),
            npkg_v3_blob: Some(npkg_b),
            callee_roots: Vec::new(),
            doc_summary: "alias B".to_string(),
        },
    )
    .expect("add alias_b");
    let head2 = put_snapshot(&mut store, &snap2).expect("put snap2");
    write_ucm_branch_head_cas(dir_src.path(), &branch_name("main"), None, &head2)
        .expect("write head2");

    let srv = IrohUcmSyncServer::bind_loopback(dir_src.path().to_path_buf())
        .await
        .expect("bind src");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    let hash_sel = format!("#{}", &leaf_root.to_hex()[..12]);
    let err = ucm_remote_exec_over_quic_bao(
        dir_dst.path(),
        addr,
        "main",
        &hash_sel,
        RemoteExecMode::DryRun,
    )
    .await
    .expect_err("ambiguous #hash with divergent npkg_v3_blob MUST fail closed");
    assert!(
        err.contains(E_UCM_AMBIGUOUS_HASH),
        "expected {E_UCM_AMBIGUOUS_HASH}, got: {err}"
    );

    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_reclaims_stale_dead_pid_branch_lockfile() {
    let dir_src = TempDirGuard::create("adv-stale-src");
    let dir_dst = TempDirGuard::create("adv-stale-dst");
    let seeded = seed_two_term_branch(dir_src.path(), "main");

    // (a) A pre-existing leftover `.main.lock` containing a dead PID does NOT block
    // kernel-enforced `UcmBranchHeadLock::acquire` or `ucm_push_over_quic_bao`.
    let branches_dir = dir_dst.path().join("ucm-branches");
    fs::create_dir_all(&branches_dir).expect("create ucm-branches");
    fs::write(branches_dir.join(".main.lock"), b"999999999\n").expect("write stale lock");

    let srv = IrohUcmSyncServer::bind_loopback(dir_dst.path().to_path_buf())
        .await
        .expect("bind dst");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    let rep = ucm_push_over_quic_bao(dir_src.path(), addr, "main")
        .await
        .expect("leftover dead-PID lockfile MUST NOT block File::try_lock push");
    assert_eq!(rep.new_head, seeded.gen2_head);
    assert_eq!(
        read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("read dst head"),
        Some(seeded.gen2_head.clone())
    );

    // (b) Holding a live `UcmBranchHeadLock` genuinely blocks concurrent acquisition with
    // `E_UCM_BRANCH_LOCK_TIMEOUT` until dropped.
    let main_branch = branch_name("main");
    let other_branch = branch_name("other");
    let live_lock =
        UcmBranchHeadLock::acquire(dir_dst.path(), &main_branch).expect("acquire live main lock");
    let err_busy = UcmBranchHeadLock::acquire(dir_dst.path(), &main_branch)
        .err()
        .expect("concurrent acquisition while holding live lock MUST time out");
    assert!(
        err_busy.to_string().contains(E_UCM_BRANCH_LOCK_TIMEOUT),
        "expected {E_UCM_BRANCH_LOCK_TIMEOUT}, got: {err_busy}"
    );

    // (c) Bound lock witness rejects wrong-branch and wrong-store writes fail-closed.
    let err_wrong_branch = write_ucm_branch_head_locked(
        dir_dst.path(),
        &other_branch,
        &live_lock,
        &seeded.gen2_head,
    )
    .expect_err("wrong-branch lock witness MUST fail closed");
    assert!(
        err_wrong_branch.to_string().contains(E_UCM_BRANCH_CAS_MISMATCH),
        "expected {E_UCM_BRANCH_CAS_MISMATCH}, got: {err_wrong_branch}"
    );
    let err_wrong_store = write_ucm_branch_head_locked(
        dir_src.path(),
        &main_branch,
        &live_lock,
        &seeded.gen2_head,
    )
    .expect_err("wrong-store lock witness MUST fail closed");
    assert!(
        err_wrong_store.to_string().contains(E_UCM_BRANCH_CAS_MISMATCH),
        "expected {E_UCM_BRANCH_CAS_MISMATCH}, got: {err_wrong_store}"
    );

    drop(live_lock);
    let reacquired = UcmBranchHeadLock::acquire(dir_dst.path(), &main_branch)
        .expect("re-acquiring lock after drop MUST succeed");
    reacquired
        .write_head(&seeded.gen2_head)
        .expect("bound write_head MUST succeed");
    drop(reacquired);

    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_rejects_non_loopback_peer_addr_fail_fast() {
    let dir_local = TempDirGuard::create("adv-nonloop");
    let peer_id = SecretKey::from_bytes(&[7u8; 32]).public();
    let non_loopback_addr = EndpointAddr::from_parts(
        peer_id,
        vec![TransportAddr::Ip(SocketAddr::from((
            Ipv4Addr::new(192, 0, 2, 1),
            4433,
        )))],
    );
    let err_ip = ucm_pull_over_quic_bao(dir_local.path(), non_loopback_addr, "main")
        .await
        .expect_err("non-loopback peer IP MUST be rejected fail-fast");
    assert!(
        err_ip.contains(E_UCM_REMOTE_TAMPER),
        "expected {E_UCM_REMOTE_TAMPER}, got: {err_ip}"
    );

    let empty_addr = EndpointAddr::new(peer_id);
    let err_empty = ucm_pull_over_quic_bao(dir_local.path(), empty_addr, "main")
        .await
        .expect_err("empty peer address MUST be rejected fail-fast");
    assert!(
        err_empty.contains(E_UCM_REMOTE_TAMPER),
        "expected {E_UCM_REMOTE_TAMPER}, got: {err_empty}"
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_readonly_push_policy_blocks_push_and_allows_pull() {
    let dir_srv = TempDirGuard::create("adv-ro-srv");
    let dir_pusher = TempDirGuard::create("adv-ro-push");
    let dir_puller = TempDirGuard::create("adv-ro-pull");

    let seeded = seed_two_term_branch(dir_srv.path(), "main");
    let _ = seed_two_term_branch(dir_pusher.path(), "main");

    let srv = IrohUcmSyncServer::bind_loopback_with_policy(
        dir_srv.path().to_path_buf(),
        UcmPushPolicy::ReadOnly,
    )
    .await
    .expect("bind read-only server");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    // Push MUST fail closed with E_UCM_PUSH_UNAUTHORIZED.
    let push_err = ucm_push_over_quic_bao(dir_pusher.path(), addr.clone(), "main")
        .await
        .expect_err("ReadOnly policy MUST reject PushBranch");
    assert!(
        push_err.contains(E_UCM_PUSH_UNAUTHORIZED),
        "expected {E_UCM_PUSH_UNAUTHORIZED}, got: {push_err}"
    );

    // Pull from the exact same ReadOnly server MUST succeed!
    let pull_rep = ucm_pull_over_quic_bao(dir_puller.path(), addr, "main")
        .await
        .expect("ReadOnly server MUST still serve ucm_pull_over_quic_bao");
    assert_eq!(pull_rep.new_head, seeded.gen2_head);
    assert_eq!(pull_rep.new_generation, 2);
    assert_eq!(
        read_ucm_branch_head(dir_puller.path(), &branch_name("main")).expect("puller head"),
        Some(seeded.gen2_head)
    );

    acc.abort();
    srv.close().await;

    // AllowAuthorizedPeers with empty allowlist MUST also reject unauthorized pushers.
    let dir_auth = TempDirGuard::create("adv-auth-srv");
    let srv_auth = IrohUcmSyncServer::bind_loopback_with_policy(
        dir_auth.path().to_path_buf(),
        UcmPushPolicy::AllowAuthorizedPeers(BTreeSet::new()),
    )
    .await
    .expect("bind allowlist server");
    let addr_auth = srv_auth.endpoint_addr();
    let acc_auth = srv_auth.spawn_accept_loop();
    let auth_err = ucm_push_over_quic_bao(dir_pusher.path(), addr_auth, "main")
        .await
        .expect_err("empty AllowAuthorizedPeers MUST reject PushBranch");
    assert!(
        auth_err.contains(E_UCM_PUSH_UNAUTHORIZED),
        "expected {E_UCM_PUSH_UNAUTHORIZED}, got: {auth_err}"
    );
    acc_auth.abort();
    srv_auth.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_pull_rejects_unlinked_higher_generation_and_allows_multihop_ff() {
    let dir_local = TempDirGuard::create("adv-pull-local");
    let dir_unlinked = TempDirGuard::create("adv-pull-unlinked");
    let seeded_local = seed_two_term_branch(dir_local.path(), "main");

    // Seed remote with unrelated gen 5 history (gen 5 -> gen 0, NOT descending from local gen 2).
    let mut store_u =
        LocalOfflineStore::open(dir_unlinked.path().to_path_buf()).expect("open unlinked");
    let snap0 = NamespaceSnapshot::empty();
    let gen0_d = put_snapshot(&mut store_u, &snap0).expect("put gen0");
    let mut unlinked_snap = NamespaceSnapshot::empty();
    unlinked_snap.generation = 5;
    unlinked_snap.parent_snapshot = Some(gen0_d);
    let unlinked_head = put_snapshot(&mut store_u, &unlinked_snap).expect("put gen5");
    write_ucm_branch_head_cas(dir_unlinked.path(), &branch_name("main"), None, &unlinked_head)
        .expect("write unlinked head");

    let srv_u = IrohUcmSyncServer::bind_loopback(dir_unlinked.path().to_path_buf())
        .await
        .expect("bind unlinked");
    let addr_u = srv_u.endpoint_addr();
    let acc_u = srv_u.spawn_accept_loop();

    let err = ucm_pull_over_quic_bao(dir_local.path(), addr_u, "main")
        .await
        .expect_err("pull MUST reject unlinked higher-generation remote history");
    assert!(
        err.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_local.path(), &branch_name("main")).expect("head unchanged"),
        Some(seeded_local.gen2_head)
    );

    acc_u.abort();
    srv_u.close().await;

    // Legitimate multi-hop pull (gen 1 -> gen 3 fetching intermediate gen 2 via Bao) MUST succeed.
    let dir_remote = TempDirGuard::create("adv-pull-ff-remote");
    let dir_client = TempDirGuard::create("adv-pull-ff-client");
    let seeded_r = seed_two_term_branch(dir_remote.path(), "main");
    let mut store_r = LocalOfflineStore::open(dir_remote.path().to_path_buf()).expect("open r");
    let snap2 = get_snapshot(&store_r, &seeded_r.gen2_head).expect("snap2");
    let (mul_blob, mul_root, mul_wire) = lower_nssa_to_nfd1(NSSA_MUL);
    store_r
        .put_blob_verified(&mul_blob, &mul_wire)
        .expect("put mul");
    let snap3 = add_term(
        &snap2,
        &UcmPath::parse("math.mul").expect("path"),
        TermBinding {
            dag_blob: mul_blob,
            dag_root: mul_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "mul".to_string(),
        },
    )
    .expect("add mul");
    let gen3_head = put_snapshot(&mut store_r, &snap3).expect("put gen3");
    write_ucm_branch_head_cas(
        dir_remote.path(),
        &branch_name("main"),
        Some(&seeded_r.gen2_head),
        &gen3_head,
    )
    .expect("set remote gen3");

    let mut store_c = LocalOfflineStore::open(dir_client.path().to_path_buf()).expect("open c");
    let leaf_raw = store_r
        .get_blob(&seeded_r.leaf_blob)
        .expect("leaf")
        .expect("leaf");
    let gen1_raw = store_r
        .get_blob(&seeded_r.gen1_head)
        .expect("gen1")
        .expect("gen1");
    store_c
        .put_blob_verified(&seeded_r.leaf_blob, &leaf_raw)
        .expect("put c leaf");
    store_c
        .put_blob_verified(&seeded_r.gen1_head, &gen1_raw)
        .expect("put c gen1");
    write_ucm_branch_head_cas(
        dir_client.path(),
        &branch_name("main"),
        None,
        &seeded_r.gen1_head,
    )
    .expect("set client gen1");

    let srv_r = IrohUcmSyncServer::bind_loopback(dir_remote.path().to_path_buf())
        .await
        .expect("bind r");
    let addr_r = srv_r.endpoint_addr();
    let acc_r = srv_r.spawn_accept_loop();

    let pull_ff = ucm_pull_over_quic_bao(dir_client.path(), addr_r, "main")
        .await
        .expect("multi-hop fast-forward pull gen1 -> gen3 MUST succeed");
    assert_eq!(pull_ff.new_head, gen3_head);
    assert_eq!(pull_ff.new_generation, 3);
    assert_eq!(
        read_ucm_branch_head(dir_client.path(), &branch_name("main")).expect("client gen3"),
        Some(gen3_head)
    );

    acc_r.abort();
    srv_r.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_rejects_u64_max_minus_1_and_huge_single_hop_jump_on_push_and_pull() {
    let dir_srv = TempDirGuard::create("adv-p01-srv");
    let seeded = seed_two_term_branch(dir_srv.path(), "main");

    let srv = IrohUcmSyncServer::bind_loopback(dir_srv.path().to_path_buf())
        .await
        .expect("bind p01 server");
    let addr_srv = srv.endpoint_addr();
    let acc_srv = srv.spawn_accept_loop();

    // 1. Push `u64::MAX - 1` linked to current head AND to empty branch -> MUST reject.
    let mut brick_snap = NamespaceSnapshot::empty();
    brick_snap.generation = u64::MAX - 1;
    brick_snap.parent_snapshot = Some(seeded.gen2_head.clone());
    let brick_wire = brick_snap.encode_wire().expect("encode u64::MAX-1 snap");
    let brick_digest = Blake3Hex32::of_bytes(&brick_wire);

    let (st_brick, body_brick) = send_raw_ucm_push_frame(
        addr_srv.clone(),
        &UcmWireRequest::PushBranch {
            branch: "main".to_string(),
            head_digest_hex: brick_digest.to_hex(),
            blobs: vec![wire_bao_blob(&brick_wire)],
        },
    )
    .await;
    assert_eq!(st_brick, UCM_RESP_STATUS_ERR);
    assert!(
        body_brick.contains(E_UCM_GENERATION_REGRESSION),
        "push u64::MAX-1 expected {E_UCM_GENERATION_REGRESSION}, got: {body_brick}"
    );
    let (st_brick_empty, body_brick_empty) = send_raw_ucm_push_frame(
        addr_srv.clone(),
        &UcmWireRequest::PushBranch {
            branch: "fresh-p01".to_string(),
            head_digest_hex: brick_digest.to_hex(),
            blobs: vec![wire_bao_blob(&brick_wire)],
        },
    )
    .await;
    assert_eq!(st_brick_empty, UCM_RESP_STATUS_ERR);
    assert!(
        body_brick_empty.contains(E_UCM_GENERATION_REGRESSION),
        "empty-branch push u64::MAX-1 expected {E_UCM_GENERATION_REGRESSION}, got: {body_brick_empty}"
    );

    // 2. Push single-hop jump `current + 2_000_000` (> MAX_UCM_GENERATION_JUMP_PER_HOP) -> MUST reject.
    let mut jump_snap = NamespaceSnapshot::empty();
    jump_snap.generation = 2 + MAX_UCM_GENERATION_JUMP_PER_HOP + 1_000_000;
    jump_snap.parent_snapshot = Some(seeded.gen2_head.clone());
    let jump_wire = jump_snap.encode_wire().expect("encode huge-jump snap");
    let jump_digest = Blake3Hex32::of_bytes(&jump_wire);
    let (st_jump, body_jump) = send_raw_ucm_push_frame(
        addr_srv,
        &UcmWireRequest::PushBranch {
            branch: "main".to_string(),
            head_digest_hex: jump_digest.to_hex(),
            blobs: vec![wire_bao_blob(&jump_wire)],
        },
    )
    .await;
    assert_eq!(st_jump, UCM_RESP_STATUS_ERR);
    assert!(
        body_jump.contains(E_UCM_GENERATION_REGRESSION),
        "push huge-jump expected {E_UCM_GENERATION_REGRESSION}, got: {body_jump}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_srv.path(), &branch_name("main")).expect("head unchanged"),
        Some(seeded.gen2_head.clone())
    );
    acc_srv.abort();
    srv.close().await;

    // 3. Pull `u64::MAX - 1` into both empty and seeded local stores -> MUST reject.
    let dir_remote_brick = TempDirGuard::create("adv-p01-pull-brick-src");
    let seeded_rb = seed_two_term_branch(dir_remote_brick.path(), "main");
    let mut store_rb =
        LocalOfflineStore::open(dir_remote_brick.path().to_path_buf()).expect("open rb");
    let mut rb_snap = NamespaceSnapshot::empty();
    rb_snap.generation = u64::MAX - 1;
    rb_snap.parent_snapshot = Some(seeded_rb.gen2_head.clone());
    let rb_head = put_snapshot(&mut store_rb, &rb_snap).expect("put rb snap");
    write_ucm_branch_head_cas(
        dir_remote_brick.path(),
        &branch_name("main"),
        Some(&seeded_rb.gen2_head),
        &rb_head,
    )
    .expect("set rb head");

    let srv_rb = IrohUcmSyncServer::bind_loopback(dir_remote_brick.path().to_path_buf())
        .await
        .expect("bind rb");
    let addr_rb = srv_rb.endpoint_addr();
    let acc_rb = srv_rb.spawn_accept_loop();

    let dir_pull_empty = TempDirGuard::create("adv-p01-pull-empty");
    let err_pull_brick_empty = ucm_pull_over_quic_bao(dir_pull_empty.path(), addr_rb.clone(), "main")
        .await
        .expect_err("pull u64::MAX-1 into empty store MUST fail");
    assert!(
        err_pull_brick_empty.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_pull_brick_empty}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_pull_empty.path(), &branch_name("main")).expect("empty head"),
        None
    );

    let dir_pull_seeded = TempDirGuard::create("adv-p01-pull-seeded");
    let seeded_local = seed_two_term_branch(dir_pull_seeded.path(), "main");
    let err_pull_brick_seeded = ucm_pull_over_quic_bao(dir_pull_seeded.path(), addr_rb, "main")
        .await
        .expect_err("pull u64::MAX-1 into seeded store MUST fail");
    assert!(
        err_pull_brick_seeded.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_pull_brick_seeded}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_pull_seeded.path(), &branch_name("main")).expect("seeded head"),
        Some(seeded_local.gen2_head.clone())
    );
    acc_rb.abort();
    srv_rb.close().await;

    // 4. Pull single-hop jump `current + 2_000_000` into seeded local store -> MUST reject.
    let dir_remote_jump = TempDirGuard::create("adv-p01-pull-jump-src");
    let seeded_rj = seed_two_term_branch(dir_remote_jump.path(), "main");
    assert_eq!(seeded_rj.gen2_head, seeded_local.gen2_head);
    let mut store_rj =
        LocalOfflineStore::open(dir_remote_jump.path().to_path_buf()).expect("open rj");
    let mut rj_snap = NamespaceSnapshot::empty();
    rj_snap.generation = 2 + 2_000_000;
    rj_snap.parent_snapshot = Some(seeded_rj.gen2_head.clone());
    let rj_head = put_snapshot(&mut store_rj, &rj_snap).expect("put rj snap");
    write_ucm_branch_head_cas(
        dir_remote_jump.path(),
        &branch_name("main"),
        Some(&seeded_rj.gen2_head),
        &rj_head,
    )
    .expect("set rj head");

    let srv_rj = IrohUcmSyncServer::bind_loopback(dir_remote_jump.path().to_path_buf())
        .await
        .expect("bind rj");
    let addr_rj = srv_rj.endpoint_addr();
    let acc_rj = srv_rj.spawn_accept_loop();

    let err_pull_jump = ucm_pull_over_quic_bao(dir_pull_seeded.path(), addr_rj, "main")
        .await
        .expect_err("pull single-hop +2_000_000 jump MUST fail");
    assert!(
        err_pull_jump.contains(E_UCM_GENERATION_REGRESSION),
        "expected {E_UCM_GENERATION_REGRESSION}, got: {err_pull_jump}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_pull_seeded.path(), &branch_name("main")).expect("head intact"),
        Some(seeded_local.gen2_head)
    );
    acc_rj.abort();
    srv_rj.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn live_quic_bao_ucm_allow_authorized_peers_accepts_keyed_client_and_rejects_unauth() {
    let dir_src = TempDirGuard::create("auth-peers-src");
    let dir_dst = TempDirGuard::create("auth-peers-dst");
    let seeded = seed_two_term_branch(dir_src.path(), "main");

    let authorized_key = SecretKey::from_bytes(&[0x42u8; 32]);
    let unauthorized_key = SecretKey::from_bytes(&[0x99u8; 32]);
    let mut allowed_peers = BTreeSet::new();
    let _ = allowed_peers.insert(authorized_key.public());

    let srv = IrohUcmSyncServer::bind_loopback_with_policy(
        dir_dst.path().to_path_buf(),
        UcmPushPolicy::AllowAuthorizedPeers(allowed_peers),
    )
    .await
    .expect("bind allowlisted UCM server");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    // Unauthorized explicit key MUST be rejected fail-closed with E_UCM_PUSH_UNAUTHORIZED.
    let err_unauth = ucm_push_over_quic_bao_with_key(
        dir_src.path(),
        addr.clone(),
        "main",
        Some(unauthorized_key),
    )
    .await
    .expect_err("unauthorized key MUST be rejected");
    assert!(
        err_unauth.contains(E_UCM_PUSH_UNAUTHORIZED),
        "expected {E_UCM_PUSH_UNAUTHORIZED}, got: {err_unauth}"
    );
    assert_eq!(
        read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("head still empty"),
        None
    );

    // Ephemeral default key MUST also be rejected fail-closed.
    let err_ephemeral = ucm_push_over_quic_bao(dir_src.path(), addr.clone(), "main")
        .await
        .expect_err("ephemeral key MUST be rejected under AllowAuthorizedPeers");
    assert!(
        err_ephemeral.contains(E_UCM_PUSH_UNAUTHORIZED),
        "expected {E_UCM_PUSH_UNAUTHORIZED}, got: {err_ephemeral}"
    );

    // Authorized key MUST succeed end-to-end!
    let rep = ucm_push_over_quic_bao_with_key(dir_src.path(), addr, "main", Some(authorized_key))
        .await
        .expect("authorized key MUST succeed under AllowAuthorizedPeers");
    assert_eq!(rep.new_head, seeded.gen2_head);
    assert_eq!(rep.new_generation, 2);
    assert_eq!(rep.blobs_transferred, 4);
    assert!(rep.bao_verified);
    assert!(!rep.execution_admitted);
    assert_eq!(
        read_ucm_branch_head(dir_dst.path(), &branch_name("main")).expect("head updated"),
        Some(seeded.gen2_head)
    );

    acc.abort();
    srv.close().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn adversarial_rejects_ambiguous_hash_with_divergent_signature_digest() {
    let dir_src = TempDirGuard::create("adv-sig-ambig-src");
    let dir_dst = TempDirGuard::create("adv-sig-ambig-dst");
    let mut store = LocalOfflineStore::open(dir_src.path().to_path_buf()).expect("open src");

    let (leaf_blob, leaf_root, leaf_wire) = lower_nssa_to_nfd1(NSSA_LEAF);
    store
        .put_blob_verified(&leaf_blob, &leaf_wire)
        .expect("put leaf");

    let snap0 = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut store, &snap0).expect("put snap0");
    let snap1 = add_term(
        &snap0,
        &UcmPath::parse("math.sig_a").expect("path"),
        TermBinding {
            dag_blob: leaf_blob.clone(),
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:i64,i64->i64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "sig A".to_string(),
        },
    )
    .expect("add sig_a");
    let _ = put_snapshot(&mut store, &snap1).expect("put snap1");
    let snap2 = add_term(
        &snap1,
        &UcmPath::parse("math.sig_b").expect("path"),
        TermBinding {
            dag_blob: leaf_blob,
            dag_root: leaf_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:u64,u64->u64"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "sig B".to_string(),
        },
    )
    .expect("add sig_b");
    let head2 = put_snapshot(&mut store, &snap2).expect("put snap2");
    write_ucm_branch_head_cas(dir_src.path(), &branch_name("main"), None, &head2)
        .expect("write head2");

    let srv = IrohUcmSyncServer::bind_loopback(dir_src.path().to_path_buf())
        .await
        .expect("bind src");
    let addr = srv.endpoint_addr();
    let acc = srv.spawn_accept_loop();

    let hash_sel = format!("#{}", &leaf_root.to_hex()[..12]);
    let err = ucm_remote_exec_over_quic_bao(
        dir_dst.path(),
        addr,
        "main",
        &hash_sel,
        RemoteExecMode::DryRun,
    )
    .await
    .expect_err("ambiguous #hash with divergent signature_digest MUST fail closed");
    assert!(
        err.contains(E_UCM_AMBIGUOUS_HASH),
        "expected {E_UCM_AMBIGUOUS_HASH}, got: {err}"
    );

    acc.abort();
    srv.close().await;
}
