#![forbid(unsafe_code)]
//! Live 3-Node Adversarial Iroh 1.5.0 QUIC Chaos & `watch-sync` Resilience Suite.
//!
//! Strictly outside Noble's TCB. Exercises real loopback `iroh::Endpoint` QUIC nodes,
//! `SubprocessNpkgVerifier` across an explicit OS process boundary, `AtomicFsSlotTable`,
//! and bounded `watch-sync` loops under four adversarial scenarios:
//! 1. Byzantine peer flood (`stack=8` forged/unreplayed/tampered/duplicate-key/oversized)
//!    concurrently with an honest verified upgrade (`stack=64` vs active `stack=128`).
//! 2. Monotonicity under concurrent downgrade attempts across 3 peers (`stack=128`, `stack=96`,
//!    `stack=256`, and equal-rank tie `stack=64` must never silently downgrade active `stack=64`).
//! 3. Crash-recovery & torn-slot resilience (orphan `.tmp.*` files and truncated `.slot.json`
//!    recovery + live QUIC healing without split-brain or data corruption).
//! 4. Multi-ABI isolation (two distinct `abi_id`s sharing one `AtomicFsSlotTable` directory
//!    under concurrent updates, Byzantine floods, and cross-ABI key confusion attacks).

use std::fs;
use std::io::Write as _;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use noble_iroh_store::core::{
    AbiId, AuthorId, Blake3Hex32, BundleHash, CandidateOutcome, ContractId, DiscoveryPort,
    DocIndexEntry, DocKey, ImplBundle, ImplBundleParams, IsaTarget, SlotTablePort, SpecId,
    SwapOutcome, SyncRejectionReason, WorldStoreSyncEngine, MAX_BUNDLE_BYTES,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::iroh_transport::{IrohPeerNode, IrohRemoteClient};
use noble_iroh_store::witness_adapter::{
    NpkgPubkeySource, NpkgWitnessConfig, SubprocessNpkgVerifier, NPKG_WITNESS_SCHEMA,
};

static CHAOS_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn make_chaos_temp_dir(label: &str) -> PathBuf {
    let seq = CHAOS_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-iroh-chaos-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create chaos temp dir");
    dir
}

fn register_chaos_case(
    catalog_path: &Path,
    tag: &str,
    mode: &str,
    bundle: &ImplBundle,
    proven_stack: u64,
) {
    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(catalog_path)
        .expect("open chaos catalog");
    writeln!(
        file,
        "{tag}|{mode}|{}|{}|{}|{}|{proven_stack}|{}",
        bundle.artifact_blake3().to_hex(),
        bundle.spec_id().to_hex(),
        bundle.contract_id().to_hex(),
        bundle.abi_id().to_hex(),
        bundle.claimed_step_bound(),
    )
    .expect("append chaos catalog");
}

/// Write a deterministic mock `noble-witness-check verify-npkg` executable modeling the strict
/// subprocess admission boundary (`VERIFIED`, `UNREPLAYED`, `TAMPERED_HASH`, `FORGED_REJECT`).
fn write_chaos_npkg_checker(dir: &Path, catalog_path: &Path) -> PathBuf {
    let script_path = dir.join("chaos-mock-noble-witness-check-npkg.sh");
    let hdr = Blake3Hex32::of_bytes(b"chaos-hdr").to_hex();
    let art = Blake3Hex32::of_bytes(b"chaos-art").to_hex();
    let so = Blake3Hex32::of_bytes(b"chaos-so").to_hex();
    let txt = Blake3Hex32::of_bytes(b"chaos-txt").to_hex();
    let script = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then exit 2; fi
NPKG=""
REQ=0
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG="$2"; shift 2 ;;
    --require-replayed) REQ=1; shift 1 ;;
    *) shift 1 ;;
  esac
done
if [ -z "$NPKG" ] || [ "$REQ" -ne 1 ]; then exit 2; fi
TAG="$(head -n 1 "$NPKG" | tr -cd 'A-Za-z0-9_:-')"
ROW="$(grep -E "^${{TAG}}\|" "{catalog}" | head -n 1 || true)"
if [ -z "$ROW" ]; then
  echo '{{"status":"rejected","admitted":false,"verified":false}}'
  exit 1
fi
IFS='|' read -r _TAG MODE B3 SPEC CONTRACT ABI STACK STEP <<< "$ROW"
case "$MODE" in
  UNREPLAYED)
    printf '{{"schema":"{schema}","status":"verified_static_unreplayed","admitted":true,"verified":true,"live_replayed":false,"independent_kernel_verified":false,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":2,"verified_symbol_count":2,"symbols":[],"symbol_receipts":null}}\n' "$B3" "$SPEC" "$CONTRACT" "$ABI"
    exit 0
    ;;
  TAMPERED_HASH)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff","header_blake3":"{hdr}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$SPEC" "$CONTRACT" "$ABI" "$STEP" "$STACK"
    exit 0
    ;;
  VERIFIED)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$SPEC" "$CONTRACT" "$ABI" "$STEP" "$STACK"
    exit 0
    ;;
  *)
    echo '{{"status":"rejected","admitted":false,"verified":false}}'
    exit 1
    ;;
esac
"#,
        catalog = catalog_path.display(),
        schema = NPKG_WITNESS_SCHEMA,
    );
    fs::write(&script_path, script).expect("write chaos witness checker");
    let mut perms = fs::metadata(&script_path).expect("metadata").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod +x");
    script_path
}

fn make_verifier(work_dir: &Path, checker_bin: PathBuf) -> SubprocessNpkgVerifier {
    SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: checker_bin,
        pubkey: NpkgPubkeySource::PubkeyHex("aa".repeat(56)),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: None,
        leanchecker_paranoid_bin: None,
        base_ndjson_path: None,
        base_closure_blake3: None,
        admission_policy_path: None,
        require_con_ron: false,
        timeout_ms: 10_000,
        staging_dir: work_dir.join("staging"),
    })
}

fn build_tagged_bundle(
    catalog_path: &Path,
    tag: &str,
    mode: &str,
    abi_id: &AbiId,
    step_bound: u64,
    stack_bytes: u64,
    payload_suffix: &[u8],
) -> ImplBundle {
    let mut artifact = format!("{tag}\n").into_bytes();
    artifact.extend_from_slice(payload_suffix);
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"chaos-spec")),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"chaos-contract")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: artifact,
        witness_payload: format!("{{\"mode\":\"{mode}\"}}"),
    })
    .expect("build chaos bundle");
    register_chaos_case(catalog_path, tag, mode, &bundle, stack_bytes);
    bundle
}

fn count_orphan_tmps(dir: &Path) -> usize {
    fs::read_dir(dir)
        .expect("read slot dir")
        .filter_map(Result::ok)
        .filter(|entry| entry.file_name().to_string_lossy().contains(".tmp."))
        .count()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn chaos_1_byzantine_peer_flood_and_honest_upgrade_over_three_node_quic() {
    let work_dir = make_chaos_temp_dir("byzantine-flood");
    let out_dir = work_dir.join("slots");
    let catalog_path = work_dir.join("catalog.txt");
    let checker_bin = write_chaos_npkg_checker(&work_dir, &catalog_path);
    let verifier = make_verifier(&work_dir, checker_bin);
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"chaos-abi-mlkem1024"));

    // Real 3-node Iroh QUIC topology: Peer A (Byzantine), Peer B (Honest), Consumer Node.
    let peer_byzantine = IrohPeerNode::bind_loopback().await.expect("bind byzantine peer");
    let peer_honest = IrohPeerNode::bind_loopback().await.expect("bind honest peer");
    let byz_task = peer_byzantine.spawn_accept_loop();
    let hon_task = peer_honest.spawn_accept_loop();

    // Wire Byzantine peer FIRST so consumer always encounters hostile flood before honest peer.
    let consumer = IrohRemoteClient::bind_loopback(vec![
        peer_byzantine.endpoint_addr(),
        peer_honest.endpoint_addr(),
    ])
    .await
    .expect("bind consumer client");
    assert_eq!(consumer.discovered_peers().len(), 2);

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create fs slot table");

    // Step 1: Honest peer publishes verified baseline v1 (stack=128).
    let v1 = build_tagged_bundle(
        &catalog_path,
        "C1_V1",
        "VERIFIED",
        &abi_id,
        100,
        128,
        b"\x55\x48\x89\xe5\x48\x31\xc0\x5d\xc3",
    );
    peer_honest
        .publish_bundle(AuthorId::parse("honest-v1").unwrap(), &v1)
        .expect("publish honest v1");

    let r_init = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("initial sync");
    assert_eq!(r_init.installed_or_swapped, 1);
    assert_eq!(r_init.rejected, 0);
    assert_eq!(
        slots.current_slot(&abi_id).expect("v1 active").proven_stack_bytes(),
        128
    );

    // Step 2: Byzantine Peer A floods 6 distinct hostile candidates all claiming stack=8!
    let byz_unreplayed = build_tagged_bundle(
        &catalog_path,
        "C1_BYZ_UNREP",
        "UNREPLAYED",
        &abi_id,
        1,
        8,
        b"\x90\x01\xc3",
    );
    peer_byzantine
        .publish_bundle(AuthorId::parse("byz-unreplayed").unwrap(), &byz_unreplayed)
        .expect("publish byz unreplayed");

    let byz_forged = build_tagged_bundle(
        &catalog_path,
        "C1_BYZ_FORGED",
        "FORGED_REJECT",
        &abi_id,
        1,
        8,
        b"\x90\x02\xc3",
    );
    peer_byzantine
        .publish_bundle(AuthorId::parse("byz-forged").unwrap(), &byz_forged)
        .expect("publish byz forged");

    let byz_tampered_hash = build_tagged_bundle(
        &catalog_path,
        "C1_BYZ_TAMPER",
        "TAMPERED_HASH",
        &abi_id,
        1,
        8,
        b"\x90\x03\xc3",
    );
    peer_byzantine
        .publish_bundle(AuthorId::parse("byz-tampered-hash").unwrap(), &byz_tampered_hash)
        .expect("publish byz tampered hash");

    // 1-bit flipped wire blob (fails BLAKE3 integrity check before witness verifier).
    let byz_bitflip_base = build_tagged_bundle(
        &catalog_path,
        "C1_BYZ_BITFLIP",
        "VERIFIED",
        &abi_id,
        1,
        8,
        b"\x90\x04\xc3",
    );
    let mut bitflip_wire = byz_bitflip_base.to_wire_bytes().expect("wire bytes");
    let bitflip_advertised_hash = BundleHash::of_bytes(&bitflip_wire);
    let mid = bitflip_wire.len() / 2;
    bitflip_wire[mid] ^= 0x01;
    peer_byzantine
        .publish_raw_entry(
            DocIndexEntry {
                key: byz_bitflip_base.doc_key(),
                author: AuthorId::parse("byz-bitflip").unwrap(),
                blob_hash: bitflip_advertised_hash,
                claimed_len: bitflip_wire.len() as u64,
            },
            bitflip_wire,
        )
        .expect("publish byz bitflip");

    // Duplicate JSON key wire blob (fails strict duplicate-key parser fail-closed).
    let dup_json_bytes = br#"{"bundle_blake3":"aa","bundle_blake3":"bb"}"#.to_vec();
    let dup_hash = BundleHash::of_bytes(&dup_json_bytes);
    peer_byzantine
        .publish_raw_entry(
            DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_id.clone(),
                    artifact_blake3: Blake3Hex32::of_bytes(b"dup-json-art"),
                },
                author: AuthorId::parse("byz-dup-json").unwrap(),
                blob_hash: dup_hash,
                claimed_len: dup_json_bytes.len() as u64,
            },
            dup_json_bytes,
        )
        .expect("publish byz dup json");

    // Oversized claimed_len bomb (> MAX_BUNDLE_BYTES).
    peer_byzantine
        .publish_raw_entry(
            DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_id.clone(),
                    artifact_blake3: Blake3Hex32::of_bytes(b"oversize-art"),
                },
                author: AuthorId::parse("byz-oversize").unwrap(),
                blob_hash: BundleHash::of_bytes(b"oversize"),
                claimed_len: (MAX_BUNDLE_BYTES as u64) + 4096,
            },
            b"oversize".to_vec(),
        )
        .expect("publish byz oversize");

    // Step 3: Honest Peer B publishes strictly better verified v2 (stack=64 < 128).
    let v2 = build_tagged_bundle(
        &catalog_path,
        "C1_V2",
        "VERIFIED",
        &abi_id,
        40,
        64,
        b"\x31\xc0\xc3",
    );
    peer_honest
        .publish_bundle(AuthorId::parse("honest-v2").unwrap(), &v2)
        .expect("publish honest v2");

    // First single sync pass to inspect exact per-candidate outcomes.
    let r_chaos = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("chaos sync_once");
    assert_eq!(r_chaos.rejected, 6, "all 6 Byzantine candidates MUST be rejected fail-closed");
    assert_eq!(r_chaos.installed_or_swapped, 1, "only honest v2 may hot-swap");
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::VerifierRejected { code, .. },
            ..
        } if author == "byz-unreplayed" && code == "E_UNREPLAYED_STATUS"
    )));
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::VerifierRejected { code, .. },
            ..
        } if author == "byz-forged" && code == "E_WITNESS_NONZERO_EXIT"
    )));
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::VerifierRejected { code, .. },
            ..
        } if author == "byz-tampered-hash" && code == "E_WITNESS_NPKG_HASH_MISMATCH"
    )));
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::BlobFetchFailed(msg),
            ..
        } if author == "byz-bitflip" && msg.contains("BLAKE3 mismatch")
    )));
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::BundleValidationFailed(_),
            ..
        } if author == "byz-dup-json"
    )));
    assert!(r_chaos.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::ClaimedSizeExceedsCap { .. },
            ..
        } if author == "byz-oversize"
    )));

    // Run bounded watch-sync loop under sustained Byzantine flood: must remain stable on v2!
    let ws = run_watch_sync_bounded(
        &mut engine,
        &consumer,
        &consumer,
        &verifier,
        &mut slots,
        2,
        Duration::from_millis(5),
    )
    .expect("bounded watch-sync under flood");
    assert_eq!(ws.cycles_completed, 2);
    assert_eq!(ws.total_installed_or_swapped, 0, "already at v2; no further swap");
    assert_eq!(ws.total_rejected, 12, "6 Byzantine candidates rejected on each watch-sync cycle");

    let active = slots.current_slot(&abi_id).expect("v2 active");
    assert_eq!(active.artifact_blake3(), v2.artifact_blake3());
    assert_eq!(active.proven_step_bound_at_min(), 40);
    assert_eq!(active.proven_stack_bytes(), 64);
    assert_eq!(fs::read(slots.artifact_path(&abi_id)).expect("read v2 art"), v2.artifact_bytes());
    let receipt: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(slots.receipt_path(&abi_id)).expect("read receipt"))
            .expect("parse receipt");
    assert_eq!(receipt["artifact_blake3"], v2.artifact_blake3().to_hex());
    assert_eq!(receipt["step_bound"], 40);
    assert_eq!(receipt["stack_bytes"], 64);
    assert_eq!(count_orphan_tmps(&out_dir), 0);

    consumer.close().await;
    byz_task.abort();
    hon_task.abort();
    peer_byzantine.close().await;
    peer_honest.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn chaos_2_monotonicity_under_concurrent_downgrade_over_three_node_quic() {
    let work_dir = make_chaos_temp_dir("monotonic-downgrade");
    let out_dir = work_dir.join("slots");
    let catalog_path = work_dir.join("catalog.txt");
    let checker_bin = write_chaos_npkg_checker(&work_dir, &catalog_path);
    let verifier = make_verifier(&work_dir, checker_bin);
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"chaos-abi-mldsa87"));

    let peer_a = IrohPeerNode::bind_loopback().await.expect("bind peer a");
    let peer_b = IrohPeerNode::bind_loopback().await.expect("bind peer b");
    let peer_c = IrohPeerNode::bind_loopback().await.expect("bind peer c");
    let task_a = peer_a.spawn_accept_loop();
    let task_b = peer_b.spawn_accept_loop();
    let task_c = peer_c.spawn_accept_loop();

    let consumer = IrohRemoteClient::bind_loopback(vec![
        peer_a.endpoint_addr(),
        peer_b.endpoint_addr(),
        peer_c.endpoint_addr(),
    ])
    .await
    .expect("bind consumer");

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create fs slot table");

    // Upgrade to verified v_best (stack=64).
    let v_best = build_tagged_bundle(
        &catalog_path,
        "C2_BEST",
        "VERIFIED",
        &abi_id,
        40,
        64,
        b"\x31\xc0\xc3",
    );
    peer_a
        .publish_bundle(AuthorId::parse("honest-best").unwrap(), &v_best)
        .expect("publish v_best");

    let r1 = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("install v_best");
    assert_eq!(r1.installed_or_swapped, 1);
    let receipt_before = fs::read(slots.receipt_path(&abi_id)).expect("snapshot v_best receipt");

    // Concurrent downgrade pressure across peers:
    // - Peer B advertises verified strictly worse candidate (stack=128) and equal-rank tie (stack=64)
    // - Peer C advertises verified strictly worse candidates (stack=96 and stack=256)
    let v_worse_128 = build_tagged_bundle(
        &catalog_path,
        "C2_WORSE_128",
        "VERIFIED",
        &abi_id,
        80,
        128,
        b"\x90\x90\x31\xc0\xc3",
    );
    let v_tie_64 = build_tagged_bundle(
        &catalog_path,
        "C2_TIE_64",
        "VERIFIED",
        &abi_id,
        40,
        64,
        b"\x33\xc0\xc3",
    );
    let v_worse_96 = build_tagged_bundle(
        &catalog_path,
        "C2_WORSE_96",
        "VERIFIED",
        &abi_id,
        60,
        96,
        b"\x90\x31\xc0\xc3",
    );
    let v_worse_256 = build_tagged_bundle(
        &catalog_path,
        "C2_WORSE_256",
        "VERIFIED",
        &abi_id,
        40,
        256,
        b"\x48\x31\xc0\xc3",
    );

    peer_b
        .publish_bundle(AuthorId::parse("peer-b-downgrade-128").unwrap(), &v_worse_128)
        .expect("publish worse 128");
    peer_b
        .publish_bundle(AuthorId::parse("peer-b-tie-64").unwrap(), &v_tie_64)
        .expect("publish tie 64");
    peer_c
        .publish_bundle(AuthorId::parse("peer-c-downgrade-96").unwrap(), &v_worse_96)
        .expect("publish worse 96");
    peer_c
        .publish_bundle(AuthorId::parse("peer-c-worse-256").unwrap(), &v_worse_256)
        .expect("publish worse 256");

    let r2 = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("sync under downgrade pressure");
    assert_eq!(r2.installed_or_swapped, 0, "strict monotonicity MUST prevent any downgrade or tie swap");
    assert_eq!(r2.rejected, 0);
    assert_eq!(r2.retained_current, 5, "all 5 verified non-improving entries must retain current");
    assert!(r2.outcomes.iter().all(|o| matches!(
        o,
        CandidateOutcome::Admitted(SwapOutcome::RetainedCurrent { current_artifact, .. })
            if current_artifact == v_best.artifact_blake3()
    )));

    let ws = run_watch_sync_bounded(
        &mut engine,
        &consumer,
        &consumer,
        &verifier,
        &mut slots,
        2,
        Duration::from_millis(5),
    )
    .expect("bounded watch-sync monotonicity");
    assert_eq!(ws.total_installed_or_swapped, 0);
    assert_eq!(ws.total_retained_current, 10);

    // Active slot in memory and on disk MUST remain strictly v_best (stack=64).
    let active = slots.current_slot(&abi_id).expect("v_best still active");
    assert_eq!(active.artifact_blake3(), v_best.artifact_blake3());
    assert_eq!(active.proven_step_bound_at_min(), 40);
    assert_eq!(active.proven_stack_bytes(), 64);
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read v_best art"),
        v_best.artifact_bytes()
    );
    assert_eq!(
        fs::read(slots.receipt_path(&abi_id)).expect("read v_best receipt"),
        receipt_before,
        "non-improving candidates must never rewrite committed .slot.json"
    );

    consumer.close().await;
    task_a.abort();
    task_b.abort();
    task_c.abort();
    peer_a.close().await;
    peer_b.close().await;
    peer_c.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn chaos_3_crash_recovery_and_torn_slot_resilience_over_three_node_quic() {
    let work_dir = make_chaos_temp_dir("crash-recovery");
    let out_dir = work_dir.join("slots");
    let catalog_path = work_dir.join("catalog.txt");
    let checker_bin = write_chaos_npkg_checker(&work_dir, &catalog_path);
    let verifier = make_verifier(&work_dir, checker_bin);
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"chaos-abi-chacha20"));

    let peer_byz = IrohPeerNode::bind_loopback().await.expect("bind byz peer");
    let peer_hon = IrohPeerNode::bind_loopback().await.expect("bind honest peer");
    let byz_task = peer_byz.spawn_accept_loop();
    let hon_task = peer_hon.spawn_accept_loop();

    let consumer = IrohRemoteClient::bind_loopback(vec![
        peer_byz.endpoint_addr(),
        peer_hon.endpoint_addr(),
    ])
    .await
    .expect("bind consumer");

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());

    // Step 1: Install verified v1 (stack=128) cleanly to disk.
    let v1 = build_tagged_bundle(
        &catalog_path,
        "C3_V1",
        "VERIFIED",
        &abi_id,
        100,
        128,
        b"\x55\x48\x89\xe5\x5d\xc3",
    );
    peer_hon
        .publish_bundle(AuthorId::parse("honest-v1").unwrap(), &v1)
        .expect("publish v1");

    {
        let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        let r = engine
            .sync_once(&consumer, &consumer, &verifier, &mut slots)
            .expect("install v1");
        assert_eq!(r.installed_or_swapped, 1);
    }

    let abi_hex = abi_id.to_hex();
    let v1_art_path = out_dir.join(format!("{abi_hex}.{}.artifact.bin", v1.artifact_blake3().to_hex()));
    let receipt_path = out_dir.join(format!("{abi_hex}.slot.json"));

    // Phase A: Simulate interrupted atomic swap crash leaving orphan `.tmp.*` files
    // alongside the intact last-committed v1 `.slot.json` + v1 artifact.
    let orphan_slot_tmp = out_dir.join(format!(".{abi_hex}.slot.json.tmp.99999.1"));
    let orphan_art_tmp = out_dir.join(format!(
        ".{abi_hex}.{}.artifact.bin.tmp.99999.2",
        Blake3Hex32::of_bytes(b"interrupted-v2").to_hex()
    ));
    fs::write(&orphan_slot_tmp, b"{\"schema\":\"noble-iroh-slot-receipt/v1\",\"status\":")
        .expect("plant orphan slot tmp");
    fs::write(&orphan_art_tmp, b"\xde\xad").expect("plant orphan art tmp");

    let restarted_a = AtomicFsSlotTable::new(out_dir.clone()).expect("reopen after crash A");
    let rec_a = restarted_a.recover_slot_dir().expect("recover phase A");
    assert_eq!(rec_a.orphan_tmps_removed, 2);
    assert!(rec_a.torn_slot_files.is_empty());
    assert_eq!(rec_a.valid_committed_slots.len(), 1);
    assert_eq!(rec_a.valid_committed_slots[0].abi_id, abi_id);
    assert_eq!(rec_a.valid_committed_slots[0].artifact_blake3, *v1.artifact_blake3());
    assert_eq!(rec_a.valid_committed_slots[0].step_bound, 100);
    assert_eq!(rec_a.valid_committed_slots[0].stack_bytes, 128);
    assert_eq!(fs::read(&v1_art_path).expect("v1 artifact intact"), v1.artifact_bytes());
    assert_eq!(count_orphan_tmps(&out_dir), 0);

    // Phase B: Simulate directly torn/truncated `.slot.json` file + another orphan `.tmp.*`.
    fs::write(&receipt_path, b"{\"schema\":\"noble-iroh-slot-receipt/v1\",\"artifact_blake3\":\"")
        .expect("corrupt slot json");
    let orphan_tmp_b = out_dir.join(format!(".{abi_hex}.slot.json.tmp.99999.3"));
    fs::write(&orphan_tmp_b, b"partial-write").expect("plant orphan tmp B");

    let mut restarted_b = AtomicFsSlotTable::new(out_dir.clone()).expect("reopen after crash B");
    let rec_b = restarted_b.recover_slot_dir().expect("recover phase B");
    assert_eq!(rec_b.orphan_tmps_removed, 1);
    assert!(rec_b.valid_committed_slots.is_empty(), "torn slot MUST fail closed");
    assert_eq!(rec_b.torn_slot_files, vec![receipt_path.clone()]);
    assert_eq!(
        fs::read(&v1_art_path).expect("v1 content-addressed artifact intact"),
        v1.artifact_bytes()
    );

    // Phase C: Heal cleanly from live QUIC peers (Byzantine peer tries stack=8 hijack during recovery;
    // Honest peer serves verified v2 stack=64). Consumer MUST reject Byzantine and commit v2 cleanly!
    let byz_hijack = build_tagged_bundle(
        &catalog_path,
        "C3_BYZ_HIJACK",
        "UNREPLAYED",
        &abi_id,
        1,
        8,
        b"\xcc\xcc\xc3",
    );
    peer_byz
        .publish_bundle(AuthorId::parse("byz-recovery-hijack").unwrap(), &byz_hijack)
        .expect("publish byz recovery hijack");
    let v2 = build_tagged_bundle(
        &catalog_path,
        "C3_V2",
        "VERIFIED",
        &abi_id,
        40,
        64,
        b"\x31\xc0\xc3",
    );
    peer_hon
        .publish_bundle(AuthorId::parse("honest-v2").unwrap(), &v2)
        .expect("publish honest v2");

    let ws = run_watch_sync_bounded(
        &mut engine,
        &consumer,
        &consumer,
        &verifier,
        &mut restarted_b,
        2,
        Duration::from_millis(5),
    )
    .expect("post-crash watch-sync healing");
    assert!(ws.total_installed_or_swapped >= 1);
    assert_eq!(ws.total_rejected, 2, "Byzantine hijack rejected on both recovery cycles");

    let rec_after = restarted_b.recover_slot_dir().expect("verify healed dir");
    assert_eq!(rec_after.orphan_tmps_removed, 0);
    assert!(rec_after.torn_slot_files.is_empty(), "torn .slot.json must be atomically healed");
    assert_eq!(rec_after.valid_committed_slots.len(), 1);
    assert_eq!(rec_after.valid_committed_slots[0].artifact_blake3, *v2.artifact_blake3());
    assert_eq!(rec_after.valid_committed_slots[0].stack_bytes, 64);
    assert_eq!(
        fs::read(restarted_b.artifact_path(&abi_id)).expect("read v2"),
        v2.artifact_bytes()
    );
    assert_eq!(
        restarted_b.current_slot(&abi_id).expect("in-memory v2").artifact_blake3(),
        v2.artifact_blake3()
    );
    assert_eq!(count_orphan_tmps(&out_dir), 0);

    consumer.close().await;
    byz_task.abort();
    hon_task.abort();
    peer_byz.close().await;
    peer_hon.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn chaos_4_multi_abi_isolation_over_three_node_quic() {
    let work_dir = make_chaos_temp_dir("multi-abi-isolation");
    let out_dir = work_dir.join("slots");
    let catalog_path = work_dir.join("catalog.txt");
    let checker_bin = write_chaos_npkg_checker(&work_dir, &catalog_path);
    let verifier = make_verifier(&work_dir, checker_bin);

    let abi_1 = AbiId::from_digest(Blake3Hex32::of_bytes(b"chaos-abi-1-sha3"));
    let abi_2 = AbiId::from_digest(Blake3Hex32::of_bytes(b"chaos-abi-2-poly1305"));

    let peer_byz = IrohPeerNode::bind_loopback().await.expect("bind byz peer");
    let peer_hon = IrohPeerNode::bind_loopback().await.expect("bind honest peer");
    let byz_task = peer_byz.spawn_accept_loop();
    let hon_task = peer_hon.spawn_accept_loop();

    let consumer = IrohRemoteClient::bind_loopback(vec![
        peer_byz.endpoint_addr(),
        peer_hon.endpoint_addr(),
    ])
    .await
    .expect("bind consumer");

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_1.clone());
    engine.subscribe(abi_2.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create shared slot table");

    // Step 1: Install verified v1 (stack=128) for both abi_1 and abi_2 in the same dir.
    let abi1_v1 = build_tagged_bundle(
        &catalog_path,
        "C4_ABI1_V1",
        "VERIFIED",
        &abi_1,
        100,
        128,
        b"\x48\xc7\xc0\x01\x00\x00\x00\xc3",
    );
    let abi2_v1 = build_tagged_bundle(
        &catalog_path,
        "C4_ABI2_V1",
        "VERIFIED",
        &abi_2,
        100,
        128,
        b"\x48\xc7\xc0\x02\x00\x00\x00\xc3",
    );
    peer_hon
        .publish_bundle(AuthorId::parse("hon-abi1-v1").unwrap(), &abi1_v1)
        .expect("publish abi1_v1");
    peer_hon
        .publish_bundle(AuthorId::parse("hon-abi2-v1").unwrap(), &abi2_v1)
        .expect("publish abi2_v1");

    let r1 = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("initial multi-abi sync");
    assert_eq!(r1.installed_or_swapped, 2);
    assert_eq!(r1.rejected, 0);

    // Snapshot abi_1's exact on-disk artifact & receipt bytes.
    let abi1_art_path = slots.artifact_path(&abi_1);
    let abi1_receipt_path = slots.receipt_path(&abi_1);
    let abi1_art_snapshot = fs::read(&abi1_art_path).expect("snapshot abi_1 artifact");
    let abi1_receipt_snapshot = fs::read(&abi1_receipt_path).expect("snapshot abi_1 receipt");
    assert_eq!(abi1_art_snapshot, abi1_v1.artifact_bytes());

    // Step 2: Attack abi_2 with Byzantine candidates + cross-ABI key confusion (publishing
    // a bundle built for abi_1 under DocKey::Impl { abi_id: abi_2, ... }), while Honest peer
    // publishes verified upgrade abi2_v2 (stack=32).
    let byz_abi2_unreplayed = build_tagged_bundle(
        &catalog_path,
        "C4_BYZ_UNREP",
        "UNREPLAYED",
        &abi_2,
        1,
        8,
        b"\xeb\xfe",
    );
    peer_byz
        .publish_bundle(AuthorId::parse("byz-abi2-unreplayed").unwrap(), &byz_abi2_unreplayed)
        .expect("publish byz abi2 unreplayed");

    let cross_abi_bundle = build_tagged_bundle(
        &catalog_path,
        "C4_CROSS_ABI",
        "VERIFIED",
        &abi_1,
        1,
        8,
        b"\x90\x90\xc3",
    );
    let cross_abi_wire = cross_abi_bundle.to_wire_bytes().expect("cross abi wire");
    peer_byz
        .publish_raw_entry(
            DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_2.clone(),
                    artifact_blake3: cross_abi_bundle.artifact_blake3().clone(),
                },
                author: AuthorId::parse("byz-cross-abi").unwrap(),
                blob_hash: BundleHash::of_bytes(&cross_abi_wire),
                claimed_len: cross_abi_wire.len() as u64,
            },
            cross_abi_wire,
        )
        .expect("publish cross-abi confusion entry");

    let abi2_v2 = build_tagged_bundle(
        &catalog_path,
        "C4_ABI2_V2",
        "VERIFIED",
        &abi_2,
        25,
        32,
        b"\x31\xc0\x40\xc3",
    );
    peer_hon
        .publish_bundle(AuthorId::parse("hon-abi2-v2").unwrap(), &abi2_v2)
        .expect("publish abi2_v2");

    let r2 = engine
        .sync_once(&consumer, &consumer, &verifier, &mut slots)
        .expect("sync abi_2 update & isolation");
    assert_eq!(r2.installed_or_swapped, 1, "only abi_2 should hot-swap to v2");
    assert_eq!(r2.rejected, 2, "both Byzantine abi_2 and cross-ABI confusion entries rejected");
    assert!(r2.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            author,
            reason: SyncRejectionReason::BundleAbiMismatch,
            ..
        } if author == "byz-cross-abi"
    )));

    // Verify abi_2 upgraded cleanly to v2 (stack=32).
    let active_2 = slots.current_slot(&abi_2).expect("abi_2 active");
    assert_eq!(active_2.artifact_blake3(), abi2_v2.artifact_blake3());
    assert_eq!(active_2.proven_stack_bytes(), 32);
    assert_eq!(
        fs::read(slots.artifact_path(&abi_2)).expect("read abi_2 v2"),
        abi2_v2.artifact_bytes()
    );

    // Verify abi_1 was NOT perturbed in memory OR on disk.
    let active_1 = slots.current_slot(&abi_1).expect("abi_1 still active");
    assert_eq!(active_1.artifact_blake3(), abi1_v1.artifact_blake3());
    assert_eq!(active_1.proven_stack_bytes(), 128);
    assert_eq!(fs::read(&abi1_art_path).expect("read abi_1 art"), abi1_art_snapshot);
    assert_eq!(
        fs::read(&abi1_receipt_path).expect("read abi_1 receipt"),
        abi1_receipt_snapshot
    );

    // Verify slot directory recovery reports both ABIs cleanly with zero torn/orphan files.
    let rec = slots.recover_slot_dir().expect("recover multi-abi dir");
    assert_eq!(rec.orphan_tmps_removed, 0);
    assert!(rec.torn_slot_files.is_empty());
    assert_eq!(rec.valid_committed_slots.len(), 2);
    assert_eq!(count_orphan_tmps(&out_dir), 0);

    consumer.close().await;
    byz_task.abort();
    hon_task.abort();
    peer_byz.close().await;
    peer_hon.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}
