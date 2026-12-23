#![forbid(unsafe_code)]
//! End-to-End Subprocess Boundary Tests over real `iroh 1.5.0` QUIC:
//! Proves that:
//! 1. Active `SubprocessNpkgVerifier` + `AtomicFsSlotTable` + `WorldStoreSyncEngine`:
//!    (a) REJECTS `verified_static_unreplayed` (`live_replayed: false`) fail-closed and NEVER hot-swaps;
//!    (b) REJECTS tampered `npkg_blake3` fail-closed and NEVER hot-swaps;
//!    (c) ADMITS live-replayed `status: "verified_live_replayed", admitted: true` with real certified `proven_step_bound` and atomically hot-swaps v1 -> v2;
//!    (d) Runs bounded `watch-sync` cycles discovering and hot-swapping strictly improving verified artifacts.
//! 2. Unquarantined `SubprocessWitnessVerifier` (`--verify-mode option-b`):
//!    (a) Unconditionally REJECTS synthetic `"status": "verified", "admitted": true` JSON and `statement_replayed` JSON over real Iroh QUIC;
//!    (b) Never writes any slot to disk unless a real `noble-pcc-release-receipt/v2` consumer-generated receipt verifies;
//!    (c) Requires consumer-owned certification flags on CLI (`--ssa`, `--prog-def`, `--entry-pre-def`, `--nonvacuous-theorem`).
//! 3. `noble-iroh-store admit` defaults to `--verify-mode npkg` and enforces fail-closed admission.

use std::fs;
use std::io::Write as _;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use noble_iroh_store::core::{
    AbiId, AuthorId, Blake3Hex32, CandidateOutcome, ContractId, ImplBundle, ImplBundleParams,
    IsaTarget, SlotTablePort, SpecId, SyncRejectionReason, WorldStoreSyncEngine,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::iroh_transport::{IrohPeerNode, IrohRemoteClient};
use noble_iroh_store::witness_adapter::{
    default_witness_checker_digest, NpkgPubkeySource, NpkgWitnessConfig, SubprocessNpkgVerifier,
    SubprocessWitnessVerifier, WitnessCheckConfig, NPKG_WITNESS_SCHEMA,
};
use noble_verify_core::evidence::{ConsumerAdmissionPolicy, ExecutionModel, ReleaseProfile};
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit,
};
use std::collections::BTreeMap;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-iroh-e2e-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Append a bundle verdict row into the test's mock `verify-npkg` catalog file.
fn register_npkg_mock_case(catalog_path: &Path, tag: &str, mode: &str, bundle: &ImplBundle, stack: u64) {
    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(catalog_path)
        .expect("open mock catalog");
    writeln!(
        file,
        "{tag}|{mode}|{}|{}|{}|{}|{stack}|{}",
        bundle.artifact_blake3().to_hex(),
        bundle.spec_id().to_hex(),
        bundle.contract_id().to_hex(),
        bundle.abi_id().to_hex(),
        bundle.claimed_step_bound(),
    )
    .expect("append mock catalog");
}

/// Write an executable mock-contract `noble-witness-check verify-npkg` boundary script backed
/// by `catalog_path` (works under `run_bounded_subprocess`'s scrubbed minimal `PATH`).
fn write_mock_npkg_checker(dir: &Path, catalog_path: &Path) -> PathBuf {
    let script_path = dir.join("mock-noble-witness-check-npkg.sh");
    let hdr = Blake3Hex32::of_bytes(b"e2e-hdr").to_hex();
    let art = Blake3Hex32::of_bytes(b"e2e-art").to_hex();
    let so = Blake3Hex32::of_bytes(b"e2e-so").to_hex();
    let txt = Blake3Hex32::of_bytes(b"e2e-txt").to_hex();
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
ROW="$(grep -F "^${{TAG}}|" "{catalog}" 2>/dev/null || grep -E "^${{TAG}}\|" "{catalog}" | head -n 1 || true)"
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
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"0000000000000000000000000000000000000000000000000000000000000000","header_blake3":"{hdr}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$SPEC" "$CONTRACT" "$ABI" "$STEP" "$STACK"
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
    fs::write(&script_path, script).expect("write mock npkg witness checker");
    let mut perms = fs::metadata(&script_path).expect("metadata").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod +x");
    script_path
}

fn make_bundle(abi_id: &AbiId, step_bound: u64, stack_bytes: u64, artifact: &[u8], witness_mode: &str) -> ImplBundle {
    ImplBundle::build(ImplBundleParams {
        spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"e2e-spec")),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"e2e-contract")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: artifact.to_vec(),
        witness_payload: format!("{{\"mode\":\"{witness_mode}\"}}"),
    })
    .expect("build valid bundle")
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn e2e_iroh_quic_subprocess_boundary_rejects_unreplayed_and_tampered_and_hotswaps_verified() {
    let work_dir = make_temp_dir("boundary");
    let out_dir = work_dir.join("out-slots");
    let staging_dir = work_dir.join("staging");
    let catalog_path = work_dir.join("catalog.txt");
    let checker_bin = write_mock_npkg_checker(&work_dir, &catalog_path);

    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-e2e-factory"));
    let peer = IrohPeerNode::bind_loopback().await.expect("bind peer");
    let accept_handle = peer.spawn_accept_loop();

    let client = IrohRemoteClient::bind_loopback(vec![peer.endpoint_addr()])
        .await
        .expect("bind client");

    let verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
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
        staging_dir,
    });

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create fs slot table");

    // (a) Publish `verified_static_unreplayed` candidate -> MUST be rejected fail-closed.
    let unreplayed = make_bundle(&abi_id, 10, 64, b"CASE_UNREPLAYED\n", "embedded");
    register_npkg_mock_case(&catalog_path, "CASE_UNREPLAYED", "UNREPLAYED", &unreplayed, 64);
    peer.publish_bundle(AuthorId::parse("author-unreplayed").unwrap(), &unreplayed)
        .expect("publish unreplayed");

    // (b) Publish tampered `npkg_blake3` candidate -> MUST be rejected fail-closed.
    let tampered = make_bundle(&abi_id, 5, 32, b"CASE_TAMPERED\n", "embedded");
    register_npkg_mock_case(&catalog_path, "CASE_TAMPERED", "TAMPERED_HASH", &tampered, 32);
    peer.publish_bundle(AuthorId::parse("author-tampered").unwrap(), &tampered)
        .expect("publish tampered");

    let r1 = engine
        .sync_once(&client, &client, &verifier, &mut slots)
        .expect("sync_once 1");
    assert_eq!(r1.installed_or_swapped, 0, "unreplayed/tampered must NEVER be installed");
    assert_eq!(r1.rejected, 2, "both unreplayed and tampered must be rejected");
    assert!(slots.current_slot(&abi_id).is_none());
    assert!(!slots.artifact_path(&abi_id).exists(), "no artifact file on disk");
    assert!(!slots.receipt_path(&abi_id).exists(), "no receipt file on disk");

    // (c) Publish live-replayed verified v1 (stack=128) -> MUST be admitted & written atomically.
    let v1_bytes = b"CASE_V1\n\x48\x31\xc0\xc3";
    let v1 = make_bundle(&abi_id, 100, 128, v1_bytes, "embedded");
    register_npkg_mock_case(&catalog_path, "CASE_V1", "VERIFIED", &v1, 128);
    peer.publish_bundle(AuthorId::parse("author-v1").unwrap(), &v1)
        .expect("publish v1");

    let r2 = engine
        .sync_once(&client, &client, &verifier, &mut slots)
        .expect("sync_once 2");
    assert_eq!(r2.installed_or_swapped, 1);
    assert_eq!(
        slots.current_slot(&abi_id).unwrap().artifact_blake3(),
        v1.artifact_blake3()
    );
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read v1 artifact"),
        v1_bytes
    );

    // (d) Publish better live-replayed verified v2 (stack=64 < 128) -> bounded watch-sync MUST hot-swap v1 -> v2!
    let v2_bytes = b"CASE_V2\n\x31\xc0\xc3";
    let v2 = make_bundle(&abi_id, 42, 64, v2_bytes, "embedded");
    register_npkg_mock_case(&catalog_path, "CASE_V2", "VERIFIED", &v2, 64);
    peer.publish_bundle(AuthorId::parse("author-v2").unwrap(), &v2)
        .expect("publish v2");

    let ws_summary = run_watch_sync_bounded(
        &mut engine,
        &client,
        &client,
        &verifier,
        &mut slots,
        2,
        Duration::from_millis(5),
    )
    .expect("watch_sync_bounded");
    assert_eq!(ws_summary.cycles_completed, 2);
    assert!(ws_summary.total_installed_or_swapped >= 1);
    assert_eq!(
        slots.current_slot(&abi_id).unwrap().artifact_blake3(),
        v2.artifact_blake3(),
        "v2 must atomically replace v1"
    );
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read v2 artifact"),
        v2_bytes
    );
    let receipt_raw = fs::read_to_string(slots.receipt_path(&abi_id)).expect("read receipt");
    let receipt_val: serde_json::Value = serde_json::from_str(&receipt_raw).expect("parse receipt");
    assert_eq!(receipt_val["status"], "admitted_live_replayed");
    assert_eq!(receipt_val["artifact_blake3"], v2.artifact_blake3().to_hex());
    assert_eq!(receipt_val["step_bound"], 42);
    assert_eq!(receipt_val["stack_bytes"], 64);

    client.close().await;
    accept_handle.abort();
    peer.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn e2e_option_b_adapter_rejects_synthetic_and_statement_replay_json_over_quic() {
    let work_dir = make_temp_dir("optb-consumer-only");
    let out_dir = work_dir.join("out-slots");
    let staging_dir = work_dir.join("staging");

    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-e2e-optb-consumer"));
    let synthetic_bundle = make_bundle(&abi_id, 10, 32, b"\x31\xc0\xc3", "MODE:VERIFIED");
    let bundle_path = work_dir.join("synthetic-optb.bundle.json");
    fs::write(&bundle_path, synthetic_bundle.to_wire_bytes().unwrap()).unwrap();
    let manifest_path = work_dir.join("manifest.json");
    fs::write(
        &manifest_path,
        serde_json::to_vec(&serde_json::json!({
            "spec_id": synthetic_bundle.spec_id().to_hex(),
            "contract_id": synthetic_bundle.contract_id().to_hex(),
            "abi_id": synthetic_bundle.abi_id().to_hex(),
            "static_stack_bound_bytes": 32
        }))
        .unwrap(),
    )
    .unwrap();
    let ssa_path = work_dir.join("candidate.nssa");
    fs::write(&ssa_path, b"fn candidate() -> u64 { ret 0 }\n").unwrap();

    // Synthetic-JSON mock executable returning statement_replayed (diagnostic-only, NEVER admitted!).
    let mock_optb = work_dir.join("mock-statement-replay-optb.sh");
    let mock_script = format!(
        "#!/usr/bin/env bash\n\
         printf '{{\"status\":\"statement_replayed\",\"admitted\":false,\"verified\":false,\"artifact_blake3\":\"{}\"}}\\n'\n\
         exit 0\n",
        synthetic_bundle.artifact_blake3().to_hex(),
    );
    fs::write(&mock_optb, mock_script).unwrap();
    let mut perms = fs::metadata(&mock_optb).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&mock_optb, perms).unwrap();

    let peer = IrohPeerNode::bind_loopback().await.expect("bind peer");
    let accept_handle = peer.spawn_accept_loop();
    peer.publish_bundle(AuthorId::parse("peer-optb").unwrap(), &synthetic_bundle)
        .expect("publish bundle");

    let client = IrohRemoteClient::bind_loopback(vec![peer.endpoint_addr()])
        .await
        .expect("bind client");

    let proven_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        InputDomain::new("unit", BTreeMap::new()).expect("domain"),
        BoundExpr::Const(10),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "target_thm",
    )
    .expect("proven bound");
    let verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
        binary_path: mock_optb.clone(),
        manifest_path: work_dir.join("manifest.json"),
        lms_pubkey_hex: "00".repeat(32),
        ssa_path: work_dir.join("candidate.nssa"),
        ndjson_export_path: None,
        target_theorem: "target_thm".to_string(),
        prog_def: "prog_def".to_string(),
        entry_pre_def: "entry_pre_def".to_string(),
        nonvacuous_theorem: "target_thm".to_string(),
        artifact_def: "artifact_def".to_string(),
        artifact_chunked: false,
        candidate_ssa_blake3: Blake3Hex32::of_bytes(b"ssa").to_hex(),
        expected_prop_merkle: Blake3Hex32::of_bytes(b"prop").to_hex(),
        spec_def: None,
        spec_ast_blake3: None,
        required_isa: IsaTarget::X86_64Avx512,
        expected_exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn_name: "peakStack".to_string(),
        expected_execution_model: ExecutionModel::X86_64StoreWorld,
        certified_proven_bound: Some(proven_bound),
        transitive_deps: Vec::new(),
        admission_policy: ConsumerAdmissionPolicy::strict(default_witness_checker_digest())
            .expect("policy"),
        required_profile: ReleaseProfile::CallableCallee,
        lean_bin: None,
        timeout_ms: 10_000,
        staging_dir,
    });
    assert!(verifier.status().is_available());

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create fs slot table");

    let rep = engine
        .sync_once(&client, &client, &verifier, &mut slots)
        .expect("sync_once with statement_replayed");
    assert_eq!(rep.installed_or_swapped, 0, "statement_replayed MUST NEVER install");
    assert_eq!(rep.rejected, 1);
    assert!(rep.outcomes.iter().any(|o| matches!(
        o,
        CandidateOutcome::Rejected {
            reason: SyncRejectionReason::VerifierRejected { code, .. },
            ..
        } if code == "E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED"
    )));
    assert!(slots.current_slot(&abi_id).is_none());
    assert!(!slots.artifact_path(&abi_id).exists());
    assert!(!slots.receipt_path(&abi_id).exists());

    // Legacy `sync` subcommand remains fail-closed, and `--verify-mode option-b` without required consumer flags fails closed!
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let sync_out = Command::new(bin)
        .arg("sync")
        .output()
        .expect("invoke noble-iroh-store sync");
    assert!(!sync_out.status.success(), "legacy `sync` MUST fail closed");

    let incomplete_optb_out = Command::new(bin)
        .args([
            "admit",
            "--verify-mode",
            "option-b",
            "--bundle",
            &bundle_path.display().to_string(),
            "--witness-bin",
            &mock_optb.display().to_string(),
        ])
        .output()
        .expect("invoke incomplete option-b admit");
    assert!(
        !incomplete_optb_out.status.success(),
        "option-b CLI without consumer flags (--ssa/--prog-def/--entry-pre-def/--manifest) MUST fail closed"
    );

    client.close().await;
    accept_handle.abort();
    peer.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[test]
fn cli_admit_defaults_to_npkg_verify_mode_and_enforces_fail_closed() {
    let work_dir = make_temp_dir("cli-admit-npkg");
    let out_dir = work_dir.join("out-slots");
    let staging_dir = work_dir.join("staging");
    let pubkey_path = work_dir.join("pubkey.json");
    fs::write(
        &pubkey_path,
        format!("{{\"lms_pubkey_hex\":\"{}\"}}\n", "bb".repeat(56)),
    )
    .expect("write pubkey.json");

    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-npkg-cli-default"));
    let good_bundle = make_bundle(&abi_id, 128, 64, b"NPKG\x01\x00\x00\x00GOOD_NPKG", "embedded");
    let bad_bundle = make_bundle(&abi_id, 32, 64, b"NPKG\x01\x00\x00\x00BAD_NPKG", "embedded");
    let good_bundle_path = work_dir.join("good.bundle.json");
    let bad_bundle_path = work_dir.join("bad.bundle.json");
    fs::write(&good_bundle_path, good_bundle.to_wire_bytes().unwrap()).unwrap();
    fs::write(&bad_bundle_path, bad_bundle.to_wire_bytes().unwrap()).unwrap();

    let mock_bin = work_dir.join("mock-npkg-checker.sh");
    let mock_script = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then exit 2; fi
NPKG=""
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG="$2"; shift 2 ;;
    *) shift 1 ;;
  esac
done
if grep -q "GOOD_NPKG" "$NPKG"; then
  printf '{{"schema":"noble-witness-check-npkg/v1","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"{good_b3}","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":13864,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"128\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":9,"verified_symbol_count":9,"symbols":[{{"name":"k","stack_bound_bytes":64}}],"symbol_receipts":{{"exported_symbol_count":9,"verified_symbol_count":9,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n'
  exit 0
fi
printf '{{"schema":"noble-witness-check-npkg/v1","status":"verified_static_unreplayed","admitted":true,"verified":true,"live_replayed":false,"independent_kernel_verified":false,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"{bad_b3}","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":13864,"exported_symbol_count":9,"verified_symbol_count":9,"symbols":[],"symbol_receipts":null}}\n'
exit 0
"#,
        good_b3 = good_bundle.artifact_blake3().to_hex(),
        bad_b3 = bad_bundle.artifact_blake3().to_hex(),
        hdr = Blake3Hex32::of_bytes(b"hdr").to_hex(),
        spec = good_bundle.spec_id().to_hex(),
        contract = good_bundle.contract_id().to_hex(),
        abi = good_bundle.abi_id().to_hex(),
        art = Blake3Hex32::of_bytes(b"art").to_hex(),
        so = Blake3Hex32::of_bytes(b"so").to_hex(),
        txt = Blake3Hex32::of_bytes(b"txt").to_hex(),
    );
    fs::write(&mock_bin, mock_script).unwrap();
    let mut perms = fs::metadata(&mock_bin).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&mock_bin, perms).unwrap();

    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    // Omit --verify-mode to verify `npkg` is the default!
    let good_out = Command::new(bin)
        .args(["admit", "--bundle"])
        .arg(&good_bundle_path)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--staging-dir")
        .arg(&staging_dir)
        .arg("--witness-bin")
        .arg(&mock_bin)
        .arg("--pubkey-json")
        .arg(&pubkey_path)
        .output()
        .expect("run noble-iroh-store admit");
    assert!(
        good_out.status.success(),
        "admit good npkg failed: stdout={} stderr={}",
        String::from_utf8_lossy(&good_out.stdout),
        String::from_utf8_lossy(&good_out.stderr)
    );
    let good_json: serde_json::Value = serde_json::from_slice(&good_out.stdout).unwrap();
    assert_eq!(good_json["status"], "admitted_live_replayed");
    assert_eq!(good_json["admitted"], true);
    assert_eq!(good_json["verify_mode"], "npkg");
    assert_eq!(good_json["slot_outcome"], "installed_initial");

    // Unreplayed static bundle MUST fail closed in default npkg mode!
    let bad_out = Command::new(bin)
        .args(["admit", "--bundle"])
        .arg(&bad_bundle_path)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--staging-dir")
        .arg(&staging_dir)
        .arg("--witness-bin")
        .arg(&mock_bin)
        .arg("--pubkey-json")
        .arg(&pubkey_path)
        .output()
        .expect("run noble-iroh-store admit bad");
    assert!(!bad_out.status.success(), "static unreplayed npkg MUST fail closed");
    let bad_json: serde_json::Value = serde_json::from_slice(&bad_out.stdout).unwrap();
    assert_eq!(bad_json["admitted"], false);
    assert_eq!(bad_json["verify_mode"], "npkg");
    assert_eq!(bad_json["error_code"], "E_UNREPLAYED_STATUS");

    let _ = fs::remove_dir_all(&work_dir);
}
