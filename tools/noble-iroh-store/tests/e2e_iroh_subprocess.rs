#![forbid(unsafe_code)]
//! End-to-End Subprocess Boundary Tests over real `iroh 1.5.0` QUIC:
//! Proves that `SubprocessWitnessVerifier` + `AtomicFsSlotTable` + `WorldStoreSyncEngine`:
//! (a) REJECTS `format_validated_unreplayed` (`admitted: false`) fail-closed and NEVER hot-swaps;
//! (b) REJECTS tampered `artifact_blake3` fail-closed and NEVER hot-swaps;
//! (c) ADMITS live-replayed `status: "verified", admitted: true` and atomically hot-swaps v1 -> v2;
//! (d) Runs bounded `watch-sync` cycles discovering and hot-swapping strictly improving verified artifacts.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use noble_iroh_store::core::{
    AbiId, AuthorId, Blake3Hex32, ContractId, ImplBundle, ImplBundleParams, IsaTarget,
    SlotTablePort, SpecId, WorldStoreSyncEngine,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::iroh_transport::{IrohPeerNode, IrohRemoteClient};
use noble_iroh_store::witness_adapter::{SubprocessWitnessVerifier, WitnessCheckConfig};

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

/// Write an executable mock-contract `noble-witness-check` boundary script that
/// inspects the `--ndjson` payload and `--artifact-blake3` argument:
/// - payload containing `"MODE:UNREPLAYED"` -> emits `status: "format_validated_unreplayed", admitted: false`
/// - payload containing `"MODE:TAMPERED_HASH"` -> emits `status: "verified", admitted: true` with a mismatched `artifact_blake3`
/// - payload containing `"MODE:VERIFIED"` -> emits `status: "verified", admitted: true, verified: true, live_replayed: true, independent_kernel_verified: true` with matching `artifact_blake3`
fn write_mock_witness_checker(dir: &Path) -> PathBuf {
    let script_path = dir.join("mock-noble-witness-check.sh");
    let script = r#"#!/usr/bin/env bash
set -euo pipefail
NDJSON=""
ART_HASH=""
while [ $# -gt 0 ]; do
  case "$1" in
    --ndjson) NDJSON="$2"; shift 2 ;;
    --artifact-blake3) ART_HASH="$2"; shift 2 ;;
    *) shift 1 ;;
  esac
done
CONTENT="$(cat -- "$NDJSON")"
if echo "$CONTENT" | grep -q "MODE:UNREPLAYED"; then
  printf '{"status":"format_validated_unreplayed","admitted":false,"verified":false,"live_replayed":false,"independent_kernel_verified":false,"artifact_blake3":"%s"}\n' "$ART_HASH"
  exit 0
fi
if echo "$CONTENT" | grep -q "MODE:TAMPERED_HASH"; then
  printf '{"status":"verified","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"artifact_blake3":"0000000000000000000000000000000000000000000000000000000000000000"}\n'
  exit 0
fi
if echo "$CONTENT" | grep -q "MODE:VERIFIED"; then
  printf '{"status":"verified","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"artifact_blake3":"%s","verification_mode":"triple_kernel_live_replayed","export_blake3":"1111111111111111111111111111111111111111111111111111111111111111"}\n' "$ART_HASH"
  exit 0
fi
echo '{"status":"rejected","admitted":false,"verified":false,"live_replayed":false,"independent_kernel_verified":false,"artifact_blake3":""}'
exit 1
"#;
    fs::write(&script_path, script).expect("write mock witness checker");
    let mut perms = fs::metadata(&script_path).expect("metadata").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod +x");
    script_path
}

fn make_bundle(abi_id: &AbiId, step_bound: u64, artifact: &[u8], witness_mode: &str) -> ImplBundle {
    ImplBundle::build(ImplBundleParams {
        spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"e2e-spec")),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"e2e-contract")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: 64,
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
    let checker_bin = write_mock_witness_checker(&work_dir);

    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-e2e-factory"));
    let peer = IrohPeerNode::bind_loopback().await.expect("bind peer");
    let accept_handle = peer.spawn_accept_loop();

    let client = IrohRemoteClient::bind_loopback(vec![peer.endpoint_addr()])
        .await
        .expect("bind client");

    let verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
        binary_path: checker_bin,
        manifest_path: work_dir.join("manifest.json"),
        lms_pubkey_hex: "00".repeat(32),
        target_theorem: "target_thm".to_string(),
        artifact_def: "artifact_def".to_string(),
        candidate_ssa_blake3: Blake3Hex32::of_bytes(b"ssa").to_hex(),
        expected_prop_merkle: Blake3Hex32::of_bytes(b"prop").to_hex(),
        lean_bin: None,
        timeout_ms: 10_000,
        staging_dir,
    });

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).expect("create fs slot table");

    // (a) Publish `format_validated_unreplayed` candidate -> MUST be rejected fail-closed.
    let unreplayed = make_bundle(&abi_id, 10, b"unreplayed-code", "MODE:UNREPLAYED");
    peer.publish_bundle(AuthorId::parse("author-unreplayed").unwrap(), &unreplayed)
        .expect("publish unreplayed");

    // (b) Publish tampered `artifact_blake3` candidate -> MUST be rejected fail-closed.
    let tampered = make_bundle(&abi_id, 5, b"tampered-code", "MODE:TAMPERED_HASH");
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

    // (c) Publish live-replayed verified v1 (step_bound=100) -> MUST be admitted & written atomically.
    let v1 = make_bundle(&abi_id, 100, b"\x48\x31\xc0\xc3", "MODE:VERIFIED");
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
        b"\x48\x31\xc0\xc3"
    );

    // (d) Publish faster live-replayed verified v2 (step_bound=42) -> bounded watch-sync MUST hot-swap v1 -> v2!
    let v2 = make_bundle(&abi_id, 42, b"\x31\xc0\xc3", "MODE:VERIFIED");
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
        b"\x31\xc0\xc3"
    );
    let receipt_raw = fs::read_to_string(slots.receipt_path(&abi_id)).expect("read receipt");
    let receipt_val: serde_json::Value = serde_json::from_str(&receipt_raw).expect("parse receipt");
    assert_eq!(receipt_val["status"], "admitted_live_replayed");
    assert_eq!(receipt_val["artifact_blake3"], v2.artifact_blake3().to_hex());
    assert_eq!(receipt_val["step_bound"], 42);

    client.close().await;
    accept_handle.abort();
    peer.close().await;
    let _ = fs::remove_dir_all(&work_dir);
}

#[test]
fn cli_admit_defaults_to_npkg_verify_mode_and_enforces_fail_closed() {
    use std::process::Command;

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
    let good_bundle = make_bundle(&abi_id, 128, b"NPKG\x01\x00\x00\x00GOOD_NPKG", "embedded");
    let bad_bundle = make_bundle(&abi_id, 32, b"NPKG\x01\x00\x00\x00BAD_NPKG", "embedded");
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
  printf '{{"schema":"noble-witness-check-npkg/v1","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"{good_b3}","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":13864,"exported_symbol_count":9,"verified_symbol_count":9,"symbols":[{{"name":"k","stack_bound_bytes":64}}],"symbol_receipts":{{"exported_symbol_count":9,"verified_symbol_count":9,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n'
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
