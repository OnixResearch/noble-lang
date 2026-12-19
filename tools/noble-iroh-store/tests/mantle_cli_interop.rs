#![forbid(unsafe_code)]
//! End-to-end CLI integration tests for Mantle store (`snix` + `casita`) subcommands
//! in `noble-iroh-store`: `mantle-info`, `mantle-put-chunked`, `mantle-get-chunked`,
//! plus fail-closed negative controls against Mantle's exact error taxonomy.

use std::fs;
use std::io::Write as _;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_iroh_store::core::{
    AbiId, Blake3Hex32, ContractId, ImplBundle, ImplBundleParams, IsaTarget, SpecId,
};
use noble_iroh_store::witness_adapter::NPKG_WITNESS_SCHEMA;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-mantle-cli-interop-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn write_casita_trust_policy(state_dir: &Path) {
    fs::create_dir_all(state_dir).expect("create state dir");
    // Exact 32-byte Ed25519 key encoded in RFC 4648 base64 (`AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=`).
    let content = "mantle-ci-key-1:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=\n";
    fs::write(state_dir.join("casita-trusted-public-keys"), content)
        .expect("write casita-trusted-public-keys");
}

fn bin_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble-iroh-store"))
}

#[test]
fn cli_mantle_info_and_chunked_dedup_roundtrip_on_casita_and_snix() {
    let root = fresh_temp_dir("roundtrip");
    let casita_dir = root.join("casita-state");
    let snix_dir = root.join("snix-state");
    write_casita_trust_policy(&casita_dir);

    // 1. Casita `mantle-info` succeeds with exact capability profile.
    let info_out = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
        ])
        .output()
        .expect("run mantle-info casita");
    assert!(
        info_out.status.success(),
        "mantle-info casita failed: {}",
        String::from_utf8_lossy(&info_out.stderr)
    );
    let info_json: serde_json::Value =
        serde_json::from_slice(&info_out.stdout).expect("parse mantle-info json");
    assert_eq!(info_json["status"], "mantle_store_ready");
    assert_eq!(info_json["backend"], "casita");
    assert_eq!(info_json["trusted_key_count"], 1);
    assert_eq!(info_json["capabilities"]["overlay_composition"], false);
    assert_eq!(info_json["capabilities"]["unsigned_admission"], false);
    assert_eq!(info_json["capabilities"]["max_root_changes"], 1024);

    // Verify exact Mantle `store-identity.json` v2 written on disk.
    let id_raw = fs::read_to_string(casita_dir.join("store-identity.json"))
        .expect("read store-identity.json");
    let id_json: serde_json::Value = serde_json::from_str(&id_raw).expect("parse store-identity");
    assert_eq!(id_json["schema"], "mantle-store-state-v2");
    assert_eq!(id_json["logical_prefix"], "/crunch/store");
    assert_eq!(id_json["backend"], "casita");

    // 2. Store two Option-B-shaped NDJSON exports sharing an identical 192 KiB base closure.
    let mut base_closure = String::new();
    for i in 0..3200usize {
        base_closure.push_str(&format!(
            "{{\"decl\":\"Noble.Stdlib.Base_{i:04}\",\"kind\":\"axiom_free_lemma\",\"payload\":\"0123456789abcdef0123456789abcdef\"}}\n"
        ));
    }
    let mut export_a = base_closure.clone();
    export_a.push_str("{\"decl\":\"KernelA.refinement\",\"bytes_blake3\":\"aaaa\"}\n");
    let mut export_b = base_closure;
    export_b.push_str("{\"decl\":\"KernelB.refinement\",\"bytes_blake3\":\"bbbb\"}\n");

    let file_a = root.join("export_a.ndjson");
    let file_b = root.join("export_b.ndjson");
    fs::write(&file_a, export_a.as_bytes()).expect("write export_a");
    fs::write(&file_b, export_b.as_bytes()).expect("write export_b");

    let put_a = Command::new(bin_path())
        .args([
            "mantle-put-chunked",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--input",
            file_a.to_str().unwrap(),
            "--chunk-bytes",
            "32768",
        ])
        .output()
        .expect("run mantle-put-chunked A");
    assert!(
        put_a.status.success(),
        "put A failed: {}",
        String::from_utf8_lossy(&put_a.stderr)
    );
    let put_a_json: serde_json::Value =
        serde_json::from_slice(&put_a.stdout).expect("parse put A json");
    let chunks_total_a = put_a_json["chunks_total"].as_u64().unwrap();
    assert!(chunks_total_a >= 6, "expected >= 6 chunks, got {chunks_total_a}");
    assert_eq!(put_a_json["chunks_reused"], 0);

    let put_b = Command::new(bin_path())
        .args([
            "mantle-put-chunked",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--input",
            file_b.to_str().unwrap(),
            "--chunk-bytes",
            "32768",
        ])
        .output()
        .expect("run mantle-put-chunked B");
    assert!(
        put_b.status.success(),
        "put B failed: {}",
        String::from_utf8_lossy(&put_b.stderr)
    );
    let put_b_json: serde_json::Value =
        serde_json::from_slice(&put_b.stdout).expect("parse put B json");
    let chunks_reused_b = put_b_json["chunks_reused"].as_u64().unwrap();
    let chunks_written_b = put_b_json["chunks_written"].as_u64().unwrap();
    assert!(
        chunks_reused_b >= chunks_total_a.saturating_sub(1),
        "expected cross-kernel base closure chunk reuse, got reused={chunks_reused_b} / total={chunks_total_a}"
    );
    assert_eq!(chunks_written_b, 1, "only tail delta chunk should be written");

    // 3. Reassemble & BLAKE3-verify Kernel B via `mantle-get-chunked`.
    let out_b = root.join("reassembled_b.ndjson");
    let digest_b = put_b_json["full_blob_blake3"].as_str().unwrap();
    let get_b = Command::new(bin_path())
        .args([
            "mantle-get-chunked",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--blake3",
            digest_b,
            "--out",
            out_b.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-get-chunked B");
    assert!(
        get_b.status.success(),
        "get B failed: {}",
        String::from_utf8_lossy(&get_b.stderr)
    );
    let got_bytes = fs::read(&out_b).expect("read reassembled_b");
    assert_eq!(got_bytes, export_b.as_bytes());

    // 4. Snix backend works cleanly without casita-trusted-public-keys and reports overlay=true.
    let snix_info = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            snix_dir.to_str().unwrap(),
            "--backend",
            "snix",
        ])
        .output()
        .expect("run mantle-info snix");
    assert!(
        snix_info.status.success(),
        "mantle-info snix failed: {}",
        String::from_utf8_lossy(&snix_info.stderr)
    );
    let snix_json: serde_json::Value =
        serde_json::from_slice(&snix_info.stdout).expect("parse snix info");
    assert_eq!(snix_json["capabilities"]["overlay_composition"], true);
    assert_eq!(snix_json["capabilities"]["unsigned_admission"], true);
    assert!(snix_json["capabilities"]["max_root_changes"].is_null());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn cli_mantle_fail_closed_controls_backend_mismatch_missing_trust_and_envelope_tamper() {
    let root = fresh_temp_dir("neg-controls");
    let casita_dir = root.join("casita-state");

    // 1. Casita without `casita-trusted-public-keys` fails closed with `casita-trust-policy-missing`.
    let missing_trust = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
        ])
        .output()
        .expect("run mantle-info missing trust");
    assert!(!missing_trust.status.success());
    let stderr = String::from_utf8_lossy(&missing_trust.stderr);
    assert!(
        stderr.contains("casita-trust-policy-missing"),
        "expected casita-trust-policy-missing, got: {stderr}"
    );

    // Initialize valid Casita store.
    write_casita_trust_policy(&casita_dir);
    let ok = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
        ])
        .output()
        .expect("init casita");
    assert!(ok.status.success());

    // 2. Opening a Casita state dir as `snix` fails closed with `store-backend-mismatch`.
    let mismatch = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "snix",
        ])
        .output()
        .expect("run mismatch");
    assert!(!mismatch.status.success());
    let mismatch_err = String::from_utf8_lossy(&mismatch.stderr);
    assert!(
        mismatch_err.contains("store-backend-mismatch"),
        "expected store-backend-mismatch, got: {mismatch_err}"
    );

    // 3. Store a chunked blob, flip 1 bit in a castore `content` file, and verify `mantle-get-chunked`
    // fails closed with `casita-envelope-invalid`.
    let sample = root.join("sample.ndjson");
    fs::write(&sample, b"line1\nline2\nline3\n").expect("write sample");
    let put = Command::new(bin_path())
        .args([
            "mantle-put-chunked",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--input",
            sample.to_str().unwrap(),
        ])
        .output()
        .expect("put sample");
    assert!(put.status.success());
    let put_json: serde_json::Value = serde_json::from_slice(&put.stdout).unwrap();
    let digest = put_json["full_blob_blake3"].as_str().unwrap();

    // Flip 1 bit in the first castore envelope's `content` file.
    let castore_dir = casita_dir.join("mantle").join("castore");
    let mut tampered = false;
    for entry in fs::read_dir(&castore_dir).expect("read castore dir") {
        let entry = entry.expect("dir entry");
        let content_path = entry.path().join("content");
        if content_path.is_file() {
            let mut bytes = fs::read(&content_path).expect("read content");
            assert!(!bytes.is_empty());
            bytes[0] ^= 0x01;
            fs::write(&content_path, &bytes).expect("tamper content");
            tampered = true;
            break;
        }
    }
    assert!(tampered, "must tamper at least one castore envelope");

    let out_tampered = root.join("out_tampered.ndjson");
    let get_tampered = Command::new(bin_path())
        .args([
            "mantle-get-chunked",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--blake3",
            digest,
            "--out",
            out_tampered.to_str().unwrap(),
        ])
        .output()
        .expect("get tampered");
    assert!(!get_tampered.status.success());
    let tamper_err = String::from_utf8_lossy(&get_tampered.stderr);
    assert!(
        tamper_err.contains("casita-envelope-invalid"),
        "expected casita-envelope-invalid on 1-bit tamper, got: {tamper_err}"
    );
    assert!(!out_tampered.exists(), "tampered read must not write output file");

    // 4. `mantle-admit` rejects an unverified bundle fail-closed (via `publish` -> `mantle-admit --verify-mode npkg`).
    let art_path = root.join("dummy.bin");
    let wit_path = root.join("dummy.wit");
    let bundle_path = root.join("dummy.bundle.json");
    fs::write(&art_path, b"\xc3\x90\x90\x90").expect("write dummy art");
    fs::write(&wit_path, b"not-a-valid-npkg-proof").expect("write dummy wit");
    let zero_hex = "00".repeat(32);
    let pub_out = Command::new(bin_path())
        .args([
            "publish",
            "--spec-id",
            &zero_hex,
            "--contract-id",
            &zero_hex,
            "--abi-id",
            &zero_hex,
            "--isa",
            "x86_64_baseline",
            "--step-bound",
            "10",
            "--stack-bytes",
            "64",
            "--artifact",
            art_path.to_str().unwrap(),
            "--witness",
            wit_path.to_str().unwrap(),
            "--out",
            bundle_path.to_str().unwrap(),
        ])
        .output()
        .expect("publish dummy bundle");
    assert!(
        pub_out.status.success(),
        "publish failed: {}",
        String::from_utf8_lossy(&pub_out.stderr)
    );
    let admit_fail = Command::new(bin_path())
        .args([
            "mantle-admit",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--bundle",
            bundle_path.to_str().unwrap(),
            "--verify-mode",
            "npkg",
            "--witness-bin",
            "/nonexistent/noble-witness-check",
        ])
        .output()
        .expect("run mantle-admit fail-closed");
    assert!(!admit_fail.status.success());
    let admit_err = String::from_utf8_lossy(&admit_fail.stderr);
    assert!(
        admit_err.contains("mantle admission rejected fail-closed"),
        "expected fail-closed mantle admission refusal, got: {admit_err}"
    );

    let _ = fs::remove_dir_all(&root);
}

#[cfg(unix)]
fn register_npkg_mock_case(
    catalog_path: &Path,
    tag: &str,
    bundle: &ImplBundle,
    stack: u64,
    step: u64,
) {
    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(catalog_path)
        .expect("open mock catalog");
    writeln!(
        file,
        "{tag}|{}|{}|{}|{}|{stack}|{step}",
        bundle.artifact_blake3().to_hex(),
        bundle.spec_id().to_hex(),
        bundle.contract_id().to_hex(),
        bundle.abi_id().to_hex(),
    )
    .expect("append mock catalog");
}

#[cfg(unix)]
fn write_mock_npkg_checker(dir: &Path, catalog_path: &Path) -> PathBuf {
    let script_path = dir.join("mock-noble-witness-check-mantle.sh");
    let hdr = Blake3Hex32::of_bytes(b"mantle-cli-hdr").to_hex();
    let art = Blake3Hex32::of_bytes(b"mantle-cli-art").to_hex();
    let so = Blake3Hex32::of_bytes(b"mantle-cli-so").to_hex();
    let txt = Blake3Hex32::of_bytes(b"mantle-cli-txt").to_hex();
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
IFS='|' read -r _TAG B3 SPEC CONTRACT ABI STACK STEP <<< "$ROW"
printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"MantleCli.step_bound","theorem_digest":"{art}"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$SPEC" "$CONTRACT" "$ABI" "$STEP" "$STACK"
exit 0
"#,
        catalog = catalog_path.display(),
        schema = NPKG_WITNESS_SCHEMA,
        hdr = hdr,
        art = art,
        so = so,
        txt = txt,
    );
    fs::write(&script_path, script).expect("write mock checker");
    let mut perms = fs::metadata(&script_path).expect("stat script").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod script");
    script_path
}

#[cfg(unix)]
#[test]
fn cli_mantle_admit_cross_restart_incumbent_preference_and_bridge_export_verify() {
    let root = fresh_temp_dir("admit-bridge");
    let casita_dir = root.join("casita-state");
    let snix_dir = root.join("snix-state");
    write_casita_trust_policy(&casita_dir);

    let catalog = root.join("mock_catalog.txt");
    let checker = write_mock_npkg_checker(&root, &catalog);

    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"cli-reopen-spec"));
    let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"cli-reopen-contract"));
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"cli-reopen-abi"));

    // Build 3 bundles: v1 (60 steps, 96 stack), v_worse (120 steps, 64 stack), v2 (32 steps, 96 stack).
    let b_v1 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 60,
        claimed_stack_bytes: 96,
        artifact_bytes: b"CASE_V1\n\x90\xc3".to_vec(),
        witness_payload: "npkg-v1".to_string(),
    })
    .expect("v1 bundle");
    let b_worse = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 120,
        claimed_stack_bytes: 64,
        artifact_bytes: b"CASE_WORSE\n\x90\x90\xc3".to_vec(),
        witness_payload: "npkg-worse".to_string(),
    })
    .expect("worse bundle");
    let b_v2 = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id,
        abi_id,
        isa_required: IsaTarget::X86_64Avx2,
        claimed_step_bound: 32,
        claimed_stack_bytes: 96,
        artifact_bytes: b"CASE_V2\n\xc3".to_vec(),
        witness_payload: "npkg-v2".to_string(),
    })
    .expect("v2 bundle");

    register_npkg_mock_case(&catalog, "CASE_V1", &b_v1, 96, 60);
    register_npkg_mock_case(&catalog, "CASE_WORSE", &b_worse, 64, 120);
    register_npkg_mock_case(&catalog, "CASE_V2", &b_v2, 96, 32);

    let p_v1 = root.join("v1.bundle.json");
    let p_worse = root.join("worse.bundle.json");
    let p_v2 = root.join("v2.bundle.json");
    fs::write(&p_v1, b_v1.to_wire_bytes().expect("wire v1")).expect("write v1");
    fs::write(&p_worse, b_worse.to_wire_bytes().expect("wire worse")).expect("write worse");
    fs::write(&p_v2, b_v2.to_wire_bytes().expect("wire v2")).expect("write v2");

    let mock_pubkey_hex = "11".repeat(32);

    // 1. Fresh CLI invocation 1: initial install of v1.
    let admit1 = Command::new(bin_path())
        .args([
            "mantle-admit",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--bundle",
            p_v1.to_str().unwrap(),
            "--verify-mode",
            "npkg",
            "--pubkey-hex",
            &mock_pubkey_hex,
            "--witness-bin",
            checker.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-admit v1");
    assert!(
        admit1.status.success(),
        "admit v1 failed: {}",
        String::from_utf8_lossy(&admit1.stderr)
    );
    let admit1_json: serde_json::Value =
        serde_json::from_slice(&admit1.stdout).expect("parse admit1 json");
    assert_eq!(admit1_json["status"], "mantle_slot_admitted");
    assert_eq!(admit1_json["swapped"], false);
    assert_eq!(admit1_json["selection_basis"], "initial_install");
    assert_eq!(admit1_json["artifact_blake3"], b_v1.artifact_blake3().to_hex());

    // 2. Fresh CLI invocation 2: strictly looser candidate (120 > 60) must NOT clobber persisted incumbent v1!
    let admit_worse = Command::new(bin_path())
        .args([
            "mantle-admit",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--bundle",
            p_worse.to_str().unwrap(),
            "--verify-mode",
            "npkg",
            "--pubkey-hex",
            &mock_pubkey_hex,
            "--witness-bin",
            checker.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-admit worse");
    assert!(
        admit_worse.status.success(),
        "admit worse failed: {}",
        String::from_utf8_lossy(&admit_worse.stderr)
    );
    let worse_json: serde_json::Value =
        serde_json::from_slice(&admit_worse.stdout).expect("parse worse json");
    assert_eq!(worse_json["status"], "mantle_slot_retained_incumbent");
    assert_eq!(worse_json["swapped"], false);
    assert_eq!(
        worse_json["incumbent_artifact_blake3"],
        b_v1.artifact_blake3().to_hex()
    );

    // 3. Fresh CLI invocation 3: strictly tighter candidate (32 < 60) hot-swaps v1 -> v2!
    let admit2 = Command::new(bin_path())
        .args([
            "mantle-admit",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--bundle",
            p_v2.to_str().unwrap(),
            "--verify-mode",
            "npkg",
            "--pubkey-hex",
            &mock_pubkey_hex,
            "--witness-bin",
            checker.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-admit v2");
    assert!(
        admit2.status.success(),
        "admit v2 failed: {}",
        String::from_utf8_lossy(&admit2.stderr)
    );
    let admit2_json: serde_json::Value =
        serde_json::from_slice(&admit2.stdout).expect("parse admit2 json");
    assert_eq!(admit2_json["status"], "mantle_slot_admitted");
    assert_eq!(admit2_json["swapped"], true);
    assert_eq!(
        admit2_json["selection_basis"],
        "proven_step_bound_strictly_tighter"
    );
    assert_eq!(
        admit2_json["previous_artifact_blake3"],
        b_v1.artifact_blake3().to_hex()
    );
    assert_eq!(admit2_json["artifact_blake3"], b_v2.artifact_blake3().to_hex());

    // 4. `mantle-export-bridge` -> `mantle-verify-bridge` roundtrip.
    let bridge_path = root.join("bridge-export.json");
    let exp_out = Command::new(bin_path())
        .args([
            "mantle-export-bridge",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--out",
            bridge_path.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-export-bridge");
    assert!(
        exp_out.status.success(),
        "mantle-export-bridge failed: {}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    let exp_json: serde_json::Value =
        serde_json::from_slice(&exp_out.stdout).expect("parse export json");
    assert_eq!(exp_json["status"], "mantle_bridge_exported");
    assert_eq!(exp_json["exported_slots"], 1);
    assert_eq!(exp_json["retention_interests"], 1);
    assert!(exp_json["castore_roots"].as_u64().unwrap() >= 3);

    let ver_out = Command::new(bin_path())
        .args([
            "mantle-verify-bridge",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--in",
            bridge_path.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-verify-bridge");
    assert!(
        ver_out.status.success(),
        "mantle-verify-bridge failed: {}",
        String::from_utf8_lossy(&ver_out.stderr)
    );
    let ver_json: serde_json::Value =
        serde_json::from_slice(&ver_out.stdout).expect("parse verify json");
    assert_eq!(ver_json["status"], "mantle_bridge_verified");
    assert_eq!(ver_json["export_blake3"], exp_json["export_blake3"]);

    // 5. Negative control: verifying Casita export against a Snix store fails with store-backend-mismatch.
    let init_snix = Command::new(bin_path())
        .args([
            "mantle-info",
            "--state-dir",
            snix_dir.to_str().unwrap(),
            "--backend",
            "snix",
        ])
        .output()
        .expect("init snix");
    assert!(init_snix.status.success());
    let wrong_backend = Command::new(bin_path())
        .args([
            "mantle-verify-bridge",
            "--state-dir",
            snix_dir.to_str().unwrap(),
            "--backend",
            "snix",
            "--in",
            bridge_path.to_str().unwrap(),
        ])
        .output()
        .expect("verify wrong backend");
    assert!(!wrong_backend.status.success());
    assert!(
        String::from_utf8_lossy(&wrong_backend.stderr).contains("store-backend-mismatch"),
        "expected store-backend-mismatch, got: {}",
        String::from_utf8_lossy(&wrong_backend.stderr)
    );

    // 6. Negative control: tampered export JSON fails closed with casita-envelope-invalid.
    let bad_bridge = root.join("bridge-tampered.json");
    let mut bridge_val: serde_json::Value =
        serde_json::from_slice(&fs::read(&bridge_path).expect("read bridge")).expect("parse");
    bridge_val["export_blake3"] = serde_json::Value::String("00".repeat(32));
    fs::write(
        &bad_bridge,
        serde_json::to_vec_pretty(&bridge_val).expect("serialize bad bridge"),
    )
    .expect("write bad bridge");
    let bad_ver = Command::new(bin_path())
        .args([
            "mantle-verify-bridge",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--in",
            bad_bridge.to_str().unwrap(),
        ])
        .output()
        .expect("verify tampered bridge");
    assert!(!bad_ver.status.success());
    assert!(
        String::from_utf8_lossy(&bad_ver.stderr).contains("casita-envelope-invalid"),
        "expected casita-envelope-invalid, got: {}",
        String::from_utf8_lossy(&bad_ver.stderr)
    );

    // 7. Negative control: 1-bit tamper on castore content on disk fails BOTH export & verify!
    let castore_dir = casita_dir.join("mantle").join("castore");
    let mut tampered = false;
    for entry in fs::read_dir(&castore_dir).expect("read castore") {
        let entry = entry.expect("entry");
        let content = entry.path().join("content");
        if content.is_file() {
            let mut bytes = fs::read(&content).expect("read content");
            bytes[0] ^= 0x01;
            fs::write(&content, &bytes).expect("flip 1 bit");
            tampered = true;
            break;
        }
    }
    assert!(tampered);
    let exp_tampered = Command::new(bin_path())
        .args([
            "mantle-export-bridge",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--out",
            root.join("should-not-exist.json").to_str().unwrap(),
        ])
        .output()
        .expect("export tampered");
    assert!(!exp_tampered.status.success());
    assert!(
        String::from_utf8_lossy(&exp_tampered.stderr).contains("casita-envelope-invalid"),
        "expected casita-envelope-invalid on export, got: {}",
        String::from_utf8_lossy(&exp_tampered.stderr)
    );
    let ver_tampered = Command::new(bin_path())
        .args([
            "mantle-verify-bridge",
            "--state-dir",
            casita_dir.to_str().unwrap(),
            "--backend",
            "casita",
            "--in",
            bridge_path.to_str().unwrap(),
        ])
        .output()
        .expect("verify tampered store");
    assert!(!ver_tampered.status.success());
    assert!(
        String::from_utf8_lossy(&ver_tampered.stderr).contains("casita-envelope-invalid"),
        "expected casita-envelope-invalid on verify, got: {}",
        String::from_utf8_lossy(&ver_tampered.stderr)
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn mantle_put_and_get_chunked_accepts_large_option_b_ndjson_above_4mib() {
    let root = fresh_temp_dir("large-optb-ndjson");
    let store_dir = root.join("store");
    let large_in = root.join("large_proof.ndjson");
    let large_out = root.join("large_proof_roundtrip.ndjson");

    // 5 MiB (> MAX_BUNDLE_BYTES = 4 MiB, <= MAX_CASTORE_PAYLOAD_BYTES = 64 MiB) newline-aligned payload
    let mut payload = Vec::with_capacity(5 * 1024 * 1024 + 1024);
    for idx in 0..85_000u32 {
        payload.extend_from_slice(
            format!("{{\"ie\":{idx},\"const\":\"X86_64StoreWorldSem.decl_{idx:06}\"}}\n").as_bytes(),
        );
    }
    assert!(payload.len() > 4 * 1024 * 1024);
    fs::write(&large_in, &payload).expect("write 5 MiB ndjson");

    let put = Command::new(bin_path())
        .args([
            "mantle-put-chunked",
            "--state-dir",
            store_dir.to_str().unwrap(),
            "--backend",
            "snix",
            "--input",
            large_in.to_str().unwrap(),
            "--chunk-bytes",
            "131072",
        ])
        .output()
        .expect("run mantle-put-chunked on 5 MiB payload");
    assert!(
        put.status.success(),
        "mantle-put-chunked must accept payloads up to MAX_CASTORE_PAYLOAD_BYTES: stderr={}",
        String::from_utf8_lossy(&put.stderr)
    );
    let put_json: serde_json::Value = serde_json::from_slice(&put.stdout).unwrap();
    let digest = put_json["full_blob_blake3"].as_str().unwrap();

    let get = Command::new(bin_path())
        .args([
            "mantle-get-chunked",
            "--state-dir",
            store_dir.to_str().unwrap(),
            "--backend",
            "snix",
            "--blake3",
            digest,
            "--out",
            large_out.to_str().unwrap(),
        ])
        .output()
        .expect("run mantle-get-chunked on 5 MiB payload");
    assert!(get.status.success(), "stderr={}", String::from_utf8_lossy(&get.stderr));
    let fetched = fs::read(&large_out).expect("read roundtrip 5 MiB payload");
    assert_eq!(fetched, payload);

    let _ = fs::remove_dir_all(&root);
}
