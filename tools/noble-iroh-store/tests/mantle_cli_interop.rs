#![forbid(unsafe_code)]
//! End-to-end CLI integration tests for Mantle store (`snix` + `casita`) subcommands
//! in `noble-iroh-store`: `mantle-info`, `mantle-put-chunked`, `mantle-get-chunked`,
//! plus fail-closed negative controls against Mantle's exact error taxonomy.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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
