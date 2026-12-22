#![forbid(unsafe_code)]
//! Live positive + 3 fail-closed tamper negative controls for Gate 20 (`check-proof-sync`).

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use xtask::proof_sync::check_proof_sync_gate;

const REQUIRED_SYNC_FILES: &[&str] = &[
    "kernels/parse/http1_req_parse.nssa",
    "kernels/parse/dns_wire_parse.nssa",
    "kernels/os/os_cap_arena.nssa",
    "kernels/os/os_nvme_queue.nssa",
    "kernels/os/os_gpu_compositor.nssa",
    "kernels/os/os_blake3_auth.nssa",
    "verification/gpu-lower/proofs/NobleFullParserRefinement.lean",
    "verification/gpu-lower/proofs/NobleFullParserExecution.lean",
    "verification/gpu-lower/proofs/NobleFullParserShippedReloc.lean",
    "verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean",
    "verification/gpu-lower/proofs/NobleNvmeQueueReflectiveSem.lean",
    "verification/pcc-route-coverage.json",
    "crates/noble-ci-gates/src/full_parser_refinement.rs",
    "crates/noble-ci-gates/src/verify_release_claims.rs",
    "docs/vault/06-generated-release-claim-ledger.adoc",
    "verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean",
    "crates/noble-lower/src/literal_find_avx2.rs",
    "verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean",
    "crates/noble-lower/src/literal_find_avx512.rs",
    "verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean",
    "crates/noble-lower/src/adler32_avx512.rs",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask parent is repo root")
        .to_path_buf()
}

fn clone_sync_sandbox(tag: &str) -> PathBuf {
    let root = repo_root();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "noble-proof-sync-{tag}-{}-{nanos}",
        std::process::id()
    ));
    for rel in REQUIRED_SYNC_FILES {
        let dst = dir.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).expect("create sandbox parent");
        }
        fs::copy(root.join(rel), &dst).expect("copy sync fixture");
    }
    dir
}

fn cleanup(dir: &Path) {
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn positive_real_repo_passes_proof_sync_under_250ms() {
    let t0 = Instant::now();
    let summary = check_proof_sync_gate(&repo_root()).expect("real repo must pass proof-sync");
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(summary.checked_invariants >= 24);
    assert_eq!(summary.http1_len, 2831);
    assert_eq!(summary.dns_len, 1180);
    assert_eq!(summary.composed_root_len, 14243);
    assert!(
        elapsed_ms < 250,
        "proof-sync gate must stay sub-250ms, took {elapsed_ms} ms"
    );
}

#[test]
fn negative_control_1_tampered_http1_lean_byte_rejected() {
    let dir = clone_sync_sandbox("tamper-http1-lean");
    let path = dir.join("verification/gpu-lower/proofs/NobleFullParserRefinement.lean");
    let orig = fs::read_to_string(&path).expect("read");
    let mutated = orig.replacen("0x53,", "0x54,", 1);
    assert_ne!(orig, mutated);
    fs::write(&path, mutated).expect("write");

    let err = check_proof_sync_gate(&dir).expect_err("1-byte Lean tamper must fail closed");
    cleanup(&dir);
    assert!(
        err.contains("E_PROOF_SYNC_DRIFT") && err.contains("http1ShippedBytes"),
        "unexpected error: {err}"
    );
}

#[test]
fn negative_control_2_tampered_composed_root_lean_byte_rejected() {
    let dir = clone_sync_sandbox("tamper-composed-lean");
    let path = dir.join("verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean");
    let orig = fs::read_to_string(&path).expect("read");
    let mutated = orig.replacen(
        "[0x53, 0x41, 0x54,",
        "[0x52, 0x41, 0x54,",
        1,
    );
    assert_ne!(orig, mutated);
    fs::write(&path, mutated).expect("write");

    let err = check_proof_sync_gate(&dir).expect_err("1-byte composed root tamper must fail closed");
    cleanup(&dir);
    assert!(
        err.contains("E_PROOF_SYNC_DRIFT") && err.contains("osStepRootNvmeAuthImageChunks"),
        "unexpected error: {err}"
    );
}

#[test]
fn negative_control_3_tampered_nssa_kernel_source_rejected() {
    let dir = clone_sync_sandbox("tamper-nssa");
    let path = dir.join("kernels/parse/http1_req_parse.nssa");
    let mut text = fs::read_to_string(&path).expect("read");
    text.push_str("\n// drifted source edit\n");
    fs::write(&path, text).expect("write");

    let err = check_proof_sync_gate(&dir).expect_err("drifted .nssa source must fail closed");
    cleanup(&dir);
    assert!(
        err.contains("E_PROOF_SYNC_DRIFT") && err.contains("http1_req_parse.nssa"),
        "unexpected error: {err}"
    );
}

#[test]
fn negative_control_4_tampered_avx2_lean_byte_rejected() {
    let dir = clone_sync_sandbox("tamper-avx2-lean");
    let path = dir.join("verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean");
    let orig = fs::read_to_string(&path).expect("read");
    let mutated = orig.replacen("72, 184, 212,", "72, 184, 213,", 1);
    assert_ne!(orig, mutated);
    fs::write(&path, mutated).expect("write");

    let err = check_proof_sync_gate(&dir).expect_err("1-byte AVX2 Lean tamper must fail closed");
    cleanup(&dir);
    assert!(
        err.contains("E_PROOF_SYNC_DRIFT") && err.contains("literal_find_avx2"),
        "unexpected error: {err}"
    );
}
