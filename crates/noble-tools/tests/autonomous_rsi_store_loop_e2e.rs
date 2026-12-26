#![forbid(unsafe_code)]
//! E2E Tests for the Closed Autonomous Verified Store-Optimization Loop
//! (`noble store optimize-loop` + ChaosControl DST Pre-Falsification + Lean 4.35 `.npkg` v3
//! + Stage-0 Admission + Live Atomic W^X Hot-Swap on x86-64 Silicon).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_embed::stage1_store_boot::Stage1TcbRole;
use noble_tools::rsi_store_loop::{
    parse_stage1_tcb_role, run_autonomous_rsi_store_loop, verify_autonomous_rsi_receipt_blake3,
    AutonomousRsiLoopConfig, AutonomousRsiLoopReceipt, AUTONOMOUS_RSI_LOOP_SCHEMA_V1,
    MIN_RSI_DST_VECTOR_COUNT,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn fresh_temp_store_dir(tag: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!(
        "noble-autonomous-rsi-loop-e2e-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp store dir");
    dir
}

#[test]
fn autonomous_rsi_store_loop_cic_policy_gate_closed_loop_with_mutant_kill() {
    let root = repo_root();
    let kernel_path = root.join("kernels/verify/tcb_cic_policy_gate.nssa");
    let store_dir = fresh_temp_store_dir("cic-policy-gate");

    let mut cfg = AutonomousRsiLoopConfig::new(
        kernel_path.clone(),
        Stage1TcbRole::CicPolicyGate,
        store_dir.clone(),
    );
    cfg.inject_mutant = true;

    let receipt =
        run_autonomous_rsi_store_loop(&cfg).expect("closed autonomous RSI loop on cic_policy_gate");

    // 1. Receipt schema & cryptographic self-digest integrity.
    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert_eq!(receipt.role, "cic_policy_gate");
    assert_eq!(receipt.symbol_name, "cic_policy_gate_exec");
    assert_eq!(receipt.kernel_fn_name, "tcb_cic_policy_gate");
    assert!(
        verify_autonomous_rsi_receipt_blake3(&receipt),
        "receipt_blake3 self-check must pass"
    );

    // 2. Spec/Impl separation: spec_id is strictly immutable across the loop.
    assert!(receipt.spec_id_preserved);
    assert_eq!(receipt.spec_id, receipt.spec_id_before);
    assert_eq!(receipt.spec_id_before, receipt.spec_id_after);
    assert_eq!(receipt.spec_id.len(), 64);

    // 3. ChaosControl DST pre-falsifier killed the hostile mutant BEFORE Lean 4.35.
    assert!(receipt.dst_mutant_injected);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert!(
        receipt.dst_mutant_kill_us < 50_000,
        "ChaosControl DST mutant kill must be < 50 ms (got {} us)",
        receipt.dst_mutant_kill_us
    );
    let mutant_verdict = receipt
        .dst_mutant_verdict
        .as_ref()
        .expect("mutant verdict present");
    assert!(mutant_verdict.dst_falsified);
    assert!(!mutant_verdict.lean_invoked);
    let cx = mutant_verdict
        .counterexample
        .as_ref()
        .expect("shrunk counterexample witness present");
    assert_eq!(cx.shrunk_vector_count, 1);
    assert!(cx.original_vector_count >= MIN_RSI_DST_VECTOR_COUNT);
    assert_ne!(cx.expected_rc, cx.actual_rc);
    assert_eq!(cx.counterexample_blake3.len(), 64);

    // 4. Valid optimized regalloc candidate survived >= 128 DST vectors and invoked Lean 4.35.
    assert!(!receipt.dst_candidate_verdict.dst_falsified);
    assert!(receipt.dst_candidate_verdict.lean_invoked);
    assert!(receipt.dst_vectors_passed >= MIN_RSI_DST_VECTOR_COUNT);
    assert!(receipt.pareto_improved);
    assert!(
        receipt.candidate_code_bytes < receipt.baseline_code_bytes,
        "regalloc ({} B) should strictly shrink baseline ({} B)",
        receipt.candidate_code_bytes,
        receipt.baseline_code_bytes
    );
    assert_eq!(
        receipt.code_bytes_saved,
        receipt.baseline_code_bytes - receipt.candidate_code_bytes
    );
    assert_ne!(receipt.baseline_npkg_blake3, receipt.candidate_npkg_blake3);
    assert_ne!(
        receipt.baseline_exec_text_blake3,
        receipt.candidate_exec_text_blake3
    );

    // 5. CAS store blobs and persisted receipt exist on disk with exact BLAKE3 digests.
    let base_blob = Path::new(&receipt.store_baseline_npkg_path);
    let cand_blob = Path::new(&receipt.store_candidate_npkg_path);
    assert!(base_blob.is_file());
    assert!(cand_blob.is_file());
    let base_disk_b3 = blake3::hash(&fs::read(base_blob).expect("read baseline blob"))
        .to_hex()
        .to_string();
    let cand_disk_b3 = blake3::hash(&fs::read(cand_blob).expect("read candidate blob"))
        .to_hex()
        .to_string();
    assert_eq!(base_disk_b3, receipt.baseline_npkg_blake3);
    assert_eq!(cand_disk_b3, receipt.candidate_npkg_blake3);

    // 6. Live atomic W^X hot-swap Gen 1 -> Gen 2 + Gen 1 RX revocation + live silicon parity.
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert_eq!(receipt.active_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.revoked_rx_regions_after_hotswap, 1);
    assert_eq!(receipt.gen1_live_vectors_verified, 16);
    assert_eq!(receipt.gen2_live_vectors_verified, 16);

    let persisted_receipt_path = store_dir
        .join("receipts")
        .join(format!("{}.json", receipt.spec_id));
    assert!(persisted_receipt_path.is_file());

    eprintln!(
        "CIC_POLICY_GATE RSI LOOP: baseline={} B -> regalloc={} B (saved={} B), stack={} B -> {} B, mutant_kill={} us (shrunk {} -> {}), gen {} -> {} revoked={}",
        receipt.baseline_code_bytes,
        receipt.candidate_code_bytes,
        receipt.code_bytes_saved,
        receipt.baseline_stack_bound_bytes,
        receipt.candidate_stack_bound_bytes,
        receipt.dst_mutant_kill_us,
        cx.original_vector_count,
        cx.shrunk_vector_count,
        receipt.hotswap_old_generation,
        receipt.hotswap_new_generation,
        receipt.old_generation_revoked
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn autonomous_rsi_store_loop_nssa_definit_gate_generality() {
    let root = repo_root();
    let kernel_path = root.join("kernels/verify/tcb_nssa_definit_gate.nssa");
    let store_dir = fresh_temp_store_dir("nssa-definit-gate");

    let mut cfg = AutonomousRsiLoopConfig::new(
        kernel_path,
        Stage1TcbRole::NssaDefInitGate,
        store_dir.clone(),
    );
    cfg.inject_mutant = true;

    let receipt = run_autonomous_rsi_store_loop(&cfg)
        .expect("closed autonomous RSI loop on nssa_definit_gate");

    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert_eq!(receipt.role, "nssa_definit_gate");
    assert!(receipt.spec_id_preserved);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert!(receipt.dst_vectors_passed >= MIN_RSI_DST_VECTOR_COUNT);
    assert!(receipt.pareto_improved);
    assert!(receipt.code_bytes_saved > 0);
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert!(verify_autonomous_rsi_receipt_blake3(&receipt));

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn noble_cli_store_optimize_loop_json_roundtrip_and_fail_closed_role() {
    let root = repo_root();
    let noble_bin = PathBuf::from(env!("CARGO_BIN_EXE_noble"));
    let kernel_path = root.join("kernels/verify/tcb_cic_policy_gate.nssa");
    let store_dir = fresh_temp_store_dir("cli-roundtrip");

    // 1. Valid CLI round-trip with `--inject-mutant --json`.
    let out = Command::new(&noble_bin)
        .args([
            "store",
            "optimize-loop",
            "--kernel",
            kernel_path.to_str().expect("kernel path utf8"),
            "--role",
            "cic_policy_gate",
            "--store-dir",
            store_dir.to_str().expect("store dir utf8"),
            "--inject-mutant",
            "--json",
        ])
        .output()
        .expect("spawn noble store optimize-loop");
    assert!(
        out.status.success(),
        "noble store optimize-loop failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt: AutonomousRsiLoopReceipt = serde_json::from_slice(&out.stdout)
        .expect("parse noble-autonomous-rsi-loop/v1 JSON receipt");
    assert_eq!(receipt.schema, AUTONOMOUS_RSI_LOOP_SCHEMA_V1);
    assert!(receipt.spec_id_preserved);
    assert!(receipt.dst_mutant_killed);
    assert!(receipt.dst_mutant_lean_skipped);
    assert_eq!(receipt.dst_shrunk_counterexample_len, 1);
    assert_eq!(receipt.hotswap_old_generation, 1);
    assert_eq!(receipt.hotswap_new_generation, 2);
    assert!(receipt.old_generation_revoked);
    assert!(receipt.pareto_improved);
    assert!(receipt.code_bytes_saved > 0);
    assert!(verify_autonomous_rsi_receipt_blake3(&receipt));

    // 2. Fail-closed CLI check on unknown `--role`.
    let bad_out = Command::new(&noble_bin)
        .args([
            "store",
            "optimize-loop",
            "--kernel",
            kernel_path.to_str().expect("kernel path utf8"),
            "--role",
            "nonexistent_role",
            "--store-dir",
            store_dir.to_str().expect("store dir utf8"),
        ])
        .output()
        .expect("spawn noble store optimize-loop bad role");
    assert!(!bad_out.status.success(), "unknown role must fail closed");
    assert!(
        parse_stage1_tcb_role("nonexistent_role").is_err(),
        "parse_stage1_tcb_role must reject unknown roles"
    );

    let _ = fs::remove_dir_all(&store_dir);
}
