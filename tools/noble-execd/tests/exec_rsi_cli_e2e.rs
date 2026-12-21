#![forbid(unsafe_code)]
#![cfg(feature = "posix-host")]
//! End-to-End CLI Tests for `noble-exec rsi-eval` and `noble-exec snapshot-clone-probe`.

use std::path::PathBuf;
use std::process::Command;

struct ScopedTempDir(PathBuf);

impl ScopedTempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "noble-exec-rsi-cli-e2e-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for ScopedTempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn locate_noble_exec_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_noble-exec") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return pb;
        }
    }
    let cur = std::env::current_exe().expect("current_exe");
    let target_profile_dir = cur
        .parent()
        .and_then(|p| p.parent())
        .expect("target/<profile> dir");
    let candidate = target_profile_dir.join("noble-exec");
    if candidate.is_file() {
        return candidate;
    }
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| std::ffi::OsString::from("cargo"));
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let status = Command::new(cargo_bin)
        .args(["--offline", "build", "--manifest-path"])
        .arg(&manifest)
        .args(["--bin", "noble-exec"])
        .status()
        .expect("build noble-exec binary");
    assert!(status.success(), "cargo build --bin noble-exec must succeed");
    assert!(
        candidate.is_file(),
        "compiled noble-exec binary missing at {}",
        candidate.display()
    );
    candidate
}

#[test]
fn noble_exec_rsi_eval_cli_json_and_out_e2e() {
    let bin = locate_noble_exec_bin();
    let tmp = ScopedTempDir::new("rsi-eval");
    let out_file = tmp.path().join("rsi_eval_receipt.json");

    let output = Command::new(&bin)
        .args(["rsi-eval", "--rounds", "2", "--json", "--out"])
        .arg(&out_file)
        .output()
        .expect("run noble-exec rsi-eval");

    assert!(
        output.status.success(),
        "noble-exec rsi-eval failed (status={:?}):\nstdout: {}\nstderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout_str = String::from_utf8(output.stdout).expect("stdout utf8");
    let file_str = std::fs::read_to_string(&out_file).expect("read --out file");
    assert_eq!(
        stdout_str.trim(),
        file_str.trim(),
        "--json stdout and --out file must match identically"
    );

    let val: serde_json::Value = serde_json::from_str(&stdout_str).expect("valid JSON receipt");
    assert_eq!(val["schema"], "noble-exec-rsi-eval-cli/v1");
    assert_eq!(val["rounds"], 2);
    assert_eq!(val["top_winner_label"], "avx512_pareto_winner");
    assert_eq!(val["tournament_report"]["total_candidates"], 8);
    assert_eq!(val["tournament_report"]["admitted_count"], 3);
    assert_eq!(val["tournament_report"]["rejected_count"], 5);
    assert_eq!(val["round_summaries"].as_array().expect("rounds").len(), 2);
    assert!(val["warm_hits_total"].as_u64().expect("warm_hits") > 0);
    assert_eq!(val["cold_admissions_total"], 4);
    assert_eq!(
        val["round_summaries"][0]["cold_admissions_total"],
        val["round_summaries"][1]["cold_admissions_total"],
        "warm round 2 must incur zero additional cold admissions"
    );
    assert!(
        val["round_summaries"][1]["warm_hits_total"]
            .as_u64()
            .expect("r2 warm_hits")
            > val["round_summaries"][0]["warm_hits_total"]
                .as_u64()
                .expect("r1 warm_hits"),
        "warm round 2 must increment warm_hits_total"
    );

    // Adversarial fail-closed controls
    let rejections = &val["adversarial_rejections"];
    assert_eq!(rejections["attack_1bit_tampered"], "E_EVAL_PAYLOAD_TAMPERED");
    assert_eq!(
        rejections["attack_swapped_code"],
        "E_NPKG_V3_CODE_BINDING_MISMATCH"
    );
    assert_eq!(
        rejections["attack_sabotaged_semantics"],
        "E_NPKG_V3_MEANING_CLOSURE_MISMATCH"
    );
    assert_eq!(
        rejections["attack_wrong_spec_id"],
        "E_RSI_EVAL_SPEC_ID_MISMATCH"
    );
    assert_eq!(rejections["attack_dev_key"], "E_EVAL_DEV_KEY_FORBIDDEN");

    // Multi-tenant shared RX dedup + disjoint PKU domains
    let dedup = &val["tenant_dedup"];
    assert_eq!(dedup["tenant_count"], 12);
    assert_eq!(dedup["unique_rx_mappings"], 1);
    assert_eq!(dedup["pku_isolated_domains"], 12);
    assert_eq!(dedup["pku_controller_domain_count"], 12);
    assert_eq!(dedup["pku_cross_tenant_denials_verified"], 24);
    assert_eq!(dedup["pku_monotonic_attenuations_verified"], 12);

    // Live SP 800-208 LMS revocation failover
    let rev = &val["revocation_failover"];
    assert_eq!(
        rev["forged_revocation_error"],
        "E_EVAL_REVOCATION_SIG_INVALID"
    );
    assert_eq!(rev["revoked_winner_retry_error"], "E_EVAL_REVOKED");
    assert_eq!(rev["revoked_winner_retry_exec_calls"], 0);
    assert_eq!(rev["failover_selected_label"], "avx2_superopt");
    assert_eq!(rev["failover_failed_over"], true);
    assert_eq!(rev["failover_revoked_candidates_skipped"], 1);
    assert_eq!(rev["all_revoked_error"], "E_EVAL_REVOKED");
    assert_eq!(rev["all_revoked_exec_calls"], 0);

    let digest = val["receipt_blake3"].as_str().expect("receipt_blake3");
    assert_eq!(digest.len(), 64);

    // Negative control: --rounds 0 must fail closed!
    let bad = Command::new(&bin)
        .args(["rsi-eval", "--rounds", "0"])
        .output()
        .expect("run invalid rounds");
    assert!(!bad.status.success(), "--rounds 0 must fail closed");
}

#[test]
fn noble_exec_snapshot_clone_probe_cli_json_and_out_e2e() {
    let bin = locate_noble_exec_bin();
    let tmp = ScopedTempDir::new("snapshot-probe");
    let out_file = tmp.path().join("snapshot_probe.json");

    let output = Command::new(&bin)
        .args(["snapshot-clone-probe", "--json", "--out"])
        .arg(&out_file)
        .output()
        .expect("run noble-exec snapshot-clone-probe");

    assert!(
        output.status.success(),
        "noble-exec snapshot-clone-probe failed (status={:?}):\nstdout: {}\nstderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout_str = String::from_utf8(output.stdout).expect("stdout utf8");
    let file_str = std::fs::read_to_string(&out_file).expect("read --out file");
    assert_eq!(
        stdout_str.trim(),
        file_str.trim(),
        "--json stdout and --out file must match identically"
    );

    let val: serde_json::Value = serde_json::from_str(&stdout_str).expect("valid JSON probe");
    assert_eq!(val["schema"], "noble-exec-snapshot-clone-probe/v1");
    assert_eq!(val["non_destructive"], true);
    assert_eq!(val["host_vms_disturbed"], false);
    assert_eq!(
        val["snapshot_bench_schema"],
        "noble-microvm-snapshot-clone-bench/v1"
    );
    assert_eq!(val["vm_memory_mib"], 128);
    assert_eq!(val["preferred_memory_restore_mode"], "copyonwrite");
    assert_eq!(val["orphan_pid_check_clean"], true);
    assert_eq!(val["pvh_boot_layout"]["expected_elf_bytes"], 73_728);
    assert_eq!(val["pvh_boot_layout"]["active_exec_count"], 2);

    let required_files = val["required_snapshot_files"]
        .as_array()
        .expect("required_snapshot_files");
    assert_eq!(required_files.len(), 3);
    assert!(required_files.iter().any(|f| f == "config.json"));
    assert!(required_files.iter().any(|f| f == "state.json"));
    assert!(required_files.iter().any(|f| f == "memory-ranges"));

    let err_codes = val["fail_closed_error_codes"]
        .as_array()
        .expect("fail_closed_error_codes");
    assert!(err_codes.iter().any(|c| c == "E_SNAPSHOT_TAMPER"));

    let digest = val["probe_blake3"].as_str().expect("probe_blake3");
    assert_eq!(digest.len(), 64);
}
