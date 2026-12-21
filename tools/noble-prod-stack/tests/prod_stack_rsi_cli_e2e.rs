#![forbid(unsafe_code)]
//! End-to-End CLI Tests for `noble-prod-stack rsi-hotswap-demo`.

use std::path::PathBuf;
use std::process::Command;

struct ScopedTempDir(PathBuf);

impl ScopedTempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "noble-prod-stack-rsi-cli-e2e-{tag}-{}",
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

fn locate_noble_prod_stack_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_noble-prod-stack") {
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
    let candidate = target_profile_dir.join("noble-prod-stack");
    if candidate.is_file() {
        return candidate;
    }
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| std::ffi::OsString::from("cargo"));
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let status = Command::new(cargo_bin)
        .args(["--offline", "build", "--manifest-path"])
        .arg(&manifest)
        .args(["--bin", "noble-prod-stack"])
        .status()
        .expect("build noble-prod-stack binary");
    assert!(
        status.success(),
        "cargo build --bin noble-prod-stack must succeed"
    );
    assert!(
        candidate.is_file(),
        "compiled noble-prod-stack binary missing at {}",
        candidate.display()
    );
    candidate
}

#[test]
fn noble_prod_stack_rsi_hotswap_demo_cli_json_and_out_e2e() {
    let bin = locate_noble_prod_stack_bin();
    let tmp = ScopedTempDir::new("rsi-demo");
    let out_file = tmp.path().join("prod_stack_rsi_demo.json");

    let output = Command::new(&bin)
        .args(["rsi-hotswap-demo", "--json", "--out"])
        .arg(&out_file)
        .output()
        .expect("run noble-prod-stack rsi-hotswap-demo");

    assert!(
        output.status.success(),
        "noble-prod-stack rsi-hotswap-demo failed (status={:?}):\nstdout: {}\nstderr: {}",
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
    assert_eq!(val["schema"], "noble-prod-stack-rsi-hotswap-demo/v1");
    assert_eq!(val["gen_trace"], serde_json::json!([1, 2, 3]));
    assert_eq!(val["gen_trace_str"], "1->2->3");
    assert_eq!(val["behavioral_parity_100pct"], true);
    assert_eq!(val["x86_64_symbol_slice_parity_100pct"], true);

    let c1_bytes = val["baseline_candidate"]["exec_text_bytes"]
        .as_u64()
        .expect("c1 bytes");
    let c2_bytes = val["pareto_winner_candidate"]["exec_text_bytes"]
        .as_u64()
        .expect("c2 bytes");
    assert!(
        c2_bytes < c1_bytes,
        "Pareto winner ({c2_bytes} B) must be strictly smaller than baseline ({c1_bytes} B)"
    );
    assert_ne!(
        val["baseline_candidate"]["artifact_blake3"],
        val["pareto_winner_candidate"]["artifact_blake3"]
    );

    // Fail-closed adversarial & revocation controls
    let rej = &val["adversarial_rejections"];
    assert_eq!(rej["worse_pareto"], "E_PROD_RSI_NOT_PARETO_IMPROVING");
    assert_eq!(rej["tampered_1bit"], "E_PROD_RSI_VERIFY_FAILED");
    assert_eq!(rej["wrong_signer"], "E_PROD_RSI_VERIFY_FAILED");
    assert_eq!(rej["wrong_spec"], "E_PROD_RSI_SPEC_ID_MISMATCH");
    assert_eq!(
        val["forged_revocation_error"],
        "E_PROD_RSI_REVOCATION_SIG_INVALID"
    );
    assert_eq!(val["revoked_winner_resubmit_error"], "E_PROD_RSI_REVOKED");
    assert_eq!(val["all_revoked_error"], "E_PROD_RSI_ALL_REVOKED");

    // Live SQLite v1 + PQ-Hybrid TLS 1.3 workload invariants
    let trace = &val["live_workload_trace"];
    assert_eq!(trace["sql_pk20_name"], "alice");
    assert_eq!(trace["sql_text_cmp_sign"], -1);
    assert_eq!(trace["sql_index_seek_count"], 2);
    assert_eq!(trace["sql_index_seek_sum"], 400);
    assert_eq!(trace["tls_encrypted_rpc_count"], 1);
    assert_eq!(trace["tls_tampered_mac_rc"], -403);
    assert_eq!(trace["tls_tampered_plaintext_all_zero"], true);
    assert!(trace["total_wasm_calls"].as_u64().expect("wasm calls") > 20);

    assert_eq!(
        val["receipt_blake3"].as_str().expect("receipt_blake3").len(),
        64
    );

    // Negative control: unknown flag must fail closed!
    let bad = Command::new(&bin)
        .args(["rsi-hotswap-demo", "--bogus-flag"])
        .output()
        .expect("run invalid flag");
    assert!(!bad.status.success(), "unknown flag must fail closed");
}
