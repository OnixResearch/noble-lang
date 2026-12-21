#![forbid(unsafe_code)]
//! End-to-End CLI Tests for `noble-iroh-store rsi-market-hotswap`.

use std::path::PathBuf;
use std::process::Command;

struct ScopedTempDir(PathBuf);

impl ScopedTempDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "noble-iroh-rsi-cli-e2e-{tag}-{}",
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

fn locate_noble_iroh_store_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_noble-iroh-store") {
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
    let candidate = target_profile_dir.join("noble-iroh-store");
    if candidate.is_file() {
        return candidate;
    }
    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| std::ffi::OsString::from("cargo"));
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let status = Command::new(cargo_bin)
        .args(["--offline", "build", "--manifest-path"])
        .arg(&manifest)
        .args(["--bin", "noble-iroh-store"])
        .status()
        .expect("build noble-iroh-store binary");
    assert!(
        status.success(),
        "cargo build --bin noble-iroh-store must succeed"
    );
    assert!(
        candidate.is_file(),
        "compiled noble-iroh-store binary missing at {}",
        candidate.display()
    );
    candidate
}

#[test]
fn noble_iroh_store_rsi_market_hotswap_cli_json_and_out_e2e() {
    let bin = locate_noble_iroh_store_bin();
    let tmp = ScopedTempDir::new("market-hotswap");
    let out_file = tmp.path().join("iroh_rsi_market_receipt.json");

    let output = Command::new(&bin)
        .args(["rsi-market-hotswap", "--json", "--out"])
        .arg(&out_file)
        .output()
        .expect("run noble-iroh-store rsi-market-hotswap");

    assert!(
        output.status.success(),
        "noble-iroh-store rsi-market-hotswap failed (status={:?}):\nstdout: {}\nstderr: {}",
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
    assert_eq!(val["schema"], "noble-iroh-store-rsi-market-hotswap-cli/v1");
    assert_eq!(val["gen_trace"], serde_json::json!([1, 2, 3]));
    assert_eq!(val["gen_trace_str"], "1->2->3");
    assert_eq!(val["rx_leaks"], 0);
    assert_eq!(val["active_rx_region_count"], 1);
    assert_eq!(val["revoked_rx_region_count"], 2);

    // Late-binding distinct hardware profile resolution
    assert_ne!(
        val["late_binding"]["zen5_avx512_artifact_blake3"],
        val["late_binding"]["x86_64_scalar_artifact_blake3"]
    );
    assert_eq!(val["late_binding"]["zen5_avx512_failed_over"], false);

    // All 9 adversarial / negative controls rejected fail-closed!
    let rej = &val["adversarial_rejections"];
    assert_eq!(rej["r3_attack_bao_tamper"], "E_BAO_ROOT_MISMATCH");
    assert_eq!(
        rej["r3_attack_swapped_code"],
        "E_NPKG_V3_CODE_BINDING_MISMATCH"
    );
    assert_eq!(
        rej["r3_attack_sabotaged_semantics"],
        "E_NPKG_V3_MEANING_CLOSURE_MISMATCH"
    );
    assert_eq!(rej["r3_attack_dev_key"], "E_RELEASE_DEV_KEY_FORBIDDEN");
    assert_eq!(
        rej["r3_worse_pareto_regression"],
        "E_MARKET_NOT_STRICTLY_IMPROVING"
    );
    assert_eq!(rej["r3_attack_stack_widening"], "E_MARKET_STACK_WIDENED");
    assert_eq!(rej["r3_attack_sig_replay"], "E_FOUNDRY_SIGNATURE_REPLAY");
    assert_eq!(
        rej["r4_attack_forged_revocation"],
        "E_REVOCATION_SIG_INVALID"
    );
    assert_eq!(rej["r4_revoked_resubmit_blocked"], "E_NO_ADMITTED_IMPL");

    // Rollback & Market Report invariants
    let rb = &val["rollback_receipt"];
    assert_eq!(rb["previous_generation"], 2);
    assert_eq!(rb["new_generation"], 3);
    assert_eq!(rb["active_rx_region_count"], 1);
    assert_eq!(rb["revoked_rx_region_count"], 2);
    assert_eq!(rb["failed_over"], true);
    assert_eq!(rb["revoked_candidates_skipped"], 1);

    let rep = &val["market_report"];
    assert_eq!(rep["active_generation"], 3);
    assert_eq!(rep["active_rx_region_count"], 1);
    assert_eq!(rep["revoked_rx_region_count"], 2);
    assert_eq!(rep["installed_or_swapped_count"], 2);
    assert_eq!(rep["rejected_count"], 8);
    assert_eq!(rep["rollbacks_count"], 1);
    assert_eq!(
        rep["report_blake3"].as_str().expect("report_blake3").len(),
        64
    );
    assert_eq!(
        val["receipt_blake3"].as_str().expect("receipt_blake3").len(),
        64
    );

    // Negative control: unknown flag must fail closed!
    let bad = Command::new(&bin)
        .args(["rsi-market-hotswap", "--bogus-flag"])
        .output()
        .expect("run invalid flag");
    assert!(!bad.status.success(), "unknown flag must fail closed");
}
