#![forbid(unsafe_code)]
//! Live E2E Test Suite for `noble-bench-suite`:
//! 1. Runs all 4 reusable benchmark suites live (`nostd`, `dogfood-scan`, `sqlite-ca`, `ring`)
//!    with 100% bit-exact parity (`0` mismatches, `0` clobbers, `0` TCB violations).
//! 2. Verifies deterministic JSON serialization, Markdown table rendering, and exhaustive
//!    `receipt_blake3` integrity + tamper rejection.
//! 3. Verifies fail-closed regression detection (`E_BENCH_REGRESSION`) on a synthetic 50%
//!    slower candidate via BOTH `compare_reports` and the `noble-bench-suite compare` CLI,
//!    and verifies pass within tolerance.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_bench_suite::{
    compare_reports, compute_report_blake3, default_repo_root, render_markdown_report,
    run_bench_suite, verify_report_blake3, BenchSuiteReport, SuiteRunConfig, SuiteSelection,
    E_BENCH_REGRESSION, MIN_NOSTD_BENCH_CALLS, MIN_RING_BENCH_MESSAGES,
    REUSABLE_BENCH_COMPARE_SCHEMA, REUSABLE_BENCH_SUITE_SCHEMA,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TestTempDir {
    path: PathBuf,
}

impl TestTempDir {
    fn new(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!(
            "noble-bench-suite-e2e-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create test tempdir");
        Self { path }
    }
}

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn reusable_bench_suite_all_four_suites_live_and_regression_gate() {
    let repo_root = default_repo_root().expect("resolve repo root");
    let report = run_bench_suite(&repo_root, SuiteRunConfig::full(SuiteSelection::All))
        .expect("all 4 reusable benchmark suites must pass live");

    // Print Markdown report for audit / `--nocapture` visibility.
    let markdown = render_markdown_report(&report);
    println!("{markdown}");

    // 1. Top-level schema, parity, and exhaustive BLAKE3 receipt determinism.
    assert_eq!(report.schema, REUSABLE_BENCH_SUITE_SCHEMA);
    assert_eq!(report.suite_selection, "all");
    assert!(!report.git_commit.is_empty());
    assert!(report.all_parity_passed);
    assert_eq!(report.receipt_blake3.len(), 64);
    assert_eq!(compute_report_blake3(&report), report.receipt_blake3);
    verify_report_blake3(&report).expect("receipt_blake3 must verify cleanly");

    // Verify JSON round-trip preserves exact `receipt_blake3`.
    let json_text = serde_json::to_string_pretty(&report).expect("serialize BenchSuiteReport");
    let roundtrip: BenchSuiteReport =
        serde_json::from_str(&json_text).expect("deserialize BenchSuiteReport");
    assert_eq!(roundtrip.receipt_blake3, report.receipt_blake3);
    verify_report_blake3(&roundtrip).expect("round-tripped receipt_blake3 must verify");

    // Verify Markdown contains all 4 suite sections + receipt digest.
    assert!(markdown.contains("Suite 1"));
    assert!(markdown.contains("Suite 2"));
    assert!(markdown.contains("Suite 3a"));
    assert!(markdown.contains("Suite 3b"));
    assert!(markdown.contains("Suite 4"));
    assert!(markdown.contains(&report.receipt_blake3));

    // 2. Suite 1 assertions (`nostd` mechanical converter).
    let nostd = report
        .nostd_suite
        .as_ref()
        .expect("nostd_suite populated");
    assert!(nostd.parity_passed);
    assert_eq!(nostd.total_kernels, 7);
    assert_eq!(nostd.total_mismatches, 0);
    assert_eq!(nostd.total_clobbers, 0);
    assert!(nostd.calls_per_kernel >= MIN_NOSTD_BENCH_CALLS);
    for k in &nostd.kernels {
        assert!(k.parity_ok, "kernel {} failed parity", k.fn_name);
        assert_eq!(k.mismatches, 0);
        assert_eq!(k.clobbers, 0);
        assert!(k.x86_code_bytes > 0);
        assert!(k.bench_calls >= MIN_NOSTD_BENCH_CALLS);
        assert!(k.nssa_ns_per_call > 0.0);
        assert!(k.nssa_mcalls_per_sec > 0.0);
        assert!(k.rust_ns_per_call > 0.0);
    }

    // 3. Suite 2 assertions (dogfood TCB hygiene scanner).
    let df = report
        .dogfood_scan_suite
        .as_ref()
        .expect("dogfood_scan_suite populated");
    assert!(df.parity_passed);
    assert!(df.tcb_file_count >= 46);
    assert!(df.tcb_total_bytes > 2_000_000);
    assert_eq!(df.nssa_violations_found, 0);
    assert_eq!(df.rust_baseline_violations_found, 0);
    assert_eq!(df.parity_mismatches, 0);
    assert_eq!(df.abi_clobbers, 0);
    assert!(df.alpha_prep_idempotence_verified);
    assert!(df.nssa_hygiene_mb_per_sec > 0.0);
    assert!(df.nssa_alpha_prep_mb_per_sec > 0.0);
    assert!(df.rust_baseline_mb_per_sec > 0.0);

    // 4. Suite 3 assertions (NobleSQLite `.npkg` v3 + Dogfood CA store index).
    let sq = report
        .sqlite_ca_suite
        .as_ref()
        .expect("sqlite_ca_suite populated");
    assert!(sq.parity_passed);
    assert!(sq.sqlite_race.bench1_filter_sum.bit_exact_equal);
    assert!(sq.sqlite_race.bench2_btree_lookup.bit_exact_equal);
    assert!(sq.sqlite_race.bench3_varint_decode.bit_exact_equal);
    assert!(sq.sqlite_race.bench4_wal_checksum.bit_exact_equal);
    assert!(sq.sqlite_race.bench5_full_sql_engine.bit_exact_equal);
    assert!(!sq.dogfood_ca_index.admitted);
    assert!(!sq.dogfood_ca_index.spec_verified);
    assert!(sq.dogfood_ca_index.statement_bound);
    assert!(sq.dogfood_ca_index.live_replayed);
    assert_eq!(sq.dogfood_ca_index.integrity_status, "ok");
    assert!(sq.dogfood_ca_index.batch_insert_ops_per_sec > 0.0);
    assert!(sq.dogfood_ca_index.point_select_ns_per_op > 0.0);
    assert!(sq.dogfood_ca_index.range_agg_us > 0.0);

    // 5. Suite 4 assertions (Zero-VM-Exit Shared SPSC Ring).
    let ring = report.ring_suite.as_ref().expect("ring_suite populated");
    assert!(ring.parity_passed);
    assert!(ring.total_messages >= MIN_RING_BENCH_MESSAGES);
    assert_eq!(ring.mismatches, 0);
    assert!(ring.linear_ownership_audit_ok);
    assert!(ring.ns_per_msg > 0.0);
    assert!(ring.m_msgs_per_sec > 0.0);
    assert!(
        ring.vm_exits_saved_ratio > 0.90,
        "expected >90% VM exits saved by batching, got {:.4}",
        ring.vm_exits_saved_ratio
    );

    // 6. Tamper negative control: mutating any field invalidates `verify_report_blake3`.
    let mut tampered = report.clone();
    tampered.git_commit = "000000000000".to_string();
    assert!(
        verify_report_blake3(&tampered).is_err(),
        "tampered receipt must fail BLAKE3 verification"
    );

    // 7. Regression gate: within tolerance (+5% slower under 15% threshold) MUST PASS.
    let mut slight = report.clone();
    if let Some(ref mut n) = slight.nostd_suite {
        n.kernels[0].nssa_ns_per_call *= 1.05;
        n.kernels[0].nssa_mcalls_per_sec /= 1.05;
    }
    slight.receipt_blake3 = compute_report_blake3(&slight);
    let cmp_pass =
        compare_reports(&report, &slight, 15.0).expect("within-tolerance compare must succeed");
    assert_eq!(cmp_pass.schema, REUSABLE_BENCH_COMPARE_SCHEMA);
    assert!(cmp_pass.passed);
    assert!(cmp_pass.failed_metrics.is_empty());
    assert!(cmp_pass.error_code.is_none());
    assert!(cmp_pass.compared_metrics >= 25);

    // 8. Regression gate: synthetic 50% slower candidate MUST FAIL CLOSED with `E_BENCH_REGRESSION`.
    let mut regressed = report.clone();
    if let Some(ref mut n) = regressed.nostd_suite {
        n.kernels[0].nssa_ns_per_call *= 1.50;
        n.kernels[0].nssa_mcalls_per_sec /= 1.50;
    }
    if let Some(ref mut r) = regressed.ring_suite {
        r.ns_per_msg *= 1.50;
        r.m_msgs_per_sec /= 1.50;
    }
    regressed.receipt_blake3 = compute_report_blake3(&regressed);
    let cmp_fail =
        compare_reports(&report, &regressed, 15.0).expect("compare returns structured verdict");
    assert!(!cmp_fail.passed);
    assert_eq!(cmp_fail.error_code.as_deref(), Some(E_BENCH_REGRESSION));
    assert!(
        cmp_fail.failed_metrics.len() >= 4,
        "expected >= 4 regressed metrics, got {}",
        cmp_fail.failed_metrics.len()
    );

    // 9. CLI `noble-bench-suite compare` E2E verification (both PASS and fail-closed E_BENCH_REGRESSION).
    let bin = env!("CARGO_BIN_EXE_noble-bench-suite");
    let tmp = TestTempDir::new("cli-compare");
    let base_path = tmp.path.join("baseline.json");
    let slight_path = tmp.path.join("slight.json");
    let regressed_path = tmp.path.join("regressed.json");
    fs::write(&base_path, &json_text).expect("write baseline.json");
    fs::write(
        &slight_path,
        serde_json::to_string_pretty(&slight).expect("serialize slight"),
    )
    .expect("write slight.json");
    fs::write(
        &regressed_path,
        serde_json::to_string_pretty(&regressed).expect("serialize regressed"),
    )
    .expect("write regressed.json");

    let cli_pass = Command::new(bin)
        .args(["compare"])
        .arg(&base_path)
        .arg(&slight_path)
        .args(["--max-regression-pct", "15.0"])
        .output()
        .expect("run noble-bench-suite compare (pass)");
    assert!(
        cli_pass.status.success(),
        "CLI compare should pass within tolerance:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cli_pass.stdout),
        String::from_utf8_lossy(&cli_pass.stderr)
    );

    let cli_fail = Command::new(bin)
        .args(["compare"])
        .arg(&base_path)
        .arg(&regressed_path)
        .args(["--max-regression-pct", "15.0"])
        .output()
        .expect("run noble-bench-suite compare (fail-closed)");
    assert!(
        !cli_fail.status.success(),
        "CLI compare MUST exit non-zero on 50% regression"
    );
    let fail_stderr = String::from_utf8_lossy(&cli_fail.stderr);
    assert!(
        fail_stderr.contains(E_BENCH_REGRESSION),
        "CLI compare stderr must report {E_BENCH_REGRESSION}, got:\n{fail_stderr}"
    );
}
