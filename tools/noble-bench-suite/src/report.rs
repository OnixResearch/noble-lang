//! Deterministic JSON Receipt, Exhaustive BLAKE3 Hashing, Markdown Renderer, and
//! Fail-Closed Baseline Regression Gate (`E_BENCH_REGRESSION`).
//!
//! Security & Structural Invariants:
//! - ZERO `..` struct wildcards in `compute_report_blake3` or any helper: adding any field
//!   to `BenchSuiteReport` or any nested struct is an immediate compile error until bound!
//! - Canonicalizes IEEE-754 `-0.0` -> `+0.0` before hashing `.to_bits().to_le_bytes()`.
//! - Fail-closed baseline comparison: rejects schema mismatch, failed parity, negative/NaN
//!   threshold, empty comparable metric set, or any metric regressing past `max_regression_pct`
//!   with canonical error code `E_BENCH_REGRESSION`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use noble_sqlite_bench::compute_receipt_digest;
use serde::{Deserialize, Serialize};

use crate::dogfood_scan_bench::DogfoodScanBenchReport;
use crate::nostd_bench::{NostdBenchReport, NostdKernelBenchEntry};
use crate::sqlite_ca_bench::{DogfoodCaIndexBenchMetrics, SqliteCaBenchReport};
use crate::{BenchSuiteError, SharedRingBenchReport};

/// Canonical JSON schema identifier for reusable benchmark suite receipts.
pub const REUSABLE_BENCH_SUITE_SCHEMA: &str = "noble-reusable-bench-suite/v1";

/// Canonical JSON schema identifier for baseline comparison reports.
pub const REUSABLE_BENCH_COMPARE_SCHEMA: &str = "noble-reusable-bench-compare/v1";

/// Domain separator for [`compute_report_blake3`].
pub const REUSABLE_BENCH_SUITE_DIGEST_DOMAIN: &[u8] = b"noble-reusable-bench-suite-receipt/v1\0";

/// Canonical fail-closed error code when a benchmark regresses past `--max-regression-pct`.
pub const E_BENCH_REGRESSION: &str = "E_BENCH_REGRESSION";

/// Complete content-addressed benchmark suite receipt.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BenchSuiteReport {
    pub schema: String,
    pub git_commit: String,
    pub cpu_model: String,
    pub compiler_version: String,
    pub suite_selection: String,
    pub nostd_suite: Option<NostdBenchReport>,
    pub dogfood_scan_suite: Option<DogfoodScanBenchReport>,
    pub sqlite_ca_suite: Option<SqliteCaBenchReport>,
    pub ring_suite: Option<SharedRingBenchReport>,
    pub all_parity_passed: bool,
    pub receipt_blake3: String,
}

/// Optimization direction for a benchmark metric.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MetricDirection {
    LowerIsBetter,
    HigherIsBetter,
}

/// Per-metric regression delta between a baseline receipt and a current receipt.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegressionMetricDelta {
    pub metric_id: String,
    pub direction: MetricDirection,
    pub baseline_value: f64,
    pub current_value: f64,
    /// Signed regression percentage (`> 0.0` means slower/worse; `< 0.0` means faster/better).
    pub regression_pct: f64,
    pub regressed: bool,
}

/// Structured fail-closed comparison result between two [`BenchSuiteReport`] receipts.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComparisonReport {
    pub schema: String,
    pub max_regression_pct: f64,
    pub baseline_receipt_blake3: String,
    pub current_receipt_blake3: String,
    pub compared_metrics: usize,
    pub failed_metrics: Vec<RegressionMetricDelta>,
    pub all_deltas: Vec<RegressionMetricDelta>,
    pub passed: bool,
    pub error_code: Option<String>,
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_u64(h: &mut blake3::Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}

fn hash_i64(h: &mut blake3::Hasher, v: i64) {
    h.update(&v.to_le_bytes());
}

fn hash_usize(h: &mut blake3::Hasher, v: usize) {
    h.update(&(v as u64).to_le_bytes());
}

fn hash_u32(h: &mut blake3::Hasher, v: u32) {
    h.update(&v.to_le_bytes());
}

fn hash_bool(h: &mut blake3::Hasher, v: bool) {
    h.update(&[u8::from(v)]);
}

fn hash_f64(h: &mut blake3::Hasher, v: f64) {
    let norm = if v == 0.0 { 0.0_f64 } else { v };
    h.update(&norm.to_bits().to_le_bytes());
}

fn hash_nostd_kernel_entry(h: &mut blake3::Hasher, entry: &NostdKernelBenchEntry) {
    let NostdKernelBenchEntry {
        fn_name,
        source_file,
        ssa_blake3,
        x86_code_bytes,
        x86_blake3,
        static_stack_bound_bytes,
        parity_vectors,
        mismatches,
        clobbers,
        bench_calls,
        nssa_ns_per_call,
        nssa_mcalls_per_sec,
        rust_ns_per_call,
        rust_mcalls_per_sec,
        nssa_vs_rust_ratio,
        checksum_u64,
        parity_ok,
    } = entry;
    hash_str(h, fn_name);
    hash_str(h, source_file);
    hash_str(h, ssa_blake3);
    hash_usize(h, *x86_code_bytes);
    hash_str(h, x86_blake3);
    hash_usize(h, *static_stack_bound_bytes);
    hash_u64(h, *parity_vectors);
    hash_u64(h, *mismatches);
    hash_u64(h, *clobbers);
    hash_u64(h, *bench_calls);
    hash_f64(h, *nssa_ns_per_call);
    hash_f64(h, *nssa_mcalls_per_sec);
    hash_f64(h, *rust_ns_per_call);
    hash_f64(h, *rust_mcalls_per_sec);
    hash_f64(h, *nssa_vs_rust_ratio);
    hash_u64(h, *checksum_u64);
    hash_bool(h, *parity_ok);
}

fn hash_nostd_suite(h: &mut blake3::Hasher, suite: &NostdBenchReport) {
    let NostdBenchReport {
        calls_per_kernel,
        total_kernels,
        total_parity_vectors,
        total_mismatches,
        total_clobbers,
        total_x86_code_bytes,
        parity_passed,
        kernels,
    } = suite;
    hash_u64(h, *calls_per_kernel);
    hash_usize(h, *total_kernels);
    hash_u64(h, *total_parity_vectors);
    hash_u64(h, *total_mismatches);
    hash_u64(h, *total_clobbers);
    hash_usize(h, *total_x86_code_bytes);
    hash_bool(h, *parity_passed);
    hash_usize(h, kernels.len());
    for entry in kernels {
        hash_nostd_kernel_entry(h, entry);
    }
}

fn hash_dogfood_scan_suite(h: &mut blake3::Hasher, suite: &DogfoodScanBenchReport) {
    let DogfoodScanBenchReport {
        tcb_file_count,
        tcb_chunk_count,
        tcb_total_bytes,
        warmup_iters,
        measured_iters,
        hygiene_code_bytes,
        hygiene_code_blake3,
        alpha_prep_code_bytes,
        alpha_prep_code_blake3,
        nssa_violations_found,
        rust_baseline_violations_found,
        parity_mismatches,
        abi_clobbers,
        alpha_prep_idempotence_verified,
        nssa_hygiene_ms_per_full_scan,
        nssa_hygiene_mb_per_sec,
        nssa_alpha_prep_ms_per_full_scan,
        nssa_alpha_prep_mb_per_sec,
        rust_baseline_ms_per_full_scan,
        rust_baseline_mb_per_sec,
        hygiene_speedup_vs_rust_baseline,
        parity_passed,
    } = suite;
    hash_usize(h, *tcb_file_count);
    hash_usize(h, *tcb_chunk_count);
    hash_u64(h, *tcb_total_bytes);
    hash_u32(h, *warmup_iters);
    hash_u32(h, *measured_iters);
    hash_usize(h, *hygiene_code_bytes);
    hash_str(h, hygiene_code_blake3);
    hash_usize(h, *alpha_prep_code_bytes);
    hash_str(h, alpha_prep_code_blake3);
    hash_u64(h, *nssa_violations_found);
    hash_u64(h, *rust_baseline_violations_found);
    hash_u64(h, *parity_mismatches);
    hash_u64(h, *abi_clobbers);
    hash_bool(h, *alpha_prep_idempotence_verified);
    hash_f64(h, *nssa_hygiene_ms_per_full_scan);
    hash_f64(h, *nssa_hygiene_mb_per_sec);
    hash_f64(h, *nssa_alpha_prep_ms_per_full_scan);
    hash_f64(h, *nssa_alpha_prep_mb_per_sec);
    hash_f64(h, *rust_baseline_ms_per_full_scan);
    hash_f64(h, *rust_baseline_mb_per_sec);
    hash_f64(h, *hygiene_speedup_vs_rust_baseline);
    hash_bool(h, *parity_passed);
}

fn hash_ca_index_metrics(h: &mut blake3::Hasher, m: &DogfoodCaIndexBenchMetrics) {
    let DogfoodCaIndexBenchMetrics {
        npkg_blake3,
        vdbe_root_symbol,
        vdbe_root_bytes,
        admitted,
        spec_verified,
        statement_bound,
        live_replayed,
        nostd_cic_replay_ms,
        cold_replay_open_ms,
        batch_insert_rows,
        batch_insert_ms,
        batch_insert_ops_per_sec,
        point_select_lookups,
        point_select_ns_per_op,
        range_agg_iters,
        range_agg_us,
        range_agg_matched_count,
        range_agg_sum,
        integrity_status,
        total_vdbe_root_calls,
        parity_ok,
    } = m;
    hash_str(h, npkg_blake3);
    hash_str(h, vdbe_root_symbol);
    hash_usize(h, *vdbe_root_bytes);
    hash_bool(h, *admitted);
    hash_bool(h, *spec_verified);
    hash_bool(h, *statement_bound);
    hash_bool(h, *live_replayed);
    hash_u64(h, *nostd_cic_replay_ms);
    hash_f64(h, *cold_replay_open_ms);
    hash_usize(h, *batch_insert_rows);
    hash_f64(h, *batch_insert_ms);
    hash_f64(h, *batch_insert_ops_per_sec);
    hash_usize(h, *point_select_lookups);
    hash_f64(h, *point_select_ns_per_op);
    hash_usize(h, *range_agg_iters);
    hash_f64(h, *range_agg_us);
    hash_i64(h, *range_agg_matched_count);
    hash_i64(h, *range_agg_sum);
    hash_str(h, integrity_status);
    hash_u64(h, *total_vdbe_root_calls);
    hash_bool(h, *parity_ok);
}

fn hash_sqlite_ca_suite(h: &mut blake3::Hasher, suite: &SqliteCaBenchReport) {
    let SqliteCaBenchReport {
        sqlite_race,
        dogfood_ca_index,
        parity_passed,
    } = suite;
    // Bind BOTH the recomputed exhaustive digest of `sqlite_race` and its recorded `receipt_blake3`.
    let recomputed_race_digest = compute_receipt_digest(sqlite_race);
    hash_str(h, &recomputed_race_digest);
    hash_str(h, &sqlite_race.receipt_blake3);
    hash_ca_index_metrics(h, dogfood_ca_index);
    hash_bool(h, *parity_passed);
}

fn hash_ring_suite(h: &mut blake3::Hasher, suite: &SharedRingBenchReport) {
    let SharedRingBenchReport {
        ring_capacity,
        doorbell_batch_threshold,
        total_messages,
        elapsed_ms,
        ns_per_msg,
        m_msgs_per_sec,
        sq_doorbell_kicks,
        cq_doorbell_kicks,
        sq_backpressure_stalls,
        cq_backpressure_stalls,
        sq_vm_exits_saved_ratio,
        cq_vm_exits_saved_ratio,
        vm_exits_saved_ratio,
        mismatches,
        linear_ownership_audit_ok,
        parity_passed,
    } = suite;
    hash_usize(h, *ring_capacity);
    hash_u32(h, *doorbell_batch_threshold);
    hash_usize(h, *total_messages);
    hash_f64(h, *elapsed_ms);
    hash_f64(h, *ns_per_msg);
    hash_f64(h, *m_msgs_per_sec);
    hash_u64(h, *sq_doorbell_kicks);
    hash_u64(h, *cq_doorbell_kicks);
    hash_u64(h, *sq_backpressure_stalls);
    hash_u64(h, *cq_backpressure_stalls);
    hash_f64(h, *sq_vm_exits_saved_ratio);
    hash_f64(h, *cq_vm_exits_saved_ratio);
    hash_f64(h, *vm_exits_saved_ratio);
    hash_u64(h, *mismatches);
    hash_bool(h, *linear_ownership_audit_ok);
    hash_bool(h, *parity_passed);
}

/// Compute the deterministic domain-separated BLAKE3-256 digest across EVERY field of
/// [`BenchSuiteReport`] (excluding `receipt_blake3` itself) using exhaustive destructuring
/// with ZERO `..` wildcards.
#[must_use]
pub fn compute_report_blake3(report: &BenchSuiteReport) -> String {
    let BenchSuiteReport {
        schema,
        git_commit,
        cpu_model,
        compiler_version,
        suite_selection,
        nostd_suite,
        dogfood_scan_suite,
        sqlite_ca_suite,
        ring_suite,
        all_parity_passed,
        receipt_blake3: _,
    } = report;

    let mut h = blake3::Hasher::new();
    h.update(REUSABLE_BENCH_SUITE_DIGEST_DOMAIN);
    hash_str(&mut h, schema);
    hash_str(&mut h, git_commit);
    hash_str(&mut h, cpu_model);
    hash_str(&mut h, compiler_version);
    hash_str(&mut h, suite_selection);

    match nostd_suite {
        Some(s) => {
            h.update(&[1u8]);
            hash_nostd_suite(&mut h, s);
        }
        None => {
            h.update(&[0u8]);
        }
    }
    match dogfood_scan_suite {
        Some(s) => {
            h.update(&[1u8]);
            hash_dogfood_scan_suite(&mut h, s);
        }
        None => {
            h.update(&[0u8]);
        }
    }
    match sqlite_ca_suite {
        Some(s) => {
            h.update(&[1u8]);
            hash_sqlite_ca_suite(&mut h, s);
        }
        None => {
            h.update(&[0u8]);
        }
    }
    match ring_suite {
        Some(s) => {
            h.update(&[1u8]);
            hash_ring_suite(&mut h, s);
        }
        None => {
            h.update(&[0u8]);
        }
    }

    hash_bool(&mut h, *all_parity_passed);
    h.finalize().to_hex().to_string()
}

/// Fail-closed integrity check verifying `schema` and `receipt_blake3`.
pub fn verify_report_blake3(report: &BenchSuiteReport) -> Result<(), BenchSuiteError> {
    if report.schema != REUSABLE_BENCH_SUITE_SCHEMA {
        return Err(BenchSuiteError::Parse(format!(
            "unexpected report schema `{}` (expected `{REUSABLE_BENCH_SUITE_SCHEMA}`)",
            report.schema
        )));
    }
    let expected = compute_report_blake3(report);
    if report.receipt_blake3 != expected {
        return Err(BenchSuiteError::Parity(format!(
            "receipt_blake3 mismatch (recorded {}, recomputed {expected})",
            report.receipt_blake3
        )));
    }
    Ok(())
}

fn collect_comparable_metrics(report: &BenchSuiteReport) -> BTreeMap<String, (MetricDirection, f64)> {
    let mut m: BTreeMap<String, (MetricDirection, f64)> = BTreeMap::new();

    if let Some(nostd) = &report.nostd_suite {
        for k in &nostd.kernels {
            m.insert(
                format!("nostd.{}.nssa_ns_per_call", k.fn_name),
                (MetricDirection::LowerIsBetter, k.nssa_ns_per_call),
            );
            m.insert(
                format!("nostd.{}.nssa_mcalls_per_sec", k.fn_name),
                (MetricDirection::HigherIsBetter, k.nssa_mcalls_per_sec),
            );
        }
    }

    if let Some(df) = &report.dogfood_scan_suite {
        m.insert(
            "dogfood_scan.nssa_hygiene_ms_per_full_scan".to_string(),
            (
                MetricDirection::LowerIsBetter,
                df.nssa_hygiene_ms_per_full_scan,
            ),
        );
        m.insert(
            "dogfood_scan.nssa_hygiene_mb_per_sec".to_string(),
            (MetricDirection::HigherIsBetter, df.nssa_hygiene_mb_per_sec),
        );
        m.insert(
            "dogfood_scan.nssa_alpha_prep_ms_per_full_scan".to_string(),
            (
                MetricDirection::LowerIsBetter,
                df.nssa_alpha_prep_ms_per_full_scan,
            ),
        );
        m.insert(
            "dogfood_scan.nssa_alpha_prep_mb_per_sec".to_string(),
            (
                MetricDirection::HigherIsBetter,
                df.nssa_alpha_prep_mb_per_sec,
            ),
        );
    }

    if let Some(sq) = &report.sqlite_ca_suite {
        let r = &sq.sqlite_race;
        m.insert(
            "sqlite_ca.bench1_noble_avx512_ms".to_string(),
            (MetricDirection::LowerIsBetter, r.bench1_filter_sum.noble_avx512_ms),
        );
        m.insert(
            "sqlite_ca.bench2_noble_bsearch_ns_per_op".to_string(),
            (
                MetricDirection::LowerIsBetter,
                r.bench2_btree_lookup.noble_bsearch_ns_per_op,
            ),
        );
        m.insert(
            "sqlite_ca.bench3_noble_varint_ns_per_varint".to_string(),
            (
                MetricDirection::LowerIsBetter,
                r.bench3_varint_decode.noble_varint_ns_per_varint,
            ),
        );
        m.insert(
            "sqlite_ca.bench4_noble_wal_gbps".to_string(),
            (MetricDirection::HigherIsBetter, r.bench4_wal_checksum.noble_wal_gbps),
        );
        m.insert(
            "sqlite_ca.bench5_noble_npkg_total_ms".to_string(),
            (
                MetricDirection::LowerIsBetter,
                r.bench5_full_sql_engine.noble_nssa_npkg.total_ms,
            ),
        );
        let ca = &sq.dogfood_ca_index;
        m.insert(
            "sqlite_ca.ca_index_cold_replay_open_ms".to_string(),
            (MetricDirection::LowerIsBetter, ca.cold_replay_open_ms),
        );
        m.insert(
            "sqlite_ca.ca_index_batch_insert_ops_per_sec".to_string(),
            (MetricDirection::HigherIsBetter, ca.batch_insert_ops_per_sec),
        );
        m.insert(
            "sqlite_ca.ca_index_point_select_ns_per_op".to_string(),
            (MetricDirection::LowerIsBetter, ca.point_select_ns_per_op),
        );
        m.insert(
            "sqlite_ca.ca_index_range_agg_us".to_string(),
            (MetricDirection::LowerIsBetter, ca.range_agg_us),
        );
    }

    if let Some(ring) = &report.ring_suite {
        m.insert(
            "ring.ns_per_msg".to_string(),
            (MetricDirection::LowerIsBetter, ring.ns_per_msg),
        );
        m.insert(
            "ring.m_msgs_per_sec".to_string(),
            (MetricDirection::HigherIsBetter, ring.m_msgs_per_sec),
        );
        m.insert(
            "ring.vm_exits_saved_ratio".to_string(),
            (MetricDirection::HigherIsBetter, ring.vm_exits_saved_ratio),
        );
    }

    m
}

/// Compare a baseline receipt against a current receipt fail-closed.
///
/// Fails closed (`passed = false`, `error_code = Some("E_BENCH_REGRESSION")`) if any shared
/// metric regresses strictly beyond `max_regression_pct`, or returns `Err` if either receipt
/// fails schema/digest/parity validation or has zero comparable metrics.
pub fn compare_reports(
    baseline: &BenchSuiteReport,
    current: &BenchSuiteReport,
    max_regression_pct: f64,
) -> Result<ComparisonReport, BenchSuiteError> {
    if !max_regression_pct.is_finite() || max_regression_pct < 0.0 {
        return Err(BenchSuiteError::Config(format!(
            "max_regression_pct must be finite and >= 0.0, got {max_regression_pct}"
        )));
    }
    verify_report_blake3(baseline)?;
    verify_report_blake3(current)?;
    if !baseline.all_parity_passed {
        return Err(BenchSuiteError::Parity(
            "baseline report has all_parity_passed == false".to_string(),
        ));
    }
    if !current.all_parity_passed {
        return Err(BenchSuiteError::Parity(
            "current report has all_parity_passed == false".to_string(),
        ));
    }

    let base_metrics = collect_comparable_metrics(baseline);
    let curr_metrics = collect_comparable_metrics(current);

    let mut all_deltas: Vec<RegressionMetricDelta> = Vec::new();
    let mut failed_metrics: Vec<RegressionMetricDelta> = Vec::new();

    for (metric_id, &(direction, base_val)) in &base_metrics {
        let Some(&(curr_dir, curr_val)) = curr_metrics.get(metric_id) else {
            continue;
        };
        if curr_dir != direction {
            continue;
        }
        if !base_val.is_finite() || !curr_val.is_finite() {
            return Err(BenchSuiteError::Parse(format!(
                "non-finite metric `{metric_id}` (base={base_val}, curr={curr_val})"
            )));
        }
        let denom = base_val.abs().max(1e-9);
        let regression_pct = match direction {
            MetricDirection::LowerIsBetter => ((curr_val - base_val) / denom) * 100.0,
            MetricDirection::HigherIsBetter => ((base_val - curr_val) / denom) * 100.0,
        };
        let regressed = regression_pct > max_regression_pct;
        let delta = RegressionMetricDelta {
            metric_id: metric_id.clone(),
            direction,
            baseline_value: base_val,
            current_value: curr_val,
            regression_pct,
            regressed,
        };
        if regressed {
            failed_metrics.push(delta.clone());
        }
        all_deltas.push(delta);
    }

    if all_deltas.is_empty() {
        return Err(BenchSuiteError::Config(
            "baseline and current reports share zero comparable benchmark metrics".to_string(),
        ));
    }

    let passed = failed_metrics.is_empty();
    let error_code = if passed {
        None
    } else {
        Some(E_BENCH_REGRESSION.to_string())
    };

    Ok(ComparisonReport {
        schema: REUSABLE_BENCH_COMPARE_SCHEMA.to_string(),
        max_regression_pct,
        baseline_receipt_blake3: baseline.receipt_blake3.clone(),
        current_receipt_blake3: current.receipt_blake3.clone(),
        compared_metrics: all_deltas.len(),
        failed_metrics,
        all_deltas,
        passed,
        error_code,
    })
}

/// Render clean, reproducible Markdown tables for a [`BenchSuiteReport`].
#[must_use]
pub fn render_markdown_report(report: &BenchSuiteReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Noble Reusable Benchmark Suite Report");
    let _ = writeln!(out);
    let _ = writeln!(out, "- **Schema:** `{}`", report.schema);
    let _ = writeln!(out, "- **Git Commit:** `{}`", report.git_commit);
    let _ = writeln!(out, "- **CPU Model:** `{}`", report.cpu_model);
    let _ = writeln!(out, "- **Compiler:** `{}`", report.compiler_version);
    let _ = writeln!(out, "- **Suite Selection:** `{}`", report.suite_selection);
    let _ = writeln!(out, "- **All Parity Passed:** `{}`", report.all_parity_passed);
    let _ = writeln!(out, "- **Receipt BLAKE3:** `{}`", report.receipt_blake3);
    let _ = writeln!(out);

    if let Some(nostd) = &report.nostd_suite {
        let _ = writeln!(
            out,
            "## Suite 1 — Mechanically Converted `#![no_std]` Rust -> `.nssa` ({} calls/kernel)",
            nostd.calls_per_kernel
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "| Kernel | Source | x86 Bytes | Parity | `.nssa` ns/call | `.nssa` M calls/s | Rust `-O3` ns/call | Rust M calls/s | Ratio |"
        );
        let _ = writeln!(
            out,
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
        );
        for k in &nostd.kernels {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | {} | {}/{} ({}) | {:.3} | {:.2} | {:.3} | {:.2} | {:.2}x |",
                k.fn_name,
                k.source_file,
                k.x86_code_bytes,
                k.parity_vectors - k.mismatches,
                k.parity_vectors,
                if k.parity_ok { "PASS" } else { "FAIL" },
                k.nssa_ns_per_call,
                k.nssa_mcalls_per_sec,
                k.rust_ns_per_call,
                k.rust_mcalls_per_sec,
                k.nssa_vs_rust_ratio
            );
        }
        let _ = writeln!(out);
    }

    if let Some(df) = &report.dogfood_scan_suite {
        let _ = writeln!(
            out,
            "## Suite 2 — Noble Dogfood TCB Hygiene Scanner ({} `.rs` files, {:.2} MB, {} iters)",
            df.tcb_file_count,
            (df.tcb_total_bytes as f64) / 1_000_000.0,
            df.measured_iters
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "| Scanner / Kernel | Code Bytes | Violations | Full-TCB Scan (ms) | Throughput (MB/s) | Speedup vs Rust |"
        );
        let _ = writeln!(out, "|---|---:|---:|---:|---:|---:|");
        let _ = writeln!(
            out,
            "| `noble_hygiene_scan.nssa` (PROT_NONE RX) | {} | {} | {:.3} | {:.1} | {:.2}x |",
            df.hygiene_code_bytes,
            df.nssa_violations_found,
            df.nssa_hygiene_ms_per_full_scan,
            df.nssa_hygiene_mb_per_sec,
            df.hygiene_speedup_vs_rust_baseline
        );
        let _ = writeln!(
            out,
            "| `noble_alpha_hash_prep.nssa` (PROT_NONE RX) | {} | idem={} | {:.3} | {:.1} | - |",
            df.alpha_prep_code_bytes,
            df.alpha_prep_idempotence_verified,
            df.nssa_alpha_prep_ms_per_full_scan,
            df.nssa_alpha_prep_mb_per_sec
        );
        let _ = writeln!(
            out,
            "| Naive Rust UTF-8 Baseline | - | {} | {:.3} | {:.1} | 1.00x |",
            df.rust_baseline_violations_found,
            df.rust_baseline_ms_per_full_scan,
            df.rust_baseline_mb_per_sec
        );
        let _ = writeln!(out);
    }

    if let Some(sq) = &report.sqlite_ca_suite {
        let r = &sq.sqlite_race;
        let _ = writeln!(
            out,
            "## Suite 3a — NobleSQLite `.npkg` v3 Head-to-Head vs Clang `-O3 -march=native` & `libsqlite3` {}",
            r.sqlite3_version
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "| Benchmark | NobleSQLite | Clang `-O3 -march=native` | `libsqlite3` | Speedup vs SQLite3 | Bit-Exact |"
        );
        let _ = writeln!(out, "|---|---:|---:|---:|---:|---:|");
        let _ = writeln!(
            out,
            "| Bench 1: AVX-512 Filter+Agg (1M rows) | {:.3} ms ({:.2} GB/s) | {:.3} ms ({:.2} GB/s) | {:.3} ms | {:.2}x | {} |",
            r.bench1_filter_sum.noble_avx512_ms,
            r.bench1_filter_sum.noble_avx512_gbps,
            r.bench1_filter_sum.clang_o3_ms,
            r.bench1_filter_sum.clang_o3_gbps,
            r.bench1_filter_sum.sqlite3_scan_ms,
            r.bench1_filter_sum.speedup_noble_vs_sqlite3_scan,
            r.bench1_filter_sum.bit_exact_equal
        );
        let _ = writeln!(
            out,
            "| Bench 2: B-Tree BSearch (100k lookups) | {:.2} ns/op | {:.2} ns/op | {:.2} ns/op | {:.2}x | {} |",
            r.bench2_btree_lookup.noble_bsearch_ns_per_op,
            r.bench2_btree_lookup.clang_o3_bsearch_ns_per_op,
            r.bench2_btree_lookup.sqlite3_prepared_ns_per_op,
            r.bench2_btree_lookup.speedup_noble_vs_sqlite3,
            r.bench2_btree_lookup.bit_exact_equal
        );
        let _ = writeln!(
            out,
            "| Bench 3: 9-Byte Varint Decode (1M) | {:.2} ns/op ({:.2} GB/s) | {:.2} ns/op ({:.2} GB/s) | - | {:.2}x vs Clang | {} |",
            r.bench3_varint_decode.noble_varint_ns_per_varint,
            r.bench3_varint_decode.noble_varint_out_gbps,
            r.bench3_varint_decode.clang_o3_ns_per_varint,
            r.bench3_varint_decode.clang_o3_out_gbps,
            r.bench3_varint_decode.speedup_noble_vs_clang_o3,
            r.bench3_varint_decode.bit_exact_equal
        );
        let _ = writeln!(
            out,
            "| Bench 4: WAL Checksum (1000 x 4 KiB) | {:.2} GB/s | {:.2} GB/s | - | {:.2}x vs Clang | {} |",
            r.bench4_wal_checksum.noble_wal_gbps,
            r.bench4_wal_checksum.clang_o3_gbps,
            r.bench4_wal_checksum.speedup_noble_vs_clang_o3,
            r.bench4_wal_checksum.bit_exact_equal
        );
        let _ = writeln!(
            out,
            "| Bench 5: Full `.npkg` v3 SQL Engine ({} rows) | {:.3} ms ({:.1} ns/pt) | - | {:.3} ms ({:.1} ns/pt) | {:.2}x | {} |",
            r.bench5_full_sql_engine.rows,
            r.bench5_full_sql_engine.noble_nssa_npkg.total_ms,
            r.bench5_full_sql_engine.noble_nssa_npkg.point_lookups_ns_per_op,
            r.bench5_full_sql_engine.sqlite3.total_ms,
            r.bench5_full_sql_engine.sqlite3.point_lookups_ns_per_op,
            r.bench5_full_sql_engine.speedup_noble_vs_sqlite3_total,
            r.bench5_full_sql_engine.bit_exact_equal
        );
        let _ = writeln!(out);

        let ca = &sq.dogfood_ca_index;
        let _ = writeln!(
            out,
            "## Suite 3b — Dogfood CA Store Index (`DogfoodSqliteArtifactIndex`, `.npkg` v3)"
        );
        let _ = writeln!(out);
        let _ = writeln!(out, "| Metric | Value |");
        let _ = writeln!(out, "|---|---:|");
        let _ = writeln!(
            out,
            "| Live `#![no_std]` CIC Replay (`nostd_cic_replay_ms`) | {} ms |",
            ca.nostd_cic_replay_ms
        );
        let _ = writeln!(
            out,
            "| Cold `.npkg` v3 Open + Init + Integrity | {:.3} ms |",
            ca.cold_replay_open_ms
        );
        let _ = writeln!(
            out,
            "| Warm Batch `INSERT` ({} rows) | {:.3} ms ({:.0} ops/s) |",
            ca.batch_insert_rows, ca.batch_insert_ms, ca.batch_insert_ops_per_sec
        );
        let _ = writeln!(
            out,
            "| Point `SELECT` ({} lookups) | {:.1} ns/op |",
            ca.point_select_lookups, ca.point_select_ns_per_op
        );
        let _ = writeln!(
            out,
            "| Range Aggregate (`BETWEEN 200 AND 700`, {} iters) | {:.1} us (cnt={}, sum={}) |",
            ca.range_agg_iters, ca.range_agg_us, ca.range_agg_matched_count, ca.range_agg_sum
        );
        let _ = writeln!(
            out,
            "| `PRAGMA integrity_check` / VDBE Calls | `{}` / {} |",
            ca.integrity_status, ca.total_vdbe_root_calls
        );
        let _ = writeln!(out);
    }

    if let Some(ring) = &report.ring_suite {
        let _ = writeln!(
            out,
            "## Suite 4 — Zero-VM-Exit Shared-Memory SPSC Ring (`noble_embed::shared_ring_io`)"
        );
        let _ = writeln!(out);
        let _ = writeln!(out, "| Metric | Value |");
        let _ = writeln!(out, "|---|---:|");
        let _ = writeln!(
            out,
            "| Ring Capacity / Doorbell Batch | {} / {} |",
            ring.ring_capacity, ring.doorbell_batch_threshold
        );
        let _ = writeln!(out, "| Total Messages | {} |", ring.total_messages);
        let _ = writeln!(out, "| Elapsed Time | {:.3} ms |", ring.elapsed_ms);
        let _ = writeln!(out, "| Latency | {:.2} ns/msg |", ring.ns_per_msg);
        let _ = writeln!(out, "| Throughput | {:.2} M msg/s |", ring.m_msgs_per_sec);
        let _ = writeln!(
            out,
            "| Doorbell Kicks (SQ / CQ) | {} / {} |",
            ring.sq_doorbell_kicks, ring.cq_doorbell_kicks
        );
        let _ = writeln!(
            out,
            "| `vm_exits_saved_ratio` (SQ / CQ / Combined) | {:.4} / {:.4} / {:.4} |",
            ring.sq_vm_exits_saved_ratio,
            ring.cq_vm_exits_saved_ratio,
            ring.vm_exits_saved_ratio
        );
        let _ = writeln!(
            out,
            "| Mismatches / Linear Ownership Audit | {} / `{}` |",
            ring.mismatches, ring.linear_ownership_audit_ok
        );
        let _ = writeln!(out);
    }

    out
}
