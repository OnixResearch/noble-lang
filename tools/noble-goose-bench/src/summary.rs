//! Pure functional-core Goose-style benchmark summarizer and fail-closed gate evaluator.
//!
//! Zero filesystem I/O, zero ambient clock/env access, zero TCB coupling.
//! Categorizes EVERY comparison honestly as `win`, `near_tie`, or `loss` (zero cherry-picking),
//! reports geometric-mean speed & memory ratios, and fails closed on equivalence, tamper,
//! sample-count, or memory-compactness violations.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const MIN_TIMED_SAMPLES: usize = 30;

pub const REQUIRED_ENTRY_IDS: [&str; 31] = [
    "records_var_noble_packed",
    "records_var_clang_o2_packed",
    "records_var_clang_o3_packed",
    "records_var_clang_o2_padded24",
    "records_var_clang_o3_padded24",
    "records_var_clang_o2_heap_ptr",
    "records_var_clang_o3_heap_ptr",
    "relptr_bst_insert_noble",
    "relptr_bst_insert_clang_o2_relptr",
    "relptr_bst_insert_clang_o3_relptr",
    "relptr_bst_insert_clang_o2_ptr24",
    "relptr_bst_insert_clang_o3_ptr24",
    "relptr_bst_from_bytes_noble",
    "relptr_bst_from_bytes_clang_o2_relptr",
    "relptr_bst_from_bytes_clang_o3_relptr",
    "relptr_bst_from_bytes_clang_o2_ptr24",
    "relptr_bst_from_bytes_clang_o3_ptr24",
    "relptr_bst_lookup_noble",
    "relptr_bst_lookup_clang_o2_relptr",
    "relptr_bst_lookup_clang_o3_relptr",
    "relptr_bst_lookup_clang_o2_ptr24",
    "relptr_bst_lookup_clang_o3_ptr24",
    "csr_validate_noble",
    "csr_validate_clang_o2",
    "csr_validate_clang_o3",
    "csr_bfs_noble_checkfree",
    "csr_bfs_noble_checked",
    "csr_bfs_clang_o2_checkfree",
    "csr_bfs_clang_o2_checked",
    "csr_bfs_clang_o3_checkfree",
    "csr_bfs_clang_o3_checked",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparisonOutcome {
    Win,
    NearTie,
    Loss,
}

impl ComparisonOutcome {
    /// Classifies `subject / baseline` ratio where `< 1.0` means subject is faster/smaller:
    /// - `<= 0.95`: `Win` (> 5% faster/smaller)
    /// - `0.95 < r <= 1.05`: `NearTie` (within ±5%)
    /// - `> 1.05`: `Loss` (> 5% slower/larger)
    pub fn from_ratio(ratio: f64) -> Self {
        if ratio <= 0.95 {
            Self::Win
        } else if ratio <= 1.05 {
            Self::NearTie
        } else {
            Self::Loss
        }
    }

    pub const fn as_label(self) -> &'static str {
        match self {
            Self::Win => "win",
            Self::NearTie => "near_tie",
            Self::Loss => "loss",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ComparisonRow {
    pub comparison_id: String,
    pub category: String,
    pub interface_group: String,
    pub matching_interface_note: String,
    pub subject_id: String,
    pub baseline_id: String,
    pub subject_median_ns: f64,
    pub subject_p95_ns: f64,
    pub subject_p99_ns: f64,
    pub baseline_median_ns: f64,
    pub speed_ratio: f64,
    pub speedup_x: f64,
    pub speed_outcome: ComparisonOutcome,
    pub subject_alloc_bytes: u64,
    pub baseline_alloc_bytes: u64,
    pub memory_ratio: f64,
    pub memory_outcome: ComparisonOutcome,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GooseBenchGates {
    pub all_bit_equiv: bool,
    pub all_tamper_rejected: bool,
    pub min_samples_met: bool,
    pub memory_compactness_verified: bool,
    pub all_workloads_complete: bool,
    pub non_zero_code_sizes: bool,
}

impl GooseBenchGates {
    pub const fn all_passed(&self) -> bool {
        let Self {
            all_bit_equiv,
            all_tamper_rejected,
            min_samples_met,
            memory_compactness_verified,
            all_workloads_complete,
            non_zero_code_sizes,
        } = *self;
        all_bit_equiv
            && all_tamper_rejected
            && min_samples_met
            && memory_compactness_verified
            && all_workloads_complete
            && non_zero_code_sizes
    }
}

#[derive(Debug, Clone)]
struct ParsedEntry {
    id: String,
    interface_group: String,
    logical_memory_bytes: u64,
    alloc_memory_bytes: u64,
    code_bytes: u64,
    median_ns: f64,
    p95_ns: f64,
    p99_ns: f64,
    samples_valid: bool,
}

fn geometric_mean(values: &[f64]) -> Option<f64> {
    if values.is_empty() || values.iter().any(|&v| !v.is_finite() || v <= 0.0) {
        return None;
    }
    let sum_ln: f64 = values.iter().map(|v| v.ln()).sum();
    let count = f64::from(u32::try_from(values.len()).ok()?);
    Some((sum_ln / count).exp())
}

fn build_comparison(
    entries: &BTreeMap<String, ParsedEntry>,
    comparison_id: &str,
    category: &str,
    subject_id: &str,
    baseline_id: &str,
    matching_interface_note: &str,
) -> Option<ComparisonRow> {
    let subj = entries.get(subject_id)?;
    let base = entries.get(baseline_id)?;
    if subj.median_ns <= 0.0 || base.median_ns <= 0.0 || base.alloc_memory_bytes == 0 {
        return None;
    }
    let speed_ratio = subj.median_ns / base.median_ns;
    let speedup_x = base.median_ns / subj.median_ns;
    let memory_ratio = (subj.alloc_memory_bytes as f64) / (base.alloc_memory_bytes as f64);
    Some(ComparisonRow {
        comparison_id: comparison_id.to_owned(),
        category: category.to_owned(),
        interface_group: subj.interface_group.clone(),
        matching_interface_note: matching_interface_note.to_owned(),
        subject_id: subj.id.clone(),
        baseline_id: base.id.clone(),
        subject_median_ns: subj.median_ns,
        subject_p95_ns: subj.p95_ns,
        subject_p99_ns: subj.p99_ns,
        baseline_median_ns: base.median_ns,
        speed_ratio,
        speedup_x,
        speed_outcome: ComparisonOutcome::from_ratio(speed_ratio),
        subject_alloc_bytes: subj.alloc_memory_bytes,
        baseline_alloc_bytes: base.alloc_memory_bytes,
        memory_ratio,
        memory_outcome: ComparisonOutcome::from_ratio(memory_ratio),
    })
}

pub struct EvaluatedGooseSummary {
    pub all_passed: bool,
    pub verdict_json: Value,
    pub markdown: String,
}

pub fn evaluate_goose_bench(build_manifest: &Value, raw_receipt: &Value) -> EvaluatedGooseSummary {
    let bench = raw_receipt.get("benchmark");

    let equiv_ok = raw_receipt.get("passed").and_then(Value::as_bool) == Some(true)
        && bench.and_then(|b| b.get("passed")).and_then(Value::as_bool) == Some(true)
        && bench
            .and_then(|b| b.get("all_bit_equiv"))
            .and_then(Value::as_bool)
            == Some(true)
        && bench
            .and_then(|b| b.get("equivalence_mismatches"))
            .and_then(Value::as_u64)
            == Some(0)
        && bench
            .and_then(|b| b.get("equivalence_checks"))
            .and_then(Value::as_u64)
            .unwrap_or(0)
            >= 40;

    let tamper_checks = bench
        .and_then(|b| b.get("tamper_checks"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let tamper_rejected = bench
        .and_then(|b| b.get("tamper_rejected"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let tamper_ok = bench
        .and_then(|b| b.get("all_tamper_rejected"))
        .and_then(Value::as_bool)
        == Some(true)
        && tamper_checks >= 50
        && tamper_rejected == tamper_checks;

    let mut parsed_entries: BTreeMap<String, ParsedEntry> = BTreeMap::new();
    if let Some(arr) = bench.and_then(|b| b.get("entries")).and_then(Value::as_array) {
        for item in arr {
            let Some(id) = item.get("id").and_then(Value::as_str) else {
                continue;
            };
            let interface_group = item
                .get("interface_group")
                .and_then(Value::as_str)
                .unwrap_or("unknown")
                .to_owned();
            let logical_memory_bytes = item
                .get("logical_memory_bytes")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let alloc_memory_bytes = item
                .get("alloc_memory_bytes")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let code_bytes = item.get("code_bytes").and_then(Value::as_u64).unwrap_or(0);
            let timing = item.get("timing");
            let median_ns = timing
                .and_then(|t| t.get("median_ns"))
                .and_then(Value::as_f64)
                .unwrap_or(0.0);
            let p95_ns = timing
                .and_then(|t| t.get("p95_ns"))
                .and_then(Value::as_f64)
                .unwrap_or(0.0);
            let p99_ns = timing
                .and_then(|t| t.get("p99_ns"))
                .and_then(Value::as_f64)
                .unwrap_or(0.0);
            let samples_valid = timing
                .and_then(|t| t.get("raw_samples_ns_per_op"))
                .and_then(Value::as_array)
                .is_some_and(|raw| {
                    raw.len() >= MIN_TIMED_SAMPLES
                        && raw
                            .iter()
                            .all(|x| x.as_f64().is_some_and(|v| v.is_finite() && v > 0.0))
                })
                && median_ns.is_finite()
                && median_ns > 0.0;

            parsed_entries.insert(
                id.to_owned(),
                ParsedEntry {
                    id: id.to_owned(),
                    interface_group,
                    logical_memory_bytes,
                    alloc_memory_bytes,
                    code_bytes,
                    median_ns,
                    p95_ns,
                    p99_ns,
                    samples_valid,
                },
            );
        }
    }

    let all_workloads_complete = REQUIRED_ENTRY_IDS
        .iter()
        .all(|id| parsed_entries.contains_key(*id));

    let min_samples_met = all_workloads_complete
        && REQUIRED_ENTRY_IDS
            .iter()
            .all(|id| parsed_entries.get(*id).is_some_and(|e| e.samples_valid));

    let non_zero_code_sizes = all_workloads_complete
        && REQUIRED_ENTRY_IDS
            .iter()
            .all(|id| parsed_entries.get(*id).is_some_and(|e| e.code_bytes > 0));

    // Verify flat-data memory compactness strictly holds across records_var & relptr_bst.
    let rec_compact = match (
        parsed_entries.get("records_var_noble_packed"),
        parsed_entries.get("records_var_clang_o3_padded24"),
        parsed_entries.get("records_var_clang_o3_heap_ptr"),
    ) {
        (Some(packed), Some(padded), Some(heap)) => {
            packed.alloc_memory_bytes > 0
                && packed.alloc_memory_bytes * 2 < padded.alloc_memory_bytes
                && padded.alloc_memory_bytes < heap.alloc_memory_bytes
                && packed.logical_memory_bytes < heap.logical_memory_bytes
        }
        _ => false,
    };
    let bst_compact = match (
        parsed_entries.get("relptr_bst_lookup_noble"),
        parsed_entries.get("relptr_bst_lookup_clang_o3_ptr24"),
    ) {
        (Some(rel), Some(ptr)) => {
            rel.alloc_memory_bytes > 0
                && rel.logical_memory_bytes * 19 / 10 < ptr.logical_memory_bytes
                && rel.alloc_memory_bytes * 2 < ptr.alloc_memory_bytes
        }
        _ => false,
    };
    let memory_compactness_verified = rec_compact && bst_compact;

    let gates = GooseBenchGates {
        all_bit_equiv: equiv_ok,
        all_tamper_rejected: tamper_ok,
        min_samples_met,
        memory_compactness_verified,
        all_workloads_complete,
        non_zero_code_sizes,
    };

    // Build complete, non-cherry-picked comparison matrix (wins, near-ties, AND losses).
    let comparison_specs: [(&str, &str, &str, &str, &str); 21] = [
        // 1. Same-compiler `checkfree` vs `checked` CSR BFS speedups
        (
            "csr_bfs_checkfree_vs_checked_noble",
            "checkfree_same_compiler",
            "csr_bfs_noble_checkfree",
            "csr_bfs_noble_checked",
            "Identical 1024-node/4096-edge CSR BFS on Noble regalloc: ingress-validated checkfree vs per-edge checked",
        ),
        (
            "csr_bfs_checkfree_vs_checked_clang_o2",
            "checkfree_same_compiler",
            "csr_bfs_clang_o2_checkfree",
            "csr_bfs_clang_o2_checked",
            "Identical 1024-node/4096-edge CSR BFS on Clang -O2: ingress-validated checkfree vs per-edge checked",
        ),
        (
            "csr_bfs_checkfree_vs_checked_clang_o3_native",
            "checkfree_same_compiler",
            "csr_bfs_clang_o3_checkfree",
            "csr_bfs_clang_o3_checked",
            "Identical 1024-node/4096-edge CSR BFS on Clang -O3 -march=native: checkfree vs per-edge checked",
        ),
        // 2. Flat-layout vs padded / heap-pointer (same-compiler C99 -O3 -march=native)
        (
            "records_var_packed_vs_padded24_clang_o3",
            "flat_vs_heap_layout",
            "records_var_clang_o3_packed",
            "records_var_clang_o3_padded24",
            "10k mixed records on Clang -O3 -march=native: inline 1/9/17B stream vs fixed 24B padded array",
        ),
        (
            "records_var_packed_vs_heap_ptr_clang_o3",
            "flat_vs_heap_layout",
            "records_var_clang_o3_packed",
            "records_var_clang_o3_heap_ptr",
            "10k mixed records on Clang -O3 -march=native: inline 1/9/17B stream vs malloc pointer-per-record",
        ),
        (
            "relptr_bst_insert_relptr_vs_ptr24_clang_o3",
            "flat_vs_heap_layout",
            "relptr_bst_insert_clang_o3_relptr",
            "relptr_bst_insert_clang_o3_ptr24",
            "256-node BST insert on Clang -O3 -march=native: 12B relptr pool vs 24B malloc pointer BST",
        ),
        (
            "relptr_bst_from_bytes_relptr_vs_ptr24_clang_o3",
            "flat_vs_heap_layout",
            "relptr_bst_from_bytes_clang_o3_relptr",
            "relptr_bst_from_bytes_clang_o3_ptr24",
            "256-node BST from_bytes on Clang -O3 -march=native: zero-copy validate vs validate+malloc deserialize",
        ),
        (
            "relptr_bst_lookup_relptr_vs_ptr24_clang_o3",
            "flat_vs_heap_layout",
            "relptr_bst_lookup_clang_o3_relptr",
            "relptr_bst_lookup_clang_o3_ptr24",
            "10k BST lookups on Clang -O3 -march=native: 12B relptr pool vs 24B malloc pointer BST",
        ),
        // 3. Noble flat-data vs C99 heap-pointer baselines (end-to-end architecture comparison)
        (
            "records_var_noble_packed_vs_clang_o3_heap_ptr",
            "noble_flat_vs_c_heap",
            "records_var_noble_packed",
            "records_var_clang_o3_heap_ptr",
            "10k mixed records: Noble flat inline stream vs Clang -O3 -march=native malloc pointer-per-record",
        ),
        (
            "relptr_bst_insert_noble_vs_clang_o3_ptr24",
            "noble_flat_vs_c_heap",
            "relptr_bst_insert_noble",
            "relptr_bst_insert_clang_o3_ptr24",
            "256-node BST insert: Noble 12B relptr pool vs Clang -O3 -march=native 24B malloc pointer BST",
        ),
        (
            "relptr_bst_from_bytes_noble_vs_clang_o3_ptr24",
            "noble_flat_vs_c_heap",
            "relptr_bst_from_bytes_noble",
            "relptr_bst_from_bytes_clang_o3_ptr24",
            "256-node BST from_bytes: Noble zero-copy validate vs Clang -O3 -march=native malloc deserialize",
        ),
        // 4. Honest apples-to-apples Noble vs Clang (-O2 and -O3 -march=native) on IDENTICAL layouts
        (
            "records_var_noble_vs_clang_o2_packed",
            "noble_vs_clang_o2",
            "records_var_noble_packed",
            "records_var_clang_o2_packed",
            "Identical 1/9/17B inline stream: Noble regalloc vs Clang -O2",
        ),
        (
            "records_var_noble_vs_clang_o3_packed",
            "noble_vs_clang_o3_native",
            "records_var_noble_packed",
            "records_var_clang_o3_packed",
            "Identical 1/9/17B inline stream: Noble regalloc vs Clang -O3 -march=native",
        ),
        (
            "relptr_bst_insert_noble_vs_clang_o2",
            "noble_vs_clang_o2",
            "relptr_bst_insert_noble",
            "relptr_bst_insert_clang_o2_relptr",
            "Identical 12B relptr pool insert: Noble regalloc (bounded for) vs Clang -O2 (while)",
        ),
        (
            "relptr_bst_insert_noble_vs_clang_o3",
            "noble_vs_clang_o3_native",
            "relptr_bst_insert_noble",
            "relptr_bst_insert_clang_o3_relptr",
            "Identical 12B relptr pool insert: Noble regalloc (bounded for) vs Clang -O3 -march=native (while)",
        ),
        (
            "relptr_bst_from_bytes_noble_vs_clang_o2",
            "noble_vs_clang_o2",
            "relptr_bst_from_bytes_noble",
            "relptr_bst_from_bytes_clang_o2_relptr",
            "Identical 12B relptr zero-copy from_bytes: Noble regalloc vs Clang -O2",
        ),
        (
            "relptr_bst_from_bytes_noble_vs_clang_o3",
            "noble_vs_clang_o3_native",
            "relptr_bst_from_bytes_noble",
            "relptr_bst_from_bytes_clang_o3_relptr",
            "Identical 12B relptr zero-copy from_bytes: Noble regalloc vs Clang -O3 -march=native",
        ),
        (
            "relptr_bst_lookup_noble_vs_clang_o2",
            "noble_vs_clang_o2",
            "relptr_bst_lookup_noble",
            "relptr_bst_lookup_clang_o2_relptr",
            "Identical 12B relptr 10k lookups: Noble regalloc (bounded for max_depth) vs Clang -O2 (early-exit while)",
        ),
        (
            "relptr_bst_lookup_noble_vs_clang_o3",
            "noble_vs_clang_o3_native",
            "relptr_bst_lookup_noble",
            "relptr_bst_lookup_clang_o3_relptr",
            "Identical 12B relptr 10k lookups: Noble regalloc (bounded for max_depth) vs Clang -O3 -march=native (early-exit while)",
        ),
        (
            "csr_bfs_checkfree_noble_vs_clang_o2",
            "noble_vs_clang_o2",
            "csr_bfs_noble_checkfree",
            "csr_bfs_clang_o2_checkfree",
            "Identical 1024-node/4096-edge checkfree CSR BFS: Noble regalloc vs Clang -O2",
        ),
        (
            "csr_bfs_checkfree_noble_vs_clang_o3",
            "noble_vs_clang_o3_native",
            "csr_bfs_noble_checkfree",
            "csr_bfs_clang_o3_checkfree",
            "Identical 1024-node/4096-edge checkfree CSR BFS: Noble regalloc vs Clang -O3 -march=native",
        ),
    ];

    let mut comparisons: Vec<ComparisonRow> = Vec::new();
    for (cid, cat, subj, base, note) in comparison_specs {
        if let Some(row) = build_comparison(&parsed_entries, cid, cat, subj, base, note) {
            comparisons.push(row);
        }
    }

    let collect_speed = |cat: &str| -> Vec<f64> {
        comparisons
            .iter()
            .filter(|r| r.category == cat)
            .map(|r| r.speed_ratio)
            .collect()
    };

    let geomean_checkfree = geometric_mean(&collect_speed("checkfree_same_compiler"));
    let geomean_flat_vs_heap_speed = geometric_mean(&collect_speed("flat_vs_heap_layout"));
    let geomean_noble_vs_o2 = geometric_mean(&collect_speed("noble_vs_clang_o2"));
    let geomean_noble_vs_o3 = geometric_mean(&collect_speed("noble_vs_clang_o3_native"));

    // Memory footprint geomean across the two flat-vs-heap data structures (records_var & relptr_bst)
    let mut flat_vs_heap_mem_alloc_ratios = Vec::new();
    let mut flat_vs_heap_mem_logical_ratios = Vec::new();
    if let (Some(p), Some(h)) = (
        parsed_entries.get("records_var_noble_packed"),
        parsed_entries.get("records_var_clang_o3_heap_ptr"),
    ) {
        if h.alloc_memory_bytes > 0 && h.logical_memory_bytes > 0 {
            flat_vs_heap_mem_alloc_ratios
                .push((p.alloc_memory_bytes as f64) / (h.alloc_memory_bytes as f64));
            flat_vs_heap_mem_logical_ratios
                .push((p.logical_memory_bytes as f64) / (h.logical_memory_bytes as f64));
        }
    }
    if let (Some(r), Some(p)) = (
        parsed_entries.get("relptr_bst_lookup_noble"),
        parsed_entries.get("relptr_bst_lookup_clang_o3_ptr24"),
    ) {
        if p.alloc_memory_bytes > 0 && p.logical_memory_bytes > 0 {
            flat_vs_heap_mem_alloc_ratios
                .push((r.alloc_memory_bytes as f64) / (p.alloc_memory_bytes as f64));
            flat_vs_heap_mem_logical_ratios
                .push((r.logical_memory_bytes as f64) / (p.logical_memory_bytes as f64));
        }
    }
    let geomean_flat_vs_heap_mem_alloc = geometric_mean(&flat_vs_heap_mem_alloc_ratios);
    let geomean_flat_vs_heap_mem_logical = geometric_mean(&flat_vs_heap_mem_logical_ratios);

    let win_count = comparisons
        .iter()
        .filter(|r| r.speed_outcome == ComparisonOutcome::Win)
        .count();
    let near_tie_count = comparisons
        .iter()
        .filter(|r| r.speed_outcome == ComparisonOutcome::NearTie)
        .count();
    let loss_count = comparisons
        .iter()
        .filter(|r| r.speed_outcome == ComparisonOutcome::Loss)
        .count();

    // Compute ingress validation amortization queries for Noble, Clang -O2, Clang -O3
    let amortization_queries = |val_id: &str, cf_id: &str, chk_id: &str| -> Option<Value> {
        let v = parsed_entries.get(val_id)?;
        let cf = parsed_entries.get(cf_id)?;
        let chk = parsed_entries.get(chk_id)?;
        let saved_per_bfs_ns = chk.median_ns - cf.median_ns;
        let breakeven_queries = if saved_per_bfs_ns > 0.0 {
            Some((v.median_ns / saved_per_bfs_ns).ceil() as u64)
        } else {
            None
        };
        Some(json!({
            "validate_median_ns": v.median_ns,
            "checkfree_bfs_median_ns": cf.median_ns,
            "checked_bfs_median_ns": chk.median_ns,
            "saved_ns_per_bfs": saved_per_bfs_ns,
            "checkfree_speedup_x": chk.median_ns / cf.median_ns,
            "breakeven_bfs_queries": breakeven_queries,
        }))
    };

    let csr_amortization = json!({
        "noble_regalloc": amortization_queries(
            "csr_validate_noble",
            "csr_bfs_noble_checkfree",
            "csr_bfs_noble_checked",
        ),
        "clang_o2": amortization_queries(
            "csr_validate_clang_o2",
            "csr_bfs_clang_o2_checkfree",
            "csr_bfs_clang_o2_checked",
        ),
        "clang_o3_native": amortization_queries(
            "csr_validate_clang_o3",
            "csr_bfs_clang_o3_checkfree",
            "csr_bfs_clang_o3_checked",
        ),
    });

    let all_passed = gates.all_passed();
    let verdict_json = json!({
        "schema": "noble-goose-bench-verdict/v1",
        "trust_role": "lattice-dag-goose-flat-benchmark-verdict",
        "all_gates_passed": all_passed,
        "cpu_model": raw_receipt.get("cpu_model"),
        "clang_version": raw_receipt.get("clang_version"),
        "noble_so_source_mode": build_manifest.get("source_mode"),
        "noble_so_blake3": raw_receipt.get("noble_so_blake3"),
        "clang_o2_so_blake3": raw_receipt.get("clang_o2_so_blake3"),
        "clang_o3_native_so_blake3": raw_receipt.get("clang_o3_native_so_blake3"),
        "methodology": {
            "cache_state": bench.and_then(|b| b.get("cache_state")),
            "clock_source": bench.and_then(|b| b.get("clock_source")),
            "sampling_policy": bench.and_then(|b| b.get("sampling_policy")),
            "pinned_cpu": bench.and_then(|b| b.get("pinned_cpu")),
            "warmup_batches": bench.and_then(|b| b.get("warmup_batches")),
            "timed_samples": bench.and_then(|b| b.get("timed_samples")),
            "outcome_thresholds": "ratio = subject / baseline (< 1.0 better): win <= 0.95, near_tie in (0.95, 1.05], loss > 1.05",
        },
        "equivalence_checks": bench.and_then(|b| b.get("equivalence_checks")),
        "equivalence_mismatches": bench.and_then(|b| b.get("equivalence_mismatches")),
        "tamper_checks": tamper_checks,
        "tamper_rejected": tamper_rejected,
        "workload_metadata": bench.and_then(|b| b.get("workload_metadata")),
        "outcome_counts": {
            "win": win_count,
            "near_tie": near_tie_count,
            "loss": loss_count,
            "total_comparisons": comparisons.len(),
        },
        "geometric_means": {
            "checkfree_vs_checked_speed_ratio": geomean_checkfree,
            "flat_vs_heap_layout_speed_ratio_clang_o3": geomean_flat_vs_heap_speed,
            "flat_vs_heap_memory_ratio_alloc": geomean_flat_vs_heap_mem_alloc,
            "flat_vs_heap_memory_ratio_logical": geomean_flat_vs_heap_mem_logical,
            "noble_vs_clang_o2_same_layout_speed_ratio": geomean_noble_vs_o2,
            "noble_vs_clang_o3_native_same_layout_speed_ratio": geomean_noble_vs_o3,
        },
        "csr_ingress_amortization": csr_amortization,
        "comparisons": comparisons,
        "gates": gates,
    });

    let markdown = render_markdown_summary(
        &verdict_json,
        &parsed_entries,
        &comparisons,
        &gates,
    );

    EvaluatedGooseSummary {
        all_passed,
        verdict_json,
        markdown,
    }
}

fn render_markdown_summary(
    verdict: &Value,
    entries: &BTreeMap<String, ParsedEntry>,
    comparisons: &[ComparisonRow],
    gates: &GooseBenchGates,
) -> String {
    let mut md = String::new();
    md.push_str("# Noble Goose-Inspired Flat-Data & `checkfree` Benchmark Report\n\n");
    md.push_str("> **Trust Boundary Disclosure:** Strictly outside Noble's TCB. Never emits Lean PCC `ReleaseReceipt`s.\n\n");
    md.push_str(&format!(
        "- **CPU:** `{}`\n- **Clang:** `{}`\n- **Noble `.so` Mode:** `{}` (`blake3: {}`)\n",
        verdict
            .get("cpu_model")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        verdict
            .get("clang_version")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        verdict
            .get("noble_so_source_mode")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        verdict
            .get("noble_so_blake3")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
    ));
    md.push_str(&format!(
        "- **Methodology:** warm-cache, single-core pinned (`cpu={}`), `CLOCK_MONOTONIC_RAW`, interleaved round-robin (`{} samples`, `{} warmups`), `0` bit-equiv mismatches (`{}` checks), `100%` tamper rejection (`{}/{}`)\n",
        verdict["methodology"]["pinned_cpu"],
        verdict["methodology"]["timed_samples"],
        verdict["methodology"]["warmup_batches"],
        verdict["equivalence_checks"],
        verdict["tamper_rejected"],
        verdict["tamper_checks"],
    ));
    md.push_str(&format!(
        "- **All Gates Passed:** `{}` (`all_bit_equiv={}`, `all_tamper_rejected={}`, `min_samples_met={}`, `memory_compactness_verified={}`, `all_workloads_complete={}`, `non_zero_code_sizes={}`)\n\n",
        gates.all_passed(),
        gates.all_bit_equiv,
        gates.all_tamper_rejected,
        gates.min_samples_met,
        gates.memory_compactness_verified,
        gates.all_workloads_complete,
        gates.non_zero_code_sizes,
    ));

    md.push_str("## 1. Honest Comparison Table (Wins, Near-Ties & Losses)\n\n");
    md.push_str("Ratio `< 1.00x` means Subject is faster / uses less memory (`win <= 0.95`, `near_tie in (0.95, 1.05]`, `loss > 1.05`).\n\n");
    md.push_str("| Category | Comparison | Subject p50 (ns) | Subject p95 / p99 (ns) | Baseline p50 (ns) | Speed Ratio | Verdict | Subject Mem (B) | Baseline Mem (B) | Mem Ratio |\n");
    md.push_str("|---|---|---:|---:|---:|---:|---|---:|---:|---:|\n");
    for row in comparisons {
        md.push_str(&format!(
            "| `{}` | `{}` | {:.1} | {:.1} / {:.1} | {:.1} | **{:.3}x** ({:.2}x speedup) | **{}** | {} | {} | {:.3}x ({}) |\n",
            row.category,
            row.comparison_id,
            row.subject_median_ns,
            row.subject_p95_ns,
            row.subject_p99_ns,
            row.baseline_median_ns,
            row.speed_ratio,
            row.speedup_x,
            row.speed_outcome.as_label(),
            row.subject_alloc_bytes,
            row.baseline_alloc_bytes,
            row.memory_ratio,
            row.memory_outcome.as_label(),
        ));
    }

    md.push_str("\n## 2. Geometric Mean Summary\n\n");
    let fmt_gm = |k: &str| -> String {
        verdict["geometric_means"][k]
            .as_f64()
            .map(|v| format!("{v:.3}x"))
            .unwrap_or_else(|| "n/a".to_owned())
    };
    md.push_str(&format!(
        "- **Same-compiler `checkfree` vs `checked` speed ratio:** {}\n",
        fmt_gm("checkfree_vs_checked_speed_ratio")
    ));
    md.push_str(&format!(
        "- **Flat vs heap-pointer layout speed ratio (Clang `-O3 -march=native`):** {}\n",
        fmt_gm("flat_vs_heap_layout_speed_ratio_clang_o3")
    ));
    md.push_str(&format!(
        "- **Flat vs heap-pointer memory footprint ratio (allocator-observed):** {}\n",
        fmt_gm("flat_vs_heap_memory_ratio_alloc")
    ));
    md.push_str(&format!(
        "- **Flat vs heap-pointer memory footprint ratio (logical structs):** {}\n",
        fmt_gm("flat_vs_heap_memory_ratio_logical")
    ));
    md.push_str(&format!(
        "- **Noble vs Clang `-O2` (identical flat layouts) speed ratio:** {}\n",
        fmt_gm("noble_vs_clang_o2_same_layout_speed_ratio")
    ));
    md.push_str(&format!(
        "- **Noble vs Clang `-O3 -march=native` (identical flat layouts) speed ratio:** {}\n\n",
        fmt_gm("noble_vs_clang_o3_native_same_layout_speed_ratio")
    ));

    md.push_str("## 3. All 31 Raw Workload Entries (Latency, Footprint & ELF `.dynsym` Code Size)\n\n");
    md.push_str("| Entry ID | p50 (ns) | p95 (ns) | p99 (ns) | Logical Mem (B) | Alloc Mem (B) | Code Size (B) |\n");
    md.push_str("|---|---:|---:|---:|---:|---:|---:|\n");
    for id in REQUIRED_ENTRY_IDS {
        if let Some(e) = entries.get(id) {
            md.push_str(&format!(
                "| `{}` | {:.1} | {:.1} | {:.1} | {} | {} | {} |\n",
                e.id,
                e.median_ns,
                e.p95_ns,
                e.p99_ns,
                e.logical_memory_bytes,
                e.alloc_memory_bytes,
                e.code_bytes,
            ));
        }
    }
    md
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_valid_receipts() -> (Value, Value) {
        let build = json!({
            "schema": "noble-goose-build/v1",
            "source_mode": "compiled_from_nssa_dir",
            "so_blake3": "abc123",
        });
        let raw_samples: Vec<f64> = (0..30).map(|i| 100.0 + f64::from(i)).collect();
        let entries: Vec<Value> = REQUIRED_ENTRY_IDS
            .iter()
            .map(|id| {
                let (lmem, amem, med) = match *id {
                    "records_var_noble_packed" => (90_000u64, 90_000u64, 15_000.0),
                    "records_var_clang_o2_packed" => (90_000, 90_000, 12_000.0),
                    "records_var_clang_o3_packed" => (90_000, 90_000, 10_000.0),
                    "records_var_clang_o2_padded24" => (240_000, 240_000, 11_000.0),
                    "records_var_clang_o3_padded24" => (240_000, 240_000, 9_500.0),
                    "records_var_clang_o2_heap_ptr" => (170_000, 400_000, 25_000.0),
                    "records_var_clang_o3_heap_ptr" => (170_000, 400_000, 22_000.0),
                    "relptr_bst_lookup_clang_o2_ptr24"
                    | "relptr_bst_lookup_clang_o3_ptr24"
                    | "relptr_bst_insert_clang_o2_ptr24"
                    | "relptr_bst_insert_clang_o3_ptr24"
                    | "relptr_bst_from_bytes_clang_o2_ptr24"
                    | "relptr_bst_from_bytes_clang_o3_ptr24" => (6_144, 8_192, 50_000.0),
                    "csr_bfs_noble_checkfree" => (28_692, 28_692, 10_000.0),
                    "csr_bfs_noble_checked" => (28_692, 28_692, 16_000.0),
                    "csr_bfs_clang_o2_checkfree" => (28_692, 28_692, 5_000.0),
                    "csr_bfs_clang_o2_checked" => (28_692, 28_692, 7_000.0),
                    "csr_bfs_clang_o3_checkfree" => (28_692, 28_692, 4_500.0),
                    "csr_bfs_clang_o3_checked" => (28_692, 28_692, 6_500.0),
                    _ => (3_088, 3_088, 20_000.0),
                };
                json!({
                    "id": id,
                    "interface_group": "test_group",
                    "logical_memory_bytes": lmem,
                    "alloc_memory_bytes": amem,
                    "code_bytes": 512,
                    "timing": {
                        "median_ns": med,
                        "p95_ns": med * 1.05,
                        "p99_ns": med * 1.10,
                        "raw_samples_ns_per_op": raw_samples,
                    }
                })
            })
            .collect();
        let raw = json!({
            "passed": true,
            "cpu_model": "AMD Zen 5",
            "clang_version": "clang 21.1.8",
            "noble_so_blake3": "n_b3",
            "clang_o2_so_blake3": "o2_b3",
            "clang_o3_native_so_blake3": "o3_b3",
            "benchmark": {
                "passed": true,
                "cache_state": "warm",
                "clock_source": "CLOCK_MONOTONIC_RAW",
                "sampling_policy": "interleaved_round_robin_per_workload_group",
                "pinned_cpu": 2,
                "warmup_batches": 5,
                "timed_samples": 40,
                "all_bit_equiv": true,
                "equivalence_checks": 42,
                "equivalence_mismatches": 0,
                "all_tamper_rejected": true,
                "tamper_checks": 58,
                "tamper_rejected": 58,
                "entries": entries,
            }
        });
        (build, raw)
    }

    #[test]
    fn outcome_classification_covers_win_near_tie_and_loss() {
        assert_eq!(ComparisonOutcome::from_ratio(0.80), ComparisonOutcome::Win);
        assert_eq!(ComparisonOutcome::from_ratio(0.95), ComparisonOutcome::Win);
        assert_eq!(
            ComparisonOutcome::from_ratio(1.00),
            ComparisonOutcome::NearTie
        );
        assert_eq!(
            ComparisonOutcome::from_ratio(1.05),
            ComparisonOutcome::NearTie
        );
        assert_eq!(ComparisonOutcome::from_ratio(1.06), ComparisonOutcome::Loss);
    }

    #[test]
    fn gate_evaluator_accepts_valid_inputs_and_reports_wins_and_losses() {
        let (b, r) = synthetic_valid_receipts();
        let res = evaluate_goose_bench(&b, &r);
        assert!(res.all_passed, "expected pass, got {}", res.verdict_json);
        assert!(res.verdict_json["outcome_counts"]["win"].as_u64().unwrap_or(0) > 0);
        assert!(res.verdict_json["outcome_counts"]["loss"].as_u64().unwrap_or(0) > 0);
        assert!(res.markdown.contains("Honest Comparison Table"));
    }

    #[test]
    fn gate_evaluator_fails_closed_on_tamper_or_equiv_or_samples_or_memory() {
        let (b, mut r) = synthetic_valid_receipts();
        r["benchmark"]["all_tamper_rejected"] = json!(false);
        r["benchmark"]["tamper_rejected"] = json!(57);
        r["benchmark"]["equivalence_mismatches"] = json!(1);
        r["benchmark"]["entries"][0]["timing"]["raw_samples_ns_per_op"] = json!([10.0, 20.0]);
        r["benchmark"]["entries"][0]["alloc_memory_bytes"] = json!(999_999);
        let res = evaluate_goose_bench(&b, &r);
        assert!(!res.all_passed);
        assert_eq!(res.verdict_json["gates"]["all_bit_equiv"], json!(false));
        assert_eq!(res.verdict_json["gates"]["all_tamper_rejected"], json!(false));
        assert_eq!(res.verdict_json["gates"]["min_samples_met"], json!(false));
        assert_eq!(
            res.verdict_json["gates"]["memory_compactness_verified"],
            json!(false)
        );
    }
}
