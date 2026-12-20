//! Bench Suite 3 — NobleSQLite `.npkg` v3 Head-to-Head Race + Dogfood CA Store Index Benchmark.
//!
//! Combines:
//! 1. `noble_sqlite_bench::run_head_to_head_race` (all 5 benchmarks: AVX-512 filter+agg,
//!    B-tree bsearch, 9-byte varint batch decode, WAL cumulative checksum, AND single-binary
//!    pure `.nssa` `.npkg` v3 `sql_vdbe_root_exec` vs official `libsqlite3` 3.53.3).
//! 2. `noble_iroh_store::sqlite_npkg_index::DogfoodSqliteArtifactIndex` live benchmark:
//!    - Cold `#![no_std]` `NoStdLeanKernel` CIC replay + LMS verification + DB open (`ms`)
//!    - Warm transactional batch `INSERT` (`ops/s`) via `record_admitted_slots_batch`
//!    - Point `SELECT` (`ns/op`) via `lookup_slot`
//!    - Range aggregate (`µs`) via `aggregate_between`
//!    - Exact parity check against expected aggregate sums/min/max and `PRAGMA integrity_check = ok`.

use std::time::Instant;

use noble_iroh_store::sqlite_npkg_index::DogfoodSqliteArtifactIndex;
use noble_sqlite::{build_sqlite_npkg_v3, SYM_SQL_VDBE_ROOT_EXEC};
use noble_sqlite_bench::{run_head_to_head_race, BenchConfig, RaceReceipt};
use serde::{Deserialize, Serialize};

use crate::{BenchSuiteError, TempDirGuard};

/// Default rows inserted in the warm batch `INSERT` benchmark for `DogfoodSqliteArtifactIndex`.
pub const DEFAULT_CA_INDEX_ROWS: usize = 500;

/// Default point `SELECT` lookups run on `DogfoodSqliteArtifactIndex::lookup_slot`.
pub const DEFAULT_CA_INDEX_POINT_LOOKUPS: usize = 25;

/// Default range aggregate iterations run on `DogfoodSqliteArtifactIndex::aggregate_between`.
pub const DEFAULT_CA_INDEX_RANGE_ITERS: usize = 5;

/// Configuration for Bench Suite 3.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SqliteCaBenchConfig {
    pub race_config: BenchConfig,
    pub ca_index_rows: usize,
    pub ca_index_point_lookups: usize,
    pub ca_index_range_iters: usize,
}

impl SqliteCaBenchConfig {
    pub const fn full() -> Self {
        Self {
            race_config: BenchConfig::full(),
            ca_index_rows: DEFAULT_CA_INDEX_ROWS,
            ca_index_point_lookups: DEFAULT_CA_INDEX_POINT_LOOKUPS,
            ca_index_range_iters: DEFAULT_CA_INDEX_RANGE_ITERS,
        }
    }
}

/// Metrics from benchmarking `noble_iroh_store::sqlite_npkg_index::DogfoodSqliteArtifactIndex`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DogfoodCaIndexBenchMetrics {
    pub npkg_blake3: String,
    pub vdbe_root_symbol: String,
    pub vdbe_root_bytes: usize,
    pub admitted: bool,
    pub spec_verified: bool,
    pub statement_bound: bool,
    pub live_replayed: bool,
    pub nostd_cic_replay_ms: u64,
    pub cold_replay_open_ms: f64,
    pub batch_insert_rows: usize,
    pub batch_insert_ms: f64,
    pub batch_insert_ops_per_sec: f64,
    pub point_select_lookups: usize,
    pub point_select_ns_per_op: f64,
    pub range_agg_iters: usize,
    pub range_agg_us: f64,
    pub range_agg_matched_count: i64,
    pub range_agg_sum: i64,
    pub integrity_status: String,
    pub total_vdbe_root_calls: u64,
    pub parity_ok: bool,
}

/// Complete Bench Suite 3 report (head-to-head race + Dogfood CA store index).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SqliteCaBenchReport {
    pub sqlite_race: RaceReceipt,
    pub dogfood_ca_index: DogfoodCaIndexBenchMetrics,
    pub parity_passed: bool,
}

/// Run Bench Suite 3 (NobleSQLite 5-bench head-to-head race + `DogfoodSqliteArtifactIndex`).
pub fn run_sqlite_ca_bench_suite(
    cfg: SqliteCaBenchConfig,
) -> Result<SqliteCaBenchReport, BenchSuiteError> {
    if cfg.ca_index_rows == 0 || cfg.ca_index_point_lookups == 0 || cfg.ca_index_range_iters == 0 {
        return Err(BenchSuiteError::Config(
            "ca_index_rows, ca_index_point_lookups, and ca_index_range_iters must all be >= 1"
                .to_string(),
        ));
    }

    // Part A: Full 5-benchmark head-to-head race via `noble_sqlite_bench`.
    let race_outcome = run_head_to_head_race(cfg.race_config)
        .map_err(|e| BenchSuiteError::Runner(format!("noble_sqlite_bench race failed: {e}")))?;
    let sqlite_race = race_outcome.receipt;
    let race_parity_ok = sqlite_race.bench1_filter_sum.bit_exact_equal
        && sqlite_race.bench2_btree_lookup.bit_exact_equal
        && sqlite_race.bench3_varint_decode.bit_exact_equal
        && sqlite_race.bench4_wal_checksum.bit_exact_equal
        && sqlite_race.bench5_full_sql_engine.bit_exact_equal;
    if !race_parity_ok {
        return Err(BenchSuiteError::Parity(
            "noble_sqlite_bench reported bit_exact_equal == false".to_string(),
        ));
    }

    // Part B: Dogfood CA Store Index (`DogfoodSqliteArtifactIndex`) on live CIC-replayed `.npkg` v3.
    let built = build_sqlite_npkg_v3()
        .map_err(|e| BenchSuiteError::Compile(format!("build_sqlite_npkg_v3 failed: {e}")))?;

    let tmp = TempDirGuard::new("dogfood-ca-index")?;
    let data_dir = tmp.path().join("ca-node");

    // 1. Cold CIC-replayed `.npkg` v3 open + LMS auth + schema init + PRAGMA integrity_check.
    let t_open = Instant::now();
    let mut index = DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
        &data_dir,
        &built.npkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
    )
    .map_err(|e| BenchSuiteError::Runner(format!("open DogfoodSqliteArtifactIndex: {e}")))?;
    let cold_replay_open_ms = (t_open.elapsed().as_nanos().max(1) as f64) / 1e6;

    let prov = index.provenance().clone();
    // Statement-bound live replay is required; `admitted`/`spec_verified` are reported as-is
    // (`false`: the SQLite theorems are not bound to the symbols' bytes, audit C1/C2).
    if !prov.statement_bound()
        || !prov.live_replayed()
        || prov.vdbe_root_symbol() != SYM_SQL_VDBE_ROOT_EXEC
    {
        return Err(BenchSuiteError::Parity(
            "DogfoodSqliteArtifactIndex provenance missing statement-bound live replay".to_string(),
        ));
    }

    // 2. Warm transactional batch INSERT (`record_admitted_slots_batch`).
    let mut entries: Vec<(i64, i64)> = Vec::with_capacity(cfg.ca_index_rows);
    let mut expected_range_count: i64 = 0;
    let mut expected_range_sum: i64 = 0;
    let mut expected_range_min: Option<i64> = None;
    let mut expected_range_max: Option<i64> = None;
    let range_lo: i64 = 200;
    let range_hi: i64 = 700;

    for i in 0..cfg.ca_index_rows {
        let slot_num = (i as i64) + 1;
        // Deterministic step bounds in [100, 1099]
        let step_bound = 100 + (((i as i64) * 37) % 1_000);
        entries.push((slot_num, step_bound));
        if (range_lo..=range_hi).contains(&step_bound) {
            expected_range_count += 1;
            expected_range_sum += step_bound;
            expected_range_min = Some(match expected_range_min {
                Some(m) => m.min(step_bound),
                None => step_bound,
            });
            expected_range_max = Some(match expected_range_max {
                Some(m) => m.max(step_bound),
                None => step_bound,
            });
        }
    }

    let t_ins = Instant::now();
    let _ins_calls = index
        .record_admitted_slots_batch(&entries)
        .map_err(|e| BenchSuiteError::Runner(format!("record_admitted_slots_batch: {e}")))?;
    let batch_insert_ns = t_ins.elapsed().as_nanos().max(1) as f64;
    let batch_insert_ms = batch_insert_ns / 1e6;
    let batch_insert_ops_per_sec = ((cfg.ca_index_rows as f64) / batch_insert_ns) * 1e9;

    // 3. Point SELECT lookups via `DogfoodSqliteArtifactIndex::lookup_slot`.
    let t_sel = Instant::now();
    for k in 0..cfg.ca_index_point_lookups {
        let idx = (k * 19) % cfg.ca_index_rows;
        let (slot_num, expected_val) = entries[idx];
        let got = index
            .lookup_slot(slot_num)
            .map_err(|e| BenchSuiteError::Runner(format!("lookup_slot({slot_num}): {e}")))?;
        if got != Some(expected_val) {
            return Err(BenchSuiteError::Parity(format!(
                "DogfoodSqliteArtifactIndex lookup_slot({slot_num}) mismatch: expected Some({expected_val}), got {got:?}"
            )));
        }
    }
    let sel_ns = t_sel.elapsed().as_nanos().max(1) as f64;
    let point_select_ns_per_op = sel_ns / (cfg.ca_index_point_lookups as f64);

    // 4. Range aggregate via `DogfoodSqliteArtifactIndex::aggregate_between`.
    let mut last_count: i64 = 0;
    let mut last_sum: i64 = 0;
    let t_rng = Instant::now();
    for _ in 0..cfg.ca_index_range_iters {
        let agg = index
            .aggregate_between(range_lo, range_hi)
            .map_err(|e| BenchSuiteError::Runner(format!("aggregate_between: {e}")))?;
        let exp_sum_opt = if expected_range_count > 0 {
            Some(expected_range_sum)
        } else {
            None
        };
        if agg.count != expected_range_count
            || agg.sum_step_bound != exp_sum_opt
            || agg.min_step_bound != expected_range_min
            || agg.max_step_bound != expected_range_max
        {
            return Err(BenchSuiteError::Parity(format!(
                "DogfoodSqliteArtifactIndex aggregate_between mismatch: expected (cnt={expected_range_count}, sum={exp_sum_opt:?}, min={expected_range_min:?}, max={expected_range_max:?}), got (cnt={}, sum={:?}, min={:?}, max={:?})",
                agg.count, agg.sum_step_bound, agg.min_step_bound, agg.max_step_bound
            )));
        }
        last_count = agg.count;
        last_sum = agg.sum_step_bound.unwrap_or(0);
    }
    let rng_ns = t_rng.elapsed().as_nanos().max(1) as f64;
    let range_agg_us = (rng_ns / (cfg.ca_index_range_iters as f64)) / 1_000.0;

    // 5. Final `PRAGMA integrity_check` executed strictly inside `sql_vdbe_root_exec`.
    let integrity = index
        .integrity_check()
        .map_err(|e| BenchSuiteError::Runner(format!("integrity_check: {e}")))?;
    if integrity.integrity_status != "ok" {
        return Err(BenchSuiteError::Parity(format!(
            "DogfoodSqliteArtifactIndex integrity_check returned `{}`",
            integrity.integrity_status
        )));
    }

    let dogfood_ca_index = DogfoodCaIndexBenchMetrics {
        npkg_blake3: prov.npkg_blake3().to_string(),
        vdbe_root_symbol: prov.vdbe_root_symbol().to_string(),
        vdbe_root_bytes: prov.vdbe_root_bytes(),
        admitted: prov.admitted(),
        spec_verified: prov.spec_verified(),
        statement_bound: prov.statement_bound(),
        live_replayed: prov.live_replayed(),
        nostd_cic_replay_ms: prov.nostd_cic_replay_ms(),
        cold_replay_open_ms,
        batch_insert_rows: cfg.ca_index_rows,
        batch_insert_ms,
        batch_insert_ops_per_sec,
        point_select_lookups: cfg.ca_index_point_lookups,
        point_select_ns_per_op,
        range_agg_iters: cfg.ca_index_range_iters,
        range_agg_us,
        range_agg_matched_count: last_count,
        range_agg_sum: last_sum,
        integrity_status: integrity.integrity_status,
        total_vdbe_root_calls: index.total_vdbe_root_calls(),
        parity_ok: true,
    };

    let parity_passed = race_parity_ok && dogfood_ca_index.parity_ok;

    Ok(SqliteCaBenchReport {
        sqlite_race,
        dogfood_ca_index,
        parity_passed,
    })
}
