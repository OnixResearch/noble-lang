#![forbid(unsafe_code)]
//! Fair, reproducible head-to-head benchmark harness comparing NobleSQLite's
//! triple-kernel-verified x86-64/AVX-512 hot-path kernels AND the 100% pure Noble SSA
//! (`.nssa`) `.npkg` SQLite3 engine against Clang `-O3 -march=native` and official
//! `libsqlite3` (SQLite 3.53.3).
//!
//! Architecture & Fairness Guarantees:
//! - Compiles a self-contained C11 benchmark runner dynamically in an RAII `tempdir`
//!   (zero committed C sources, zero committed binaries, zero hardcoded Nix store paths).
//! - Probes the compiler via `NOBLE_CLANG` / `CC` / `clang` / `cc` / `gcc`, SQLite headers
//!   via `NOBLE_SQLITE3_INCLUDE`, and `libsqlite3` via `NOBLE_SQLITE3_LIB`, always setting
//!   `NIX_ENFORCE_NO_NATIVE=0` when compiling with `-O3 -march=native`.
//! - Packs a real fat multi-arch `noble-sqlite.npkg` via `noble_sqlite::build_sqlite_npkg`,
//!   verifies it fail-closed (`parse_and_verify_npkg_integrity` + `verify_npkg_structural_bytes`),
//!   extracts all 7 x86-64 symbols (4 triple-kernel-proved superopt leaves + 3 pure `.nssa`
//!   SQLite engine modules: `sql_parse_to_vdbe`, `sql_pager_btree_exec`, `sql_wal_engine_exec`),
//!   and verifies every symbol's BLAKE3-256 digest in BOTH Rust and C BEFORE marking
//!   `PROT_NONE`-flanked pages `PROT_READ | PROT_EXEC`.
//! - Runs official `libsqlite3` with prepared statements (`sqlite3_prepare_v2` /
//!   `sqlite3_step` / `sqlite3_reset`, zero SQL re-parsing in hot loops) on the exact same
//!   datasets in the same process, asserts 100% bit-exact output equality on every benchmark,
//!   and opens the `.db` + `-wal` emitted by `noble-sqlite.npkg` directly in official `libsqlite3`
//!   to verify `PRAGMA integrity_check = ok` and bit-exact query parity.

use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_sqlite::{
    build_sqlite_npkg, load_and_verify_npkg_bytes, BuiltSqliteNpkg, VerifiedSqliteNpkgHandle,
};
use noble_sqlite_kernels::{
    emit_all_sql_kernels, EmittedSqlKernel, SQL_BTREE_BSEARCH_X86_BLAKE3,
    SQL_BTREE_BSEARCH_X86_LEN, SQL_FILTER_SUM_AVX512_BLAKE3, SQL_FILTER_SUM_AVX512_LEN,
    SQL_VARINT_BATCH_X86_BLAKE3, SQL_VARINT_BATCH_X86_LEN, SQL_WAL_CHECKSUM_X86_BLAKE3,
    SQL_WAL_CHECKSUM_X86_LEN,
};
use serde::{Deserialize, Serialize};

/// Schema identifier for the content-addressed benchmark receipt.
pub const RACE_RECEIPT_SCHEMA: &str = "noble-sqlite-bench-receipt/v2";

/// Lean 4.35 triple-kernel byte-proof module covering the 4 verified native SQLite kernels.
pub const LEAN_PROOF_MODULE_PATH: &str = "verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean";

/// Deterministic seed shared between `noble-sqlite.npkg` and `libsqlite3` for Bench 5.
pub const BENCH5_PRNG_SEED: u64 = 0x9E37_79B9_7F4A_7C15;

/// Deterministic range bounds for Bench 5 analytical aggregate.
pub const BENCH5_RANGE_LO: i64 = -25_000;
pub const BENCH5_RANGE_HI: i64 = 25_000;

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

/// Closed error taxonomy for `noble-sqlite-bench` (no silent fallbacks).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BenchError {
    KernelEmit(String),
    KernelDigestMismatch {
        kernel: String,
        expected: String,
        actual: String,
    },
    MissingCpuFeature(String),
    ToolchainProbe(String),
    CompileFailed(String),
    RunnerExec(String),
    OutputParse(String),
    ResultMismatch {
        benchmark: String,
        detail: String,
    },
    EngineError(String),
    Io(String),
}

impl BenchError {
    /// Stable machine-readable error code for fail-closed negative controls.
    pub fn code(&self) -> &'static str {
        match self {
            Self::KernelEmit(_) => "E_BENCH_KERNEL_EMIT",
            Self::KernelDigestMismatch {
                kernel: _,
                expected: _,
                actual: _,
            } => "E_BENCH_KERNEL_DIGEST",
            Self::MissingCpuFeature(_) => "E_BENCH_MISSING_ISA",
            Self::ToolchainProbe(_) => "E_BENCH_TOOLCHAIN",
            Self::CompileFailed(_) => "E_BENCH_COMPILE",
            Self::RunnerExec(_) => "E_BENCH_RUNNER_EXEC",
            Self::OutputParse(_) => "E_BENCH_OUTPUT_PARSE",
            Self::ResultMismatch {
                benchmark: _,
                detail: _,
            } => "E_BENCH_RESULT_MISMATCH",
            Self::EngineError(_) => "E_BENCH_ENGINE",
            Self::Io(_) => "E_BENCH_IO",
        }
    }
}

impl fmt::Display for BenchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::KernelEmit(m)
            | Self::MissingCpuFeature(m)
            | Self::ToolchainProbe(m)
            | Self::CompileFailed(m)
            | Self::RunnerExec(m)
            | Self::OutputParse(m)
            | Self::EngineError(m)
            | Self::Io(m) => write!(f, "{}: {}", self.code(), m),
            Self::KernelDigestMismatch {
                kernel,
                expected,
                actual,
            } => write!(
                f,
                "{}: kernel `{}` BLAKE3 mismatch (expected {}, actual {})",
                self.code(),
                kernel,
                expected,
                actual
            ),
            Self::ResultMismatch { benchmark, detail } => {
                write!(f, "{}: [{}] {}", self.code(), benchmark, detail)
            }
        }
    }
}

impl std::error::Error for BenchError {}

/// Benchmark sizing configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct BenchConfig {
    pub bench1_rows: u64,
    pub bench2_keys: u64,
    pub bench2_lookups: u64,
    pub bench3_varints: u64,
    pub bench4_frames: u64,
    pub bench5_rows: u64,
    pub bench5_point_lookups: u64,
}

impl BenchConfig {
    /// Full canonical head-to-head race sizes:
    /// - Bench 1: 1,000,000 `i64` rows
    /// - Bench 2: 100,000 random lookups over 100,000 sorted keys
    /// - Bench 3: 1,000,000 mixed 1-9 byte SQLite3 varints
    /// - Bench 4: 1,000 x 4 KiB WAL frames (4 MiB)
    /// - Bench 5: 5,000-row transactional WAL workload + 500 PK point lookups + range agg
    ///   + `PRAGMA integrity_check` (100% Pure `.nssa` `.npkg` SQLite vs official `libsqlite3`)
    pub const fn full() -> Self {
        Self {
            bench1_rows: 1_000_000,
            bench2_keys: 100_000,
            bench2_lookups: 100_000,
            bench3_varints: 1_000_000,
            bench4_frames: 1_000,
            bench5_rows: 5_000,
            bench5_point_lookups: 500,
        }
    }
}

/// Discovered toolchain paths (all sourced dynamically from env/PATH, never hardcoded).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToolchainConfig {
    pub compiler: String,
    pub compiler_version: String,
    pub sqlite3_include: Option<PathBuf>,
    pub sqlite3_lib: Option<PathBuf>,
}

/// Metadata + verified BLAKE3 digest for one emitted native SQLite kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelDigestRecord {
    pub name: String,
    pub isa_required: String,
    pub text_len: usize,
    pub text_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub verification_tier: String,
    pub lean_proof_module: String,
}

/// Bench 1: Analytical range filter + aggregate (`WHERE val BETWEEN lo AND hi`) on 1M `i64` rows.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench1Result {
    pub rows: u64,
    pub lo: i64,
    pub hi: i64,
    pub matched_count: u64,
    pub matched_sum: i64,
    pub sqlite3_scan_ms: f64,
    pub sqlite3_scan_gbps: f64,
    pub sqlite3_indexed_ms: f64,
    pub sqlite3_indexed_gbps: f64,
    pub clang_o3_ms: f64,
    pub clang_o3_gbps: f64,
    pub noble_avx512_ms: f64,
    pub noble_avx512_gbps: f64,
    pub speedup_noble_vs_sqlite3_scan: f64,
    pub speedup_noble_vs_sqlite3_indexed: f64,
    pub speedup_noble_vs_clang_o3: f64,
    pub bit_exact_equal: bool,
}

/// Bench 2: B-tree primary-key point lookups (100k random lookups on 100k sorted keys).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench2Result {
    pub table_keys: u64,
    pub lookups: u64,
    pub hits: u64,
    pub val_sum: u64,
    pub result_checksum: u64,
    pub sqlite3_prepared_ms: f64,
    pub sqlite3_prepared_ns_per_op: f64,
    pub clang_o3_bsearch_ms: f64,
    pub clang_o3_bsearch_ns_per_op: f64,
    pub noble_bsearch_ms: f64,
    pub noble_bsearch_ns_per_op: f64,
    pub speedup_noble_vs_sqlite3: f64,
    pub speedup_noble_vs_clang_o3: f64,
    pub bit_exact_equal: bool,
}

/// Bench 3: SQLite3 9-byte varint batch decoding (1M mixed 1-9 byte varints).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench3Result {
    pub varints: u64,
    pub encoded_bytes: u64,
    pub decoded_count: u64,
    pub decoded_sum: u64,
    pub decoded_checksum: u64,
    pub clang_o3_ms: f64,
    pub clang_o3_ns_per_varint: f64,
    pub clang_o3_out_gbps: f64,
    pub noble_varint_ms: f64,
    pub noble_varint_ns_per_varint: f64,
    pub noble_varint_out_gbps: f64,
    pub speedup_noble_vs_clang_o3: f64,
    pub bit_exact_equal: bool,
}

/// Bench 4: SQLite3 WAL cumulative checksum (1,000 x 4 KiB frames = 4 MiB).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench4Result {
    pub frames: u64,
    pub frame_bytes: u64,
    pub total_bytes: u64,
    pub final_s0: u32,
    pub final_s1: u32,
    pub clang_o3_ms: f64,
    pub clang_o3_ns_per_frame: f64,
    pub clang_o3_gbps: f64,
    pub noble_wal_ms: f64,
    pub noble_wal_ns_per_frame: f64,
    pub noble_wal_gbps: f64,
    pub speedup_noble_vs_clang_o3: f64,
    pub bit_exact_equal: bool,
}

/// Per-phase end-to-end SQL engine timings for Bench 5.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench5EngineMetrics {
    pub bulk_insert_wal_commit_ms: f64,
    pub point_lookups_ms: f64,
    pub point_lookups_ns_per_op: f64,
    pub range_agg_ms: f64,
    pub integrity_check_ms: f64,
    pub total_ms: f64,
}

/// Bench 5: End-to-end full SQL engine comparison (100% Pure `.nssa` `.npkg` SQLite vs `libsqlite3`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Bench5Result {
    pub npkg_total_bytes: usize,
    pub npkg_blake3: String,
    pub nssa_parser_bytes: usize,
    pub nssa_pager_bytes: usize,
    pub nssa_wal_bytes: usize,
    pub rows: u64,
    pub point_lookups: u64,
    pub point_found_count: u64,
    pub point_val_sum: i64,
    pub point_checksum: u64,
    pub range_lo: i64,
    pub range_hi: i64,
    pub range_count: i64,
    pub range_sum: i64,
    pub range_min: i64,
    pub range_max: i64,
    pub noble_db_pages: u32,
    pub noble_db_file_bytes: u64,
    pub noble_wal_frames: u64,
    pub noble_wal_file_bytes: u64,
    pub noble_sqlite3_interop_integrity_check: String,
    pub sqlite3_wal_mode: String,
    pub sqlite3: Bench5EngineMetrics,
    pub noble_nssa_npkg: Bench5EngineMetrics,
    pub speedup_noble_vs_sqlite3_total: f64,
    pub ratio_noble_vs_sqlite3_total: f64,
    pub bit_exact_equal: bool,
}

/// Explicit, honest disclosure of Lean-proved scope vs `.nssa` `.npkg` engine scope.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HonestScopeNotes {
    pub lean_proved_scope: String,
    pub nssa_npkg_engine_scope: String,
    pub fairness_methodology: String,
    pub residual_assumptions: Vec<String>,
}

/// Complete content-addressed head-to-head benchmark receipt.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RaceReceipt {
    pub schema_version: String,
    pub git_commit: String,
    pub cpu_model: String,
    pub compiler_version: String,
    pub sqlite3_version: String,
    pub config: BenchConfig,
    pub kernels: Vec<KernelDigestRecord>,
    pub bench1_filter_sum: Bench1Result,
    pub bench2_btree_lookup: Bench2Result,
    pub bench3_varint_decode: Bench3Result,
    pub bench4_wal_checksum: Bench4Result,
    pub bench5_full_sql_engine: Bench5Result,
    pub honest_scope_notes: HonestScopeNotes,
    pub receipt_blake3: String,
}

/// Raw outputs from every competitor across all 5 benchmarks, used for fail-closed equality checks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RawOutputsBundle {
    pub b1_sqlite3_scan_count: u64,
    pub b1_sqlite3_scan_sum: i64,
    pub b1_sqlite3_idx_count: u64,
    pub b1_sqlite3_idx_sum: i64,
    pub b1_clang_count: u64,
    pub b1_clang_sum: i64,
    pub b1_noble_count: u64,
    pub b1_noble_sum: i64,
    pub b2_sqlite3_hits: u64,
    pub b2_sqlite3_val_sum: u64,
    pub b2_sqlite3_checksum: u64,
    pub b2_clang_hits: u64,
    pub b2_clang_val_sum: u64,
    pub b2_clang_checksum: u64,
    pub b2_noble_hits: u64,
    pub b2_noble_val_sum: u64,
    pub b2_noble_checksum: u64,
    pub b3_clang_count: u64,
    pub b3_clang_sum: u64,
    pub b3_clang_checksum: u64,
    pub b3_noble_count: u64,
    pub b3_noble_sum: u64,
    pub b3_noble_checksum: u64,
    pub b4_clang_s0: u32,
    pub b4_clang_s1: u32,
    pub b4_noble_s0: u32,
    pub b4_noble_s1: u32,
    pub b5_sqlite3_point_found: u64,
    pub b5_sqlite3_point_sum: i64,
    pub b5_sqlite3_point_checksum: u64,
    pub b5_sqlite3_range_count: i64,
    pub b5_sqlite3_range_sum: i64,
    pub b5_sqlite3_range_min: i64,
    pub b5_sqlite3_range_max: i64,
    pub b5_noble_point_found: u64,
    pub b5_noble_point_sum: i64,
    pub b5_noble_point_checksum: u64,
    pub b5_noble_range_count: i64,
    pub b5_noble_range_sum: i64,
    pub b5_noble_range_min: i64,
    pub b5_noble_range_max: i64,
    pub b5_interop_row_count: i64,
    pub b5_interop_range_count: i64,
    pub b5_interop_range_sum: i64,
    pub b5_interop_range_min: i64,
    pub b5_interop_range_max: i64,
    pub b5_interop_integrity_check: String,
}

/// Complete output of `run_head_to_head_race`, pairing the receipt with the raw multi-competitor outputs.
#[derive(Debug, Clone, PartialEq)]
pub struct RaceOutcome {
    pub receipt: RaceReceipt,
    pub raw_outputs: RawOutputsBundle,
}

/// RAII temporary directory guard (always cleaned up on drop).
struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, BenchError> {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = env::temp_dir().join(format!("noble-sqlite-bench-{prefix}-{pid}-{seq}"));
        fs::create_dir_all(&dir)
            .map_err(|e| BenchError::Io(format!("create tempdir `{}`: {e}", dir.display())))?;
        Ok(Self { path: dir })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Check host CPU `/proc/cpuinfo` for AVX-512F support.
pub fn host_has_avx512f() -> bool {
    let Ok(info) = fs::read_to_string("/proc/cpuinfo") else {
        return false;
    };
    info.lines()
        .find(|line| line.starts_with("flags"))
        .map(|flags| flags.split_whitespace().any(|tok| tok == "avx512f"))
        .unwrap_or(false)
}

/// Detect the host CPU model name from `/proc/cpuinfo`.
pub fn detect_cpu_model() -> String {
    let Ok(info) = fs::read_to_string("/proc/cpuinfo") else {
        return "unknown".to_string();
    };
    info.lines()
        .find(|line| line.starts_with("model name"))
        .and_then(|line| line.split_once(':'))
        .map(|(_, val)| val.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

/// Detect the current Git commit SHA (or `"unknown"` outside a repo).
pub fn detect_git_commit() -> String {
    let out = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .output();
    match out {
        Ok(o) if o.status.success() => {
            let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
            if s.is_empty() {
                "unknown".to_string()
            } else {
                s
            }
        }
        Ok(_) | Err(_) => "unknown".to_string(),
    }
}

fn non_empty_env_path(key: &str) -> Option<PathBuf> {
    env::var(key).ok().and_then(|raw| {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            None
        } else {
            Some(PathBuf::from(trimmed))
        }
    })
}

/// Probe C compiler (`NOBLE_CLANG`, `CC`, `clang`, `cc`, `gcc`) and optional SQLite include/lib dirs.
/// Never hardcodes Nix store paths.
pub fn probe_toolchain() -> Result<ToolchainConfig, BenchError> {
    let mut candidates: Vec<String> = Vec::new();
    for key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = env::var(key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                candidates.push(trimmed.to_string());
            }
        }
    }
    for fallback in ["clang", "cc", "gcc"] {
        candidates.push(fallback.to_string());
    }

    let mut chosen: Option<(String, String)> = None;
    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("--version").output() {
            if out.status.success() {
                let first_line = String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("unknown")
                    .trim()
                    .to_string();
                chosen = Some((cand, first_line));
                break;
            }
        }
    }

    let (compiler, compiler_version) = chosen.ok_or_else(|| {
        BenchError::ToolchainProbe(
            "no C11 compiler found (checked NOBLE_CLANG, CC, clang, cc, gcc)".to_string(),
        )
    })?;

    let sqlite3_include = non_empty_env_path("NOBLE_SQLITE3_INCLUDE");
    let sqlite3_lib = non_empty_env_path("NOBLE_SQLITE3_LIB");

    Ok(ToolchainConfig {
        compiler,
        compiler_version,
        sqlite3_include,
        sqlite3_lib,
    })
}

/// Fail-closed BLAKE3-256 verification of raw native kernel bytes prior to `PROT_READ | PROT_EXEC`.
pub fn verify_kernel_bytes_digest(
    name: &str,
    bytes: &[u8],
    expected_len: usize,
    expected_blake3: &str,
) -> Result<(), BenchError> {
    if bytes.len() != expected_len {
        return Err(BenchError::KernelDigestMismatch {
            kernel: name.to_string(),
            expected: format!("len={expected_len}, blake3={expected_blake3}"),
            actual: format!("len={}", bytes.len()),
        });
    }
    let actual_hex = blake3::hash(bytes).to_hex().to_string();
    if actual_hex != expected_blake3 {
        return Err(BenchError::KernelDigestMismatch {
            kernel: name.to_string(),
            expected: expected_blake3.to_string(),
            actual: actual_hex,
        });
    }
    Ok(())
}

/// Emit all 4 verified SQLite kernels and verify every byte digest against the pinned Lean constants.
pub fn emit_and_verify_kernels() -> Result<[EmittedSqlKernel; 4], BenchError> {
    let kernels = emit_all_sql_kernels()
        .map_err(|e| BenchError::KernelEmit(format!("emit_all_sql_kernels: {e}")))?;

    let pinned: [(&str, usize, &str); 4] = [
        (
            "sql_filter_sum_avx512",
            SQL_FILTER_SUM_AVX512_LEN,
            SQL_FILTER_SUM_AVX512_BLAKE3,
        ),
        (
            "sql_btree_bsearch_x86",
            SQL_BTREE_BSEARCH_X86_LEN,
            SQL_BTREE_BSEARCH_X86_BLAKE3,
        ),
        (
            "sql_varint_batch_x86",
            SQL_VARINT_BATCH_X86_LEN,
            SQL_VARINT_BATCH_X86_BLAKE3,
        ),
        (
            "sql_wal_checksum_x86",
            SQL_WAL_CHECKSUM_X86_LEN,
            SQL_WAL_CHECKSUM_X86_BLAKE3,
        ),
    ];

    for (k, (name, exp_len, exp_hash)) in kernels.iter().zip(pinned.iter()) {
        if k.name != *name {
            return Err(BenchError::KernelEmit(format!(
                "kernel name order mismatch: expected `{name}`, got `{}`",
                k.name
            )));
        }
        verify_kernel_bytes_digest(&k.name, &k.text_bytes, *exp_len, exp_hash)?;
    }

    Ok(kernels)
}

/// Build and fail-closed double-verify the real fat multi-arch `noble-sqlite.npkg`.
pub fn build_and_verify_sqlite_npkg() -> Result<(BuiltSqliteNpkg, VerifiedSqliteNpkgHandle), BenchError>
{
    let built = build_sqlite_npkg()
        .map_err(|e| BenchError::EngineError(format!("build_sqlite_npkg failed: {e}")))?;
    let handle = load_and_verify_npkg_bytes(&built.npkg_bytes)
        .map_err(|e| BenchError::EngineError(format!("verify_sqlite_npkg failed: {e}")))?;
    Ok((built, handle))
}

/// Fail-closed bit-exact equality verification across all competitors on all 5 benchmarks.
pub fn verify_race_outputs(raw: &RawOutputsBundle) -> Result<(), BenchError> {
    let RawOutputsBundle {
        b1_sqlite3_scan_count,
        b1_sqlite3_scan_sum,
        b1_sqlite3_idx_count,
        b1_sqlite3_idx_sum,
        b1_clang_count,
        b1_clang_sum,
        b1_noble_count,
        b1_noble_sum,
        b2_sqlite3_hits,
        b2_sqlite3_val_sum,
        b2_sqlite3_checksum,
        b2_clang_hits,
        b2_clang_val_sum,
        b2_clang_checksum,
        b2_noble_hits,
        b2_noble_val_sum,
        b2_noble_checksum,
        b3_clang_count,
        b3_clang_sum,
        b3_clang_checksum,
        b3_noble_count,
        b3_noble_sum,
        b3_noble_checksum,
        b4_clang_s0,
        b4_clang_s1,
        b4_noble_s0,
        b4_noble_s1,
        b5_sqlite3_point_found,
        b5_sqlite3_point_sum,
        b5_sqlite3_point_checksum,
        b5_sqlite3_range_count,
        b5_sqlite3_range_sum,
        b5_sqlite3_range_min,
        b5_sqlite3_range_max,
        b5_noble_point_found,
        b5_noble_point_sum,
        b5_noble_point_checksum,
        b5_noble_range_count,
        b5_noble_range_sum,
        b5_noble_range_min,
        b5_noble_range_max,
        b5_interop_row_count,
        b5_interop_range_count,
        b5_interop_range_sum,
        b5_interop_range_min,
        b5_interop_range_max,
        b5_interop_integrity_check,
    } = raw;

    // Bench 1: all 4 competitors must match bit-for-bit
    let b1_ref = (*b1_sqlite3_scan_count, *b1_sqlite3_scan_sum);
    if (*b1_sqlite3_idx_count, *b1_sqlite3_idx_sum) != b1_ref
        || (*b1_clang_count, *b1_clang_sum) != b1_ref
        || (*b1_noble_count, *b1_noble_sum) != b1_ref
    {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench1_filter_sum".to_string(),
            detail: format!(
                "sqlite3_scan={b1_ref:?}, sqlite3_idx=({}, {}), clang=({}, {}), noble=({}, {})",
                b1_sqlite3_idx_count,
                b1_sqlite3_idx_sum,
                b1_clang_count,
                b1_clang_sum,
                b1_noble_count,
                b1_noble_sum
            ),
        });
    }

    // Bench 2: all 3 competitors must match bit-for-bit
    let b2_ref = (*b2_sqlite3_hits, *b2_sqlite3_val_sum, *b2_sqlite3_checksum);
    if (*b2_clang_hits, *b2_clang_val_sum, *b2_clang_checksum) != b2_ref
        || (*b2_noble_hits, *b2_noble_val_sum, *b2_noble_checksum) != b2_ref
    {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench2_btree_lookup".to_string(),
            detail: format!(
                "sqlite3=({}, {}, 0x{:016x}), clang=({}, {}, 0x{:016x}), noble=({}, {}, 0x{:016x})",
                b2_sqlite3_hits,
                b2_sqlite3_val_sum,
                b2_sqlite3_checksum,
                b2_clang_hits,
                b2_clang_val_sum,
                b2_clang_checksum,
                b2_noble_hits,
                b2_noble_val_sum,
                b2_noble_checksum
            ),
        });
    }

    // Bench 3: Clang -O3 varint == Noble varint
    if (*b3_clang_count, *b3_clang_sum, *b3_clang_checksum)
        != (*b3_noble_count, *b3_noble_sum, *b3_noble_checksum)
    {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench3_varint_decode".to_string(),
            detail: format!(
                "clang=({}, {}, 0x{:016x}), noble=({}, {}, 0x{:016x})",
                b3_clang_count,
                b3_clang_sum,
                b3_clang_checksum,
                b3_noble_count,
                b3_noble_sum,
                b3_noble_checksum
            ),
        });
    }

    // Bench 4: Clang -O3 WAL checksum == Noble WAL checksum
    if (*b4_clang_s0, *b4_clang_s1) != (*b4_noble_s0, *b4_noble_s1) {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench4_wal_checksum".to_string(),
            detail: format!(
                "clang=(0x{:08x}, 0x{:08x}), noble=(0x{:08x}, 0x{:08x})",
                b4_clang_s0, b4_clang_s1, b4_noble_s0, b4_noble_s1
            ),
        });
    }

    // Bench 5: libsqlite3 WAL engine == 100% Pure .nssa .npkg SQLite == official libsqlite3 interop
    if (*b5_sqlite3_point_found, *b5_sqlite3_point_sum, *b5_sqlite3_point_checksum)
        != (*b5_noble_point_found, *b5_noble_point_sum, *b5_noble_point_checksum)
    {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench5_point_lookups".to_string(),
            detail: format!(
                "sqlite3=({}, {}, 0x{:016x}), noble_npkg=({}, {}, 0x{:016x})",
                b5_sqlite3_point_found,
                b5_sqlite3_point_sum,
                b5_sqlite3_point_checksum,
                b5_noble_point_found,
                b5_noble_point_sum,
                b5_noble_point_checksum
            ),
        });
    }
    let b5_rng_ref = (
        *b5_sqlite3_range_count,
        *b5_sqlite3_range_sum,
        *b5_sqlite3_range_min,
        *b5_sqlite3_range_max,
    );
    let b5_rng_noble = (
        *b5_noble_range_count,
        *b5_noble_range_sum,
        *b5_noble_range_min,
        *b5_noble_range_max,
    );
    let b5_rng_interop = (
        *b5_interop_range_count,
        *b5_interop_range_sum,
        *b5_interop_range_min,
        *b5_interop_range_max,
    );
    if b5_rng_noble != b5_rng_ref || b5_rng_interop != b5_rng_ref {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench5_range_agg".to_string(),
            detail: format!(
                "sqlite3={b5_rng_ref:?}, noble_npkg={b5_rng_noble:?}, interop={b5_rng_interop:?}"
            ),
        });
    }
    if b5_interop_integrity_check != "ok" {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench5_sqlite3_interop_integrity".to_string(),
            detail: format!(
                "official libsqlite3 PRAGMA integrity_check on .npkg DB returned `{b5_interop_integrity_check}` (expected `ok`)"
            ),
        });
    }
    if *b5_interop_row_count <= 0 {
        return Err(BenchError::ResultMismatch {
            benchmark: "bench5_sqlite3_interop_rows".to_string(),
            detail: format!("expected positive row count, got {b5_interop_row_count}"),
        });
    }

    Ok(())
}

/// Helper to feed a length-prefixed UTF-8 string into a BLAKE3 hasher.
fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// Helper to feed a canonical IEEE-754 `f64` bit pattern into a BLAKE3 hasher.
fn hash_f64(h: &mut blake3::Hasher, v: f64) {
    let norm = if v == 0.0 { 0.0_f64 } else { v };
    h.update(&norm.to_bits().to_le_bytes());
}

fn hash_bench5_engine_metrics(h: &mut blake3::Hasher, m: &Bench5EngineMetrics) {
    let Bench5EngineMetrics {
        bulk_insert_wal_commit_ms,
        point_lookups_ms,
        point_lookups_ns_per_op,
        range_agg_ms,
        integrity_check_ms,
        total_ms,
    } = *m;
    hash_f64(h, bulk_insert_wal_commit_ms);
    hash_f64(h, point_lookups_ms);
    hash_f64(h, point_lookups_ns_per_op);
    hash_f64(h, range_agg_ms);
    hash_f64(h, integrity_check_ms);
    hash_f64(h, total_ms);
}

/// Compute the deterministic domain-separated BLAKE3-256 digest over EVERY field of `RaceReceipt`
/// (excluding `receipt_blake3` itself).
///
/// Strictly forbids `..` struct wildcards: adding any field to `RaceReceipt` or any nested
/// struct is an immediate compile error until bound into this digest.
pub fn compute_receipt_digest(receipt: &RaceReceipt) -> String {
    let RaceReceipt {
        schema_version,
        git_commit,
        cpu_model,
        compiler_version,
        sqlite3_version,
        config,
        kernels,
        bench1_filter_sum,
        bench2_btree_lookup,
        bench3_varint_decode,
        bench4_wal_checksum,
        bench5_full_sql_engine,
        honest_scope_notes,
        receipt_blake3,
    } = receipt;
    let _previous_digest_ignored_by_design = receipt_blake3;

    let mut h = blake3::Hasher::new();
    h.update(b"noble-sqlite-bench-receipt-digest/v2\0");
    hash_str(&mut h, schema_version);
    hash_str(&mut h, git_commit);
    hash_str(&mut h, cpu_model);
    hash_str(&mut h, compiler_version);
    hash_str(&mut h, sqlite3_version);

    let BenchConfig {
        bench1_rows,
        bench2_keys,
        bench2_lookups,
        bench3_varints,
        bench4_frames,
        bench5_rows,
        bench5_point_lookups,
    } = *config;
    h.update(&bench1_rows.to_le_bytes());
    h.update(&bench2_keys.to_le_bytes());
    h.update(&bench2_lookups.to_le_bytes());
    h.update(&bench3_varints.to_le_bytes());
    h.update(&bench4_frames.to_le_bytes());
    h.update(&bench5_rows.to_le_bytes());
    h.update(&bench5_point_lookups.to_le_bytes());

    h.update(&(kernels.len() as u64).to_le_bytes());
    for k in kernels {
        let KernelDigestRecord {
            name,
            isa_required,
            text_len,
            text_blake3,
            static_stack_bound_bytes,
            verification_tier,
            lean_proof_module,
        } = k;
        hash_str(&mut h, name);
        hash_str(&mut h, isa_required);
        h.update(&(*text_len as u64).to_le_bytes());
        hash_str(&mut h, text_blake3);
        h.update(&(*static_stack_bound_bytes as u64).to_le_bytes());
        hash_str(&mut h, verification_tier);
        hash_str(&mut h, lean_proof_module);
    }

    let Bench1Result {
        rows,
        lo,
        hi,
        matched_count,
        matched_sum,
        sqlite3_scan_ms,
        sqlite3_scan_gbps,
        sqlite3_indexed_ms,
        sqlite3_indexed_gbps,
        clang_o3_ms,
        clang_o3_gbps,
        noble_avx512_ms,
        noble_avx512_gbps,
        speedup_noble_vs_sqlite3_scan,
        speedup_noble_vs_sqlite3_indexed,
        speedup_noble_vs_clang_o3,
        bit_exact_equal,
    } = *bench1_filter_sum;
    h.update(&rows.to_le_bytes());
    h.update(&lo.to_le_bytes());
    h.update(&hi.to_le_bytes());
    h.update(&matched_count.to_le_bytes());
    h.update(&matched_sum.to_le_bytes());
    hash_f64(&mut h, sqlite3_scan_ms);
    hash_f64(&mut h, sqlite3_scan_gbps);
    hash_f64(&mut h, sqlite3_indexed_ms);
    hash_f64(&mut h, sqlite3_indexed_gbps);
    hash_f64(&mut h, clang_o3_ms);
    hash_f64(&mut h, clang_o3_gbps);
    hash_f64(&mut h, noble_avx512_ms);
    hash_f64(&mut h, noble_avx512_gbps);
    hash_f64(&mut h, speedup_noble_vs_sqlite3_scan);
    hash_f64(&mut h, speedup_noble_vs_sqlite3_indexed);
    hash_f64(&mut h, speedup_noble_vs_clang_o3);
    h.update(&[u8::from(bit_exact_equal)]);

    let Bench2Result {
        table_keys,
        lookups,
        hits,
        val_sum,
        result_checksum,
        sqlite3_prepared_ms,
        sqlite3_prepared_ns_per_op,
        clang_o3_bsearch_ms,
        clang_o3_bsearch_ns_per_op,
        noble_bsearch_ms,
        noble_bsearch_ns_per_op,
        speedup_noble_vs_sqlite3,
        speedup_noble_vs_clang_o3,
        bit_exact_equal,
    } = *bench2_btree_lookup;
    h.update(&table_keys.to_le_bytes());
    h.update(&lookups.to_le_bytes());
    h.update(&hits.to_le_bytes());
    h.update(&val_sum.to_le_bytes());
    h.update(&result_checksum.to_le_bytes());
    hash_f64(&mut h, sqlite3_prepared_ms);
    hash_f64(&mut h, sqlite3_prepared_ns_per_op);
    hash_f64(&mut h, clang_o3_bsearch_ms);
    hash_f64(&mut h, clang_o3_bsearch_ns_per_op);
    hash_f64(&mut h, noble_bsearch_ms);
    hash_f64(&mut h, noble_bsearch_ns_per_op);
    hash_f64(&mut h, speedup_noble_vs_sqlite3);
    hash_f64(&mut h, speedup_noble_vs_clang_o3);
    h.update(&[u8::from(bit_exact_equal)]);

    let Bench3Result {
        varints,
        encoded_bytes,
        decoded_count,
        decoded_sum,
        decoded_checksum,
        clang_o3_ms,
        clang_o3_ns_per_varint,
        clang_o3_out_gbps,
        noble_varint_ms,
        noble_varint_ns_per_varint,
        noble_varint_out_gbps,
        speedup_noble_vs_clang_o3,
        bit_exact_equal,
    } = *bench3_varint_decode;
    h.update(&varints.to_le_bytes());
    h.update(&encoded_bytes.to_le_bytes());
    h.update(&decoded_count.to_le_bytes());
    h.update(&decoded_sum.to_le_bytes());
    h.update(&decoded_checksum.to_le_bytes());
    hash_f64(&mut h, clang_o3_ms);
    hash_f64(&mut h, clang_o3_ns_per_varint);
    hash_f64(&mut h, clang_o3_out_gbps);
    hash_f64(&mut h, noble_varint_ms);
    hash_f64(&mut h, noble_varint_ns_per_varint);
    hash_f64(&mut h, noble_varint_out_gbps);
    hash_f64(&mut h, speedup_noble_vs_clang_o3);
    h.update(&[u8::from(bit_exact_equal)]);

    let Bench4Result {
        frames,
        frame_bytes,
        total_bytes,
        final_s0,
        final_s1,
        clang_o3_ms,
        clang_o3_ns_per_frame,
        clang_o3_gbps,
        noble_wal_ms,
        noble_wal_ns_per_frame,
        noble_wal_gbps,
        speedup_noble_vs_clang_o3,
        bit_exact_equal,
    } = *bench4_wal_checksum;
    h.update(&frames.to_le_bytes());
    h.update(&frame_bytes.to_le_bytes());
    h.update(&total_bytes.to_le_bytes());
    h.update(&final_s0.to_le_bytes());
    h.update(&final_s1.to_le_bytes());
    hash_f64(&mut h, clang_o3_ms);
    hash_f64(&mut h, clang_o3_ns_per_frame);
    hash_f64(&mut h, clang_o3_gbps);
    hash_f64(&mut h, noble_wal_ms);
    hash_f64(&mut h, noble_wal_ns_per_frame);
    hash_f64(&mut h, noble_wal_gbps);
    hash_f64(&mut h, speedup_noble_vs_clang_o3);
    h.update(&[u8::from(bit_exact_equal)]);

    let Bench5Result {
        npkg_total_bytes,
        npkg_blake3,
        nssa_parser_bytes,
        nssa_pager_bytes,
        nssa_wal_bytes,
        rows,
        point_lookups,
        point_found_count,
        point_val_sum,
        point_checksum,
        range_lo,
        range_hi,
        range_count,
        range_sum,
        range_min,
        range_max,
        noble_db_pages,
        noble_db_file_bytes,
        noble_wal_frames,
        noble_wal_file_bytes,
        noble_sqlite3_interop_integrity_check,
        sqlite3_wal_mode,
        sqlite3,
        noble_nssa_npkg,
        speedup_noble_vs_sqlite3_total,
        ratio_noble_vs_sqlite3_total,
        bit_exact_equal,
    } = bench5_full_sql_engine;
    h.update(&(*npkg_total_bytes as u64).to_le_bytes());
    hash_str(&mut h, npkg_blake3);
    h.update(&(*nssa_parser_bytes as u64).to_le_bytes());
    h.update(&(*nssa_pager_bytes as u64).to_le_bytes());
    h.update(&(*nssa_wal_bytes as u64).to_le_bytes());
    h.update(&rows.to_le_bytes());
    h.update(&point_lookups.to_le_bytes());
    h.update(&point_found_count.to_le_bytes());
    h.update(&point_val_sum.to_le_bytes());
    h.update(&point_checksum.to_le_bytes());
    h.update(&range_lo.to_le_bytes());
    h.update(&range_hi.to_le_bytes());
    h.update(&range_count.to_le_bytes());
    h.update(&range_sum.to_le_bytes());
    h.update(&range_min.to_le_bytes());
    h.update(&range_max.to_le_bytes());
    h.update(&noble_db_pages.to_le_bytes());
    h.update(&noble_db_file_bytes.to_le_bytes());
    h.update(&noble_wal_frames.to_le_bytes());
    h.update(&noble_wal_file_bytes.to_le_bytes());
    hash_str(&mut h, noble_sqlite3_interop_integrity_check);
    hash_str(&mut h, sqlite3_wal_mode);
    hash_bench5_engine_metrics(&mut h, sqlite3);
    hash_bench5_engine_metrics(&mut h, noble_nssa_npkg);
    hash_f64(&mut h, *speedup_noble_vs_sqlite3_total);
    hash_f64(&mut h, *ratio_noble_vs_sqlite3_total);
    h.update(&[u8::from(*bit_exact_equal)]);

    let HonestScopeNotes {
        lean_proved_scope,
        nssa_npkg_engine_scope,
        fairness_methodology,
        residual_assumptions,
    } = honest_scope_notes;
    hash_str(&mut h, lean_proved_scope);
    hash_str(&mut h, nssa_npkg_engine_scope);
    hash_str(&mut h, fairness_methodology);
    h.update(&(residual_assumptions.len() as u64).to_le_bytes());
    for item in residual_assumptions {
        hash_str(&mut h, item);
    }

    h.finalize().to_hex().to_string()
}

/// JSON payload emitted by the dynamically compiled C11 benchmark runner.
#[derive(Debug, Deserialize)]
struct CRunnerJson {
    sqlite3_version: String,
    b1_lo: i64,
    b1_hi: i64,
    b1_sqlite3_scan_count: u64,
    b1_sqlite3_scan_sum: i64,
    b1_sqlite3_scan_ms: f64,
    b1_sqlite3_idx_count: u64,
    b1_sqlite3_idx_sum: i64,
    b1_sqlite3_idx_ms: f64,
    b1_clang_count: u64,
    b1_clang_sum: i64,
    b1_clang_ms: f64,
    b1_noble_count: u64,
    b1_noble_sum: i64,
    b1_noble_ms: f64,
    b2_sqlite3_hits: u64,
    b2_sqlite3_val_sum: u64,
    b2_sqlite3_checksum: u64,
    b2_sqlite3_ms: f64,
    b2_clang_hits: u64,
    b2_clang_val_sum: u64,
    b2_clang_checksum: u64,
    b2_clang_ms: f64,
    b2_noble_hits: u64,
    b2_noble_val_sum: u64,
    b2_noble_checksum: u64,
    b2_noble_ms: f64,
    b3_encoded_bytes: u64,
    b3_clang_count: u64,
    b3_clang_sum: u64,
    b3_clang_checksum: u64,
    b3_clang_ms: f64,
    b3_noble_count: u64,
    b3_noble_sum: u64,
    b3_noble_checksum: u64,
    b3_noble_ms: f64,
    b4_clang_s0: u32,
    b4_clang_s1: u32,
    b4_clang_ms: f64,
    b4_noble_s0: u32,
    b4_noble_s1: u32,
    b4_noble_ms: f64,
    b5_sqlite3_wal_mode: String,
    b5_sqlite3_insert_ms: f64,
    b5_sqlite3_lookup_ms: f64,
    b5_sqlite3_range_ms: f64,
    b5_sqlite3_integrity_ms: f64,
    b5_sqlite3_point_found: u64,
    b5_sqlite3_point_sum: i64,
    b5_sqlite3_point_checksum: u64,
    b5_sqlite3_range_count: i64,
    b5_sqlite3_range_sum: i64,
    b5_sqlite3_range_min: i64,
    b5_sqlite3_range_max: i64,
    b5_noble_insert_ms: f64,
    b5_noble_lookup_ms: f64,
    b5_noble_range_ms: f64,
    b5_noble_integrity_ms: f64,
    b5_noble_point_found: u64,
    b5_noble_point_sum: i64,
    b5_noble_point_checksum: u64,
    b5_noble_range_count: i64,
    b5_noble_range_sum: i64,
    b5_noble_range_min: i64,
    b5_noble_range_max: i64,
    b5_noble_db_pages: u32,
    b5_noble_db_bytes: u64,
    b5_noble_wal_frames: u64,
    b5_noble_wal_bytes: u64,
    b5_interop_integrity_check: String,
    b5_interop_row_count: i64,
    b5_interop_range_count: i64,
    b5_interop_range_sum: i64,
    b5_interop_range_min: i64,
    b5_interop_range_max: i64,
}

/// Compile the C11 benchmark runner in `work_dir` using `toolchain` with `-O3 -march=native`.
fn compile_c_runner(work_dir: &Path, toolchain: &ToolchainConfig) -> Result<PathBuf, BenchError> {
    let src_path = work_dir.join("race_runner.c");
    let bin_path = work_dir.join("race_runner");
    fs::write(&src_path, C11_RACE_RUNNER_SRC)
        .map_err(|e| BenchError::Io(format!("write C11 runner source: {e}")))?;

    let mut cmd = Command::new(&toolchain.compiler);
    cmd.env("NIX_ENFORCE_NO_NATIVE", "0")
        .arg("-std=c11")
        .arg("-O3")
        .arg("-march=native")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror");

    if let Some(inc) = &toolchain.sqlite3_include {
        cmd.arg("-I").arg(inc);
    }
    cmd.arg(&src_path).arg("-o").arg(&bin_path);
    if let Some(lib) = &toolchain.sqlite3_lib {
        cmd.arg("-L").arg(lib);
        cmd.arg(format!("-Wl,-rpath,{}", lib.display()));
    }
    cmd.arg("-lsqlite3");

    let out = cmd
        .output()
        .map_err(|e| BenchError::CompileFailed(format!("spawn `{}`: {e}", toolchain.compiler)))?;
    if !out.status.success() {
        return Err(BenchError::CompileFailed(format!(
            "compiler `{}` failed (status {}):\nstdout: {}\nstderr: {}",
            toolchain.compiler,
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    Ok(bin_path)
}

/// Execute the C11 runner against all 7 verified x86-64 binaries extracted from `noble-sqlite.npkg`:
/// 4 superopt leaves (`k0..k3`) + 3 pure `.nssa` SQLite engine modules (`parser`, `pager`, `wal`).
pub fn run_c_runner_with_all_symbols(
    toolchain: &ToolchainConfig,
    config: BenchConfig,
    leaf_bytes: [&[u8]; 4],
    leaf_digests: [&str; 4],
    nssa_bytes: [&[u8]; 3],
    nssa_digests: [&str; 3],
) -> Result<(String, PathBuf, PathBuf), BenchError> {
    let tmp = TempDirGuard::new("c-runner")?;
    let bin_path = compile_c_runner(tmp.path(), toolchain)?;

    let k_paths = [
        tmp.path().join("sql_filter_sum_avx512.bin"),
        tmp.path().join("sql_btree_bsearch_x86.bin"),
        tmp.path().join("sql_varint_batch_x86.bin"),
        tmp.path().join("sql_wal_checksum_x86.bin"),
    ];
    for (p, bytes) in k_paths.iter().zip(leaf_bytes.iter()) {
        fs::write(p, bytes)
            .map_err(|e| BenchError::Io(format!("write leaf bin `{}`: {e}", p.display())))?;
    }

    let n_paths = [
        tmp.path().join("sql_parse_to_vdbe.bin"),
        tmp.path().join("sql_pager_btree_exec.bin"),
        tmp.path().join("sql_wal_engine_exec.bin"),
    ];
    for (p, bytes) in n_paths.iter().zip(nssa_bytes.iter()) {
        fs::write(p, bytes)
            .map_err(|e| BenchError::Io(format!("write nssa bin `{}`: {e}", p.display())))?;
    }

    let sqlite3_bench5_db = tmp.path().join("sqlite3_bench5.db");
    let noble_bench5_db = tmp.path().join("noble_npkg_bench5.db");

    let out = Command::new(&bin_path)
        .arg(&k_paths[0])
        .arg(leaf_digests[0])
        .arg(&k_paths[1])
        .arg(leaf_digests[1])
        .arg(&k_paths[2])
        .arg(leaf_digests[2])
        .arg(&k_paths[3])
        .arg(leaf_digests[3])
        .arg(&n_paths[0])
        .arg(nssa_digests[0])
        .arg(&n_paths[1])
        .arg(nssa_digests[1])
        .arg(&n_paths[2])
        .arg(nssa_digests[2])
        .arg(&sqlite3_bench5_db)
        .arg(&noble_bench5_db)
        .arg(config.bench1_rows.to_string())
        .arg(config.bench2_keys.to_string())
        .arg(config.bench2_lookups.to_string())
        .arg(config.bench3_varints.to_string())
        .arg(config.bench4_frames.to_string())
        .arg(config.bench5_rows.to_string())
        .arg(config.bench5_point_lookups.to_string())
        .output()
        .map_err(|e| BenchError::RunnerExec(format!("execute C11 runner: {e}")))?;

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        if out.status.code() == Some(42) || stderr.contains("E_BENCH_KERNEL_DIGEST") {
            return Err(BenchError::KernelDigestMismatch {
                kernel: "c_runner_pre_mprotect_blake3".to_string(),
                expected: "verified BLAKE3 digest".to_string(),
                actual: stderr,
            });
        }
        return Err(BenchError::RunnerExec(format!(
            "C11 runner exited with status {:?}: {}",
            out.status.code(),
            stderr
        )));
    }

    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| BenchError::OutputParse(format!("C11 runner stdout not UTF-8: {e}")))?;
    Ok((stdout, sqlite3_bench5_db, noble_bench5_db))
}

/// Convenience wrapper for exercising the in-C pre-`mprotect(PROT_READ|PROT_EXEC)` tamper rejection
/// negative control on the 4 superopt leaves while supplying valid `.nssa` engine symbols.
pub fn run_c_runner_with_kernel_files(
    toolchain: &ToolchainConfig,
    config: BenchConfig,
    kernel_bytes: [&[u8]; 4],
    expected_digests: [&str; 4],
) -> Result<(String, PathBuf), BenchError> {
    let (_built, handle) = build_and_verify_sqlite_npkg()?;
    let (stdout, sqlite_db, _noble_db) = run_c_runner_with_all_symbols(
        toolchain,
        config,
        kernel_bytes,
        expected_digests,
        [
            handle.parser_x86().bytes(),
            handle.pager_x86().bytes(),
            handle.wal_x86().bytes(),
        ],
        [
            handle.parser_x86().text_blake3(),
            handle.pager_x86().text_blake3(),
            handle.wal_x86().text_blake3(),
        ],
    )?;
    Ok((stdout, sqlite_db))
}

/// Run all 5 head-to-head benchmarks using the real verified `noble-sqlite.npkg`, verify 100%
/// bit-exact output equality across every competitor + official `libsqlite3` `PRAGMA integrity_check = ok`,
/// and return the content-addressed `RaceReceipt` + `RawOutputsBundle`.
pub fn run_head_to_head_race(config: BenchConfig) -> Result<RaceOutcome, BenchError> {
    if !host_has_avx512f() {
        return Err(BenchError::MissingCpuFeature(
            "host CPU lacks required avx512f feature for sql_filter_sum_avx512".to_string(),
        ));
    }

    let toolchain = probe_toolchain()?;
    let kernels = emit_and_verify_kernels()?;

    // Build and double-verify the real fat multi-arch `noble-sqlite.npkg`!
    let (built_npkg, npkg_handle) = build_and_verify_sqlite_npkg()?;

    // Cross-check that the 4 superopt leaves extracted from `noble-sqlite.npkg` match
    // the triple-kernel-proved Lean constants bit-for-bit.
    let leaves = npkg_handle.superopt_leaves().ok_or_else(|| {
        BenchError::EngineError("noble-sqlite.npkg missing bundled superopt leaves".to_string())
    })?;
    for (leaf_npkg, k) in leaves.iter().zip(kernels.iter()) {
        verify_kernel_bytes_digest(
            leaf_npkg.name(),
            leaf_npkg.bytes(),
            k.text_len,
            &k.text_blake3,
        )?;
    }

    let (c_stdout, _sqlite_db_path, _noble_db_path) = run_c_runner_with_all_symbols(
        &toolchain,
        config,
        [
            leaves[0].bytes(),
            leaves[1].bytes(),
            leaves[2].bytes(),
            leaves[3].bytes(),
        ],
        [
            leaves[0].text_blake3(),
            leaves[1].text_blake3(),
            leaves[2].text_blake3(),
            leaves[3].text_blake3(),
        ],
        [
            npkg_handle.parser_x86().bytes(),
            npkg_handle.pager_x86().bytes(),
            npkg_handle.wal_x86().bytes(),
        ],
        [
            npkg_handle.parser_x86().text_blake3(),
            npkg_handle.pager_x86().text_blake3(),
            npkg_handle.wal_x86().text_blake3(),
        ],
    )?;

    let c_res: CRunnerJson = serde_json::from_str(&c_stdout).map_err(|e| {
        BenchError::OutputParse(format!(
            "failed to parse C11 runner JSON: {e}\nraw output:\n{c_stdout}"
        ))
    })?;

    let raw_outputs = RawOutputsBundle {
        b1_sqlite3_scan_count: c_res.b1_sqlite3_scan_count,
        b1_sqlite3_scan_sum: c_res.b1_sqlite3_scan_sum,
        b1_sqlite3_idx_count: c_res.b1_sqlite3_idx_count,
        b1_sqlite3_idx_sum: c_res.b1_sqlite3_idx_sum,
        b1_clang_count: c_res.b1_clang_count,
        b1_clang_sum: c_res.b1_clang_sum,
        b1_noble_count: c_res.b1_noble_count,
        b1_noble_sum: c_res.b1_noble_sum,
        b2_sqlite3_hits: c_res.b2_sqlite3_hits,
        b2_sqlite3_val_sum: c_res.b2_sqlite3_val_sum,
        b2_sqlite3_checksum: c_res.b2_sqlite3_checksum,
        b2_clang_hits: c_res.b2_clang_hits,
        b2_clang_val_sum: c_res.b2_clang_val_sum,
        b2_clang_checksum: c_res.b2_clang_checksum,
        b2_noble_hits: c_res.b2_noble_hits,
        b2_noble_val_sum: c_res.b2_noble_val_sum,
        b2_noble_checksum: c_res.b2_noble_checksum,
        b3_clang_count: c_res.b3_clang_count,
        b3_clang_sum: c_res.b3_clang_sum,
        b3_clang_checksum: c_res.b3_clang_checksum,
        b3_noble_count: c_res.b3_noble_count,
        b3_noble_sum: c_res.b3_noble_sum,
        b3_noble_checksum: c_res.b3_noble_checksum,
        b4_clang_s0: c_res.b4_clang_s0,
        b4_clang_s1: c_res.b4_clang_s1,
        b4_noble_s0: c_res.b4_noble_s0,
        b4_noble_s1: c_res.b4_noble_s1,
        b5_sqlite3_point_found: c_res.b5_sqlite3_point_found,
        b5_sqlite3_point_sum: c_res.b5_sqlite3_point_sum,
        b5_sqlite3_point_checksum: c_res.b5_sqlite3_point_checksum,
        b5_sqlite3_range_count: c_res.b5_sqlite3_range_count,
        b5_sqlite3_range_sum: c_res.b5_sqlite3_range_sum,
        b5_sqlite3_range_min: c_res.b5_sqlite3_range_min,
        b5_sqlite3_range_max: c_res.b5_sqlite3_range_max,
        b5_noble_point_found: c_res.b5_noble_point_found,
        b5_noble_point_sum: c_res.b5_noble_point_sum,
        b5_noble_point_checksum: c_res.b5_noble_point_checksum,
        b5_noble_range_count: c_res.b5_noble_range_count,
        b5_noble_range_sum: c_res.b5_noble_range_sum,
        b5_noble_range_min: c_res.b5_noble_range_min,
        b5_noble_range_max: c_res.b5_noble_range_max,
        b5_interop_row_count: c_res.b5_interop_row_count,
        b5_interop_range_count: c_res.b5_interop_range_count,
        b5_interop_range_sum: c_res.b5_interop_range_sum,
        b5_interop_range_min: c_res.b5_interop_range_min,
        b5_interop_range_max: c_res.b5_interop_range_max,
        b5_interop_integrity_check: c_res.b5_interop_integrity_check.clone(),
    };

    // Fail-closed: assert 100% bit-exact equality across ALL 5 benchmarks!
    verify_race_outputs(&raw_outputs)?;

    let b1_bytes = (config.bench1_rows as f64) * 8.0;
    let gbps = |bytes: f64, ms: f64| -> f64 {
        if ms > 0.0 {
            bytes / (ms * 1_000_000.0)
        } else {
            0.0
        }
    };
    let ratio = |num: f64, den: f64| -> f64 {
        if den > 0.0 {
            num / den
        } else {
            0.0
        }
    };
    let ns_per = |ms: f64, ops: u64| -> f64 {
        if ops > 0 {
            (ms * 1_000_000.0) / (ops as f64)
        } else {
            0.0
        }
    };

    let bench1_filter_sum = Bench1Result {
        rows: config.bench1_rows,
        lo: c_res.b1_lo,
        hi: c_res.b1_hi,
        matched_count: c_res.b1_noble_count,
        matched_sum: c_res.b1_noble_sum,
        sqlite3_scan_ms: c_res.b1_sqlite3_scan_ms,
        sqlite3_scan_gbps: gbps(b1_bytes, c_res.b1_sqlite3_scan_ms),
        sqlite3_indexed_ms: c_res.b1_sqlite3_idx_ms,
        sqlite3_indexed_gbps: gbps(b1_bytes, c_res.b1_sqlite3_idx_ms),
        clang_o3_ms: c_res.b1_clang_ms,
        clang_o3_gbps: gbps(b1_bytes, c_res.b1_clang_ms),
        noble_avx512_ms: c_res.b1_noble_ms,
        noble_avx512_gbps: gbps(b1_bytes, c_res.b1_noble_ms),
        speedup_noble_vs_sqlite3_scan: ratio(c_res.b1_sqlite3_scan_ms, c_res.b1_noble_ms),
        speedup_noble_vs_sqlite3_indexed: ratio(c_res.b1_sqlite3_idx_ms, c_res.b1_noble_ms),
        speedup_noble_vs_clang_o3: ratio(c_res.b1_clang_ms, c_res.b1_noble_ms),
        bit_exact_equal: true,
    };

    let bench2_btree_lookup = Bench2Result {
        table_keys: config.bench2_keys,
        lookups: config.bench2_lookups,
        hits: c_res.b2_noble_hits,
        val_sum: c_res.b2_noble_val_sum,
        result_checksum: c_res.b2_noble_checksum,
        sqlite3_prepared_ms: c_res.b2_sqlite3_ms,
        sqlite3_prepared_ns_per_op: ns_per(c_res.b2_sqlite3_ms, config.bench2_lookups),
        clang_o3_bsearch_ms: c_res.b2_clang_ms,
        clang_o3_bsearch_ns_per_op: ns_per(c_res.b2_clang_ms, config.bench2_lookups),
        noble_bsearch_ms: c_res.b2_noble_ms,
        noble_bsearch_ns_per_op: ns_per(c_res.b2_noble_ms, config.bench2_lookups),
        speedup_noble_vs_sqlite3: ratio(c_res.b2_sqlite3_ms, c_res.b2_noble_ms),
        speedup_noble_vs_clang_o3: ratio(c_res.b2_clang_ms, c_res.b2_noble_ms),
        bit_exact_equal: true,
    };

    let b3_out_bytes = (config.bench3_varints as f64) * 8.0;
    let bench3_varint_decode = Bench3Result {
        varints: config.bench3_varints,
        encoded_bytes: c_res.b3_encoded_bytes,
        decoded_count: c_res.b3_noble_count,
        decoded_sum: c_res.b3_noble_sum,
        decoded_checksum: c_res.b3_noble_checksum,
        clang_o3_ms: c_res.b3_clang_ms,
        clang_o3_ns_per_varint: ns_per(c_res.b3_clang_ms, config.bench3_varints),
        clang_o3_out_gbps: gbps(b3_out_bytes, c_res.b3_clang_ms),
        noble_varint_ms: c_res.b3_noble_ms,
        noble_varint_ns_per_varint: ns_per(c_res.b3_noble_ms, config.bench3_varints),
        noble_varint_out_gbps: gbps(b3_out_bytes, c_res.b3_noble_ms),
        speedup_noble_vs_clang_o3: ratio(c_res.b3_clang_ms, c_res.b3_noble_ms),
        bit_exact_equal: true,
    };

    let b4_frame_bytes: u64 = 4096;
    let b4_total_bytes = config.bench4_frames * b4_frame_bytes;
    let bench4_wal_checksum = Bench4Result {
        frames: config.bench4_frames,
        frame_bytes: b4_frame_bytes,
        total_bytes: b4_total_bytes,
        final_s0: c_res.b4_noble_s0,
        final_s1: c_res.b4_noble_s1,
        clang_o3_ms: c_res.b4_clang_ms,
        clang_o3_ns_per_frame: ns_per(c_res.b4_clang_ms, config.bench4_frames),
        clang_o3_gbps: gbps(b4_total_bytes as f64, c_res.b4_clang_ms),
        noble_wal_ms: c_res.b4_noble_ms,
        noble_wal_ns_per_frame: ns_per(c_res.b4_noble_ms, config.bench4_frames),
        noble_wal_gbps: gbps(b4_total_bytes as f64, c_res.b4_noble_ms),
        speedup_noble_vs_clang_o3: ratio(c_res.b4_clang_ms, c_res.b4_noble_ms),
        bit_exact_equal: true,
    };

    let b5_sqlite3_total_ms = c_res.b5_sqlite3_insert_ms
        + c_res.b5_sqlite3_lookup_ms
        + c_res.b5_sqlite3_range_ms
        + c_res.b5_sqlite3_integrity_ms;
    let sqlite3_b5 = Bench5EngineMetrics {
        bulk_insert_wal_commit_ms: c_res.b5_sqlite3_insert_ms,
        point_lookups_ms: c_res.b5_sqlite3_lookup_ms,
        point_lookups_ns_per_op: ns_per(c_res.b5_sqlite3_lookup_ms, config.bench5_point_lookups),
        range_agg_ms: c_res.b5_sqlite3_range_ms,
        integrity_check_ms: c_res.b5_sqlite3_integrity_ms,
        total_ms: b5_sqlite3_total_ms,
    };

    let b5_noble_total_ms = c_res.b5_noble_insert_ms
        + c_res.b5_noble_lookup_ms
        + c_res.b5_noble_range_ms
        + c_res.b5_noble_integrity_ms;
    let noble_b5 = Bench5EngineMetrics {
        bulk_insert_wal_commit_ms: c_res.b5_noble_insert_ms,
        point_lookups_ms: c_res.b5_noble_lookup_ms,
        point_lookups_ns_per_op: ns_per(c_res.b5_noble_lookup_ms, config.bench5_point_lookups),
        range_agg_ms: c_res.b5_noble_range_ms,
        integrity_check_ms: c_res.b5_noble_integrity_ms,
        total_ms: b5_noble_total_ms,
    };

    let bench5_full_sql_engine = Bench5Result {
        npkg_total_bytes: built_npkg.npkg_bytes.len(),
        npkg_blake3: built_npkg.manifest.npkg_blake3,
        nssa_parser_bytes: npkg_handle.parser_x86().bytes().len(),
        nssa_pager_bytes: npkg_handle.pager_x86().bytes().len(),
        nssa_wal_bytes: npkg_handle.wal_x86().bytes().len(),
        rows: config.bench5_rows,
        point_lookups: config.bench5_point_lookups,
        point_found_count: c_res.b5_noble_point_found,
        point_val_sum: c_res.b5_noble_point_sum,
        point_checksum: c_res.b5_noble_point_checksum,
        range_lo: BENCH5_RANGE_LO,
        range_hi: BENCH5_RANGE_HI,
        range_count: c_res.b5_noble_range_count,
        range_sum: c_res.b5_noble_range_sum,
        range_min: c_res.b5_noble_range_min,
        range_max: c_res.b5_noble_range_max,
        noble_db_pages: c_res.b5_noble_db_pages,
        noble_db_file_bytes: c_res.b5_noble_db_bytes,
        noble_wal_frames: c_res.b5_noble_wal_frames,
        noble_wal_file_bytes: c_res.b5_noble_wal_bytes,
        noble_sqlite3_interop_integrity_check: c_res.b5_interop_integrity_check,
        sqlite3_wal_mode: c_res.b5_sqlite3_wal_mode,
        sqlite3: sqlite3_b5,
        noble_nssa_npkg: noble_b5,
        speedup_noble_vs_sqlite3_total: ratio(b5_sqlite3_total_ms, b5_noble_total_ms),
        ratio_noble_vs_sqlite3_total: ratio(b5_noble_total_ms, b5_sqlite3_total_ms),
        bit_exact_equal: true,
    };

    let kernel_records: Vec<KernelDigestRecord> = kernels
        .iter()
        .map(|k| KernelDigestRecord {
            name: k.name.clone(),
            isa_required: k.isa_required.as_str().to_string(),
            text_len: k.text_len,
            text_blake3: k.text_blake3.clone(),
            static_stack_bound_bytes: k.static_stack_bound_bytes,
            verification_tier: "T1_NATIVE_BYTES".to_string(),
            lean_proof_module: LEAN_PROOF_MODULE_PATH.to_string(),
        })
        .collect();

    let honest_scope_notes = HonestScopeNotes {
        lean_proved_scope: format!(
            "Triple-kernel Lean 4.35 proof ({LEAN_PROOF_MODULE_PATH}, checked by nanoda_bin 8 MiB stack + con-ron + leanchecker-paranoid, standard axioms only) covers the exact machine-code bytes of all 4 hot-path x86-64/AVX-512 superopt leaves bundled inside noble-sqlite.npkg: sql_filter_sum_avx512 (498 B), sql_btree_bsearch_x86 (86 B), sql_varint_batch_x86 (163 B), and sql_wal_checksum_x86 (150 B)."
        ),
        nssa_npkg_engine_scope: "Bench 5 executes 100% pure Noble SSA (.nssa) x86-64 machine code (sql_parse_to_vdbe, sql_pager_btree_exec, sql_wal_engine_exec) extracted directly from a real fat multi-arch noble-sqlite.npkg (x86_64-avx512vl + wasm32) with ZERO Rust SQL/B-tree/WAL/varint logic. The .npkg container itself carries CONTAINER_INTEGRITY_ONLY (admitted=false, independent_kernel_verified=false) until paired with consumer-pinned Lean receipts; every extracted symbol is BLAKE3-verified in BOTH Rust and C prior to mprotect(PROT_READ|PROT_EXEC).".to_string(),
        fairness_methodology: "All 5 benchmarks run inside a single C11 binary compiled with -O3 -march=native (NIX_ENFORCE_NO_NATIVE=0) on identical deterministic datasets. Official libsqlite3 uses prepared statements (zero SQL re-parsing in hot loops) and WAL mode with PRAGMA synchronous=FULL. Bench 5's 100% pure .nssa .npkg SQLite engine lexes and parses real ASCII SQL through sql_parse_to_vdbe (24-row batched INSERTs + per-query unparameterized SELECT point lookups + range aggregate + PRAGMA integrity_check), executes all B-tree/WAL operations in .nssa machine code, fsyncs both .db and -wal files to disk, and is cross-checked by opening its emitted .db directly in official libsqlite3 for PRAGMA integrity_check = ok and bit-exact query parity.".to_string(),
        residual_assumptions: vec![
            "Microarchitectural timing (OoO execution, caches, branch predictor, turbo frequency) is empirically measured on live silicon and is NOT formally proved (no fake x86 cycle-WCET claims).".to_string(),
            "Linux mmap/mprotect loader, libc, VFS file flush, and the flat VDBE opcode switch trampoline sit outside the Lean kernel proof TCB; every symbol binary extracted from noble-sqlite.npkg is BLAKE3-verified in both Rust and C prior to mprotect(PROT_READ|PROT_EXEC) on PROT_NONE-flanked pages.".to_string(),
            "Bench 5 compares noble-sqlite.npkg's fixed-arena SQLite3 v3 engine (CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER), up to 127 x 4 KiB pages) against full general-purpose libsqlite3 on the exact same 2-column schema, dataset, and WAL fsync durability.".to_string(),
        ],
    };

    let mut receipt = RaceReceipt {
        schema_version: RACE_RECEIPT_SCHEMA.to_string(),
        git_commit: detect_git_commit(),
        cpu_model: detect_cpu_model(),
        compiler_version: toolchain.compiler_version,
        sqlite3_version: c_res.sqlite3_version,
        config,
        kernels: kernel_records,
        bench1_filter_sum,
        bench2_btree_lookup,
        bench3_varint_decode,
        bench4_wal_checksum,
        bench5_full_sql_engine,
        honest_scope_notes,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_receipt_digest(&receipt);

    Ok(RaceOutcome {
        receipt,
        raw_outputs,
    })
}

/// Format a crisp human-readable head-to-head comparison table for CLI / test output.
pub fn format_race_table(r: &RaceReceipt) -> String {
    let mut s = String::new();
    use std::fmt::Write;
    let _ = writeln!(
        &mut s,
        "============================================================================================"
    );
    let _ = writeln!(
        &mut s,
        " NobleSQLite (.nssa .npkg) vs Clang -O3 -march=native vs Official libsqlite3 {}",
        r.sqlite3_version
    );
    let _ = writeln!(
        &mut s,
        "============================================================================================"
    );
    let _ = writeln!(&mut s, " Commit   : {}", r.git_commit);
    let _ = writeln!(&mut s, " CPU      : {}", r.cpu_model);
    let _ = writeln!(&mut s, " Compiler : {}", r.compiler_version);
    let _ = writeln!(&mut s, " Receipt  : {}", r.receipt_blake3);
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let _ = writeln!(
        &mut s,
        " Verified Native Superopt Leaves (T1_NATIVE_BYTES, BLAKE3-checked before PROT_READ|PROT_EXEC):"
    );
    for k in &r.kernels {
        let _ = writeln!(
            &mut s,
            "   - {:<22} | {:>3} B | stack={} B | {:<19} | {}",
            k.name, k.text_len, k.static_stack_bound_bytes, k.isa_required, k.text_blake3
        );
    }
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let b1 = &r.bench1_filter_sum;
    let _ = writeln!(
        &mut s,
        " [Bench 1] Analytical Range Filter + Aggregate ({} i64 rows, WHERE val BETWEEN {} AND {})",
        b1.rows, b1.lo, b1.hi
    );
    let _ = writeln!(
        &mut s,
        "   Bit-exact output: count={}, sum={} (ALL 4 MATCH={})",
        b1.matched_count, b1.matched_sum, b1.bit_exact_equal
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.2} GB/s | {:>8.2}x vs Noble",
        "Official libsqlite3 (table scan)",
        b1.sqlite3_scan_ms,
        b1.sqlite3_scan_gbps,
        b1.speedup_noble_vs_sqlite3_scan
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.2} GB/s | {:>8.2}x vs Noble",
        "Official libsqlite3 (covering index)",
        b1.sqlite3_indexed_ms,
        b1.sqlite3_indexed_gbps,
        b1.speedup_noble_vs_sqlite3_indexed
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.2} GB/s | {:>8.2}x vs Noble",
        "Clang -O3 -march=native (C11 column)",
        b1.clang_o3_ms,
        b1.clang_o3_gbps,
        b1.speedup_noble_vs_clang_o3
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.2} GB/s |   baseline (proved 498 B)",
        "Noble sql_filter_sum_avx512 (Lean)",
        b1.noble_avx512_ms,
        b1.noble_avx512_gbps
    );
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let b2 = &r.bench2_btree_lookup;
    let _ = writeln!(
        &mut s,
        " [Bench 2] B-Tree Primary-Key Point Lookups ({} lookups on {} sorted keys)",
        b2.lookups, b2.table_keys
    );
    let _ = writeln!(
        &mut s,
        "   Bit-exact output: hits={}, val_sum={}, checksum=0x{:016x} (ALL 3 MATCH={})",
        b2.hits, b2.val_sum, b2.result_checksum, b2.bit_exact_equal
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.1} ns/op | {:>7.2}x vs Noble",
        "Official libsqlite3 (prepared PK)",
        b2.sqlite3_prepared_ms,
        b2.sqlite3_prepared_ns_per_op,
        b2.speedup_noble_vs_sqlite3
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.1} ns/op | {:>7.2}x vs Noble",
        "Clang -O3 -march=native (C11 bsearch)",
        b2.clang_o3_bsearch_ms,
        b2.clang_o3_bsearch_ns_per_op,
        b2.speedup_noble_vs_clang_o3
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>8.1} ns/op |   baseline (proved 86 B)",
        "Noble sql_btree_bsearch_x86 (Lean)",
        b2.noble_bsearch_ms,
        b2.noble_bsearch_ns_per_op
    );
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let b3 = &r.bench3_varint_decode;
    let _ = writeln!(
        &mut s,
        " [Bench 3] SQLite3 9-Byte Varint Batch Decoding ({} mixed 1-9B varints, {} B encoded)",
        b3.varints, b3.encoded_bytes
    );
    let _ = writeln!(
        &mut s,
        "   Bit-exact output: count={}, sum={}, checksum=0x{:016x} (MATCH={})",
        b3.decoded_count, b3.decoded_sum, b3.decoded_checksum, b3.bit_exact_equal
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>6.2} ns/val | {:>6.2} GB/s out | {:>5.2}x vs Noble",
        "Clang -O3 -march=native (C11 varint)",
        b3.clang_o3_ms,
        b3.clang_o3_ns_per_varint,
        b3.clang_o3_out_gbps,
        b3.speedup_noble_vs_clang_o3
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>6.2} ns/val | {:>6.2} GB/s out |   baseline (proved 163 B)",
        "Noble sql_varint_batch_x86 (Lean)",
        b3.noble_varint_ms,
        b3.noble_varint_ns_per_varint,
        b3.noble_varint_out_gbps
    );
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let b4 = &r.bench4_wal_checksum;
    let _ = writeln!(
        &mut s,
        " [Bench 4] SQLite3 WAL Frame Checksum ({} x {} B frames = {} B)",
        b4.frames, b4.frame_bytes, b4.total_bytes
    );
    let _ = writeln!(
        &mut s,
        "   Bit-exact output: s0=0x{:08x}, s1=0x{:08x} (MATCH={})",
        b4.final_s0, b4.final_s1, b4.bit_exact_equal
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>7.1} ns/fr | {:>6.2} GB/s | {:>5.2}x vs Noble",
        "Clang -O3 -march=native (C11 WAL)",
        b4.clang_o3_ms,
        b4.clang_o3_ns_per_frame,
        b4.clang_o3_gbps,
        b4.speedup_noble_vs_clang_o3
    );
    let _ = writeln!(
        &mut s,
        "   {:<38} | {:>10.3} ms | {:>7.1} ns/fr | {:>6.2} GB/s |   baseline (proved 150 B)",
        "Noble sql_wal_checksum_x86 (Lean)",
        b4.noble_wal_ms,
        b4.noble_wal_ns_per_frame,
        b4.noble_wal_gbps
    );
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let b5 = &r.bench5_full_sql_engine;
    let _ = writeln!(
        &mut s,
        " [Bench 5] 100% Pure Noble .nssa .npkg SQLite vs Official libsqlite3 ({} rows WAL + {} PK + agg)",
        b5.rows, b5.point_lookups
    );
    let _ = writeln!(
        &mut s,
        "   Fat .npkg : {} B | blake3={} | parser={} B, pager={} B, wal={} B",
        b5.npkg_total_bytes,
        b5.npkg_blake3,
        b5.nssa_parser_bytes,
        b5.nssa_pager_bytes,
        b5.nssa_wal_bytes
    );
    let _ = writeln!(
        &mut s,
        "   Bit-exact : lookups=({}, sum={}, ck=0x{:016x}), range=(cnt={}, sum={}, min={}, max={}) (MATCH={})",
        b5.point_found_count,
        b5.point_val_sum,
        b5.point_checksum,
        b5.range_count,
        b5.range_sum,
        b5.range_min,
        b5.range_max,
        b5.bit_exact_equal
    );
    let _ = writeln!(
        &mut s,
        "   SQLite3   : libsqlite3 WAL={}, .npkg DB={} pages ({} B) + WAL={} frames ({} B) | official PRAGMA integrity_check={}",
        b5.sqlite3_wal_mode,
        b5.noble_db_pages,
        b5.noble_db_file_bytes,
        b5.noble_wal_frames,
        b5.noble_wal_file_bytes,
        b5.noble_sqlite3_interop_integrity_check
    );
    let _ = writeln!(
        &mut s,
        "   {:<30} | {:>11} | {:>11} | {:>10} | {:>10} | {:>10}",
        "Engine", "Bulk+WAL ms", "Lookups ms", "Range ms", "Audit ms", "Total ms"
    );
    let _ = writeln!(
        &mut s,
        "   {:<30} | {:>11.3} | {:>11.3} | {:>10.3} | {:>10.3} | {:>10.3}",
        "Official libsqlite3 (C, WAL)",
        b5.sqlite3.bulk_insert_wal_commit_ms,
        b5.sqlite3.point_lookups_ms,
        b5.sqlite3.range_agg_ms,
        b5.sqlite3.integrity_check_ms,
        b5.sqlite3.total_ms
    );
    let _ = writeln!(
        &mut s,
        "   {:<30} | {:>11.3} | {:>11.3} | {:>10.3} | {:>10.3} | {:>10.3}",
        "Noble .nssa .npkg (ZERO Rust)",
        b5.noble_nssa_npkg.bulk_insert_wal_commit_ms,
        b5.noble_nssa_npkg.point_lookups_ms,
        b5.noble_nssa_npkg.range_agg_ms,
        b5.noble_nssa_npkg.integrity_check_ms,
        b5.noble_nssa_npkg.total_ms
    );
    let _ = writeln!(
        &mut s,
        "   Speedup (libsqlite3 / Noble .nssa .npkg): {:.2}x (ratio noble/sqlite3 = {:.2}x)",
        b5.speedup_noble_vs_sqlite3_total, b5.ratio_noble_vs_sqlite3_total
    );
    let _ = writeln!(
        &mut s,
        "--------------------------------------------------------------------------------------------"
    );
    let _ = writeln!(&mut s, " Honest Scope Disclosure:");
    let _ = writeln!(&mut s, "   - Lean-proved  : {}", r.honest_scope_notes.lean_proved_scope);
    let _ = writeln!(
        &mut s,
        "   - .nssa .npkg  : {}",
        r.honest_scope_notes.nssa_npkg_engine_scope
    );
    let _ = writeln!(
        &mut s,
        "============================================================================================"
    );
    s
}

/// Dynamically compiled C11 benchmark runner (zero committed C files or binaries).
const C11_RACE_RUNNER_SRC: &str = r#"
#define _GNU_SOURCE
#include <fcntl.h>
#include <inttypes.h>
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* ============================================================================
 * Self-contained standard multi-chunk BLAKE3-256 for pre-PROT_EXEC digest
 * verification of ALL 7 symbols extracted from `noble-sqlite.npkg`.
 * ============================================================================ */
static const uint32_t B3_IV[8] = {
    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
};

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static inline void b3_g(uint32_t state[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    state[a] = state[a] + state[b] + mx;
    state[d] = rotr32(state[d] ^ state[a], 16U);
    state[c] = state[c] + state[d];
    state[b] = rotr32(state[b] ^ state[c], 12U);
    state[a] = state[a] + state[b] + my;
    state[d] = rotr32(state[d] ^ state[a], 8U);
    state[c] = state[c] + state[d];
    state[b] = rotr32(state[b] ^ state[c], 7U);
}

static void b3_round(uint32_t state[16], const uint32_t m[16]) {
    b3_g(state, 0, 4,  8, 12, m[0],  m[1]);
    b3_g(state, 1, 5,  9, 13, m[2],  m[3]);
    b3_g(state, 2, 6, 10, 14, m[4],  m[5]);
    b3_g(state, 3, 7, 11, 15, m[6],  m[7]);
    b3_g(state, 0, 5, 10, 15, m[8],  m[9]);
    b3_g(state, 1, 6, 11, 12, m[10], m[11]);
    b3_g(state, 2, 7,  8, 13, m[12], m[13]);
    b3_g(state, 3, 4,  9, 14, m[14], m[15]);
}

static void b3_compress(
    const uint32_t cv[8],
    const uint32_t block_words[16],
    uint32_t block_len,
    uint64_t counter,
    uint32_t flags,
    uint32_t out[16]
) {
    uint32_t state[16];
    uint32_t m[16];
    for (size_t i = 0; i < 8; ++i) state[i] = cv[i];
    state[8]  = B3_IV[0];
    state[9]  = B3_IV[1];
    state[10] = B3_IV[2];
    state[11] = B3_IV[3];
    state[12] = (uint32_t)(counter & 0xFFFFFFFFULL);
    state[13] = (uint32_t)(counter >> 32);
    state[14] = block_len;
    state[15] = flags;
    memcpy(m, block_words, sizeof(m));

    for (size_t r = 0; r < 7; ++r) {
        b3_round(state, m);
        if (r < 6) {
            uint32_t perm[16];
            for (size_t i = 0; i < 16; ++i) perm[i] = m[B3_MSG_PERM[i]];
            memcpy(m, perm, sizeof(m));
        }
    }
    for (size_t i = 0; i < 8; ++i) {
        out[i] = state[i] ^ state[i + 8];
        out[i + 8] = state[i + 8] ^ cv[i];
    }
}

static void b3_parent_cv(const uint32_t left[8], const uint32_t right[8], uint32_t extra_flags, uint32_t out_cv[8]) {
    uint32_t words[16];
    memcpy(words, left, 8 * sizeof(uint32_t));
    memcpy(words + 8, right, 8 * sizeof(uint32_t));
    uint32_t out[16];
    b3_compress(B3_IV, words, 64U, 0ULL, 4U | extra_flags, out); /* 4U = PARENT */
    memcpy(out_cv, out, 8 * sizeof(uint32_t));
}

static void b3_chunk_cv(const uint8_t *chunk, size_t clen, uint64_t chunk_counter, uint32_t root_flag, uint32_t out_cv[8]) {
    uint32_t cv[8];
    memcpy(cv, B3_IV, sizeof(cv));
    size_t num_blocks = (clen == 0U) ? 1U : ((clen + 63U) / 64U);
    for (size_t bi = 0; bi < num_blocks; ++bi) {
        uint8_t block[64];
        memset(block, 0, sizeof(block));
        size_t off = bi * 64U;
        size_t blen = (clen > off) ? (clen - off) : 0U;
        if (blen > 64U) blen = 64U;
        if (blen > 0U) memcpy(block, chunk + off, blen);

        uint32_t words[16];
        for (size_t w = 0; w < 16; ++w) {
            words[w] = (uint32_t)block[4 * w]
                     | ((uint32_t)block[4 * w + 1] << 8)
                     | ((uint32_t)block[4 * w + 2] << 16)
                     | ((uint32_t)block[4 * w + 3] << 24);
        }
        uint32_t flags = 0U;
        if (bi == 0U) flags |= 1U; /* CHUNK_START */
        if (bi + 1U == num_blocks) flags |= (2U | root_flag); /* CHUNK_END [| ROOT] */
        uint32_t out[16];
        b3_compress(cv, words, (uint32_t)blen, chunk_counter, flags, out);
        memcpy(cv, out, sizeof(cv));
    }
    memcpy(out_cv, cv, 8 * sizeof(uint32_t));
}

static void blake3_hash_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    uint32_t final_cv[8];
    if (len <= 1024U) {
        b3_chunk_cv(data, len, 0ULL, 8U /* ROOT */, final_cv);
    } else {
        uint32_t cv_stack[54][8];
        size_t stack_len = 0;
        size_t num_chunks = (len + 1023U) / 1024U;
        for (size_t ci = 0; ci < num_chunks; ++ci) {
            size_t off = ci * 1024U;
            size_t clen = len - off;
            if (clen > 1024U) clen = 1024U;
            uint32_t cur_cv[8];
            b3_chunk_cv(data + off, clen, (uint64_t)ci, 0U, cur_cv);
            if (ci + 1U < num_chunks) {
                uint64_t total_chunks = (uint64_t)(ci + 1U);
                while ((total_chunks & 1ULL) == 0ULL) {
                    stack_len--;
                    b3_parent_cv(cv_stack[stack_len], cur_cv, 0U, cur_cv);
                    total_chunks >>= 1;
                }
                memcpy(cv_stack[stack_len], cur_cv, sizeof(cur_cv));
                stack_len++;
            } else {
                while (stack_len > 1U) {
                    stack_len--;
                    b3_parent_cv(cv_stack[stack_len], cur_cv, 0U, cur_cv);
                }
                b3_parent_cv(cv_stack[0], cur_cv, 8U /* ROOT */, final_cv);
            }
        }
    }
    static const char HEX[] = "0123456789abcdef";
    for (size_t i = 0; i < 8; ++i) {
        uint32_t v = final_cv[i];
        for (size_t b = 0; b < 4; ++b) {
            uint8_t byte = (uint8_t)((v >> (8U * b)) & 0xFFU);
            out_hex[(i * 4 + b) * 2]     = HEX[byte >> 4];
            out_hex[(i * 4 + b) * 2 + 1] = HEX[byte & 0x0FU];
        }
    }
    out_hex[64] = '\0';
}

/* ============================================================================
 * Guarded mmap loader: [PROT_NONE | RX kernel page(s) | PROT_NONE]
 * Verifies exact BLAKE3-256 digest BEFORE mprotect(PROT_READ | PROT_EXEC).
 * ============================================================================ */
typedef struct {
    uint8_t *base;
    void *code;
    size_t total_sz;
    size_t code_len;
} GuardedKernel;

static GuardedKernel load_verified_kernel(const char *path, const char *expected_hex, size_t max_bytes) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long n = ftell(f);
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); exit(2); }
    if (n <= 0 || (size_t)n > max_bytes) {
        fprintf(stderr, "E_BENCH_KERNEL_DIGEST: invalid kernel size %ld for %s\n", n, path);
        exit(42);
    }
    size_t sz = (size_t)n;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((sz + page - 1U) / page) * page;
    size_t total_sz = code_pages + 2U * page;

    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap kernel"); exit(2); }
    uint8_t *code = base + page;
    if (mprotect(code, code_pages, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    if (fread(code, 1, sz, f) != sz) { perror("fread kernel"); exit(2); }
    fclose(f);

    char actual_hex[65];
    blake3_hash_hex(code, sz, actual_hex);
    if (strcmp(actual_hex, expected_hex) != 0) {
        fprintf(stderr, "E_BENCH_KERNEL_DIGEST: %s expected=%s actual=%s (refused PROT_EXEC)\n",
                path, expected_hex, actual_hex);
        munmap(base, total_sz);
        exit(42);
    }

    if (mprotect(code, code_pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    GuardedKernel gk = { base, (void *)code, total_sz, sz };
    return gk;
}

static void free_guarded_kernel(GuardedKernel gk) {
    munmap(gk.base, gk.total_sz);
}

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc_rw(size_t exact_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((exact_bytes + page - 1U) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2U * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap guard rw"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    memset(payload, 0, payload_sz);
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free_rw(GuardBuf g) {
    munmap(g.base, g.total_sz);
}

/* ============================================================================
 * Timing, PRNG, and comparison utilities
 * ============================================================================ */
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t splitmix64_next(uint64_t *state) {
    *state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = *state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint64_t fold_lookup_checksum(uint64_t ck, int found, int64_t val) {
    uint64_t mix = found ? ((uint64_t)val + 1ULL) : 0xDEAD0001ULL;
    return (ck * 1315423911ULL) ^ mix;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a;
    double y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median_double(double *arr, size_t n) {
    qsort(arr, n, sizeof(double), cmp_double);
    if ((n & 1U) == 1U) return arr[n / 2U];
    return 0.5 * (arr[n / 2U - 1U] + arr[n / 2U]);
}

static inline uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static inline int64_t get_i64_le(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static inline void put_i64_le(uint8_t *p, int64_t v) {
    memcpy(p, &v, 8);
}

static inline uint32_t get_u32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static void write_and_fsync_file(const char *path, const uint8_t *buf, size_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) { perror(path); exit(2); }
    size_t done = 0;
    while (done < len) {
        ssize_t w = write(fd, buf + done, len - done);
        if (w <= 0) { perror("write"); close(fd); exit(2); }
        done += (size_t)w;
    }
    if (fsync(fd) != 0) { perror("fsync"); close(fd); exit(2); }
    close(fd);
}

/* ============================================================================
 * Fair Clang -O3 -march=native C11 competitor implementations (Benches 1-4)
 * ============================================================================ */
__attribute__((noinline))
static uint64_t clang_filter_sum_i64(const int64_t *col, size_t n, int64_t lo, int64_t hi, int64_t *out_cs) {
    uint64_t cnt = 0;
    uint64_t sum = 0;
    if (lo <= hi) {
        for (size_t i = 0; i < n; ++i) {
            int64_t x = col[i];
            if (x >= lo && x <= hi) {
                cnt++;
                sum += (uint64_t)x;
            }
        }
    }
    out_cs[0] = (int64_t)cnt;
    out_cs[1] = (int64_t)sum;
    return cnt;
}

__attribute__((noinline))
static int64_t clang_btree_bsearch_i64(const int64_t *keys, size_t len, int64_t target) {
    size_t lo = 0;
    size_t hi = len;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (keys[mid] < target) {
            lo = mid + 1U;
        } else {
            hi = mid;
        }
    }
    if (lo < len && keys[lo] == target) {
        return (int64_t)lo;
    }
    return ~((int64_t)lo);
}

static size_t encode_sqlite_varint(uint64_t v, uint8_t out[9]) {
    if (v <= 0x7FULL) {
        out[0] = (uint8_t)v;
        return 1U;
    }
    if (v >= (1ULL << 56)) {
        out[8] = (uint8_t)(v & 0xFFULL);
        v >>= 8;
        for (int i = 7; i >= 0; --i) {
            out[i] = (uint8_t)((v & 0x7FULL) | 0x80ULL);
            v >>= 7;
        }
        return 9U;
    }
    uint8_t tmp[9];
    size_t n = 0;
    tmp[n++] = (uint8_t)(v & 0x7FULL);
    v >>= 7;
    while (v > 0ULL) {
        tmp[n++] = (uint8_t)((v & 0x7FULL) | 0x80ULL);
        v >>= 7;
    }
    for (size_t i = 0; i < n; ++i) {
        out[i] = tmp[n - 1U - i];
    }
    return n;
}

__attribute__((noinline))
static uint64_t clang_varint_batch(const uint8_t *src, size_t src_len, uint64_t *dst, size_t max_vals) {
    uint64_t count = 0;
    size_t off = 0;
    while (count < max_vals && off < src_len) {
        uint8_t b0 = src[off];
        if ((b0 & 0x80U) == 0U) {
            dst[count++] = (uint64_t)b0;
            off += 1U;
            continue;
        }
        uint64_t val = (uint64_t)(b0 & 0x7FU);
        int done = 0;
        for (size_t k = 1; k < 8; ++k) {
            if (off + k >= src_len) return count;
            uint8_t bk = src[off + k];
            val = (val << 7) | (uint64_t)(bk & 0x7FU);
            if ((bk & 0x80U) == 0U) {
                dst[count++] = val;
                off += k + 1U;
                done = 1;
                break;
            }
        }
        if (!done) {
            if (off + 8U >= src_len) return count;
            val = (val << 8) | (uint64_t)src[off + 8U];
            dst[count++] = val;
            off += 9U;
        }
    }
    return count;
}

__attribute__((noinline))
static uint64_t clang_wal_checksum(const uint32_t *data, size_t pairs, uint32_t s0, uint32_t s1, uint32_t *out_s) {
    for (size_t i = 0; i < pairs; ++i) {
        s0 += data[2U * i] + s1;
        s1 += data[2U * i + 1U] + s0;
    }
    out_s[0] = s0;
    out_s[1] = s1;
    return ((uint64_t)s1 << 32) | (uint64_t)s0;
}

static void check_sqlite(int rc, sqlite3 *db, const char *ctx) {
    if (rc != SQLITE_OK) {
        fprintf(stderr, "sqlite3 error at %s: rc=%d msg=%s\n", ctx, rc, db ? sqlite3_errmsg(db) : "null");
        exit(3);
    }
}

typedef uint64_t (*noble_filter_fn)(const int64_t *, uint64_t, int64_t, int64_t, int64_t *);
typedef int64_t  (*noble_bsearch_fn)(const int64_t *, uint64_t, int64_t);
typedef uint64_t (*noble_varint_fn)(const uint8_t *, uint64_t, uint64_t *, uint64_t);
typedef uint64_t (*noble_wal_fn)(const uint32_t *, uint64_t, uint32_t, uint32_t, uint32_t *);
typedef int64_t  (*noble_nssa4_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

static void *aligned_alloc_checked(size_t align, size_t sz) {
    size_t rounded = ((sz + align - 1U) / align) * align;
    if (rounded == 0U) rounded = align;
    void *p = aligned_alloc(align, rounded);
    if (!p) { perror("aligned_alloc"); exit(2); }
    return p;
}

/* Execute one ASCII SQL statement through the `.npkg`'s compiled `.nssa` x86-64 engine. */
static void exec_nssa_sql_stmt(
    noble_nssa4_fn fn_parser,
    noble_nssa4_fn fn_pager,
    noble_nssa4_fn fn_wal,
    uint8_t *db,
    uint8_t *wal,
    uint8_t *io,
    uint8_t *sql_buf,
    uint8_t *vdbe_out,
    const char *sql,
    size_t sql_len,
    uint64_t *ckpt_seq,
    int64_t *out_val,
    int *out_found,
    int64_t out_agg[4],
    uint64_t *out_wal_frames,
    size_t *out_wal_bytes
) {
    memcpy(sql_buf, sql, sql_len);
    int64_t prc = fn_parser(sql_buf, vdbe_out, (int64_t)sql_len, 0);
    if (prc != 0) {
        fprintf(stderr, "nssa sql_parse_to_vdbe failed rc=%" PRId64 " on `%.*s`\n", prc, (int)sql_len, sql);
        exit(11);
    }
    uint64_t magic = get_u64_le(vdbe_out + 0);
    if (magic != 0x564442454E4F424CULL) {
        fprintf(stderr, "nssa bad VDBE magic\n");
        exit(12);
    }
    uint64_t stmt_kind = get_u64_le(vdbe_out + 8);
    uint64_t num_ops = get_u64_le(vdbe_out + 48);

    for (uint64_t oi = 0; oi < num_ops; ++oi) {
        size_t off = 64U + (size_t)oi * 32U;
        uint64_t opcode = get_u64_le(vdbe_out + off + 0);
        int64_t p1 = get_i64_le(vdbe_out + off + 8);
        int64_t p2 = get_i64_le(vdbe_out + off + 16);
        int64_t p3 = get_i64_le(vdbe_out + off + 24);

        switch (opcode) {
            case 1: /* VDBE_OP_INIT */
                break;
            case 2: /* VDBE_OP_OPEN_RW */
                if (p3 == 1) {
                    int64_t rc = fn_pager(db, io, 1 /* OP_INIT_DB */, 0);
                    if (rc != 0) { fprintf(stderr, "nssa OP_INIT_DB failed %" PRId64 "\n", rc); exit(13); }
                    db[18] = 2; /* SQLite3 WAL journal mode */
                    db[19] = 2;
                }
                break;
            case 3: /* VDBE_OP_SEEK_ROWID */
                put_i64_le(io + 0, p1);
                put_i64_le(io + 8, 0);
                {
                    int64_t rc = fn_pager(db, io, 3 /* OP_POINT_LOOKUP */, 0);
                    if (rc < 0) { fprintf(stderr, "nssa OP_POINT_LOOKUP failed %" PRId64 "\n", rc); exit(14); }
                    if (stmt_kind == 3 && out_found && out_val) {
                        *out_found = (rc == 1) ? 1 : 0;
                        *out_val = (rc == 1) ? get_i64_le(io + 8) : 0;
                    }
                }
                break;
            case 4: /* VDBE_OP_INSERT */
                put_i64_le(io + 0, p1);
                put_i64_le(io + 8, p2);
                {
                    int64_t rc = fn_pager(db, io, 2 /* OP_INSERT_ROW */, 0);
                    if (rc != 1) { fprintf(stderr, "nssa OP_INSERT_ROW failed %" PRId64 "\n", rc); exit(15); }
                }
                break;
            case 7: /* VDBE_OP_SCAN_AGG */
                put_i64_le(io + 0, p1);
                put_i64_le(io + 8, p2);
                {
                    int64_t rc = fn_pager(db, io, 4 /* OP_RANGE_SCAN_AGG */, 0);
                    if (rc < 0) { fprintf(stderr, "nssa OP_RANGE_SCAN_AGG failed %" PRId64 "\n", rc); exit(16); }
                    if (out_agg) {
                        out_agg[0] = get_i64_le(io + 16);
                        out_agg[1] = get_i64_le(io + 24);
                        out_agg[2] = get_i64_le(io + 32);
                        out_agg[3] = get_i64_le(io + 40);
                    }
                }
                break;
            case 9: /* VDBE_OP_TX_BEGIN */
                break;
            case 10: /* VDBE_OP_TX_COMMIT */
                {
                    uint32_t pc = get_u32_be(db + 28);
                    uint32_t p = 1U;
                    uint64_t total_frames = 0;
                    size_t last_wal_bytes = 0;
                    while (p <= pc) {
                        uint32_t chunk = pc - p + 1U;
                        if (chunk > 63U) chunk = 63U;
                        (*ckpt_seq)++;
                        int64_t wrc = fn_wal(db, wal, 1 /* WAL_INIT */, (int64_t)(*ckpt_seq));
                        if (wrc != 0) { fprintf(stderr, "nssa WAL_INIT failed %" PRId64 "\n", wrc); exit(17); }
                        for (uint32_t j = 0; j < chunk; ++j) {
                            uint32_t pg = p + j;
                            int64_t commit_sz = (j + 1U == chunk) ? (int64_t)pc : 0LL;
                            int64_t arg = (int64_t)pg | (commit_sz << 32);
                            wrc = fn_wal(db, wal, 2 /* WAL_APPEND_FRAME */, arg);
                            if (wrc != (int64_t)(j + 1U)) { fprintf(stderr, "nssa WAL_APPEND failed %" PRId64 "\n", wrc); exit(18); }
                        }
                        wrc = fn_wal(db, wal, 4 /* WAL_VERIFY */, 0);
                        if (wrc != (int64_t)chunk) { fprintf(stderr, "nssa WAL_VERIFY failed %" PRId64 "\n", wrc); exit(19); }
                        total_frames += (uint64_t)chunk;
                        last_wal_bytes = 32U + (size_t)chunk * 4120U;
                        p += chunk;
                    }
                    if (out_wal_frames) *out_wal_frames = total_frames;
                    if (out_wal_bytes) *out_wal_bytes = last_wal_bytes;
                }
                break;
            case 12: /* VDBE_OP_VALIDATE */
                {
                    int64_t rc = fn_pager(db, io, 7 /* OP_VALIDATE_DB */, 0);
                    if (rc != 0) { fprintf(stderr, "nssa OP_VALIDATE_DB failed %" PRId64 "\n", rc); exit(20); }
                }
                break;
            case 13: /* VDBE_OP_HALT */
                oi = num_ops;
                break;
            default:
                fprintf(stderr, "nssa unexpected opcode %" PRIu64 "\n", opcode);
                exit(21);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 24) {
        fprintf(stderr, "usage: %s <k0..k3 path+hex (8)> <nssa0..2 path+hex (6)> <sqlite_b5_db> <noble_b5_db> <7 sizes>\n", argv[0]);
        return 2;
    }

    GuardedKernel gk_filter  = load_verified_kernel(argv[1],  argv[2],  4096U);
    GuardedKernel gk_bsearch = load_verified_kernel(argv[3],  argv[4],  4096U);
    GuardedKernel gk_varint  = load_verified_kernel(argv[5],  argv[6],  4096U);
    GuardedKernel gk_wal     = load_verified_kernel(argv[7],  argv[8],  4096U);
    GuardedKernel gk_parser  = load_verified_kernel(argv[9],  argv[10], 262144U);
    GuardedKernel gk_pager   = load_verified_kernel(argv[11], argv[12], 262144U);
    GuardedKernel gk_wal_eng = load_verified_kernel(argv[13], argv[14], 262144U);

    const char *b5_sqlite_db_path = argv[15];
    const char *b5_noble_db_path  = argv[16];
    size_t b1_rows    = (size_t)strtoull(argv[17], NULL, 10);
    size_t b2_keys    = (size_t)strtoull(argv[18], NULL, 10);
    size_t b2_lookups = (size_t)strtoull(argv[19], NULL, 10);
    size_t b3_varints = (size_t)strtoull(argv[20], NULL, 10);
    size_t b4_frames  = (size_t)strtoull(argv[21], NULL, 10);
    size_t b5_rows    = (size_t)strtoull(argv[22], NULL, 10);
    size_t b5_lookups = (size_t)strtoull(argv[23], NULL, 10);

    noble_filter_fn  fn_filter  = (noble_filter_fn)gk_filter.code;
    noble_bsearch_fn fn_bsearch = (noble_bsearch_fn)gk_bsearch.code;
    noble_varint_fn  fn_varint  = (noble_varint_fn)gk_varint.code;
    noble_wal_fn     fn_wal     = (noble_wal_fn)gk_wal.code;
    noble_nssa4_fn   fn_parser  = (noble_nssa4_fn)gk_parser.code;
    noble_nssa4_fn   fn_pager   = (noble_nssa4_fn)gk_pager.code;
    noble_nssa4_fn   fn_wal_eng = (noble_nssa4_fn)gk_wal_eng.code;

    volatile uint64_t sink = 0;

    /* ========================================================================
     * BENCH 1: Analytical Range Filter + Aggregate (1,000,000 i64 rows)
     * ======================================================================== */
    const int64_t b1_lo = -125000LL;
    const int64_t b1_hi =  125000LL;
    int64_t *b1_col = aligned_alloc_checked(64, b1_rows * sizeof(int64_t));
    uint64_t rng = 0x517CC1B727220A95ULL;
    for (size_t i = 0; i < b1_rows; ++i) {
        b1_col[i] = (int64_t)(splitmix64_next(&rng) % 1000001ULL) - 500000LL;
    }

    sqlite3 *db1 = NULL;
    check_sqlite(sqlite3_open(":memory:", &db1), db1, "b1 open");
    check_sqlite(sqlite3_exec(db1, "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER NOT NULL);", NULL, NULL, NULL), db1, "b1 create");
    check_sqlite(sqlite3_exec(db1, "BEGIN;", NULL, NULL, NULL), db1, "b1 begin");
    sqlite3_stmt *b1_ins = NULL;
    check_sqlite(sqlite3_prepare_v2(db1, "INSERT INTO items (id, val) VALUES (?1, ?2);", -1, &b1_ins, NULL), db1, "b1 prep ins");
    for (size_t i = 0; i < b1_rows; ++i) {
        sqlite3_bind_int64(b1_ins, 1, (sqlite3_int64)(i + 1U));
        sqlite3_bind_int64(b1_ins, 2, (sqlite3_int64)b1_col[i]);
        if (sqlite3_step(b1_ins) != SQLITE_DONE) { fprintf(stderr, "b1 insert failed\n"); exit(3); }
        sqlite3_reset(b1_ins);
    }
    sqlite3_finalize(b1_ins);
    check_sqlite(sqlite3_exec(db1, "COMMIT;", NULL, NULL, NULL), db1, "b1 commit");

    sqlite3_stmt *b1_q = NULL;
    check_sqlite(sqlite3_prepare_v2(db1, "SELECT COUNT(*), SUM(val) FROM items WHERE val BETWEEN ?1 AND ?2;", -1, &b1_q, NULL), db1, "b1 prep q");
    sqlite3_bind_int64(b1_q, 1, b1_lo);
    sqlite3_bind_int64(b1_q, 2, b1_hi);
    uint64_t b1_sq_scan_cnt = 0;
    int64_t  b1_sq_scan_sum = 0;
    double b1_scan_samples[5];
    for (size_t r = 0; r < 5; ++r) {
        uint64_t t0 = now_ns();
        if (sqlite3_step(b1_q) != SQLITE_ROW) { fprintf(stderr, "b1 scan step\n"); exit(3); }
        b1_sq_scan_cnt = (uint64_t)sqlite3_column_int64(b1_q, 0);
        b1_sq_scan_sum = (int64_t)sqlite3_column_int64(b1_q, 1);
        sqlite3_reset(b1_q);
        b1_scan_samples[r] = (double)(now_ns() - t0) / 1e6;
    }
    double b1_sqlite3_scan_ms = median_double(b1_scan_samples, 5);
    sqlite3_finalize(b1_q);

    check_sqlite(sqlite3_exec(db1, "CREATE INDEX idx_items_val ON items(val);", NULL, NULL, NULL), db1, "b1 idx");
    check_sqlite(sqlite3_prepare_v2(db1, "SELECT COUNT(*), SUM(val) FROM items WHERE val BETWEEN ?1 AND ?2;", -1, &b1_q, NULL), db1, "b1 prep idx q");
    sqlite3_bind_int64(b1_q, 1, b1_lo);
    sqlite3_bind_int64(b1_q, 2, b1_hi);
    uint64_t b1_sq_idx_cnt = 0;
    int64_t  b1_sq_idx_sum = 0;
    double b1_idx_samples[5];
    for (size_t r = 0; r < 5; ++r) {
        uint64_t t0 = now_ns();
        if (sqlite3_step(b1_q) != SQLITE_ROW) { fprintf(stderr, "b1 idx step\n"); exit(3); }
        b1_sq_idx_cnt = (uint64_t)sqlite3_column_int64(b1_q, 0);
        b1_sq_idx_sum = (int64_t)sqlite3_column_int64(b1_q, 1);
        sqlite3_reset(b1_q);
        b1_idx_samples[r] = (double)(now_ns() - t0) / 1e6;
    }
    double b1_sqlite3_idx_ms = median_double(b1_idx_samples, 5);
    sqlite3_finalize(b1_q);
    sqlite3_close(db1);

    int64_t b1_clang_cs[2] = {0, 0};
    sink += clang_filter_sum_i64(b1_col, b1_rows, b1_lo, b1_hi, b1_clang_cs);
    double b1_clang_samples[7];
    const size_t b1_reps = 32U;
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b1_reps; ++rep) {
            sink += clang_filter_sum_i64(b1_col, b1_rows, b1_lo, b1_hi, b1_clang_cs);
        }
        b1_clang_samples[r] = ((double)(now_ns() - t0) / (double)b1_reps) / 1e6;
    }
    double b1_clang_ms = median_double(b1_clang_samples, 7);

    int64_t b1_noble_cs[2] = {0, 0};
    sink += fn_filter(b1_col, (uint64_t)b1_rows, b1_lo, b1_hi, b1_noble_cs);
    double b1_noble_samples[7];
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b1_reps; ++rep) {
            sink += fn_filter(b1_col, (uint64_t)b1_rows, b1_lo, b1_hi, b1_noble_cs);
        }
        b1_noble_samples[r] = ((double)(now_ns() - t0) / (double)b1_reps) / 1e6;
    }
    double b1_noble_ms = median_double(b1_noble_samples, 7);
    free(b1_col);

    /* ========================================================================
     * BENCH 2: B-Tree Point Lookups (100,000 lookups on 100,000 sorted keys)
     * ======================================================================== */
    int64_t *b2_key_arr = aligned_alloc_checked(64, b2_keys * sizeof(int64_t));
    int64_t *b2_val_arr = aligned_alloc_checked(64, b2_keys * sizeof(int64_t));
    int64_t *b2_queries = aligned_alloc_checked(64, b2_lookups * sizeof(int64_t));
    for (size_t i = 0; i < b2_keys; ++i) {
        b2_key_arr[i] = (int64_t)(i * 2U + 1U);
        b2_val_arr[i] = (int64_t)((i * 7919U + 17U) % 1000003U);
    }
    uint64_t rng2 = 0x243F6A8885A308D3ULL;
    for (size_t i = 0; i < b2_lookups; ++i) {
        uint64_t r = splitmix64_next(&rng2);
        if ((r % 10ULL) < 9ULL) {
            size_t idx = (size_t)(splitmix64_next(&rng2) % (uint64_t)b2_keys);
            b2_queries[i] = b2_key_arr[idx];
        } else {
            size_t idx = (size_t)(splitmix64_next(&rng2) % (uint64_t)b2_keys);
            b2_queries[i] = b2_key_arr[idx] + 1LL;
        }
    }

    sqlite3 *db2 = NULL;
    check_sqlite(sqlite3_open(":memory:", &db2), db2, "b2 open");
    check_sqlite(sqlite3_exec(db2, "CREATE TABLE kv (k INTEGER PRIMARY KEY, v INTEGER NOT NULL);", NULL, NULL, NULL), db2, "b2 create");
    check_sqlite(sqlite3_exec(db2, "BEGIN;", NULL, NULL, NULL), db2, "b2 begin");
    sqlite3_stmt *b2_ins = NULL;
    check_sqlite(sqlite3_prepare_v2(db2, "INSERT INTO kv (k, v) VALUES (?1, ?2);", -1, &b2_ins, NULL), db2, "b2 prep ins");
    for (size_t i = 0; i < b2_keys; ++i) {
        sqlite3_bind_int64(b2_ins, 1, b2_key_arr[i]);
        sqlite3_bind_int64(b2_ins, 2, b2_val_arr[i]);
        if (sqlite3_step(b2_ins) != SQLITE_DONE) { fprintf(stderr, "b2 ins failed\n"); exit(3); }
        sqlite3_reset(b2_ins);
    }
    sqlite3_finalize(b2_ins);
    check_sqlite(sqlite3_exec(db2, "COMMIT;", NULL, NULL, NULL), db2, "b2 commit");

    sqlite3_stmt *b2_q = NULL;
    check_sqlite(sqlite3_prepare_v2(db2, "SELECT v FROM kv WHERE k = ?1;", -1, &b2_q, NULL), db2, "b2 prep q");
    uint64_t b2_sq_hits = 0, b2_sq_vsum = 0, b2_sq_ck = 0;
    double b2_sq_samples[5];
    for (size_t r = 0; r < 5; ++r) {
        uint64_t hits = 0, vsum = 0, ck = 0xCAFEBABE12345678ULL;
        uint64_t t0 = now_ns();
        for (size_t i = 0; i < b2_lookups; ++i) {
            sqlite3_bind_int64(b2_q, 1, b2_queries[i]);
            int rc = sqlite3_step(b2_q);
            if (rc == SQLITE_ROW) {
                int64_t v = (int64_t)sqlite3_column_int64(b2_q, 0);
                hits++;
                vsum += (uint64_t)v;
                ck = fold_lookup_checksum(ck, 1, v);
            } else {
                ck = fold_lookup_checksum(ck, 0, 0);
            }
            sqlite3_reset(b2_q);
        }
        b2_sq_samples[r] = (double)(now_ns() - t0) / 1e6;
        b2_sq_hits = hits; b2_sq_vsum = vsum; b2_sq_ck = ck;
    }
    double b2_sqlite3_ms = median_double(b2_sq_samples, 5);
    sqlite3_finalize(b2_q);
    sqlite3_close(db2);

    uint64_t b2_cl_hits = 0, b2_cl_vsum = 0, b2_cl_ck = 0;
    double b2_cl_samples[7];
    for (size_t r = 0; r < 7; ++r) {
        uint64_t hits = 0, vsum = 0, ck = 0xCAFEBABE12345678ULL;
        uint64_t t0 = now_ns();
        for (size_t i = 0; i < b2_lookups; ++i) {
            int64_t idx = clang_btree_bsearch_i64(b2_key_arr, b2_keys, b2_queries[i]);
            if (idx >= 0) {
                int64_t v = b2_val_arr[(size_t)idx];
                hits++;
                vsum += (uint64_t)v;
                ck = fold_lookup_checksum(ck, 1, v);
            } else {
                ck = fold_lookup_checksum(ck, 0, 0);
            }
        }
        b2_cl_samples[r] = (double)(now_ns() - t0) / 1e6;
        b2_cl_hits = hits; b2_cl_vsum = vsum; b2_cl_ck = ck;
        sink += ck;
    }
    double b2_clang_ms = median_double(b2_cl_samples, 7);

    uint64_t b2_nb_hits = 0, b2_nb_vsum = 0, b2_nb_ck = 0;
    double b2_nb_samples[7];
    for (size_t r = 0; r < 7; ++r) {
        uint64_t hits = 0, vsum = 0, ck = 0xCAFEBABE12345678ULL;
        uint64_t t0 = now_ns();
        for (size_t i = 0; i < b2_lookups; ++i) {
            int64_t idx = fn_bsearch(b2_key_arr, (uint64_t)b2_keys, b2_queries[i]);
            if (idx >= 0) {
                int64_t v = b2_val_arr[(size_t)idx];
                hits++;
                vsum += (uint64_t)v;
                ck = fold_lookup_checksum(ck, 1, v);
            } else {
                ck = fold_lookup_checksum(ck, 0, 0);
            }
        }
        b2_nb_samples[r] = (double)(now_ns() - t0) / 1e6;
        b2_nb_hits = hits; b2_nb_vsum = vsum; b2_nb_ck = ck;
        sink += ck;
    }
    double b2_noble_ms = median_double(b2_nb_samples, 7);
    free(b2_key_arr);
    free(b2_val_arr);
    free(b2_queries);

    /* ========================================================================
     * BENCH 3: SQLite3 9-Byte Varint Decoding (1,000,000 mixed 1-9B varints)
     * ======================================================================== */
    uint8_t  *b3_src = aligned_alloc_checked(64, b3_varints * 9U);
    uint64_t *b3_dst = aligned_alloc_checked(64, b3_varints * sizeof(uint64_t));
    size_t b3_enc_bytes = 0;
    uint64_t rng3 = 0xB7E151628AED2A6AULL;
    for (size_t i = 0; i < b3_varints; ++i) {
        uint64_t kind = splitmix64_next(&rng3) % 100ULL;
        uint64_t v;
        if (kind < 70ULL) {
            v = splitmix64_next(&rng3) & 0x7FULL;
        } else if (kind < 85ULL) {
            v = 128ULL + (splitmix64_next(&rng3) & 0x3FFFULL);
        } else if (kind < 90ULL) {
            v = 16384ULL + (splitmix64_next(&rng3) & 0xFFFFFFFULL);
        } else if (kind < 95ULL) {
            v = (1ULL << 28) + (splitmix64_next(&rng3) & ((1ULL << 55) - 1ULL));
        } else {
            uint64_t e = splitmix64_next(&rng3);
            v = ((e & 7ULL) == 0ULL) ? UINT64_MAX : ((1ULL << 56) | e);
        }
        uint8_t eb[9];
        size_t el = encode_sqlite_varint(v, eb);
        memcpy(b3_src + b3_enc_bytes, eb, el);
        b3_enc_bytes += el;
    }

    uint64_t b3_cl_cnt = clang_varint_batch(b3_src, b3_enc_bytes, b3_dst, b3_varints);
    uint64_t b3_cl_sum = 0, b3_cl_ck = 0x1122334455667788ULL;
    for (uint64_t i = 0; i < b3_cl_cnt; ++i) {
        b3_cl_sum += b3_dst[i];
        b3_cl_ck = (b3_cl_ck * 1099511628211ULL) ^ b3_dst[i];
    }
    double b3_cl_samples[7];
    const size_t b3_reps = 10U;
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b3_reps; ++rep) {
            sink += clang_varint_batch(b3_src, b3_enc_bytes, b3_dst, b3_varints);
        }
        b3_cl_samples[r] = ((double)(now_ns() - t0) / (double)b3_reps) / 1e6;
    }
    double b3_clang_ms = median_double(b3_cl_samples, 7);

    memset(b3_dst, 0xAA, b3_varints * sizeof(uint64_t));
    uint64_t b3_nb_cnt = fn_varint(b3_src, (uint64_t)b3_enc_bytes, b3_dst, (uint64_t)b3_varints);
    uint64_t b3_nb_sum = 0, b3_nb_ck = 0x1122334455667788ULL;
    for (uint64_t i = 0; i < b3_nb_cnt; ++i) {
        b3_nb_sum += b3_dst[i];
        b3_nb_ck = (b3_nb_ck * 1099511628211ULL) ^ b3_dst[i];
    }
    double b3_nb_samples[7];
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b3_reps; ++rep) {
            sink += fn_varint(b3_src, (uint64_t)b3_enc_bytes, b3_dst, (uint64_t)b3_varints);
        }
        b3_nb_samples[r] = ((double)(now_ns() - t0) / (double)b3_reps) / 1e6;
    }
    double b3_noble_ms = median_double(b3_nb_samples, 7);
    free(b3_src);
    free(b3_dst);

    /* ========================================================================
     * BENCH 4: SQLite3 WAL Frame Checksum (1,000 x 4 KiB frames = 4 MiB)
     * ======================================================================== */
    const size_t pairs_per_frame = 512U;
    size_t total_u32 = b4_frames * pairs_per_frame * 2U;
    uint32_t *b4_buf = aligned_alloc_checked(64, total_u32 * sizeof(uint32_t));
    uint64_t rng4 = 0x6A09E667F3BCC908ULL;
    for (size_t i = 0; i < total_u32; ++i) {
        b4_buf[i] = (uint32_t)splitmix64_next(&rng4);
    }

    uint32_t b4_cl_s[2] = {0, 0};
    double b4_cl_samples[7];
    const size_t b4_reps = 16U;
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b4_reps; ++rep) {
            uint32_t s[2] = {0x377F0682U, 0x002DD4A8U};
            for (size_t fr = 0; fr < b4_frames; ++fr) {
                sink += clang_wal_checksum(b4_buf + fr * pairs_per_frame * 2U, pairs_per_frame, s[0], s[1], s);
            }
            b4_cl_s[0] = s[0]; b4_cl_s[1] = s[1];
        }
        b4_cl_samples[r] = ((double)(now_ns() - t0) / (double)b4_reps) / 1e6;
    }
    double b4_clang_ms = median_double(b4_cl_samples, 7);

    uint32_t b4_nb_s[2] = {0, 0};
    double b4_nb_samples[7];
    for (size_t r = 0; r < 7; ++r) {
        uint64_t t0 = now_ns();
        for (size_t rep = 0; rep < b4_reps; ++rep) {
            uint32_t s[2] = {0x377F0682U, 0x002DD4A8U};
            for (size_t fr = 0; fr < b4_frames; ++fr) {
                sink += fn_wal(b4_buf + fr * pairs_per_frame * 2U, (uint64_t)pairs_per_frame, s[0], s[1], s);
            }
            b4_nb_s[0] = s[0]; b4_nb_s[1] = s[1];
        }
        b4_nb_samples[r] = ((double)(now_ns() - t0) / (double)b4_reps) / 1e6;
    }
    double b4_noble_ms = median_double(b4_nb_samples, 7);
    free(b4_buf);

    /* ========================================================================
     * BENCH 5: 100% Pure Noble .nssa .npkg SQLite vs Official libsqlite3 3.53.3
     * Exact same deterministic dataset, schema, WAL fsync, and SQL workload!
     * ======================================================================== */
    int64_t *b5_vals  = aligned_alloc_checked(64, b5_rows * sizeof(int64_t));
    int64_t *b5_qkeys = aligned_alloc_checked(64, b5_lookups * sizeof(int64_t));
    uint64_t rng5 = 0x9E3779B97F4A7C15ULL;
    for (size_t i = 0; i < b5_rows; ++i) {
        b5_vals[i] = (int64_t)(splitmix64_next(&rng5) % 200001ULL) - 100000LL;
    }
    for (size_t i = 0; i < b5_lookups; ++i) {
        b5_qkeys[i] = (int64_t)(splitmix64_next(&rng5) % (uint64_t)b5_rows) + 1LL;
    }

    /* --- 5A. Official libsqlite3 (WAL + synchronous=FULL + prepared statements) --- */
    sqlite3 *db5 = NULL;
    check_sqlite(sqlite3_open(b5_sqlite_db_path, &db5), db5, "b5 open");
    char wal_mode_str[32] = "unknown";
    {
        sqlite3_stmt *pm = NULL;
        check_sqlite(sqlite3_prepare_v2(db5, "PRAGMA journal_mode=WAL;", -1, &pm, NULL), db5, "b5 wal pragma");
        if (sqlite3_step(pm) == SQLITE_ROW) {
            const unsigned char *txt = sqlite3_column_text(pm, 0);
            if (txt) snprintf(wal_mode_str, sizeof(wal_mode_str), "%s", (const char *)txt);
        }
        sqlite3_finalize(pm);
    }
    check_sqlite(sqlite3_exec(db5, "PRAGMA synchronous=FULL;", NULL, NULL, NULL), db5, "b5 sync full");

    uint64_t t5_sq_ins = now_ns();
    check_sqlite(sqlite3_exec(db5, "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER);", NULL, NULL, NULL), db5, "b5 create");
    check_sqlite(sqlite3_exec(db5, "BEGIN;", NULL, NULL, NULL), db5, "b5 begin");
    sqlite3_stmt *b5_ins = NULL;
    check_sqlite(sqlite3_prepare_v2(db5, "INSERT INTO items (id, val) VALUES (?1, ?2);", -1, &b5_ins, NULL), db5, "b5 prep ins");
    for (size_t i = 0; i < b5_rows; ++i) {
        sqlite3_bind_int64(b5_ins, 1, (sqlite3_int64)(i + 1U));
        sqlite3_bind_int64(b5_ins, 2, (sqlite3_int64)b5_vals[i]);
        if (sqlite3_step(b5_ins) != SQLITE_DONE) { fprintf(stderr, "b5 ins failed\n"); exit(3); }
        sqlite3_reset(b5_ins);
    }
    sqlite3_finalize(b5_ins);
    check_sqlite(sqlite3_exec(db5, "COMMIT;", NULL, NULL, NULL), db5, "b5 commit");
    double b5_sqlite3_insert_ms = (double)(now_ns() - t5_sq_ins) / 1e6;

    sqlite3_stmt *b5_pt = NULL;
    check_sqlite(sqlite3_prepare_v2(db5, "SELECT val FROM items WHERE id = ?1;", -1, &b5_pt, NULL), db5, "b5 prep pt");
    uint64_t b5_sq_pt_found = 0;
    int64_t  b5_sq_pt_sum = 0;
    uint64_t b5_sq_pt_ck = 0x123456789ABCDEF0ULL;
    uint64_t t5_sq_pt = now_ns();
    for (size_t i = 0; i < b5_lookups; ++i) {
        sqlite3_bind_int64(b5_pt, 1, b5_qkeys[i]);
        int rc = sqlite3_step(b5_pt);
        if (rc == SQLITE_ROW) {
            int64_t v = (int64_t)sqlite3_column_int64(b5_pt, 0);
            b5_sq_pt_found++;
            b5_sq_pt_sum += v;
            b5_sq_pt_ck = fold_lookup_checksum(b5_sq_pt_ck, 1, v);
        } else {
            b5_sq_pt_ck = fold_lookup_checksum(b5_sq_pt_ck, 0, 0);
        }
        sqlite3_reset(b5_pt);
    }
    double b5_sqlite3_lookup_ms = (double)(now_ns() - t5_sq_pt) / 1e6;
    sqlite3_finalize(b5_pt);

    sqlite3_stmt *b5_rng = NULL;
    check_sqlite(sqlite3_prepare_v2(db5, "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -25000 AND 25000;", -1, &b5_rng, NULL), db5, "b5 prep rng");
    uint64_t t5_sq_rng = now_ns();
    if (sqlite3_step(b5_rng) != SQLITE_ROW) { fprintf(stderr, "b5 rng step\n"); exit(3); }
    int64_t b5_sq_rng_cnt = (int64_t)sqlite3_column_int64(b5_rng, 0);
    int64_t b5_sq_rng_sum = (int64_t)sqlite3_column_int64(b5_rng, 1);
    int64_t b5_sq_rng_min = (int64_t)sqlite3_column_int64(b5_rng, 2);
    int64_t b5_sq_rng_max = (int64_t)sqlite3_column_int64(b5_rng, 3);
    double b5_sqlite3_range_ms = (double)(now_ns() - t5_sq_rng) / 1e6;
    sqlite3_finalize(b5_rng);

    sqlite3_stmt *b5_ic = NULL;
    check_sqlite(sqlite3_prepare_v2(db5, "PRAGMA integrity_check;", -1, &b5_ic, NULL), db5, "b5 prep ic");
    uint64_t t5_sq_ic = now_ns();
    if (sqlite3_step(b5_ic) != SQLITE_ROW) { fprintf(stderr, "b5 ic step\n"); exit(3); }
    const unsigned char *sq_ic_txt = sqlite3_column_text(b5_ic, 0);
    if (!sq_ic_txt || strcmp((const char *)sq_ic_txt, "ok") != 0) { fprintf(stderr, "sqlite3 ic failed\n"); exit(3); }
    double b5_sqlite3_integrity_ms = (double)(now_ns() - t5_sq_ic) / 1e6;
    sqlite3_finalize(b5_ic);
    sqlite3_close(db5);

    /* --- 5B. 100% Pure Noble .nssa .npkg SQLite (ZERO Rust SQL logic!) --- */
    GuardBuf g_ndb   = guard_alloc_rw(524288U);
    GuardBuf g_nwal  = guard_alloc_rw(262144U);
    GuardBuf g_nio   = guard_alloc_rw(4096U);
    GuardBuf g_nsql  = guard_alloc_rw(4096U);
    GuardBuf g_nvdbe = guard_alloc_rw(4096U);

    /* Pre-format ASCII SQL batch strings (24 rows per INSERT, matching sql_parser_vdbe.nssa)
       so formatting overhead is NOT charged to SQL lexing/parsing, just like SQLite3 query strings. */
    size_t num_batches = (b5_rows + 23U) / 24U;
    char **ins_sqls = calloc(num_batches > 0 ? num_batches : 1U, sizeof(char *));
    size_t *ins_lens = calloc(num_batches > 0 ? num_batches : 1U, sizeof(size_t));
    for (size_t b = 0; b < num_batches; ++b) {
        char *buf = malloc(1024U);
        int pos = snprintf(buf, 1024U, "INSERT INTO items VALUES ");
        size_t start = b * 24U;
        size_t end = start + 24U;
        if (end > b5_rows) end = b5_rows;
        for (size_t i = start; i < end; ++i) {
            if (i > start) buf[pos++] = ',';
            pos += snprintf(buf + pos, 1024U - (size_t)pos, "(%zu,%" PRId64 ")", i + 1U, b5_vals[i]);
        }
        buf[pos++] = ';';
        buf[pos] = '\0';
        ins_sqls[b] = buf;
        ins_lens[b] = (size_t)pos;
    }

    char **pt_sqls = calloc(b5_lookups > 0 ? b5_lookups : 1U, sizeof(char *));
    size_t *pt_lens = calloc(b5_lookups > 0 ? b5_lookups : 1U, sizeof(size_t));
    for (size_t i = 0; i < b5_lookups; ++i) {
        char *buf = malloc(64U);
        int len = snprintf(buf, 64U, "SELECT val FROM items WHERE id = %" PRId64 ";", b5_qkeys[i]);
        pt_sqls[i] = buf;
        pt_lens[i] = (size_t)len;
    }

    const char *sql_create = "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER);";
    const char *sql_begin  = "BEGIN;";
    const char *sql_commit = "COMMIT;";
    const char *sql_range  = "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -25000 AND 25000;";
    const char *sql_ic     = "PRAGMA integrity_check;";

    uint64_t n_ckpt_seq = 0;
    uint64_t n_wal_frames = 0;
    size_t   n_wal_bytes = 0;
    char noble_wal_path[1024];
    snprintf(noble_wal_path, sizeof(noble_wal_path), "%s-wal", b5_noble_db_path);

    /* Phase 1: CREATE TABLE + BEGIN + 5,000-row bulk INSERT + WAL COMMIT + fsync! */
    uint64_t t5_nb_ins = now_ns();
    exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                       g_nsql.payload, g_nvdbe.payload, sql_create, strlen(sql_create),
                       &n_ckpt_seq, NULL, NULL, NULL, NULL, NULL);
    exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                       g_nsql.payload, g_nvdbe.payload, sql_begin, strlen(sql_begin),
                       &n_ckpt_seq, NULL, NULL, NULL, NULL, NULL);
    for (size_t b = 0; b < num_batches; ++b) {
        exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                           g_nsql.payload, g_nvdbe.payload, ins_sqls[b], ins_lens[b],
                           &n_ckpt_seq, NULL, NULL, NULL, NULL, NULL);
    }
    exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                       g_nsql.payload, g_nvdbe.payload, sql_commit, strlen(sql_commit),
                       &n_ckpt_seq, NULL, NULL, NULL, &n_wal_frames, &n_wal_bytes);
    uint32_t n_db_pages = get_u32_be(g_ndb.payload + 28);
    size_t n_db_bytes = (size_t)n_db_pages * 4096U;
    write_and_fsync_file(b5_noble_db_path, g_ndb.payload, n_db_bytes);
    write_and_fsync_file(noble_wal_path, g_nwal.payload, n_wal_bytes);
    double b5_noble_insert_ms = (double)(now_ns() - t5_nb_ins) / 1e6;

    /* Phase 2: 500 PK Point Lookups (full ASCII SQL parse + B-tree seek in .nssa!) */
    uint64_t b5_nb_pt_found = 0;
    int64_t  b5_nb_pt_sum = 0;
    uint64_t b5_nb_pt_ck = 0x123456789ABCDEF0ULL;
    uint64_t t5_nb_pt = now_ns();
    for (size_t i = 0; i < b5_lookups; ++i) {
        int found = 0;
        int64_t val = 0;
        exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                           g_nsql.payload, g_nvdbe.payload, pt_sqls[i], pt_lens[i],
                           &n_ckpt_seq, &val, &found, NULL, NULL, NULL);
        if (found) {
            b5_nb_pt_found++;
            b5_nb_pt_sum += val;
            b5_nb_pt_ck = fold_lookup_checksum(b5_nb_pt_ck, 1, val);
        } else {
            b5_nb_pt_ck = fold_lookup_checksum(b5_nb_pt_ck, 0, 0);
        }
    }
    double b5_noble_lookup_ms = (double)(now_ns() - t5_nb_pt) / 1e6;

    /* Phase 3: Analytical Range Aggregate (full ASCII SQL parse + B-tree scan in .nssa!) */
    int64_t nb_agg[4] = {0, 0, 0, 0};
    uint64_t t5_nb_rng = now_ns();
    exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                       g_nsql.payload, g_nvdbe.payload, sql_range, strlen(sql_range),
                       &n_ckpt_seq, NULL, NULL, nb_agg, NULL, NULL);
    double b5_noble_range_ms = (double)(now_ns() - t5_nb_rng) / 1e6;

    /* Phase 4: Structural Integrity Audit (`PRAGMA integrity_check` in .nssa!) */
    uint64_t t5_nb_ic = now_ns();
    exec_nssa_sql_stmt(fn_parser, fn_pager, fn_wal_eng, g_ndb.payload, g_nwal.payload, g_nio.payload,
                       g_nsql.payload, g_nvdbe.payload, sql_ic, strlen(sql_ic),
                       &n_ckpt_seq, NULL, NULL, NULL, NULL, NULL);
    double b5_noble_integrity_ms = (double)(now_ns() - t5_nb_ic) / 1e6;

    /* --- 5C. Official libsqlite3 3.53.3 Interop Verification on `.npkg`-emitted `.db` + `-wal` --- */
    sqlite3 *db_interop = NULL;
    check_sqlite(sqlite3_open(b5_noble_db_path, &db_interop), db_interop, "interop open");
    char interop_ic[64] = "failed";
    {
        sqlite3_stmt *st = NULL;
        check_sqlite(sqlite3_prepare_v2(db_interop, "PRAGMA integrity_check;", -1, &st, NULL), db_interop, "interop ic");
        if (sqlite3_step(st) == SQLITE_ROW) {
            const unsigned char *txt = sqlite3_column_text(st, 0);
            if (txt) snprintf(interop_ic, sizeof(interop_ic), "%s", (const char *)txt);
        }
        sqlite3_finalize(st);
    }
    int64_t interop_rows = 0;
    {
        sqlite3_stmt *st = NULL;
        check_sqlite(sqlite3_prepare_v2(db_interop, "SELECT COUNT(*) FROM items;", -1, &st, NULL), db_interop, "interop cnt");
        if (sqlite3_step(st) == SQLITE_ROW) interop_rows = (int64_t)sqlite3_column_int64(st, 0);
        sqlite3_finalize(st);
    }
    int64_t interop_rcnt = 0, interop_rsum = 0, interop_rmin = 0, interop_rmax = 0;
    {
        sqlite3_stmt *st = NULL;
        check_sqlite(sqlite3_prepare_v2(db_interop, "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -25000 AND 25000;", -1, &st, NULL), db_interop, "interop rng");
        if (sqlite3_step(st) == SQLITE_ROW) {
            interop_rcnt = (int64_t)sqlite3_column_int64(st, 0);
            interop_rsum = (int64_t)sqlite3_column_int64(st, 1);
            interop_rmin = (int64_t)sqlite3_column_int64(st, 2);
            interop_rmax = (int64_t)sqlite3_column_int64(st, 3);
        }
        sqlite3_finalize(st);
    }
    sqlite3_close(db_interop);

    for (size_t b = 0; b < num_batches; ++b) free(ins_sqls[b]);
    free(ins_sqls);
    free(ins_lens);
    for (size_t i = 0; i < b5_lookups; ++i) free(pt_sqls[i]);
    free(pt_sqls);
    free(pt_lens);
    free(b5_vals);
    free(b5_qkeys);
    guard_free_rw(g_nvdbe);
    guard_free_rw(g_nsql);
    guard_free_rw(g_nio);
    guard_free_rw(g_nwal);
    guard_free_rw(g_ndb);

    printf("{\n");
    printf("  \"sqlite3_version\": \"%s\",\n", sqlite3_libversion());
    printf("  \"b1_lo\": %" PRId64 ",\n", b1_lo);
    printf("  \"b1_hi\": %" PRId64 ",\n", b1_hi);
    printf("  \"b1_sqlite3_scan_count\": %" PRIu64 ",\n", b1_sq_scan_cnt);
    printf("  \"b1_sqlite3_scan_sum\": %" PRId64 ",\n", b1_sq_scan_sum);
    printf("  \"b1_sqlite3_scan_ms\": %.6f,\n", b1_sqlite3_scan_ms);
    printf("  \"b1_sqlite3_idx_count\": %" PRIu64 ",\n", b1_sq_idx_cnt);
    printf("  \"b1_sqlite3_idx_sum\": %" PRId64 ",\n", b1_sq_idx_sum);
    printf("  \"b1_sqlite3_idx_ms\": %.6f,\n", b1_sqlite3_idx_ms);
    printf("  \"b1_clang_count\": %" PRIu64 ",\n", (uint64_t)b1_clang_cs[0]);
    printf("  \"b1_clang_sum\": %" PRId64 ",\n", b1_clang_cs[1]);
    printf("  \"b1_clang_ms\": %.6f,\n", b1_clang_ms);
    printf("  \"b1_noble_count\": %" PRIu64 ",\n", (uint64_t)b1_noble_cs[0]);
    printf("  \"b1_noble_sum\": %" PRId64 ",\n", b1_noble_cs[1]);
    printf("  \"b1_noble_ms\": %.6f,\n", b1_noble_ms);
    printf("  \"b2_sqlite3_hits\": %" PRIu64 ",\n", b2_sq_hits);
    printf("  \"b2_sqlite3_val_sum\": %" PRIu64 ",\n", b2_sq_vsum);
    printf("  \"b2_sqlite3_checksum\": %" PRIu64 ",\n", b2_sq_ck);
    printf("  \"b2_sqlite3_ms\": %.6f,\n", b2_sqlite3_ms);
    printf("  \"b2_clang_hits\": %" PRIu64 ",\n", b2_cl_hits);
    printf("  \"b2_clang_val_sum\": %" PRIu64 ",\n", b2_cl_vsum);
    printf("  \"b2_clang_checksum\": %" PRIu64 ",\n", b2_cl_ck);
    printf("  \"b2_clang_ms\": %.6f,\n", b2_clang_ms);
    printf("  \"b2_noble_hits\": %" PRIu64 ",\n", b2_nb_hits);
    printf("  \"b2_noble_val_sum\": %" PRIu64 ",\n", b2_nb_vsum);
    printf("  \"b2_noble_checksum\": %" PRIu64 ",\n", b2_nb_ck);
    printf("  \"b2_noble_ms\": %.6f,\n", b2_noble_ms);
    printf("  \"b3_encoded_bytes\": %zu,\n", b3_enc_bytes);
    printf("  \"b3_clang_count\": %" PRIu64 ",\n", b3_cl_cnt);
    printf("  \"b3_clang_sum\": %" PRIu64 ",\n", b3_cl_sum);
    printf("  \"b3_clang_checksum\": %" PRIu64 ",\n", b3_cl_ck);
    printf("  \"b3_clang_ms\": %.6f,\n", b3_clang_ms);
    printf("  \"b3_noble_count\": %" PRIu64 ",\n", b3_nb_cnt);
    printf("  \"b3_noble_sum\": %" PRIu64 ",\n", b3_nb_sum);
    printf("  \"b3_noble_checksum\": %" PRIu64 ",\n", b3_nb_ck);
    printf("  \"b3_noble_ms\": %.6f,\n", b3_noble_ms);
    printf("  \"b4_clang_s0\": %" PRIu32 ",\n", b4_cl_s[0]);
    printf("  \"b4_clang_s1\": %" PRIu32 ",\n", b4_cl_s[1]);
    printf("  \"b4_clang_ms\": %.6f,\n", b4_clang_ms);
    printf("  \"b4_noble_s0\": %" PRIu32 ",\n", b4_nb_s[0]);
    printf("  \"b4_noble_s1\": %" PRIu32 ",\n", b4_nb_s[1]);
    printf("  \"b4_noble_ms\": %.6f,\n", b4_noble_ms);
    printf("  \"b5_sqlite3_wal_mode\": \"%s\",\n", wal_mode_str);
    printf("  \"b5_sqlite3_insert_ms\": %.6f,\n", b5_sqlite3_insert_ms);
    printf("  \"b5_sqlite3_lookup_ms\": %.6f,\n", b5_sqlite3_lookup_ms);
    printf("  \"b5_sqlite3_range_ms\": %.6f,\n", b5_sqlite3_range_ms);
    printf("  \"b5_sqlite3_integrity_ms\": %.6f,\n", b5_sqlite3_integrity_ms);
    printf("  \"b5_sqlite3_point_found\": %" PRIu64 ",\n", b5_sq_pt_found);
    printf("  \"b5_sqlite3_point_sum\": %" PRId64 ",\n", b5_sq_pt_sum);
    printf("  \"b5_sqlite3_point_checksum\": %" PRIu64 ",\n", b5_sq_pt_ck);
    printf("  \"b5_sqlite3_range_count\": %" PRId64 ",\n", b5_sq_rng_cnt);
    printf("  \"b5_sqlite3_range_sum\": %" PRId64 ",\n", b5_sq_rng_sum);
    printf("  \"b5_sqlite3_range_min\": %" PRId64 ",\n", b5_sq_rng_min);
    printf("  \"b5_sqlite3_range_max\": %" PRId64 ",\n", b5_sq_rng_max);
    printf("  \"b5_noble_insert_ms\": %.6f,\n", b5_noble_insert_ms);
    printf("  \"b5_noble_lookup_ms\": %.6f,\n", b5_noble_lookup_ms);
    printf("  \"b5_noble_range_ms\": %.6f,\n", b5_noble_range_ms);
    printf("  \"b5_noble_integrity_ms\": %.6f,\n", b5_noble_integrity_ms);
    printf("  \"b5_noble_point_found\": %" PRIu64 ",\n", b5_nb_pt_found);
    printf("  \"b5_noble_point_sum\": %" PRId64 ",\n", b5_nb_pt_sum);
    printf("  \"b5_noble_point_checksum\": %" PRIu64 ",\n", b5_nb_pt_ck);
    printf("  \"b5_noble_range_count\": %" PRId64 ",\n", nb_agg[0]);
    printf("  \"b5_noble_range_sum\": %" PRId64 ",\n", nb_agg[1]);
    printf("  \"b5_noble_range_min\": %" PRId64 ",\n", nb_agg[2]);
    printf("  \"b5_noble_range_max\": %" PRId64 ",\n", nb_agg[3]);
    printf("  \"b5_noble_db_pages\": %u,\n", n_db_pages);
    printf("  \"b5_noble_db_bytes\": %zu,\n", n_db_bytes);
    printf("  \"b5_noble_wal_frames\": %" PRIu64 ",\n", n_wal_frames);
    printf("  \"b5_noble_wal_bytes\": %zu,\n", n_wal_bytes);
    printf("  \"b5_interop_integrity_check\": \"%s\",\n", interop_ic);
    printf("  \"b5_interop_row_count\": %" PRId64 ",\n", interop_rows);
    printf("  \"b5_interop_range_count\": %" PRId64 ",\n", interop_rcnt);
    printf("  \"b5_interop_range_sum\": %" PRId64 ",\n", interop_rsum);
    printf("  \"b5_interop_range_min\": %" PRId64 ",\n", interop_rmin);
    printf("  \"b5_interop_range_max\": %" PRId64 "\n", interop_rmax);
    printf("}\n");

    (void)sink;
    free_guarded_kernel(gk_wal_eng);
    free_guarded_kernel(gk_pager);
    free_guarded_kernel(gk_parser);
    free_guarded_kernel(gk_wal);
    free_guarded_kernel(gk_varint);
    free_guarded_kernel(gk_bsearch);
    free_guarded_kernel(gk_filter);
    return 0;
}
"#;
