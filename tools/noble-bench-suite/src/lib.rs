#![forbid(unsafe_code)]
//! Reusable, Reproducible Benchmark Suite & Fail-Closed Regression Gate for Noble.
//!
//! Covers all four new Noble capabilities end-to-end:
//! 1. **Suite 1 (`nostd_bench`):** Mechanically converted `#![no_std]` Rust -> `.nssa` native
//!    x86-64 on `PROT_NONE`-flanked `RX` pages (`>= 200,000` calls/kernel) vs REAL compiled
//!    Rust `-O3` (`noble_pcc_elf_core` / `noble_pcc_core`) with 100% bit-exact parity.
//! 2. **Suite 2 (`dogfood_scan_bench`):** Pure `.nssa` dogfood TCB hygiene scanner
//!    (`noble_hygiene_scan.nssa`, `noble_alpha_hash_prep.nssa`) on `PROT_NONE`-flanked `RX`
//!    pages across ALL real `.rs` files in `crates/noble-pcc/src/` & `crates/noble-pcc-core/src/`
//!    vs naive Rust UTF-8 baseline scan (`0` violations, 100% parity).
//! 3. **Suite 3 (`sqlite_ca_bench`):** Full 5-benchmark NobleSQLite `.npkg` v3 head-to-head race
//!    vs Clang `-O3 -march=native` & official `libsqlite3` (`noble_sqlite_bench`) PLUS live
//!    `DogfoodSqliteArtifactIndex` (`noble_iroh_store::sqlite_npkg_index`) cold CIC replay,
//!    warm batch `INSERT`, point `SELECT`, and range aggregate benchmarks.
//! 4. **Suite 4 (`ring_bench`):** Zero-VM-exit shared-memory SPSC ring (`noble_embed::shared_ring_io`)
//!    batched doorbell coalescing benchmark (`>= 100,000` messages, `ns/msg`, `M msg/s`,
//!    `vm_exits_saved_ratio`, linear slot ownership audit).

pub mod dogfood_scan_bench;
pub mod nostd_bench;
pub mod report;
pub mod sqlite_ca_bench;

use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

use noble_embed::shared_ring_io::{
    audit_linear_ring_ownership, create_shared_spsc_ring_pair, verified_adler32,
    verified_literal_find, BatchDoorbellPolicy, CompletionSlot, DescriptorSlot, RingCapacity,
    RingKernelOp, RingSecurityPolicy, SharedRingErrorKind, ADLER32_INIT, COMP_FLAG_MATCH_FOUND,
    COMP_FLAG_OK, COMP_STATUS_OK,
};
use noble_sqlite_bench::{detect_cpu_model, detect_git_commit};
use serde::{Deserialize, Serialize};

pub use dogfood_scan_bench::{
    naive_rust_utf8_hygiene_scan, run_dogfood_scan_bench_suite, DogfoodScanBenchConfig,
    DogfoodScanBenchReport, DEFAULT_DOGFOOD_SCAN_ITERS,
};
pub use nostd_bench::{
    run_nostd_bench_suite, NostdBenchConfig, NostdBenchReport, NostdKernelBenchEntry,
    DEFAULT_NOSTD_BENCH_CALLS, MIN_NOSTD_BENCH_CALLS,
};
pub use report::{
    compare_reports, compute_report_blake3, render_markdown_report, verify_report_blake3,
    BenchSuiteReport, ComparisonReport, MetricDirection, RegressionMetricDelta,
    E_BENCH_REGRESSION, REUSABLE_BENCH_COMPARE_SCHEMA, REUSABLE_BENCH_SUITE_DIGEST_DOMAIN,
    REUSABLE_BENCH_SUITE_SCHEMA,
};
pub use sqlite_ca_bench::{
    run_sqlite_ca_bench_suite, DogfoodCaIndexBenchMetrics, SqliteCaBenchConfig,
    SqliteCaBenchReport, DEFAULT_CA_INDEX_POINT_LOOKUPS, DEFAULT_CA_INDEX_RANGE_ITERS,
    DEFAULT_CA_INDEX_ROWS,
};

/// Minimum message count required by Bench Suite 4 (Zero-VM-Exit Shared SPSC Ring).
pub const MIN_RING_BENCH_MESSAGES: usize = 100_000;

/// Default message count for Bench Suite 4 (`131,072 >= 100,000`).
pub const DEFAULT_RING_BENCH_MESSAGES: usize = 131_072;

/// Default ring capacity (`1024` slots, power of two in `16..=4096`).
pub const DEFAULT_RING_CAPACITY: usize = 1_024;

/// Default doorbell batch coalescing threshold (`64` -> `~98.4%` VM exits saved).
pub const DEFAULT_RING_DOORBELL_BATCH: u32 = 64;

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

/// Closed error enum for `noble-bench-suite` (fail-closed, zero silent fallbacks).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BenchSuiteError {
    Config(String),
    Toolchain(String),
    Compile(String),
    Runner(String),
    Parse(String),
    Parity(String),
    Regression(String),
    Io(String),
}

impl BenchSuiteError {
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Config(_) => "E_BENCH_CONFIG",
            Self::Toolchain(_) => "E_BENCH_TOOLCHAIN",
            Self::Compile(_) => "E_BENCH_COMPILE",
            Self::Runner(_) => "E_BENCH_RUNNER",
            Self::Parse(_) => "E_BENCH_PARSE",
            Self::Parity(_) => "E_BENCH_PARITY",
            Self::Regression(_) => E_BENCH_REGRESSION,
            Self::Io(_) => "E_BENCH_IO",
        }
    }
}

impl fmt::Display for BenchSuiteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Config(m)
            | Self::Toolchain(m)
            | Self::Compile(m)
            | Self::Runner(m)
            | Self::Parse(m)
            | Self::Parity(m)
            | Self::Regression(m)
            | Self::Io(m) => write!(f, "{}: {m}", self.code()),
        }
    }
}

impl std::error::Error for BenchSuiteError {}

/// RAII temporary directory guard that always cleans up on drop.
pub(crate) struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    pub(crate) fn new(prefix: &str) -> Result<Self, BenchSuiteError> {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = env::temp_dir().join(format!("noble-bench-suite-{prefix}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).map_err(|e| {
            BenchSuiteError::Io(format!("create tempdir `{}`: {e}", dir.display()))
        })?;
        Ok(Self { path: dir })
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Probe C compiler dynamically from `NOBLE_CLANG`, `CC`, `clang`, `cc`, `gcc`.
/// Never hardcodes Nix store paths.
pub fn probe_c_compiler() -> Result<(String, String), BenchSuiteError> {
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

    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("--version").output() {
            if out.status.success() {
                let first_line = String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("unknown")
                    .trim()
                    .to_string();
                return Ok((cand, first_line));
            }
        }
    }
    Err(BenchSuiteError::Toolchain(
        "no working C compiler found (set NOBLE_CLANG or install clang/cc/gcc)".to_string(),
    ))
}

/// Resolve the repository root directory containing `crates/` and `kernels/`.
pub fn default_repo_root() -> Result<PathBuf, BenchSuiteError> {
    if let Ok(env_root) = env::var("NOBLE_REPO_ROOT") {
        let p = PathBuf::from(env_root.trim());
        if p.join("crates").is_dir() && p.join("kernels").is_dir() {
            return Ok(p);
        }
    }
    if let Ok(cwd) = env::current_dir() {
        if cwd.join("crates").is_dir() && cwd.join("kernels").is_dir() {
            return Ok(cwd);
        }
    }
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    if let Some(root) = manifest_dir.parent().and_then(Path::parent) {
        if root.join("crates").is_dir() && root.join("kernels").is_dir() {
            return Ok(root.to_path_buf());
        }
    }
    Err(BenchSuiteError::Config(
        "could not locate Noble repository root (set NOBLE_REPO_ROOT or run from repo root)"
            .to_string(),
    ))
}

/// Closed enum selecting which benchmark suite(s) to execute.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SuiteSelection {
    All,
    Nostd,
    DogfoodScan,
    SqliteCa,
    Ring,
}

impl SuiteSelection {
    pub fn parse(raw: &str) -> Result<Self, BenchSuiteError> {
        match raw {
            "all" => Ok(Self::All),
            "nostd" => Ok(Self::Nostd),
            "dogfood-scan" => Ok(Self::DogfoodScan),
            "sqlite-ca" => Ok(Self::SqliteCa),
            "ring" => Ok(Self::Ring),
            other => Err(BenchSuiteError::Config(format!(
                "unknown --suite `{other}` (expected one of: all, nostd, dogfood-scan, sqlite-ca, ring)"
            ))),
        }
    }

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Nostd => "nostd",
            Self::DogfoodScan => "dogfood-scan",
            Self::SqliteCa => "sqlite-ca",
            Self::Ring => "ring",
        }
    }
}

/// Configuration for Bench Suite 4 (Zero-VM-Exit Shared SPSC Ring).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SharedRingBenchConfig {
    pub ring_capacity: usize,
    pub doorbell_batch_threshold: u32,
    pub total_messages: usize,
}

impl SharedRingBenchConfig {
    pub const fn full() -> Self {
        Self {
            ring_capacity: DEFAULT_RING_CAPACITY,
            doorbell_batch_threshold: DEFAULT_RING_DOORBELL_BATCH,
            total_messages: DEFAULT_RING_BENCH_MESSAGES,
        }
    }
}

/// Complete Bench Suite 4 report (`noble_embed::shared_ring_io`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SharedRingBenchReport {
    pub ring_capacity: usize,
    pub doorbell_batch_threshold: u32,
    pub total_messages: usize,
    pub elapsed_ms: f64,
    pub ns_per_msg: f64,
    pub m_msgs_per_sec: f64,
    pub sq_doorbell_kicks: u64,
    pub cq_doorbell_kicks: u64,
    pub sq_backpressure_stalls: u64,
    pub cq_backpressure_stalls: u64,
    pub sq_vm_exits_saved_ratio: f64,
    pub cq_vm_exits_saved_ratio: f64,
    pub vm_exits_saved_ratio: f64,
    pub mismatches: u64,
    pub linear_ownership_audit_ok: bool,
    pub parity_passed: bool,
}

fn fill_deterministic_bytes(buf: &mut [u8], seed: u64) {
    let mut x = seed;
    for chunk in buf.chunks_mut(8) {
        x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        let bytes = z.to_le_bytes();
        for (dst, &src) in chunk.iter_mut().zip(bytes.iter()) {
            *dst = src;
        }
    }
}

/// Run Bench Suite 4 — Zero-VM-Exit Shared-Memory SPSC Ring (`noble_embed::shared_ring_io`).
///
/// Exercises a live two-thread producer (`HostRingEndpoint`) / consumer (`GuestRingEndpoint`)
/// SPSC ring pair across `>= 100,000` messages cycling all 4 verified kernel ops (`Adler32`,
/// `Blake3Hash`, `LiteralFind`, `Echo`), asserting 100% bit-exact completion parity, linear
/// slot ownership conservation, and batched doorbell coalescing (`vm_exits_saved_ratio`).
pub fn run_shared_ring_bench_suite(
    cfg: SharedRingBenchConfig,
) -> Result<SharedRingBenchReport, BenchSuiteError> {
    if cfg.total_messages < MIN_RING_BENCH_MESSAGES {
        return Err(BenchSuiteError::Config(format!(
            "total_messages {} < required minimum {MIN_RING_BENCH_MESSAGES}",
            cfg.total_messages
        )));
    }

    let cap = RingCapacity::new(cfg.ring_capacity)
        .map_err(|e| BenchSuiteError::Config(format!("invalid ring_capacity: {e}")))?;
    let doorbell = BatchDoorbellPolicy::new(cap, cfg.doorbell_batch_threshold)
        .map_err(|e| BenchSuiteError::Config(format!("invalid doorbell_batch_threshold: {e}")))?;

    // Build deterministic 4 KiB read-only shared arena holding payloads for all 4 ops.
    let mut raw_arena = vec![0u8; 4096];
    fill_deterministic_bytes(&mut raw_arena, 0x5150_ABCD_2026_0001);

    let adler_off: u64 = 0;
    let adler_len: u32 = 64;
    let b3_off: u64 = 64;
    let b3_len: u32 = 64;
    let lf_off: u64 = 128;
    let lf_needle_len: u64 = 8;
    let lf_haystack_len: usize = 64;
    let lf_len: u32 = (lf_needle_len as u32) + (lf_haystack_len as u32);
    // Embed needle deterministically at haystack offset 29 so `LiteralFind` matches at 29.
    let needle = *b"NBLRING!";
    raw_arena[128..136].copy_from_slice(&needle);
    for b in &mut raw_arena[136..200] {
        if *b == b'N' {
            *b = b'X';
        }
    }
    raw_arena[136 + 29..136 + 29 + 8].copy_from_slice(&needle);

    let echo_off: u64 = 256;
    let echo_len: u32 = 64;

    let expected_adler = verified_adler32(&raw_arena[0..64], ADLER32_INIT)
        .map_err(|e| BenchSuiteError::Parity(format!("ref verified_adler32: {e}")))?;
    let expected_b3_digest = *blake3::hash(&raw_arena[64..128]).as_bytes();
    let expected_b3_u64 = u64::from_le_bytes([
        expected_b3_digest[0],
        expected_b3_digest[1],
        expected_b3_digest[2],
        expected_b3_digest[3],
        expected_b3_digest[4],
        expected_b3_digest[5],
        expected_b3_digest[6],
        expected_b3_digest[7],
    ]);
    let expected_lf_pos = verified_literal_find(
        &raw_arena[128..136],
        &raw_arena[136..200],
    )
    .map_err(|e| BenchSuiteError::Parity(format!("ref verified_literal_find: {e}")))?
    .ok_or_else(|| BenchSuiteError::Parity("expected LiteralFind match".to_string()))?;

    let arena: Arc<[u8]> = Arc::from(raw_arena.into_boxed_slice());
    let (mut host, mut guest) = create_shared_spsc_ring_pair(
        cap,
        doorbell,
        RingSecurityPolicy::VerifyTagIfPresent,
        Arc::clone(&arena),
    )
    .map_err(|e| BenchSuiteError::Runner(format!("create_shared_spsc_ring_pair: {e}")))?;

    let desc_table = [
        DescriptorSlot::untagged(adler_off, adler_len, RingKernelOp::Adler32, ADLER32_INIT),
        DescriptorSlot::untagged(b3_off, b3_len, RingKernelOp::Blake3Hash, 0),
        DescriptorSlot::untagged(lf_off, lf_len, RingKernelOp::LiteralFind, lf_needle_len),
        DescriptorSlot::untagged(echo_off, echo_len, RingKernelOp::Echo, 0),
    ];

    let total_msgs = cfg.total_messages;
    let batch_size = cfg.doorbell_batch_threshold as usize;

    let start = Instant::now();
    let consumer = thread::spawn(move || -> Result<_, BenchSuiteError> {
        let mut handled: usize = 0;
        while handled < total_msgs {
            match guest.try_poll_and_dispatch_one() {
                Ok(_comp) => {
                    handled += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingEmpty => {
                    guest.flush_cq_doorbell();
                    guest.flush_sq_release();
                    thread::yield_now();
                }
                Err(err) if err.kind == SharedRingErrorKind::RingFull => {
                    guest.flush_cq_doorbell();
                    thread::yield_now();
                }
                Err(err) => {
                    return Err(BenchSuiteError::Runner(format!(
                        "guest dispatch error at msg {handled}: {err}"
                    )));
                }
            }
        }
        guest.flush_sq_release();
        guest.flush_cq_doorbell();
        Ok(guest.cq_doorbell_stats())
    });

    let mut sent: usize = 0;
    let mut recvd: usize = 0;
    let mut mismatches: u64 = 0;

    while recvd < total_msgs {
        let mut burst = 0usize;
        while sent < total_msgs && burst < batch_size {
            let desc = desc_table[sent & 3];
            match host.try_submit(desc) {
                Ok(seq) => {
                    if seq != (sent as u32) {
                        mismatches = mismatches.saturating_add(1);
                    }
                    sent += 1;
                    burst += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingFull => {
                    break;
                }
                Err(err) => {
                    return Err(BenchSuiteError::Runner(format!(
                        "host submit error at msg {sent}: {err}"
                    )));
                }
            }
        }
        if sent == total_msgs {
            host.flush_sq_doorbell();
        }
        let mut drained = false;
        while recvd < total_msgs {
            match host.try_recv_completion() {
                Ok(comp) => {
                    drained = true;
                    let CompletionSlot {
                        seq,
                        status,
                        flags,
                        opcode,
                        bytes_processed,
                        result_u64,
                        digest,
                    } = comp;
                    let ok = seq == (recvd as u32)
                        && status == COMP_STATUS_OK
                        && match recvd & 3 {
                            0 => {
                                opcode == RingKernelOp::Adler32.to_u16()
                                    && flags == COMP_FLAG_OK
                                    && bytes_processed == adler_len
                                    && result_u64 == u64::from(expected_adler)
                            }
                            1 => {
                                opcode == RingKernelOp::Blake3Hash.to_u16()
                                    && flags == COMP_FLAG_OK
                                    && bytes_processed == b3_len
                                    && result_u64 == expected_b3_u64
                                    && digest == expected_b3_digest
                            }
                            2 => {
                                opcode == RingKernelOp::LiteralFind.to_u16()
                                    && flags == (COMP_FLAG_OK | COMP_FLAG_MATCH_FOUND)
                                    && bytes_processed == lf_len
                                    && result_u64 == (expected_lf_pos as u64)
                            }
                            _ => {
                                opcode == RingKernelOp::Echo.to_u16()
                                    && flags == COMP_FLAG_OK
                                    && bytes_processed == echo_len
                                    && result_u64 == u64::from(echo_len)
                            }
                        };
                    if !ok {
                        mismatches = mismatches.saturating_add(1);
                    }
                    recvd += 1;
                }
                Err(err) if err.kind == SharedRingErrorKind::RingEmpty => {
                    break;
                }
                Err(err) => {
                    return Err(BenchSuiteError::Runner(format!(
                        "host recv error at msg {recvd}: {err}"
                    )));
                }
            }
        }
        if !drained {
            host.flush_cq_release();
            if sent < total_msgs {
                host.flush_sq_doorbell();
            }
            thread::yield_now();
        }
    }
    host.flush_cq_release();
    let elapsed_ns = start.elapsed().as_nanos().max(1) as f64;

    let cq_stats = consumer
        .join()
        .map_err(|_| BenchSuiteError::Runner("shared ring consumer thread panicked".to_string()))??;
    let sq_stats = host.sq_doorbell_stats();

    let (sq_hdr, sq_owners) = host
        .snapshot_sq_for_audit()
        .map_err(|e| BenchSuiteError::Parity(format!("snapshot_sq_for_audit: {e}")))?;
    let linear_ownership_audit_ok = audit_linear_ring_ownership(&sq_hdr, &sq_owners).is_ok();

    let sq_saved = sq_stats.vm_exits_saved_ratio();
    let cq_saved = cq_stats.vm_exits_saved_ratio();
    let total_submits = sq_stats
        .messages_submitted
        .saturating_add(cq_stats.messages_submitted);
    let total_kicks = sq_stats
        .doorbell_kicks
        .saturating_add(cq_stats.doorbell_kicks);
    let combined_saved = if total_submits == 0 {
        0.0
    } else {
        (total_submits.saturating_sub(total_kicks) as f64) / (total_submits as f64)
    };

    let elapsed_ms = elapsed_ns / 1e6;
    let ns_per_msg = elapsed_ns / (total_msgs as f64);
    let m_msgs_per_sec = ((total_msgs as f64) / elapsed_ns) * 1_000.0;

    let parity_passed = mismatches == 0 && linear_ownership_audit_ok;
    if !parity_passed {
        return Err(BenchSuiteError::Parity(format!(
            "shared SPSC ring parity failed: mismatches={mismatches}, ownership_audit={linear_ownership_audit_ok}"
        )));
    }

    Ok(SharedRingBenchReport {
        ring_capacity: cfg.ring_capacity,
        doorbell_batch_threshold: cfg.doorbell_batch_threshold,
        total_messages: total_msgs,
        elapsed_ms,
        ns_per_msg,
        m_msgs_per_sec,
        sq_doorbell_kicks: sq_stats.doorbell_kicks,
        cq_doorbell_kicks: cq_stats.doorbell_kicks,
        sq_backpressure_stalls: sq_stats.backpressure_stalls,
        cq_backpressure_stalls: cq_stats.backpressure_stalls,
        sq_vm_exits_saved_ratio: sq_saved,
        cq_vm_exits_saved_ratio: cq_saved,
        vm_exits_saved_ratio: combined_saved,
        mismatches,
        linear_ownership_audit_ok,
        parity_passed,
    })
}

/// Top-level configuration covering all 4 suites.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SuiteRunConfig {
    pub selection: SuiteSelection,
    pub nostd: NostdBenchConfig,
    pub dogfood_scan: DogfoodScanBenchConfig,
    pub sqlite_ca: SqliteCaBenchConfig,
    pub ring: SharedRingBenchConfig,
}

impl SuiteRunConfig {
    pub const fn full(selection: SuiteSelection) -> Self {
        Self {
            selection,
            nostd: NostdBenchConfig::full(),
            dogfood_scan: DogfoodScanBenchConfig::full(),
            sqlite_ca: SqliteCaBenchConfig::full(),
            ring: SharedRingBenchConfig::full(),
        }
    }
}

/// Execute the selected reusable benchmark suite(s) and return a content-addressed [`BenchSuiteReport`].
pub fn run_bench_suite(
    repo_root: &Path,
    cfg: SuiteRunConfig,
) -> Result<BenchSuiteReport, BenchSuiteError> {
    let compiler_version = probe_c_compiler()
        .map(|(_, ver)| ver)
        .unwrap_or_else(|_| "unavailable".to_string());
    let git_commit = detect_git_commit();
    let cpu_model = detect_cpu_model();

    let (nostd_suite, dogfood_scan_suite, sqlite_ca_suite, ring_suite) = match cfg.selection {
        SuiteSelection::All => (
            Some(run_nostd_bench_suite(repo_root, cfg.nostd)?),
            Some(run_dogfood_scan_bench_suite(repo_root, cfg.dogfood_scan)?),
            Some(run_sqlite_ca_bench_suite(cfg.sqlite_ca)?),
            Some(run_shared_ring_bench_suite(cfg.ring)?),
        ),
        SuiteSelection::Nostd => (
            Some(run_nostd_bench_suite(repo_root, cfg.nostd)?),
            None,
            None,
            None,
        ),
        SuiteSelection::DogfoodScan => (
            None,
            Some(run_dogfood_scan_bench_suite(repo_root, cfg.dogfood_scan)?),
            None,
            None,
        ),
        SuiteSelection::SqliteCa => (
            None,
            None,
            Some(run_sqlite_ca_bench_suite(cfg.sqlite_ca)?),
            None,
        ),
        SuiteSelection::Ring => (
            None,
            None,
            None,
            Some(run_shared_ring_bench_suite(cfg.ring)?),
        ),
    };

    let all_parity_passed = nostd_suite.as_ref().is_none_or(|s| s.parity_passed)
        && dogfood_scan_suite.as_ref().is_none_or(|s| s.parity_passed)
        && sqlite_ca_suite.as_ref().is_none_or(|s| s.parity_passed)
        && ring_suite.as_ref().is_none_or(|s| s.parity_passed);

    let mut report = BenchSuiteReport {
        schema: REUSABLE_BENCH_SUITE_SCHEMA.to_string(),
        git_commit,
        cpu_model,
        compiler_version,
        suite_selection: cfg.selection.as_str().to_string(),
        nostd_suite,
        dogfood_scan_suite,
        sqlite_ca_suite,
        ring_suite,
        all_parity_passed,
        receipt_blake3: String::new(),
    };
    report.receipt_blake3 = compute_report_blake3(&report);
    Ok(report)
}
