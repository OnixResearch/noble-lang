#![forbid(unsafe_code)]
//! Exhaustive SQLite3 Compatibility & Differential Oracle E2E Suite for NobleSQLite.
//!
//! Runs the live `#![no_std]` `NoStdLeanKernel` CIC-replayed & SP 800-208 LMS-authenticated
//! `noble-sqlite.npkg` v3 (`statement_bound = true`; honestly `admitted = false` and
//! `spec_verified = false` because the theorems are not bound to the bytes, audit C1/C2;
//! mapping ONLY the single linked `sql_vdbe_root_exec` binary — ZERO Rust/C SQL or VDBE logic!)
//! in lockstep against official `sqlite3`:
//!
//! - **Part A:** SQLLogicTest-style deterministic conformance matrix (`>= 200` queries)
//! - **Part B:** `SQLancer`-style randomized differential fuzzer (`>= 10,000` SQL ops across `25` seeds)
//! - **Part C:** True bidirectional `.db` interoperability (`sqlite3 -> noble-sqlite.npkg` AND
//!   `noble-sqlite.npkg -> sqlite3` with `PRAGMA integrity_check = ok`)
//! - **Part D:** Deterministic power-loss & bit-flip crash DST (`>= 100` seeds, `0` silent corruptions)
//! - **Part E:** Fail-closed unsupported-SQL boundary suite (`>= 30` out-of-scope SQLite features)
//! - **Final Gate:** Machine-checked [`SqliteCompatReport`] (`noble-sqlite-compat-report/v1`)
//!   with BLAKE3 digest verification and honest scope disclosure.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_pack::unpkg::E_UNPKG_NOT_NPKG;
use noble_sqlite::compat_report::{
    probe_sqlite3_bin, probe_sqlite3_version, HonestScopeDisclosure, SqliteCompatReport,
    SqliteCompatReportMetrics, MIN_CRASH_DST_SEEDS, MIN_SQLANCER_OPS, MIN_SQLANCER_SEEDS,
    MIN_SQLLOGICTEST_QUERIES, MIN_UNSUPPORTED_FEATURES, SQLITE_COMPAT_REPORT_SCHEMA_V1,
};
use noble_sqlite::{
    build_sqlite_npkg_v3, build_sqlite_unpkg, default_repo_root, load_and_verify_npkg_v3_bytes,
    wal_path_for, NpkgRunOptions, NpkgSqliteError, NpkgStatementResult, NpkgVfsRunner,
    VerifiedSqliteNpkgV3Handle,
};

static ORACLE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const I64_MIN_PLUS_1: i64 = -9_223_372_036_854_775_807;
const I64_MAX_VAL: i64 = 9_223_372_036_854_775_807;
const WAL_HEADER_BYTES: usize = 32;
const WAL_FRAME_HEADER_BYTES: usize = 24;
const WAL_PAGE_BYTES: usize = 4_096;
const WAL_FRAME_BYTES: usize = WAL_FRAME_HEADER_BYTES + WAL_PAGE_BYTES;

struct OracleTempDir {
    path: PathBuf,
}

impl OracleTempDir {
    fn new(tag: &str) -> Self {
        let seq = ORACLE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_sqlite_compat_oracle_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create oracle tempdir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for OracleTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct LiveOracleEnv {
    handle: VerifiedSqliteNpkgV3Handle,
    runner: NpkgVfsRunner,
    sqlite3_bin: String,
    sqlite3_version: String,
    git_commit: String,
}

static LIVE_ORACLE_ENV: OnceLock<LiveOracleEnv> = OnceLock::new();
static PART_A_RESULT: OnceLock<PartAMetrics> = OnceLock::new();
static PART_B_RESULT: OnceLock<PartBMetrics> = OnceLock::new();
static PART_C_RESULT: OnceLock<PartCMetrics> = OnceLock::new();
static PART_D_RESULT: OnceLock<PartDMetrics> = OnceLock::new();
static PART_E_RESULT: OnceLock<PartEMetrics> = OnceLock::new();

#[derive(Debug, Clone, Copy)]
struct PartAMetrics {
    passed: u64,
    total: u64,
}

#[derive(Debug, Clone, Copy)]
struct PartBMetrics {
    ops_verified: u64,
    seeds: u64,
    divergences: u64,
}

#[derive(Debug, Clone, Copy)]
struct PartCMetrics {
    sqlite3_to_noble: u64,
    noble_to_sqlite3: u64,
}

#[derive(Debug, Clone, Copy)]
struct PartDMetrics {
    seeds: u64,
    silent_corruptions: u64,
}

#[derive(Debug, Clone, Copy)]
struct PartEMetrics {
    rejected: u64,
    total: u64,
}

fn probe_git_commit() -> String {
    let repo = default_repo_root().expect("repo root");
    let out = Command::new("git")
        .arg("-C")
        .arg(&repo)
        .args(["rev-parse", "--short=12", "HEAD"])
        .output();
    if let Ok(o) = out {
        if o.status.success() {
            let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
            if !s.is_empty() {
                return s;
            }
        }
    }
    "unknown".to_string()
}

fn oracle_env() -> &'static LiveOracleEnv {
    LIVE_ORACLE_ENV.get_or_init(|| {
        let built = build_sqlite_npkg_v3().expect("build real proof-carrying noble-sqlite.npkg v3");
        let handle = load_and_verify_npkg_v3_bytes(
            &built.npkg_bytes,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .expect("live #![no_std] NoStdLeanKernel CIC replay must admit noble-sqlite.npkg v3");

        assert!(handle.statement_bound(), "npkg v3 handle must be statement-bound");
        assert!(!handle.spec_verified(), "SQLite theorems are not bound to the symbols' bytes");
        assert!(
            handle.statement_bound(),
            "npkg v3 handle must be statement_bound"
        );
        assert!(
            handle.witness().live_replayed(),
            "npkg v3 handle must be live_replayed"
        );
        // Invariant #15: single-kernel in-process CIC replay never claims offline triple-kernel.
        assert!(
            !handle.independent_kernel_verified(),
            "in-process single-kernel replay must keep independent_kernel_verified=false"
        );

        // Fail-closed `.unpkg` refusal before RX mapping.
        let unpkg = build_sqlite_unpkg().expect("build unpkg negative control");
        let unpkg_err = load_and_verify_npkg_v3_bytes(
            &unpkg.unpkg_bytes,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
            None,
        )
        .expect_err(".unpkg must be rejected by .npkg v3 verifier");
        assert_eq!(unpkg_err.code(), E_UNPKG_NOT_NPKG);

        let runner = NpkgVfsRunner::from_verified_npkg_v3(&handle)
            .expect("construct zero-C-VDBE runner from verified .npkg v3");
        let sqlite3_bin = probe_sqlite3_bin();
        let sqlite3_version =
            probe_sqlite3_version(&sqlite3_bin).expect("probe official sqlite3 3.x version");
        let git_commit = probe_git_commit();

        LiveOracleEnv {
            handle,
            runner,
            sqlite3_bin,
            sqlite3_version,
            git_commit,
        }
    })
}

/// Deterministic SplitMix64 PRNG (zero external crate dependencies).
struct DetRng {
    state: u64,
}

impl DetRng {
    const fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn next_i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        assert!(lo <= hi);
        let span = hi.abs_diff(lo);
        if span == u64::MAX {
            return i64::from_le_bytes(self.next_u64().to_le_bytes());
        }
        let offset = self.next_u64() % (span + 1);
        lo.wrapping_add_unsigned(offset)
    }
}

fn run_sqlite3_query(env: &LiveOracleEnv, db_path: &Path, sql: &str) -> String {
    let out = Command::new(&env.sqlite3_bin)
        .arg(db_path)
        .arg(sql)
        .output()
        .unwrap_or_else(|e| panic!("invoke `{}` failed: {e}", env.sqlite3_bin));
    assert!(
        out.status.success(),
        "sqlite3 failed on `{sql}`:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn run_sqlite3_expect_err(env: &LiveOracleEnv, db_path: &Path, sql: &str) -> String {
    let out = Command::new(&env.sqlite3_bin)
        .arg(db_path)
        .arg(sql)
        .output()
        .unwrap_or_else(|e| panic!("invoke `{}` failed: {e}", env.sqlite3_bin));
    assert!(
        !out.status.success(),
        "expected sqlite3 error on `{sql}`, but succeeded with stdout `{}`",
        String::from_utf8_lossy(&out.stdout)
    );
    String::from_utf8_lossy(&out.stderr).trim().to_string()
}

fn run_sqlite3_script_file(env: &LiveOracleEnv, db_path: &Path, script: &str) -> String {
    let tmp = OracleTempDir::new("sq3_script");
    let script_path = tmp.path().join("batch.sql");
    fs::write(&script_path, script).expect("write sqlite3 batch script");
    let file = File::open(&script_path).expect("open sqlite3 batch script");
    let out = Command::new(&env.sqlite3_bin)
        .arg(db_path)
        .stdin(Stdio::from(file))
        .output()
        .unwrap_or_else(|e| panic!("invoke `{}` failed: {e}", env.sqlite3_bin));
    assert!(
        out.status.success(),
        "sqlite3 batch script failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).to_string()
}

/// Run an ordered list of SQL statements on official `sqlite3` in ONE process invocation,
/// returning the exact stdout lines emitted by each individual statement.
fn run_sqlite3_lockstep_batch(
    env: &LiveOracleEnv,
    db_path: &Path,
    statements: &[&str],
) -> Vec<Vec<String>> {
    let mut script = String::with_capacity(statements.len() * 64 + 128);
    script.push_str(".bail on\n.mode list\n.separator |\n.nullvalue NULL\n");
    for (idx, stmt) in statements.iter().enumerate() {
        script.push_str(&format!(".print ===STMT:{idx}===\n"));
        let trimmed = stmt.trim();
        script.push_str(trimmed);
        if !trimmed.ends_with(';') {
            script.push(';');
        }
        script.push('\n');
        script.push_str(&format!(".print ===END:{idx}===\n"));
    }

    let stdout = run_sqlite3_script_file(env, db_path, &script);
    let mut results: Vec<Vec<String>> = vec![Vec::new(); statements.len()];
    let mut current: Option<usize> = None;

    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("===STMT:") {
            if let Some(num_str) = rest.strip_suffix("===") {
                let idx = num_str.parse::<usize>().expect("valid stmt start index");
                current = Some(idx);
                continue;
            }
        }
        if let Some(rest) = line.strip_prefix("===END:") {
            if let Some(num_str) = rest.strip_suffix("===") {
                let idx = num_str.parse::<usize>().expect("valid stmt end index");
                assert_eq!(current, Some(idx), "mismatched sqlite3 sentinel end");
                current = None;
                continue;
            }
        }
        if let Some(idx) = current {
            results[idx].push(line.to_string());
        }
    }
    assert!(current.is_none(), "unterminated sqlite3 statement sentinel");
    results
}

/// Format a [`NpkgStatementResult`] into canonical `sqlite3` list-mode lines (`|`, `NULL`)
/// for direct lockstep comparison against official `sqlite3`.
fn format_noble_stmt_as_sqlite3_lines(stmt: &NpkgStatementResult) -> Vec<String> {
    if stmt.stmt_kind == 11 {
        return vec![stmt
            .integrity_status
            .clone()
            .unwrap_or_else(|| "missing".to_string())];
    }
    if stmt.stmt_kind == 3 || stmt.stmt_kind == 4 {
        let mut lines = Vec::with_capacity(stmt.rows.len());
        for row in &stmt.rows {
            let formatted: Vec<String> = row
                .iter()
                .map(|cell| match cell {
                    Some(v) => v.to_string(),
                    None => "NULL".to_string(),
                })
                .collect();
            lines.push(formatted.join("|"));
        }
        return lines;
    }
    Vec::new()
}

/// Execute `statements` in lockstep on BOTH live `noble-sqlite.npkg` v3 and official `sqlite3`,
/// returning `(matched_count, divergence_count)` and asserting `PRAGMA integrity_check = ok`
/// plus full-table state parity when `verify_final_db` is true.
fn execute_lockstep_pair(
    env: &LiveOracleEnv,
    noble_db: &Path,
    sqlite_db: &Path,
    statements: &[String],
    wal_mode: bool,
    verify_final_db: bool,
) -> (u64, u64) {
    let stmt_refs: Vec<&str> = statements.iter().map(String::as_str).collect();
    let noble_out = env
        .runner
        .run_statements(
            noble_db,
            &stmt_refs,
            NpkgRunOptions {
                wal_mode,
                fsync: false,
            },
        )
        .expect("noble-sqlite.npkg v3 lockstep execution failed");
    assert!(!noble_out.spec_verified);
    assert_eq!(noble_out.statements.len(), statements.len());

    let sqlite_lines = run_sqlite3_lockstep_batch(env, sqlite_db, &stmt_refs);
    assert_eq!(sqlite_lines.len(), statements.len());

    let mut matched: u64 = 0;
    let mut divergences: u64 = 0;
    let mut first_divergence: Option<String> = None;

    for (idx, (noble_stmt, sq3_lines)) in noble_out
        .statements
        .iter()
        .zip(sqlite_lines.iter())
        .enumerate()
    {
        assert_ne!(
            noble_stmt.stmt_kind, 5,
            "execute_lockstep_pair forbids uncompared stmt_kind=5 SELECT_SCAN at stmt #{idx} (`{}`)",
            statements[idx]
        );
        let noble_lines = format_noble_stmt_as_sqlite3_lines(noble_stmt);
        if noble_lines != *sq3_lines {
            divergences += 1;
            if first_divergence.is_none() {
                first_divergence = Some(format!(
                    "ORACLE DIVERGENCE at stmt #{idx} (`{}`): noble={noble_lines:?} sqlite3={sq3_lines:?}",
                    statements[idx]
                ));
            }
        } else {
            matched += 1;
        }
    }

    if verify_final_db {
        let noble_ic = run_sqlite3_query(env, noble_db, "PRAGMA integrity_check;");
        assert_eq!(
            noble_ic, "ok",
            "official sqlite3 PRAGMA integrity_check failed on Noble .db"
        );
        let sq3_ic = run_sqlite3_query(env, sqlite_db, "PRAGMA integrity_check;");
        assert_eq!(sq3_ic, "ok");

        let noble_dump = run_sqlite3_query(env, noble_db, "SELECT id, val FROM items ORDER BY id;");
        let sq3_dump = run_sqlite3_query(env, sqlite_db, "SELECT id, val FROM items ORDER BY id;");
        if noble_dump != sq3_dump {
            divergences += 1;
            if first_divergence.is_none() {
                first_divergence = Some(
                    "FINAL DB STATE DIVERGENCE between noble-sqlite.npkg and sqlite3".to_string(),
                );
            }
        }
    }

    if let Some(msg) = first_divergence {
        panic!("{msg} (total divergences={divergences})");
    }

    (matched, divergences)
}

/// SQLite3 WAL cumulative little-endian checksum step (used strictly in Part D test harness
/// to synthesize realistic power-loss trailing uncommitted frames with valid checksums).
fn sqlite_wal_checksum_update(bytes: &[u8], mut s0: u32, mut s1: u32) -> (u32, u32) {
    assert_eq!(bytes.len() % 8, 0);
    for chunk in bytes.chunks_exact(8) {
        let w0 = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let w1 = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        s0 = s0.wrapping_add(w0).wrapping_add(s1);
        s1 = s1.wrapping_add(w1).wrapping_add(s0);
    }
    (s0, s1)
}

/// Append a valid-checksum uncommitted WAL frame (`db_size == 0`) with mutated page bytes onto
/// an existing valid SQLite3 WAL byte buffer to simulate a deterministic mid-transaction crash.
fn append_uncommitted_wal_frame(wal_bytes: &[u8], page_no: u32, mutated_page: &[u8]) -> Vec<u8> {
    assert!(wal_bytes.len() >= WAL_HEADER_BYTES);
    assert_eq!((wal_bytes.len() - WAL_HEADER_BYTES) % WAL_FRAME_BYTES, 0);
    assert_eq!(mutated_page.len(), WAL_PAGE_BYTES);

    let salt1 = u32::from_be_bytes([wal_bytes[16], wal_bytes[17], wal_bytes[18], wal_bytes[19]]);
    let salt2 = u32::from_be_bytes([wal_bytes[20], wal_bytes[21], wal_bytes[22], wal_bytes[23]]);

    // Recover running (s0, s1) from either the last existing frame or the WAL header.
    let (prev_s0, prev_s1) = if wal_bytes.len() == WAL_HEADER_BYTES {
        (
            u32::from_be_bytes([wal_bytes[24], wal_bytes[25], wal_bytes[26], wal_bytes[27]]),
            u32::from_be_bytes([wal_bytes[28], wal_bytes[29], wal_bytes[30], wal_bytes[31]]),
        )
    } else {
        let last_off = wal_bytes.len() - WAL_FRAME_BYTES;
        (
            u32::from_be_bytes([
                wal_bytes[last_off + 16],
                wal_bytes[last_off + 17],
                wal_bytes[last_off + 18],
                wal_bytes[last_off + 19],
            ]),
            u32::from_be_bytes([
                wal_bytes[last_off + 20],
                wal_bytes[last_off + 21],
                wal_bytes[last_off + 22],
                wal_bytes[last_off + 23],
            ]),
        )
    };

    let mut frame_hdr = [0u8; WAL_FRAME_HEADER_BYTES];
    frame_hdr[0..4].copy_from_slice(&page_no.to_be_bytes());
    frame_hdr[4..8].copy_from_slice(&0u32.to_be_bytes()); // db_size == 0 => UNCOMMITTED frame!
    frame_hdr[8..12].copy_from_slice(&salt1.to_be_bytes());
    frame_hdr[12..16].copy_from_slice(&salt2.to_be_bytes());

    let (s0, s1) = sqlite_wal_checksum_update(&frame_hdr[0..8], prev_s0, prev_s1);
    let (s0, s1) = sqlite_wal_checksum_update(mutated_page, s0, s1);
    frame_hdr[16..20].copy_from_slice(&s0.to_be_bytes());
    frame_hdr[20..24].copy_from_slice(&s1.to_be_bytes());

    let mut out = Vec::with_capacity(wal_bytes.len() + WAL_FRAME_BYTES);
    out.extend_from_slice(wal_bytes);
    out.extend_from_slice(&frame_hdr);
    out.extend_from_slice(mutated_page);
    out
}

// ============================================================================
// Part A — SQLLogicTest-Style Conformance Matrix (>= 200 deterministic queries)
// ============================================================================

fn run_part_a_sqllogictest() -> PartAMetrics {
    *PART_A_RESULT.get_or_init(|| {
        let env = oracle_env();
        let mut passed: u64 = 0;
        let mut total: u64 = 0;

        // --- A1: Empty table, all 15 aggregate subsets, single-row boundary transitions ---
        {
            let tmp = OracleTempDir::new("part_a1");
            let ndb = tmp.path().join("noble_a1.db");
            let sdb = tmp.path().join("sq3_a1.db");
            let stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                "CREATE TABLE IF NOT EXISTS items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                // All 15 non-empty subsets of {COUNT(*), SUM(val), MIN(val), MAX(val)} on empty table:
                "SELECT COUNT(*) FROM items".to_string(),
                "SELECT SUM(val) FROM items".to_string(),
                "SELECT MIN(val) FROM items".to_string(),
                "SELECT MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val) FROM items".to_string(),
                "SELECT COUNT(*), MIN(val) FROM items".to_string(),
                "SELECT COUNT(*), MAX(val) FROM items".to_string(),
                "SELECT SUM(val), MIN(val) FROM items".to_string(),
                "SELECT SUM(val), MAX(val) FROM items".to_string(),
                "SELECT MIN(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), MIN(val), MAX(val) FROM items".to_string(),
                "SELECT SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(id) FROM items".to_string(),
                "SELECT COUNT(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -100 AND 100".to_string(),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT val FROM items WHERE id = -1".to_string(),
                format!("SELECT val FROM items WHERE id = {I64_MIN_PLUS_1}"),
                format!("SELECT val FROM items WHERE id = {I64_MAX_VAL}"),
                "PRAGMA integrity_check".to_string(),
                // Single-row lifecycle across 0, -1, i64::MAX, i64::MIN + 1:
                "INSERT INTO items VALUES (0, 0)".to_string(),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT val FROM items WHERE id = 1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "UPDATE items SET val = -1 WHERE id = 0".to_string(),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                format!("UPDATE items SET val = {I64_MAX_VAL} WHERE id = 0"),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                format!("UPDATE items SET val = {I64_MIN_PLUS_1} WHERE id = 0"),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "DELETE FROM items WHERE id = 0".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            passed += m;
            total += u64::try_from(stmts.len()).expect("len");
        }

        // --- A2: Boundary 64-bit signed integers & all-negative values ---
        {
            let tmp = OracleTempDir::new("part_a2_bounds");
            let ndb = tmp.path().join("noble_a2.db");
            let sdb = tmp.path().join("sq3_a2.db");
            let stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                format!(
                    "INSERT INTO items VALUES ({I64_MIN_PLUS_1}, {I64_MIN_PLUS_1}), (-1000000000000, -1000000000000), (-1, -1), (0, 0), (1, 1), (1000000000000, 1000000000000), ({I64_MAX_VAL}, {I64_MAX_VAL})"
                ),
                format!("SELECT val FROM items WHERE id = {I64_MIN_PLUS_1}"),
                "SELECT val FROM items WHERE id = -1000000000000".to_string(),
                "SELECT val FROM items WHERE id = -1".to_string(),
                "SELECT val FROM items WHERE id = 0".to_string(),
                "SELECT val FROM items WHERE id = 1".to_string(),
                "SELECT val FROM items WHERE id = 1000000000000".to_string(),
                format!("SELECT val FROM items WHERE id = {I64_MAX_VAL}"),
                // Neighbor misses around every boundary key:
                format!("SELECT val FROM items WHERE id = {}", I64_MIN_PLUS_1 + 1),
                "SELECT val FROM items WHERE id = -1000000000001".to_string(),
                "SELECT val FROM items WHERE id = -2".to_string(),
                "SELECT val FROM items WHERE id = 2".to_string(),
                "SELECT val FROM items WHERE id = 1000000000001".to_string(),
                format!("SELECT val FROM items WHERE id = {}", I64_MAX_VAL - 1),
                // Exact signed aggregates across boundary values (avoid intermediate i64 SUM
                // overflow in sqlite3 when summing i64::MIN+1 + -10^12 in rowid order):
                "SELECT COUNT(*), MIN(val), MAX(val) FROM items".to_string(),
                format!(
                    "SELECT COUNT(*), MIN(val), MAX(val) FROM items WHERE val BETWEEN {I64_MIN_PLUS_1} AND {I64_MAX_VAL}"
                ),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -1000000000000 AND 1000000000000".to_string(),
                format!(
                    "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val = {I64_MAX_VAL}"
                ),
                format!(
                    "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val = {I64_MIN_PLUS_1}"
                ),
                "SELECT COUNT(*), MIN(val), MAX(val) FROM items WHERE val >= 1000000000000".to_string(),
                "SELECT COUNT(*), MIN(val), MAX(val) FROM items WHERE val <= -1000000000000".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > -1 AND val < 1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= -1 AND val <= 1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= 1 AND val >= -1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 1 AND -1".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            passed += m;
            total += u64::try_from(stmts.len()).expect("len");

            // Dedicated 2-row extreme pair: (i64::MIN + 1) + i64::MAX == 0 without intermediate overflow!
            let ndb_pair = tmp.path().join("noble_pair.db");
            let sdb_pair = tmp.path().join("sq3_pair.db");
            let pair_stmts = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                format!(
                    "INSERT INTO items VALUES ({I64_MIN_PLUS_1}, {I64_MIN_PLUS_1}), ({I64_MAX_VAL}, {I64_MAX_VAL})"
                ),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (mp, dp) = execute_lockstep_pair(env, &ndb_pair, &sdb_pair, &pair_stmts, true, true);
            assert_eq!(dp, 0);
            passed += mp;
            total += u64::try_from(pair_stmts.len()).expect("len");

            // All-negative table suite:
            let ndb_neg = tmp.path().join("noble_neg.db");
            let sdb_neg = tmp.path().join("sq3_neg.db");
            let neg_stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                "INSERT INTO items VALUES (-100, -9000), (-50, -500), (-20, -200), (-10, -100), (-5, -50), (-1, -1)".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -500 AND -50".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -50 AND -500".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > -500 AND val < -1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= -100 AND val <= -100".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= 0".to_string(),
                "SELECT val FROM items WHERE id = -100".to_string(),
                "SELECT val FROM items WHERE id = -1".to_string(),
                "UPDATE items SET val = -999999 WHERE id = -50".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "DELETE FROM items WHERE id = -1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (m2, d2) = execute_lockstep_pair(env, &ndb_neg, &sdb_neg, &neg_stmts, true, true);
            assert_eq!(d2, 0);
            passed += m2;
            total += u64::try_from(neg_stmts.len()).expect("len");
        }

        // --- A3: Multi-row INSERT, swapped (val, id), UPDATE/DELETE hit/miss + re-insert ---
        {
            let tmp = OracleTempDir::new("part_a3");
            let ndb = tmp.path().join("noble_a3.db");
            let sdb = tmp.path().join("sq3_a3.db");
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                // Explicit (id, val) multi-row insert:
                "INSERT INTO items(id, val) VALUES (1, 10), (2, 20), (3, 30), (4, 40), (5, 50)".to_string(),
                // Swapped (val, id) single & multi-row inserts:
                "INSERT INTO items(val, id) VALUES (-600, 6)".to_string(),
                "INSERT INTO items(val, id) VALUES (700, 7), (-800, 8), (900, 9), (0, 10)".to_string(),
                // Max 24-row single INSERT statement:
                (11..=34)
                    .map(|i| format!("({i}, {})", i * 100 - 2000))
                    .collect::<Vec<_>>()
                    .join(", "),
            ];
            // Prepend INSERT INTO items VALUES to the 24-row statement:
            stmts[4] = format!("INSERT INTO items VALUES {}", stmts[4]);
            stmts.extend([
                "SELECT val FROM items WHERE id = 6".to_string(),
                "SELECT val FROM items WHERE id = 7".to_string(),
                "SELECT val FROM items WHERE id = 8".to_string(),
                "SELECT val FROM items WHERE id = 10".to_string(),
                "SELECT val FROM items WHERE id = 11".to_string(),
                "SELECT val FROM items WHERE id = 34".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                // UPDATE hit and UPDATE miss:
                "UPDATE items SET val = 1111 WHERE id = 6".to_string(),
                "UPDATE items SET val = 9999 WHERE id = 99999".to_string(),
                "SELECT val FROM items WHERE id = 6".to_string(),
                "SELECT val FROM items WHERE id = 99999".to_string(),
                // DELETE hit, DELETE miss, and re-insert with new value:
                "DELETE FROM items WHERE id = 7".to_string(),
                "DELETE FROM items WHERE id = 7".to_string(),
                "DELETE FROM items WHERE id = -9999".to_string(),
                "SELECT val FROM items WHERE id = 7".to_string(),
                "INSERT INTO items(val, id) VALUES (-7777, 7)".to_string(),
                "SELECT val FROM items WHERE id = 7".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                // Delete multiple + re-insert in swapped order:
                "DELETE FROM items WHERE id = 1".to_string(),
                "DELETE FROM items WHERE id = 34".to_string(),
                "INSERT INTO items(id, val) VALUES (1, -11), (34, 3434)".to_string(),
                "SELECT val FROM items WHERE id = 1".to_string(),
                "SELECT val FROM items WHERE id = 34".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ]);
            let (m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            passed += m;
            total += u64::try_from(stmts.len()).expect("len");
        }

        // --- A4: Exhaustive range predicates + ORDER BY id|val ASC|DESC LIMIT n ---
        {
            let tmp = OracleTempDir::new("part_a4");
            let ndb = tmp.path().join("noble_a4.db");
            let sdb = tmp.path().join("sq3_a4.db");
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                "INSERT INTO items VALUES (1, -100), (2, -50), (3, -10), (4, 0), (5, 10), (6, 10), (7, 25), (8, 50), (9, 100), (10, 500)".to_string(),
                "INSERT INTO items VALUES (11, -500), (12, 1000), (13, -1), (14, 1), (15, 50)".to_string(),
            ];
            let range_queries = [
                // BETWEEN (inclusive, single-point, empty, inverted):
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -100 AND 100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 10 AND 10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 11 AND 24",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 100 AND -100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 500 AND 499",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -500 AND -500",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 1000 AND 1000",
                // >= AND <= and reversed <= AND >=:
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= -50 AND val <= 50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= 50 AND val >= -50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= 50 AND val <= -50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= -50 AND val >= 50",
                // > AND < and reversed < AND >:
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > -50 AND val < 50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val < 50 AND val > -50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > 0 AND val < 1",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > 10 AND val < 10",
                // Mixed strict/inclusive bounds:
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= -10 AND val < 50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > -10 AND val <= 50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= 50 AND val > -10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val < 50 AND val >= -10",
                // Duplicate tightening bounds:
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= -100 AND val >= 10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= 10 AND val >= -100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= 100 AND val <= 10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= 10 AND val <= 100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > -10 AND val >= 10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val < 100 AND val <= 50",
                // Single-sided bounds and equality:
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val = 10",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val = 50",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val = 42",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val >= 100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > 100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val <= -100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val < -100",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val > 1000",
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val < -500",
                // Subset projections with predicates (all 100% lockstep-compared):
                "SELECT COUNT(*) FROM items WHERE val >= 0",
                "SELECT SUM(val) FROM items WHERE val >= 0",
                "SELECT MIN(val) FROM items WHERE val >= 0",
                "SELECT MAX(val) FROM items WHERE val >= 0",
                "SELECT COUNT(*), SUM(val) FROM items WHERE val < 0",
                "SELECT MIN(val), MAX(val) FROM items WHERE val < 0",
                "SELECT COUNT(val), SUM(val), MAX(val) FROM items WHERE val BETWEEN -50 AND 100",
                "SELECT COUNT(id), MIN(val) FROM items WHERE val BETWEEN -50 AND 100",
                "SELECT COUNT(*), MAX(val) FROM items WHERE val >= -500 AND val <= -1",
                "SELECT SUM(val), MIN(val) FROM items WHERE val > 0 AND val <= 1000",
                "SELECT COUNT(*), SUM(val), MIN(val) FROM items WHERE val BETWEEN -10 AND 25",
                "SELECT COUNT(*), SUM(val), MAX(val) FROM items WHERE val BETWEEN -10 AND 25",
                "SELECT COUNT(*), MIN(val), MAX(val) FROM items WHERE val BETWEEN -10 AND 25",
                "SELECT SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -10 AND 25",
                "SELECT COUNT(*) FROM items WHERE val BETWEEN 1000 AND -500",
                "SELECT SUM(val) FROM items WHERE val BETWEEN 1000 AND -500",
                "SELECT MIN(val) FROM items WHERE val BETWEEN 1000 AND -500",
                "SELECT MAX(val) FROM items WHERE val BETWEEN 1000 AND -500",
                // Point lookups across every inserted id + boundary misses:
                "SELECT val FROM items WHERE id = -1",
                "SELECT val FROM items WHERE id = 0",
                "SELECT val FROM items WHERE id = 1",
                "SELECT val FROM items WHERE id = 2",
                "SELECT val FROM items WHERE id = 3",
                "SELECT val FROM items WHERE id = 4",
                "SELECT val FROM items WHERE id = 5",
                "SELECT val FROM items WHERE id = 6",
                "SELECT val FROM items WHERE id = 7",
                "SELECT val FROM items WHERE id = 8",
                "SELECT val FROM items WHERE id = 9",
                "SELECT val FROM items WHERE id = 10",
                "SELECT val FROM items WHERE id = 11",
                "SELECT val FROM items WHERE id = 12",
                "SELECT val FROM items WHERE id = 13",
                "SELECT val FROM items WHERE id = 14",
                "SELECT val FROM items WHERE id = 15",
                "SELECT val FROM items WHERE id = 16",
                "PRAGMA integrity_check",
            ];
            for q in range_queries {
                stmts.push(q.to_string());
            }
            let (m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            passed += m;
            total += u64::try_from(stmts.len()).expect("len");

            // Separate non-SLT assertion block: verify `ORDER BY id|val ASC|DESC LIMIT n`
            // (`stmt_kind == 5`, `VDBE_OP_SCAN_ROWS`) parses & executes cleanly in `.nssa`
            // AND persisted DBs produce identical ordered rows under `sqlite3` (intentionally NOT
            // counted in `sqllogictest_passed / sqllogictest_total` because the VFS trampoline
            // does not project `stmt_kind == 5` row tuples).
            let order_scan_stmts: &[&str] = &[
                "SELECT id, val FROM items ORDER BY id ASC LIMIT 5",
                "SELECT id, val FROM items ORDER BY id DESC LIMIT 5",
                "SELECT id, val FROM items ORDER BY val ASC LIMIT 5",
                "SELECT id, val FROM items ORDER BY val DESC LIMIT 5",
                "SELECT id, val FROM items ORDER BY id LIMIT 0",
                "SELECT * FROM items ORDER BY id ASC LIMIT 15",
                "SELECT id, val FROM items WHERE val BETWEEN -50 AND 100 ORDER BY id DESC LIMIT 4",
                "SELECT id, val FROM items WHERE val >= 0 ORDER BY val ASC LIMIT 6",
                "SELECT id, val FROM items WHERE val <= 0 ORDER BY val DESC LIMIT 6",
            ];
            let scan_out = env
                .runner
                .run_statements(
                    &ndb,
                    order_scan_stmts,
                    NpkgRunOptions {
                        wal_mode: false,
                        fsync: false,
                    },
                )
                .expect("ORDER BY ... LIMIT scan statements must execute cleanly in .nssa");
            assert_eq!(scan_out.statements.len(), order_scan_stmts.len());
            for s in &scan_out.statements {
                assert_eq!(s.stmt_kind, 5);
            }
            let order_checks = [
                "SELECT id, val FROM items ORDER BY id ASC LIMIT 5;",
                "SELECT id, val FROM items ORDER BY id DESC LIMIT 5;",
                "SELECT id, val FROM items ORDER BY val ASC, id ASC LIMIT 5;",
                "SELECT id, val FROM items ORDER BY val DESC, id DESC LIMIT 5;",
                "SELECT id, val FROM items ORDER BY id LIMIT 0;",
                "SELECT id, val FROM items WHERE val BETWEEN -50 AND 100 ORDER BY id DESC LIMIT 4;",
            ];
            for oq in order_checks {
                let n_rows = run_sqlite3_query(env, &ndb, oq);
                let s_rows = run_sqlite3_query(env, &sdb, oq);
                assert_eq!(n_rows, s_rows, "ORDER BY parity mismatch on `{oq}`");
            }
        }

        // --- A5: Transactions (BEGIN/COMMIT/ROLLBACK) & fail-closed error parity ---
        {
            let tmp = OracleTempDir::new("part_a5");
            let ndb = tmp.path().join("noble_a5.db");
            let sdb = tmp.path().join("sq3_a5.db");
            let stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                "BEGIN".to_string(),
                "INSERT INTO items VALUES (1, 100), (2, 200), (3, 300)".to_string(),
                "UPDATE items SET val = 250 WHERE id = 2".to_string(),
                "SELECT val FROM items WHERE id = 2".to_string(),
                "COMMIT".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "BEGIN TRANSACTION".to_string(),
                "INSERT INTO items VALUES (4, 400), (5, 500)".to_string(),
                "UPDATE items SET val = -999 WHERE id = 1".to_string(),
                "DELETE FROM items WHERE id = 3".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "ROLLBACK TRANSACTION".to_string(),
                "SELECT val FROM items WHERE id = 1".to_string(),
                "SELECT val FROM items WHERE id = 3".to_string(),
                "SELECT val FROM items WHERE id = 4".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "BEGIN".to_string(),
                "DELETE FROM items WHERE id = 1".to_string(),
                "INSERT INTO items VALUES (1, 1000)".to_string(),
                "COMMIT TRANSACTION".to_string(),
                "SELECT val FROM items WHERE id = 1".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            passed += m;
            total += u64::try_from(stmts.len()).expect("len");

            // Fail-closed error parity vs official sqlite3:
            let error_parity_cases: &[(&str, i64)] = &[
                // Duplicate PK single row:
                ("INSERT INTO items VALUES (1, 999)", -2),
                // Multi-row autocommit duplicate PK atomicity (row 9001 MUST roll back!):
                ("INSERT INTO items VALUES (9001, 42), (1, 999)", -2),
                // Duplicate CREATE TABLE without IF NOT EXISTS:
                ("CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)", -4),
                // ROLLBACK outside transaction:
                ("ROLLBACK", -206),
                // COMMIT outside transaction:
                ("COMMIT", -207),
            ];
            let before_ndb = fs::read(&ndb).expect("read noble db before error parity");
            for &(sql, expected_rc) in error_parity_cases {
                let n_err = env
                    .runner
                    .run_statements(&ndb, &[sql], NpkgRunOptions::default())
                    .expect_err("expected noble error");
                match n_err {
                    NpkgSqliteError::SqlEngineError {
                        nssa_rc,
                        message: _,
                    } => assert_eq!(nssa_rc, expected_rc, "unexpected rc for `{sql}`"),
                    other => panic!("expected SqlEngineError for `{sql}`, got {other}"),
                }
                let _sq3_err = run_sqlite3_expect_err(env, &sdb, sql);
                assert_eq!(
                    fs::read(&ndb).expect("read noble db after error"),
                    before_ndb,
                    "failed statement `{sql}` must leave .db unchanged"
                );
                passed += 1;
                total += 1;
            }
            // Nested BEGIN parity:
            let nested_err = env
                .runner
                .run_statements(&ndb, &["BEGIN", "BEGIN"], NpkgRunOptions::default())
                .expect_err("nested BEGIN must fail closed");
            match nested_err {
                NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                } => assert_eq!(nssa_rc, -205),
                other => panic!("expected -205 for nested BEGIN, got {other}"),
            }
            let _sq3_nested_err = run_sqlite3_expect_err(env, &sdb, "BEGIN; BEGIN;");
            passed += 1;
            total += 1;

            // Confirm row 9001 from failed multi-row INSERT is absent in BOTH DBs!
            let check_stmts = vec![
                "SELECT val FROM items WHERE id = 9001".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let (mc, dc) = execute_lockstep_pair(env, &ndb, &sdb, &check_stmts, false, true);
            assert_eq!(dc, 0);
            passed += mc;
            total += u64::try_from(check_stmts.len()).expect("len");
        }

        assert!(
            total >= MIN_SQLLOGICTEST_QUERIES,
            "Part A must verify >= {MIN_SQLLOGICTEST_QUERIES} deterministic queries (got {total})"
        );
        assert_eq!(passed, total);
        PartAMetrics { passed, total }
    })
}

// ============================================================================
// Part B — SQLancer-Style Randomized Differential Fuzzer (>= 10,000 SQL ops)
// ============================================================================

fn generate_sqlancer_seed_workload(seed: u64, min_ops: usize) -> Vec<String> {
    let mut rng = DetRng::new(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93).wrapping_add(17));
    let mut stmts: Vec<String> = Vec::with_capacity(min_ops + 32);
    let mut committed: BTreeMap<i64, i64> = BTreeMap::new();
    let mut current: BTreeMap<i64, i64> = BTreeMap::new();
    let mut in_tx = false;
    let mut tx_ops: usize = 0;

    stmts.push("CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string());

    // Keep values inside [-10^13, 10^13] so SUM(val) across <=300 rows never triggers
    // SQLite's REAL overflow promotion while still exercising negative, zero, small, and
    // full 64-bit-range signed integer encodings.
    const VAL_BOUND: i64 = 10_000_000_000_000;
    const KEY_BOUND: i64 = 50_000;

    let agg_projections = [
        "COUNT(*)",
        "SUM(val)",
        "MIN(val)",
        "MAX(val)",
        "COUNT(*), SUM(val)",
        "COUNT(*), MIN(val), MAX(val)",
        "SUM(val), MIN(val), MAX(val)",
        "COUNT(*), SUM(val), MIN(val), MAX(val)",
        "COUNT(val), SUM(val), MIN(val), MAX(val)",
    ];

    while stmts.len() + 2 < min_ops {
        let roll = rng.next_usize(100);

        if in_tx && (tx_ops >= 8 || roll < 12) {
            if rng.next_usize(2) == 0 {
                stmts.push("COMMIT".to_string());
                committed = current.clone();
            } else {
                stmts.push("ROLLBACK".to_string());
                current = committed.clone();
            }
            in_tx = false;
            tx_ops = 0;
            continue;
        }

        if !in_tx && roll < 8 {
            stmts.push(if rng.next_usize(2) == 0 {
                "BEGIN".to_string()
            } else {
                "BEGIN TRANSACTION".to_string()
            });
            committed = current.clone();
            in_tx = true;
            tx_ops = 0;
            continue;
        }

        if in_tx {
            tx_ops += 1;
        }

        // Bias toward INSERT when table is small; keep table <= 260 rows so DB stays small
        // and well below the 61-page atomic rollback snapshot ceiling.
        if (current.len() < 20 && roll < 65) || (current.len() < 240 && roll < 32) {
            let batch_n = 1 + rng.next_usize(4);
            let mut pairs: Vec<(i64, i64)> = Vec::with_capacity(batch_n);
            for _ in 0..batch_n {
                for _attempt in 0..16 {
                    let k = if rng.next_usize(5) == 0 {
                        rng.next_i64_range(-KEY_BOUND, KEY_BOUND)
                    } else {
                        rng.next_i64_range(-200, 200)
                    };
                    if let Entry::Vacant(slot) = current.entry(k) {
                        let v = match rng.next_usize(6) {
                            0 => 0,
                            1 => rng.next_i64_range(-100, 100),
                            2 => rng.next_i64_range(-VAL_BOUND, -1),
                            3 => rng.next_i64_range(1, VAL_BOUND),
                            _ => rng.next_i64_range(-10_000, 10_000),
                        };
                        slot.insert(v);
                        pairs.push((k, v));
                        break;
                    }
                }
            }
            if !pairs.is_empty() {
                let form = rng.next_usize(3);
                let sql = match form {
                    0 => {
                        let vals: Vec<String> =
                            pairs.iter().map(|(k, v)| format!("({k}, {v})")).collect();
                        format!("INSERT INTO items VALUES {}", vals.join(", "))
                    }
                    1 => {
                        let vals: Vec<String> =
                            pairs.iter().map(|(k, v)| format!("({k}, {v})")).collect();
                        format!("INSERT INTO items(id, val) VALUES {}", vals.join(", "))
                    }
                    _ => {
                        let vals: Vec<String> =
                            pairs.iter().map(|(k, v)| format!("({v}, {k})")).collect();
                        format!("INSERT INTO items(val, id) VALUES {}", vals.join(", "))
                    }
                };
                stmts.push(sql);
            }
        } else if roll < 50 {
            // UPDATE hit or miss:
            let target_id = if !current.is_empty() && rng.next_usize(4) != 0 {
                let keys: Vec<i64> = current.keys().copied().collect();
                keys[rng.next_usize(keys.len())]
            } else {
                rng.next_i64_range(-KEY_BOUND, KEY_BOUND)
            };
            let new_val = if rng.next_usize(3) == 0 {
                rng.next_i64_range(-VAL_BOUND, VAL_BOUND)
            } else {
                rng.next_i64_range(-5_000, 5_000)
            };
            if let Some(slot) = current.get_mut(&target_id) {
                *slot = new_val;
            }
            stmts.push(format!("UPDATE items SET val = {new_val} WHERE id = {target_id}"));
        } else if roll < 64 {
            // DELETE hit or miss:
            let target_id = if !current.is_empty() && rng.next_usize(4) != 0 {
                let keys: Vec<i64> = current.keys().copied().collect();
                keys[rng.next_usize(keys.len())]
            } else {
                rng.next_i64_range(-KEY_BOUND, KEY_BOUND)
            };
            current.remove(&target_id);
            stmts.push(format!("DELETE FROM items WHERE id = {target_id}"));
        } else if roll < 80 {
            // Point SELECT hit or miss:
            let target_id = if !current.is_empty() && rng.next_usize(3) != 0 {
                let keys: Vec<i64> = current.keys().copied().collect();
                keys[rng.next_usize(keys.len())]
            } else {
                rng.next_i64_range(-250, 250)
            };
            stmts.push(format!("SELECT val FROM items WHERE id = {target_id}"));
        } else if roll < 97 {
            // Range aggregate SELECT:
            let proj = agg_projections[rng.next_usize(agg_projections.len())];
            let pred_kind = rng.next_usize(9);
            let a = rng.next_i64_range(-10_000, 10_000);
            let b = rng.next_i64_range(-10_000, 10_000);
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            let sql = match pred_kind {
                0 => format!("SELECT {proj} FROM items"),
                1 => format!("SELECT {proj} FROM items WHERE val BETWEEN {lo} AND {hi}"),
                2 => format!("SELECT {proj} FROM items WHERE val BETWEEN {hi} AND {lo}"),
                3 => format!("SELECT {proj} FROM items WHERE val >= {lo} AND val <= {hi}"),
                4 => format!("SELECT {proj} FROM items WHERE val <= {hi} AND val >= {lo}"),
                5 => format!("SELECT {proj} FROM items WHERE val > {lo} AND val < {hi}"),
                6 => format!("SELECT {proj} FROM items WHERE val >= {lo}"),
                7 => format!("SELECT {proj} FROM items WHERE val <= {hi}"),
                _ => {
                    let eq_v = if !current.is_empty() && rng.next_usize(2) == 0 {
                        let vals: Vec<i64> = current.values().copied().collect();
                        vals[rng.next_usize(vals.len())]
                    } else {
                        a
                    };
                    format!("SELECT {proj} FROM items WHERE val = {eq_v}")
                }
            };
            stmts.push(sql);
        } else {
            stmts.push("PRAGMA integrity_check".to_string());
        }
    }

    if in_tx {
        stmts.push("COMMIT".to_string());
    }
    stmts.push("SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string());
    stmts.push("PRAGMA integrity_check".to_string());
    stmts
}

fn run_part_b_sqlancer() -> PartBMetrics {
    *PART_B_RESULT.get_or_init(|| {
        let env = oracle_env();
        let seeds: u64 = 25;
        let min_ops_per_seed: usize = 420;
        let mut total_ops: u64 = 0;
        let mut total_divergences: u64 = 0;

        for seed in 1..=seeds {
            let tmp = OracleTempDir::new(&format!("part_b_s{seed}"));
            let ndb = tmp.path().join("noble.db");
            let sdb = tmp.path().join("sq3.db");
            let stmts = generate_sqlancer_seed_workload(seed, min_ops_per_seed);
            assert!(stmts.len() >= min_ops_per_seed);

            let (matched, div) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            total_ops += matched;
            total_divergences += div;
        }

        assert!(seeds >= MIN_SQLANCER_SEEDS);
        assert!(total_ops >= MIN_SQLANCER_OPS);
        assert_eq!(total_divergences, 0);
        PartBMetrics {
            ops_verified: total_ops,
            seeds,
            divergences: total_divergences,
        }
    })
}

// ============================================================================
// Part C — True Bidirectional `.db` Interoperability (sqlite3 <-> noble-sqlite)
// ============================================================================

fn build_sqlite3_multipage_db(
    env: &LiveOracleEnv,
    db_path: &Path,
    row_count: usize,
    delete_every: usize,
    seed: u64,
    include_large_st6_rows: bool,
) -> BTreeMap<i64, i64> {
    let mut rng = DetRng::new(seed);
    let mut keys: Vec<i64> = (1..=i64::try_from(row_count).expect("row_count")).collect();
    // Deterministic Fisher-Yates shuffle to force out-of-order B-tree splits in sqlite3.
    for i in (1..keys.len()).rev() {
        let j = rng.next_usize(i + 1);
        keys.swap(i, j);
    }

    let mut expected: BTreeMap<i64, i64> = BTreeMap::new();
    let mut script = String::with_capacity(row_count * 40 + 256);
    script.push_str("PRAGMA page_size = 4096;\n");
    script.push_str("CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER);\n");
    script.push_str("BEGIN;\n");

    for (idx, &k) in keys.iter().enumerate() {
        let v = if include_large_st6_rows && idx % 4 == 0 {
            // |val| >= 2^47 forces SQLite3 serial type 6 (8-byte signed big-endian integer)
            // so we can ALSO verify in-place UPDATE inside noble-sqlite.npkg on sqlite3 rows!
            let mag = (1_i64 << 49) + (k * 997);
            if idx % 8 == 0 {
                -mag
            } else {
                mag
            }
        } else {
            // Mix compact serial types 8 (0), 9 (1), 1 (i8), 2 (i16), 3 (i24), 4 (i32):
            match idx % 6 {
                0 => 0,
                1 => 1,
                2 => -42,
                3 => 12_345,
                4 => -1_000_000,
                _ => k * 37 - 500,
            }
        };
        expected.insert(k, v);
        script.push_str(&format!("INSERT INTO items VALUES ({k}, {v});\n"));
    }

    if delete_every > 0 {
        for (idx, &k) in keys.iter().enumerate() {
            if idx % delete_every == 0 {
                expected.remove(&k);
                script.push_str(&format!("DELETE FROM items WHERE id = {k};\n"));
            }
        }
    }
    script.push_str("COMMIT;\n");
    let _ = run_sqlite3_script_file(env, db_path, &script);
    assert_eq!(run_sqlite3_query(env, db_path, "PRAGMA integrity_check;"), "ok");

    // Verify official sqlite3 genuinely promoted Page 2 to an interior `0x05` B-tree page!
    let raw = fs::read(db_path).expect("read sqlite3-generated .db");
    assert!(
        raw.len() >= 12_288,
        "expected multi-page sqlite3 .db (>= 3 pages), got {} B",
        raw.len()
    );
    assert_eq!(
        raw[4096], 0x05,
        "expected Page 2 to be SQLite3 interior table page 0x05 (got 0x{:02x})",
        raw[4096]
    );
    expected
}

fn run_part_c_bidirectional_interop() -> PartCMetrics {
    *PART_C_RESULT.get_or_init(|| {
        let env = oracle_env();
        let mut sqlite3_to_noble: u64 = 0;
        let mut noble_to_sqlite3: u64 = 0;

        // ------------------------------------------------------------------
        // Direction 1: Official `sqlite3` 3.53.3 -> `noble-sqlite.npkg` v3
        //              -> mutate in `.nssa` -> back to `sqlite3` 3.53.3!
        // ------------------------------------------------------------------
        let dir1_configs: &[(usize, usize, u64, bool, bool)] = &[
            (500, 0, 101, true, false),
            (1_000, 5, 202, true, true),
            (1_500, 7, 303, true, true),
            (2_000, 10, 404, true, false),
        ];

        for &(rows, del_every, seed, with_st6, wal_mode) in dir1_configs {
            let tmp = OracleTempDir::new(&format!("part_c_d1_{rows}"));
            let db_path = tmp.path().join("from_sqlite3.db");
            let mut model =
                build_sqlite3_multipage_db(env, &db_path, rows, del_every, seed, with_st6);

            // Pick a guaranteed serial-type-6 row (`|val| >= 2^47`) and a compact serial-type row
            // (`val == 0` or `val == 1`) from the sqlite3-created `.db`.
            let st6_id = *model
                .iter()
                .find(|(_, &v)| v.unsigned_abs() >= (1u64 << 47))
                .expect("at least one 64-bit st6 row")
                .0;
            let compact_id = *model
                .iter()
                .find(|(_, &v)| v == 0 || v == 1)
                .expect("at least one compact serial-type row")
                .0;
            let del_id = *model
                .keys()
                .find(|&&k| k != st6_id && k != compact_id)
                .expect("row to delete");

            let sq3_agg_before = run_sqlite3_query(
                env,
                &db_path,
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
            );
            let sq3_range_before = run_sqlite3_query(
                env,
                &db_path,
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -1000000 AND 1000000;",
            );

            // 1. Load raw sqlite3 `.db` directly into `noble-sqlite.npkg` v3, run PRAGMA integrity_check,
            //    point lookups, and range aggregates -> assert 100% parity with sqlite3!
            let probe_stmts = [
                "PRAGMA integrity_check".to_string(),
                format!("SELECT val FROM items WHERE id = {st6_id}"),
                format!("SELECT val FROM items WHERE id = {compact_id}"),
                format!("SELECT val FROM items WHERE id = {del_id}"),
                "SELECT val FROM items WHERE id = 999999".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN -1000000 AND 1000000".to_string(),
            ];
            let probe_refs: Vec<&str> = probe_stmts.iter().map(String::as_str).collect();
            let probe_out = env
                .runner
                .run_statements(
                    &db_path,
                    &probe_refs,
                    NpkgRunOptions {
                        wal_mode: false,
                        fsync: false,
                    },
                )
                .expect("noble-sqlite.npkg v3 must validate & query multi-page sqlite3 .db");

            assert_eq!(
                probe_out.statements[0].integrity_status.as_deref(),
                Some("ok")
            );
            assert_eq!(
                probe_out.statements[1].rows,
                vec![vec![Some(model[&st6_id])]]
            );
            assert_eq!(
                probe_out.statements[2].rows,
                vec![vec![Some(model[&compact_id])]]
            );
            assert_eq!(
                probe_out.statements[3].rows,
                vec![vec![Some(model[&del_id])]]
            );
            assert!(probe_out.statements[4].rows.is_empty());
            assert_eq!(
                format_noble_stmt_as_sqlite3_lines(&probe_out.statements[5]),
                vec![sq3_agg_before]
            );
            assert_eq!(
                format_noble_stmt_as_sqlite3_lines(&probe_out.statements[6]),
                vec![sq3_range_before]
            );

            // Honest fail-closed verification: in-place UPDATE on a compact serial-type row
            // created by sqlite3 MUST fail closed with -17 rather than corrupting cell layout!
            let compact_upd_err = env
                .runner
                .run_statements(
                    &db_path,
                    &[&format!("UPDATE items SET val = 77777 WHERE id = {compact_id}")],
                    NpkgRunOptions::default(),
                )
                .expect_err("compact serial-type in-place update must fail closed with -17");
            match compact_upd_err {
                NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                } => assert_eq!(nssa_rc, -17),
                other => panic!("expected -17 on compact update, got {other}"),
            }

            // 2. Perform real INSERT, in-place UPDATE (both on sqlite3 st6 row AND newly inserted
            //    row), DELETE, and BEGIN/ROLLBACK inside `noble-sqlite.npkg` v3, write `.db` back!
            let new_id1 = 100_001_i64;
            let new_id2 = -42_i64;
            let mut_stmts = [
                "BEGIN".to_string(),
                format!("INSERT INTO items VALUES ({new_id1}, 555555), ({new_id2}, -888888)"),
                format!("UPDATE items SET val = -123456789012345 WHERE id = {st6_id}"),
                format!("UPDATE items SET val = 777777 WHERE id = {new_id1}"),
                format!("DELETE FROM items WHERE id = {del_id}"),
                "COMMIT".to_string(),
                "BEGIN".to_string(),
                "INSERT INTO items VALUES (888888, 12345)".to_string(),
                "ROLLBACK".to_string(),
                "PRAGMA integrity_check".to_string(),
            ];
            let mut_refs: Vec<&str> = mut_stmts.iter().map(String::as_str).collect();
            let mut_out = env
                .runner
                .run_statements(
                    &db_path,
                    &mut_refs,
                    NpkgRunOptions {
                        wal_mode,
                        fsync: false,
                    },
                )
                .expect("noble-sqlite.npkg v3 mutations on sqlite3-created .db must succeed");
            assert_eq!(
                mut_out.statements[9].integrity_status.as_deref(),
                Some("ok")
            );

            model.insert(new_id1, 777_777);
            model.insert(new_id2, -888_888);
            model.insert(st6_id, -123_456_789_012_345);
            model.remove(&del_id);

            // 3. Official `sqlite3` 3.53.3 re-opens the `.nssa`-mutated `.db` and verifies
            //    `PRAGMA integrity_check = ok` AND 100% exact row-by-row parity!
            assert_eq!(
                run_sqlite3_query(env, &db_path, "PRAGMA integrity_check;"),
                "ok"
            );
            let expected_dump: String = model
                .iter()
                .map(|(k, v)| format!("{k}|{v}"))
                .collect::<Vec<_>>()
                .join("\n");
            let actual_dump =
                run_sqlite3_query(env, &db_path, "SELECT id, val FROM items ORDER BY id;");
            assert_eq!(
                actual_dump, expected_dump,
                "Direction 1 ({rows} rows) post-mutation sqlite3 row parity mismatch"
            );
            sqlite3_to_noble += 1;
        }

        // ------------------------------------------------------------------
        // Direction 2: `noble-sqlite.npkg` v3 -> official `sqlite3` 3.53.3
        //              (multi-page splits, freelist root-collapse, WAL rotation)
        // ------------------------------------------------------------------

        // Case D2-1: Multi-page B-tree splits (650 rows -> interior 0x05 + multiple 0x0D leaves)
        {
            let tmp = OracleTempDir::new("part_c_d2_splits");
            let db_path = tmp.path().join("noble_splits.db");
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
            ];
            let mut expected: BTreeMap<i64, i64> = BTreeMap::new();
            let mut batch: Vec<String> = Vec::new();
            for i in 1_i64..=650 {
                let id = if i % 2 == 0 { i * 3 } else { -i * 3 };
                let val = id * 17 + 42;
                expected.insert(id, val);
                batch.push(format!("({id}, {val})"));
                if batch.len() == 20 {
                    stmts.push(format!("INSERT INTO items VALUES {}", batch.join(", ")));
                    batch.clear();
                }
            }
            if !batch.is_empty() {
                stmts.push(format!("INSERT INTO items VALUES {}", batch.join(", ")));
            }
            stmts.push("PRAGMA integrity_check".to_string());
            let refs: Vec<&str> = stmts.iter().map(String::as_str).collect();
            let out = env
                .runner
                .run_statements(
                    &db_path,
                    &refs,
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: false,
                    },
                )
                .expect("D2-1 multi-page split build");
            assert!(out.db_pages >= 4, "expected >= 4 pages, got {}", out.db_pages);
            assert_eq!(
                out.statements.last().and_then(|s| s.integrity_status.as_deref()),
                Some("ok")
            );
            let raw = fs::read(&db_path).expect("read D2-1 db");
            assert_eq!(raw[4096], 0x05, "expected Page 2 interior 0x05 after splits");

            assert_eq!(run_sqlite3_query(env, &db_path, "PRAGMA integrity_check;"), "ok");
            let expected_dump: String = expected
                .iter()
                .map(|(k, v)| format!("{k}|{v}"))
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(
                run_sqlite3_query(env, &db_path, "SELECT id, val FROM items ORDER BY id;"),
                expected_dump
            );
            noble_to_sqlite3 += 1;
        }

        // Case D2-2: Freelist unlinking & root-collapse (split to 0x05, delete down to 15 rows!)
        {
            let tmp = OracleTempDir::new("part_c_d2_freelist");
            let db_path = tmp.path().join("noble_freelist.db");
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
            ];
            let mut expected: BTreeMap<i64, i64> = BTreeMap::new();
            let mut batch: Vec<String> = Vec::new();
            for i in 1_i64..=520 {
                let val = i * 100 - 25_000;
                expected.insert(i, val);
                batch.push(format!("({i}, {val})"));
                if batch.len() == 20 {
                    stmts.push(format!("INSERT INTO items VALUES {}", batch.join(", ")));
                    batch.clear();
                }
            }
            let refs: Vec<&str> = stmts.iter().map(String::as_str).collect();
            let out_build = env
                .runner
                .run_statements(&db_path, &refs, NpkgRunOptions::default())
                .expect("D2-2 populate");
            assert!(out_build.db_pages >= 4);
            assert_eq!(fs::read(&db_path).expect("read")[4096], 0x05);

            // Delete 505 of 520 rows, emptying child leaves onto SQLite3 freelist & collapsing root!
            let mut del_stmts: Vec<String> = Vec::new();
            for i in 1_i64..=505 {
                expected.remove(&i);
                del_stmts.push(format!("DELETE FROM items WHERE id = {i}"));
            }
            del_stmts.push("PRAGMA integrity_check".to_string());
            let del_refs: Vec<&str> = del_stmts.iter().map(String::as_str).collect();
            let out_del = env
                .runner
                .run_statements(&db_path, &del_refs, NpkgRunOptions::default())
                .expect("D2-2 delete to freelist + root collapse");
            assert_eq!(
                out_del
                    .statements
                    .last()
                    .and_then(|s| s.integrity_status.as_deref()),
                Some("ok")
            );
            let raw = fs::read(&db_path).expect("read collapsed db");
            let freelist_trunk = u32::from_be_bytes([raw[32], raw[33], raw[34], raw[35]]);
            let freelist_count = u32::from_be_bytes([raw[36], raw[37], raw[38], raw[39]]);
            assert!(
                freelist_trunk >= 3 && freelist_count >= 2,
                "expected non-empty SQLite3 freelist after leaf collapse (trunk={freelist_trunk}, count={freelist_count})"
            );
            assert_eq!(
                raw[4096], 0x0D,
                "expected Page 2 to collapse back to 0x0D leaf after deleting 505/520 rows"
            );

            assert_eq!(run_sqlite3_query(env, &db_path, "PRAGMA integrity_check;"), "ok");
            let expected_dump: String = expected
                .iter()
                .map(|(k, v)| format!("{k}|{v}"))
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(
                run_sqlite3_query(env, &db_path, "SELECT id, val FROM items ORDER BY id;"),
                expected_dump
            );
            noble_to_sqlite3 += 1;
        }

        // Case D2-3: WAL checkpoint + WAL rotation across >63 frames + reopen ROOT_RECOVER_WAL
        {
            let tmp = OracleTempDir::new("part_c_d2_wal_rot");
            let db_path = tmp.path().join("noble_wal_rot.db");
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
            ];
            let mut expected: BTreeMap<i64, i64> = BTreeMap::new();
            // 45 separate autocommit mutations (>= 90 dirty page writes -> forces WAL rotation past 63 frames!)
            for i in 1_i64..=45 {
                let val = i * 1_000 - 20_000;
                expected.insert(i, val);
                stmts.push(format!("INSERT INTO items VALUES ({i}, {val})"));
            }
            stmts.push("PRAGMA integrity_check".to_string());
            let refs: Vec<&str> = stmts.iter().map(String::as_str).collect();
            let out1 = env
                .runner
                .run_statements(
                    &db_path,
                    &refs,
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: true,
                    },
                )
                .expect("D2-3 WAL rotation run 1");
            assert!(wal_path_for(&db_path).exists());
            assert!(out1.wal_file_bytes > WAL_HEADER_BYTES);

            // Second invocation exercises ROOT_RECOVER_WAL on the persisted WAL + additional commit:
            expected.insert(46, 46_000);
            expected.insert(1, -999_999);
            let out2 = env
                .runner
                .run_statements(
                    &db_path,
                    &[
                        "INSERT INTO items VALUES (46, 46000)",
                        "UPDATE items SET val = -999999 WHERE id = 1",
                        "PRAGMA integrity_check",
                    ],
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: true,
                    },
                )
                .expect("D2-3 WAL recovery run 2");
            // 1 ROOT_RECOVER_WAL + 3 ROOT_EXEC_SQL == 4 calls
            assert_eq!(out2.total_vdbe_root_calls, 4);
            assert_eq!(out2.statements[2].integrity_status.as_deref(), Some("ok"));

            assert_eq!(run_sqlite3_query(env, &db_path, "PRAGMA integrity_check;"), "ok");
            let expected_dump: String = expected
                .iter()
                .map(|(k, v)| format!("{k}|{v}"))
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(
                run_sqlite3_query(env, &db_path, "SELECT id, val FROM items ORDER BY id;"),
                expected_dump
            );
            noble_to_sqlite3 += 1;
        }

        // Case D2-4: Shuffled multi-page mixed negative/positive 64-bit rows with TX rollbacks
        {
            let tmp = OracleTempDir::new("part_c_d2_mixed");
            let ndb = tmp.path().join("noble_mixed.db");
            let sdb = tmp.path().join("sq3_mixed.db");
            let mut rng = DetRng::new(0xC0DE_4242);
            let mut stmts: Vec<String> = vec![
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
            ];
            let mut keys: Vec<i64> = (-220..=220).collect();
            for i in (1..keys.len()).rev() {
                let j = rng.next_usize(i + 1);
                keys.swap(i, j);
            }
            for chunk in keys.chunks(20) {
                let vals: Vec<String> = chunk
                    .iter()
                    .map(|&k| {
                        let v = if k == -220 {
                            I64_MIN_PLUS_1
                        } else if k == 220 {
                            I64_MAX_VAL
                        } else {
                            k * 1_000_003
                        };
                        format!("({k}, {v})")
                    })
                    .collect();
                stmts.push(format!("INSERT INTO items VALUES {}", vals.join(", ")));
            }
            stmts.extend([
                "BEGIN".to_string(),
                "UPDATE items SET val = 0 WHERE id = 0".to_string(),
                "DELETE FROM items WHERE id = 100".to_string(),
                "ROLLBACK".to_string(),
                "BEGIN".to_string(),
                "UPDATE items SET val = -777777 WHERE id = 10".to_string(),
                "DELETE FROM items WHERE id = -10".to_string(),
                "COMMIT".to_string(),
                "PRAGMA integrity_check".to_string(),
            ]);
            let (_m, d) = execute_lockstep_pair(env, &ndb, &sdb, &stmts, true, true);
            assert_eq!(d, 0);
            assert_eq!(fs::read(&ndb).expect("read D2-4")[4096], 0x05);
            noble_to_sqlite3 += 1;
        }

        assert!(sqlite3_to_noble >= 4);
        assert!(noble_to_sqlite3 >= 4);
        PartCMetrics {
            sqlite3_to_noble,
            noble_to_sqlite3,
        }
    })
}

// ============================================================================
// Part D — Deterministic Power-Loss & Bit-Flip Crash DST (>= 100 seeds)
// ============================================================================

fn run_part_d_crash_dst() -> PartDMetrics {
    *PART_D_RESULT.get_or_init(|| {
        let env = oracle_env();
        let seeds: u64 = 100;
        let mut silent_corruptions: u64 = 0;
        let mut first_failure: Option<String> = None;

        for seed in 1..=seeds {
            let mut rng = DetRng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(7));
            let tmp = OracleTempDir::new(&format!("part_d_s{seed}"));
            let live_db = tmp.path().join("live.db");
            let live_wal = wal_path_for(&live_db);

            // Step 1: Establish committed baseline S0 on disk.
            let base_id = i64::try_from(seed).expect("seed") * 10;
            let v0 = rng.next_i64_range(-10_000, 10_000);
            let v1 = rng.next_i64_range(-10_000, 10_000);
            let s0_stmts = [
                "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)".to_string(),
                format!(
                    "INSERT INTO items VALUES ({}, {v0}), ({}, {v1})",
                    base_id,
                    base_id + 1
                ),
            ];
            let s0_refs: Vec<&str> = s0_stmts.iter().map(String::as_str).collect();
            let _ = env
                .runner
                .run_statements(
                    &live_db,
                    &s0_refs,
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: false,
                    },
                )
                .expect("Part D S0 commit");
            let db_s0_bytes = fs::read(&live_db).expect("snapshot db S0");

            // Step 2: Commit transaction S1 into WAL while keeping db_s0_bytes as pre-WAL DB image.
            let v2 = rng.next_i64_range(-10_000, 10_000);
            let v3 = rng.next_i64_range(-10_000, 10_000);
            let s1_stmts = [
                "BEGIN".to_string(),
                format!("INSERT INTO items VALUES ({}, {v2})", base_id + 2),
                format!("UPDATE items SET val = {v3} WHERE id = {}", base_id),
                "COMMIT".to_string(),
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items".to_string(),
            ];
            let s1_refs: Vec<&str> = s1_stmts.iter().map(String::as_str).collect();
            let s1_out = env
                .runner
                .run_statements(
                    &live_db,
                    &s1_refs,
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: false,
                    },
                )
                .expect("Part D S1 commit");
            let expected_s1_lines = format_noble_stmt_as_sqlite3_lines(&s1_out.statements[4]);
            let wal_s1_bytes = fs::read(&live_wal).expect("snapshot wal S1");
            assert!(wal_s1_bytes.len() >= WAL_HEADER_BYTES + WAL_FRAME_BYTES);

            // Step 3A: Power-loss mid-transaction crash — append 1..=2 valid-checksum UNCOMMITTED
            // WAL frames (`db_size == 0`) with dirty Page 2 bytes onto `wal_s1_bytes`!
            let mut dirty_page = db_s0_bytes[4096..8192].to_vec();
            let poison_off = 128 + rng.next_usize(3800);
            dirty_page[poison_off] ^= 0xA5;
            let mut wal_crashed = append_uncommitted_wal_frame(&wal_s1_bytes, 2, &dirty_page);
            if seed % 2 == 0 {
                dirty_page[(poison_off + 17) % 4096] ^= 0x5A;
                wal_crashed = append_uncommitted_wal_frame(&wal_crashed, 2, &dirty_page);
            }

            let crash_db = tmp.path().join("crash_recover.db");
            let crash_wal = wal_path_for(&crash_db);
            fs::write(&crash_db, &db_s0_bytes).expect("write pre-WAL db S0");
            fs::write(&crash_wal, &wal_crashed).expect("write crashed wal with uncommitted tail");

            let rec_out = env
                .runner
                .run_statements(
                    &crash_db,
                    &[
                        "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items",
                        "PRAGMA integrity_check",
                    ],
                    NpkgRunOptions {
                        wal_mode: true,
                        fsync: false,
                    },
                )
                .expect("clean power-loss crash with uncommitted trailing frames must recover S1");
            let rec_lines = format_noble_stmt_as_sqlite3_lines(&rec_out.statements[0]);
            if rec_lines != expected_s1_lines
                || rec_out.statements[1].integrity_status.as_deref() != Some("ok")
            {
                silent_corruptions += 1;
                if first_failure.is_none() {
                    first_failure = Some(format!(
                        "Part D seed {seed}: Noble crash recovery diverged: got {rec_lines:?} expected {expected_s1_lines:?}"
                    ));
                }
            }
            // Official `sqlite3` 3.53.3 MUST verify `PRAGMA integrity_check = ok` + exact S1 state!
            let sq3_ic = run_sqlite3_query(env, &crash_db, "PRAGMA integrity_check;");
            let sq3_agg = run_sqlite3_query(
                env,
                &crash_db,
                "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
            );
            if sq3_ic != "ok" || vec![sq3_agg.clone()] != expected_s1_lines {
                silent_corruptions += 1;
                if first_failure.is_none() {
                    first_failure = Some(format!(
                        "Part D seed {seed}: sqlite3 post-recovery check failed: ic={sq3_ic} agg={sq3_agg} expected={expected_s1_lines:?}"
                    ));
                }
            }

            // Also verify official `sqlite3` 3.53.3 itself recovers raw `(db_s0_v2, wal_crashed)`
            // directly when SQLite WAL format header version bytes [18..20] are set to [2, 2]!
            if seed % 5 == 0 {
                let sq3_raw_db = tmp.path().join("sq3_raw_crash.db");
                let sq3_raw_wal = wal_path_for(&sq3_raw_db);
                let mut db_v2 = db_s0_bytes.clone();
                db_v2[18] = 2;
                db_v2[19] = 2;
                fs::write(&sq3_raw_db, &db_v2).expect("write raw crash db v2");
                fs::write(&sq3_raw_wal, &wal_crashed).expect("write raw crash wal");
                let raw_ic = run_sqlite3_query(env, &sq3_raw_db, "PRAGMA integrity_check;");
                let raw_agg = run_sqlite3_query(
                    env,
                    &sq3_raw_db,
                    "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;",
                );
                if raw_ic != "ok" || vec![raw_agg.clone()] != expected_s1_lines {
                    silent_corruptions += 1;
                    if first_failure.is_none() {
                        first_failure = Some(format!(
                            "Part D seed {seed}: sqlite3 raw WAL recovery failed: ic={raw_ic} agg={raw_agg} expected={expected_s1_lines:?}"
                        ));
                    }
                }
            }

            // Step 3B: Torn WAL frame (mid-frame truncation) -> MUST fail closed (< 0)!
            let torn_db = tmp.path().join("torn.db");
            let torn_wal = wal_path_for(&torn_db);
            let cut = 1 + rng.next_usize(WAL_FRAME_BYTES - 1);
            let torn_len = wal_crashed.len() - cut;
            fs::write(&torn_db, &db_s0_bytes).expect("write torn db");
            fs::write(&torn_wal, &wal_crashed[..torn_len]).expect("write torn wal");
            let torn_res = env.runner.run_statements(
                &torn_db,
                &["PRAGMA integrity_check"],
                NpkgRunOptions {
                    wal_mode: true,
                    fsync: false,
                },
            );
            match torn_res {
                Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                }) if (-25..=-20).contains(&nssa_rc) => {}
                other => {
                    silent_corruptions += 1;
                    if first_failure.is_none() {
                        first_failure = Some(format!(
                            "Part D seed {seed}: torn WAL frame was not rejected: {other:?}"
                        ));
                    }
                }
            }

            // Step 3C: Deterministic 1-bit flip in WAL (header, frame header/salt/checksum, or payload)
            // -> MUST fail closed (`-25..=-20`)!
            let flip_db = tmp.path().join("wal_flip.db");
            let flip_wal = wal_path_for(&flip_db);
            let mut wal_flipped = wal_s1_bytes.clone();
            let flip_off = match seed % 4 {
                0 => rng.next_usize(WAL_HEADER_BYTES),
                1 => WAL_HEADER_BYTES + rng.next_usize(WAL_FRAME_HEADER_BYTES),
                2 => WAL_HEADER_BYTES + WAL_FRAME_HEADER_BYTES + rng.next_usize(WAL_PAGE_BYTES),
                _ => rng.next_usize(wal_flipped.len()),
            };
            let flip_bit = 1u8 << (rng.next_usize(8));
            wal_flipped[flip_off] ^= flip_bit;
            fs::write(&flip_db, &db_s0_bytes).expect("write wal flip db");
            fs::write(&flip_wal, &wal_flipped).expect("write wal flipped");
            let flip_res = env.runner.run_statements(
                &flip_db,
                &["PRAGMA integrity_check"],
                NpkgRunOptions {
                    wal_mode: true,
                    fsync: false,
                },
            );
            match flip_res {
                Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                }) if (-25..=-20).contains(&nssa_rc) => {}
                other => {
                    silent_corruptions += 1;
                    if first_failure.is_none() {
                        first_failure = Some(format!(
                            "Part D seed {seed}: WAL 1-bit flip at off={flip_off} bit=0x{flip_bit:02x} not rejected: {other:?}"
                        ));
                    }
                }
            }

            // Step 3D: Deterministic 1-bit flip in DB header / B-tree page header -> MUST fail closed (`-18..=-10`)!
            let dbf_db = tmp.path().join("db_flip.db");
            let mut db_flipped = db_s0_bytes.clone();
            // Every byte offset here is strictly invariant-violating under ANY 1-bit flip
            // (upper bytes of page_count [28..31] always push page_count > 127).
            let header_targets: &[usize] = &[
                0, 7, 15,   // SQLite magic
                16, 17,     // page size
                24, 27,     // file_change_counter != version_valid_for
                28, 29, 30, // page_count upper bytes (> 127)
                44, 47,     // schema_format
                56, 59,     // encoding
                100,        // Page 1 type
                4096,       // Page 2 root type
            ];
            let db_off = header_targets[usize::try_from(seed).expect("seed") % header_targets.len()];
            let db_bit = 1u8 << (rng.next_usize(8));
            db_flipped[db_off] ^= db_bit;
            fs::write(&dbf_db, &db_flipped).expect("write db flipped");
            let dbf_res = env.runner.run_statements(
                &dbf_db,
                &["PRAGMA integrity_check"],
                NpkgRunOptions {
                    wal_mode: false,
                    fsync: false,
                },
            );
            match dbf_res {
                Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                }) if (-18..=-10).contains(&nssa_rc) => {}
                other => {
                    silent_corruptions += 1;
                    if first_failure.is_none() {
                        first_failure = Some(format!(
                            "Part D seed {seed}: DB 1-bit flip at off={db_off} bit=0x{db_bit:02x} not rejected: {other:?}"
                        ));
                    }
                }
            }
        }

        assert!(seeds >= MIN_CRASH_DST_SEEDS);
        assert_eq!(
            silent_corruptions, 0,
            "Part D crash DST had {silent_corruptions} silent corruptions; first: {first_failure:?}"
        );
        PartDMetrics {
            seeds,
            silent_corruptions,
        }
    })
}

// ============================================================================
// Part E — Fail-Closed Unsupported-SQL Boundary Suite (>= 30 out-of-scope features)
// ============================================================================

fn run_part_e_unsupported_boundary() -> PartEMetrics {
    *PART_E_RESULT.get_or_init(|| {
        let env = oracle_env();
        let tmp = OracleTempDir::new("part_e_unsup");
        let db_path = tmp.path().join("boundary.db");

        // Seed a valid DB so rejections are strictly parser/engine rejections, not uninit-DB errors.
        let _ = env
            .runner
            .run_statements(
                &db_path,
                &[
                    "CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER)",
                    "INSERT INTO items VALUES (1, 100), (2, 200), (3, -50)",
                ],
                NpkgRunOptions::default(),
            )
            .expect("seed boundary DB");
        let baseline_db = fs::read(&db_path).expect("read baseline boundary DB");

        let unsupported_sql_cases: &[(&str, &str)] = &[
            ("CREATE VIEW", "CREATE VIEW v AS SELECT * FROM items"),
            (
                "CREATE TRIGGER",
                "CREATE TRIGGER t AFTER INSERT ON items BEGIN SELECT 1; END",
            ),
            (
                "ALTER TABLE",
                "ALTER TABLE items ADD COLUMN extra INTEGER",
            ),
            ("DROP TABLE", "DROP TABLE items"),
            (
                "ATTACH DATABASE",
                "ATTACH DATABASE 'other.db' AS other",
            ),
            ("VACUUM", "VACUUM"),
            ("JOIN", "SELECT id, val FROM items JOIN items ON id = id"),
            (
                "LEFT JOIN",
                "SELECT id, val FROM items LEFT JOIN items ON id = id",
            ),
            (
                "CROSS JOIN",
                "SELECT id, val FROM items CROSS JOIN items",
            ),
            ("GROUP BY", "SELECT val FROM items GROUP BY val"),
            (
                "HAVING",
                "SELECT COUNT(*) FROM items GROUP BY val HAVING COUNT(*) > 1",
            ),
            ("DISTINCT", "SELECT DISTINCT val FROM items"),
            (
                "UNION",
                "SELECT val FROM items UNION SELECT val FROM items",
            ),
            (
                "WITH RECURSIVE",
                "WITH RECURSIVE c(x) AS (VALUES(1)) SELECT x FROM c",
            ),
            (
                "WINDOW OVER",
                "SELECT val OVER (ORDER BY id) FROM items",
            ),
            ("FTS5 VIRTUAL TABLE", "CREATE VIRTUAL TABLE docs USING fts5(body)"),
            ("LIKE", "SELECT val FROM items WHERE val LIKE '1%'"),
            ("GLOB", "SELECT val FROM items WHERE val GLOB '1*'"),
            ("IN (...)", "SELECT val FROM items WHERE val IN (1, 2, 3)"),
            ("IS NULL", "SELECT val FROM items WHERE val IS NULL"),
            ("TEXT literal", "INSERT INTO items VALUES (9, 'hello')"),
            ("REAL float literal", "INSERT INTO items VALUES (9, 3.14)"),
            ("BLOB literal", "INSERT INTO items VALUES (9, X'DEADBEEF')"),
            ("SUM(id)", "SELECT SUM(id) FROM items"),
            ("MIN(id)", "SELECT MIN(id) FROM items"),
            ("MAX(id)", "SELECT MAX(id) FROM items"),
            ("AVG(val)", "SELECT AVG(val) FROM items"),
            ("UPDATE SET id=...", "UPDATE items SET id = 9 WHERE id = 1"),
            ("DELETE WHERE val=...", "DELETE FROM items WHERE val = 100"),
            (
                "trailing garbage",
                "SELECT val FROM items WHERE id = 1; DROP TABLE items;",
            ),
            ("OR predicate", "SELECT val FROM items WHERE val = 100 OR val = 200"),
            ("!= operator", "SELECT val FROM items WHERE val != 100"),
            ("NOT predicate", "SELECT val FROM items WHERE NOT val = 100"),
            (
                "aggregate WHERE id",
                "SELECT COUNT(*) FROM items WHERE id = 1",
            ),
            (
                "aggregate ORDER BY",
                "SELECT COUNT(*) FROM items ORDER BY id LIMIT 1",
            ),
            ("unconditional UPDATE", "UPDATE items SET val = 0"),
            ("unconditional DELETE", "DELETE FROM items"),
            (
                "3-column CREATE TABLE",
                "CREATE TABLE three_col (id INTEGER PRIMARY KEY, val INTEGER, extra INTEGER)",
            ),
            (
                "i64::MIN literal (-104)",
                "INSERT INTO items VALUES (9, -9223372036854775808)",
            ),
            (
                "i64 overflow literal (-104)",
                "INSERT INTO items VALUES (9, 9223372036854775808)",
            ),
            ("PRAGMA journal_mode", "PRAGMA journal_mode = WAL"),
            ("OFFSET", "SELECT id, val FROM items LIMIT 2 OFFSET 1"),
            (
                "RETURNING",
                "INSERT INTO items VALUES (9, 900) RETURNING id",
            ),
            ("CREATE INDEX", "CREATE INDEX idx_val ON items(val)"),
            ("SAVEPOINT", "SAVEPOINT sp1"),
            ("id range query", "SELECT val FROM items WHERE id > 1"),
            ("column alias AS", "SELECT val AS v FROM items"),
        ];

        let mut rejected: u64 = 0;
        let total = u64::try_from(unsupported_sql_cases.len()).expect("len");

        for &(label, sql) in unsupported_sql_cases {
            let res = env
                .runner
                .run_statements(&db_path, &[sql], NpkgRunOptions::default());
            match res {
                Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc,
                    message: _,
                }) if nssa_rc < 0 => {
                    rejected += 1;
                }
                other => {
                    panic!(
                        "FAIL-CLOSED VIOLATION on unsupported feature `{label}` (`{sql}`): expected SqlEngineError with rc < 0, got {other:?}"
                    );
                }
            }
            let after_db = fs::read(&db_path).expect("read DB after rejected SQL");
            assert_eq!(
                after_db, baseline_db,
                "rejected unsupported SQL `{label}` must never mutate .db bytes"
            );
        }

        assert!(total >= MIN_UNSUPPORTED_FEATURES);
        assert_eq!(rejected, total);
        PartEMetrics { rejected, total }
    })
}

// ============================================================================
// Individual E2E Test Entrypoints + Machine-Checked Compatibility Report Gate
// ============================================================================

#[test]
fn part_a_sqllogictest_conformance_vs_sqlite3() {
    let m = run_part_a_sqllogictest();
    assert_eq!(m.passed, m.total);
    assert!(m.total >= MIN_SQLLOGICTEST_QUERIES);
}

#[test]
fn part_b_sqlancer_10k_ops_differential_fuzzer_vs_sqlite3() {
    let m = run_part_b_sqlancer();
    assert!(m.ops_verified >= MIN_SQLANCER_OPS);
    assert!(m.seeds >= MIN_SQLANCER_SEEDS);
    assert_eq!(m.divergences, 0);
}

#[test]
fn part_c_bidirectional_db_interop_sqlite3_and_noble() {
    let m = run_part_c_bidirectional_interop();
    assert!(m.sqlite3_to_noble >= 4);
    assert!(m.noble_to_sqlite3 >= 4);
}

#[test]
fn part_d_deterministic_100_seed_crash_dst() {
    let m = run_part_d_crash_dst();
    assert!(m.seeds >= MIN_CRASH_DST_SEEDS);
    assert_eq!(m.silent_corruptions, 0);
}

#[test]
fn part_e_fail_closed_unsupported_sql_boundary() {
    let m = run_part_e_unsupported_boundary();
    assert!(m.total >= MIN_UNSUPPORTED_FEATURES);
    assert_eq!(m.rejected, m.total);
}

#[test]
fn full_sqlite_compat_oracle_report_verification() {
    let env = oracle_env();
    let part_a = run_part_a_sqllogictest();
    let part_b = run_part_b_sqlancer();
    let part_c = run_part_c_bidirectional_interop();
    let part_d = run_part_d_crash_dst();
    let part_e = run_part_e_unsupported_boundary();

    let metrics = SqliteCompatReportMetrics {
        git_commit: env.git_commit.clone(),
        npkg_v3_blake3: env.handle.npkg_blake3().to_string(),
        sqlite3_version: env.sqlite3_version.clone(),
        npkg_admitted: env.handle.admitted(),
        npkg_spec_verified: env.handle.spec_verified(),
        npkg_statement_bound: env.handle.statement_bound(),
        npkg_independent_kernel_verified: env.handle.independent_kernel_verified(),
        sqllogictest_passed: part_a.passed,
        sqllogictest_total: part_a.total,
        sqlancer_ops_verified: part_b.ops_verified,
        sqlancer_seeds: part_b.seeds,
        sqlancer_divergences: part_b.divergences,
        bidirectional_db_interop_cases: part_c.sqlite3_to_noble + part_c.noble_to_sqlite3,
        sqlite3_to_noble_interop_cases: part_c.sqlite3_to_noble,
        noble_to_sqlite3_interop_cases: part_c.noble_to_sqlite3,
        crash_dst_seeds: part_d.seeds,
        crash_dst_silent_corruptions: part_d.silent_corruptions,
        unsupported_features_rejected: part_e.rejected,
        unsupported_features_total: part_e.total,
        honest_scope_disclosure: HonestScopeDisclosure::canonical_noble_sqlite_v3(),
    };

    let report = SqliteCompatReport::build(metrics).expect("build SqliteCompatReport");
    assert_eq!(report.schema, SQLITE_COMPAT_REPORT_SCHEMA_V1);
    report
        .verify_release_gates()
        .expect("SqliteCompatReport must pass all release gates");

    let json = report.to_json_pretty().expect("serialize report JSON");
    let roundtrip: SqliteCompatReport =
        serde_json::from_str(&json).expect("deserialize report JSON");
    assert_eq!(roundtrip, report);
    roundtrip
        .verify_release_gates()
        .expect("roundtrip report must pass all release gates");

    // Emit machine-readable report summary to stdout for `--nocapture` audit runs.
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "SQLITE_COMPAT_ORACLE_REPORT_BEGIN");
    let _ = writeln!(out, "{json}");
    let _ = writeln!(out, "SQLITE_COMPAT_ORACLE_REPORT_END");
}
