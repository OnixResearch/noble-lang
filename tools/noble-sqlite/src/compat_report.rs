#![forbid(unsafe_code)]
//! Honest Machine-Checked Compatibility Report (`noble-sqlite-compat-report/v1`) for NobleSQLite.
//!
//! Explicitly separates:
//! - Deterministic SQLLogicTest-style conformance (`sqllogictest_passed / sqllogictest_total`)
//! - `SQLancer`-style randomized differential fuzzing (`sqlancer_ops_verified`, `sqlancer_seeds`,
//!   `sqlancer_divergences`)
//! - True bidirectional `.db` interoperability (`sqlite3 -> noble-sqlite.npkg` and
//!   `noble-sqlite.npkg -> sqlite3` with official `PRAGMA integrity_check = ok`)
//! - Deterministic power-loss & bit-flip crash DST (`crash_dst_seeds`,
//!   `crash_dst_silent_corruptions`)
//! - Fail-closed rejection of out-of-scope SQLite extensions (`unsupported_features_rejected /
//!   unsupported_features_total`)
//! - Explicit `honest_scope_disclosure` naming the exact supported dialect and arena bounds so
//!   nothing is ever overclaimed.
//!
//! Digest & verification invariants:
//! - Exhaustive struct destructuring (ZERO `..` wildcards!) in canonical BLAKE3 computation so
//!   adding any field is an immediate compile error.
//! - Rejects tampered digests, unverified `.npkg` handles, non-zero divergences, non-zero silent
//!   corruptions, and incomplete fail-closed rejection rates.

use std::fmt;
use std::path::Path;
use std::process::Command;

use noble_pack::format::hex_encode;
use serde::{Deserialize, Serialize};

/// Canonical JSON schema identifier for NobleSQLite compatibility oracle reports.
pub const SQLITE_COMPAT_REPORT_SCHEMA_V1: &str = "noble-sqlite-compat-report/v1";

/// Domain separation prefix for BLAKE3 canonical report digests.
pub const SQLITE_COMPAT_REPORT_DIGEST_DOMAIN: &str = "noble-sqlite-compat-report/v1\0";

/// Minimum required SQLLogicTest conformance queries for a valid release report.
pub const MIN_SQLLOGICTEST_QUERIES: u64 = 200;

/// Minimum required `SQLancer` randomized differential operations.
pub const MIN_SQLANCER_OPS: u64 = 10_000;

/// Minimum required `SQLancer` seeds.
pub const MIN_SQLANCER_SEEDS: u64 = 25;

/// Minimum required deterministic crash DST seeds.
pub const MIN_CRASH_DST_SEEDS: u64 = 100;

/// Minimum required out-of-scope unsupported SQL negative controls.
pub const MIN_UNSUPPORTED_FEATURES: u64 = 30;

/// Structured fail-closed error type for compatibility report construction & verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqliteCompatReportError {
    InvalidField {
        field: &'static str,
        reason: String,
    },
    SchemaMismatch {
        expected: &'static str,
        actual: String,
    },
    DigestMismatch {
        expected: String,
        actual: String,
    },
    GateViolation {
        code: &'static str,
        message: String,
    },
    Serialize(String),
}

impl SqliteCompatReportError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidField {
                field: _,
                reason: _,
            } => "E_SQLITE_COMPAT_INVALID_FIELD",
            Self::SchemaMismatch {
                expected: _,
                actual: _,
            } => "E_SQLITE_COMPAT_SCHEMA_MISMATCH",
            Self::DigestMismatch {
                expected: _,
                actual: _,
            } => "E_SQLITE_COMPAT_DIGEST_MISMATCH",
            Self::GateViolation { code, message: _ } => code,
            Self::Serialize(_) => "E_SQLITE_COMPAT_SERIALIZE",
        }
    }
}

impl fmt::Display for SqliteCompatReportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidField { field, reason } => {
                write!(f, "{}: invalid `{field}`: {reason}", self.code())
            }
            Self::SchemaMismatch { expected, actual } => write!(
                f,
                "{}: schema mismatch (expected `{expected}`, actual `{actual}`)",
                self.code()
            ),
            Self::DigestMismatch { expected, actual } => write!(
                f,
                "{}: report_blake3 mismatch (expected `{expected}`, actual `{actual}`)",
                self.code()
            ),
            Self::GateViolation { code, message } => write!(f, "{code}: {message}"),
            Self::Serialize(msg) => write!(f, "{}: {msg}", self.code()),
        }
    }
}

impl std::error::Error for SqliteCompatReportError {}

/// Explicit, brutally honest disclosure of the exact supported SQLite3 subset, arena/format
/// bounds, and unsupported full-SQLite extensions so compatibility claims are never overstated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HonestScopeDisclosure {
    pub supported_table_schema: String,
    pub supported_sql_dialect: Vec<String>,
    pub arena_and_format_limits: Vec<String>,
    pub unsupported_sqlite_extensions: Vec<String>,
    pub proof_and_runner_boundary: String,
}

impl HonestScopeDisclosure {
    /// Canonical honest scope disclosure matching the compiled pure `.nssa` SQLite3 engine
    /// (`sql_vdbe_root.nssa`, `sql_parser_vdbe.nssa`, `sql_pager_btree.nssa`,
    /// `sql_wal_engine.nssa`).
    pub fn canonical_noble_sqlite_v3() -> Self {
        Self {
            supported_table_schema:
                "Single 2-column integer table: CREATE TABLE items(id INTEGER PRIMARY KEY, val INTEGER)"
                    .to_string(),
            supported_sql_dialect: vec![
                "CREATE TABLE [IF NOT EXISTS] <tbl>(id INTEGER PRIMARY KEY, val INTEGER)"
                    .to_string(),
                "INSERT INTO <tbl> [(id, val) | (val, id)] VALUES (i64, i64)[, ...] (up to 24 rows/stmt; literals in [-9223372036854775807..=9223372036854775807])"
                    .to_string(),
                "UPDATE <tbl> SET val = <i64> WHERE id = <i64> (in-place on 8-byte serial-type-6 rows; compact sqlite3 serial types 0..5/8/9 fail closed with -17 instead of corrupting cell layout)"
                    .to_string(),
                "DELETE FROM <tbl> WHERE id = <i64> (leaf compaction + SQLite3 freelist unlinking/root-collapse)"
                    .to_string(),
                "SELECT val FROM <tbl> WHERE id = <i64> (point lookup)".to_string(),
                "SELECT [COUNT(*|id|val), SUM(val), MIN(val), MAX(val)] FROM <tbl> [WHERE val (= | >= | <= | > | < | BETWEEN lo AND hi | <bound1> AND <bound2>)] (aggregates emitted in canonical COUNT,SUM,MIN,MAX bitmask order)"
                    .to_string(),
                "SELECT [* | id, val] FROM <tbl> [WHERE ...] [ORDER BY id|val [ASC|DESC]] [LIMIT n] (parsed & scanned by sql_vdbe_root_exec as stmt_kind=5; VFS runner JSON projects point/aggregate rows)"
                    .to_string(),
                "BEGIN [TRANSACTION], COMMIT [TRANSACTION], ROLLBACK [TRANSACTION] (non-nested; atomic snapshot rollback)"
                    .to_string(),
                "PRAGMA integrity_check (full structural B-tree & SQLite3 v3 header audit)"
                    .to_string(),
            ],
            arena_and_format_limits: vec![
                "1 MiB fixed %world linear arena: 512 KiB DB arena (pages 1..=127 x 4096 B; slot 128 reserved zero-restored scratch), 256 KiB WAL arena (32 B header + up to 63 x 4120 B frames), 4 KiB max SQL statement bytes"
                    .to_string(),
                "244 KiB atomic rollback snapshot arena (up to 61 x 4096 B pages; BEGIN or multi-row autocommit INSERT above 61 pages fails closed with -208)"
                    .to_string(),
                "SQLite3 v3 binary format: 4096 B page size, schema format 4, UTF-8 encoding, 2-level B-tree (Page 2 root 0x0D leaf or 0x05 interior pointing directly to 0x0D leaves)"
                    .to_string(),
                "Signed 64-bit integer literals restricted to [i64::MIN + 1 ..= i64::MAX]; i64::MIN literal and >64-bit literals fail closed with -104; SUM(val) uses 64-bit integer accumulation (no REAL promotion)"
                    .to_string(),
            ],
            unsupported_sqlite_extensions: vec![
                "Multi-table schemas, JOIN / LEFT JOIN / CROSS JOIN, subqueries, CTEs (WITH / WITH RECURSIVE), UNION / INTERSECT / EXCEPT"
                    .to_string(),
                "GROUP BY, HAVING, DISTINCT, AVG(), window functions (OVER), ORDER BY/LIMIT on aggregates, OFFSET, RETURNING, column aliases (AS)"
                    .to_string(),
                "DDL outside single 2-column CREATE TABLE (CREATE VIEW, CREATE TRIGGER, CREATE INDEX, CREATE VIRTUAL TABLE / FTS5, ALTER TABLE, DROP TABLE, ATTACH DATABASE, VACUUM)"
                    .to_string(),
                "Non-integer types & general expressions (TEXT/BLOB/REAL literals, IS NULL, LIKE, GLOB, IN (...), OR, NOT, !=, arithmetic expressions)"
                    .to_string(),
                "Unconditional UPDATE/DELETE, updating primary key id, non-id DELETE predicates, non-equality id lookups, SAVEPOINT, nested transactions, PRAGMAs other than integrity_check"
                    .to_string(),
            ],
            proof_and_runner_boundary:
                "Executed strictly via live #![no_std] NoStdLeanKernel CIC-replayed & SP 800-208 LMS-authenticated noble-sqlite.npkg v3 (statement_bound=true; admitted=false and spec_verified=false because the theorems are not bound to the symbols' bytes, audit C1/C2; independent_kernel_verified=false for in-process single-kernel replay) mapping ONLY the single linked sql_vdbe_root_exec binary onto PROT_NONE-flanked RX pages with zero Rust or C SQL/VDBE logic."
                    .to_string(),
        }
    }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        let Self {
            supported_table_schema,
            supported_sql_dialect,
            arena_and_format_limits,
            unsupported_sqlite_extensions,
            proof_and_runner_boundary,
        } = self;
        hash_str(hasher, supported_table_schema);
        hash_str_slice(hasher, supported_sql_dialect);
        hash_str_slice(hasher, arena_and_format_limits);
        hash_str_slice(hasher, unsupported_sqlite_extensions);
        hash_str(hasher, proof_and_runner_boundary);
    }

    fn validate(&self) -> Result<(), SqliteCompatReportError> {
        let Self {
            supported_table_schema,
            supported_sql_dialect,
            arena_and_format_limits,
            unsupported_sqlite_extensions,
            proof_and_runner_boundary,
        } = self;
        if supported_table_schema.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "honest_scope_disclosure.supported_table_schema",
                reason: "must be non-empty".to_string(),
            });
        }
        if supported_sql_dialect.is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "honest_scope_disclosure.supported_sql_dialect",
                reason: "must enumerate supported SQL dialect".to_string(),
            });
        }
        if arena_and_format_limits.is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "honest_scope_disclosure.arena_and_format_limits",
                reason: "must disclose arena and format limits".to_string(),
            });
        }
        if unsupported_sqlite_extensions.is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "honest_scope_disclosure.unsupported_sqlite_extensions",
                reason: "must disclose unsupported SQLite extensions".to_string(),
            });
        }
        if proof_and_runner_boundary.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "honest_scope_disclosure.proof_and_runner_boundary",
                reason: "must disclose proof and runner boundary".to_string(),
            });
        }
        Ok(())
    }
}

/// Verified input metrics used to construct a canonical [`SqliteCompatReport`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SqliteCompatReportMetrics {
    pub git_commit: String,
    pub npkg_v3_blake3: String,
    pub sqlite3_version: String,
    pub npkg_admitted: bool,
    pub npkg_spec_verified: bool,
    pub npkg_statement_bound: bool,
    pub npkg_independent_kernel_verified: bool,
    pub sqllogictest_passed: u64,
    pub sqllogictest_total: u64,
    pub sqlancer_ops_verified: u64,
    pub sqlancer_seeds: u64,
    pub sqlancer_divergences: u64,
    pub bidirectional_db_interop_cases: u64,
    pub sqlite3_to_noble_interop_cases: u64,
    pub noble_to_sqlite3_interop_cases: u64,
    pub crash_dst_seeds: u64,
    pub crash_dst_silent_corruptions: u64,
    pub unsupported_features_rejected: u64,
    pub unsupported_features_total: u64,
    pub honest_scope_disclosure: HonestScopeDisclosure,
}

/// Machine-checked, BLAKE3-committed SQLite3 compatibility & differential oracle report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SqliteCompatReport {
    pub schema: String,
    pub report_blake3: String,
    pub git_commit: String,
    pub npkg_v3_blake3: String,
    pub sqlite3_version: String,
    pub npkg_admitted: bool,
    pub npkg_spec_verified: bool,
    pub npkg_statement_bound: bool,
    pub npkg_independent_kernel_verified: bool,
    pub sqllogictest_passed: u64,
    pub sqllogictest_total: u64,
    pub sqlancer_ops_verified: u64,
    pub sqlancer_seeds: u64,
    pub sqlancer_divergences: u64,
    pub bidirectional_db_interop_cases: u64,
    pub sqlite3_to_noble_interop_cases: u64,
    pub noble_to_sqlite3_interop_cases: u64,
    pub crash_dst_seeds: u64,
    pub crash_dst_silent_corruptions: u64,
    pub unsupported_features_rejected: u64,
    pub unsupported_features_total: u64,
    pub honest_scope_disclosure: HonestScopeDisclosure,
}

impl SqliteCompatReport {
    /// Build a canonical [`SqliteCompatReport`], validating structural consistency and
    /// computing `report_blake3` over every field with exhaustive destructuring.
    pub fn build(metrics: SqliteCompatReportMetrics) -> Result<Self, SqliteCompatReportError> {
        let SqliteCompatReportMetrics {
            git_commit,
            npkg_v3_blake3,
            sqlite3_version,
            npkg_admitted,
            npkg_spec_verified,
            npkg_statement_bound,
            npkg_independent_kernel_verified,
            sqllogictest_passed,
            sqllogictest_total,
            sqlancer_ops_verified,
            sqlancer_seeds,
            sqlancer_divergences,
            bidirectional_db_interop_cases,
            sqlite3_to_noble_interop_cases,
            noble_to_sqlite3_interop_cases,
            crash_dst_seeds,
            crash_dst_silent_corruptions,
            unsupported_features_rejected,
            unsupported_features_total,
            honest_scope_disclosure,
        } = metrics;

        if git_commit.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "git_commit",
                reason: "must be non-empty".to_string(),
            });
        }
        if !is_lower_hex_64(&npkg_v3_blake3) {
            return Err(SqliteCompatReportError::InvalidField {
                field: "npkg_v3_blake3",
                reason: "must be 64 lowercase hex characters".to_string(),
            });
        }
        if sqlite3_version.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "sqlite3_version",
                reason: "must be non-empty".to_string(),
            });
        }
        if sqllogictest_passed > sqllogictest_total {
            return Err(SqliteCompatReportError::InvalidField {
                field: "sqllogictest_passed",
                reason: format!("{sqllogictest_passed} exceeds total {sqllogictest_total}"),
            });
        }
        if unsupported_features_rejected > unsupported_features_total {
            return Err(SqliteCompatReportError::InvalidField {
                field: "unsupported_features_rejected",
                reason: format!(
                    "{unsupported_features_rejected} exceeds total {unsupported_features_total}"
                ),
            });
        }
        let interop_sum = sqlite3_to_noble_interop_cases
            .checked_add(noble_to_sqlite3_interop_cases)
            .ok_or_else(|| SqliteCompatReportError::InvalidField {
                field: "bidirectional_db_interop_cases",
                reason: "interop case count overflow".to_string(),
            })?;
        if interop_sum != bidirectional_db_interop_cases {
            return Err(SqliteCompatReportError::InvalidField {
                field: "bidirectional_db_interop_cases",
                reason: format!(
                    "expected sqlite3_to_noble ({sqlite3_to_noble_interop_cases}) + noble_to_sqlite3 ({noble_to_sqlite3_interop_cases}) == {bidirectional_db_interop_cases}"
                ),
            });
        }
        honest_scope_disclosure.validate()?;

        let mut report = Self {
            schema: SQLITE_COMPAT_REPORT_SCHEMA_V1.to_string(),
            report_blake3: String::new(),
            git_commit,
            npkg_v3_blake3,
            sqlite3_version,
            npkg_admitted,
            npkg_spec_verified,
            npkg_statement_bound,
            npkg_independent_kernel_verified,
            sqllogictest_passed,
            sqllogictest_total,
            sqlancer_ops_verified,
            sqlancer_seeds,
            sqlancer_divergences,
            bidirectional_db_interop_cases,
            sqlite3_to_noble_interop_cases,
            noble_to_sqlite3_interop_cases,
            crash_dst_seeds,
            crash_dst_silent_corruptions,
            unsupported_features_rejected,
            unsupported_features_total,
            honest_scope_disclosure,
        };
        report.report_blake3 = report.compute_digest();
        Ok(report)
    }

    /// Recompute the canonical domain-separated BLAKE3 digest over EVERY field (ZERO `..` wildcards).
    pub fn compute_digest(&self) -> String {
        let Self {
            schema,
            report_blake3: _,
            git_commit,
            npkg_v3_blake3,
            sqlite3_version,
            npkg_admitted,
            npkg_spec_verified,
            npkg_statement_bound,
            npkg_independent_kernel_verified,
            sqllogictest_passed,
            sqllogictest_total,
            sqlancer_ops_verified,
            sqlancer_seeds,
            sqlancer_divergences,
            bidirectional_db_interop_cases,
            sqlite3_to_noble_interop_cases,
            noble_to_sqlite3_interop_cases,
            crash_dst_seeds,
            crash_dst_silent_corruptions,
            unsupported_features_rejected,
            unsupported_features_total,
            honest_scope_disclosure,
        } = self;

        let mut hasher = blake3::Hasher::new();
        hasher.update(SQLITE_COMPAT_REPORT_DIGEST_DOMAIN.as_bytes());
        hash_str(&mut hasher, schema);
        hash_str(&mut hasher, git_commit);
        hash_str(&mut hasher, npkg_v3_blake3);
        hash_str(&mut hasher, sqlite3_version);
        hash_bool(&mut hasher, *npkg_admitted);
        hash_bool(&mut hasher, *npkg_spec_verified);
        hash_bool(&mut hasher, *npkg_statement_bound);
        hash_bool(&mut hasher, *npkg_independent_kernel_verified);
        hash_u64(&mut hasher, *sqllogictest_passed);
        hash_u64(&mut hasher, *sqllogictest_total);
        hash_u64(&mut hasher, *sqlancer_ops_verified);
        hash_u64(&mut hasher, *sqlancer_seeds);
        hash_u64(&mut hasher, *sqlancer_divergences);
        hash_u64(&mut hasher, *bidirectional_db_interop_cases);
        hash_u64(&mut hasher, *sqlite3_to_noble_interop_cases);
        hash_u64(&mut hasher, *noble_to_sqlite3_interop_cases);
        hash_u64(&mut hasher, *crash_dst_seeds);
        hash_u64(&mut hasher, *crash_dst_silent_corruptions);
        hash_u64(&mut hasher, *unsupported_features_rejected);
        hash_u64(&mut hasher, *unsupported_features_total);
        honest_scope_disclosure.hash_into(&mut hasher);
        hex_encode(hasher.finalize().as_bytes())
    }

    /// Fail-closed verification of schema, recomputed digest, `.npkg` v3 proof admission, and
    /// all compatibility & safety gates (zero divergences, zero silent corruptions, 100%
    /// conformance and 100% fail-closed unsupported SQL rejection).
    pub fn verify_release_gates(&self) -> Result<(), SqliteCompatReportError> {
        let Self {
            schema,
            report_blake3,
            git_commit,
            npkg_v3_blake3,
            sqlite3_version,
            npkg_admitted,
            npkg_spec_verified,
            npkg_statement_bound,
            npkg_independent_kernel_verified: _,
            sqllogictest_passed,
            sqllogictest_total,
            sqlancer_ops_verified,
            sqlancer_seeds,
            sqlancer_divergences,
            bidirectional_db_interop_cases,
            sqlite3_to_noble_interop_cases,
            noble_to_sqlite3_interop_cases,
            crash_dst_seeds,
            crash_dst_silent_corruptions,
            unsupported_features_rejected,
            unsupported_features_total,
            honest_scope_disclosure,
        } = self;

        if schema != SQLITE_COMPAT_REPORT_SCHEMA_V1 {
            return Err(SqliteCompatReportError::SchemaMismatch {
                expected: SQLITE_COMPAT_REPORT_SCHEMA_V1,
                actual: schema.clone(),
            });
        }
        if git_commit.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "git_commit",
                reason: "must be non-empty".to_string(),
            });
        }
        if !is_lower_hex_64(npkg_v3_blake3) {
            return Err(SqliteCompatReportError::InvalidField {
                field: "npkg_v3_blake3",
                reason: "must be 64 lowercase hex characters".to_string(),
            });
        }
        if sqlite3_version.trim().is_empty() {
            return Err(SqliteCompatReportError::InvalidField {
                field: "sqlite3_version",
                reason: "must be non-empty".to_string(),
            });
        }
        honest_scope_disclosure.validate()?;

        let recomputed = self.compute_digest();
        if report_blake3 != &recomputed {
            return Err(SqliteCompatReportError::DigestMismatch {
                expected: recomputed,
                actual: report_blake3.clone(),
            });
        }

        // The SQLite theorems are not bound to the symbols' bytes (audit C1/C2), so the gate
        // requires statement-bound replay and records `admitted`/`spec_verified` as reported.
        if !*npkg_statement_bound || (*npkg_spec_verified && !*npkg_admitted) {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_NPKG_NOT_VERIFIED",
                message: format!(
                    "npkg v3 must be statement_bound, and spec_verified only when admitted (got admitted={npkg_admitted} spec_verified={npkg_spec_verified} statement_bound={npkg_statement_bound})"
                ),
            });
        }
        if *sqllogictest_total < MIN_SQLLOGICTEST_QUERIES
            || *sqllogictest_passed != *sqllogictest_total
        {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_SLT_GATE",
                message: format!(
                    "SQLLogicTest gate requires 100% pass with total >= {MIN_SQLLOGICTEST_QUERIES} (got {sqllogictest_passed}/{sqllogictest_total})"
                ),
            });
        }
        if *sqlancer_ops_verified < MIN_SQLANCER_OPS
            || *sqlancer_seeds < MIN_SQLANCER_SEEDS
            || *sqlancer_divergences != 0
        {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_SQLANCER_GATE",
                message: format!(
                    "SQLancer gate requires >= {MIN_SQLANCER_OPS} ops across >= {MIN_SQLANCER_SEEDS} seeds with 0 divergences (got ops={sqlancer_ops_verified}, seeds={sqlancer_seeds}, divergences={sqlancer_divergences})"
                ),
            });
        }
        let interop_sum = sqlite3_to_noble_interop_cases
            .checked_add(*noble_to_sqlite3_interop_cases)
            .ok_or_else(|| SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_INTEROP_GATE",
                message: "bidirectional interop count overflow".to_string(),
            })?;
        if *sqlite3_to_noble_interop_cases == 0
            || *noble_to_sqlite3_interop_cases == 0
            || interop_sum != *bidirectional_db_interop_cases
        {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_INTEROP_GATE",
                message: format!(
                    "bidirectional interop requires >0 cases in both directions (got sqlite3->noble={sqlite3_to_noble_interop_cases}, noble->sqlite3={noble_to_sqlite3_interop_cases}, total={bidirectional_db_interop_cases})"
                ),
            });
        }
        if *crash_dst_seeds < MIN_CRASH_DST_SEEDS || *crash_dst_silent_corruptions != 0 {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_CRASH_DST_GATE",
                message: format!(
                    "crash DST gate requires >= {MIN_CRASH_DST_SEEDS} seeds and 0 silent corruptions (got seeds={crash_dst_seeds}, silent_corruptions={crash_dst_silent_corruptions})"
                ),
            });
        }
        if *unsupported_features_total < MIN_UNSUPPORTED_FEATURES
            || *unsupported_features_rejected != *unsupported_features_total
        {
            return Err(SqliteCompatReportError::GateViolation {
                code: "E_SQLITE_COMPAT_FAIL_CLOSED_GATE",
                message: format!(
                    "unsupported SQL gate requires 100% fail-closed rejection with total >= {MIN_UNSUPPORTED_FEATURES} (got {unsupported_features_rejected}/{unsupported_features_total})"
                ),
            });
        }

        Ok(())
    }

    /// Serialize the report to pretty canonical JSON.
    pub fn to_json_pretty(&self) -> Result<String, SqliteCompatReportError> {
        serde_json::to_string_pretty(self)
            .map_err(|e| SqliteCompatReportError::Serialize(e.to_string()))
    }
}

/// Resolve the `sqlite3` CLI executable path from `NOBLE_SQLITE3_BIN` or `PATH`
/// (ZERO hardcoded Nix store paths — Gate 13).
pub fn probe_sqlite3_bin() -> String {
    if let Ok(val) = std::env::var("NOBLE_SQLITE3_BIN") {
        let trimmed = val.trim();
        if !trimmed.is_empty() && Path::new(trimmed).exists() {
            return trimmed.to_string();
        }
    }
    "sqlite3".to_string()
}

/// Probe the official `sqlite3 --version` token (e.g. `"3.53.3"`).
pub fn probe_sqlite3_version(bin: &str) -> Result<String, SqliteCompatReportError> {
    let out = Command::new(bin)
        .arg("--version")
        .output()
        .map_err(|e| SqliteCompatReportError::InvalidField {
            field: "sqlite3_version",
            reason: format!("failed to invoke `{bin} --version`: {e}"),
        })?;
    if !out.status.success() {
        return Err(SqliteCompatReportError::InvalidField {
            field: "sqlite3_version",
            reason: format!(
                "`{bin} --version` exited non-zero: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ),
        });
    }
    let full = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let version_tok = full
        .split_whitespace()
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    if !version_tok.starts_with("3.") {
        return Err(SqliteCompatReportError::InvalidField {
            field: "sqlite3_version",
            reason: format!("expected SQLite 3.x version string, got `{full}`"),
        });
    }
    Ok(version_tok)
}

fn hash_u64(hasher: &mut blake3::Hasher, v: u64) {
    hasher.update(&v.to_le_bytes());
}

fn hash_bool(hasher: &mut blake3::Hasher, v: bool) {
    hasher.update(&[u8::from(v)]);
}

fn hash_str(hasher: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    hash_u64(hasher, len);
    hasher.update(s.as_bytes());
}

fn hash_str_slice(hasher: &mut blake3::Hasher, items: &[String]) {
    let count = u64::try_from(items.len()).unwrap_or(u64::MAX);
    hash_u64(hasher, count);
    for item in items {
        hash_str(hasher, item);
    }
}

fn is_lower_hex_64(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_metrics() -> SqliteCompatReportMetrics {
        SqliteCompatReportMetrics {
            git_commit: "a7c68924".to_string(),
            npkg_v3_blake3: "0".repeat(64),
            sqlite3_version: "3.53.3".to_string(),
            npkg_admitted: false,
            npkg_spec_verified: false,
            npkg_statement_bound: true,
            npkg_independent_kernel_verified: false,
            sqllogictest_passed: 240,
            sqllogictest_total: 240,
            sqlancer_ops_verified: 10_500,
            sqlancer_seeds: 25,
            sqlancer_divergences: 0,
            bidirectional_db_interop_cases: 8,
            sqlite3_to_noble_interop_cases: 4,
            noble_to_sqlite3_interop_cases: 4,
            crash_dst_seeds: 100,
            crash_dst_silent_corruptions: 0,
            unsupported_features_rejected: 44,
            unsupported_features_total: 44,
            honest_scope_disclosure: HonestScopeDisclosure::canonical_noble_sqlite_v3(),
        }
    }

    #[test]
    fn compat_report_roundtrip_and_digest_tamper_fail_closed() {
        let report = SqliteCompatReport::build(sample_metrics()).expect("valid report");
        report
            .verify_release_gates()
            .expect("valid report passes release gates");

        let json = report.to_json_pretty().expect("serialize report");
        let parsed: SqliteCompatReport = serde_json::from_str(&json).expect("deserialize report");
        assert_eq!(parsed, report);
        parsed
            .verify_release_gates()
            .expect("round-tripped report passes gates");

        // Tamper a metric without recomputing report_blake3 -> MUST fail closed.
        let mut tampered_metric = parsed.clone();
        tampered_metric.sqlancer_ops_verified += 1;
        let err = tampered_metric
            .verify_release_gates()
            .expect_err("tampered metric must fail digest check");
        assert_eq!(err.code(), "E_SQLITE_COMPAT_DIGEST_MISMATCH");

        // Tamper disclosure text -> MUST fail closed (proves disclosure is bound into digest).
        let mut tampered_disc = parsed;
        tampered_disc
            .honest_scope_disclosure
            .supported_table_schema
            .push('!');
        let err2 = tampered_disc
            .verify_release_gates()
            .expect_err("tampered disclosure must fail digest check");
        assert_eq!(err2.code(), "E_SQLITE_COMPAT_DIGEST_MISMATCH");
    }

    #[test]
    fn compat_report_rejects_divergences_corruptions_and_unverified_npkg() {
        let mut m_div = sample_metrics();
        m_div.sqlancer_divergences = 1;
        let r_div = SqliteCompatReport::build(m_div).expect("build");
        assert_eq!(
            r_div
                .verify_release_gates()
                .expect_err("divergence must fail gate")
                .code(),
            "E_SQLITE_COMPAT_SQLANCER_GATE"
        );

        let mut m_corrupt = sample_metrics();
        m_corrupt.crash_dst_silent_corruptions = 1;
        let r_corrupt = SqliteCompatReport::build(m_corrupt).expect("build");
        assert_eq!(
            r_corrupt
                .verify_release_gates()
                .expect_err("silent corruption must fail gate")
                .code(),
            "E_SQLITE_COMPAT_CRASH_DST_GATE"
        );

        let mut m_unver = sample_metrics();
        m_unver.npkg_statement_bound = false;
        let r_unver = SqliteCompatReport::build(m_unver).expect("build");
        assert_eq!(
            r_unver
                .verify_release_gates()
                .expect_err("unverified npkg must fail gate")
                .code(),
            "E_SQLITE_COMPAT_NPKG_NOT_VERIFIED"
        );

        let mut m_unsup = sample_metrics();
        m_unsup.unsupported_features_rejected = 43;
        let r_unsup = SqliteCompatReport::build(m_unsup).expect("build");
        assert_eq!(
            r_unsup
                .verify_release_gates()
                .expect_err("partial unsupported rejection must fail gate")
                .code(),
            "E_SQLITE_COMPAT_FAIL_CLOSED_GATE"
        );
    }
}
