#![forbid(unsafe_code)]

pub mod btree;
pub mod executor;
pub mod page;
pub mod sql_parser;
pub mod sqlite3_compat;
pub mod varint;
pub mod wal;

use std::cmp::Ordering;
use std::fmt;

use serde::Serialize;

pub use executor::Database;

/// Default SQLite3 page size (4096 bytes).
pub const DEFAULT_PAGE_SIZE: u32 = 4096;

/// Closed error taxonomy for NobleSQLite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqliteError {
    PageCorrupt(String),
    WalCorrupt(String),
    VarintCorrupt(String),
    RecordCorrupt(String),
    BTreeCorrupt(String),
    SyntaxError(String),
    TypeError(String),
    SchemaError(String),
    ConstraintViolation(String),
    TransactionError(String),
    IoError(String),
    Overflow(String),
}

impl SqliteError {
    /// Stable machine-readable error code for fail-closed negative controls.
    pub fn code(&self) -> &'static str {
        match self {
            Self::PageCorrupt(_) => "ERR_PAGE_CORRUPT",
            Self::WalCorrupt(_) => "ERR_WAL_CORRUPT",
            Self::VarintCorrupt(_) => "ERR_VARINT_CORRUPT",
            Self::RecordCorrupt(_) => "ERR_RECORD_CORRUPT",
            Self::BTreeCorrupt(_) => "ERR_BTREE_CORRUPT",
            Self::SyntaxError(_) => "ERR_SQL_SYNTAX",
            Self::TypeError(_) => "ERR_SQL_TYPE",
            Self::SchemaError(_) => "ERR_SQL_SCHEMA",
            Self::ConstraintViolation(_) => "ERR_CONSTRAINT",
            Self::TransactionError(_) => "ERR_TRANSACTION",
            Self::IoError(_) => "ERR_IO",
            Self::Overflow(_) => "ERR_OVERFLOW",
        }
    }
}

impl fmt::Display for SqliteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::PageCorrupt(m)
            | Self::WalCorrupt(m)
            | Self::VarintCorrupt(m)
            | Self::RecordCorrupt(m)
            | Self::BTreeCorrupt(m)
            | Self::SyntaxError(m)
            | Self::TypeError(m)
            | Self::SchemaError(m)
            | Self::ConstraintViolation(m)
            | Self::TransactionError(m)
            | Self::IoError(m)
            | Self::Overflow(m) => m,
        };
        write!(f, "{}: {}", self.code(), msg)
    }
}

impl std::error::Error for SqliteError {}

impl From<std::io::Error> for SqliteError {
    fn from(err: std::io::Error) -> Self {
        Self::IoError(err.to_string())
    }
}

pub type SqliteResult<T> = Result<T, SqliteError>;

/// Dynamic SQLite3 storage value.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Integer(i64),
    Real(f64),
    Text(String),
    Blob(Vec<u8>),
}

impl Value {
    /// SQLite3 storage-class rank: NULL (0) < INTEGER/REAL (1) < TEXT (2) < BLOB (3).
    pub fn storage_rank(&self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Integer(_) | Self::Real(_) => 1,
            Self::Text(_) => 2,
            Self::Blob(_) => 3,
        }
    }

    /// SQLite3 `TYPEOF(x)` string representation.
    pub fn typeof_name(&self) -> &'static str {
        match self {
            Self::Null => "null",
            Self::Integer(_) => "integer",
            Self::Real(_) => "real",
            Self::Text(_) => "text",
            Self::Blob(_) => "blob",
        }
    }

    /// Exact SQLite3 total ordering (used for ORDER BY, B-tree indexes, MIN/MAX, comparisons).
    pub fn cmp_sqlite(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Null, Self::Null) => Ordering::Equal,
            (Self::Null, Self::Integer(_) | Self::Real(_) | Self::Text(_) | Self::Blob(_)) => {
                Ordering::Less
            }
            (Self::Integer(_) | Self::Real(_) | Self::Text(_) | Self::Blob(_), Self::Null) => {
                Ordering::Greater
            }
            (Self::Integer(a), Self::Integer(b)) => a.cmp(b),
            (Self::Integer(a), Self::Real(b)) => cmp_i64_f64(*a, *b),
            (Self::Real(a), Self::Integer(b)) => cmp_i64_f64(*b, *a).reverse(),
            (Self::Real(a), Self::Real(b)) => {
                let na = if *a == 0.0 { 0.0 } else { *a };
                let nb = if *b == 0.0 { 0.0 } else { *b };
                na.total_cmp(&nb)
            }
            (Self::Integer(_) | Self::Real(_), Self::Text(_) | Self::Blob(_)) => Ordering::Less,
            (Self::Text(_) | Self::Blob(_), Self::Integer(_) | Self::Real(_)) => Ordering::Greater,
            (Self::Text(a), Self::Text(b)) => a.as_bytes().cmp(b.as_bytes()),
            (Self::Text(_), Self::Blob(_)) => Ordering::Less,
            (Self::Blob(_), Self::Text(_)) => Ordering::Greater,
            (Self::Blob(a), Self::Blob(b)) => a.cmp(b),
        }
    }

    /// Exact SQLite3 equality for `DISTINCT` and `GROUP BY` keys (NULL == NULL here).
    pub fn eq_group_key(&self, other: &Self) -> bool {
        self.cmp_sqlite(other) == Ordering::Equal
    }

    /// Format value identically to `sqlite3 -batch -noheader` output.
    pub fn to_sqlite_display(&self) -> String {
        match self {
            Self::Null => String::new(),
            Self::Integer(i) => i.to_string(),
            Self::Real(f) => format_sqlite_real(*f),
            Self::Text(s) => s.clone(),
            Self::Blob(b) => String::from_utf8_lossy(b).into_owned(),
        }
    }

    /// Convert to JSON value for CLI `--json` mode.
    pub fn to_json_value(&self) -> serde_json::Value {
        match self {
            Self::Null => serde_json::Value::Null,
            Self::Integer(i) => serde_json::Value::Number(serde_json::Number::from(*i)),
            Self::Real(f) => serde_json::Number::from_f64(*f)
                .map_or(serde_json::Value::Null, serde_json::Value::Number),
            Self::Text(s) => serde_json::Value::String(s.clone()),
            Self::Blob(b) => {
                let mut hex = String::with_capacity(b.len().saturating_mul(2));
                for byte in b {
                    use std::fmt::Write;
                    let _ = write!(&mut hex, "{:02X}", byte);
                }
                serde_json::Value::String(hex)
            }
        }
    }
}

/// Exact comparison between `i64` and `f64` without losing precision near `2^53`.
pub fn cmp_i64_f64(i: i64, f: f64) -> Ordering {
    if f.is_nan() {
        return Ordering::Greater;
    }
    if f < -9_223_372_036_854_775_808.0 {
        return Ordering::Greater;
    }
    // 2^63 as f64 is exact: 9223372036854775808.0, which is strictly greater than i64::MAX.
    if f >= 9_223_372_036_854_775_808.0 {
        return Ordering::Less;
    }
    let f_trunc = f.trunc();
    // SAFETY of cast: -2^63 <= f_trunc <= 2^63 - 1024, fits in i64 exactly.
    let f_int = f_trunc as i64;
    match i.cmp(&f_int) {
        Ordering::Less => Ordering::Less,
        Ordering::Greater => Ordering::Greater,
        Ordering::Equal => {
            let frac = f - f_trunc;
            if frac > 0.0 {
                Ordering::Less
            } else if frac < 0.0 {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        }
    }
}

/// Format an `f64` matching SQLite 3.53.3 output formatting.
pub fn format_sqlite_real(val: f64) -> String {
    if val.is_nan() {
        return String::new();
    }
    if val.is_infinite() {
        return if val.is_sign_positive() {
            "Inf".to_string()
        } else {
            "-Inf".to_string()
        };
    }
    let normalized = if val == 0.0 { 0.0 } else { val };
    let abs = normalized.abs();
    if abs != 0.0 && !(1.0e-4..1.0e15).contains(&abs) {
        let s = format!("{:e}", normalized);
        if let Some((mantissa, exp)) = s.split_once('e') {
            let mantissa_formatted = if mantissa.contains('.') {
                mantissa.to_string()
            } else {
                format!("{}.0", mantissa)
            };
            let exp_val: i32 = exp.parse().unwrap_or(0);
            let exp_sign = if exp_val >= 0 { "+" } else { "-" };
            let exp_abs = exp_val.unsigned_abs();
            return format!("{}e{}{:02}", mantissa_formatted, exp_sign, exp_abs);
        }
    }
    let s = normalized.to_string();
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{}.0", s)
    }
}

/// A single result row.
#[derive(Debug, Clone, PartialEq)]
pub struct Row {
    pub values: Vec<Value>,
}

impl Row {
    pub fn new(values: Vec<Value>) -> Self {
        Self { values }
    }

    pub fn to_pipe_line(&self) -> String {
        let parts: Vec<String> = self.values.iter().map(Value::to_sqlite_display).collect();
        parts.join("|")
    }
}

/// Result of executing a SQL statement.
#[derive(Debug, Clone, PartialEq)]
pub struct QueryResult {
    pub columns: Vec<String>,
    pub rows: Vec<Row>,
    pub rows_affected: usize,
}

impl QueryResult {
    pub fn empty(rows_affected: usize) -> Self {
        Self {
            columns: Vec::new(),
            rows: Vec::new(),
            rows_affected,
        }
    }

    pub fn to_json_rows(&self) -> Vec<serde_json::Value> {
        let mut out = Vec::with_capacity(self.rows.len());
        for row in &self.rows {
            let mut map = serde_json::Map::new();
            for (idx, val) in row.values.iter().enumerate() {
                let col_name = self
                    .columns
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| format!("col_{}", idx));
                map.insert(col_name, val.to_json_value());
            }
            out.push(serde_json::Value::Object(map));
        }
        out
    }
}

/// Serializable summary of an execution result for CLI JSON output.
#[derive(Debug, Clone, Serialize)]
pub struct JsonQueryOutput {
    pub columns: Vec<String>,
    pub rows: Vec<serde_json::Value>,
    pub rows_affected: usize,
}

impl From<&QueryResult> for JsonQueryOutput {
    fn from(res: &QueryResult) -> Self {
        Self {
            columns: res.columns.clone(),
            rows: res.to_json_rows(),
            rows_affected: res.rows_affected,
        }
    }
}
