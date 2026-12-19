#![forbid(unsafe_code)]
//! Zero-SQL-logic `.npkg` packager and dumb VFS `.npkg` runner for the 100% pure Noble SSA
//! (`.nssa`) SQLite3 engine.
//!
//! Architecture boundary (strictly enforced):
//! - **ZERO SQL lexing/parsing/planning in Rust** (`kernels/sqlite/sql_parser_vdbe.nssa` owns 100%).
//! - **ZERO B-tree/page/record/varint logic in Rust** (`kernels/sqlite/sql_pager_btree.nssa` owns 100%).
//! - **ZERO WAL header/frame/salt/checksum/recovery logic in Rust** (`kernels/sqlite/sql_wal_engine.nssa` owns 100%).
//! - `npkg_builder` compiles the 3 pure `.nssa` engine modules (`x86_64` + `wasm32`) and bundles
//!   the 4 triple-kernel-proved x86-64/AVX-512 superopt leaves into a real fat multi-arch `.npkg`
//!   container verified by both `noble_pack` and `noble_verify_core`.
//! - `npkg_vfs_runner` verifies an `.npkg` fail-closed, extracts its verified `.nssa` x86-64
//!   machine code, executes it via a tiny `PROT_NONE`-flanked `RX` C11 trampoline, and flushes
//!   raw `.db` / `-wal` arena bytes to disk via `std::fs`.

pub mod npkg_builder;
pub mod npkg_vfs_runner;

use std::fmt;
use std::path::{Path, PathBuf};

/// Canonical package name stamped into `noble-sqlite.npkg` metadata.
pub const SQLITE_NPKG_PACKAGE_NAME: &str = "noble-sqlite-pure-nssa";

/// Relative paths of the 3 pure `.nssa` SQLite engine modules in the repository.
pub const NSSA_PARSER_REL_PATH: &str = "kernels/sqlite/sql_parser_vdbe.nssa";
pub const NSSA_PAGER_REL_PATH: &str = "kernels/sqlite/sql_pager_btree.nssa";
pub const NSSA_WAL_REL_PATH: &str = "kernels/sqlite/sql_wal_engine.nssa";

/// Canonical exported symbol names for the 3 pure `.nssa` SQLite engine modules.
pub const SYM_SQL_PARSE_TO_VDBE: &str = "sql_parse_to_vdbe";
pub const SYM_SQL_PAGER_BTREE_EXEC: &str = "sql_pager_btree_exec";
pub const SYM_SQL_WAL_ENGINE_EXEC: &str = "sql_wal_engine_exec";

/// Canonical exported symbol names for the 4 triple-kernel-proved x86-64/AVX-512 leaves.
pub const SYM_SQL_FILTER_SUM_AVX512: &str = "sql_filter_sum_avx512";
pub const SYM_SQL_BTREE_BSEARCH_X86: &str = "sql_btree_bsearch_x86";
pub const SYM_SQL_VARINT_BATCH_X86: &str = "sql_varint_batch_x86";
pub const SYM_SQL_WAL_CHECKSUM_X86: &str = "sql_wal_checksum_x86";

/// Fixed linear arena sizes matching the `@pre` contracts of the 3 pure `.nssa` modules.
pub const DB_ARENA_BYTES: usize = 524_288;
pub const WAL_ARENA_BYTES: usize = 262_144;
pub const SQL_INPUT_MAX_BYTES: usize = 4_096;
pub const VDBE_OUT_BYTES: usize = 1_024;
pub const PAGER_IO_BYTES: usize = 256;

/// Canonical Lean proof module path for the 4 triple-kernel-proved superopt leaves.
pub const SUPEROPT_LEAVES_LEAN_PROOF: &str =
    "verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean";

/// Structured fail-closed error type for `.npkg` packaging, verification, and VFS execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NpkgSqliteError {
    Io(String),
    CompileNssa(String),
    EmitWasm(String),
    PackNpkg(String),
    VerifyNpkg(String),
    SymbolMissing(String),
    SymbolDigestMismatch {
        symbol: String,
        expected: String,
        actual: String,
    },
    Toolchain(String),
    RunnerExec {
        code: &'static str,
        message: String,
    },
    SqlEngineError {
        nssa_rc: i64,
        message: String,
    },
}

impl NpkgSqliteError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Io(_) => "E_NPKG_SQLITE_IO",
            Self::CompileNssa(_) => "E_NPKG_SQLITE_COMPILE_NSSA",
            Self::EmitWasm(_) => "E_NPKG_SQLITE_EMIT_WASM",
            Self::PackNpkg(_) => "E_NPKG_SQLITE_PACK",
            Self::VerifyNpkg(_) => "E_NPKG_SQLITE_VERIFY",
            Self::SymbolMissing(_) => "E_NPKG_SQLITE_SYMBOL_MISSING",
            Self::SymbolDigestMismatch {
                symbol: _,
                expected: _,
                actual: _,
            } => "E_NPKG_SQLITE_SYMBOL_DIGEST",
            Self::Toolchain(_) => "E_NPKG_SQLITE_TOOLCHAIN",
            Self::RunnerExec { code, message: _ } => code,
            Self::SqlEngineError {
                nssa_rc: _,
                message: _,
            } => "E_NPKG_SQLITE_NSSA_RC",
        }
    }
}

impl fmt::Display for NpkgSqliteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(m) => write!(f, "{}: {m}", self.code()),
            Self::CompileNssa(m) => write!(f, "{}: {m}", self.code()),
            Self::EmitWasm(m) => write!(f, "{}: {m}", self.code()),
            Self::PackNpkg(m) => write!(f, "{}: {m}", self.code()),
            Self::VerifyNpkg(m) => write!(f, "{}: {m}", self.code()),
            Self::SymbolMissing(s) => write!(f, "{}: required symbol `{s}` missing", self.code()),
            Self::SymbolDigestMismatch {
                symbol,
                expected,
                actual,
            } => write!(
                f,
                "{}: symbol `{symbol}` BLAKE3 mismatch (expected {expected}, actual {actual})",
                self.code()
            ),
            Self::Toolchain(m) => write!(f, "{}: {m}", self.code()),
            Self::RunnerExec { code, message } => write!(f, "{code}: {message}"),
            Self::SqlEngineError { nssa_rc, message } => {
                write!(f, "{}: nssa_rc={nssa_rc}: {message}", self.code())
            }
        }
    }
}

impl std::error::Error for NpkgSqliteError {}

/// Resolve the canonical repository root from `CARGO_MANIFEST_DIR` (`tools/noble-sqlite`).
pub fn default_repo_root() -> Result<PathBuf, NpkgSqliteError> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .map_err(|e| NpkgSqliteError::Io(format!("failed to resolve repo root: {e}")))
}

/// Companion WAL path (`<db_path>-wal`) matching official SQLite3 naming.
pub fn wal_path_for(db_path: &Path) -> PathBuf {
    let mut os = db_path.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

pub use npkg_builder::{
    build_sqlite_npkg, build_sqlite_npkg_from_repo, pack_sqlite_npkg_to_file, BuiltSqliteNpkg,
    SqliteNpkgManifest, SqliteNpkgSliceRecord, SqliteNpkgSymbolRecord,
};
pub use npkg_vfs_runner::{
    inspect_npkg_bytes, load_and_verify_npkg_bytes, load_and_verify_npkg_file,
    NpkgInspectionReport, NpkgRunOptions, NpkgRunOutput, NpkgStatementResult, NpkgVfsRunner,
    VerifiedSqliteNpkgHandle,
};
