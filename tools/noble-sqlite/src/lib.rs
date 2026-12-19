#![forbid(unsafe_code)]
//! Zero-SQL-logic `.npkg` v3 packager, `.unpkg` dev packager, 4-layer CA store bridge,
//! and dumb VFS runner for the 100% pure Noble SSA (`.nssa`) SQLite3 engine.
//!
//! Architecture boundary (strictly enforced):
//! - **ZERO SQL lexing/parsing/planning in Rust or C** (`kernels/sqlite/sql_parser_vdbe.nssa` owns 100%).
//! - **ZERO B-tree/page/record/varint logic in Rust or C** (`kernels/sqlite/sql_pager_btree.nssa` owns 100%).
//! - **ZERO WAL header/frame/salt/checksum/recovery logic in Rust or C** (`kernels/sqlite/sql_wal_engine.nssa` owns 100%).
//! - **ZERO VDBE opcode dispatch loop in Rust or C** (`kernels/sqlite/sql_vdbe_root.nssa` owns 100%,
//!   linked via `call_sw` into ONE `54,515 B` binary `sql_vdbe_root_exec`).
//! - `npkg_builder` builds REAL proof-carrying `.npkg` v3 containers (`NPKG\x03\x00\x00\x00`) with
//!   embedded `NLD1` Lean 4.35 proof deltas + SP 800-208 LMS signatures verified by
//!   `noble_witness_check::npkg_v3::verify_npkg_v3_with_lms_bound` (`spec_verified = true`,
//!   `spec_verified = true`, `admitted = true`, `statement_bound = true`, `live_replayed = true`), failing closed with `E_NPKG_PROOF_REQUIRED` if proof
//!   inputs are omitted, and builds explicit `.unpkg` (`UNPK\x01\x00\x00\x00`, `admitted = false`)
//!   containers via `pack-unpkg`.
//! - `npkg_vfs_runner` verifies `.npkg` v3 fail-closed via `#![no_std]` `NoStdLeanKernel` CIC replay
//!   (or explicit `.unpkg` in unverified dev mode ONLY), maps the SINGLE `sql_vdbe_root_exec`
//!   binary onto `PROT_NONE`-flanked `RX` pages, copies raw `.db` / `-wal` / SQL ASCII bytes into
//!   the 1 MiB `%world` arena, calls `sql_vdbe_root_exec(world, io, op, arg)` directly, and
//!   flushes dirty `.db` / `-wal` bytes back to disk via dumb OS `read`/`write`/`fsync`.
//! - `ca_store_bridge` integrates with Noble's 4-layer Content-Addressed Store
//!   (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`), demonstrating pinned resolution,
//!   early-cutoff cache hits, verified hot-swaps, and `noble-content-store/v1` `store/index.json`
//!   export compatible with `https://noble-lang.org/explorer/`.

pub mod ca_store_bridge;
pub mod compat_report;
pub mod npkg_builder;
pub mod npkg_vfs_runner;

use std::fmt;
use std::path::{Path, PathBuf};

/// Canonical package name stamped into `noble-sqlite.npkg` v3 and `.unpkg` metadata.
pub const SQLITE_NPKG_PACKAGE_NAME: &str = "noble-sqlite-pure-nssa";

/// Relative paths of the 4 pure `.nssa` SQLite engine modules in the repository.
pub const NSSA_VDBE_ROOT_REL_PATH: &str = "kernels/sqlite/sql_vdbe_root.nssa";
pub const NSSA_PARSER_REL_PATH: &str = "kernels/sqlite/sql_parser_vdbe.nssa";
pub const NSSA_PAGER_REL_PATH: &str = "kernels/sqlite/sql_pager_btree.nssa";
pub const NSSA_WAL_REL_PATH: &str = "kernels/sqlite/sql_wal_engine.nssa";

/// Canonical exported symbol name for the unified linked pure `.nssa` SQLite VDBE root engine.
pub const SYM_SQL_VDBE_ROOT_EXEC: &str = "sql_vdbe_root_exec";

/// Canonical exported symbol names for the 3 pinned `call_sw` pure `.nssa` engine callees.
pub const SYM_SQL_PARSE_TO_VDBE: &str = "sql_parse_to_vdbe";
pub const SYM_SQL_PAGER_BTREE_EXEC: &str = "sql_pager_btree_exec";
pub const SYM_SQL_WAL_ENGINE_EXEC: &str = "sql_wal_engine_exec";

/// Canonical exported symbol names for the 4 triple-kernel-proved x86-64/AVX-512 superopt leaves.
pub const SYM_SQL_FILTER_SUM_AVX512: &str = "sql_filter_sum_avx512";
pub const SYM_SQL_BTREE_BSEARCH_X86: &str = "sql_btree_bsearch_x86";
pub const SYM_SQL_VARINT_BATCH_X86: &str = "sql_varint_batch_x86";
pub const SYM_SQL_WAL_CHECKSUM_X86: &str = "sql_wal_checksum_x86";

/// Fixed linear arena geometry matching the `@pre` contract of `sql_vdbe_root_exec` (`1 MiB`).
pub const WORLD_ARENA_BYTES: usize = 1_048_576;
pub const DB_ARENA_BYTES: usize = 524_288;
pub const WAL_ARENA_BYTES: usize = 262_144;
pub const WAL_ARENA_OFFSET: usize = 524_288;
pub const SQL_ARENA_OFFSET: usize = 786_432;
pub const SQL_INPUT_MAX_BYTES: usize = 4_096;
pub const VDBE_OUT_BYTES: usize = 1_024;
pub const PAGER_IO_BYTES: usize = 256;
pub const ROOT_IO_BYTES: usize = 256;

/// Verified composed inclusive nested stack bound (`2,416 + 3,808 + 256 = 6,480 B < 16,384 B`).
pub const SQL_VDBE_ROOT_FRAME_BYTES: u32 = 2_416;
pub const SQL_VDBE_ROOT_MAX_CALLEE_FRAME_BYTES: u32 = 3_808;
pub const SQL_VDBE_ROOT_CALL_OVERHEAD_BYTES: u32 = 256;
pub const SQL_VDBE_ROOT_PEAK_STACK_BYTES: u32 = 6_480;
pub const SQL_VDBE_ROOT_STACK_WINDOW_BYTES: u32 = 16_384;
pub const SQL_VDBE_ROOT_LINKED_BYTES: usize = 54_515;
pub const SQL_VDBE_ROOT_RAW_BLAKE3: &str =
    "948c831e3b28924770aa2cfa9f11788c9b50c8e0b15ebd1673c1d96523b3b237";

/// Canonical Lean 4.35 proof modules for the composed VDBE root and 4 superopt leaves.
pub const COMPOSED_VDBE_ROOT_LEAN_PROOF: &str =
    "verification/gpu-lower/proofs/NobleSqliteComposedNpkgV3Proof.lean";
pub const SUPEROPT_LEAVES_LEAN_PROOF: &str =
    "verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean";

/// Canonical Lean 4.35 theorem target roots (`<= 63 B` for `NPTB`) embedded as real `NLD1` proof deltas in `.npkg` v3.
pub const TARGET_ROOT_VDBE_ROOT: &str = "noble_sqlite_vdbe_root_composed_cert";
pub const TARGET_ROOT_LEAF_FILTER_SUM: &str = "noble_sqlite_leaf_filter_sum_cert";
pub const TARGET_ROOT_LEAF_BTREE_BSEARCH: &str = "noble_sqlite_leaf_btree_bsearch_cert";
pub const TARGET_ROOT_LEAF_VARINT_BATCH: &str = "noble_sqlite_leaf_varint_batch_cert";
pub const TARGET_ROOT_LEAF_WAL_CHECKSUM: &str = "noble_sqlite_leaf_wal_checksum_cert";

/// Structured fail-closed error type for `.npkg` v3 / `.unpkg` packaging, verification,
/// CA store operations, and VFS execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NpkgSqliteError {
    Io(String),
    CompileNssa(String),
    EmitWasm(String),
    LeanExport(String),
    ProofRequired(String),
    UnpkgNotNpkg(String),
    PackNpkg(String),
    VerifyNpkg(String),
    CaStore {
        code: &'static str,
        message: String,
    },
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
            Self::LeanExport(_) => "E_NPKG_SQLITE_LEAN_EXPORT",
            Self::ProofRequired(_) => noble_pack::unpkg::E_NPKG_PROOF_REQUIRED,
            Self::UnpkgNotNpkg(_) => noble_pack::unpkg::E_UNPKG_NOT_NPKG,
            Self::PackNpkg(_) => "E_NPKG_SQLITE_PACK",
            Self::VerifyNpkg(_) => "E_NPKG_SQLITE_VERIFY",
            Self::CaStore { code, message: _ } => code,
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
            Self::Io(m)
            | Self::CompileNssa(m)
            | Self::EmitWasm(m)
            | Self::LeanExport(m)
            | Self::ProofRequired(m)
            | Self::UnpkgNotNpkg(m)
            | Self::PackNpkg(m)
            | Self::VerifyNpkg(m)
            | Self::Toolchain(m) => write!(f, "{}: {m}", self.code()),
            Self::CaStore { code, message } => write!(f, "{code}: {message}"),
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

pub use ca_store_bridge::{
    CaPublishMetadata, CaResolutionOutcome, CaStoreSlotEntry, ExportedContentStoreSummary,
    FourLayerSlotKey, HotSwapCandidateRequest, HotSwapReceipt, SqliteCaStore,
    E_CA_STORE_CONTRACT_OR_ABI_MISMATCH, E_CA_STORE_SPEC_ID_MISMATCH, E_CA_STORE_STACK_WIDENED,
    E_CA_STORE_TAMPERED_BLOB, NOBLE_CONTENT_STORE_SCHEMA_V1,
};
pub use npkg_builder::{
    build_sqlite_npkg_v3, build_sqlite_npkg_v3_from_repo, build_sqlite_unpkg,
    build_sqlite_unpkg_from_repo, compile_linked_vdbe_root,
    consumer_expected_sqlite_v3_statements, export_sqlite_v3_proof_bundle,
    export_sqlite_v3_proof_bundle_from_repo, pack_sqlite_npkg_v3_to_file,
    pack_sqlite_unpkg_to_file, BuiltSqliteNpkgV3, BuiltSqliteUnpkg, LinkedVdbeCalleeInfo,
    LinkedVdbeRootArtifact, SqliteLmsSigner, SqliteNpkgManifest, SqliteNpkgSymbolRecord,
    SqliteUnpkgManifest, SqliteV3ProofBundle, SqliteV3ProofHonestyDisclosure,
};
pub use npkg_vfs_runner::{
    inspect_container_bytes, load_and_verify_npkg_v3_bytes, load_and_verify_npkg_v3_file,
    load_unverified_unpkg_bytes_dev_only, load_unverified_unpkg_file_dev_only,
    ContainerInspectionReport, NpkgRunOptions, NpkgRunOutput, NpkgStatementResult, NpkgVfsRunner,
    VerifiedSqliteNpkgV3Handle, VerifiedSymbolBytes, UnverifiedSqliteUnpkgDevHandle,
};
