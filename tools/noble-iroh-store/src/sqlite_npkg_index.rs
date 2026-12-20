#![forbid(unsafe_code)]
//! Dogfood Proof-Carrying NobleSQLite `.npkg` v3 Artifact Cost Index for `noble-iroh-store`.
//!
//! Strictly outside Noble's TCB (`noble-pcc`, `noble-pcc-core`, `noble-witness-check`, `noble-ssa`),
//! yet enforces fail-closed `.npkg` v3 admission BEFORE mapping executable pages:
//! - Opens ONLY from a live `#![no_std]` `NoStdLeanKernel` CIC-replayed & SP 800-208
//!   LMS-authenticated `noble-sqlite.npkg` v3 (statement-bound live replay; `admitted` and
//!   `spec_verified` are honestly `false` because the theorems are not bound to the bytes,
//!   `statement_bound == true`, `live_replayed == true`) via `noble_sqlite`.
//! - Refuses `.unpkg` (`UNPK\x01\x00\x00\x00`) and any 1-bit-tampered `.npkg` v3 fail-closed
//!   BEFORE `mprotect(PROT_READ | PROT_EXEC)`.
//! - Contains ZERO Rust SQL lexing/parsing/B-tree/WAL logic: every SQL statement
//!   (`CREATE TABLE`, `BEGIN`, `INSERT`, `UPDATE`, `DELETE`, `SELECT`, `COMMIT`, `ROLLBACK`,
//!   `PRAGMA integrity_check`) executes strictly inside the verified linked pure `.nssa` binary
//!   `sql_vdbe_root_exec` against `<data_dir>/ca-metrics.db` + `<data_dir>/ca-metrics.db-wal`.

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use noble_sqlite::{
    load_and_verify_npkg_v3_bytes, load_and_verify_npkg_v3_file, wal_path_for, NpkgRunOptions,
    NpkgRunOutput, NpkgSqliteError, NpkgStatementResult, NpkgVfsRunner,
    VerifiedSqliteNpkgV3Handle, SYM_SQL_VDBE_ROOT_EXEC,
};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::BaseEnvCheckpoint;
use serde::Serialize;

use crate::core::{AbiId, Blake3Hex32, CoreError, ImplBundle, VerifiedImplSlot};
use crate::gossip_mesh::GossipMeshNode;

/// Persistent SQLite3 database filename created inside a `noble-iroh-store` node's data dir.
pub const CA_METRICS_DB_FILENAME: &str = "ca-metrics.db";

/// Domain separator for [`DogfoodIndexProvenance::provenance_digest_blake3`].
pub const DOGFOOD_INDEX_PROVENANCE_DOMAIN_SEP: &[u8] =
    b"noble-dogfood-sqlite-index-provenance/v1\0";

/// Minimum signed 64-bit integer literal accepted by `kernels/sqlite/sql_parser_vdbe.nssa`.
pub const SQL_I64_LITERAL_MIN: i64 = -9_223_372_036_854_775_807;
/// Maximum signed 64-bit integer literal accepted by `kernels/sqlite/sql_parser_vdbe.nssa`.
pub const SQL_I64_LITERAL_MAX: i64 = 9_223_372_036_854_775_807;

/// Canonical error code when `.unpkg` is submitted to the fail-closed `.npkg` v3 index loader.
pub const E_DOGFOOD_SQLITE_UNPKG_REJECTED: &str = "E_UNPKG_NOT_NPKG";
/// Canonical error code when an `.npkg` v3 handle lacks full live CIC admission flags.
pub const E_DOGFOOD_SQLITE_UNVERIFIED_NPKG: &str = "E_DOGFOOD_SQLITE_UNVERIFIED_NPKG";
/// Canonical error code when a `step_bound` falls outside the non-negative SQLite `i64` range.
pub const E_DOGFOOD_SQLITE_STEP_BOUND_RANGE: &str = "E_DOGFOOD_SQLITE_STEP_BOUND_RANGE";
/// Canonical error code when a `slot_num` falls outside the supported SQLite `i64` literal range.
pub const E_DOGFOOD_SQLITE_SLOT_NUM_RANGE: &str = "E_DOGFOOD_SQLITE_SLOT_NUM_RANGE";
/// Canonical error code when `PRAGMA integrity_check` does not return `"ok"`.
pub const E_DOGFOOD_SQLITE_INTEGRITY_FAILED: &str = "E_DOGFOOD_SQLITE_INTEGRITY_FAILED";
/// Canonical error code when an update targets an unindexed slot number.
pub const E_DOGFOOD_SQLITE_SLOT_NOT_FOUND: &str = "E_DOGFOOD_SQLITE_SLOT_NOT_FOUND";
/// Canonical error code when a Pareto update does not strictly improve `step_bound`.
pub const E_DOGFOOD_SQLITE_PARETO_REGRESSION: &str = "E_DOGFOOD_SQLITE_PARETO_REGRESSION";
/// Canonical error code when post-`ROLLBACK` verification observes unexpected mutation.
pub const E_DOGFOOD_SQLITE_ROLLBACK_MISMATCH: &str = "E_DOGFOOD_SQLITE_ROLLBACK_MISMATCH";
/// Canonical error code when `sql_vdbe_root_exec` returns an unexpected result shape.
pub const E_DOGFOOD_SQLITE_MALFORMED_RESULT: &str = "E_DOGFOOD_SQLITE_MALFORMED_RESULT";
/// Canonical error code when a range query supplies `min_step_bound > max_step_bound`.
pub const E_DOGFOOD_SQLITE_INVALID_RANGE: &str = "E_DOGFOOD_SQLITE_INVALID_RANGE";
/// Canonical error code for `GossipMeshNode` state query failures.
pub const E_DOGFOOD_SQLITE_GOSSIP_MESH: &str = "E_DOGFOOD_SQLITE_GOSSIP_MESH";
/// Canonical error code for filesystem I/O failures.
pub const E_DOGFOOD_SQLITE_IO: &str = "E_DOGFOOD_SQLITE_IO";

/// Closed fail-closed error enum for [`DogfoodSqliteArtifactIndex`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DogfoodSqliteIndexError {
    UnpkgRejected {
        message: String,
    },
    NpkgVerificationFailed {
        code: &'static str,
        message: String,
    },
    NotAdmitted {
        status: String,
        admitted: bool,
        spec_verified: bool,
        statement_bound: bool,
        live_replayed: bool,
    },
    SlotNumOutOfRange {
        slot_num: i64,
    },
    StepBoundOutOfRange {
        step_bound: u64,
    },
    NegativeStepBound {
        step_bound: i64,
    },
    InvalidRange {
        min_step_bound: i64,
        max_step_bound: i64,
    },
    SqlExecution {
        code: &'static str,
        nssa_rc: Option<i64>,
        message: String,
    },
    IntegrityCheckFailed {
        observed: Option<String>,
    },
    SlotNotFound {
        slot_num: i64,
    },
    ParetoRegressionRejected {
        slot_num: i64,
        current_step_bound: i64,
        candidate_step_bound: i64,
    },
    RollbackVerificationMismatch {
        slot_num: i64,
        expected: Option<i64>,
        actual: Option<i64>,
    },
    MalformedResult {
        context: &'static str,
        detail: String,
    },
    GossipMesh(String),
    Io(String),
}

impl DogfoodSqliteIndexError {
    /// Return the stable canonical error code for this failure.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::UnpkgRejected { message: _ } => E_DOGFOOD_SQLITE_UNPKG_REJECTED,
            Self::NpkgVerificationFailed { code, message: _ } => code,
            Self::NotAdmitted {
                status: _,
                admitted: _,
                spec_verified: _,
                statement_bound: _,
                live_replayed: _,
            } => E_DOGFOOD_SQLITE_UNVERIFIED_NPKG,
            Self::SlotNumOutOfRange { slot_num: _ } => E_DOGFOOD_SQLITE_SLOT_NUM_RANGE,
            Self::StepBoundOutOfRange { step_bound: _ } => E_DOGFOOD_SQLITE_STEP_BOUND_RANGE,
            Self::NegativeStepBound { step_bound: _ } => E_DOGFOOD_SQLITE_STEP_BOUND_RANGE,
            Self::InvalidRange {
                min_step_bound: _,
                max_step_bound: _,
            } => E_DOGFOOD_SQLITE_INVALID_RANGE,
            Self::SqlExecution {
                code,
                nssa_rc: _,
                message: _,
            } => code,
            Self::IntegrityCheckFailed { observed: _ } => E_DOGFOOD_SQLITE_INTEGRITY_FAILED,
            Self::SlotNotFound { slot_num: _ } => E_DOGFOOD_SQLITE_SLOT_NOT_FOUND,
            Self::ParetoRegressionRejected {
                slot_num: _,
                current_step_bound: _,
                candidate_step_bound: _,
            } => E_DOGFOOD_SQLITE_PARETO_REGRESSION,
            Self::RollbackVerificationMismatch {
                slot_num: _,
                expected: _,
                actual: _,
            } => E_DOGFOOD_SQLITE_ROLLBACK_MISMATCH,
            Self::MalformedResult {
                context: _,
                detail: _,
            } => E_DOGFOOD_SQLITE_MALFORMED_RESULT,
            Self::GossipMesh(_) => E_DOGFOOD_SQLITE_GOSSIP_MESH,
            Self::Io(_) => E_DOGFOOD_SQLITE_IO,
        }
    }

    fn from_npkg_open_error(err: NpkgSqliteError) -> Self {
        let code = err.code();
        match err {
            NpkgSqliteError::UnpkgNotNpkg(message) => Self::UnpkgRejected { message },
            NpkgSqliteError::Io(message) => Self::Io(message),
            NpkgSqliteError::VerifyNpkg(message)
            | NpkgSqliteError::ProofRequired(message)
            | NpkgSqliteError::PackNpkg(message)
            | NpkgSqliteError::CompileNssa(message)
            | NpkgSqliteError::EmitWasm(message)
            | NpkgSqliteError::LeanExport(message)
            | NpkgSqliteError::Toolchain(message) => Self::NpkgVerificationFailed { code, message },
            NpkgSqliteError::SymbolMissing(symbol) => Self::NpkgVerificationFailed {
                code,
                message: format!("required symbol `{symbol}` missing in .npkg v3"),
            },
            NpkgSqliteError::SymbolDigestMismatch {
                symbol,
                expected,
                actual,
            } => Self::NpkgVerificationFailed {
                code,
                message: format!(
                    "symbol `{symbol}` digest mismatch (expected {expected}, actual {actual})"
                ),
            },
            NpkgSqliteError::CaStore {
                code: ca_code,
                message,
            } => Self::NpkgVerificationFailed {
                code: ca_code,
                message,
            },
            NpkgSqliteError::RunnerExec {
                code: run_code,
                message,
            } => Self::SqlExecution {
                code: run_code,
                nssa_rc: None,
                message,
            },
            NpkgSqliteError::SqlEngineError { nssa_rc, message } => Self::SqlExecution {
                code,
                nssa_rc: Some(nssa_rc),
                message,
            },
        }
    }

    fn from_sql_exec_error(err: NpkgSqliteError) -> Self {
        let code = err.code();
        match err {
            NpkgSqliteError::SqlEngineError { nssa_rc, message } => Self::SqlExecution {
                code,
                nssa_rc: Some(nssa_rc),
                message,
            },
            NpkgSqliteError::RunnerExec {
                code: run_code,
                message,
            } => Self::SqlExecution {
                code: run_code,
                nssa_rc: None,
                message,
            },
            NpkgSqliteError::Io(message) => Self::Io(message),
            NpkgSqliteError::UnpkgNotNpkg(message) => Self::UnpkgRejected { message },
            NpkgSqliteError::CompileNssa(message)
            | NpkgSqliteError::EmitWasm(message)
            | NpkgSqliteError::LeanExport(message)
            | NpkgSqliteError::ProofRequired(message)
            | NpkgSqliteError::PackNpkg(message)
            | NpkgSqliteError::VerifyNpkg(message)
            | NpkgSqliteError::Toolchain(message) => Self::SqlExecution {
                code,
                nssa_rc: None,
                message,
            },
            NpkgSqliteError::CaStore {
                code: ca_code,
                message,
            } => Self::SqlExecution {
                code: ca_code,
                nssa_rc: None,
                message,
            },
            NpkgSqliteError::SymbolMissing(symbol) => Self::SqlExecution {
                code,
                nssa_rc: None,
                message: format!("missing symbol `{symbol}`"),
            },
            NpkgSqliteError::SymbolDigestMismatch {
                symbol,
                expected,
                actual,
            } => Self::SqlExecution {
                code,
                nssa_rc: None,
                message: format!(
                    "symbol `{symbol}` digest mismatch (expected {expected}, actual {actual})"
                ),
            },
        }
    }

    fn from_core_error(err: CoreError) -> Self {
        Self::GossipMesh(err.to_string())
    }
}

impl fmt::Display for DogfoodSqliteIndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnpkgRejected { message } => write!(f, "{}: {message}", self.code()),
            Self::NpkgVerificationFailed { code, message } => write!(f, "{code}: {message}"),
            Self::NotAdmitted {
                status,
                admitted,
                spec_verified,
                statement_bound,
                live_replayed,
            } => write!(
                f,
                "{}: unadmitted .npkg v3 (status={status}, admitted={admitted}, spec_verified={spec_verified}, statement_bound={statement_bound}, live_replayed={live_replayed})",
                self.code()
            ),
            Self::SlotNumOutOfRange { slot_num } => write!(
                f,
                "{}: slot_num {slot_num} outside [{SQL_I64_LITERAL_MIN}, {SQL_I64_LITERAL_MAX}]",
                self.code()
            ),
            Self::StepBoundOutOfRange { step_bound } => write!(
                f,
                "{}: step_bound {step_bound} exceeds SQLite i64 max {SQL_I64_LITERAL_MAX}",
                self.code()
            ),
            Self::NegativeStepBound { step_bound } => write!(
                f,
                "{}: step_bound {step_bound} must be non-negative",
                self.code()
            ),
            Self::InvalidRange {
                min_step_bound,
                max_step_bound,
            } => write!(
                f,
                "{}: invalid range [{min_step_bound}, {max_step_bound}]",
                self.code()
            ),
            Self::SqlExecution {
                code,
                nssa_rc,
                message,
            } => match nssa_rc {
                Some(rc) => write!(f, "{code} (nssa_rc={rc}): {message}"),
                None => write!(f, "{code}: {message}"),
            },
            Self::IntegrityCheckFailed { observed } => write!(
                f,
                "{}: PRAGMA integrity_check did not return \"ok\" (observed={observed:?})",
                self.code()
            ),
            Self::SlotNotFound { slot_num } => write!(
                f,
                "{}: slot_num {slot_num} not indexed in ca-metrics.db",
                self.code()
            ),
            Self::ParetoRegressionRejected {
                slot_num,
                current_step_bound,
                candidate_step_bound,
            } => write!(
                f,
                "{}: rejected Pareto regression for slot {slot_num} (current={current_step_bound}, candidate={candidate_step_bound}); transaction rolled back",
                self.code()
            ),
            Self::RollbackVerificationMismatch {
                slot_num,
                expected,
                actual,
            } => write!(
                f,
                "{}: post-ROLLBACK state mismatch for slot {slot_num} (expected={expected:?}, actual={actual:?})",
                self.code()
            ),
            Self::MalformedResult { context, detail } => {
                write!(f, "{}: malformed SQL result in {context}: {detail}", self.code())
            }
            Self::GossipMesh(message) => write!(f, "{}: {message}", self.code()),
            Self::Io(message) => write!(f, "{}: {message}", self.code()),
        }
    }
}

impl std::error::Error for DogfoodSqliteIndexError {}

/// Immutable provenance witness binding an opened [`DogfoodSqliteArtifactIndex`] to the
/// live `#![no_std]` `NoStdLeanKernel` CIC-replayed `noble-sqlite.npkg` v3 container.
///
/// Intentionally does NOT derive `Deserialize` and can only be constructed from a live-replayed
/// [`VerifiedSqliteNpkgV3Handle`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DogfoodIndexProvenance {
    npkg_blake3: String,
    header_blake3: String,
    proof_table_blake3: String,
    base_closure_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    vdbe_root_symbol: String,
    vdbe_root_bytes: usize,
    vdbe_root_blake3: String,
    admitted: bool,
    spec_verified: bool,
    statement_bound: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    nostd_cic_replay_ms: u64,
    provenance_digest_blake3: String,
}

impl DogfoodIndexProvenance {
    fn from_verified_handle(
        handle: &VerifiedSqliteNpkgV3Handle,
    ) -> Result<Self, DogfoodSqliteIndexError> {
        let witness = handle.witness();
        // Statement-bound live replay is the gate. The SQLite theorems are not bound to the
        // symbols' bytes (audit C1/C2), so `admitted`/`spec_verified` are recorded as reported
        // (`false`) rather than required.
        if !handle.statement_bound() || !witness.live_replayed() {
            return Err(DogfoodSqliteIndexError::NotAdmitted {
                status: witness.status().to_string(),
                admitted: handle.admitted(),
                spec_verified: handle.spec_verified(),
                statement_bound: handle.statement_bound(),
                live_replayed: witness.live_replayed(),
            });
        }
        let vdbe_root = handle.vdbe_root_x86();
        if vdbe_root.name() != SYM_SQL_VDBE_ROOT_EXEC {
            return Err(DogfoodSqliteIndexError::NpkgVerificationFailed {
                code: E_DOGFOOD_SQLITE_UNVERIFIED_NPKG,
                message: format!(
                    "expected `{SYM_SQL_VDBE_ROOT_EXEC}`, found `{}`",
                    vdbe_root.name()
                ),
            });
        }

        let mut prov = Self {
            npkg_blake3: handle.npkg_blake3().to_string(),
            header_blake3: handle.header_blake3().to_string(),
            proof_table_blake3: handle.proof_table_blake3().to_string(),
            base_closure_blake3: handle.base_closure_blake3().to_string(),
            spec_id: handle.spec_id().to_string(),
            contract_id: handle.contract_id().to_string(),
            abi_id: handle.abi_id().to_string(),
            artifact_blake3: handle.artifact_blake3().to_string(),
            exec_text_blake3: handle.exec_text_blake3().to_string(),
            vdbe_root_symbol: vdbe_root.name().to_string(),
            vdbe_root_bytes: vdbe_root.bytes().len(),
            vdbe_root_blake3: vdbe_root.text_blake3().to_string(),
            admitted: handle.admitted(),
            spec_verified: handle.spec_verified(),
            statement_bound: handle.statement_bound(),
            live_replayed: witness.live_replayed(),
            independent_kernel_verified: handle.independent_kernel_verified(),
            nostd_cic_replay_ms: handle.nostd_cic_replay_ms(),
            provenance_digest_blake3: String::new(),
        };
        prov.provenance_digest_blake3 = prov.compute_digest();
        Ok(prov)
    }

    /// Recompute the domain-separated BLAKE3 digest across EVERY field (ZERO `..` wildcards).
    #[must_use]
    pub fn compute_digest(&self) -> String {
        let Self {
            npkg_blake3,
            header_blake3,
            proof_table_blake3,
            base_closure_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            vdbe_root_symbol,
            vdbe_root_bytes,
            vdbe_root_blake3,
            admitted,
            spec_verified,
            statement_bound,
            live_replayed,
            independent_kernel_verified,
            nostd_cic_replay_ms,
            provenance_digest_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(DOGFOOD_INDEX_PROVENANCE_DOMAIN_SEP);
        update_len_prefixed(&mut h, npkg_blake3.as_bytes());
        update_len_prefixed(&mut h, header_blake3.as_bytes());
        update_len_prefixed(&mut h, proof_table_blake3.as_bytes());
        update_len_prefixed(&mut h, base_closure_blake3.as_bytes());
        update_len_prefixed(&mut h, spec_id.as_bytes());
        update_len_prefixed(&mut h, contract_id.as_bytes());
        update_len_prefixed(&mut h, abi_id.as_bytes());
        update_len_prefixed(&mut h, artifact_blake3.as_bytes());
        update_len_prefixed(&mut h, exec_text_blake3.as_bytes());
        update_len_prefixed(&mut h, vdbe_root_symbol.as_bytes());
        h.update(&(*vdbe_root_bytes as u64).to_le_bytes());
        update_len_prefixed(&mut h, vdbe_root_blake3.as_bytes());
        h.update(&[
            u8::from(*admitted),
            u8::from(*spec_verified),
            u8::from(*statement_bound),
            u8::from(*live_replayed),
            u8::from(*independent_kernel_verified),
        ]);
        h.update(&nostd_cic_replay_ms.to_le_bytes());
        h.finalize().to_hex().to_string()
    }

    #[must_use]
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    #[must_use]
    pub fn header_blake3(&self) -> &str {
        &self.header_blake3
    }

    #[must_use]
    pub fn proof_table_blake3(&self) -> &str {
        &self.proof_table_blake3
    }

    #[must_use]
    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    #[must_use]
    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    #[must_use]
    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }

    #[must_use]
    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    #[must_use]
    pub fn exec_text_blake3(&self) -> &str {
        &self.exec_text_blake3
    }

    #[must_use]
    pub fn vdbe_root_symbol(&self) -> &str {
        &self.vdbe_root_symbol
    }

    #[must_use]
    pub const fn vdbe_root_bytes(&self) -> usize {
        self.vdbe_root_bytes
    }

    #[must_use]
    pub fn vdbe_root_blake3(&self) -> &str {
        &self.vdbe_root_blake3
    }

    #[must_use]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    #[must_use]
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }

    #[must_use]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[must_use]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }

    #[must_use]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }

    #[must_use]
    pub const fn nostd_cic_replay_ms(&self) -> u64 {
        self.nostd_cic_replay_ms
    }

    #[must_use]
    pub fn provenance_digest_blake3(&self) -> &str {
        &self.provenance_digest_blake3
    }
}

/// Aggregate cost statistics returned directly from `sql_vdbe_root_exec`
/// (`SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items ...`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SlotCostAggregate {
    pub count: i64,
    pub sum_step_bound: Option<i64>,
    pub min_step_bound: Option<i64>,
    pub max_step_bound: Option<i64>,
    pub vdbe_calls: u64,
}

/// Receipt proving a rejected admission/upgrade transaction was cleanly rolled back via
/// `BEGIN .. INSERT/UPDATE .. ROLLBACK` inside `sql_vdbe_root_exec`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RollbackReceipt {
    pub slot_num: i64,
    pub candidate_step_bound: i64,
    pub preserved_step_bound: Option<i64>,
    pub integrity_status: String,
    pub vdbe_calls: u64,
}

/// Report emitted by `PRAGMA integrity_check` executed strictly inside `sql_vdbe_root_exec`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DogfoodIntegrityReport {
    pub db_path: PathBuf,
    pub wal_path: PathBuf,
    pub integrity_status: String,
    pub db_pages: u32,
    pub db_file_bytes: usize,
    pub wal_file_bytes: usize,
    pub wal_committed_frames: u64,
    pub vdbe_calls: u64,
    pub spec_verified: bool,
}

/// Closed outcome enum from indexing an admitted [`VerifiedImplSlot`] into `ca-metrics.db`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DogfoodSyncOutcome {
    InsertedInitial {
        slot_num: i64,
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        step_bound: i64,
        vdbe_calls: u64,
    },
    UpdatedPareto {
        slot_num: i64,
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        previous_step_bound: i64,
        new_step_bound: i64,
        vdbe_calls: u64,
    },
    Unchanged {
        slot_num: i64,
        abi_id: AbiId,
        artifact_blake3: Blake3Hex32,
        step_bound: i64,
        vdbe_calls: u64,
    },
    RolledBackParetoRegression {
        slot_num: i64,
        abi_id: AbiId,
        kept_step_bound: i64,
        rejected_step_bound: i64,
        vdbe_calls: u64,
    },
}

/// Deterministic positive SQLite rowid (`1..=i64::MAX`) derived from an [`AbiId`] digest.
#[must_use]
pub fn slot_num_for_abi(abi_id: &AbiId) -> i64 {
    let bytes = abi_id.as_digest().as_bytes();
    let raw = u64::from_be_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    // Mask to 62 bits and add 1 so result is strictly in 1..=2^62 (within SQL_I64_LITERAL_MAX).
    let masked = (raw & 0x3fff_ffff_ffff_ffff).saturating_add(1);
    i64::try_from(masked).expect("62-bit positive integer always fits in i64")
}

/// Convert an unsigned `u64` step bound into a validated non-negative SQLite `i64`.
pub fn step_bound_to_sql_i64(step_bound: u64) -> Result<i64, DogfoodSqliteIndexError> {
    let max_u64 = u64::try_from(SQL_I64_LITERAL_MAX).expect("positive SQL_I64_LITERAL_MAX");
    if step_bound > max_u64 {
        return Err(DogfoodSqliteIndexError::StepBoundOutOfRange { step_bound });
    }
    i64::try_from(step_bound).map_err(|_| DogfoodSqliteIndexError::StepBoundOutOfRange {
        step_bound,
    })
}

/// Persistent Content-Addressed Store Artifact Cost/Step-Bound Index backed strictly by
/// our CIC-replayed Pure `.nssa` `noble-sqlite.npkg` v3 (`sql_vdbe_root_exec`).
///
/// Stores `slot_num: i64 -> step_bound: i64` rows inside `<data_dir>/ca-metrics.db`
/// (with crash-safe WAL `<data_dir>/ca-metrics.db-wal`) using ZERO Rust SQL logic.
pub struct DogfoodSqliteArtifactIndex {
    data_dir: PathBuf,
    db_path: PathBuf,
    wal_path: PathBuf,
    provenance: DogfoodIndexProvenance,
    runner: NpkgVfsRunner,
    run_opts: NpkgRunOptions,
    total_vdbe_root_calls: u64,
}

impl DogfoodSqliteArtifactIndex {
    /// Open (or create/WAL-recover) `<data_dir>/ca-metrics.db` from an `.npkg` v3 file on disk.
    ///
    /// Runs live `#![no_std]` `NoStdLeanKernel` CIC replay + SP 800-208 LMS verification via
    /// `load_and_verify_npkg_v3_file` BEFORE mapping executable pages. Rejects `.unpkg`
    /// (`E_UNPKG_NOT_NPKG`) and any 1-bit tamper fail-closed!
    pub fn open_from_npkg_v3_file(
        data_dir: impl AsRef<Path>,
        npkg_path: &Path,
    ) -> Result<Self, DogfoodSqliteIndexError> {
        let handle = load_and_verify_npkg_v3_file(npkg_path)
            .map_err(DogfoodSqliteIndexError::from_npkg_open_error)?;
        Self::open_from_verified_handle(data_dir, handle)
    }

    /// Open (or create/WAL-recover) `<data_dir>/ca-metrics.db` from raw `.npkg` v3 bytes.
    ///
    /// Runs live `#![no_std]` `NoStdLeanKernel` CIC replay + SP 800-208 LMS verification via
    /// `load_and_verify_npkg_v3_bytes` BEFORE mapping executable pages. Rejects `.unpkg`
    /// (`E_UNPKG_NOT_NPKG`) and any 1-bit tamper fail-closed!
    pub fn open_from_npkg_v3_bytes(
        data_dir: impl AsRef<Path>,
        npkg_bytes: &[u8],
        lms_pubkey: &LmsPublicKey,
        lms_signature: &LmsSignature,
        base_checkpoint: &BaseEnvCheckpoint,
    ) -> Result<Self, DogfoodSqliteIndexError> {
        let handle = load_and_verify_npkg_v3_bytes(
            npkg_bytes,
            lms_pubkey,
            lms_signature,
            base_checkpoint,
            None,
        )
        .map_err(DogfoodSqliteIndexError::from_npkg_open_error)?;
        Self::open_from_verified_handle(data_dir, handle)
    }

    /// Open (or create/WAL-recover) `<data_dir>/ca-metrics.db` from a pre-verified
    /// [`VerifiedSqliteNpkgV3Handle`].
    ///
    /// Because [`VerifiedSqliteNpkgV3Handle`] has private constructors and zero conversion from
    /// `.unpkg`, unverified containers are unrepresentable at compile time.
    pub fn open_from_verified_handle(
        data_dir: impl AsRef<Path>,
        handle: VerifiedSqliteNpkgV3Handle,
    ) -> Result<Self, DogfoodSqliteIndexError> {
        let provenance = DogfoodIndexProvenance::from_verified_handle(&handle)?;
        let runner = NpkgVfsRunner::from_verified_npkg_v3(&handle)
            .map_err(DogfoodSqliteIndexError::from_npkg_open_error)?;

        let data_dir = data_dir.as_ref().to_path_buf();
        fs::create_dir_all(&data_dir).map_err(|e| {
            DogfoodSqliteIndexError::Io(format!(
                "create data_dir `{}`: {e}",
                data_dir.display()
            ))
        })?;
        let db_path = data_dir.join(CA_METRICS_DB_FILENAME);
        let wal_path = wal_path_for(&db_path);
        let run_opts = NpkgRunOptions {
            wal_mode: true,
            fsync: true,
        };

        let mut index = Self {
            data_dir,
            db_path,
            wal_path,
            provenance,
            runner,
            run_opts,
            total_vdbe_root_calls: 0,
        };

        // Initialize (or WAL-recover on reopen!) schema + verify PRAGMA integrity_check == "ok"
        // strictly through `sql_vdbe_root_exec`.
        let out = index.exec_sql(&[
            "CREATE TABLE IF NOT EXISTS items (id INTEGER PRIMARY KEY, val INTEGER)",
            "PRAGMA integrity_check",
        ])?;
        let integrity_stmt = out.statements.get(1).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "open_init",
                detail: format!("expected 2 statement results, got {}", out.statements.len()),
            }
        })?;
        ensure_integrity_ok(integrity_stmt)?;

        Ok(index)
    }

    #[must_use]
    pub fn data_dir(&self) -> &Path {
        &self.data_dir
    }

    #[must_use]
    pub fn db_path(&self) -> &Path {
        &self.db_path
    }

    #[must_use]
    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    #[must_use]
    pub const fn provenance(&self) -> &DogfoodIndexProvenance {
        &self.provenance
    }

    #[must_use]
    pub const fn total_vdbe_root_calls(&self) -> u64 {
        self.total_vdbe_root_calls
    }

    fn exec_sql(&mut self, statements: &[&str]) -> Result<NpkgRunOutput, DogfoodSqliteIndexError> {
        let out = self
            .runner
            .run_statements(&self.db_path, statements, self.run_opts)
            .map_err(DogfoodSqliteIndexError::from_sql_exec_error)?;
        if !out.spec_verified {
            return Err(DogfoodSqliteIndexError::NotAdmitted {
                status: "unverified_runner_output".to_string(),
                admitted: false,
                spec_verified: false,
                statement_bound: false,
                live_replayed: false,
            });
        }
        self.total_vdbe_root_calls = self
            .total_vdbe_root_calls
            .saturating_add(out.total_vdbe_root_calls);
        Ok(out)
    }

    /// Insert a newly admitted artifact slot cost (`slot_num -> step_bound`) inside an atomic
    /// `BEGIN .. INSERT .. COMMIT` transaction executed strictly by `sql_vdbe_root_exec`.
    pub fn record_admitted_slot(
        &mut self,
        slot_num: i64,
        step_bound: i64,
    ) -> Result<u64, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        validate_non_negative_step_bound(step_bound)?;
        let insert_sql = format!("INSERT INTO items VALUES ({slot_num}, {step_bound})");
        let out = self.exec_sql(&["BEGIN", &insert_sql, "COMMIT"])?;
        let ins_stmt = out.statements.get(1).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "record_admitted_slot",
                detail: format!("expected 3 statements, got {}", out.statements.len()),
            }
        })?;
        if ins_stmt.rows_affected != 1 {
            return Err(DogfoodSqliteIndexError::MalformedResult {
                context: "record_admitted_slot",
                detail: format!("expected rows_affected=1, got {}", ins_stmt.rows_affected),
            });
        }
        Ok(out.total_vdbe_root_calls)
    }

    /// Atomically insert a batch of admitted artifact slots inside ONE `BEGIN .. INSERT .. COMMIT`
    /// transaction executed strictly by `sql_vdbe_root_exec`.
    pub fn record_admitted_slots_batch(
        &mut self,
        entries: &[(i64, i64)],
    ) -> Result<u64, DogfoodSqliteIndexError> {
        if entries.is_empty() {
            return Ok(0);
        }
        let mut owned: Vec<String> = Vec::with_capacity(entries.len().saturating_add(2));
        owned.push("BEGIN".to_string());
        for &(slot_num, step_bound) in entries {
            validate_slot_num(slot_num)?;
            validate_non_negative_step_bound(step_bound)?;
            owned.push(format!("INSERT INTO items VALUES ({slot_num}, {step_bound})"));
        }
        owned.push("COMMIT".to_string());
        let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
        let out = self.exec_sql(&refs)?;
        Ok(out.total_vdbe_root_calls)
    }

    /// Look up the indexed `step_bound` for `slot_num` via
    /// `SELECT id, val FROM items WHERE id = <slot_num>` inside `sql_vdbe_root_exec`.
    pub fn lookup_slot(&mut self, slot_num: i64) -> Result<Option<i64>, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        let query = format!("SELECT id, val FROM items WHERE id = {slot_num}");
        let out = self.exec_sql(&[&query])?;
        let stmt = out.statements.first().ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "lookup_slot",
                detail: "missing SELECT statement result".to_string(),
            }
        })?;
        parse_point_lookup_value(stmt, "lookup_slot")
    }

    /// Update an indexed slot on a verified Pareto hot-swap (`new_step_bound < existing`),
    /// returning the previous `step_bound`.
    ///
    /// If `new_step_bound >= existing`, executes `BEGIN .. UPDATE .. ROLLBACK` inside
    /// `sql_vdbe_root_exec`, verifies the previous `step_bound` is untouched, and fails closed
    /// with [`DogfoodSqliteIndexError::ParetoRegressionRejected`].
    pub fn update_pareto_step_bound(
        &mut self,
        slot_num: i64,
        new_step_bound: i64,
    ) -> Result<i64, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        validate_non_negative_step_bound(new_step_bound)?;
        let Some(existing) = self.lookup_slot(slot_num)? else {
            return Err(DogfoodSqliteIndexError::SlotNotFound { slot_num });
        };

        if new_step_bound >= existing {
            let receipt = self.rollback_rejected_admission(slot_num, new_step_bound)?;
            if receipt.preserved_step_bound != Some(existing) {
                return Err(DogfoodSqliteIndexError::RollbackVerificationMismatch {
                    slot_num,
                    expected: Some(existing),
                    actual: receipt.preserved_step_bound,
                });
            }
            return Err(DogfoodSqliteIndexError::ParetoRegressionRejected {
                slot_num,
                current_step_bound: existing,
                candidate_step_bound: new_step_bound,
            });
        }

        let update_sql = format!("UPDATE items SET val = {new_step_bound} WHERE id = {slot_num}");
        let out = self.exec_sql(&["BEGIN", &update_sql, "COMMIT"])?;
        let upd_stmt = out.statements.get(1).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "update_pareto_step_bound",
                detail: format!("expected 3 statements, got {}", out.statements.len()),
            }
        })?;
        if upd_stmt.rows_affected != 1 {
            return Err(DogfoodSqliteIndexError::MalformedResult {
                context: "update_pareto_step_bound",
                detail: format!("expected rows_affected=1, got {}", upd_stmt.rows_affected),
            });
        }
        Ok(existing)
    }

    /// Delete an indexed slot via `BEGIN .. DELETE .. COMMIT` inside `sql_vdbe_root_exec`.
    /// Returns `Ok(true)` if a row was deleted, or `Ok(false)` if absent.
    pub fn delete_slot(&mut self, slot_num: i64) -> Result<bool, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        let delete_sql = format!("DELETE FROM items WHERE id = {slot_num}");
        let out = self.exec_sql(&["BEGIN", &delete_sql, "COMMIT"])?;
        let del_stmt = out.statements.get(1).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "delete_slot",
                detail: format!("expected 3 statements, got {}", out.statements.len()),
            }
        })?;
        Ok(del_stmt.rows_affected > 0)
    }

    /// Execute a real transactional rollback (`BEGIN .. INSERT/UPDATE .. ROLLBACK`) inside
    /// `sql_vdbe_root_exec` when an admission or upgrade candidate is rejected, verifying
    /// post-`ROLLBACK` state invariance and `PRAGMA integrity_check == "ok"`.
    pub fn rollback_rejected_admission(
        &mut self,
        slot_num: i64,
        candidate_step_bound: i64,
    ) -> Result<RollbackReceipt, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        validate_non_negative_step_bound(candidate_step_bound)?;
        let before = self.lookup_slot(slot_num)?;
        let mutate_sql = match before {
            Some(_) => format!(
                "UPDATE items SET val = {candidate_step_bound} WHERE id = {slot_num}"
            ),
            None => format!("INSERT INTO items VALUES ({slot_num}, {candidate_step_bound})"),
        };
        let verify_sql = format!("SELECT id, val FROM items WHERE id = {slot_num}");
        let out = self.exec_sql(&[
            "BEGIN",
            &mutate_sql,
            "ROLLBACK",
            &verify_sql,
            "PRAGMA integrity_check",
        ])?;
        let after_stmt = out.statements.get(3).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "rollback_rejected_admission",
                detail: format!("expected 5 statements, got {}", out.statements.len()),
            }
        })?;
        let integrity_stmt = out.statements.get(4).ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "rollback_rejected_admission",
                detail: format!("expected 5 statements, got {}", out.statements.len()),
            }
        })?;
        ensure_integrity_ok(integrity_stmt)?;
        let after = parse_point_lookup_value(after_stmt, "rollback_rejected_admission")?;
        if after != before {
            return Err(DogfoodSqliteIndexError::RollbackVerificationMismatch {
                slot_num,
                expected: before,
                actual: after,
            });
        }
        Ok(RollbackReceipt {
            slot_num,
            candidate_step_bound,
            preserved_step_bound: after,
            integrity_status: "ok".to_string(),
            vdbe_calls: out.total_vdbe_root_calls,
        })
    }

    /// Compute `SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items` strictly inside
    /// `sql_vdbe_root_exec`.
    pub fn aggregate_all(&mut self) -> Result<SlotCostAggregate, DogfoodSqliteIndexError> {
        let out =
            self.exec_sql(&["SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items"])?;
        parse_aggregate_output(&out, "aggregate_all")
    }

    /// Compute `SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN lo AND hi`
    /// strictly inside `sql_vdbe_root_exec`.
    pub fn aggregate_between(
        &mut self,
        min_step_bound: i64,
        max_step_bound: i64,
    ) -> Result<SlotCostAggregate, DogfoodSqliteIndexError> {
        validate_slot_num(min_step_bound)?;
        validate_slot_num(max_step_bound)?;
        if min_step_bound > max_step_bound {
            return Err(DogfoodSqliteIndexError::InvalidRange {
                min_step_bound,
                max_step_bound,
            });
        }
        let query = format!(
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN {min_step_bound} AND {max_step_bound}"
        );
        let out = self.exec_sql(&[&query])?;
        parse_aggregate_output(&out, "aggregate_between")
    }

    /// Run `PRAGMA integrity_check` strictly inside `sql_vdbe_root_exec` and fail closed if not `"ok"`.
    pub fn integrity_check(&mut self) -> Result<DogfoodIntegrityReport, DogfoodSqliteIndexError> {
        let out = self.exec_sql(&["PRAGMA integrity_check"])?;
        let stmt = out.statements.first().ok_or_else(|| {
            DogfoodSqliteIndexError::MalformedResult {
                context: "integrity_check",
                detail: "missing PRAGMA statement result".to_string(),
            }
        })?;
        ensure_integrity_ok(stmt)?;
        Ok(DogfoodIntegrityReport {
            db_path: self.db_path.clone(),
            wal_path: self.wal_path.clone(),
            integrity_status: "ok".to_string(),
            db_pages: out.db_pages,
            db_file_bytes: out.db_file_bytes,
            wal_file_bytes: out.wal_file_bytes,
            wal_committed_frames: stmt.wal_committed_frames,
            vdbe_calls: out.total_vdbe_root_calls,
            spec_verified: out.spec_verified,
        })
    }

    /// Index an admitted [`VerifiedImplSlot`] at explicit `slot_num`:
    /// - Inserts initially if `slot_num` is absent (`BEGIN .. INSERT .. COMMIT`),
    /// - Updates on Pareto improvement (`new < existing`: `BEGIN .. UPDATE .. COMMIT`),
    /// - Keeps unchanged if `new == existing`,
    /// - Rolls back cleanly via `BEGIN .. UPDATE .. ROLLBACK` if `new > existing`.
    pub fn index_verified_slot(
        &mut self,
        slot_num: i64,
        slot: &VerifiedImplSlot,
    ) -> Result<DogfoodSyncOutcome, DogfoodSqliteIndexError> {
        validate_slot_num(slot_num)?;
        let step_bound = step_bound_to_sql_i64(slot.proven_step_bound_at_min())?;
        let abi_id = slot.abi_id().clone();
        let artifact_blake3 = slot.artifact_blake3().clone();

        match self.lookup_slot(slot_num)? {
            None => {
                let vdbe_calls = self.record_admitted_slot(slot_num, step_bound)?;
                Ok(DogfoodSyncOutcome::InsertedInitial {
                    slot_num,
                    abi_id,
                    artifact_blake3,
                    step_bound,
                    vdbe_calls,
                })
            }
            Some(existing) if step_bound < existing => {
                let update_sql =
                    format!("UPDATE items SET val = {step_bound} WHERE id = {slot_num}");
                let out = self.exec_sql(&["BEGIN", &update_sql, "COMMIT"])?;
                let upd_stmt = out.statements.get(1).ok_or_else(|| {
                    DogfoodSqliteIndexError::MalformedResult {
                        context: "index_verified_slot",
                        detail: format!("expected 3 statements, got {}", out.statements.len()),
                    }
                })?;
                if upd_stmt.rows_affected != 1 {
                    return Err(DogfoodSqliteIndexError::MalformedResult {
                        context: "index_verified_slot",
                        detail: format!(
                            "expected rows_affected=1, got {}",
                            upd_stmt.rows_affected
                        ),
                    });
                }
                Ok(DogfoodSyncOutcome::UpdatedPareto {
                    slot_num,
                    abi_id,
                    artifact_blake3,
                    previous_step_bound: existing,
                    new_step_bound: step_bound,
                    vdbe_calls: out.total_vdbe_root_calls,
                })
            }
            Some(existing) if step_bound == existing => Ok(DogfoodSyncOutcome::Unchanged {
                slot_num,
                abi_id,
                artifact_blake3,
                step_bound,
                vdbe_calls: 0,
            }),
            Some(existing) => {
                let receipt = self.rollback_rejected_admission(slot_num, step_bound)?;
                Ok(DogfoodSyncOutcome::RolledBackParetoRegression {
                    slot_num,
                    abi_id,
                    kept_step_bound: existing,
                    rejected_step_bound: step_bound,
                    vdbe_calls: receipt.vdbe_calls,
                })
            }
        }
    }

    /// Read the active verified slot for `abi_id` from a live [`GossipMeshNode`] and synchronize
    /// its proven `step_bound` into `ca-metrics.db` at `slot_num`.
    pub fn sync_gossip_node_slot(
        &mut self,
        node: &GossipMeshNode,
        abi_id: &AbiId,
        slot_num: i64,
    ) -> Result<Option<DogfoodSyncOutcome>, DogfoodSqliteIndexError> {
        let maybe_slot = node
            .current_slot(abi_id)
            .map_err(DogfoodSqliteIndexError::from_core_error)?;
        match maybe_slot {
            Some(slot) => self.index_verified_slot(slot_num, &slot).map(Some),
            None => Ok(None),
        }
    }

    /// Synchronize every committed slot currently recovered on `node` into `ca-metrics.db`
    /// using deterministic [`slot_num_for_abi`] keys.
    pub fn sync_gossip_node_recovered_slots(
        &mut self,
        node: &GossipMeshNode,
    ) -> Result<Vec<DogfoodSyncOutcome>, DogfoodSqliteIndexError> {
        let report = node
            .recover_slots()
            .map_err(DogfoodSqliteIndexError::from_core_error)?;
        let mut outcomes = Vec::with_capacity(report.valid_committed_slots.len());
        for committed in &report.valid_committed_slots {
            let slot_num = slot_num_for_abi(&committed.abi_id);
            if let Some(outcome) = self.sync_gossip_node_slot(node, &committed.abi_id, slot_num)? {
                outcomes.push(outcome);
            }
        }
        Ok(outcomes)
    }

    /// Execute a fail-closed SQL `BEGIN .. INSERT/UPDATE .. ROLLBACK` transaction for a rejected
    /// or quarantined [`ImplBundle`], proving `ca-metrics.db` preserves its pre-rejection state.
    pub fn rollback_rejected_bundle(
        &mut self,
        slot_num: i64,
        bundle: &ImplBundle,
    ) -> Result<RollbackReceipt, DogfoodSqliteIndexError> {
        let candidate_step_bound = step_bound_to_sql_i64(bundle.claimed_step_bound())?;
        self.rollback_rejected_admission(slot_num, candidate_step_bound)
    }
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

fn validate_slot_num(slot_num: i64) -> Result<(), DogfoodSqliteIndexError> {
    if !(SQL_I64_LITERAL_MIN..=SQL_I64_LITERAL_MAX).contains(&slot_num) {
        return Err(DogfoodSqliteIndexError::SlotNumOutOfRange { slot_num });
    }
    Ok(())
}

fn validate_non_negative_step_bound(step_bound: i64) -> Result<(), DogfoodSqliteIndexError> {
    if step_bound < 0 {
        return Err(DogfoodSqliteIndexError::NegativeStepBound { step_bound });
    }
    Ok(())
}

fn ensure_integrity_ok(stmt: &NpkgStatementResult) -> Result<(), DogfoodSqliteIndexError> {
    match stmt.integrity_status.as_deref() {
        Some("ok") => Ok(()),
        _ => Err(DogfoodSqliteIndexError::IntegrityCheckFailed {
            observed: stmt.integrity_status.clone(),
        }),
    }
}

fn parse_point_lookup_value(
    stmt: &NpkgStatementResult,
    context: &'static str,
) -> Result<Option<i64>, DogfoodSqliteIndexError> {
    if stmt.rows.is_empty() {
        return Ok(None);
    }
    if stmt.rows.len() != 1 {
        return Err(DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: format!("expected at most 1 row, got {}", stmt.rows.len()),
        });
    }
    let row = &stmt.rows[0];
    if row.len() != 1 {
        return Err(DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: format!("expected 1 column in point lookup row, got {}", row.len()),
        });
    }
    match row[0] {
        Some(v) => Ok(Some(v)),
        None => Err(DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: "unexpected NULL val in point lookup row".to_string(),
        }),
    }
}

fn parse_aggregate_output(
    out: &NpkgRunOutput,
    context: &'static str,
) -> Result<SlotCostAggregate, DogfoodSqliteIndexError> {
    let stmt = out.statements.first().ok_or_else(|| {
        DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: "missing aggregate SELECT result".to_string(),
        }
    })?;
    if stmt.rows.len() != 1 {
        return Err(DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: format!("expected 1 aggregate row, got {}", stmt.rows.len()),
        });
    }
    let row = &stmt.rows[0];
    if row.len() != 4 {
        return Err(DogfoodSqliteIndexError::MalformedResult {
            context,
            detail: format!(
                "expected 4 aggregate columns (COUNT, SUM, MIN, MAX), got {}",
                row.len()
            ),
        });
    }
    let count = row[0].ok_or_else(|| DogfoodSqliteIndexError::MalformedResult {
        context,
        detail: "COUNT(*) unexpectedly returned NULL".to_string(),
    })?;
    Ok(SlotCostAggregate {
        count,
        sum_step_bound: row[1],
        min_step_bound: row[2],
        max_step_bound: row[3],
        vdbe_calls: out.total_vdbe_root_calls,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slot_num_for_abi_is_deterministic_positive_and_within_sql_literal_bounds() {
        let a1 = AbiId::from_digest(Blake3Hex32::of_bytes(b"slot-key-alpha"));
        let a2 = AbiId::from_digest(Blake3Hex32::of_bytes(b"slot-key-beta"));
        let n1 = slot_num_for_abi(&a1);
        let n1_again = slot_num_for_abi(&a1);
        let n2 = slot_num_for_abi(&a2);
        assert_eq!(n1, n1_again);
        assert_ne!(n1, n2);
        assert!(n1 >= 1);
        assert!(n2 >= 1);
        assert!(validate_slot_num(n1).is_ok());
        assert!(validate_slot_num(n2).is_ok());
    }

    #[test]
    fn step_bound_and_slot_num_validators_fail_closed_on_out_of_range_inputs() {
        assert_eq!(step_bound_to_sql_i64(0), Ok(0));
        assert_eq!(
            step_bound_to_sql_i64(u64::try_from(SQL_I64_LITERAL_MAX).expect("max")),
            Ok(SQL_I64_LITERAL_MAX)
        );
        let overflow_err = step_bound_to_sql_i64(u64::MAX).expect_err("u64::MAX must fail closed");
        assert_eq!(overflow_err.code(), E_DOGFOOD_SQLITE_STEP_BOUND_RANGE);

        assert!(validate_slot_num(SQL_I64_LITERAL_MIN).is_ok());
        assert!(validate_slot_num(SQL_I64_LITERAL_MAX).is_ok());
        let min_err = validate_slot_num(i64::MIN).expect_err("i64::MIN must fail closed");
        assert_eq!(min_err.code(), E_DOGFOOD_SQLITE_SLOT_NUM_RANGE);

        let neg_err = validate_non_negative_step_bound(-1).expect_err("-1 must fail closed");
        assert_eq!(neg_err.code(), E_DOGFOOD_SQLITE_STEP_BOUND_RANGE);
    }
}
