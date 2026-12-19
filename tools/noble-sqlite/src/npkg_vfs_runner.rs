#![forbid(unsafe_code)]
//! Dumb VFS `.npkg` Runner for the 100% Pure Noble SSA (`.nssa`) SQLite3 Engine.
//!
//! Strictly ZERO SQL parsing, ZERO B-tree logic, ZERO WAL logic, and ZERO varint logic in Rust:
//! 1. Reads & verifies the `.npkg` container fail-closed via BOTH
//!    `noble_pack::format::parse_and_verify_npkg_integrity` AND
//!    `noble_verify_core::npkg_core::verify_npkg_structural_bytes`, plus per-symbol BLAKE3 checks.
//! 2. Extracts the verified `.nssa` x86-64 symbol bytes (`sql_parse_to_vdbe`,
//!    `sql_pager_btree_exec`, `sql_wal_engine_exec`, plus optional 4 superopt leaves) and the
//!    `wasm32` slice bytes.
//! 3. Executes the extracted x86-64 code via a tiny compiled-in-tempdir C11 `PROT_NONE`-flanked
//!    `RX` + `0xA5A5A5A5DEADBEEF` stack-poisoned ABI-checked trampoline (probing
//!    `NOBLE_CLANG`/`CC`/`clang`/`cc`/`gcc` — ZERO hardcoded Nix store paths!).
//! 4. Feeds raw `.db` bytes + raw `-wal` bytes + raw ASCII SQL bytes straight into the `.npkg`'s
//!    compiled `.nssa` x86-64 machine code and flushes raw `.db` / `-wal` arena bytes back to disk
//!    via dumb `std::fs::write`.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::format::{hex_encode, parse_and_verify_npkg_integrity, VerifiedNpkg};
use noble_pack::isa::{HostIsaCaps, IsaProfile};
use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgContainerFormat, NpkgElfKind,
};
use serde::{Deserialize, Serialize};

use crate::{
    wal_path_for, NpkgSqliteError, DB_ARENA_BYTES, SQL_INPUT_MAX_BYTES, SYM_SQL_BTREE_BSEARCH_X86,
    SYM_SQL_FILTER_SUM_AVX512, SYM_SQL_PAGER_BTREE_EXEC, SYM_SQL_PARSE_TO_VDBE,
    SYM_SQL_VARINT_BATCH_X86, SYM_SQL_WAL_CHECKSUM_X86, SYM_SQL_WAL_ENGINE_EXEC, WAL_ARENA_BYTES,
};

static RUNNER_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Private-constructor verified symbol blob extracted strictly from a verified `.npkg`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSymbolBytes {
    name: String,
    isa: String,
    exec_offset: u32,
    stack_bound_bytes: u32,
    text_blake3: String,
    bytes: Vec<u8>,
}

impl VerifiedSymbolBytes {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn isa(&self) -> &str {
        &self.isa
    }

    pub const fn exec_offset(&self) -> u32 {
        self.exec_offset
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub fn text_blake3(&self) -> &str {
        &self.text_blake3
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Private-constructor handle to a fail-closed double-verified `noble-sqlite.npkg` container.
///
/// Intentionally does NOT implement `Deserialize`. Can only be constructed via
/// [`load_and_verify_npkg_bytes`] or [`load_and_verify_npkg_file`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSqliteNpkgHandle {
    package_name: String,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    evidence_depth: String,
    declared_verification_tier: String,
    x86_symbols: BTreeMap<String, VerifiedSymbolBytes>,
    wasm32_module_bytes: Option<Vec<u8>>,
    wasm32_artifact_blake3: Option<String>,
}

impl VerifiedSqliteNpkgHandle {
    pub fn package_name(&self) -> &str {
        &self.package_name
    }

    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    pub fn header_blake3(&self) -> &str {
        &self.header_blake3
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub fn evidence_depth(&self) -> &str {
        &self.evidence_depth
    }

    pub fn declared_verification_tier(&self) -> &str {
        &self.declared_verification_tier
    }

    pub fn parser_x86(&self) -> &VerifiedSymbolBytes {
        self.x86_symbols
            .get(SYM_SQL_PARSE_TO_VDBE)
            .expect("verified handle guarantees sql_parse_to_vdbe")
    }

    pub fn pager_x86(&self) -> &VerifiedSymbolBytes {
        self.x86_symbols
            .get(SYM_SQL_PAGER_BTREE_EXEC)
            .expect("verified handle guarantees sql_pager_btree_exec")
    }

    pub fn wal_x86(&self) -> &VerifiedSymbolBytes {
        self.x86_symbols
            .get(SYM_SQL_WAL_ENGINE_EXEC)
            .expect("verified handle guarantees sql_wal_engine_exec")
    }

    pub fn x86_symbol(&self, name: &str) -> Option<&VerifiedSymbolBytes> {
        self.x86_symbols.get(name)
    }

    pub fn x86_symbol_names(&self) -> Vec<&str> {
        self.x86_symbols.keys().map(String::as_str).collect()
    }

    pub fn superopt_leaves(&self) -> Option<[&VerifiedSymbolBytes; 4]> {
        Some([
            self.x86_symbols.get(SYM_SQL_FILTER_SUM_AVX512)?,
            self.x86_symbols.get(SYM_SQL_BTREE_BSEARCH_X86)?,
            self.x86_symbols.get(SYM_SQL_VARINT_BATCH_X86)?,
            self.x86_symbols.get(SYM_SQL_WAL_CHECKSUM_X86)?,
        ])
    }

    pub fn wasm32_module_bytes(&self) -> Option<&[u8]> {
        self.wasm32_module_bytes.as_deref()
    }

    pub fn wasm32_artifact_blake3(&self) -> Option<&str> {
        self.wasm32_artifact_blake3.as_deref()
    }
}

/// Structural inspection report matching `noble inspect-npkg --json` honesty invariants.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgInspectionReport {
    pub admission_status: String,
    pub authenticated: bool,
    pub admitted: bool,
    pub independent_kernel_verified: bool,
    pub format: String,
    pub elf_kind: String,
    pub total_file_len: u64,
    pub npkg_blake3: String,
    pub header_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub evidence_depth: String,
    pub declared_verification_tier: String,
    pub fat_slices: Vec<String>,
    pub symbols: Vec<String>,
}

/// Structural inspection helper backed by BOTH `noble_pack` and `noble_verify_core`.
pub fn inspect_npkg_bytes(npkg_bytes: &[u8]) -> Result<NpkgInspectionReport, NpkgSqliteError> {
    let verified = parse_and_verify_npkg_integrity(npkg_bytes)
        .map_err(|e| NpkgSqliteError::VerifyNpkg(format!("noble_pack integrity failed: {e}")))?;
    let structural = verify_npkg_structural_bytes(npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("noble_verify_core structural failed: {e}"))
    })?;

    let format = match structural.format() {
        NpkgContainerFormat::SingleIsaV1 => "single_isa_v1",
        NpkgContainerFormat::FatMultiIsaV1 => "fat_multi_isa_v1",
        NpkgContainerFormat::FatMultiIsaV2 => "fat_multi_isa_v2",
    };
    let elf_kind = match structural.elf_kind() {
        NpkgElfKind::Exec => "ET_EXEC",
        NpkgElfKind::Dyn => "ET_DYN",
    };

    Ok(NpkgInspectionReport {
        admission_status: "inspected_unauthenticated".to_string(),
        authenticated: false,
        admitted: false,
        independent_kernel_verified: false,
        format: format.to_string(),
        elf_kind: elf_kind.to_string(),
        total_file_len: structural.total_file_len(),
        npkg_blake3: hex_encode(blake3::hash(npkg_bytes).as_bytes()),
        header_blake3: hex_encode(structural.header_blake3()),
        spec_id: hex_encode(structural.spec_id()),
        contract_id: hex_encode(structural.contract_id()),
        abi_id: hex_encode(structural.abi_id()),
        evidence_depth: verified.evidence_depth().to_string(),
        declared_verification_tier: verified.declared_verification_tier().to_string(),
        fat_slices: structural
            .fat_slices()
            .iter()
            .map(|s| s.isa_profile().as_str().to_string())
            .collect(),
        symbols: verified
            .symbols()
            .iter()
            .map(|s| format!("{}@{}", s.name, s.isa))
            .collect(),
    })
}

fn extract_verified_x86_symbols(
    verified: &VerifiedNpkg,
) -> Result<BTreeMap<String, VerifiedSymbolBytes>, NpkgSqliteError> {
    let x86_slice = verified
        .select_best_isa_slice(HostIsaCaps::x86_64_avx512vl())
        .or_else(|_| verified.select_best_isa_slice(HostIsaCaps::x86_64_avx2()))
        .or_else(|_| verified.select_best_isa_slice(HostIsaCaps::x86_64_baseline()))
        .map_err(|e| {
            NpkgSqliteError::VerifyNpkg(format!("no compatible x86_64 slice in .npkg: {e}"))
        })?;

    if let Some(cov) = x86_slice.span_coverage() {
        if !cov.complete() || cov.unverified_bytes() != 0 {
            return Err(NpkgSqliteError::VerifyNpkg(format!(
                "x86_64 slice has {} unverified executable bytes",
                cov.unverified_bytes()
            )));
        }
    }

    let exec_text = verified.exec_text();
    let meta_slice = verified
        .metadata()
        .isa_slices
        .iter()
        .find(|s| s.isa_profile == x86_slice.isa_profile());

    let mut out = BTreeMap::new();
    for sym in x86_slice.symbols() {
        let start = usize::try_from(sym.offset).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` offset overflow", sym.name))
        })?;
        let len = usize::try_from(sym.size).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` size overflow", sym.name))
        })?;
        let end = start.checked_add(len).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` span overflow", sym.name))
        })?;
        let raw = exec_text.get(start..end).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` span outside exec_text", sym.name))
        })?;
        let actual_hex = hex_encode(blake3::hash(raw).as_bytes());
        if actual_hex != sym.text_blake3 {
            return Err(NpkgSqliteError::SymbolDigestMismatch {
                symbol: sym.name.clone(),
                expected: sym.text_blake3.clone(),
                actual: actual_hex,
            });
        }
        if let Some(ms) = meta_slice {
            if let Some(meta_sym) = ms.symbols.iter().find(|m| m.name == sym.name) {
                if let Some(declared) = &meta_sym.artifact_blake3 {
                    if *declared != actual_hex {
                        return Err(NpkgSqliteError::SymbolDigestMismatch {
                            symbol: sym.name.clone(),
                            expected: declared.clone(),
                            actual: actual_hex,
                        });
                    }
                }
            }
        }
        out.insert(
            sym.name.clone(),
            VerifiedSymbolBytes {
                name: sym.name.clone(),
                isa: sym.isa.clone(),
                exec_offset: sym.offset,
                stack_bound_bytes: sym.stack_bound,
                text_blake3: actual_hex,
                bytes: raw.to_vec(),
            },
        );
    }

    for required in [
        SYM_SQL_PARSE_TO_VDBE,
        SYM_SQL_PAGER_BTREE_EXEC,
        SYM_SQL_WAL_ENGINE_EXEC,
    ] {
        if !out.contains_key(required) {
            return Err(NpkgSqliteError::SymbolMissing(required.to_string()));
        }
    }

    Ok(out)
}

/// Fail-closed verification & symbol extraction from raw `.npkg` container bytes.
pub fn load_and_verify_npkg_bytes(
    npkg_bytes: &[u8],
) -> Result<VerifiedSqliteNpkgHandle, NpkgSqliteError> {
    // 1. Verify full container integrity via `noble_pack`.
    let verified = parse_and_verify_npkg_integrity(npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("parse_and_verify_npkg_integrity failed: {e}"))
    })?;

    // 2. Independently verify `#![no_std]` structural integrity via `noble_verify_core`.
    let structural = verify_npkg_structural_bytes(npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("verify_npkg_structural_bytes failed: {e}"))
    })?;
    if structural.header_blake3() != &verified.header().header_blake3 {
        return Err(NpkgSqliteError::VerifyNpkg(
            "header_blake3 disagreement between noble_pack and noble_verify_core".to_string(),
        ));
    }

    // 3. Extract and re-hash all verified x86-64 symbols.
    let x86_symbols = extract_verified_x86_symbols(&verified)?;

    // 4. Extract optional verified `wasm32` slice payload bytes.
    let mut wasm32_module_bytes = None;
    let mut wasm32_artifact_blake3 = None;
    if let Some(wasm_slice) = verified
        .isa_slices()
        .iter()
        .find(|s| s.isa_profile() == IsaProfile::Wasm32)
    {
        let start = usize::try_from(wasm_slice.payload_offset())
            .map_err(|_| NpkgSqliteError::VerifyNpkg("wasm payload offset overflow".to_string()))?;
        let len = usize::try_from(wasm_slice.payload_size_bytes())
            .map_err(|_| NpkgSqliteError::VerifyNpkg("wasm payload size overflow".to_string()))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| NpkgSqliteError::VerifyNpkg("wasm payload end overflow".to_string()))?;
        let raw_wasm = verified.payload().get(start..end).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg("wasm slice payload out of bounds".to_string())
        })?;
        let actual = *blake3::hash(raw_wasm).as_bytes();
        if actual != *wasm_slice.artifact_blake3() {
            return Err(NpkgSqliteError::SymbolDigestMismatch {
                symbol: "wasm32_slice".to_string(),
                expected: hex_encode(wasm_slice.artifact_blake3()),
                actual: hex_encode(&actual),
            });
        }
        wasm32_module_bytes = Some(raw_wasm.to_vec());
        wasm32_artifact_blake3 = Some(hex_encode(&actual));
    }

    Ok(VerifiedSqliteNpkgHandle {
        package_name: verified.metadata().package_name.clone(),
        npkg_blake3: hex_encode(blake3::hash(npkg_bytes).as_bytes()),
        header_blake3: hex_encode(&verified.header().header_blake3),
        spec_id: hex_encode(&verified.header().spec_id),
        contract_id: hex_encode(&verified.header().contract_id),
        evidence_depth: verified.evidence_depth().to_string(),
        declared_verification_tier: verified.declared_verification_tier().to_string(),
        x86_symbols,
        wasm32_module_bytes,
        wasm32_artifact_blake3,
    })
}

/// Read an `.npkg` file from disk and run fail-closed double verification + symbol extraction.
pub fn load_and_verify_npkg_file(
    npkg_path: &Path,
) -> Result<VerifiedSqliteNpkgHandle, NpkgSqliteError> {
    let bytes = fs::read(npkg_path).map_err(|e| {
        NpkgSqliteError::Io(format!("failed to read `{}`: {e}", npkg_path.display()))
    })?;
    load_and_verify_npkg_bytes(&bytes)
}

/// Options for executing SQL through the dumb VFS `.npkg` runner.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NpkgRunOptions {
    pub wal_mode: bool,
    pub fsync: bool,
}

impl Default for NpkgRunOptions {
    fn default() -> Self {
        Self {
            wal_mode: false,
            fsync: false,
        }
    }
}

/// Result emitted for one SQL statement executed strictly by the `.npkg`'s `.nssa` code.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgStatementResult {
    pub stmt_kind: u64,
    pub rows_affected: i64,
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Option<i64>>>,
    pub integrity_status: Option<String>,
    pub wal_committed_frames: u64,
}

/// Aggregate result of running one or more SQL statements against a `.db` / `-wal` pair.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgRunOutput {
    pub npkg_blake3: String,
    pub db_pages: u32,
    pub db_file_bytes: usize,
    pub wal_mode: bool,
    pub wal_file_bytes: usize,
    pub total_nssa_calls: u64,
    pub statements: Vec<NpkgStatementResult>,
}

/// Split a `;`-delimited multi-statement SQL script into raw ASCII statement slices.
/// (Zero SQL lexing/parsing: purely statement batch delimiter framing for CLI `--exec`.)
pub fn split_sql_batch(script: &str) -> Vec<&str> {
    script
        .split(';')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect()
}

/// Runtime C compiler probe (ZERO hardcoded Nix store paths — Gate 13).
pub fn probe_c_compiler() -> Result<String, NpkgSqliteError> {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return Ok(trimmed.to_string());
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return Ok(cand.to_string());
        }
    }
    Err(NpkgSqliteError::Toolchain(
        "no C compiler found (checked NOBLE_CLANG, CC, clang, cc, gcc)".to_string(),
    ))
}

struct EphemeralDir {
    path: PathBuf,
}

impl EphemeralDir {
    fn new(prefix: &str) -> Result<Self, NpkgSqliteError> {
        let seq = RUNNER_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_sqlite_npkg_{prefix}_{pid}_{seq}"));
        fs::create_dir_all(&path)
            .map_err(|e| NpkgSqliteError::Io(format!("create tempdir `{}`: {e}", path.display())))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for EphemeralDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Compiled dumb VFS `.npkg` runner holding a `PROT_NONE`-flanked `RX` trampoline binary and
/// staged verified `.nssa` symbol blobs extracted from a [`VerifiedSqliteNpkgHandle`].
pub struct NpkgVfsRunner {
    _work_dir: EphemeralDir,
    trampoline_bin: PathBuf,
    parser_bin: PathBuf,
    pager_bin: PathBuf,
    wal_bin: PathBuf,
    parser_len: usize,
    pager_len: usize,
    wal_len: usize,
    npkg_blake3: String,
    call_seq: AtomicU64,
}

impl NpkgVfsRunner {
    /// Compile the tiny `PROT_NONE`-flanked `RX` C11 trampoline and stage verified `.nssa`
    /// machine code extracted exclusively from `handle`.
    pub fn from_verified_npkg(
        handle: &VerifiedSqliteNpkgHandle,
    ) -> Result<Self, NpkgSqliteError> {
        let compiler = probe_c_compiler()?;
        let work_dir = EphemeralDir::new("runner")?;

        let asm_path = work_dir.path().join("nssa_abi.S");
        let c_path = work_dir.path().join("npkg_vfs_trampoline.c");
        let bin_path = work_dir.path().join("npkg_vfs_trampoline");
        let parser_bin = work_dir.path().join("sql_parse_to_vdbe.bin");
        let pager_bin = work_dir.path().join("sql_pager_btree_exec.bin");
        let wal_bin = work_dir.path().join("sql_wal_engine_exec.bin");

        fs::write(&asm_path, TRAMPOLINE_ASM)
            .map_err(|e| NpkgSqliteError::Io(format!("write trampoline asm: {e}")))?;
        fs::write(&c_path, VFS_TRAMPOLINE_C)
            .map_err(|e| NpkgSqliteError::Io(format!("write trampoline C: {e}")))?;
        fs::write(&parser_bin, handle.parser_x86().bytes())
            .map_err(|e| NpkgSqliteError::Io(format!("write parser.bin: {e}")))?;
        fs::write(&pager_bin, handle.pager_x86().bytes())
            .map_err(|e| NpkgSqliteError::Io(format!("write pager.bin: {e}")))?;
        fs::write(&wal_bin, handle.wal_x86().bytes())
            .map_err(|e| NpkgSqliteError::Io(format!("write wal.bin: {e}")))?;

        let status = Command::new(&compiler)
            .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-o"])
            .arg(&bin_path)
            .arg(&c_path)
            .arg(&asm_path)
            .output()
            .map_err(|e| {
                NpkgSqliteError::Toolchain(format!("invoke C compiler `{compiler}`: {e}"))
            })?;
        if !status.status.success() {
            return Err(NpkgSqliteError::Toolchain(format!(
                "failed to compile VFS trampoline:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&status.stdout),
                String::from_utf8_lossy(&status.stderr)
            )));
        }

        Ok(Self {
            _work_dir: work_dir,
            trampoline_bin: bin_path,
            parser_bin,
            pager_bin,
            wal_bin,
            parser_len: handle.parser_x86().bytes().len(),
            pager_len: handle.pager_x86().bytes().len(),
            wal_len: handle.wal_x86().bytes().len(),
            npkg_blake3: handle.npkg_blake3().to_string(),
            call_seq: AtomicU64::new(0),
        })
    }

    /// Execute a list of raw ASCII SQL statements verbatim through the verified `.npkg`'s
    /// `.nssa` x86-64 machine code against `<db_path>` (and `<db_path>-wal` when `opts.wal_mode`).
    pub fn run_statements(
        &self,
        db_path: &Path,
        statements: &[&str],
        opts: NpkgRunOptions,
    ) -> Result<NpkgRunOutput, NpkgSqliteError> {
        let mut batch_wire: Vec<u8> = Vec::new();
        let stmt_count = u32::try_from(statements.len()).map_err(|_| {
            NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_BATCH_TOO_LARGE",
                message: "statement count exceeds u32".to_string(),
            }
        })?;
        batch_wire.extend_from_slice(&stmt_count.to_le_bytes());
        for &stmt in statements {
            let raw = stmt.as_bytes();
            if raw.len() > SQL_INPUT_MAX_BYTES {
                return Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc: -100,
                    message: format!("SQL length {} exceeds {SQL_INPUT_MAX_BYTES} B", raw.len()),
                });
            }
            let len_u32 = u32::try_from(raw.len()).expect("len <= 4096");
            batch_wire.extend_from_slice(&len_u32.to_le_bytes());
            batch_wire.extend_from_slice(raw);
        }

        let seq = self.call_seq.fetch_add(1, Ordering::Relaxed);
        let run_dir = self._work_dir.path().join(format!("call_{seq}"));
        fs::create_dir_all(&run_dir)
            .map_err(|e| NpkgSqliteError::Io(format!("create call dir: {e}")))?;

        let in_db_path = run_dir.join("in.db");
        let in_wal_path = run_dir.join("in.wal");
        let out_db_path = run_dir.join("out.db");
        let out_wal_path = run_dir.join("out.wal");
        let stmts_path = run_dir.join("stmts.bin");

        // Dumb VFS read: copy raw `.db` and `-wal` bytes unmodified into scratch files.
        let existing_db = if db_path.exists() {
            let b = fs::read(db_path).map_err(|e| {
                NpkgSqliteError::Io(format!("read db `{}`: {e}", db_path.display()))
            })?;
            if b.len() > DB_ARENA_BYTES {
                return Err(NpkgSqliteError::Io(format!(
                    "db `{}` size {} B exceeds {DB_ARENA_BYTES} B arena",
                    db_path.display(),
                    b.len()
                )));
            }
            b
        } else {
            Vec::new()
        };
        fs::write(&in_db_path, &existing_db)
            .map_err(|e| NpkgSqliteError::Io(format!("stage in.db: {e}")))?;

        let wal_disk_path = wal_path_for(db_path);
        let existing_wal = if opts.wal_mode && wal_disk_path.exists() {
            let b = fs::read(&wal_disk_path).map_err(|e| {
                NpkgSqliteError::Io(format!("read wal `{}`: {e}", wal_disk_path.display()))
            })?;
            if b.len() > WAL_ARENA_BYTES {
                return Err(NpkgSqliteError::Io(format!(
                    "wal `{}` size {} B exceeds {WAL_ARENA_BYTES} B arena",
                    wal_disk_path.display(),
                    b.len()
                )));
            }
            b
        } else {
            Vec::new()
        };
        fs::write(&in_wal_path, &existing_wal)
            .map_err(|e| NpkgSqliteError::Io(format!("stage in.wal: {e}")))?;
        fs::write(&stmts_path, &batch_wire)
            .map_err(|e| NpkgSqliteError::Io(format!("stage stmts.bin: {e}")))?;

        let output = Command::new(&self.trampoline_bin)
            .arg(&self.parser_bin)
            .arg(self.parser_len.to_string())
            .arg(&self.pager_bin)
            .arg(self.pager_len.to_string())
            .arg(&self.wal_bin)
            .arg(self.wal_len.to_string())
            .arg(&in_db_path)
            .arg(&in_wal_path)
            .arg(&stmts_path)
            .arg(&out_db_path)
            .arg(&out_wal_path)
            .arg(if opts.wal_mode { "1" } else { "0" })
            .output()
            .map_err(|e| NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_SPAWN",
                message: format!("failed to spawn VFS trampoline: {e}"),
            })?;

        let stdout_str = String::from_utf8_lossy(&output.stdout).to_string();
        let stderr_str = String::from_utf8_lossy(&output.stderr).to_string();

        if !output.status.success() {
            let _ = fs::remove_dir_all(&run_dir);
            if let Ok(err_json) = serde_json::from_str::<TrampolineErrorJson>(&stdout_str) {
                return Err(NpkgSqliteError::SqlEngineError {
                    nssa_rc: err_json.nssa_rc,
                    message: err_json.error,
                });
            }
            return Err(NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_TRAMPOLINE",
                message: format!(
                    "VFS trampoline exited with {:?}\nstdout: {stdout_str}\nstderr: {stderr_str}",
                    output.status.code()
                ),
            });
        }

        let wire: TrampolineSuccessJson =
            serde_json::from_str(&stdout_str).map_err(|e| NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_WIRE_JSON",
                message: format!("invalid trampoline JSON: {e}\nraw: {stdout_str}"),
            })?;

        // Dumb VFS write-back: flush raw `.db` and `-wal` arena bytes straight to disk.
        let out_db_bytes = if out_db_path.exists() {
            fs::read(&out_db_path)
                .map_err(|e| NpkgSqliteError::Io(format!("read out.db: {e}")))?
        } else {
            Vec::new()
        };
        if !out_db_bytes.is_empty() {
            write_raw_file(db_path, &out_db_bytes, opts.fsync)?;
        }

        let out_wal_bytes = if opts.wal_mode && out_wal_path.exists() {
            fs::read(&out_wal_path)
                .map_err(|e| NpkgSqliteError::Io(format!("read out.wal: {e}")))?
        } else {
            Vec::new()
        };
        if opts.wal_mode && !out_wal_bytes.is_empty() {
            write_raw_file(&wal_disk_path, &out_wal_bytes, opts.fsync)?;
        }

        let _ = fs::remove_dir_all(&run_dir);

        Ok(NpkgRunOutput {
            npkg_blake3: self.npkg_blake3.clone(),
            db_pages: wire.db_pages,
            db_file_bytes: out_db_bytes.len(),
            wal_mode: opts.wal_mode,
            wal_file_bytes: out_wal_bytes.len(),
            total_nssa_calls: wire.total_nssa_calls,
            statements: wire.statements,
        })
    }

    /// Execute a `;`-delimited SQL script against `<db_path>` using the verified `.npkg`.
    pub fn run_script(
        &self,
        db_path: &Path,
        script: &str,
        opts: NpkgRunOptions,
    ) -> Result<NpkgRunOutput, NpkgSqliteError> {
        let stmts = split_sql_batch(script);
        if stmts.is_empty() {
            // Feed raw empty input straight to `sql_parse_to_vdbe` so `.nssa` returns `-101`.
            return self.run_statements(db_path, &[""], opts);
        }
        self.run_statements(db_path, &stmts, opts)
    }
}

fn write_raw_file(path: &Path, bytes: &[u8], fsync: bool) -> Result<(), NpkgSqliteError> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                NpkgSqliteError::Io(format!("create dir `{}`: {e}", parent.display()))
            })?;
        }
    }
    fs::write(path, bytes)
        .map_err(|e| NpkgSqliteError::Io(format!("write `{}`: {e}", path.display())))?;
    if fsync {
        let f = OpenOptions::new()
            .write(true)
            .open(path)
            .map_err(|e| NpkgSqliteError::Io(format!("open for fsync `{}`: {e}", path.display())))?;
        f.sync_data()
            .map_err(|e| NpkgSqliteError::Io(format!("fsync `{}`: {e}", path.display())))?;
    }
    Ok(())
}

#[derive(Debug, Deserialize)]
struct TrampolineErrorJson {
    nssa_rc: i64,
    error: String,
}

#[derive(Debug, Deserialize)]
struct TrampolineSuccessJson {
    db_pages: u32,
    total_nssa_calls: u64,
    statements: Vec<NpkgStatementResult>,
}

/// System V AMD64 ABI trampoline with 16 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and
/// 6-callee-saved GPR + `%rsp` canary verification before & after every `.nssa` call.
const TRAMPOLINE_ASM: &str = r#"
.text
.p2align 4
.globl call_nssa4_abi_checked
.type call_nssa4_abi_checked, @function
call_nssa4_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -16384(%rsp), %r11
    movq $2048, %rbx
.Lnssa_vfs_poison:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lnssa_vfs_poison

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r11
    movq 0(%r11), %r10
    movq 8(%r11), %rdi
    movq 16(%r11), %rsi
    movq 24(%r11), %rdx
    movq 32(%r11), %rcx
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:
    movq 0(%rsp), %r11
    movq %rcx, 40(%r11)
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_nssa4_abi_checked, .-call_nssa4_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

/// Tiny dumb VFS `.npkg` trampoline: ZERO SQL parsing, ZERO B-tree logic, ZERO WAL logic.
/// Simply switches on the flat VDBE opcodes emitted by `.npkg`'s `sql_parse_to_vdbe` and
/// invokes `.npkg`'s `sql_pager_btree_exec` and `sql_wal_engine_exec` on `PROT_NONE`-flanked arenas.
const VFS_TRAMPOLINE_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define DB_ARENA_BYTES    524288U
#define WAL_ARENA_BYTES   262144U
#define SQL_ARENA_BYTES   4096U
#define VDBE_ARENA_BYTES  4096U
#define IO_ARENA_BYTES    4096U
#define PAGE_SIZE         4096U
#define WAL_HEADER_BYTES  32U
#define WAL_FRAME_BYTES   4120U
#define WAL_MAX_FRAMES    63U
#define VDBE_MAGIC        0x564442454E4F424CULL

typedef struct {
    void *fn;
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;
    uint64_t a3;
    uint64_t clobber;
} NssaCallArgs;

extern int64_t call_nssa4_abi_checked(NssaCallArgs *args);

typedef struct {
    uint8_t *base;
    uint8_t *payload;
    size_t total_sz;
    size_t payload_sz;
} GuardBuf;

static GuardBuf guard_alloc(size_t exact_bytes) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t payload_sz = ((exact_bytes + page - 1U) / page) * page;
    if (payload_sz < page) payload_sz = page;
    size_t total_sz = payload_sz + 2U * page;
    uint8_t *base = mmap(NULL, total_sz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *payload = base + page;
    if (mprotect(payload, payload_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    memset(payload, 0, payload_sz);
    GuardBuf g = { base, payload, total_sz, payload_sz };
    return g;
}

static void guard_free(GuardBuf g) {
    munmap(g.base, g.total_sz);
}

static GuardBuf load_exec_checked(const char *path, size_t expected_len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0 || (size_t)n != expected_len) {
        fprintf(stderr, "symbol file `%s` size mismatch: got %ld expected %zu\n", path, n, expected_len);
        fclose(f);
        exit(42);
    }
    GuardBuf g = guard_alloc(expected_len);
    if (fread(g.payload, 1, expected_len, f) != expected_len) { perror("fread"); fclose(f); exit(2); }
    fclose(f);
    if (mprotect(g.payload, g.payload_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
    return g;
}

static uint64_t g_total_calls = 0;

static int64_t invoke_nssa(void *fn, uint8_t *b0, uint8_t *b1, int64_t a2, int64_t a3) {
    NssaCallArgs args;
    args.fn = fn;
    args.a0 = (uint64_t)(uintptr_t)b0;
    args.a1 = (uint64_t)(uintptr_t)b1;
    args.a2 = (uint64_t)a2;
    args.a3 = (uint64_t)a3;
    args.clobber = 0;
    int64_t rc = call_nssa4_abi_checked(&args);
    g_total_calls++;
    if (args.clobber != 0) {
        fprintf(stderr, "ABI CLOBBER detected: mask=0x%" PRIx64 "\n", args.clobber);
        exit(3);
    }
    return rc;
}

static uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static int64_t get_i64_le(const uint8_t *p) {
    int64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

static void put_i64_le(uint8_t *p, int64_t v) {
    memcpy(p, &v, 8);
}

static uint32_t get_u32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static uint32_t read_u32_le_file(FILE *f) {
    uint8_t b[4];
    if (fread(b, 1, 4, f) != 4) { fprintf(stderr, "truncated stmts.bin\n"); exit(2); }
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

static size_t load_raw_arena(const char *path, uint8_t *dst, size_t max_bytes) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n <= 0) { fclose(f); return 0; }
    if ((size_t)n > max_bytes) { fprintf(stderr, "arena file too large\n"); fclose(f); exit(2); }
    size_t sz = (size_t)n;
    if (fread(dst, 1, sz, f) != sz) { perror("fread arena"); fclose(f); exit(2); }
    fclose(f);
    return sz;
}

static void write_raw_file(const char *path, const uint8_t *buf, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) { perror(path); exit(2); }
    if (len > 0 && fwrite(buf, 1, len, f) != len) { perror("fwrite"); fclose(f); exit(2); }
    fclose(f);
}

static void fail_json(int64_t rc, const char *msg) {
    printf("{\"nssa_rc\":%" PRId64 ",\"error\":\"%s\"}\n", rc, msg);
    exit(10);
}

static int db_is_initialized(const uint8_t *db) {
    static const uint8_t magic[16] = "SQLite format 3";
    return memcmp(db, magic, 16) == 0;
}

/* Flush committed pages into `.nssa` WAL engine (`sql_wal_engine_exec`). */
static uint64_t commit_to_wal_nssa(
    void *fn_wal,
    uint8_t *db,
    const uint8_t *tx_snap,
    uint8_t *wal,
    uint32_t page_count,
    uint64_t *ckpt_seq,
    size_t *out_wal_bytes
) {
    uint32_t dirty_pages[128];
    uint32_t dirty_n = 0;
    int snap_was_init = db_is_initialized(tx_snap);
    for (uint32_t p = 1; p <= page_count && p <= 127U; p++) {
        size_t off = (size_t)(p - 1U) * PAGE_SIZE;
        if (!snap_was_init || p == 1U || memcmp(db + off, tx_snap + off, PAGE_SIZE) != 0) {
            dirty_pages[dirty_n++] = p;
        }
    }
    if (dirty_n == 0) {
        return 0;
    }

    uint64_t committed_last_batch = 0;
    uint32_t idx = 0;
    while (idx < dirty_n) {
        uint32_t chunk = dirty_n - idx;
        if (chunk > WAL_MAX_FRAMES) chunk = WAL_MAX_FRAMES;
        (*ckpt_seq)++;
        int64_t rc = invoke_nssa(fn_wal, db, wal, 1 /* WAL_INIT */, (int64_t)(*ckpt_seq));
        if (rc != 0) fail_json(rc, "WAL_INIT failed in sql_wal_engine_exec");

        for (uint32_t j = 0; j < chunk; j++) {
            uint32_t pg = dirty_pages[idx + j];
            int64_t commit_db_pages = (j + 1U == chunk) ? (int64_t)page_count : 0LL;
            int64_t arg = (int64_t)pg | (commit_db_pages << 32);
            rc = invoke_nssa(fn_wal, db, wal, 2 /* WAL_APPEND_FRAME */, arg);
            if (rc <= 0) fail_json(rc, "WAL_APPEND_FRAME failed in sql_wal_engine_exec");
        }
        rc = invoke_nssa(fn_wal, db, wal, 4 /* WAL_VERIFY */, 0);
        if (rc != (int64_t)chunk) fail_json(rc, "WAL_VERIFY failed in sql_wal_engine_exec");
        committed_last_batch = (uint64_t)rc;
        *out_wal_bytes = WAL_HEADER_BYTES + (size_t)rc * WAL_FRAME_BYTES;
        idx += chunk;
    }
    return committed_last_batch;
}

typedef struct {
    uint64_t stmt_kind;
    int64_t rows_affected;
    int has_point_row;
    int64_t point_val;
    int has_agg_row;
    uint64_t agg_mask;
    int64_t agg_cnt;
    int64_t agg_sum;
    int64_t agg_min;
    int64_t agg_max;
    int has_integrity;
    int integrity_ok;
    uint64_t wal_committed_frames;
} StmtOut;

int main(int argc, char **argv) {
    if (argc != 13) {
        fprintf(stderr, "invalid args (%d)\n", argc);
        return 2;
    }

    size_t parser_len = (size_t)strtoull(argv[2], NULL, 10);
    size_t pager_len  = (size_t)strtoull(argv[4], NULL, 10);
    size_t wal_len    = (size_t)strtoull(argv[6], NULL, 10);
    const char *in_db_path   = argv[7];
    const char *in_wal_path  = argv[8];
    const char *stmts_path   = argv[9];
    const char *out_db_path  = argv[10];
    const char *out_wal_path = argv[11];
    int wal_mode = atoi(argv[12]) != 0;

    GuardBuf g_parser = load_exec_checked(argv[1], parser_len);
    GuardBuf g_pager  = load_exec_checked(argv[3], pager_len);
    GuardBuf g_wal_fn = load_exec_checked(argv[5], wal_len);

    GuardBuf g_db      = guard_alloc(DB_ARENA_BYTES);
    GuardBuf g_tx_snap = guard_alloc(DB_ARENA_BYTES);
    GuardBuf g_wal     = guard_alloc(WAL_ARENA_BYTES);
    GuardBuf g_io      = guard_alloc(IO_ARENA_BYTES);
    GuardBuf g_sql     = guard_alloc(SQL_ARENA_BYTES);
    GuardBuf g_vdbe    = guard_alloc(VDBE_ARENA_BYTES);

    (void)load_raw_arena(in_db_path, g_db.payload, DB_ARENA_BYTES);
    size_t wal_bytes_on_disk = 0;
    if (wal_mode) {
        size_t in_wal_sz = load_raw_arena(in_wal_path, g_wal.payload, WAL_ARENA_BYTES);
        if (in_wal_sz >= WAL_HEADER_BYTES) {
            int64_t rec = invoke_nssa(g_wal_fn.payload, g_db.payload, g_wal.payload, 3 /* WAL_RECOVER_AND_CHECKPOINT */, 0);
            if (rec < 0) fail_json(rec, "WAL_RECOVER_AND_CHECKPOINT failed on open");
            wal_bytes_on_disk = in_wal_sz;
        }
    }
    memcpy(g_tx_snap.payload, g_db.payload, DB_ARENA_BYTES);

    FILE *sf = fopen(stmts_path, "rb");
    if (!sf) { perror(stmts_path); return 2; }
    uint32_t num_stmts = read_u32_le_file(sf);

    StmtOut *outs = calloc(num_stmts > 0 ? num_stmts : 1U, sizeof(StmtOut));
    if (!outs) { perror("calloc"); fclose(sf); return 2; }

    int in_tx = 0;
    uint64_t ckpt_seq = 0;

    for (uint32_t si = 0; si < num_stmts; si++) {
        uint32_t slen = read_u32_le_file(sf);
        if (slen > SQL_ARENA_BYTES) {
            fclose(sf);
            fail_json(-100, "SQL statement exceeds 4096 B");
        }
        memset(g_sql.payload, 0, SQL_ARENA_BYTES);
        if (slen > 0 && fread(g_sql.payload, 1, slen, sf) != slen) {
            fclose(sf);
            fprintf(stderr, "truncated SQL body\n");
            return 2;
        }
        memset(g_vdbe.payload, 0, VDBE_ARENA_BYTES);

        int64_t prc = invoke_nssa(g_parser.payload, g_sql.payload, g_vdbe.payload, (int64_t)slen, 0);
        if (prc < 0) {
            fclose(sf);
            fail_json(prc, "sql_parse_to_vdbe rejected SQL");
        }

        uint64_t magic = get_u64_le(g_vdbe.payload + 0);
        if (magic != VDBE_MAGIC) {
            fclose(sf);
            fail_json(-200, "VDBE magic mismatch from sql_parse_to_vdbe");
        }
        uint64_t stmt_kind = get_u64_le(g_vdbe.payload + 8);
        int64_t arg2 = get_i64_le(g_vdbe.payload + 32);
        uint64_t num_ops = get_u64_le(g_vdbe.payload + 48);
        if (num_ops > 30U) {
            fclose(sf);
            fail_json(-201, "VDBE num_ops out of bounds");
        }

        StmtOut *so = &outs[si];
        so->stmt_kind = stmt_kind;

        for (uint64_t oi = 0; oi < num_ops; oi++) {
            size_t off = 64U + (size_t)oi * 32U;
            uint64_t opcode = get_u64_le(g_vdbe.payload + off + 0);
            int64_t p1 = get_i64_le(g_vdbe.payload + off + 8);
            int64_t p2 = get_i64_le(g_vdbe.payload + off + 16);
            int64_t p3 = get_i64_le(g_vdbe.payload + off + 24);

            switch (opcode) {
                case 1: /* VDBE_OP_INIT */
                    break;
                case 2: /* VDBE_OP_OPEN_RW */
                    if (p3 == 1) {
                        if (!db_is_initialized(g_db.payload)) {
                            int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 1 /* OP_INIT_DB */, 0);
                            if (rc != 0) { fclose(sf); fail_json(rc, "OP_INIT_DB failed"); }
                            if (wal_mode) {
                                g_db.payload[18] = 2;
                                g_db.payload[19] = 2;
                            }
                            if (!in_tx) {
                                memcpy(g_tx_snap.payload, g_db.payload, DB_ARENA_BYTES);
                            }
                        } else if (arg2 == 0) {
                            fclose(sf);
                            fail_json(-4, "table already exists");
                        }
                    } else if (!db_is_initialized(g_db.payload)) {
                        fclose(sf);
                        fail_json(-10, "database not initialized (run CREATE TABLE first)");
                    }
                    break;
                case 3: /* VDBE_OP_SEEK_ROWID */
                    put_i64_le(g_io.payload + 0, p1);
                    put_i64_le(g_io.payload + 8, 0);
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 3 /* OP_POINT_LOOKUP */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_POINT_LOOKUP failed"); }
                        if (stmt_kind == 3 && rc == 1) {
                            so->has_point_row = 1;
                            so->point_val = get_i64_le(g_io.payload + 8);
                        }
                    }
                    break;
                case 4: /* VDBE_OP_INSERT */
                    put_i64_le(g_io.payload + 0, p1);
                    put_i64_le(g_io.payload + 8, p2);
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 2 /* OP_INSERT_ROW */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_INSERT_ROW failed"); }
                        so->rows_affected += rc;
                    }
                    break;
                case 5: /* VDBE_OP_UPDATE */
                    put_i64_le(g_io.payload + 0, p1);
                    put_i64_le(g_io.payload + 8, p2);
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 5 /* OP_UPDATE_ROW */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_UPDATE_ROW failed"); }
                        so->rows_affected += rc;
                    }
                    break;
                case 6: /* VDBE_OP_DELETE */
                    put_i64_le(g_io.payload + 0, p1);
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 6 /* OP_DELETE_ROW */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_DELETE_ROW failed"); }
                        so->rows_affected += rc;
                    }
                    break;
                case 7: /* VDBE_OP_SCAN_AGG */
                    put_i64_le(g_io.payload + 0, p1);
                    put_i64_le(g_io.payload + 8, p2);
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 4 /* OP_RANGE_SCAN_AGG */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_RANGE_SCAN_AGG failed"); }
                        so->has_agg_row = 1;
                        so->agg_mask = (uint64_t)p3;
                        so->agg_cnt = get_i64_le(g_io.payload + 16);
                        so->agg_sum = get_i64_le(g_io.payload + 24);
                        so->agg_min = get_i64_le(g_io.payload + 32);
                        so->agg_max = get_i64_le(g_io.payload + 40);
                    }
                    break;
                case 9: /* VDBE_OP_TX_BEGIN */
                    memcpy(g_tx_snap.payload, g_db.payload, DB_ARENA_BYTES);
                    in_tx = 1;
                    break;
                case 10: /* VDBE_OP_TX_COMMIT */
                    if (wal_mode && db_is_initialized(g_db.payload)) {
                        uint32_t pc = get_u32_be(g_db.payload + 28);
                        so->wal_committed_frames = commit_to_wal_nssa(
                            g_wal_fn.payload, g_db.payload, g_tx_snap.payload, g_wal.payload,
                            pc, &ckpt_seq, &wal_bytes_on_disk
                        );
                    }
                    memcpy(g_tx_snap.payload, g_db.payload, DB_ARENA_BYTES);
                    in_tx = 0;
                    break;
                case 11: /* VDBE_OP_TX_ROLLBACK */
                    if (in_tx) {
                        memcpy(g_db.payload, g_tx_snap.payload, DB_ARENA_BYTES);
                        in_tx = 0;
                    }
                    break;
                case 12: /* VDBE_OP_VALIDATE */
                    {
                        int64_t rc = invoke_nssa(g_pager.payload, g_db.payload, g_io.payload, 7 /* OP_VALIDATE_DB */, 0);
                        if (rc < 0) { fclose(sf); fail_json(rc, "OP_VALIDATE_DB integrity check failed"); }
                        so->has_integrity = 1;
                        so->integrity_ok = 1;
                    }
                    break;
                case 13: /* VDBE_OP_HALT */
                    oi = num_ops;
                    break;
                default:
                    fclose(sf);
                    fail_json(-202, "unsupported VDBE opcode");
            }
        }

        /* Autocommit WAL flush when a mutating statement runs outside explicit BEGIN..COMMIT. */
        if (wal_mode && !in_tx && db_is_initialized(g_db.payload) &&
            (stmt_kind == 2 || stmt_kind == 6 || stmt_kind == 7)) {
            uint32_t pc = get_u32_be(g_db.payload + 28);
            so->wal_committed_frames = commit_to_wal_nssa(
                g_wal_fn.payload, g_db.payload, g_tx_snap.payload, g_wal.payload,
                pc, &ckpt_seq, &wal_bytes_on_disk
            );
            memcpy(g_tx_snap.payload, g_db.payload, DB_ARENA_BYTES);
        }
    }
    fclose(sf);

    uint32_t final_pages = 0;
    if (db_is_initialized(g_db.payload)) {
        final_pages = get_u32_be(g_db.payload + 28);
        if (final_pages >= 2U && final_pages <= 127U) {
            write_raw_file(out_db_path, g_db.payload, (size_t)final_pages * PAGE_SIZE);
        }
    }
    if (wal_mode && wal_bytes_on_disk >= WAL_HEADER_BYTES && wal_bytes_on_disk <= WAL_ARENA_BYTES) {
        write_raw_file(out_wal_path, g_wal.payload, wal_bytes_on_disk);
    }

    printf("{\"db_pages\":%u,\"total_nssa_calls\":%" PRIu64 ",\"statements\":[", final_pages, g_total_calls);
    for (uint32_t si = 0; si < num_stmts; si++) {
        const StmtOut *so = &outs[si];
        if (si > 0) printf(",");
        printf("{\"stmt_kind\":%" PRIu64 ",\"rows_affected\":%" PRId64 ",\"columns\":[",
               so->stmt_kind, so->rows_affected);
        if (so->stmt_kind == 3) {
            printf("\"val\"");
        } else if (so->has_agg_row) {
            int first = 1;
            if (so->agg_mask & 1ULL) { if (!first) printf(","); printf("\"COUNT(*)\""); first = 0; }
            if (so->agg_mask & 2ULL) { if (!first) printf(","); printf("\"SUM(val)\""); first = 0; }
            if (so->agg_mask & 4ULL) { if (!first) printf(","); printf("\"MIN(val)\""); first = 0; }
            if (so->agg_mask & 8ULL) { if (!first) printf(","); printf("\"MAX(val)\""); first = 0; }
        } else if (so->has_integrity) {
            printf("\"integrity_check\"");
        }
        printf("],\"rows\":[");
        if (so->has_point_row) {
            printf("[%" PRId64 "]", so->point_val);
        } else if (so->has_agg_row) {
            printf("[");
            int first = 1;
            if (so->agg_mask & 1ULL) {
                if (!first) printf(",");
                printf("%" PRId64, so->agg_cnt);
                first = 0;
            }
            if (so->agg_mask & 2ULL) {
                if (!first) printf(",");
                if (so->agg_cnt == 0) printf("null"); else printf("%" PRId64, so->agg_sum);
                first = 0;
            }
            if (so->agg_mask & 4ULL) {
                if (!first) printf(",");
                if (so->agg_cnt == 0) printf("null"); else printf("%" PRId64, so->agg_min);
                first = 0;
            }
            if (so->agg_mask & 8ULL) {
                if (!first) printf(",");
                if (so->agg_cnt == 0) printf("null"); else printf("%" PRId64, so->agg_max);
                first = 0;
            }
            printf("]");
        }
        printf("],\"integrity_status\":");
        if (so->has_integrity) {
            printf("\"%s\"", so->integrity_ok ? "ok" : "corrupt");
        } else {
            printf("null");
        }
        printf(",\"wal_committed_frames\":%" PRIu64 "}", so->wal_committed_frames);
    }
    printf("]}\n");

    free(outs);
    guard_free(g_vdbe);
    guard_free(g_sql);
    guard_free(g_io);
    guard_free(g_wal);
    guard_free(g_tx_snap);
    guard_free(g_db);
    guard_free(g_wal_fn);
    guard_free(g_pager);
    guard_free(g_parser);
    return 0;
}
"#;
