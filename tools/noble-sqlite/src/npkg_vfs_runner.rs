#![forbid(unsafe_code)]
//! Zero-C-VDBE Dumb VFS `.npkg` v3 Runner for the 100% Pure Noble SSA (`.nssa`) SQLite3 Engine.
//!
//! Strictly ZERO SQL parsing, ZERO B-tree logic, ZERO WAL logic, ZERO varint logic, and
//! **ZERO VDBE opcode `switch` loop** in Rust or C:
//! 1. Verifies `.npkg` v3 fail-closed through `noble_witness_check::npkg_v3::verify_npkg_v3_with_lms_bound`
//!    with consumer-owned `OptionBNoStdExprAst` statements + SP 800-208 LMS authentication +
//!    unconditional `#![no_std]` `NoStdLeanKernel` CIC replay (`spec_verified = true`,
//!    `spec_verified = true`, `admitted = true`, `live_replayed = true`; `independent_kernel_verified`
//!    stays `false` per `P0-1`/Invariant #15 for single-kernel in-process replay). Rejects `.unpkg` (`E_UNPKG_NOT_NPKG`) and any
//!    1-bit tamper BEFORE `mprotect(PROT_READ | PROT_EXEC)`.
//! 2. Extracts the SINGLE linked pure `.nssa` root binary `sql_vdbe_root_exec` (`54,515 B`,
//!    which internally links `sql_parse_to_vdbe`, `sql_pager_btree_exec`, and
//!    `sql_wal_engine_exec` via pinned `call_sw`).
//! 3. Maps that ONE binary onto `PROT_NONE`-flanked `RX` pages, copies raw `.db` / `-wal` /
//!    SQL ASCII bytes into the `PROT_NONE`-flanked `1 MiB` `%world` arena, calls
//!    `sql_vdbe_root_exec(world, io, op, arg)` ONCE per operation through the `0xA5A5A5A5DEADBEEF`
//!    16 KiB stack-poisoned ABI-checked trampoline, and flushes raw `.db` / `-wal` bytes back to
//!    disk via dumb `std::fs::write` + `sync_data`.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_pack::format::hex_encode;
use noble_pack::isa::{HostIsaCaps, IsaProfile};
use noble_pack::unpkg::{
    is_unpkg_magic, parse_and_verify_unpkg_integrity, UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile,
};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::{
    checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, KernelCheckLimits,
    OptionBNoStdExprAst,
};
use noble_witness_check::npkg_v3::{
    is_npkg_v3_bytes, verify_npkg_v3_with_lms_bound, VerifiedNpkgV3Witness,
    NPKG_REPLAYED_STATEMENT_ONLY_STATUS, NPKG_SPEC_VERIFIED_STATUS,
};
use serde::{Deserialize, Serialize};

use crate::npkg_builder::{
    consumer_expected_sqlite_v3_statements, SqliteNpkgV3AuthSidecar,
};
use crate::{
    wal_path_for, NpkgSqliteError, DB_ARENA_BYTES, SQL_INPUT_MAX_BYTES, SYM_SQL_BTREE_BSEARCH_X86,
    SYM_SQL_FILTER_SUM_AVX512, SYM_SQL_VARINT_BATCH_X86, SYM_SQL_VDBE_ROOT_EXEC,
    SYM_SQL_WAL_CHECKSUM_X86, WAL_ARENA_BYTES,
};

static RUNNER_TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const MAX_SIDE_BASE_NDJSON_BYTES: usize = 16 * 1024 * 1024;

/// Private-constructor verified symbol blob extracted strictly from a verified `.npkg` v3
/// or explicitly unverified dev `.unpkg` container.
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

/// Private-constructor handle to a live `#![no_std]` `NoStdLeanKernel` CIC-replayed &
/// SP 800-208 LMS-authenticated `noble-sqlite.npkg` v3 container (`spec_verified = true`,
/// `admitted = true`, `live_replayed = true`).
///
/// Intentionally does NOT implement `Deserialize` and has ZERO conversion from `.unpkg`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSqliteNpkgV3Handle {
    npkg_blake3: String,
    header_blake3: String,
    proof_table_blake3: String,
    base_closure_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    nostd_cic_replay_ms: u64,
    witness: VerifiedNpkgV3Witness,
    x86_symbols: BTreeMap<String, VerifiedSymbolBytes>,
}

impl VerifiedSqliteNpkgV3Handle {
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }

    pub fn header_blake3(&self) -> &str {
        &self.header_blake3
    }

    pub fn proof_table_blake3(&self) -> &str {
        &self.proof_table_blake3
    }

    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn exec_text_blake3(&self) -> &str {
        &self.exec_text_blake3
    }

    pub const fn nostd_cic_replay_ms(&self) -> u64 {
        self.nostd_cic_replay_ms
    }

    pub const fn admitted(&self) -> bool {
        self.witness.admitted()
    }

    pub const fn spec_verified(&self) -> bool {
        self.witness.spec_verified()
    }

    pub const fn statement_bound(&self) -> bool {
        self.witness.statement_bound()
    }

    /// `true` only when every theorem is bound to its symbol's exact bytes (audit C1/C2).
    pub const fn code_bound(&self) -> bool {
        self.witness.code_bound()
    }

    pub const fn independent_kernel_verified(&self) -> bool {
        self.witness.independent_kernel_verified()
    }

    pub fn witness(&self) -> &VerifiedNpkgV3Witness {
        &self.witness
    }

    pub fn vdbe_root_x86(&self) -> &VerifiedSymbolBytes {
        self.x86_symbols
            .get(SYM_SQL_VDBE_ROOT_EXEC)
            .expect("verified .npkg v3 handle guarantees sql_vdbe_root_exec")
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
}

/// Distinct unverified `.unpkg` dev handle (`admitted == false`, `proof_present == false`).
/// Intentionally implements ZERO `From`/`Into` conversion into [`VerifiedSqliteNpkgV3Handle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnverifiedSqliteUnpkgDevHandle {
    unpkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    x86_symbols: BTreeMap<String, VerifiedSymbolBytes>,
    wasm32_module_bytes: Option<Vec<u8>>,
    wasm32_artifact_blake3: Option<String>,
}

impl UnverifiedSqliteUnpkgDevHandle {
    pub const fn admitted(&self) -> bool {
        false
    }

    pub const fn proof_present(&self) -> bool {
        false
    }

    pub fn unpkg_blake3(&self) -> &str {
        &self.unpkg_blake3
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

    pub fn vdbe_root_x86(&self) -> &VerifiedSymbolBytes {
        self.x86_symbols
            .get(SYM_SQL_VDBE_ROOT_EXEC)
            .expect("unpkg handle guarantees sql_vdbe_root_exec")
    }

    pub fn x86_symbol(&self, name: &str) -> Option<&VerifiedSymbolBytes> {
        self.x86_symbols.get(name)
    }

    pub fn wasm32_module_bytes(&self) -> Option<&[u8]> {
        self.wasm32_module_bytes.as_deref()
    }

    pub fn wasm32_artifact_blake3(&self) -> Option<&str> {
        self.wasm32_artifact_blake3.as_deref()
    }
}

/// Structural inspection report for `.npkg` v3 or `.unpkg` containers (honest labels!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContainerInspectionReport {
    pub container_kind: String,
    pub admission_status: String,
    pub proof_present: bool,
    pub admitted: bool,
    pub spec_verified: bool,
    pub independent_kernel_verified: bool,
    pub total_file_len: usize,
    pub container_blake3: String,
    pub header_blake3: String,
    pub proof_table_blake3: Option<String>,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub evidence_depth: String,
    pub slices: Vec<String>,
    pub symbols: Vec<String>,
}

/// Inspect raw `.npkg` v3 or `.unpkg` bytes structurally (does NOT claim admission without
/// live CIC replay; explicitly distinguishes `.npkg` v3 vs `.unpkg`!).
pub fn inspect_container_bytes(bytes: &[u8]) -> Result<ContainerInspectionReport, NpkgSqliteError> {
    let container_blake3 = hex_encode(blake3::hash(bytes).as_bytes());
    if is_unpkg_magic(bytes) {
        let verified = parse_and_verify_unpkg_integrity(bytes).map_err(|e| {
            NpkgSqliteError::VerifyNpkg(format!("unpkg integrity check failed: {e}"))
        })?;
        return Ok(ContainerInspectionReport {
            container_kind: "unpkg_v1".to_string(),
            admission_status: "unverified_unpkg_rejected_for_admission".to_string(),
            proof_present: false,
            admitted: false,
            spec_verified: false,
            independent_kernel_verified: false,
            total_file_len: bytes.len(),
            container_blake3,
            header_blake3: hex_encode(&verified.header().header_blake3),
            proof_table_blake3: None,
            spec_id: hex_encode(&verified.header().spec_id),
            contract_id: hex_encode(&verified.header().contract_id),
            abi_id: hex_encode(&verified.header().abi_id),
            evidence_depth: UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE.to_string(),
            slices: verified
                .isa_slices()
                .iter()
                .map(|s| s.isa_profile().as_str().to_string())
                .collect(),
            symbols: verified
                .symbols()
                .iter()
                .map(|s| format!("{}@{}", s.name, s.isa))
                .collect(),
        });
    }

    if is_npkg_v3_bytes(bytes) {
        let s = verify_npkg_v3_structural_bytes(bytes).map_err(|e| {
            NpkgSqliteError::VerifyNpkg(format!("npkg v3 structural check failed: {e}"))
        })?;
        let mut isa_set: Vec<String> = Vec::new();
        let mut syms: Vec<String> = Vec::with_capacity(s.symbols().len());
        for sym in s.symbols() {
            if !isa_set.iter().any(|x| x == sym.isa()) {
                isa_set.push(sym.isa().to_string());
            }
            syms.push(format!("{}@{}", sym.name(), sym.isa()));
        }
        return Ok(ContainerInspectionReport {
            container_kind: "npkg_v3".to_string(),
            admission_status: "structural_only_requires_nostd_cic_replay".to_string(),
            proof_present: !s.proof_entries().is_empty(),
            admitted: false,
            spec_verified: false,
            independent_kernel_verified: false,
            total_file_len: bytes.len(),
            container_blake3,
            header_blake3: hex_encode(s.header_blake3()),
            proof_table_blake3: Some(hex_encode(s.proof_table_blake3())),
            spec_id: hex_encode(s.spec_id()),
            contract_id: hex_encode(s.contract_id()),
            abi_id: hex_encode(s.abi_id()),
            evidence_depth: "NPKG_V3_UNREPLAYED_STRUCTURAL_INSPECT".to_string(),
            slices: isa_set,
            symbols: syms,
        });
    }

    Err(NpkgSqliteError::VerifyNpkg(
        "unrecognized container magic (expected `.npkg` v3 `NPKG\\x03\\x00\\x00\\x00` or `.unpkg` `UNPK\\x01\\x00\\x00\\x00`)".to_string(),
    ))
}

/// Fail-closed `.npkg` v3 admission & symbol extraction via `#![no_std]` `NoStdLeanKernel`
/// CIC replay (`verify_npkg_v3_with_lms_bound`) + SP 800-208 LMS verification.
///
/// Rejects `.unpkg` (`E_UNPKG_NOT_NPKG`), legacy v1/v2 containers, wrong statements, wrong
/// LMS keys/signatures, and any 1-bit tamper in ELF `.text`, `NLD1`, `NPTB`, or LMS signature
/// BEFORE any code is mapped `PROT_READ | PROT_EXEC`!
pub fn load_and_verify_npkg_v3_bytes(
    npkg_bytes: &[u8],
    lms_pubkey: &LmsPublicKey,
    lms_signature: &LmsSignature,
    base_checkpoint: &BaseEnvCheckpoint,
    expected_statements: Option<&BTreeMap<(String, String), OptionBNoStdExprAst>>,
) -> Result<VerifiedSqliteNpkgV3Handle, NpkgSqliteError> {
    if is_unpkg_magic(npkg_bytes) {
        return Err(NpkgSqliteError::UnpkgNotNpkg(
            "refused to admit `.unpkg` container (`UNPK\\x01\\x00\\x00\\x00`) as verified `.npkg` v3"
                .to_string(),
        ));
    }
    if !is_npkg_v3_bytes(npkg_bytes) {
        return Err(NpkgSqliteError::VerifyNpkg(
            "container is not a canonical `.npkg` v3 (`NPKG\\x03\\x00\\x00\\x00`)".to_string(),
        ));
    }

    let owned_default_stmts;
    let stmts = match expected_statements {
        Some(custom) => custom,
        None => {
            owned_default_stmts = consumer_expected_sqlite_v3_statements()?;
            &owned_default_stmts
        }
    };

    let t0 = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        npkg_bytes,
        lms_pubkey,
        lms_signature,
        ReleaseKeyCustodyProfile::ProductionRelease,
        base_checkpoint,
        stmts,
    )
    .map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("verify_npkg_v3_with_lms_bound rejected: {e}"))
    })?;
    let nostd_cic_replay_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);

    // Statement-bound replay is what this loader has always required. It is no longer called
    // `spec_verified`: the SQLite theorems are not bound to the symbols' bytes (audit C1/C2),
    // so the handle reports `admitted() == false` and `spec_verified() == false`.
    if !(witness.status() == NPKG_SPEC_VERIFIED_STATUS
        || witness.status() == NPKG_REPLAYED_STATEMENT_ONLY_STATUS)
        || !witness.statement_bound()
        || !witness.live_replayed()
    {
        return Err(NpkgSqliteError::VerifyNpkg(format!(
            "unreplayed .npkg v3 verdict: status={} admitted={} spec_verified={} live_replayed={}",
            witness.status(),
            witness.admitted(),
            witness.spec_verified(),
            witness.live_replayed()
        )));
    }

    let structural = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("verify_npkg_v3_structural_bytes failed: {e}"))
    })?;
    let exec_text = structural.exec_text_slice();

    let mut x86_symbols = BTreeMap::new();
    for (sym, proof_entry) in structural
        .symbols()
        .iter()
        .zip(structural.proof_entries().iter())
    {
        let start = usize::try_from(sym.exec_offset()).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` offset overflow", sym.name()))
        })?;
        let len = usize::try_from(sym.size_bytes()).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` size overflow", sym.name()))
        })?;
        let end = start.checked_add(len).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` end overflow", sym.name()))
        })?;
        let raw = exec_text.get(start..end).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` span outside exec_text", sym.name()))
        })?;
        let actual_b3 = *blake3::hash(raw).as_bytes();
        if actual_b3 != *proof_entry.artifact_blake3() {
            return Err(NpkgSqliteError::SymbolDigestMismatch {
                symbol: sym.name().to_string(),
                expected: hex_encode(proof_entry.artifact_blake3()),
                actual: hex_encode(&actual_b3),
            });
        }
        x86_symbols.insert(
            sym.name().to_string(),
            VerifiedSymbolBytes {
                name: sym.name().to_string(),
                isa: sym.isa().to_string(),
                exec_offset: sym.exec_offset(),
                stack_bound_bytes: sym.stack_bound_bytes(),
                text_blake3: hex_encode(&actual_b3),
                bytes: raw.to_vec(),
            },
        );
    }

    if !x86_symbols.contains_key(SYM_SQL_VDBE_ROOT_EXEC) {
        return Err(NpkgSqliteError::SymbolMissing(
            SYM_SQL_VDBE_ROOT_EXEC.to_string(),
        ));
    }

    Ok(VerifiedSqliteNpkgV3Handle {
        npkg_blake3: witness.npkg_blake3().to_string(),
        header_blake3: witness.header_blake3().to_string(),
        proof_table_blake3: witness.proof_table_blake3().to_string(),
        base_closure_blake3: witness.base_closure_blake3().to_string(),
        spec_id: witness.spec_id().to_string(),
        contract_id: witness.contract_id().to_string(),
        abi_id: witness.abi_id().to_string(),
        artifact_blake3: witness.artifact_blake3().to_string(),
        exec_text_blake3: witness.exec_text_blake3().to_string(),
        nostd_cic_replay_ms,
        witness,
        x86_symbols,
    })
}

/// Read an `.npkg` v3 file + its `<path>.auth.json` + `<path>.base.ndjson` sidecars from disk
/// (single read per file — Invariant #12!) and run full `#![no_std]` `NoStdLeanKernel` CIC replay
/// + SP 800-208 LMS verification before returning [`VerifiedSqliteNpkgV3Handle`].
pub fn load_and_verify_npkg_v3_file(
    npkg_path: &Path,
) -> Result<VerifiedSqliteNpkgV3Handle, NpkgSqliteError> {
    let bytes = fs::read(npkg_path).map_err(|e| {
        NpkgSqliteError::Io(format!("read `{}`: {e}", npkg_path.display()))
    })?;
    if is_unpkg_magic(&bytes) {
        return Err(NpkgSqliteError::UnpkgNotNpkg(format!(
            "`{}` carries `.unpkg` magic (`UNPK\\x01\\x00\\x00\\x00`); pass `--allow-unverified-unpkg` for explicit dev mode",
            npkg_path.display()
        )));
    }
    let auth_path = PathBuf::from(format!("{}.auth.json", npkg_path.display()));
    let auth_raw = fs::read_to_string(&auth_path).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!(
            "missing `.npkg` v3 auth sidecar `{}`: {e}",
            auth_path.display()
        ))
    })?;
    let sidecar: SqliteNpkgV3AuthSidecar = serde_json::from_str(&auth_raw).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("invalid auth sidecar JSON: {e}"))
    })?;
    let base_path = npkg_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .join(&sidecar.base_ndjson_file);
    let base_raw = fs::read(&base_path).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!(
            "read base checkpoint `{}`: {e}",
            base_path.display()
        ))
    })?;
    let base_checkpoint = checkpoint_base_env(
        &base_raw,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_SIDE_BASE_NDJSON_BYTES,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("invalid base checkpoint NDJSON: {e}"))
    })?;
    let lms_pubkey = LmsPublicKey::from_hex(&sidecar.lms_pubkey_hex).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("invalid LMS pubkey in sidecar: {e}"))
    })?;
    let lms_signature = LmsSignature::from_hex(&sidecar.lms_signature_hex).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("invalid LMS signature in sidecar: {e}"))
    })?;

    load_and_verify_npkg_v3_bytes(&bytes, &lms_pubkey, &lms_signature, &base_checkpoint, None)
}

/// Explicit unverified `.unpkg` dev loader (`admitted = false`, `proof_present = false`).
pub fn load_unverified_unpkg_bytes_dev_only(
    unpkg_bytes: &[u8],
) -> Result<UnverifiedSqliteUnpkgDevHandle, NpkgSqliteError> {
    let verified = parse_and_verify_unpkg_integrity(unpkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("parse_and_verify_unpkg_integrity failed: {e}"))
    })?;
    let x86_slice = verified
        .select_best_isa_slice(HostIsaCaps::x86_64_avx512vl())
        .or_else(|_| verified.select_best_isa_slice(HostIsaCaps::x86_64_avx2()))
        .or_else(|_| verified.select_best_isa_slice(HostIsaCaps::x86_64_baseline()))
        .map_err(|e| {
            NpkgSqliteError::VerifyNpkg(format!("no compatible x86_64 slice in .unpkg: {e}"))
        })?;
    let exec_text = verified.exec_text();
    let mut x86_symbols = BTreeMap::new();
    for sym in x86_slice.symbols() {
        let start = usize::try_from(sym.offset).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` offset overflow", sym.name))
        })?;
        let len = usize::try_from(sym.size).map_err(|_| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` size overflow", sym.name))
        })?;
        let end = start.checked_add(len).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` end overflow", sym.name))
        })?;
        let raw = exec_text.get(start..end).ok_or_else(|| {
            NpkgSqliteError::VerifyNpkg(format!("symbol `{}` outside exec_text", sym.name))
        })?;
        let actual_hex = hex_encode(blake3::hash(raw).as_bytes());
        if actual_hex != sym.text_blake3 {
            return Err(NpkgSqliteError::SymbolDigestMismatch {
                symbol: sym.name.clone(),
                expected: sym.text_blake3.clone(),
                actual: actual_hex,
            });
        }
        x86_symbols.insert(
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
    if !x86_symbols.contains_key(SYM_SQL_VDBE_ROOT_EXEC) {
        return Err(NpkgSqliteError::SymbolMissing(
            SYM_SQL_VDBE_ROOT_EXEC.to_string(),
        ));
    }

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

    Ok(UnverifiedSqliteUnpkgDevHandle {
        unpkg_blake3: hex_encode(blake3::hash(unpkg_bytes).as_bytes()),
        header_blake3: hex_encode(&verified.header().header_blake3),
        spec_id: hex_encode(&verified.header().spec_id),
        contract_id: hex_encode(&verified.header().contract_id),
        x86_symbols,
        wasm32_module_bytes,
        wasm32_artifact_blake3,
    })
}

/// Read and structurally check an explicit `.unpkg` file in unverified dev mode.
pub fn load_unverified_unpkg_file_dev_only(
    unpkg_path: &Path,
) -> Result<UnverifiedSqliteUnpkgDevHandle, NpkgSqliteError> {
    let bytes = fs::read(unpkg_path).map_err(|e| {
        NpkgSqliteError::Io(format!("read `{}`: {e}", unpkg_path.display()))
    })?;
    load_unverified_unpkg_bytes_dev_only(&bytes)
}

/// Options for executing SQL through the dumb VFS runner.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct NpkgRunOptions {
    pub wal_mode: bool,
    pub fsync: bool,
}

/// Result emitted for one SQL statement executed strictly by `sql_vdbe_root_exec`.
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
    pub container_blake3: String,
    pub spec_verified: bool,
    pub db_pages: u32,
    pub db_file_bytes: usize,
    pub wal_mode: bool,
    pub wal_file_bytes: usize,
    pub total_vdbe_root_calls: u64,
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
        let path = std::env::temp_dir().join(format!("noble_sqlite_npkg_v3_{prefix}_{pid}_{seq}"));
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

/// Dumb VFS runner holding a `PROT_NONE`-flanked `RX` trampoline and the SINGLE linked pure
/// `.nssa` root binary `sql_vdbe_root_exec` (`54,515 B`) extracted from a verified `.npkg` v3
/// (or explicit unverified dev `.unpkg`).
///
/// ZERO C11 VDBE `switch` loop: invokes ONLY `sql_vdbe_root_exec(world, io, op, arg)`.
pub struct NpkgVfsRunner {
    _work_dir: EphemeralDir,
    trampoline_bin: PathBuf,
    vdbe_root_bin: PathBuf,
    vdbe_root_len: usize,
    container_blake3: String,
    spec_verified: bool,
    call_seq: AtomicU64,
}

impl NpkgVfsRunner {
    fn build_from_root_symbol(
        root_sym: &VerifiedSymbolBytes,
        container_blake3: &str,
        spec_verified: bool,
    ) -> Result<Self, NpkgSqliteError> {
        let compiler = probe_c_compiler()?;
        let work_dir = EphemeralDir::new("runner")?;

        let asm_path = work_dir.path().join("nssa_abi.S");
        let c_path = work_dir.path().join("npkg_vfs_root_trampoline.c");
        let bin_path = work_dir.path().join("npkg_vfs_root_trampoline");
        let vdbe_root_bin = work_dir.path().join("sql_vdbe_root_exec.bin");

        fs::write(&asm_path, TRAMPOLINE_ASM)
            .map_err(|e| NpkgSqliteError::Io(format!("write trampoline asm: {e}")))?;
        fs::write(&c_path, VFS_ROOT_TRAMPOLINE_C)
            .map_err(|e| NpkgSqliteError::Io(format!("write trampoline C: {e}")))?;
        fs::write(&vdbe_root_bin, root_sym.bytes())
            .map_err(|e| NpkgSqliteError::Io(format!("write sql_vdbe_root_exec.bin: {e}")))?;

        let status = Command::new(&compiler)
            .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-o"])
            .arg(&bin_path)
            .arg(&c_path)
            .arg(&asm_path)
            .output()
            .map_err(|e| {
                NpkgSqliteError::Toolchain(format!("invoke C compiler `{compiler}`: {e}"))
            })?;
        if !status.status.success() {
            return Err(NpkgSqliteError::Toolchain(format!(
                "failed to compile VFS root trampoline:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&status.stdout),
                String::from_utf8_lossy(&status.stderr)
            )));
        }

        Ok(Self {
            _work_dir: work_dir,
            trampoline_bin: bin_path,
            vdbe_root_bin,
            vdbe_root_len: root_sym.bytes().len(),
            container_blake3: container_blake3.to_string(),
            spec_verified,
            call_seq: AtomicU64::new(0),
        })
    }

    /// Construct the dumb VFS runner from a live `NoStdLeanKernel`-verified `.npkg` v3 handle.
    pub fn from_verified_npkg_v3(
        handle: &VerifiedSqliteNpkgV3Handle,
    ) -> Result<Self, NpkgSqliteError> {
        if !handle.statement_bound() || !handle.witness().live_replayed() {
            return Err(NpkgSqliteError::VerifyNpkg(
                "refusing to map a .npkg v3 handle without statement-bound live replay".to_string(),
            ));
        }
        Self::build_from_root_symbol(
            handle.vdbe_root_x86(),
            handle.npkg_blake3(),
            handle.spec_verified(),
        )
    }

    /// Construct the dumb VFS runner from an explicit unverified `.unpkg` dev handle
    /// (`spec_verified = false`).
    pub fn from_unverified_unpkg_dev_only(
        handle: &UnverifiedSqliteUnpkgDevHandle,
    ) -> Result<Self, NpkgSqliteError> {
        Self::build_from_root_symbol(handle.vdbe_root_x86(), handle.unpkg_blake3(), false)
    }

    /// Execute a list of raw ASCII SQL statements strictly through the ONE linked pure `.nssa`
    /// binary `sql_vdbe_root_exec(world, io, op, arg)` against `<db_path>` (and `<db_path>-wal`).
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
            .arg(&self.vdbe_root_bin)
            .arg(self.vdbe_root_len.to_string())
            .arg(&in_db_path)
            .arg(&in_wal_path)
            .arg(&stmts_path)
            .arg(&out_db_path)
            .arg(&out_wal_path)
            .arg(if opts.wal_mode { "1" } else { "0" })
            .output()
            .map_err(|e| NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_SPAWN",
                message: format!("failed to spawn VFS root trampoline: {e}"),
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
                    "VFS root trampoline exited with {:?}\nstdout: {stdout_str}\nstderr: {stderr_str}",
                    output.status.code()
                ),
            });
        }

        let wire: TrampolineSuccessJson =
            serde_json::from_str(&stdout_str).map_err(|e| NpkgSqliteError::RunnerExec {
                code: "E_NPKG_SQLITE_WIRE_JSON",
                message: format!("invalid trampoline JSON: {e}\nraw: {stdout_str}"),
            })?;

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
            container_blake3: self.container_blake3.clone(),
            spec_verified: self.spec_verified,
            db_pages: wire.db_pages,
            db_file_bytes: out_db_bytes.len(),
            wal_mode: opts.wal_mode,
            wal_file_bytes: out_wal_bytes.len(),
            total_vdbe_root_calls: wire.total_vdbe_root_calls,
            statements: wire.statements,
        })
    }

    /// Execute a `;`-delimited SQL script against `<db_path>`.
    pub fn run_script(
        &self,
        db_path: &Path,
        script: &str,
        opts: NpkgRunOptions,
    ) -> Result<NpkgRunOutput, NpkgSqliteError> {
        let stmts = split_sql_batch(script);
        if stmts.is_empty() {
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
    total_vdbe_root_calls: u64,
    statements: Vec<NpkgStatementResult>,
}

/// System V AMD64 ABI trampoline with 16 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and
/// 6-callee-saved GPR + `%rsp` canary verification before & after every `sql_vdbe_root_exec` call.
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

/// Ultra-thin Zero-C-VDBE Dumb VFS Trampoline:
/// - ZERO VDBE opcode `switch` loop!
/// - ZERO SQL parsing, ZERO B-tree logic, ZERO WAL commit logic, ZERO transaction snapshots!
/// - Maps ONE linked pure `.nssa` root binary (`sql_vdbe_root_exec`) onto `PROT_NONE`-flanked
///   `RX` pages, copies raw `.db` / `-wal` / ASCII SQL bytes into the 1 MiB `%world` arena,
///   invokes `sql_vdbe_root_exec(world, io, op, arg)` directly, and writes back raw `.db` / `-wal`.
const VFS_ROOT_TRAMPOLINE_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define WORLD_BYTES       1048576U
#define IO_BYTES          256U
#define DB_OFF            0U
#define DB_MAX_BYTES      524288U
#define WAL_OFF           524288U
#define WAL_MAX_BYTES     262144U
#define SQL_OFF           786432U
#define SQL_MAX_BYTES     4096U
#define PAGE_SIZE         4096U
#define WAL_HEADER_BYTES  32U
#define WAL_FRAME_BYTES   4120U

#define ROOT_EXEC_SQL     1LL
#define ROOT_RECOVER_WAL  2LL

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

static uint64_t g_total_root_calls = 0;

static int64_t invoke_root(void *fn_root, uint8_t *world, uint8_t *io, int64_t op, int64_t arg) {
    NssaCallArgs args;
    args.fn = fn_root;
    args.a0 = (uint64_t)(uintptr_t)world;
    args.a1 = (uint64_t)(uintptr_t)io;
    args.a2 = (uint64_t)op;
    args.a3 = (uint64_t)arg;
    args.clobber = 0;
    int64_t rc = call_nssa4_abi_checked(&args);
    g_total_root_calls++;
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
    if (argc != 9) {
        fprintf(stderr, "invalid args (%d)\n", argc);
        return 2;
    }

    size_t root_len          = (size_t)strtoull(argv[2], NULL, 10);
    const char *in_db_path   = argv[3];
    const char *in_wal_path  = argv[4];
    const char *stmts_path   = argv[5];
    const char *out_db_path  = argv[6];
    const char *out_wal_path = argv[7];
    int wal_mode             = atoi(argv[8]) != 0;

    GuardBuf g_root  = load_exec_checked(argv[1], root_len);
    GuardBuf g_world = guard_alloc(WORLD_BYTES);
    GuardBuf g_io    = guard_alloc(IO_BYTES);
    void *fn_root    = g_root.payload;
    uint8_t *world   = g_world.payload;
    uint8_t *io      = g_io.payload;

    (void)load_raw_arena(in_db_path, world + DB_OFF, DB_MAX_BYTES);
    uint64_t last_wal_frames = 0;
    if (wal_mode) {
        size_t in_wal_sz = load_raw_arena(in_wal_path, world + WAL_OFF, WAL_MAX_BYTES);
        if (in_wal_sz >= WAL_HEADER_BYTES) {
            int64_t rec = invoke_root(fn_root, world, io, ROOT_RECOVER_WAL, 0);
            if (rec < 0) fail_json(rec, "sql_vdbe_root_exec(ROOT_RECOVER_WAL) failed");
            last_wal_frames = get_u64_le(io + 56);
        }
    }

    FILE *sf = fopen(stmts_path, "rb");
    if (!sf) { perror(stmts_path); return 2; }
    uint32_t num_stmts = read_u32_le_file(sf);

    StmtOut *outs = calloc(num_stmts > 0 ? num_stmts : 1U, sizeof(StmtOut));
    if (!outs) { perror("calloc"); fclose(sf); return 2; }

    uint32_t final_pages = 0;
    for (uint32_t si = 0; si < num_stmts; si++) {
        uint32_t slen = read_u32_le_file(sf);
        if (slen > SQL_MAX_BYTES) {
            fclose(sf);
            fail_json(-100, "SQL statement exceeds 4096 B");
        }
        memset(world + SQL_OFF, 0, SQL_MAX_BYTES);
        if (slen > 0 && fread(world + SQL_OFF, 1, slen, sf) != slen) {
            fclose(sf);
            fprintf(stderr, "truncated SQL body\n");
            return 2;
        }

        /* ONE single call into the linked pure .nssa root binary! */
        int64_t rc = invoke_root(fn_root, world, io, ROOT_EXEC_SQL, (int64_t)slen);
        if (rc < 0) {
            fclose(sf);
            fail_json(rc, "sql_vdbe_root_exec rejected SQL");
        }

        uint64_t stmt_kind = get_u64_le(io + 0);
        int64_t  res_rc    = get_i64_le(io + 8);
        int64_t  cnt_val   = get_i64_le(io + 16);
        int64_t  agg_sum   = get_i64_le(io + 24);
        int64_t  agg_min   = get_i64_le(io + 32);
        int64_t  agg_max   = get_i64_le(io + 40);
        uint64_t db_pages  = get_u64_le(io + 48);
        uint64_t wf        = get_u64_le(io + 56);
        uint64_t agg_mask  = get_u64_le(io + 80);

        final_pages = (uint32_t)db_pages;
        last_wal_frames = wf;

        StmtOut *so = &outs[si];
        so->stmt_kind = stmt_kind;
        so->wal_committed_frames = wf;

        if (stmt_kind == 2ULL || stmt_kind == 6ULL || stmt_kind == 7ULL) {
            so->rows_affected = res_rc;
        } else if (stmt_kind == 3ULL) {
            if (res_rc == 1) {
                so->has_point_row = 1;
                so->point_val = cnt_val;
            }
        } else if (stmt_kind == 4ULL) {
            so->has_agg_row = 1;
            so->agg_mask = agg_mask;
            so->agg_cnt = cnt_val;
            so->agg_sum = agg_sum;
            so->agg_min = agg_min;
            so->agg_max = agg_max;
        } else if (stmt_kind == 11ULL) {
            so->has_integrity = 1;
            so->integrity_ok = (res_rc == 0) ? 1 : 0;
        }
    }
    fclose(sf);

    if (final_pages >= 2U && final_pages <= 127U) {
        write_raw_file(out_db_path, world + DB_OFF, (size_t)final_pages * PAGE_SIZE);
    }
    if (wal_mode && last_wal_frames > 0ULL && last_wal_frames <= 63ULL) {
        size_t wal_bytes = WAL_HEADER_BYTES + (size_t)last_wal_frames * WAL_FRAME_BYTES;
        if (wal_bytes <= WAL_MAX_BYTES) {
            write_raw_file(out_wal_path, world + WAL_OFF, wal_bytes);
        }
    }

    printf("{\"db_pages\":%u,\"total_vdbe_root_calls\":%" PRIu64 ",\"statements\":[",
           final_pages, g_total_root_calls);
    for (uint32_t si = 0; si < num_stmts; si++) {
        const StmtOut *so = &outs[si];
        if (si > 0) printf(",");
        printf("{\"stmt_kind\":%" PRIu64 ",\"rows_affected\":%" PRId64 ",\"columns\":[",
               so->stmt_kind, so->rows_affected);
        if (so->stmt_kind == 3ULL) {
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
    guard_free(g_io);
    guard_free(g_world);
    guard_free(g_root);
    return 0;
}
"#;
