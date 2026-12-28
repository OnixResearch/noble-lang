#![forbid(unsafe_code)]
//! Unified `noble` CLI Verified Workflow Coordinator & 4-Layer Content-Addressed `.noble-cache/`.
//!
//! Requirements covered:
//! - `r[NCLI-UX-01]`: Cohesive `build`, `verify`, `pack`, `run`, `inspect`, and `view` subcommands
//!   with deterministic JSON/human output and zero-config workspace discovery.
//! - `r[NCLI-CACHE-01]`: Content-addressed `.noble-cache/` keyed by 4-layer identity + verifier
//!   closure `(spec_id, contract_id, abi_id, artifact_blake3, verifier_closure_sha256)`, wired to
//!   Verus-verified `text_early_cutoff`, 4-layer semantic early cutoff, and monotone
//!   `caller_admitted_under_tighter_callee`, with 1-bit disk tamper detection.
//! - `r[NCLI-DEFAULT-01]`: Default fail-closed `spec_verified` admission in `verify` and `run`,
//!   refusing `authenticated_unreplayed`, `compilation_verified`-only, or unverified artifacts with
//!   `E_NCLI_UNVERIFIED_EXEC_FORBIDDEN` before any RX page mapping.
//!
//! Trust Boundary:
//! - Untrusted UX coordinator ONLY: NEVER mints `ReleaseReceipt`s and NEVER synthesizes
//!   `independent_kernel_verified: true`. All structural `.npkg`, `.nsto`, `NLD1`, and W^X checks
//!   delegate strictly to `noble-verify-core` (`NoStdLeanKernel`, `verify_npkg_structural_bytes`,
//!   `decode_binary_delta_export`, `evaluate_floating_npkg_cutoff_from_bytes`,
//!   `SimulatedWxMemoryPort`) or consumer-owned sibling binaries (`noble-pcc` /
//!   `noble-witness-check`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::CoreStr;
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path, ReadRegularFileError,
};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export, MAX_DELTA_WIRE_BYTES, NLD1_SCHEMA_ID,
};
use noble_verify_core::lean_kernel_nostd::{
    BaseCheckpointRoots, DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreIsaProfile, NpkgElfKind,
    NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_KNOWN_FLAGS_MASK, NPKG_MAX_FILE_BYTES, NPKG_MAX_ISA_SLICES, NPKG_MAX_METADATA_BYTES,
    NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3Auth, NpkgV3ReplayPolicy,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::ports::{NoStdLeanKernel, NOSTD_LEAN_KERNEL_ID};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::store_linked::{
    enforce_single_executable_container_magic, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_verify_core::{evaluate_floating_npkg_cutoff_from_bytes, FloatingNpkgEarlyCutoff};
use noble_verify_ext::flat_ssa_dag::{FlatDagArena, FLAT_DAG_WIRE_MAGIC, MAX_FLAT_DAG_BYTES};
use noble_verify_ext::recipe::{
    evaluate_semantic_early_cutoff, validate_blake3_hex64, verify_caller_import_compatibility,
    RecipeLayerIdentity, SemanticCutoffDecision,
};
use serde_json::{json, Value};

use crate::dag_cli::DagInputKind;
use crate::nfd1_view::{render_store_world_prog_as_nssa, DEFAULT_NFD1_VIEW_FN_NAME};
use crate::view::{parse_nssa_for_view, run_view_cli, ParsedNssaViewModel};

/// Fail-closed denial code when an artifact lacks `spec_verified` admission in `verify` / `run`.
pub const E_NCLI_UNVERIFIED_EXEC_FORBIDDEN: &str = "E_NCLI_UNVERIFIED_EXEC_FORBIDDEN";
/// Fail-closed denial code when any cached `.noble-cache/` file fails digest or structural re-verification.
pub const E_NCLI_CACHE_TAMPERED: &str = "E_NCLI_CACHE_TAMPERED";
/// Fail-closed denial code when canonical `.nssa` input is malformed (e.g. rendered Rust/C view).
pub const E_NCLI_INVALID_NSSA: &str = "E_NCLI_INVALID_NSSA";
/// Fail-closed denial code when `.npkg` / `.nsto` / `.nld1` / evidence artifact is malformed.
pub const E_NCLI_INVALID_ARTIFACT: &str = "E_NCLI_INVALID_ARTIFACT";
/// Fail-closed denial code when a spec dossier JSON fails validation.
pub const E_NCLI_INVALID_DOSSIER: &str = "E_NCLI_INVALID_DOSSIER";
/// Fail-closed denial code for invalid CLI usage or missing required arguments.
pub const E_NCLI_USAGE: &str = "E_NCLI_USAGE";
/// Fail-closed denial code for filesystem or bounded-read I/O errors.
pub const E_NCLI_IO: &str = "E_NCLI_IO";
/// Fail-closed denial code when `.npkg` packing or execution lacks mandatory embedded `NLD1` proofs.
pub const E_NPKG_PROOF_REQUIRED: &str = "E_NPKG_PROOF_REQUIRED";
/// Fail-closed denial code when `.unpkg` magic (`UNPK\x01\x00\x00\x00`) is presented where `.npkg` is required.
pub const E_UNPKG_NOT_NPKG: &str = "E_UNPKG_NOT_NPKG";
/// Fail-closed denial code when attempting to execute an `.unpkg` container (always forbidden).
pub const E_UNPKG_EXECUTION_FORBIDDEN: &str = "E_UNPKG_EXECUTION_FORBIDDEN";
/// Fail-closed denial code when `.unpkg` magic, structure, zero-padding, or BLAKE3 integrity fails.
pub const E_UNPKG_CORRUPT: &str = "E_UNPKG_CORRUPT";

/// Distinct 8-byte wire magic for unverified `.unpkg` containers (`version = 1`).
pub const UNPKG_MAGIC: [u8; 8] = *b"UNPK\x01\x00\x00\x00";
/// Canonical wire version for `.unpkg` containers.
pub const UNPKG_VERSION: u32 = 1;
/// Explicit honesty label for `.unpkg` integrity-only inspection (never proof, never admission).
pub const UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE: &str = "UNVERIFIED_UNPKG_INTEGRITY_ONLY";
const NPKG_MAGIC_V3_BYTES: [u8; 8] = *b"NPKG\x03\x00\x00\x00";

/// Returns `true` iff `bytes` begins with the canonical 8-byte `.unpkg` wire magic.
pub fn is_unpkg_magic(bytes: &[u8]) -> bool {
    bytes.len() >= UNPKG_MAGIC.len() && bytes[0..UNPKG_MAGIC.len()] == UNPKG_MAGIC
}

fn has_unpkg_extension_shared(path: &Path, param_0: &'static str) -> bool {
    path.extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case(param_0))
}

/// Returns `true` iff `path` has a `.unpkg` extension (case-insensitive).
pub fn has_unpkg_extension(path: &Path) -> bool {
    self::has_unpkg_extension_shared(path, "unpkg")
}

/// Returns `true` iff `path` has a `.npkg` extension (case-insensitive).
pub fn has_npkg_extension(path: &Path) -> bool {
    self::has_unpkg_extension_shared(path, "npkg")
}

/// Verified symbol entry from an unverified `.unpkg` container.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedUnpkgSymbol {
    pub name: String,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa: String,
}

/// Verified fat-slice record from an unverified `.unpkg` container.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedUnpkgFatSlice {
    pub isa_profile: NpkgCoreIsaProfile,
    pub payload_offset: u64,
    pub payload_size_bytes: u64,
    pub artifact_blake3: [u8; 32],
}

/// Private-constructor structural & BLAKE3 integrity view of an unverified `.unpkg` container.
///
/// Intentionally implements ZERO conversion into `.npkg` views and always stamps
/// `admitted() == false`, `proof_present() == false`, and
/// `evidence_depth() == "UNVERIFIED_UNPKG_INTEGRITY_ONLY"`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedUnpkgView {
    version: u32,
    flags: u32,
    elf_kind: NpkgElfKind,
    is_fat_multi_isa: bool,
    total_file_len: u64,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    header_blake3: [u8; 32],
    symtab_off: u64,
    symtab_count: u32,
    symtab_blake3: [u8; 32],
    metadata_off: u64,
    metadata_len: u64,
    metadata_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: [u8; 32],
    payload_off: u64,
    payload_len: u64,
    payload_blake3: [u8; 32],
    witness_off: u64,
    witness_len: u64,
    witness_blake3: [u8; 32],
    approval_off: u64,
    approval_len: u64,
    approval_blake3: [u8; 32],
    symbols: Vec<VerifiedUnpkgSymbol>,
    fat_slices: Vec<VerifiedUnpkgFatSlice>,
}

impl VerifiedUnpkgView {
    pub const fn admitted(&self) -> bool {
        false
    }
    pub const fn proof_present(&self) -> bool {
        false
    }
    pub const fn evidence_depth(&self) -> &'static str {
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    }
    pub const fn version(&self) -> u32 {
        self.version
    }
    pub const fn flags(&self) -> u32 {
        self.flags
    }
    pub const fn elf_kind(&self) -> NpkgElfKind {
        self.elf_kind
    }
    pub const fn is_fat_multi_isa(&self) -> bool {
        self.is_fat_multi_isa
    }
    pub const fn total_file_len(&self) -> u64 {
        self.total_file_len
    }
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    pub const fn header_blake3(&self) -> &[u8; 32] {
        &self.header_blake3
    }
    pub const fn symtab_off(&self) -> u64 {
        self.symtab_off
    }
    pub const fn symtab_count(&self) -> u32 {
        self.symtab_count
    }
    pub const fn symtab_blake3(&self) -> &[u8; 32] {
        &self.symtab_blake3
    }
    pub const fn metadata_off(&self) -> u64 {
        self.metadata_off
    }
    pub const fn metadata_len(&self) -> u64 {
        self.metadata_len
    }
    pub const fn metadata_blake3(&self) -> &[u8; 32] {
        &self.metadata_blake3
    }
    pub const fn exec_text_off(&self) -> u64 {
        self.exec_text_off
    }
    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }
    pub const fn payload_off(&self) -> u64 {
        self.payload_off
    }
    pub const fn payload_len(&self) -> u64 {
        self.payload_len
    }
    pub const fn payload_blake3(&self) -> &[u8; 32] {
        &self.payload_blake3
    }
    pub const fn witness_off(&self) -> u64 {
        self.witness_off
    }
    pub const fn witness_len(&self) -> u64 {
        self.witness_len
    }
    pub const fn witness_blake3(&self) -> &[u8; 32] {
        &self.witness_blake3
    }
    pub const fn approval_off(&self) -> u64 {
        self.approval_off
    }
    pub const fn approval_len(&self) -> u64 {
        self.approval_len
    }
    pub const fn approval_blake3(&self) -> &[u8; 32] {
        &self.approval_blake3
    }
    pub fn symbols(&self) -> &[VerifiedUnpkgSymbol] {
        &self.symbols
    }
    pub fn fat_slices(&self) -> &[VerifiedUnpkgFatSlice] {
        &self.fat_slices
    }
}

fn read_le_u32(bytes: &[u8], off: usize) -> Result<u32, WorkflowError> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "truncated u32 in .unpkg header"))?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(slice);
    Ok(u32::from_le_bytes(arr))
}

fn read_le_u64(bytes: &[u8], off: usize) -> Result<u64, WorkflowError> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "truncated u64 in .unpkg header"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

fn read_arr32(bytes: &[u8], off: usize) -> Result<[u8; 32], WorkflowError> {
    let slice = bytes
        .get(off..off + 32)
        .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "truncated 32B digest in .unpkg"))?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(slice);
    Ok(arr)
}

fn decode_unpkg_nul_str(field: &[u8], label: &'static str) -> Result<String, WorkflowError> {
    let nul_pos = field.iter().position(|&b| b == 0).ok_or_else(|| {
        WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg {label} missing NUL terminator"),
        )
    })?;
    if nul_pos == 0 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg {label} must be non-empty"),
        ));
    }
    if field[nul_pos..].iter().any(|&b| b != 0) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg {label} has non-zero trailing padding"),
        ));
    }
    let s = std::str::from_utf8(&field[..nul_pos]).map_err(|_| {
        WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg {label} is not valid UTF-8"),
        )
    })?;
    Ok(s.to_string())
}

fn checked_unpkg_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], WorkflowError> {
    if len == 0 {
        if off != 0 {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                format!(".unpkg empty section `{name}` has non-zero offset {off}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| {
        WorkflowError::fail(E_UNPKG_CORRUPT, format!(".unpkg `{name}` offset overflow"))
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        WorkflowError::fail(E_UNPKG_CORRUPT, format!(".unpkg `{name}` length overflow"))
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        WorkflowError::fail(E_UNPKG_CORRUPT, format!(".unpkg `{name}` end overflow"))
    })?;
    bytes.get(start..end).ok_or_else(|| {
        WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg section `{name}` out of bounds"),
        )
    })
}

/// Strictly parses and verifies an `.unpkg` (`UNPK\x01\x00\x00\x00`) container's structural
/// layout, zero-padding gaps, symtab, optional `NFAT` slices, and BLAKE3 section digests.
pub fn verify_unpkg_structural_bytes(bytes: &[u8]) -> Result<VerifiedUnpkgView, WorkflowError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg too short: {} < {NPKG_HEADER_SIZE}", bytes.len()),
        ));
    }
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_FILE_BYTES {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg too large: {} > {NPKG_MAX_FILE_BYTES}", bytes.len()),
        ));
    }
    if !is_unpkg_magic(bytes) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "bad .unpkg magic: expected UNPK\\x01\\x00\\x00\\x00",
        ));
    }
    let version = read_le_u32(bytes, 8)?;
    if version != UNPKG_VERSION {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!("unsupported .unpkg version {version} (expected {UNPKG_VERSION})"),
        ));
    }
    let flags = read_le_u32(bytes, 12)?;
    if (flags & !NPKG_KNOWN_FLAGS_MASK) != 0 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!("unknown .unpkg flags 0x{flags:08x}"),
        ));
    }
    let has_exec_flag = (flags & NPKG_FLAG_ELF_EXEC) != 0;
    let has_dyn_flag = (flags & NPKG_FLAG_ELF_DYN) != 0;
    if has_exec_flag == has_dyn_flag {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "exactly one of FLAG_ELF_EXEC or FLAG_ELF_DYN must be set",
        ));
    }
    let elf_kind = if has_dyn_flag {
        NpkgElfKind::Dyn
    } else {
        NpkgElfKind::Exec
    };
    let is_fat_multi_isa = (flags & NPKG_FLAG_FAT_MULTI_ISA) != 0;

    let spec_id = read_arr32(bytes, 16)?;
    let contract_id = read_arr32(bytes, 48)?;
    let abi_id = read_arr32(bytes, 80)?;
    let artifact_blake3 = read_arr32(bytes, 112)?;
    let symtab_off = read_le_u64(bytes, 144)?;
    let symtab_count = read_le_u32(bytes, 152)?;
    let symtab_entry_size = read_le_u32(bytes, 156)?;
    let metadata_off = read_le_u64(bytes, 160)?;
    let metadata_len = read_le_u64(bytes, 168)?;
    let payload_off = read_le_u64(bytes, 176)?;
    let payload_len = read_le_u64(bytes, 184)?;
    let exec_text_off = read_le_u64(bytes, 192)?;
    let exec_text_len = read_le_u64(bytes, 200)?;
    let witness_off = read_le_u64(bytes, 208)?;
    let witness_len = read_le_u64(bytes, 216)?;
    let approval_off = read_le_u64(bytes, 224)?;
    let approval_len = read_le_u64(bytes, 232)?;
    let total_file_len = read_le_u64(bytes, 240)?;
    let reserved_zero = read_le_u64(bytes, 248)?;
    let symtab_blake3 = read_arr32(bytes, 256)?;
    let metadata_blake3 = read_arr32(bytes, 288)?;
    let payload_blake3 = read_arr32(bytes, 320)?;
    let exec_text_blake3 = read_arr32(bytes, 352)?;
    let witness_blake3 = read_arr32(bytes, 384)?;
    let approval_blake3 = read_arr32(bytes, 416)?;
    let padding_zero = read_arr32(bytes, 448)?;
    let header_blake3 = read_arr32(bytes, 480)?;

    if reserved_zero != 0 || padding_zero != [0u8; 32] {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "non-zero reserved bytes in .unpkg header",
        ));
    }
    if total_file_len != u64::try_from(bytes.len()).unwrap_or(u64::MAX) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(
                ".unpkg length mismatch: header={total_file_len}, actual={}",
                bytes.len()
            ),
        ));
    }
    let expected_header_hash = *blake3::hash(&bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    if header_blake3 != expected_header_hash {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            ".unpkg header BLAKE3 digest mismatch",
        ));
    }
    if usize::try_from(symtab_entry_size).unwrap_or(0) != NPKG_SYMTAB_ENTRY_SIZE {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!("invalid .unpkg symtab_entry_size {symtab_entry_size}"),
        ));
    }
    if symtab_count > NPKG_MAX_SYMBOLS {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!(".unpkg symtab_count {symtab_count} exceeds max {NPKG_MAX_SYMBOLS}"),
        ));
    }
    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            ".unpkg metadata_len out of bounds",
        ));
    }
    if payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            ".unpkg payload missing or not 4096-byte aligned",
        ));
    }
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "FLAG_HAS_EXEC_TEXT disagrees with exec_text_len",
        ));
    }
    if exec_text_len > 0 && exec_text_off % NPKG_PAGE_SIZE != 0 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            ".unpkg exec_text is not 4096-byte aligned",
        ));
    }
    if ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "FLAG_HAS_WITNESS disagrees with witness_len",
        ));
    }
    if ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "FLAG_HAS_APPROVAL disagrees with approval_len",
        ));
    }

    let symtab_len = u64::from(symtab_count)
        .checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "symtab size overflow"))?;
    let symtab_slice = checked_unpkg_slice(bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_unpkg_slice(bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_unpkg_slice(bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_unpkg_slice(bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_unpkg_slice(bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_unpkg_slice(bytes, approval_off, approval_len, "approval")?;

    let mut regions: Vec<(usize, usize, &'static str)> = vec![(0, NPKG_HEADER_SIZE, "header")];
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"),
        (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"),
        (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"),
        (approval_off, approval_len, "approval"),
    ] {
        if len > 0 {
            let start = usize::try_from(off)
                .map_err(|_| WorkflowError::fail(E_UNPKG_CORRUPT, "region start overflow"))?;
            let sz = usize::try_from(len)
                .map_err(|_| WorkflowError::fail(E_UNPKG_CORRUPT, "region len overflow"))?;
            let end = start
                .checked_add(sz)
                .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "region end overflow"))?;
            regions.push((start, end, name));
        }
    }
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor = 0usize;
    for &(start, end, name) in &regions {
        if start < cursor {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                format!("overlapping .unpkg section `{name}`"),
            ));
        }
        if bytes[cursor..start].iter().any(|&b| b != 0) {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "non-zero padding byte between .unpkg sections",
            ));
        }
        cursor = end;
    }
    if bytes[cursor..].iter().any(|&b| b != 0) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "non-zero trailing padding byte in .unpkg",
        ));
    }

    if *blake3::hash(symtab_slice).as_bytes() != symtab_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "symtab BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(metadata_slice).as_bytes() != metadata_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "metadata BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(exec_text_slice).as_bytes() != exec_text_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "exec_text BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(payload_slice).as_bytes() != payload_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "payload BLAKE3 mismatch",
        ));
    }
    if artifact_blake3 != payload_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "artifact_blake3 != payload_blake3",
        ));
    }
    if *blake3::hash(witness_slice).as_bytes() != witness_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "witness BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(approval_slice).as_bytes() != approval_blake3 {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "approval BLAKE3 mismatch",
        ));
    }

    let mut symbols = Vec::with_capacity(usize::try_from(symtab_count).unwrap_or(0));
    let mut seen_single: BTreeSet<String> = BTreeSet::new();
    let mut seen_fat: BTreeSet<(String, String)> = BTreeSet::new();
    for idx in 0..usize::try_from(symtab_count).unwrap_or(0) {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let rec = &symtab_slice[base..base + NPKG_SYMTAB_ENTRY_SIZE];
        let name = decode_unpkg_nul_str(&rec[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let exec_offset = read_le_u32(rec, 64)?;
        let size_bytes = read_le_u32(rec, 68)?;
        let stack_bound_bytes = read_le_u32(rec, 72)?;
        let sym_reserved = read_le_u32(rec, 76)?;
        if sym_reserved != 0 {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "non-zero reserved field in .unpkg symtab entry",
            ));
        }
        let isa = decode_unpkg_nul_str(&rec[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let end = u64::from(exec_offset)
            .checked_add(u64::from(size_bytes))
            .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "symbol span overflow"))?;
        if size_bytes == 0 || end > exec_text_len {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                format!("symbol `{name}` span out of exec_text bounds"),
            ));
        }
        if is_fat_multi_isa {
            if !seen_fat.insert((name.clone(), isa.clone())) {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    format!("duplicate fat .unpkg symbol `{name}@{isa}`"),
                ));
            }
        } else if !seen_single.insert(name.clone()) {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                format!("duplicate .unpkg symbol `{name}`"),
            ));
        }
        symbols.push(VerifiedUnpkgSymbol {
            name,
            exec_offset,
            size_bytes,
            stack_bound_bytes,
            isa,
        });
    }

    let mut fat_slices = Vec::new();
    if is_fat_multi_isa {
        if payload_slice.len() < NFAT_PAYLOAD_HEADER_SIZE
            || payload_slice[0..8] != NFAT_PAYLOAD_MAGIC
        {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "fat .unpkg missing NFAT\\x01\\x00\\x00\\x00 payload header",
            ));
        }
        let slice_count = usize::try_from(read_le_u32(payload_slice, 8)?)
            .map_err(|_| WorkflowError::fail(E_UNPKG_CORRUPT, "fat slice count overflow"))?;
        let fat_reserved = read_le_u32(payload_slice, 12)?;
        if fat_reserved != 0 || slice_count == 0 || slice_count > NPKG_MAX_ISA_SLICES {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "invalid NFAT slice count or reserved field in .unpkg",
            ));
        }
        let dir_end = NFAT_PAYLOAD_HEADER_SIZE
            .checked_add(slice_count.saturating_mul(NFAT_SLICE_RECORD_SIZE))
            .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "NFAT dir size overflow"))?;
        if dir_end > payload_slice.len() {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "NFAT slice directory exceeds payload bounds",
            ));
        }
        let mut seen_isa: BTreeSet<NpkgCoreIsaProfile> = BTreeSet::new();
        let mut slice_regions: Vec<(usize, usize)> = vec![(0, dir_end)];
        for s_idx in 0..slice_count {
            let rec_off = NFAT_PAYLOAD_HEADER_SIZE + s_idx * NFAT_SLICE_RECORD_SIZE;
            let rec = &payload_slice[rec_off..rec_off + NFAT_SLICE_RECORD_SIZE];
            let wire_id = read_le_u32(rec, 0)?;
            let r1 = read_le_u32(rec, 4)?;
            let s_off = read_le_u64(rec, 8)?;
            let s_len = read_le_u64(rec, 16)?;
            let r2 = read_le_u64(rec, 24)?;
            let s_hash = read_arr32(rec, 32)?;
            if r1 != 0 || r2 != 0 {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    "non-zero reserved bytes in NFAT slice record",
                ));
            }
            let isa_profile = NpkgCoreIsaProfile::from_wire_id(wire_id).ok_or_else(|| {
                WorkflowError::fail(E_UNPKG_CORRUPT, format!("unknown NFAT wire_id {wire_id}"))
            })?;
            if !seen_isa.insert(isa_profile) {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    format!("duplicate NFAT ISA slice `{}`", isa_profile.as_str()),
                ));
            }
            let s_slice = checked_unpkg_slice(payload_slice, s_off, s_len, "nfat_slice")?;
            if *blake3::hash(s_slice).as_bytes() != s_hash {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    format!("NFAT slice `{}` BLAKE3 mismatch", isa_profile.as_str()),
                ));
            }
            let st = usize::try_from(s_off)
                .map_err(|_| WorkflowError::fail(E_UNPKG_CORRUPT, "NFAT offset overflow"))?;
            let en = st
                .checked_add(s_slice.len())
                .ok_or_else(|| WorkflowError::fail(E_UNPKG_CORRUPT, "NFAT end overflow"))?;
            slice_regions.push((st, en));
            fat_slices.push(VerifiedUnpkgFatSlice {
                isa_profile,
                payload_offset: s_off,
                payload_size_bytes: s_len,
                artifact_blake3: s_hash,
            });
        }
        slice_regions.sort_by_key(|&(s, e)| (s, e));
        let mut p_cur = 0usize;
        for &(s, e) in &slice_regions {
            if s < p_cur {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    "overlapping NFAT slice payload regions",
                ));
            }
            if payload_slice[p_cur..s].iter().any(|&b| b != 0) {
                return Err(WorkflowError::fail(
                    E_UNPKG_CORRUPT,
                    "non-zero gap byte inside NFAT payload",
                ));
            }
            p_cur = e;
        }
        if payload_slice[p_cur..].iter().any(|&b| b != 0) {
            return Err(WorkflowError::fail(
                E_UNPKG_CORRUPT,
                "non-zero trailing byte inside NFAT payload",
            ));
        }
    }

    Ok(VerifiedUnpkgView {
        version,
        flags,
        elf_kind,
        is_fat_multi_isa,
        total_file_len,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        header_blake3,
        symtab_off,
        symtab_count,
        symtab_blake3,
        metadata_off,
        metadata_len,
        metadata_blake3,
        exec_text_off,
        exec_text_len,
        exec_text_blake3,
        payload_off,
        payload_len,
        payload_blake3,
        witness_off,
        witness_len,
        witness_blake3,
        approval_off,
        approval_len,
        approval_blake3,
        symbols,
        fat_slices,
    })
}

/// Validates input bytes as an `.unpkg` or legacy structural container and produces canonical
/// `UNPK\x01\x00\x00\x00` `.unpkg` bytes verified by [`verify_unpkg_structural_bytes`].
pub fn rewrap_as_unpkg_bytes(bytes: &[u8]) -> Result<(Vec<u8>, VerifiedUnpkgView), WorkflowError> {
    if is_unpkg_magic(bytes) {
        let view = verify_unpkg_structural_bytes(bytes)?;
        return Ok((bytes.to_vec(), view));
    }
    if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
        return Err(WorkflowError::fail(
            E_UNPKG_CORRUPT,
            "input is already a proof-carrying .npkg v3 container; use `noble pack` to stage .npkg v3",
        ));
    }
    let _legacy = verify_npkg_structural_bytes(bytes).map_err(|e| {
        WorkflowError::fail(
            E_UNPKG_CORRUPT,
            format!("cannot emit .unpkg from structurally invalid container: {e}"),
        )
    })?;
    let mut out = bytes.to_vec();
    out[0..8].copy_from_slice(&UNPKG_MAGIC);
    out[8..12].copy_from_slice(&UNPKG_VERSION.to_le_bytes());
    let hdr_hash = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_hash);
    let view = verify_unpkg_structural_bytes(&out)?;
    Ok((out, view))
}

/// Domain separator for 5-tuple `.noble-cache/` keys.
pub const CACHE_KEY_DOMAIN_V1: &str = "noble-cache-key/v1";
/// Domain separator for canonical `.noble-cache/` entry self-digest.
pub const CACHE_ENTRY_DIGEST_DOMAIN_V1: &str = "noble-cache-entry-digest/v1";
/// Schema identifier for `.noble-cache/entries/<key>/entry.json`.
pub const CACHE_ENTRY_SCHEMA_V1: &str = "noble-cache-entry/v1";
/// Domain separator for default verifier closure pin over embedded `NoStdLeanKernel`.
pub const VERIFIER_CLOSURE_PIN_DOMAIN_V1: &str = "noble-verifier-closure-pin/v1";

const MAX_JSON_FILE_BYTES: u64 = 4 * 1024 * 1024;
const MAX_NSSA_FILE_BYTES: u64 = 2 * 1024 * 1024;
const MAX_NDJSON_FILE_BYTES: u64 = 64 * 1024 * 1024;

const WORKFLOW_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

/// Closed output format selector (replaces raw booleans).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkflowOutputFormat {
    Text,
    Json,
}

/// Closed verification depth classification for workflow admission checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationDepth {
    /// Behavioral `spec_id` equality + consumer proof replay verified.
    SpecVerified,
    /// Compiler lowering/refinement verified only (lacks behavioral `spec_id` proof).
    CompilationVerified,
    /// Signature/hash authenticated on disk only (proof not replayed).
    AuthenticatedUnreplayed,
    /// Unverified or missing evidence.
    Unverified,
}

impl VerificationDepth {
    pub fn parse_strict(raw: &str) -> Result<Self, WorkflowError> {
        match raw {
            "spec_verified" => Ok(Self::SpecVerified),
            "compilation_verified" => Ok(Self::CompilationVerified),
            "authenticated_unreplayed" => Ok(Self::AuthenticatedUnreplayed),
            "unverified" => Ok(Self::Unverified),
            other => Err(WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                format!("unrecognized verification_depth `{other}`"),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SpecVerified => "spec_verified",
            Self::CompilationVerified => "compilation_verified",
            Self::AuthenticatedUnreplayed => "authenticated_unreplayed",
            Self::Unverified => "unverified",
        }
    }
}

/// Closed diagnostic override policy for `noble verify` / `noble run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticOverride {
    /// Default strict policy: requires `spec_verified` + consumer proof replay.
    StrictDefault,
    /// Diagnostic inspection flag `--allow-unreplayed-auth-only` (emits `admitted: false`).
    AllowUnreplayedAuthOnly,
    /// Diagnostic inspection flag `--allow-compilation-verified-only` (emits `admitted: false`).
    AllowCompilationVerifiedOnly,
}

impl DiagnosticOverride {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StrictDefault => "strict_default",
            Self::AllowUnreplayedAuthOnly => "allow_unreplayed_auth_only",
            Self::AllowCompilationVerifiedOnly => "allow_compilation_verified_only",
        }
    }
}

/// Closed execution override selector for `noble run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecDiagnosticMode {
    NormalVerifiedOnly,
    UnsafeDiagnosticExec,
}

/// Closed early-cutoff outcome combining 4-layer semantic cutoff, Verus `text_early_cutoff`,
/// and monotone `caller_admitted_under_tighter_callee`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EarlyCutoffVerdict {
    ExactCacheHit {
        cache_key: String,
    },
    TextEarlyCutoffReuse {
        prior_cache_key: String,
        text_manifest_digest: String,
        reason: String,
    },
    CallerAdmittedTighterCallee {
        prior_cache_key: String,
        contract_id: String,
        old_stack_bytes: u64,
        new_stack_bytes: u64,
        reason: String,
    },
    FullReverifyRequired {
        reason: String,
    },
}

impl EarlyCutoffVerdict {
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::ExactCacheHit { cache_key: _ } => "exact_cache_hit",
            Self::TextEarlyCutoffReuse {
                prior_cache_key: _,
                text_manifest_digest: _,
                reason: _,
            } => "text_early_cutoff_reuse",
            Self::CallerAdmittedTighterCallee {
                prior_cache_key: _,
                contract_id: _,
                old_stack_bytes: _,
                new_stack_bytes: _,
                reason: _,
            } => "caller_admitted_under_tighter_callee",
            Self::FullReverifyRequired { reason: _ } => "full_reverify_required",
        }
    }
}

/// Structured fail-closed CLI workflow error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkflowError {
    pub code: &'static str,
    pub message: String,
    pub exit_code: u8,
}

impl WorkflowError {
    pub fn usage(message: impl Into<String>) -> Self {
        Self {
            code: E_NCLI_USAGE,
            message: message.into(),
            exit_code: 2,
        }
    }

    pub fn fail(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            exit_code: 1,
        }
    }
}

impl fmt::Display for WorkflowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

impl std::error::Error for WorkflowError {}

/// Validated 4-layer BLAKE3 identity + verifier closure pin used as the `.noble-cache/` key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourLayerCacheIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub verifier_closure_sha256: String,
}

impl FourLayerCacheIdentity {
    pub fn validate(&self) -> Result<(), WorkflowError> {
        let Self {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            verifier_closure_sha256,
        } = self;
        validate_blake3_hex64(spec_id, "spec_id")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
        validate_blake3_hex64(contract_id, "contract_id")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
        validate_blake3_hex64(abi_id, "abi_id")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
        validate_blake3_hex64(artifact_blake3, "artifact_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
        validate_blake3_hex64(verifier_closure_sha256, "verifier_closure_sha256")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
        Ok(())
    }

    /// Deterministically computes the content-addressed `.noble-cache/` key over all 5 layers.
    pub fn compute_cache_key(&self) -> Result<CacheKey, WorkflowError> {
        self.validate()?;
        let Self {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            verifier_closure_sha256,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(CACHE_KEY_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id.as_bytes());
        h.update(&[0u8]);
        h.update(contract_id.as_bytes());
        h.update(&[0u8]);
        h.update(abi_id.as_bytes());
        h.update(&[0u8]);
        h.update(artifact_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(verifier_closure_sha256.as_bytes());
        Ok(CacheKey(encode_hex(h.finalize().as_bytes())))
    }
}

/// Private-constructor validated 64-hex `.noble-cache/` key newtype.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CacheKey(String);

impl CacheKey {
    pub fn parse(raw: &str) -> Result<Self, WorkflowError> {
        validate_blake3_hex64(raw, "cache_key")
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        Ok(Self(raw.to_string()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Stored metadata for one content-addressed `.noble-cache/` entry.
///
/// Intentionally derives ZERO `Deserialize` traits (strict manual JSON parsing + self-digest check).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheEntryRecord {
    pub cache_key: CacheKey,
    pub identity: FourLayerCacheIdentity,
    pub ssa_blake3: String,
    pub fn_name: String,
    pub verification_depth: VerificationDepth,
    pub proof_replayed: bool,
    pub npkg_blake3: Option<String>,
    pub nld1_blake3: Option<String>,
    pub text_blake3: String,
    pub manifest_spec_blake3: String,
    pub stack_bound_bytes: u64,
    pub entry_digest_blake3: String,
}

impl CacheEntryRecord {
    fn compute_entry_digest(&self) -> String {
        let Self {
            cache_key,
            identity:
                FourLayerCacheIdentity {
                    spec_id,
                    contract_id,
                    abi_id,
                    artifact_blake3,
                    verifier_closure_sha256,
                },
            ssa_blake3,
            fn_name,
            verification_depth,
            proof_replayed,
            npkg_blake3,
            nld1_blake3,
            text_blake3,
            manifest_spec_blake3,
            stack_bound_bytes,
            entry_digest_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(CACHE_ENTRY_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        h.update(CACHE_ENTRY_SCHEMA_V1.as_bytes());
        h.update(&[0u8]);
        h.update(cache_key.as_str().as_bytes());
        h.update(&[0u8]);
        h.update(spec_id.as_bytes());
        h.update(&[0u8]);
        h.update(contract_id.as_bytes());
        h.update(&[0u8]);
        h.update(abi_id.as_bytes());
        h.update(&[0u8]);
        h.update(artifact_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(verifier_closure_sha256.as_bytes());
        h.update(&[0u8]);
        h.update(ssa_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(fn_name.as_bytes());
        h.update(&[0u8]);
        h.update(verification_depth.as_str().as_bytes());
        h.update(&[0u8]);
        h.update(if *proof_replayed { b"1" } else { b"0" });
        h.update(&[0u8]);
        h.update(npkg_blake3.as_deref().unwrap_or("none").as_bytes());
        h.update(&[0u8]);
        h.update(nld1_blake3.as_deref().unwrap_or("none").as_bytes());
        h.update(&[0u8]);
        h.update(text_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(manifest_spec_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&stack_bound_bytes.to_le_bytes());
        encode_hex(h.finalize().as_bytes())
    }

    pub fn to_json_value(&self) -> Value {
        let Self {
            cache_key,
            identity:
                FourLayerCacheIdentity {
                    spec_id,
                    contract_id,
                    abi_id,
                    artifact_blake3,
                    verifier_closure_sha256,
                },
            ssa_blake3,
            fn_name,
            verification_depth,
            proof_replayed,
            npkg_blake3,
            nld1_blake3,
            text_blake3,
            manifest_spec_blake3,
            stack_bound_bytes,
            entry_digest_blake3,
        } = self;
        json!({
            "schema": CACHE_ENTRY_SCHEMA_V1,
            "cache_key": cache_key.as_str(),
            "spec_id": spec_id,
            "contract_id": contract_id,
            "abi_id": abi_id,
            "artifact_blake3": artifact_blake3,
            "verifier_closure_sha256": verifier_closure_sha256,
            "ssa_blake3": ssa_blake3,
            "fn_name": fn_name,
            "verification_depth": verification_depth.as_str(),
            "proof_replayed": proof_replayed,
            "npkg_blake3": npkg_blake3,
            "nld1_blake3": nld1_blake3,
            "text_blake3": text_blake3,
            "manifest_spec_blake3": manifest_spec_blake3,
            "stack_bound_bytes": stack_bound_bytes,
            "entry_digest_blake3": entry_digest_blake3,
        })
    }

    fn from_strict_json_bytes(raw: &[u8]) -> Result<Self, WorkflowError> {
        let val: Value = serde_json::from_slice(raw).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!("corrupt cache entry JSON: {e}"),
            )
        })?;
        let obj = val.as_object().ok_or_else(|| {
            WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "cache entry must be a JSON object")
        })?;
        let schema = require_json_str(obj, "schema", E_NCLI_CACHE_TAMPERED)?;
        if schema != CACHE_ENTRY_SCHEMA_V1 {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!("unsupported cache entry schema `{schema}`"),
            ));
        }
        let cache_key =
            CacheKey::parse(require_json_str(obj, "cache_key", E_NCLI_CACHE_TAMPERED)?)?;
        let identity = FourLayerCacheIdentity {
            spec_id: require_json_str(obj, "spec_id", E_NCLI_CACHE_TAMPERED)?.to_string(),
            contract_id: require_json_str(obj, "contract_id", E_NCLI_CACHE_TAMPERED)?.to_string(),
            abi_id: require_json_str(obj, "abi_id", E_NCLI_CACHE_TAMPERED)?.to_string(),
            artifact_blake3: require_json_str(obj, "artifact_blake3", E_NCLI_CACHE_TAMPERED)?
                .to_string(),
            verifier_closure_sha256: require_json_str(
                obj,
                "verifier_closure_sha256",
                E_NCLI_CACHE_TAMPERED,
            )?
            .to_string(),
        };
        let recomputed_key = identity.compute_cache_key()?;
        if recomputed_key != cache_key {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!(
                    "cache_key `{}` disagrees with recomputed 4-layer identity key `{}`",
                    cache_key.as_str(),
                    recomputed_key.as_str()
                ),
            ));
        }
        let ssa_blake3 = require_json_str(obj, "ssa_blake3", E_NCLI_CACHE_TAMPERED)?.to_string();
        validate_blake3_hex64(&ssa_blake3, "ssa_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let fn_name = require_json_str(obj, "fn_name", E_NCLI_CACHE_TAMPERED)?.to_string();
        let verification_depth = VerificationDepth::parse_strict(require_json_str(
            obj,
            "verification_depth",
            E_NCLI_CACHE_TAMPERED,
        )?)
        .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let proof_replayed = obj
            .get("proof_replayed")
            .and_then(Value::as_bool)
            .ok_or_else(|| {
                WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "missing boolean `proof_replayed`")
            })?;
        let npkg_blake3 = optional_json_hex64(obj, "npkg_blake3", E_NCLI_CACHE_TAMPERED)?;
        let nld1_blake3 = optional_json_hex64(obj, "nld1_blake3", E_NCLI_CACHE_TAMPERED)?;
        let text_blake3 = require_json_str(obj, "text_blake3", E_NCLI_CACHE_TAMPERED)?.to_string();
        validate_blake3_hex64(&text_blake3, "text_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let manifest_spec_blake3 =
            require_json_str(obj, "manifest_spec_blake3", E_NCLI_CACHE_TAMPERED)?.to_string();
        validate_blake3_hex64(&manifest_spec_blake3, "manifest_spec_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let stack_bound_bytes = obj
            .get("stack_bound_bytes")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "missing integer `stack_bound_bytes`")
            })?;
        let entry_digest_blake3 =
            require_json_str(obj, "entry_digest_blake3", E_NCLI_CACHE_TAMPERED)?.to_string();
        validate_blake3_hex64(&entry_digest_blake3, "entry_digest_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;

        let record = Self {
            cache_key,
            identity,
            ssa_blake3,
            fn_name,
            verification_depth,
            proof_replayed,
            npkg_blake3,
            nld1_blake3,
            text_blake3,
            manifest_spec_blake3,
            stack_bound_bytes,
            entry_digest_blake3,
        };
        let expected = record.compute_entry_digest();
        if expected != record.entry_digest_blake3 {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!(
                    "cached entry self-digest mismatch (declared `{}`, recomputed `{expected}`)",
                    record.entry_digest_blake3
                ),
            ));
        }
        Ok(record)
    }
}

/// Verified payload returned only after full disk re-hashing + structural `.npkg` / `NLD1` checks.
#[derive(Clone, Debug)]
pub struct VerifiedCacheHit {
    pub record: CacheEntryRecord,
    pub npkg_bytes: Option<Vec<u8>>,
    pub nld1_bytes: Option<Vec<u8>>,
}

/// Content-addressed `.noble-cache/` directory manager with fail-closed disk tamper detection.
#[derive(Clone, Debug)]
pub struct NobleCacheStore {
    root: PathBuf,
}

impl NobleCacheStore {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn entry_dir(&self, key: &CacheKey) -> PathBuf {
        self.root.join("entries").join(key.as_str())
    }

    fn semantic_index_path(&self, spec_id: &str, contract_id: &str) -> PathBuf {
        self.root
            .join("semantic")
            .join(format!("{spec_id}_{contract_id}.json"))
    }

    /// Writes a content-addressed entry + optional `.npkg` / `.nld1` artifacts to `.noble-cache/`.
    pub fn store_entry(
        &self,
        identity: FourLayerCacheIdentity,
        ssa_blake3: &str,
        fn_name: &str,
        verification_depth: VerificationDepth,
        proof_replayed: bool,
        npkg_bytes: Option<&[u8]>,
        nld1_bytes: Option<&[u8]>,
        text_bytes: &[u8],
        manifest_spec_bytes: &[u8],
        stack_bound_bytes: u64,
    ) -> Result<CacheEntryRecord, WorkflowError> {
        let cache_key = identity.compute_cache_key()?;
        validate_blake3_hex64(ssa_blake3, "ssa_blake3")
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;

        let npkg_blake3 = if let Some(bytes) = npkg_bytes {
            if is_unpkg_magic(bytes) {
                return Err(WorkflowError::fail(
                    E_UNPKG_NOT_NPKG,
                    "refusing to cache unverified .unpkg container as .npkg",
                ));
            }
            if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
                let _v3 = verify_npkg_v3_structural_bytes(bytes).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_INVALID_ARTIFACT,
                        format!("refusing to cache structurally invalid .npkg v3: {e}"),
                    )
                })?;
            } else {
                let _view = verify_npkg_structural_bytes(bytes).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_INVALID_ARTIFACT,
                        format!("refusing to cache structurally invalid .npkg: {e}"),
                    )
                })?;
            }
            let hex = encode_hex(blake3::hash(bytes).as_bytes());
            if hex != identity.artifact_blake3 {
                return Err(WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!(
                        ".npkg BLAKE3 `{hex}` disagrees with identity artifact_blake3 `{}`",
                        identity.artifact_blake3
                    ),
                ));
            }
            Some(hex)
        } else {
            None
        };

        let nld1_blake3 = if let Some(bytes) = nld1_bytes {
            let _decoded = decode_binary_delta_export(bytes).map_err(|e| {
                WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!("refusing to cache invalid NLD1 delta: {e}"),
                )
            })?;
            Some(encode_hex(blake3::hash(bytes).as_bytes()))
        } else {
            None
        };

        let text_blake3 = encode_hex(blake3::hash(text_bytes).as_bytes());
        let manifest_spec_blake3 = encode_hex(blake3::hash(manifest_spec_bytes).as_bytes());

        let mut record = CacheEntryRecord {
            cache_key: cache_key.clone(),
            identity: identity.clone(),
            ssa_blake3: ssa_blake3.to_string(),
            fn_name: fn_name.to_string(),
            verification_depth,
            proof_replayed,
            npkg_blake3,
            nld1_blake3,
            text_blake3,
            manifest_spec_blake3,
            stack_bound_bytes,
            entry_digest_blake3: String::new(),
        };
        record.entry_digest_blake3 = record.compute_entry_digest();

        let dir = self.entry_dir(&cache_key);
        fs::create_dir_all(&dir).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed to create cache dir `{}`: {e}", dir.display()),
            )
        })?;

        if let Some(bytes) = npkg_bytes {
            fs::write(dir.join("artifact.npkg"), bytes).map_err(|e| {
                WorkflowError::fail(
                    E_NCLI_IO,
                    format!("failed writing cached artifact.npkg: {e}"),
                )
            })?;
        }
        if let Some(bytes) = nld1_bytes {
            fs::write(dir.join("proof.nld1"), bytes).map_err(|e| {
                WorkflowError::fail(E_NCLI_IO, format!("failed writing cached proof.nld1: {e}"))
            })?;
        }
        fs::write(dir.join("text.bin"), text_bytes).map_err(|e| {
            WorkflowError::fail(E_NCLI_IO, format!("failed writing cached text.bin: {e}"))
        })?;
        fs::write(dir.join("manifest_spec.bin"), manifest_spec_bytes).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed writing cached manifest_spec.bin: {e}"),
            )
        })?;

        let entry_json = serde_json::to_string_pretty(&record.to_json_value())
            .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
        fs::write(dir.join("entry.json"), entry_json).map_err(|e| {
            WorkflowError::fail(E_NCLI_IO, format!("failed writing cached entry.json: {e}"))
        })?;

        let sem_dir = self.root.join("semantic");
        fs::create_dir_all(&sem_dir).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed creating semantic cache dir: {e}"),
            )
        })?;
        let sem_ptr = json!({
            "latest_cache_key": cache_key.as_str(),
            "spec_id": identity.spec_id,
            "contract_id": identity.contract_id,
            "abi_id": identity.abi_id,
            "ssa_blake3": ssa_blake3,
            "stack_bound_bytes": stack_bound_bytes,
        });
        let sem_bytes = serde_json::to_string_pretty(&sem_ptr)
            .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
        fs::write(
            self.semantic_index_path(&identity.spec_id, &identity.contract_id),
            sem_bytes,
        )
        .map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed writing semantic cutoff index: {e}"),
            )
        })?;

        Ok(record)
    }

    /// Loads and fail-closed re-verifies a cached entry by exact `CacheKey`.
    ///
    /// Returns `Ok(None)` ONLY on a true cache miss (directory absent).
    /// Any 1-bit tamper in `entry.json`, `artifact.npkg`, or `proof.nld1` returns `Err(E_NCLI_CACHE_TAMPERED)`.
    pub fn lookup_verified(
        &self,
        key: &CacheKey,
    ) -> Result<Option<VerifiedCacheHit>, WorkflowError> {
        let dir = self.entry_dir(key);
        if !dir.exists() {
            return Ok(None);
        }
        let entry_path = dir.join("entry.json");
        let entry_raw = read_bounded_workflow_file(&entry_path, MAX_JSON_FILE_BYTES)
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let record = CacheEntryRecord::from_strict_json_bytes(&entry_raw)?;
        if &record.cache_key != key {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!(
                    "cache directory key `{}` disagrees with entry key `{}`",
                    key.as_str(),
                    record.cache_key.as_str()
                ),
            ));
        }

        let npkg_bytes = match &record.npkg_blake3 {
            Some(expected_hex) => {
                let path = dir.join("artifact.npkg");
                let bytes = read_bounded_workflow_file(&path, NPKG_MAX_FILE_BYTES)
                    .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
                let actual_hex = encode_hex(blake3::hash(&bytes).as_bytes());
                if &actual_hex != expected_hex || actual_hex != record.identity.artifact_blake3 {
                    return Err(WorkflowError::fail(
                        E_NCLI_CACHE_TAMPERED,
                        format!(
                            "1-bit tamper detected in cached `{}` (expected `{}`, actual `{actual_hex}`)",
                            path.display(),
                            expected_hex
                        ),
                    ));
                }
                if is_unpkg_magic(&bytes) {
                    return Err(WorkflowError::fail(
                        E_UNPKG_NOT_NPKG,
                        "cached artifact.npkg unexpectedly carries unverified .unpkg magic",
                    ));
                }
                if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
                    let _v3 = verify_npkg_v3_structural_bytes(&bytes).map_err(|e| {
                        WorkflowError::fail(
                            E_NCLI_CACHE_TAMPERED,
                            format!("cached artifact.npkg v3 failed structural verification: {e}"),
                        )
                    })?;
                } else {
                    let _view = verify_npkg_structural_bytes(&bytes).map_err(|e| {
                        WorkflowError::fail(
                            E_NCLI_CACHE_TAMPERED,
                            format!("cached artifact.npkg failed structural verification: {e}"),
                        )
                    })?;
                }
                Some(bytes)
            }
            None => None,
        };

        let nld1_bytes = match &record.nld1_blake3 {
            Some(expected_hex) => {
                let path = dir.join("proof.nld1");
                let bytes = read_bounded_workflow_file(&path, MAX_DELTA_WIRE_BYTES as u64)
                    .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
                let actual_hex = encode_hex(blake3::hash(&bytes).as_bytes());
                if &actual_hex != expected_hex {
                    return Err(WorkflowError::fail(
                        E_NCLI_CACHE_TAMPERED,
                        format!(
                            "1-bit tamper detected in cached `{}` (expected `{}`, actual `{actual_hex}`)",
                            path.display(),
                            expected_hex
                        ),
                    ));
                }
                let _decoded = decode_binary_delta_export(&bytes).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_CACHE_TAMPERED,
                        format!("cached proof.nld1 failed NLD1 decode/digest verification: {e}"),
                    )
                })?;
                Some(bytes)
            }
            None => None,
        };

        Ok(Some(VerifiedCacheHit {
            record,
            npkg_bytes,
            nld1_bytes,
        }))
    }

    /// Evaluates exact cache hit, Verus-verified `text_early_cutoff`, 4-layer semantic early cutoff,
    /// and monotone `caller_admitted_under_tighter_callee` against cached state.
    pub fn evaluate_early_cutoff(
        &self,
        candidate_identity: &FourLayerCacheIdentity,
        candidate_ssa_blake3: &str,
        candidate_text_bytes: &[u8],
        candidate_manifest_spec_bytes: &[u8],
        candidate_stack_bound_bytes: u64,
    ) -> Result<EarlyCutoffVerdict, WorkflowError> {
        let candidate_key = candidate_identity.compute_cache_key()?;
        if let Some(hit) = self.lookup_verified(&candidate_key)? {
            return Ok(EarlyCutoffVerdict::ExactCacheHit {
                cache_key: hit.record.cache_key.as_str().to_string(),
            });
        }

        let sem_path =
            self.semantic_index_path(&candidate_identity.spec_id, &candidate_identity.contract_id);
        if !sem_path.exists() {
            return Ok(EarlyCutoffVerdict::FullReverifyRequired {
                reason: "no prior semantic cache entry for (spec_id, contract_id)".to_string(),
            });
        }
        let sem_raw = read_bounded_workflow_file(&sem_path, MAX_JSON_FILE_BYTES)
            .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let sem_val: Value = serde_json::from_slice(&sem_raw).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!("corrupt semantic index JSON: {e}"),
            )
        })?;
        let sem_obj = sem_val.as_object().ok_or_else(|| {
            WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "semantic index must be JSON object")
        })?;
        let prior_key = CacheKey::parse(require_json_str(
            sem_obj,
            "latest_cache_key",
            E_NCLI_CACHE_TAMPERED,
        )?)?;
        let Some(prior_hit) = self.lookup_verified(&prior_key)? else {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!(
                    "semantic index references missing cache entry `{}`",
                    prior_key.as_str()
                ),
            ));
        };

        let prior_dir = self.entry_dir(&prior_key);
        let prior_text =
            read_bounded_workflow_file(&prior_dir.join("text.bin"), NPKG_MAX_FILE_BYTES)
                .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;
        let prior_manifest =
            read_bounded_workflow_file(&prior_dir.join("manifest_spec.bin"), MAX_JSON_FILE_BYTES)
                .map_err(|e| WorkflowError::fail(E_NCLI_CACHE_TAMPERED, e.message))?;

        let prior_text_hex = encode_hex(blake3::hash(&prior_text).as_bytes());
        let prior_manifest_hex = encode_hex(blake3::hash(&prior_manifest).as_bytes());
        if prior_text_hex != prior_hit.record.text_blake3
            || prior_manifest_hex != prior_hit.record.manifest_spec_blake3
        {
            return Err(WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                "1-bit tamper detected in cached text.bin or manifest_spec.bin",
            ));
        }

        // 1. Verus-verified `text_early_cutoff` over `.text` + `manifest_spec`.
        let prior_signed_digest =
            *blake3::hash(prior_hit.record.identity.artifact_blake3.as_bytes()).as_bytes();
        let prior_att_digest = *blake3::hash(prior_hit.record.ssa_blake3.as_bytes()).as_bytes();
        let cand_att_digest = *blake3::hash(candidate_ssa_blake3.as_bytes()).as_bytes();
        if let Ok(FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
            reused_npkg_digest: _,
            cutoff_digest,
            proof_only_refactor: _,
        }) = evaluate_floating_npkg_cutoff_from_bytes(
            &prior_text,
            &prior_manifest,
            prior_signed_digest,
            prior_att_digest,
            candidate_text_bytes,
            candidate_manifest_spec_bytes,
            cand_att_digest,
        ) {
            return Ok(EarlyCutoffVerdict::TextEarlyCutoffReuse {
                prior_cache_key: prior_key.as_str().to_string(),
                text_manifest_digest: encode_hex(&cutoff_digest),
                reason: "Verus-verified text_early_cutoff matched identical .text + manifest_spec"
                    .to_string(),
            });
        }

        // 2. 4-layer semantic early cutoff + monotone `caller_admitted_under_tighter_callee`.
        let old_layer = RecipeLayerIdentity {
            canonical_ssa_blake3: prior_hit.record.ssa_blake3.clone(),
            contract_id: prior_hit.record.identity.contract_id.clone(),
            abi_id: prior_hit.record.identity.abi_id.clone(),
        };
        let new_layer = RecipeLayerIdentity {
            canonical_ssa_blake3: candidate_ssa_blake3.to_string(),
            contract_id: candidate_identity.contract_id.clone(),
            abi_id: candidate_identity.abi_id.clone(),
        };
        let sem_decision = evaluate_semantic_early_cutoff(&old_layer, &new_layer)
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;

        match sem_decision {
            SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                canonical_ssa_blake3: _,
            } => Ok(EarlyCutoffVerdict::TextEarlyCutoffReuse {
                prior_cache_key: prior_key.as_str().to_string(),
                text_manifest_digest: prior_hit.record.text_blake3.clone(),
                reason: "alpha-identical .nssa AST matched prior verified cache entry".to_string(),
            }),
            SemanticCutoffDecision::ContractPreservedReuseCallers {
                contract_id,
                abi_id: _,
            } => {
                verify_caller_import_compatibility(
                    &prior_hit.record.identity.contract_id,
                    &new_layer,
                )
                .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
                if candidate_stack_bound_bytes <= prior_hit.record.stack_bound_bytes {
                    Ok(EarlyCutoffVerdict::CallerAdmittedTighterCallee {
                        prior_cache_key: prior_key.as_str().to_string(),
                        contract_id,
                        old_stack_bytes: prior_hit.record.stack_bound_bytes,
                        new_stack_bytes: candidate_stack_bound_bytes,
                        reason: format!(
                            "caller_admitted_under_tighter_callee: contract_id & abi_id preserved (stack {}B <= {}B)",
                            candidate_stack_bound_bytes, prior_hit.record.stack_bound_bytes
                        ),
                    })
                } else {
                    Ok(EarlyCutoffVerdict::FullReverifyRequired {
                        reason: format!(
                            "callee stack bound widened ({}B > {}B): caller admission requires re-verification",
                            candidate_stack_bound_bytes, prior_hit.record.stack_bound_bytes
                        ),
                    })
                }
            }
            SemanticCutoffDecision::ContractPreservedNewAbi {
                contract_id,
                old_abi_id: _,
                new_abi_id: _,
            } => {
                verify_caller_import_compatibility(
                    &prior_hit.record.identity.contract_id,
                    &new_layer,
                )
                .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.message))?;
                if candidate_stack_bound_bytes <= prior_hit.record.stack_bound_bytes {
                    Ok(EarlyCutoffVerdict::CallerAdmittedTighterCallee {
                        prior_cache_key: prior_key.as_str().to_string(),
                        contract_id,
                        old_stack_bytes: prior_hit.record.stack_bound_bytes,
                        new_stack_bytes: candidate_stack_bound_bytes,
                        reason: format!(
                            "caller_admitted_under_tighter_callee: portable contract_id preserved across tighter ABI (stack {}B <= {}B)",
                            candidate_stack_bound_bytes, prior_hit.record.stack_bound_bytes
                        ),
                    })
                } else {
                    Ok(EarlyCutoffVerdict::FullReverifyRequired {
                        reason: format!(
                            "callee stack bound widened across ABI change ({}B > {}B): re-verification required",
                            candidate_stack_bound_bytes, prior_hit.record.stack_bound_bytes
                        ),
                    })
                }
            }
            SemanticCutoffDecision::FullReverifyRequired { reason } => {
                Ok(EarlyCutoffVerdict::FullReverifyRequired { reason })
            }
        }
    }

    /// Lists all cache keys currently stored under `.noble-cache/entries/`.
    pub fn list_entries(&self) -> Result<Vec<CacheKey>, WorkflowError> {
        let entries_dir = self.root.join("entries");
        if !entries_dir.is_dir() {
            return Ok(Vec::new());
        }
        let mut keys = Vec::new();
        for entry in fs::read_dir(&entries_dir).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed reading `{}`: {e}", entries_dir.display()),
            )
        })? {
            let entry = entry.map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
            if entry.path().is_dir() {
                let name = entry.file_name();
                if let Some(s) = name.to_str() {
                    if let Ok(k) = CacheKey::parse(s) {
                        keys.push(k);
                    }
                }
            }
        }
        keys.sort();
        Ok(keys)
    }
}

/// Deterministic compiled-in verifier closure pin digest for the embedded `NoStdLeanKernel`.
pub fn default_verifier_closure_sha256() -> String {
    let mut h = blake3::Hasher::new();
    h.update(VERIFIER_CLOSURE_PIN_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    h.update(NOSTD_LEAN_KERNEL_ID.as_bytes());
    h.update(&[0u8]);
    h.update(NLD1_SCHEMA_ID.as_bytes());
    encode_hex(h.finalize().as_bytes())
}

/// Computes deterministic 4-layer identity for a parsed canonical `.nssa` kernel + artifact bytes.
pub fn derive_four_layer_identity(
    model: &ParsedNssaViewModel,
    dossier_spec_id: Option<&str>,
    target_isa: &str,
    stack_bound_bytes: u64,
    artifact_bytes: &[u8],
    verifier_closure_sha256: Option<&str>,
) -> Result<FourLayerCacheIdentity, WorkflowError> {
    let spec_id = match dossier_spec_id {
        Some(raw) => {
            validate_blake3_hex64(raw, "spec_id")
                .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_DOSSIER, e.message))?;
            raw.to_string()
        }
        None => {
            let mut h = blake3::Hasher::new();
            h.update(b"noble-spec/v1");
            h.update(&[0u8]);
            h.update(model.ssa_blake3.as_bytes());
            encode_hex(h.finalize().as_bytes())
        }
    };

    let mut ch = blake3::Hasher::new();
    ch.update(b"noble-contract/v1");
    ch.update(&[0u8]);
    ch.update(spec_id.as_bytes());
    ch.update(&[0u8]);
    ch.update(model.fn_name.as_bytes());
    ch.update(&[0u8]);
    ch.update(model.ret_ty.as_bytes());
    for p in &model.params {
        ch.update(&[0u8]);
        ch.update(p.kind.nssa_label().as_bytes());
        ch.update(&[0u8]);
        ch.update(p.permission.tag().as_bytes());
    }
    for pre in &model.pre_directives {
        ch.update(&[0u8]);
        ch.update(pre.as_bytes());
    }
    for post in &model.post_annotations {
        ch.update(&[0u8]);
        ch.update(post.as_bytes());
    }
    let contract_id = encode_hex(ch.finalize().as_bytes());

    let mut ah = blake3::Hasher::new();
    ah.update(b"noble-abi/v1");
    ah.update(&[0u8]);
    ah.update(contract_id.as_bytes());
    ah.update(&[0u8]);
    ah.update(target_isa.as_bytes());
    ah.update(&[0u8]);
    ah.update(b"sysv-amd64");
    ah.update(&[0u8]);
    ah.update(&stack_bound_bytes.to_le_bytes());
    let abi_id = encode_hex(ah.finalize().as_bytes());

    let artifact_blake3 = encode_hex(blake3::hash(artifact_bytes).as_bytes());
    let closure = match verifier_closure_sha256 {
        Some(c) => {
            validate_blake3_hex64(c, "verifier_closure_sha256")
                .map_err(|e| WorkflowError::fail(E_NCLI_USAGE, e.message))?;
            c.to_string()
        }
        None => default_verifier_closure_sha256(),
    };

    let id = FourLayerCacheIdentity {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        verifier_closure_sha256: closure,
    };
    id.validate()?;
    Ok(id)
}

/// Read-only diagnostic inspection of an external evidence/receipt JSON file.
///
/// SECURITY INVARIANT (`P0-2`): Untrusted JSON evidence files NEVER grant `SpecVerified`
/// or `proof_replayed = true` and NEVER admit execution.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ExternalEvidenceSummary {
    diagnostic_depth: VerificationDepth,
    spec_id: Option<String>,
    artifact_blake3: Option<String>,
}

fn clamp_unauthenticated_depth(depth: VerificationDepth) -> VerificationDepth {
    match depth {
        VerificationDepth::SpecVerified => VerificationDepth::AuthenticatedUnreplayed,
        other => other,
    }
}

fn parse_external_evidence_file(path: &Path) -> Result<ExternalEvidenceSummary, WorkflowError> {
    let raw = read_bounded_workflow_file(path, MAX_JSON_FILE_BYTES)?;
    let val: Value = serde_json::from_slice(&raw).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_INVALID_ARTIFACT,
            format!("invalid evidence JSON `{}`: {e}", path.display()),
        )
    })?;
    let obj = val.as_object().ok_or_else(|| {
        WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, "evidence JSON must be an object")
    })?;

    let raw_depth = if let Some(raw_depth) = obj.get("verification_depth").and_then(Value::as_str) {
        VerificationDepth::parse_strict(raw_depth)?
    } else if let Some(status) = obj.get("status").and_then(Value::as_str) {
        match status {
            "authenticated_unreplayed" => VerificationDepth::AuthenticatedUnreplayed,
            "spec_verified" => VerificationDepth::SpecVerified,
            "compilation_verified" => VerificationDepth::CompilationVerified,
            _ => VerificationDepth::Unverified,
        }
    } else {
        VerificationDepth::Unverified
    };

    // Never trust raw JSON booleans or unauthenticated `spec_verified` labels to escalate admission!
    let diagnostic_depth = clamp_unauthenticated_depth(raw_depth);
    let spec_id = optional_json_hex64(obj, "spec_id", E_NCLI_INVALID_ARTIFACT)?;
    let artifact_blake3 = optional_json_hex64(obj, "artifact_blake3", E_NCLI_INVALID_ARTIFACT)?;

    Ok(ExternalEvidenceSummary {
        diagnostic_depth,
        spec_id,
        artifact_blake3,
    })
}

/// Extracts `spec_id` from a frozen spec dossier JSON (fail-closed if malformed).
fn extract_dossier_spec_id(path: &Path) -> Result<String, WorkflowError> {
    let raw = read_bounded_workflow_file(path, MAX_JSON_FILE_BYTES)?;
    let val: Value = serde_json::from_slice(&raw).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_INVALID_DOSSIER,
            format!("invalid spec dossier JSON `{}`: {e}", path.display()),
        )
    })?;
    let obj = val.as_object().ok_or_else(|| {
        WorkflowError::fail(E_NCLI_INVALID_DOSSIER, "dossier JSON must be an object")
    })?;
    let spec_id = obj
        .get("spec_id")
        .and_then(Value::as_str)
        .or_else(|| {
            obj.get("identity")
                .and_then(Value::as_object)
                .and_then(|id| id.get("spec_id"))
                .and_then(Value::as_str)
        })
        .ok_or_else(|| {
            WorkflowError::fail(
                E_NCLI_INVALID_DOSSIER,
                format!("dossier `{}` missing `spec_id` field", path.display()),
            )
        })?;
    validate_blake3_hex64(spec_id, "spec_id")
        .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_DOSSIER, e.message))?;
    Ok(spec_id.to_string())
}

/// Deterministic zero-config discovery of `.nssa`/`.nfd1` kernel and optional frozen dossier.
fn discover_project_inputs(
    project_dir: &Path,
) -> Result<(PathBuf, Option<PathBuf>), WorkflowError> {
    let resolved_dir = resolve_no_symlink_path(project_dir)?;
    let dir_meta = fs::symlink_metadata(&resolved_dir).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_IO,
            format!(
                "failed to stat project dir `{}`: {e}",
                project_dir.display()
            ),
        )
    })?;
    if !dir_meta.is_dir() {
        return Err(WorkflowError::fail(
            E_NCLI_IO,
            format!(
                "project path `{}` is not a directory",
                project_dir.display()
            ),
        ));
    }
    let mut nssa_files: Vec<PathBuf> = Vec::new();
    let mut nfd1_files: Vec<PathBuf> = Vec::new();
    let mut dossier_files: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(&resolved_dir).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_IO,
            format!(
                "failed reading project dir `{}`: {e}",
                project_dir.display()
            ),
        )
    })? {
        let entry = entry.map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
        let file_type = entry
            .file_type()
            .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
        if file_type.is_symlink() || !file_type.is_file() {
            continue;
        }
        let p = entry.path();
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or_default();
        if name.ends_with(".nssa") {
            nssa_files.push(p);
        } else if p
            .extension()
            .and_then(|s| s.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("nfd1"))
        {
            nfd1_files.push(p);
        } else if name.ends_with(".json") && name.contains("dossier") {
            dossier_files.push(p);
        }
    }
    nssa_files.sort();
    nfd1_files.sort();
    dossier_files.sort();

    let total_kernels = nssa_files.len().saturating_add(nfd1_files.len());
    if total_kernels == 0 {
        return Err(WorkflowError::fail(
            E_NCLI_USAGE,
            format!(
                "no `.nssa` or `.nfd1` kernel found in `{}`; pass `<FILE.nssa|FILE.nfd1>` explicitly",
                project_dir.display()
            ),
        ));
    }
    if total_kernels > 1 {
        return Err(WorkflowError::fail(
            E_NCLI_USAGE,
            format!(
                "ambiguous project inputs in `{}` ({} `.nssa`, {} `.nfd1`); specify one explicitly",
                project_dir.display(),
                nssa_files.len(),
                nfd1_files.len()
            ),
        ));
    }
    let candidate = nssa_files
        .into_iter()
        .chain(nfd1_files)
        .next()
        .ok_or_else(|| {
            WorkflowError::fail(
                E_NCLI_USAGE,
                format!(
                    "no `.nssa` or `.nfd1` kernel found in `{}`",
                    project_dir.display()
                ),
            )
        })?;
    let dossier = dossier_files.into_iter().next();
    Ok((candidate, dossier))
}

/// Evaluates the fail-closed `spec_verified` admission gate (`r[NCLI-DEFAULT-01]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionEvaluation {
    pub verification_depth: VerificationDepth,
    pub proof_replayed: bool,
    pub admitted: bool,
    pub diagnostic_override: DiagnosticOverride,
    pub reason: String,
}

pub fn evaluate_admission_gate(
    depth: VerificationDepth,
    proof_replayed: bool,
    override_policy: DiagnosticOverride,
) -> Result<AdmissionEvaluation, WorkflowError> {
    if depth == VerificationDepth::SpecVerified && proof_replayed {
        return Ok(AdmissionEvaluation {
            verification_depth: depth,
            proof_replayed: true,
            admitted: true,
            diagnostic_override: override_policy,
            reason: "consumer-verified spec_verified proof replay admitted".to_string(),
        });
    }

    match override_policy {
        DiagnosticOverride::StrictDefault => Err(WorkflowError::fail(
            E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
            format!(
                "default policy requires `spec_verified` with consumer proof replay; artifact is `{}` (proof_replayed={proof_replayed})",
                depth.as_str()
            ),
        )),
        DiagnosticOverride::AllowUnreplayedAuthOnly => {
            if matches!(
                depth,
                VerificationDepth::AuthenticatedUnreplayed | VerificationDepth::SpecVerified
            ) {
                Ok(AdmissionEvaluation {
                    verification_depth: depth,
                    proof_replayed,
                    admitted: false,
                    diagnostic_override: override_policy,
                    reason: "diagnostic override `--allow-unreplayed-auth-only`: admitted=false; execution remains forbidden".to_string(),
                })
            } else {
                Err(WorkflowError::fail(
                    E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
                    format!(
                        "`--allow-unreplayed-auth-only` does not admit `{}` artifacts",
                        depth.as_str()
                    ),
                ))
            }
        }
        DiagnosticOverride::AllowCompilationVerifiedOnly => {
            if matches!(
                depth,
                VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified
            ) {
                Ok(AdmissionEvaluation {
                    verification_depth: depth,
                    proof_replayed,
                    admitted: false,
                    diagnostic_override: override_policy,
                    reason: "diagnostic override `--allow-compilation-verified-only`: admitted=false; execution remains forbidden".to_string(),
                })
            } else {
                Err(WorkflowError::fail(
                    E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
                    format!(
                        "`--allow-compilation-verified-only` does not admit `{}` artifacts",
                        depth.as_str()
                    ),
                ))
            }
        }
    }
}

/// Consumer-owned expected Lean 4 theorem statement AST binding the verified `.npkg` header
/// `spec_id` and executable `exec_text_blake3` inside `NoStdLeanKernel::verify_binary_delta_export`:
/// `NobleSpecVerified (NobleSpecId.<spec_id_hex>) (NobleExecText.<exec_text_blake3>)`.
pub fn build_workflow_expected_statement(
    spec_id_hex: &str,
    exec_text_blake3: &str,
) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("NobleSpecVerified".to_string()),
        vec![
            OptionBNoStdExprAst::Const(format!("NobleSpecId.{spec_id_hex}")),
            OptionBNoStdExprAst::Const(format!("NobleExecText.{exec_text_blake3}")),
        ],
    )
}

/// Replays an `NLD1` binary delta export through the embedded `#![no_std]` CIC kernel (`NoStdLeanKernel`)
/// against a consumer-derived expected theorem statement bound to `(spec_id, exec_text_blake3)`.
struct Nld1ReplaySummary {
    delta_blake3: String,
    base_closure_blake3: String,
    delta_checked_decls: usize,
    axioms_used: Vec<String>,
    replayed_by_nostd_kernel: bool,
    statement_bound: bool,
    /// Every replayed theorem was bound to its symbol's exact bytes and to consumer-pinned
    /// definitions ([`noble_verify_core::DeltaCodeBinding`]). The workflow has no consumer
    /// specification to pin against, so this is never `true` today (audit C1/C2).
    code_bound: bool,
}

fn verify_nld1_payload(
    nld1_bytes: &[u8],
    base_ndjson_path: Option<&Path>,
    target_decl: Option<String>,
    expected_spec_id_hex: &str,
    expected_exec_text_blake3: &str,
) -> Result<Nld1ReplaySummary, WorkflowError> {
    let delta_blake3 = encode_hex(blake3::hash(nld1_bytes).as_bytes());
    let decoded = decode_binary_delta_export(nld1_bytes).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_INVALID_ARTIFACT,
            format!("NLD1 delta decode failed ({}): {}", e.code, e.message),
        )
    })?;
    let base_closure_blake3 = encode_hex(&decoded.base_closure_blake3());

    if let Some(base_path) = base_ndjson_path {
        let base_bytes = read_bounded_workflow_file(base_path, MAX_NDJSON_FILE_BYTES)?;
        let resolved_root =
            target_decl.or_else(|| decoded.decls().last().map(|d| decoded.display_name(d.name)));
        let Some(root_name) = resolved_root else {
            return Err(WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                "NLD1 delta contains zero declarations; cannot bind target theorem",
            ));
        };
        let expected_stmt =
            build_workflow_expected_statement(expected_spec_id_hex, expected_exec_text_blake3);
        let kernel = NoStdLeanKernel::new();
        let checkpoint = kernel
            .checkpoint_base_env(
                &base_bytes,
                BaseCheckpointRoots::AllDeclsInDag,
                MAX_NDJSON_FILE_BYTES as usize,
                &WORKFLOW_KERNEL_LIMITS,
            )
            .map_err(|e| WorkflowError::fail(e.code, e.message))?;
        let policy = DeltaVerifyPolicy {
            target_root: Some(root_name),
            expected_statement: Some(expected_stmt),
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: WORKFLOW_KERNEL_LIMITS,
        };
        let report = kernel
            .verify_binary_delta_export(&checkpoint, nld1_bytes, &policy)
            .map_err(|e| WorkflowError::fail(e.code, e.message))?;
        Ok(Nld1ReplaySummary {
            delta_blake3,
            base_closure_blake3: encode_hex(&report.base_closure_blake3()),
            delta_checked_decls: report.delta_checked_decls(),
            axioms_used: report.target_axioms_used().unwrap_or(&[]).to_vec(),
            replayed_by_nostd_kernel: true,
            statement_bound: true,
            // `NobleSpecVerified`, `NobleSpecId.*` and `NobleExecText.*` are defined by the
            // package itself and match by name only: nothing here ties the theorem to the bytes.
            code_bound: false,
        })
    } else {
        Ok(Nld1ReplaySummary {
            delta_blake3,
            base_closure_blake3,
            delta_checked_decls: usize::try_from(decoded.delta_decl_count()).unwrap_or(0),
            axioms_used: Vec::new(),
            replayed_by_nostd_kernel: false,
            statement_bound: false,
            code_bound: false,
        })
    }
}

fn replay_npkg_v3_embedded_proofs(
    npkg_bytes: &[u8],
    base_ndjson_path: &Path,
) -> Result<Nld1ReplaySummary, WorkflowError> {
    let v3 = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|e| WorkflowError::fail(e.code, e.message))?;
    let base_raw = read_bounded_workflow_file(base_ndjson_path, MAX_NDJSON_FILE_BYTES)?;
    let ckpt = noble_verify_core::lean_kernel_nostd::checkpoint_base_env(
        &base_raw,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_NDJSON_FILE_BYTES as usize,
        &WORKFLOW_KERNEL_LIMITS,
    )
    .map_err(|e| {
        WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, format!("invalid base-ndjson: {e}"))
    })?;

    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let exec_text = v3.exec_text_slice();
    let sym_spec_hex = encode_hex(v3.spec_id());
    for sym in v3.symbols() {
        let start = sym.exec_offset() as usize;
        let end = start.saturating_add(sym.size_bytes() as usize);
        let sym_bytes = exec_text.get(start..end).unwrap_or(&[]);
        let sym_text_hex = encode_hex(blake3::hash(sym_bytes).as_bytes());
        expected_statements.insert(
            (sym.isa().to_string(), sym.name().to_string()),
            build_workflow_expected_statement(&sym_spec_hex, &sym_text_hex),
        );
    }

    let replayed = noble_witness_check::npkg_v3::verify_npkg_v3_with_nostd_replay(
        npkg_bytes,
        &NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint: &ckpt,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&expected_statements),
            symbol_bindings: None,
            limits: WORKFLOW_KERNEL_LIMITS,
        },
    )
    .map_err(|e| WorkflowError::fail(e.code, e.message))?;

    let mut total_decls = 0usize;
    let mut axioms_set: BTreeSet<String> = BTreeSet::new();
    for rec in replayed.symbol_proofs() {
        total_decls = total_decls.saturating_add(rec.delta_checked_decls());
        for ax in rec.target_axioms_used() {
            axioms_set.insert(ax.as_core_str().to_owned());
        }
    }
    Ok(Nld1ReplaySummary {
        delta_blake3: replayed.proof_table_blake3().to_owned(),
        base_closure_blake3: replayed.base_closure_blake3().to_owned(),
        delta_checked_decls: total_decls,
        axioms_used: axioms_set.into_iter().collect(),
        replayed_by_nostd_kernel: true,
        statement_bound: replayed.statement_bound(),
        code_bound: replayed.code_bound(),
    })
}

/// Inspects unauthenticated metadata embedded inside `.npkg` JSON trailer (if present).
///
/// SECURITY INVARIANT (`P0-2`): Unauthenticated `.npkg` metadata MUST NEVER return
/// `VerificationDepth::SpecVerified`; any self-claimed `"spec_verified"` is downgraded to
/// `VerificationDepth::AuthenticatedUnreplayed` until consumer-bound `NLD1` replay succeeds.
fn inspect_npkg_embedded_depth(metadata_json: &[u8]) -> (VerificationDepth, Option<String>) {
    if metadata_json.is_empty() {
        return (VerificationDepth::AuthenticatedUnreplayed, None);
    }
    let Ok(val) = serde_json::from_slice::<Value>(metadata_json) else {
        return (VerificationDepth::Unverified, None);
    };
    let Some(obj) = val.as_object() else {
        return (VerificationDepth::Unverified, None);
    };
    let raw_depth = obj
        .get("verification_depth")
        .and_then(Value::as_str)
        .and_then(|s| VerificationDepth::parse_strict(s).ok())
        .unwrap_or(VerificationDepth::AuthenticatedUnreplayed);
    let depth = clamp_unauthenticated_depth(raw_depth);
    let spec_id = obj
        .get("spec_id")
        .and_then(Value::as_str)
        .filter(|s| validate_blake3_hex64(s, "spec_id").is_ok())
        .map(ToString::to_string);
    (depth, spec_id)
}

struct LoadedBuildInput {
    input_kind: DagInputKind,
    dag_root_digest: Option<String>,
    raw_bytes: Vec<u8>,
    parsed: ParsedNssaViewModel,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BuildInputMode {
    Auto,
    ForceNssa,
    ForceNfd1,
}

fn load_workflow_build_input(
    resolved_input: &Path,
    input_mode: BuildInputMode,
) -> Result<LoadedBuildInput, WorkflowError> {
    let max_read = match input_mode {
        BuildInputMode::ForceNssa => MAX_NSSA_FILE_BYTES,
        BuildInputMode::ForceNfd1 => MAX_FLAT_DAG_BYTES as u64,
        BuildInputMode::Auto => MAX_NSSA_FILE_BYTES.max(MAX_FLAT_DAG_BYTES as u64),
    };
    let raw_bytes = read_bounded_workflow_file(resolved_input, max_read)?;
    let decode_as_nfd1 = match input_mode {
        BuildInputMode::ForceNfd1 => true,
        BuildInputMode::ForceNssa => false,
        BuildInputMode::Auto => {
            let has_nfd1_ext = resolved_input
                .extension()
                .and_then(|s| s.to_str())
                .is_some_and(|ext| ext.eq_ignore_ascii_case("nfd1"));
            has_nfd1_ext || raw_bytes.starts_with(FLAT_DAG_WIRE_MAGIC)
        }
    };

    if decode_as_nfd1 {
        let arena = FlatDagArena::decode_nfd1(&raw_bytes).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                format!(
                    "invalid .nfd1 `{}` ({}): {}",
                    resolved_input.display(),
                    e.code,
                    e.message
                ),
            )
        })?;
        let dag_root_digest = arena.root_digest().to_hex().as_str().to_string();
        let prog = arena.to_store_world_prog().map_err(|e| {
            WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                format!(
                    "non-program .nfd1 `{}` ({}): {}",
                    resolved_input.display(),
                    e.code,
                    e.message
                ),
            )
        })?;
        let nssa_src =
            render_store_world_prog_as_nssa(&prog, DEFAULT_NFD1_VIEW_FN_NAME).map_err(|e| {
                WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!(
                        "failed projecting .nfd1 `{}` to canonical .nssa: {e}",
                        resolved_input.display()
                    ),
                )
            })?;
        let parsed = parse_nssa_for_view(&nssa_src).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                format!(
                    "projected .nssa from `{}` failed view parse: {}",
                    resolved_input.display(),
                    e.message
                ),
            )
        })?;
        Ok(LoadedBuildInput {
            input_kind: DagInputKind::Nfd1,
            dag_root_digest: Some(dag_root_digest),
            raw_bytes,
            parsed,
        })
    } else {
        if raw_bytes.len() as u64 > MAX_NSSA_FILE_BYTES {
            return Err(WorkflowError::fail(
                E_NCLI_IO,
                format!(
                    "`{}` exceeds {} byte cap ({} bytes)",
                    resolved_input.display(),
                    MAX_NSSA_FILE_BYTES,
                    raw_bytes.len()
                ),
            ));
        }
        let nssa_src = std::str::from_utf8(&raw_bytes).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_INVALID_NSSA,
                format!("`.nssa` file is not valid UTF-8: {e}"),
            )
        })?;
        // Strictly rejects non-.nssa inputs (including rendered Rust/C views from `noble view`).
        let parsed = parse_nssa_for_view(nssa_src)
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_NSSA, e.message))?;
        Ok(LoadedBuildInput {
            input_kind: DagInputKind::Nssa,
            dag_root_digest: None,
            raw_bytes,
            parsed,
        })
    }
}

/// Executes `noble build` unified workflow with 4-layer identity + `.noble-cache/` early cutoff.
pub fn cmd_workflow_build(
    args: &[String],
    _explicit_bin_dir: Option<&Path>,
) -> Result<(), WorkflowError> {
    let started = Instant::now();
    let mut explicit_input: Option<(PathBuf, BuildInputMode)> = None;
    let mut project_dir: Option<PathBuf> = None;
    let mut dossier_path: Option<PathBuf> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut npkg_path: Option<PathBuf> = None;
    let mut nld1_path: Option<PathBuf> = None;
    let mut evidence_path: Option<PathBuf> = None;
    let mut target_isa = "x86_64-baseline".to_string();
    let mut stack_bound_bytes: u64 = 4096;
    let mut verifier_closure: Option<String> = None;
    let mut format = WorkflowOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: noble build [<FILE.nssa|FILE.nfd1>] [--nssa <PATH> | --nfd1 <PATH>] [--project <DIR>] [--dossier <JSON>] [--cache-dir <DIR>] [--npkg <PATH>] [--nld1 <PATH>] [--evidence <JSON>] [--target-isa <ISA>] [--stack-bound <BYTES>] [--verifier-closure <HEX>] [--json]"
                );
                return Ok(());
            }
            "--json" => {
                format = WorkflowOutputFormat::Json;
                i += 1;
            }
            "--nssa" => {
                if explicit_input.is_some() {
                    return Err(WorkflowError::usage(
                        "duplicate or mutually exclusive input path for `noble build`",
                    ));
                }
                explicit_input = Some((
                    PathBuf::from(next_arg(args, &mut i, "--nssa")?),
                    BuildInputMode::ForceNssa,
                ));
            }
            "--nfd1" => {
                if explicit_input.is_some() {
                    return Err(WorkflowError::usage(
                        "duplicate or mutually exclusive input path for `noble build`",
                    ));
                }
                explicit_input = Some((
                    PathBuf::from(next_arg(args, &mut i, "--nfd1")?),
                    BuildInputMode::ForceNfd1,
                ));
            }
            "--project" => {
                project_dir = Some(PathBuf::from(next_arg(args, &mut i, "--project")?));
            }
            "--dossier" => {
                dossier_path = Some(PathBuf::from(next_arg(args, &mut i, "--dossier")?));
            }
            "--cache-dir" => {
                cache_dir = Some(PathBuf::from(next_arg(args, &mut i, "--cache-dir")?));
            }
            "--npkg" => {
                npkg_path = Some(PathBuf::from(next_arg(args, &mut i, "--npkg")?));
            }
            "--nld1" => {
                nld1_path = Some(PathBuf::from(next_arg(args, &mut i, "--nld1")?));
            }
            "--evidence" => {
                evidence_path = Some(PathBuf::from(next_arg(args, &mut i, "--evidence")?));
            }
            "--target-isa" => {
                target_isa = next_arg(args, &mut i, "--target-isa")?;
            }
            "--stack-bound" => {
                let raw = next_arg(args, &mut i, "--stack-bound")?;
                stack_bound_bytes = raw.parse::<u64>().map_err(|_| {
                    WorkflowError::usage(format!("invalid integer `--stack-bound {raw}`"))
                })?;
            }
            "--verifier-closure" => {
                verifier_closure = Some(next_arg(args, &mut i, "--verifier-closure")?);
            }
            other => {
                if let Some(v) = other.strip_prefix("--nssa=") {
                    if explicit_input.is_some() {
                        return Err(WorkflowError::usage(
                            "duplicate or mutually exclusive input path for `noble build`",
                        ));
                    }
                    if v.is_empty() {
                        return Err(WorkflowError::usage("--nssa= requires a path"));
                    }
                    explicit_input = Some((PathBuf::from(v), BuildInputMode::ForceNssa));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--nfd1=") {
                    if explicit_input.is_some() {
                        return Err(WorkflowError::usage(
                            "duplicate or mutually exclusive input path for `noble build`",
                        ));
                    }
                    if v.is_empty() {
                        return Err(WorkflowError::usage("--nfd1= requires a path"));
                    }
                    explicit_input = Some((PathBuf::from(v), BuildInputMode::ForceNfd1));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--cache-dir=") {
                    cache_dir = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--dossier=") {
                    dossier_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--npkg=") {
                    npkg_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--nld1=") {
                    nld1_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--evidence=") {
                    evidence_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--project=") {
                    project_dir = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--target-isa=") {
                    target_isa = v.to_string();
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--stack-bound=") {
                    stack_bound_bytes = v.parse::<u64>().map_err(|_| {
                        WorkflowError::usage(format!("invalid integer `--stack-bound={v}`"))
                    })?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(WorkflowError::usage(format!(
                        "unknown argument `{other}` for `noble build`"
                    )));
                } else {
                    if explicit_input.is_some() {
                        return Err(WorkflowError::usage(
                            "unexpected extra positional argument for `noble build`",
                        ));
                    }
                    explicit_input = Some((PathBuf::from(other), BuildInputMode::Auto));
                    i += 1;
                }
            }
        }
    }

    let (resolved_input, input_mode, discovered_dossier) =
        match (explicit_input, project_dir.as_deref()) {
            (Some((p, mode)), _) => (p, mode, dossier_path),
            (None, Some(dir)) => {
                let (found_input, found_dossier) = discover_project_inputs(dir)?;
                (
                    found_input,
                    BuildInputMode::Auto,
                    dossier_path.or(found_dossier),
                )
            }
            (None, None) => {
                let cwd = std::env::current_dir()
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
                let (found_input, found_dossier) = discover_project_inputs(&cwd)?;
                (
                    found_input,
                    BuildInputMode::Auto,
                    dossier_path.or(found_dossier),
                )
            }
        };

    let loaded_input = load_workflow_build_input(&resolved_input, input_mode)?;
    let LoadedBuildInput {
        input_kind,
        dag_root_digest,
        raw_bytes: input_raw_bytes,
        parsed,
    } = loaded_input;

    let dossier_spec_id = match discovered_dossier.as_deref() {
        Some(dp) => Some(extract_dossier_spec_id(dp)?),
        None => None,
    };

    let npkg_bytes = match npkg_path.as_deref() {
        Some(p) => {
            let bytes = read_bounded_workflow_file(p, NPKG_MAX_FILE_BYTES)?;
            if is_unpkg_magic(&bytes) {
                return Err(WorkflowError::fail(
                    E_UNPKG_NOT_NPKG,
                    format!(
                        "`{}` is an unverified .unpkg container (`UNPK\\x01\\x00\\x00\\x00`), not an .npkg",
                        p.display()
                    ),
                ));
            }
            if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
                let _v3 = verify_npkg_v3_structural_bytes(&bytes).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_INVALID_ARTIFACT,
                        format!("invalid .npkg v3 `{}`: {e}", p.display()),
                    )
                })?;
            } else {
                let _view = verify_npkg_structural_bytes(&bytes).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_INVALID_ARTIFACT,
                        format!("invalid .npkg `{}`: {e}", p.display()),
                    )
                })?;
            }
            Some(bytes)
        }
        None => None,
    };
    let nld1_bytes = match nld1_path.as_deref() {
        Some(p) => {
            let bytes = read_bounded_workflow_file(p, MAX_DELTA_WIRE_BYTES as u64)?;
            let _decoded = decode_binary_delta_export(&bytes).map_err(|e| {
                WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!("invalid NLD1 `{}`: {}", p.display(), e.message),
                )
            })?;
            Some(bytes)
        }
        None => None,
    };

    let (verification_depth, proof_replayed) = match evidence_path.as_deref() {
        Some(ep) => {
            let ev = parse_external_evidence_file(ep)?;
            // Untrusted evidence JSON NEVER escalates to SpecVerified or proof_replayed = true!
            (ev.diagnostic_depth, false)
        }
        None => (VerificationDepth::Unverified, false),
    };

    let artifact_slice: &[u8] = match npkg_bytes.as_deref() {
        Some(b) => b,
        None => &input_raw_bytes,
    };
    let text_bytes: &[u8] = match npkg_bytes.as_deref() {
        Some(b) if b.starts_with(&NPKG_MAGIC_V3_BYTES) => {
            let v3 = verify_npkg_v3_structural_bytes(b)
                .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.to_string()))?;
            if v3.exec_text_slice().is_empty() {
                v3.payload_slice()
            } else {
                v3.exec_text_slice()
            }
        }
        Some(b) => {
            let view = verify_npkg_structural_bytes(b)
                .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, e.to_string()))?;
            if view.exec_text_slice().is_empty() {
                view.payload_slice()
            } else {
                view.exec_text_slice()
            }
        }
        None => parsed.ssa_blake3.as_bytes(),
    };

    let identity = derive_four_layer_identity(
        &parsed,
        dossier_spec_id.as_deref(),
        &target_isa,
        stack_bound_bytes,
        artifact_slice,
        verifier_closure.as_deref(),
    )?;

    let manifest_spec_bytes = format!(
        "{{\"schema\":\"noble-pinned-spec-manifest/v2\",\"spec_id\":\"{}\",\"contract_id\":\"{}\"}}",
        identity.spec_id, identity.contract_id
    )
    .into_bytes();

    let resolved_cache_dir = cache_dir.unwrap_or_else(|| {
        resolved_input
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .join(".noble-cache")
    });
    let cache = NobleCacheStore::new(&resolved_cache_dir);
    let cutoff = cache.evaluate_early_cutoff(
        &identity,
        &parsed.ssa_blake3,
        text_bytes,
        &manifest_spec_bytes,
        stack_bound_bytes,
    )?;

    let (cache_status, stored_record) = match &cutoff {
        EarlyCutoffVerdict::ExactCacheHit { cache_key } => {
            let k = CacheKey::parse(cache_key)?;
            let hit = cache.lookup_verified(&k)?.ok_or_else(|| {
                WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "cache entry vanished during read")
            })?;
            ("hit", hit.record)
        }
        EarlyCutoffVerdict::TextEarlyCutoffReuse {
            prior_cache_key: _,
            text_manifest_digest: _,
            reason: _,
        }
        | EarlyCutoffVerdict::CallerAdmittedTighterCallee {
            prior_cache_key: _,
            contract_id: _,
            old_stack_bytes: _,
            new_stack_bytes: _,
            reason: _,
        } => {
            let rec = cache.store_entry(
                identity.clone(),
                &parsed.ssa_blake3,
                &parsed.fn_name,
                verification_depth,
                proof_replayed,
                npkg_bytes.as_deref(),
                nld1_bytes.as_deref(),
                text_bytes,
                &manifest_spec_bytes,
                stack_bound_bytes,
            )?;
            ("early_cutoff_hit", rec)
        }
        EarlyCutoffVerdict::FullReverifyRequired { reason: _ } => {
            let rec = cache.store_entry(
                identity.clone(),
                &parsed.ssa_blake3,
                &parsed.fn_name,
                verification_depth,
                proof_replayed,
                npkg_bytes.as_deref(),
                nld1_bytes.as_deref(),
                text_bytes,
                &manifest_spec_bytes,
                stack_bound_bytes,
            )?;
            ("miss_populated", rec)
        }
    };

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    match format {
        WorkflowOutputFormat::Json => {
            let out = json!({
                "ok": true,
                "command": "build",
                "trust_role": "untrusted_cli_coordinator",
                "receipt_minted": false,
                "admitted": false,
                "input_kind": input_kind.as_str(),
                "dag_root_digest": dag_root_digest,
                "nssa_path": resolved_input.display().to_string(),
                "dossier_path": discovered_dossier.as_ref().map(|p| p.display().to_string()),
                "fn_name": parsed.fn_name,
                "ssa_blake3": parsed.ssa_blake3,
                "spec_id": stored_record.identity.spec_id,
                "contract_id": stored_record.identity.contract_id,
                "abi_id": stored_record.identity.abi_id,
                "artifact_blake3": stored_record.identity.artifact_blake3,
                "verifier_closure_sha256": stored_record.identity.verifier_closure_sha256,
                "cache_dir": resolved_cache_dir.display().to_string(),
                "cache_key": stored_record.cache_key.as_str(),
                "cache_status": cache_status,
                "early_cutoff": cutoff.tag(),
                "verification_depth": stored_record.verification_depth.as_str(),
                "stack_bound_bytes": stored_record.stack_bound_bytes,
                "elapsed_ms": elapsed_ms,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out)
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
            );
        }
        WorkflowOutputFormat::Text => {
            println!(
                "NOBLE BUILD OK: {} ({})",
                resolved_input.display(),
                parsed.fn_name
            );
            println!("  trust_role          : untrusted_cli_coordinator (receipt_minted=false)");
            println!("  input_kind          : {}", input_kind.as_str());
            if let Some(ref root_hex) = dag_root_digest {
                println!("  dag_root_digest     : {root_hex}");
            }
            println!("  spec_id             : {}", stored_record.identity.spec_id);
            println!(
                "  contract_id         : {}",
                stored_record.identity.contract_id
            );
            println!("  abi_id              : {}", stored_record.identity.abi_id);
            println!(
                "  artifact_blake3     : {}",
                stored_record.identity.artifact_blake3
            );
            println!(
                "  cache_key           : {}",
                stored_record.cache_key.as_str()
            );
            println!(
                "  cache_status        : {cache_status} (early_cutoff={})",
                cutoff.tag()
            );
            println!(
                "  verification_depth  : {}",
                stored_record.verification_depth.as_str()
            );
            println!("  elapsed_ms          : {elapsed_ms:.3}");
        }
    }
    Ok(())
}

struct ArtifactActionCliArgs {
    npkg_path: Option<PathBuf>,
    cache_dir: Option<PathBuf>,
    cache_key_arg: Option<String>,
    nld1_path: Option<PathBuf>,
    base_ndjson_path: Option<PathBuf>,
    target_decl: Option<String>,
    evidence_path: Option<PathBuf>,
    override_policy: DiagnosticOverride,
    exec_diag: ExecDiagnosticMode,
    format: WorkflowOutputFormat,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArtifactActionKind {
    Verify,
    Run,
}

enum ParsedArtifactActionArgs {
    HelpPrinted,
    Parsed(ArtifactActionCliArgs),
}

fn parse_artifact_action_args(
    args: &[String],
    kind: ArtifactActionKind,
) -> Result<ParsedArtifactActionArgs, WorkflowError> {
    let (cmd_label, usage_line) = match kind {
        ArtifactActionKind::Verify => (
            "noble verify",
            concat!(
                "usage: noble verify [<ARTIFACT.npkg>] [--npkg <PATH>] ",
                "[--cache-dir <DIR> --cache-key <HEX>] [--nld1 <PATH> [--base <NDJSON>]] ",
                "[--evidence <JSON>] ",
                "[--allow-unreplayed-auth-only | --allow-compilation-verified-only] [--json]"
            ),
        ),
        ArtifactActionKind::Run => (
            "noble run",
            concat!(
                "usage: noble run [<ARTIFACT.npkg>] [--npkg <PATH>] ",
                "[--cache-dir <DIR> --cache-key <HEX>] [--nld1 <PATH> [--base <NDJSON>]] ",
                "[--evidence <JSON>] ",
                "[--allow-unreplayed-auth-only | --allow-compilation-verified-only] ",
                "[--unsafe-diagnostic-exec] [--json]"
            ),
        ),
    };

    let mut npkg_path: Option<PathBuf> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut cache_key_arg: Option<String> = None;
    let mut nld1_path: Option<PathBuf> = None;
    let mut base_ndjson_path: Option<PathBuf> = None;
    let mut target_decl: Option<String> = None;
    let mut evidence_path: Option<PathBuf> = None;
    let mut override_policy = DiagnosticOverride::StrictDefault;
    let mut exec_diag = ExecDiagnosticMode::NormalVerifiedOnly;
    let mut format = WorkflowOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!("{usage_line}");
                return Ok(ParsedArtifactActionArgs::HelpPrinted);
            }
            "--json" => {
                format = WorkflowOutputFormat::Json;
                i += 1;
            }
            "--allow-unreplayed-auth-only" => {
                override_policy = DiagnosticOverride::AllowUnreplayedAuthOnly;
                i += 1;
            }
            "--allow-compilation-verified-only" => {
                override_policy = DiagnosticOverride::AllowCompilationVerifiedOnly;
                i += 1;
            }
            "--unsafe-diagnostic-exec" if kind == ArtifactActionKind::Run => {
                exec_diag = ExecDiagnosticMode::UnsafeDiagnosticExec;
                i += 1;
            }
            "--npkg" => {
                npkg_path = Some(PathBuf::from(next_arg(args, &mut i, "--npkg")?));
            }
            "--cache-dir" => {
                cache_dir = Some(PathBuf::from(next_arg(args, &mut i, "--cache-dir")?));
            }
            "--cache-key" => {
                cache_key_arg = Some(next_arg(args, &mut i, "--cache-key")?);
            }
            "--nld1" => {
                nld1_path = Some(PathBuf::from(next_arg(args, &mut i, "--nld1")?));
            }
            "--base" => {
                base_ndjson_path = Some(PathBuf::from(next_arg(args, &mut i, "--base")?));
            }
            "--target-decl" => {
                target_decl = Some(next_arg(args, &mut i, "--target-decl")?);
            }
            "--evidence" => {
                evidence_path = Some(PathBuf::from(next_arg(args, &mut i, "--evidence")?));
            }
            other => {
                if let Some(v) = other.strip_prefix("--npkg=") {
                    npkg_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--cache-dir=") {
                    cache_dir = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--cache-key=") {
                    cache_key_arg = Some(v.to_string());
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--nld1=") {
                    nld1_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--base=") {
                    base_ndjson_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--evidence=") {
                    evidence_path = Some(PathBuf::from(v));
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(WorkflowError::usage(format!(
                        "unknown argument `{other}` for `{cmd_label}`"
                    )));
                } else {
                    if npkg_path.is_some() {
                        return Err(WorkflowError::usage(format!(
                            "unexpected extra positional argument for `{cmd_label}`"
                        )));
                    }
                    npkg_path = Some(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    Ok(ParsedArtifactActionArgs::Parsed(ArtifactActionCliArgs {
        npkg_path,
        cache_dir,
        cache_key_arg,
        nld1_path,
        base_ndjson_path,
        target_decl,
        evidence_path,
        override_policy,
        exec_diag,
        format,
    }))
}

/// Executes `noble verify` with fail-closed `spec_verified` default enforcement & cache tamper check.
pub fn cmd_workflow_verify(
    args: &[String],
    _explicit_bin_dir: Option<&Path>,
) -> Result<(), WorkflowError> {
    let started = Instant::now();
    let ParsedArtifactActionArgs::Parsed(ArtifactActionCliArgs {
        npkg_path,
        cache_dir,
        cache_key_arg,
        nld1_path,
        base_ndjson_path,
        target_decl,
        evidence_path,
        override_policy,
        exec_diag: _,
        format,
    }) = parse_artifact_action_args(args, ArtifactActionKind::Verify)?
    else {
        return Ok(());
    };

    if npkg_path.as_deref().is_some_and(has_unpkg_extension) {
        return Err(WorkflowError::fail(
            E_UNPKG_NOT_NPKG,
            "refusing to verify unverified .unpkg file as .npkg; use `noble inspect-unpkg --unpkg <PATH>` for structural integrity inspection",
        ));
    }

    let (npkg_bytes, cached_record, cached_nld1) = load_target_artifact(
        npkg_path.as_deref(),
        cache_dir.as_deref(),
        cache_key_arg.as_deref(),
    )?;

    if is_unpkg_magic(&npkg_bytes) {
        return Err(WorkflowError::fail(
            E_UNPKG_NOT_NPKG,
            "refusing to verify container with unverified .unpkg magic (`UNPK\\x01\\x00\\x00\\x00`) as .npkg; use `noble inspect-unpkg`",
        ));
    }

    let artifact_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let is_v3 = npkg_bytes.starts_with(&NPKG_MAGIC_V3_BYTES);
    let (
        npkg_format_str,
        symbol_count,
        header_spec_id_hex,
        embedded_depth,
        embedded_spec_id,
        exec_text_blake3,
    ) = if is_v3 {
        let v3 = verify_npkg_v3_structural_bytes(&npkg_bytes)
            .map_err(|e| WorkflowError::fail(e.code, e.message))?;
        let (emb_depth, emb_spec) = inspect_npkg_embedded_depth(v3.metadata_slice());
        let code_slice = if !v3.exec_text_slice().is_empty() {
            v3.exec_text_slice()
        } else if !v3.payload_slice().is_empty() {
            v3.payload_slice()
        } else {
            &npkg_bytes[..]
        };
        (
            "npkg/v3-spec-verified",
            v3.symbols().len(),
            encode_hex(v3.spec_id()),
            emb_depth,
            emb_spec,
            encode_hex(blake3::hash(code_slice).as_bytes()),
        )
    } else {
        let view = verify_npkg_structural_bytes(&npkg_bytes).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_INVALID_ARTIFACT,
                format!(".npkg structural verification failed: {e}"),
            )
        })?;
        let (emb_depth, emb_spec) = inspect_npkg_embedded_depth(view.metadata_slice());
        let code_slice = if !view.exec_text_slice().is_empty() {
            view.exec_text_slice()
        } else if !view.payload_slice().is_empty() {
            view.payload_slice()
        } else {
            &npkg_bytes[..]
        };
        (
            npkg_format_label(view.format()),
            view.symbols().len(),
            encode_hex(view.spec_id()),
            emb_depth,
            emb_spec,
            encode_hex(blake3::hash(code_slice).as_bytes()),
        )
    };

    let effective_nld1 = match nld1_path.as_deref() {
        Some(p) => Some(read_bounded_workflow_file(p, MAX_DELTA_WIRE_BYTES as u64)?),
        None => cached_nld1,
    };
    let explicit_nld1_summary = match effective_nld1.as_deref() {
        Some(bytes) => Some(verify_nld1_payload(
            bytes,
            base_ndjson_path.as_deref(),
            target_decl,
            &header_spec_id_hex,
            &exec_text_blake3,
        )?),
        None => None,
    };
    let nld1_summary = if is_v3 {
        if let Some(base_p) = base_ndjson_path.as_deref() {
            Some(replay_npkg_v3_embedded_proofs(&npkg_bytes, base_p)?)
        } else {
            explicit_nld1_summary
        }
    } else {
        explicit_nld1_summary
    };

    let (depth, proof_replayed, resolved_spec_id) = resolve_verification_posture(
        &header_spec_id_hex,
        embedded_depth,
        embedded_spec_id,
        evidence_path.as_deref(),
        cached_record.as_ref(),
        nld1_summary.as_ref(),
        &artifact_blake3,
    )?;

    let eval = evaluate_admission_gate(depth, proof_replayed, override_policy)?;
    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;

    match format {
        WorkflowOutputFormat::Json => {
            let out = json!({
                "ok": true,
                "command": "verify",
                "trust_role": "consumer_workflow_verifier_handoff",
                "receipt_minted": false,
                "artifact_blake3": artifact_blake3,
                "spec_id": resolved_spec_id,
                "npkg_format": npkg_format_str,
                "symbol_count": symbol_count,
                "verification_depth": eval.verification_depth.as_str(),
                "proof_replayed": eval.proof_replayed,
                "admitted": eval.admitted,
                "execution_admitted": eval.admitted,
                "diagnostic_override": eval.diagnostic_override.as_str(),
                "nld1_delta_blake3": nld1_summary.as_ref().map(|s| s.delta_blake3.as_str()),
                "nld1_base_closure_blake3": nld1_summary.as_ref().map(|s| s.base_closure_blake3.as_str()),
                "nld1_replayed_by_nostd_kernel": nld1_summary.as_ref().map(|s| s.replayed_by_nostd_kernel).unwrap_or(false),
                "nld1_checked_decls": nld1_summary.as_ref().map(|s| s.delta_checked_decls).unwrap_or(0),
                "nld1_axioms_used": nld1_summary.as_ref().map(|s| s.axioms_used.clone()).unwrap_or_default(),
                "cache_key": cached_record.as_ref().map(|r| r.cache_key.as_str()),
                "reason": eval.reason,
                "elapsed_ms": elapsed_ms,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out)
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
            );
        }
        WorkflowOutputFormat::Text => {
            println!("NOBLE VERIFY: artifact_blake3={artifact_blake3}");
            println!(
                "  verification_depth : {}",
                eval.verification_depth.as_str()
            );
            println!("  proof_replayed     : {}", eval.proof_replayed);
            println!("  admitted           : {}", eval.admitted);
            println!(
                "  diagnostic_override: {}",
                eval.diagnostic_override.as_str()
            );
            println!("  reason             : {}", eval.reason);
            println!("  elapsed_ms         : {elapsed_ms:.3}");
        }
    }
    Ok(())
}

/// Executes `noble pack` enforcing mandatory `.npkg` v3 embedded `NLD1` proofs for `.npkg`
/// outputs (and supporting explicit `.unpkg` output via `--out <file>.unpkg` without proofs).
pub fn cmd_workflow_pack(
    args: &[String],
    _explicit_bin_dir: Option<&Path>,
) -> Result<(), WorkflowError> {
    let started = Instant::now();
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut base_ndjson: Option<PathBuf> = None;
    let mut format = WorkflowOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: noble pack --in <ARTIFACT.npkg|.unpkg|.nsto> [--out <PATH.npkg|.unpkg>] [--nld1-dir <DIR>] [--base-ndjson <FILE>] [--strict-v3] [--json]"
                );
                return Ok(());
            }
            "--json" => {
                format = WorkflowOutputFormat::Json;
                i += 1;
            }
            "--strict-v3" => {
                // Strict v3 is unconditional for all .npkg outputs; kept for CLI compatibility.
                i += 1;
            }
            "--in" | "--npkg" | "--unpkg" | "--nsto" => {
                input_path = Some(PathBuf::from(next_arg(args, &mut i, "--in")?));
            }
            "--out" => {
                out_path = Some(PathBuf::from(next_arg(args, &mut i, "--out")?));
            }
            "--nld1-dir" => {
                nld1_dir = Some(PathBuf::from(next_arg(args, &mut i, "--nld1-dir")?));
            }
            "--base-ndjson" => {
                base_ndjson = Some(PathBuf::from(next_arg(args, &mut i, "--base-ndjson")?));
            }
            other => {
                if let Some(v) = other
                    .strip_prefix("--in=")
                    .or_else(|| other.strip_prefix("--npkg="))
                    .or_else(|| other.strip_prefix("--unpkg="))
                    .or_else(|| other.strip_prefix("--nsto="))
                {
                    input_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--out=") {
                    out_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--nld1-dir=") {
                    nld1_dir = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other.strip_prefix("--base-ndjson=") {
                    base_ndjson = Some(PathBuf::from(v));
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(WorkflowError::usage(format!(
                        "unknown argument `{other}` for `noble pack`"
                    )));
                } else {
                    if input_path.is_some() {
                        return Err(WorkflowError::usage(
                            "unexpected extra positional argument for `noble pack`",
                        ));
                    }
                    input_path = Some(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    let src_path = input_path.ok_or_else(|| {
        WorkflowError::usage(
            "usage: noble pack --in <ARTIFACT.npkg|.unpkg|.nsto> [--out <PATH.npkg|.unpkg>] [--nld1-dir <DIR>] [--base-ndjson <FILE>] [--strict-v3] [--json]",
        )
    })?;
    let mut bytes = read_bounded_workflow_file(&src_path, NPKG_MAX_FILE_BYTES)?;
    let output_is_unpkg = out_path.as_deref().is_some_and(has_unpkg_extension);

    let (container_kind, entry_count, proof_present, evidence_depth) = if output_is_unpkg {
        if nld1_dir.is_some() {
            return Err(WorkflowError::fail(
                E_UNPKG_NOT_NPKG,
                "cannot embed --nld1-dir proofs into an unverified .unpkg output; pass `--out <file>.npkg` for proved .npkg v3",
            ));
        }
        let (unpkg_bytes, view) = rewrap_as_unpkg_bytes(&bytes)?;
        let count = view.symbols().len();
        bytes = unpkg_bytes;
        (
            "unpkg/v1-unverified",
            count,
            false,
            Some(UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE),
        )
    } else if bytes.starts_with(b"NSTO") {
        let _ = enforce_single_executable_container_magic(&bytes).map_err(|e| {
            WorkflowError::fail(
                E_SECONDARY_CONTAINER_FORBIDDEN,
                format!("retired .nsto container is forbidden; use .npkg v3 only: {e}"),
            )
        })?;
        return Err(WorkflowError::fail(
            E_SECONDARY_CONTAINER_FORBIDDEN,
            "retired .nsto container is forbidden; use .npkg v3 only",
        ));
    } else if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
        let v3 = verify_npkg_v3_structural_bytes(&bytes)
            .map_err(|e| WorkflowError::fail(e.code, e.message))?;
        if let Some(ref base_path) = base_ndjson {
            let _ = replay_npkg_v3_embedded_proofs(&bytes, base_path)?;
        }
        ("npkg/v3-spec-verified", v3.symbols().len(), true, None)
    } else if let Some(ref proof_dir) = nld1_dir {
        // Upgrade a structural `.unpkg` or legacy `.npkg` into canonical `.npkg` v3 by embedding
        // 1-to-1 per-symbol NLD1 proofs!
        let (
            layout_mode,
            elf_kind,
            spec_id,
            contract_id,
            abi_id,
            metadata_slice,
            exec_text_slice,
            payload_slice,
            witness_slice,
            approval_slice,
            sym_records,
        ) = if is_unpkg_magic(&bytes) {
            let u = verify_unpkg_structural_bytes(&bytes)?;
            let layout = if u.is_fat_multi_isa() {
                NpkgFatLayoutMode::FatMultiIsa
            } else {
                NpkgFatLayoutMode::SingleIsa
            };
            let meta_s =
                checked_unpkg_slice(&bytes, u.metadata_off(), u.metadata_len(), "metadata")?;
            let exec_s =
                checked_unpkg_slice(&bytes, u.exec_text_off(), u.exec_text_len(), "exec_text")?;
            let pay_s = checked_unpkg_slice(&bytes, u.payload_off(), u.payload_len(), "payload")?;
            let wit_s = checked_unpkg_slice(&bytes, u.witness_off(), u.witness_len(), "witness")?;
            let app_s =
                checked_unpkg_slice(&bytes, u.approval_off(), u.approval_len(), "approval")?;
            let syms: Vec<(String, u32, u32, u32, String)> = u
                .symbols()
                .iter()
                .map(|s| {
                    (
                        s.name.clone(),
                        s.exec_offset,
                        s.size_bytes,
                        s.stack_bound_bytes,
                        s.isa.clone(),
                    )
                })
                .collect();
            (
                layout,
                u.elf_kind(),
                *u.spec_id(),
                *u.contract_id(),
                *u.abi_id(),
                meta_s.to_vec(),
                exec_s.to_vec(),
                pay_s.to_vec(),
                wit_s.to_vec(),
                app_s.to_vec(),
                syms,
            )
        } else {
            let legacy = verify_npkg_structural_bytes(&bytes).map_err(|e| {
                WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!("invalid .npkg container: {e}"),
                )
            })?;
            let syms: Vec<(String, u32, u32, u32, String)> = legacy
                .symbols()
                .iter()
                .map(|s| {
                    (
                        s.name().to_string(),
                        s.exec_offset(),
                        s.size_bytes(),
                        s.stack_bound_bytes(),
                        s.isa().to_string(),
                    )
                })
                .collect();
            (
                legacy.format().layout_mode(),
                legacy.elf_kind(),
                *legacy.spec_id(),
                *legacy.contract_id(),
                *legacy.abi_id(),
                legacy.metadata_slice().to_vec(),
                legacy.exec_text_slice().to_vec(),
                legacy.payload_slice().to_vec(),
                legacy.witness_slice().to_vec(),
                legacy.approval_slice().to_vec(),
                syms,
            )
        };
        if sym_records.is_empty() {
            return Err(WorkflowError::fail(
                E_NPKG_PROOF_REQUIRED,
                "cannot emit .npkg v3 with zero exported symbols",
            ));
        }
        let mut loaded_nld1s: Vec<(String, Vec<u8>)> = Vec::with_capacity(sym_records.len());
        for (name, _, _, _, isa) in &sym_records {
            let isa_p = proof_dir.join(isa).join(format!("{name}.nld1"));
            let flat_p = proof_dir.join(format!("{name}.nld1"));
            let delta_path = if isa_p.is_file() {
                isa_p
            } else if flat_p.is_file() {
                flat_p
            } else {
                return Err(WorkflowError::fail(
                    E_NPKG_PROOF_REQUIRED,
                    format!(
                        "{}: missing per-symbol .nld1 proof for `{name}@{isa}` in `{}` (provide --nld1-dir for .npkg or use `noble pack-unpkg` / `--out <file>.unpkg`)",
                        noble_verify_core::npkg_v3_core::E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                        proof_dir.display()
                    ),
                ));
            };
            let nld1_bytes = read_bounded_workflow_file(&delta_path, MAX_DELTA_WIRE_BYTES as u64)?;
            let decoded = decode_binary_delta_export(&nld1_bytes).map_err(|e| {
                WorkflowError::fail(
                    noble_verify_core::npkg_v3_core::E_NPKG_V3_PROOF_TAMPERED,
                    format!("invalid NLD1 delta for `{name}`: {e}"),
                )
            })?;
            let root = decoded
                .decls()
                .last()
                .map(|d| decoded.display_name(d.name))
                .ok_or_else(|| {
                    WorkflowError::fail(
                        E_NPKG_PROOF_REQUIRED,
                        format!(
                            "{}: NLD1 delta for `{name}` contains zero declarations",
                            noble_verify_core::npkg_v3_core::E_NPKG_V3_MISSING_EMBEDDED_NLD1
                        ),
                    )
                })?;
            loaded_nld1s.push((root, nld1_bytes));
        }
        let build_syms: Vec<noble_verify_ext::NpkgV3BuildSymbol<'_>> = sym_records
            .iter()
            .enumerate()
            .map(
                |(idx, (name, exec_offset, size_bytes, stack_bound_bytes, isa))| {
                    let profile = NpkgCoreIsaProfile::parse_strict(isa)
                        .unwrap_or(NpkgCoreIsaProfile::X86_64Baseline);
                    noble_verify_ext::NpkgV3BuildSymbol {
                        name: name.as_str(),
                        exec_offset: *exec_offset,
                        size_bytes: *size_bytes,
                        stack_bound_bytes: *stack_bound_bytes,
                        isa_profile: profile,
                        spec_id,
                        target_root: loaded_nld1s[idx].0.as_str(),
                        nld1_bytes: loaded_nld1s[idx].1.as_slice(),
                    }
                },
            )
            .collect();
        let v3_bytes =
            noble_verify_ext::build_npkg_v3_bytes(&noble_verify_ext::NpkgV3BuildInputs {
                layout: layout_mode,
                elf_kind,
                spec_id,
                contract_id,
                abi_id,
                metadata_bytes: &metadata_slice,
                exec_text_bytes: &exec_text_slice,
                payload_bytes: &payload_slice,
                witness_bytes: &witness_slice,
                approval_bytes: &approval_slice,
                symbols: &build_syms,
            })
            .map_err(|e| WorkflowError::fail(e.code, e.message))?;
        let sym_n = sym_records.len();
        bytes = v3_bytes;
        if let Some(ref base_path) = base_ndjson {
            let _ = replay_npkg_v3_embedded_proofs(&bytes, base_path)?;
        }
        ("npkg/v3-spec-verified", sym_n, true, None)
    } else {
        // Unconditional `.npkg` proof mandate: NEVER emit or stage an unproved `.npkg`!
        return Err(WorkflowError::fail(
            E_NPKG_PROOF_REQUIRED,
            "packing an .npkg container ALWAYS requires embedded per-symbol NLD1 proofs (.npkg v3); provide `--nld1-dir <DIR>` for .npkg OR use `noble pack-unpkg --in <ARTIFACT> --out <file>.unpkg` (or `--out <file>.unpkg`) for unverified containers",
        ));
    };
    let artifact_blake3 = encode_hex(blake3::hash(&bytes).as_bytes());

    if let Some(ref dest) = out_path {
        if let Some(parent) = dest.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    WorkflowError::fail(
                        E_NCLI_IO,
                        format!("failed creating output parent dir: {e}"),
                    )
                })?;
            }
        }
        fs::write(dest, &bytes).map_err(|e| {
            WorkflowError::fail(
                E_NCLI_IO,
                format!("failed writing `{}`: {e}", dest.display()),
            )
        })?;
    }

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    match format {
        WorkflowOutputFormat::Json => {
            let out = json!({
                "ok": true,
                "command": "pack",
                "trust_role": "untrusted_cli_packager",
                "receipt_minted": false,
                "admitted": false,
                "proof_present": proof_present,
                "evidence_depth": evidence_depth,
                "container_kind": container_kind,
                "entry_count": entry_count,
                "byte_len": bytes.len(),
                "artifact_blake3": artifact_blake3,
                "source_path": src_path.display().to_string(),
                "output_path": out_path.as_ref().map(|p| p.display().to_string()),
                "elapsed_ms": elapsed_ms,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out)
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
            );
        }
        WorkflowOutputFormat::Text => {
            println!("NOBLE PACK OK: {} ({container_kind})", src_path.display());
            println!("  artifact_blake3 : {artifact_blake3}");
            println!("  proof_present   : {proof_present}");
            println!("  entries         : {entry_count}");
            println!("  bytes           : {}", bytes.len());
            if let Some(ref dest) = out_path {
                println!("  output          : {}", dest.display());
            }
        }
    }
    Ok(())
}

/// Executes `noble pack-unpkg` writing canonical unverified `UNPK\x01\x00\x00\x00` `.unpkg` containers.
pub fn cmd_workflow_pack_unpkg(
    args: &[String],
    _explicit_bin_dir: Option<&Path>,
) -> Result<(), WorkflowError> {
    let started = Instant::now();
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut format = WorkflowOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: noble pack-unpkg --in <ARTIFACT.unpkg|.npkg> --out <OUT.unpkg> [--json]"
                );
                return Ok(());
            }
            "--json" => {
                format = WorkflowOutputFormat::Json;
                i += 1;
            }
            "--in" | "--unpkg" | "--npkg" => {
                input_path = Some(PathBuf::from(next_arg(args, &mut i, "--in")?));
            }
            "--out" | "--output" => {
                out_path = Some(PathBuf::from(next_arg(args, &mut i, "--out")?));
            }
            other => {
                if let Some(v) = other
                    .strip_prefix("--in=")
                    .or_else(|| other.strip_prefix("--unpkg="))
                    .or_else(|| other.strip_prefix("--npkg="))
                {
                    input_path = Some(PathBuf::from(v));
                    i += 1;
                } else if let Some(v) = other
                    .strip_prefix("--out=")
                    .or_else(|| other.strip_prefix("--output="))
                {
                    out_path = Some(PathBuf::from(v));
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(WorkflowError::usage(format!(
                        "unknown argument `{other}` for `noble pack-unpkg`"
                    )));
                } else {
                    if input_path.is_some() {
                        return Err(WorkflowError::usage(
                            "unexpected extra positional argument for `noble pack-unpkg`",
                        ));
                    }
                    input_path = Some(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    let src_path = input_path.ok_or_else(|| {
        WorkflowError::usage(
            "usage: noble pack-unpkg --in <ARTIFACT.unpkg|.npkg> --out <OUT.unpkg> [--json]",
        )
    })?;
    let dest = out_path.ok_or_else(|| {
        WorkflowError::usage(
            "usage: noble pack-unpkg --in <ARTIFACT.unpkg|.npkg> --out <OUT.unpkg> [--json]",
        )
    })?;
    if has_npkg_extension(&dest) {
        return Err(WorkflowError::fail(
            E_NPKG_PROOF_REQUIRED,
            format!(
                "refusing to write unverified .unpkg container to `.npkg` path `{}`; pass `--out <file>.unpkg` or use `noble pack --nld1-dir <DIR>` for proved .npkg v3",
                dest.display()
            ),
        ));
    }
    if !has_unpkg_extension(&dest) {
        return Err(WorkflowError::usage(format!(
            "`noble pack-unpkg` requires an `.unpkg` output path, got `{}`",
            dest.display()
        )));
    }

    let raw_bytes = read_bounded_workflow_file(&src_path, NPKG_MAX_FILE_BYTES)?;
    let (unpkg_bytes, view) = rewrap_as_unpkg_bytes(&raw_bytes)?;
    let artifact_blake3 = encode_hex(blake3::hash(&unpkg_bytes).as_bytes());

    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                WorkflowError::fail(E_NCLI_IO, format!("failed creating output parent dir: {e}"))
            })?;
        }
    }
    fs::write(&dest, &unpkg_bytes).map_err(|e| {
        WorkflowError::fail(
            E_NCLI_IO,
            format!("failed writing `{}`: {e}", dest.display()),
        )
    })?;

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    match format {
        WorkflowOutputFormat::Json => {
            let out = json!({
                "ok": true,
                "command": "pack-unpkg",
                "kind": "unpkg_unverified",
                "trust_role": "untrusted_cli_packager",
                "receipt_minted": false,
                "admitted": false,
                "proof_present": false,
                "evidence_depth": UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
                "container_kind": "unpkg/v1-unverified",
                "entry_count": view.symbols().len(),
                "byte_len": unpkg_bytes.len(),
                "artifact_blake3": artifact_blake3,
                "source_path": src_path.display().to_string(),
                "output_path": dest.display().to_string(),
                "elapsed_ms": elapsed_ms,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out)
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
            );
        }
        WorkflowOutputFormat::Text => {
            println!(
                "NOBLE PACK-UNPKG OK: {} (unpkg/v1-unverified)",
                src_path.display()
            );
            println!("  admitted        : false");
            println!("  proof_present   : false");
            println!("  evidence_depth  : {UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE}");
            println!("  artifact_blake3 : {artifact_blake3}");
            println!("  entries         : {}", view.symbols().len());
            println!("  bytes           : {}", unpkg_bytes.len());
            println!("  output          : {}", dest.display());
        }
    }
    Ok(())
}

/// Executes `noble run` enforcing fail-closed `spec_verified` admission BEFORE any W^X RX mapping.
pub fn cmd_workflow_run(
    args: &[String],
    _explicit_bin_dir: Option<&Path>,
) -> Result<(), WorkflowError> {
    let started = Instant::now();
    let ParsedArtifactActionArgs::Parsed(ArtifactActionCliArgs {
        npkg_path,
        cache_dir,
        cache_key_arg,
        nld1_path,
        base_ndjson_path,
        target_decl,
        evidence_path,
        override_policy,
        exec_diag,
        format,
    }) = parse_artifact_action_args(args, ArtifactActionKind::Run)?
    else {
        return Ok(());
    };

    // ALWAYS refuse `.unpkg` paths BEFORE any diagnostic override or execution logic!
    if npkg_path.as_deref().is_some_and(has_unpkg_extension) {
        return Err(WorkflowError::fail(
            E_UNPKG_EXECUTION_FORBIDDEN,
            "refusing to execute unverified .unpkg file: .unpkg containers are NEVER executed by `noble run` (even with diagnostic flags)",
        ));
    }

    let (npkg_bytes, cached_record, cached_nld1) = load_target_artifact(
        npkg_path.as_deref(),
        cache_dir.as_deref(),
        cache_key_arg.as_deref(),
    )?;

    // ALWAYS refuse `.unpkg` wire magic (`UNPK\x01\x00\x00\x00`), even if renamed to `.npkg` or
    // combined with `--unsafe-diagnostic-exec` / `--allow-*`!
    if is_unpkg_magic(&npkg_bytes) {
        return Err(WorkflowError::fail(
            E_UNPKG_EXECUTION_FORBIDDEN,
            "refusing to execute container with unverified .unpkg magic (`UNPK\\x01\\x00\\x00\\x00`): .unpkg containers are NEVER executed by `noble run` (even if renamed to .npkg or with diagnostic flags)",
        ));
    }

    // ALWAYS refuse unproved legacy `.npkg` (non-v3 missing `NPTB` + embedded `NLD1` proof table)!
    if !npkg_bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
        return Err(WorkflowError::fail(
            E_NPKG_PROOF_REQUIRED,
            "refusing to execute unproved legacy .npkg container (missing v3 `NPTB` + embedded `NLD1` proof table); repackage as .npkg v3 via `noble pack --in <ARTIFACT> --nld1-dir <DIR> --out <OUT.npkg>`",
        ));
    }

    let artifact_blake3 = encode_hex(blake3::hash(&npkg_bytes).as_bytes());
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        WorkflowError::fail(
            e.code,
            format!(".npkg v3 structural verification failed: {e}"),
        )
    })?;
    let (embedded_depth, embedded_spec_id) = inspect_npkg_embedded_depth(view.metadata_slice());
    let header_spec_id_hex = encode_hex(view.spec_id());
    let exec_code_slice = if !view.exec_text_slice().is_empty() {
        view.exec_text_slice()
    } else if !view.payload_slice().is_empty() {
        view.payload_slice()
    } else {
        &npkg_bytes[..]
    };
    let exec_text_blake3 = encode_hex(blake3::hash(exec_code_slice).as_bytes());

    let effective_nld1 = match nld1_path.as_deref() {
        Some(p) => Some(read_bounded_workflow_file(p, MAX_DELTA_WIRE_BYTES as u64)?),
        None => cached_nld1,
    };
    let explicit_nld1_summary = match effective_nld1.as_deref() {
        Some(bytes) => Some(verify_nld1_payload(
            bytes,
            base_ndjson_path.as_deref(),
            target_decl,
            &header_spec_id_hex,
            &exec_text_blake3,
        )?),
        None => None,
    };
    let nld1_summary = if let Some(base_p) = base_ndjson_path.as_deref() {
        Some(replay_npkg_v3_embedded_proofs(&npkg_bytes, base_p)?)
    } else {
        explicit_nld1_summary
    };

    let (depth, proof_replayed, resolved_spec_id) = resolve_verification_posture(
        &header_spec_id_hex,
        embedded_depth,
        embedded_spec_id,
        evidence_path.as_deref(),
        cached_record.as_ref(),
        nld1_summary.as_ref(),
        &artifact_blake3,
    )?;

    // Gate BEFORE any executable memory allocation or mprotect(RX) sealing!
    let eval = evaluate_admission_gate(depth, proof_replayed, override_policy)?;
    if !eval.admitted {
        match exec_diag {
            ExecDiagnosticMode::NormalVerifiedOnly => {
                return Err(WorkflowError::fail(
                    E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
                    format!(
                        "execution refused fail-closed (`admitted=false`, depth=`{}`): pass `--unsafe-diagnostic-exec` for non-admitted diagnostic dry-run",
                        eval.verification_depth.as_str()
                    ),
                ));
            }
            ExecDiagnosticMode::UnsafeDiagnosticExec => {
                let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
                match format {
                    WorkflowOutputFormat::Json => {
                        let out = json!({
                            "ok": true,
                            "command": "run",
                            "admitted": false,
                            "execution_admitted": false,
                            "unsafe_diagnostic_exec": true,
                            "wx_rx_mapped": false,
                            "artifact_blake3": artifact_blake3,
                            "spec_id": resolved_spec_id,
                            "verification_depth": eval.verification_depth.as_str(),
                            "diagnostic_override": eval.diagnostic_override.as_str(),
                            "reason": "non-admitted diagnostic execution requested via --unsafe-diagnostic-exec",
                            "elapsed_ms": elapsed_ms,
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&out)
                                .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
                        );
                    }
                    WorkflowOutputFormat::Text => {
                        println!(
                            "NOBLE RUN DIAGNOSTIC (admitted=false, unsafe_diagnostic_exec=true)"
                        );
                        println!("  artifact_blake3    : {artifact_blake3}");
                        println!(
                            "  verification_depth : {}",
                            eval.verification_depth.as_str()
                        );
                    }
                }
                return Ok(());
            }
        }
    }

    // RX sealing is strictly restricted to the single `SealPermit` funnel in
    // `noble_verify_core::npkg_v3_core::stage_and_seal_exec_port_with_permit` (minted solely by
    // consumer code-bound `.npkg` v3 admission). `noble run` never holds a `SealPermit`.
    let _ = (started, format, artifact_blake3, resolved_spec_id, eval);
    Err(WorkflowError::fail(
        E_NCLI_UNVERIFIED_EXEC_FORBIDDEN,
        "RX sealing requires a code-bound NpkgV3Admitted SealPermit; execute via `noble-execd` with an `NpkgV3AdmissionPolicy`",
    ))
}

/// Executes `noble inspect` (read-only 4-layer inspection of `.nssa`, `.npkg`, dossier, or `.noble-cache/`).
pub fn cmd_workflow_inspect(args: &[String]) -> Result<(), WorkflowError> {
    let mut target: Option<PathBuf> = None;
    let mut format = WorkflowOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: noble inspect <PATH(.nssa | .npkg | .unpkg | .nsto | dossier.json | .noble-cache)> [--json]"
                );
                return Ok(());
            }
            "--json" => {
                format = WorkflowOutputFormat::Json;
                i += 1;
            }
            flag @ ("--npkg" | "--unpkg" | "--nssa" | "--cache-dir" | "--dossier") => {
                target = Some(PathBuf::from(next_arg(args, &mut i, flag)?));
            }
            other => {
                if other.starts_with('-') {
                    return Err(WorkflowError::usage(format!(
                        "unknown argument `{other}` for `noble inspect`"
                    )));
                }
                if target.is_some() {
                    return Err(WorkflowError::usage(
                        "unexpected extra positional argument for `noble inspect`",
                    ));
                }
                target = Some(PathBuf::from(other));
                i += 1;
            }
        }
    }

    let path = target.ok_or_else(|| {
        WorkflowError::usage(
            "usage: noble inspect <PATH(.nssa | .npkg | .nsto | dossier.json | .noble-cache)> [--json]",
        )
    })?;

    let payload = if path.is_dir() {
        let cache = NobleCacheStore::new(&path);
        let keys = cache.list_entries()?;
        let mut verified_rows = Vec::new();
        for key in &keys {
            let hit = cache.lookup_verified(key)?.ok_or_else(|| {
                WorkflowError::fail(E_NCLI_CACHE_TAMPERED, "listed cache entry missing")
            })?;
            verified_rows.push(hit.record.to_json_value());
        }
        json!({
            "ok": true,
            "command": "inspect",
            "kind": "noble_cache_dir",
            "admitted": false,
            "execution_admitted": false,
            "path": path.display().to_string(),
            "entry_count": verified_rows.len(),
            "entries": verified_rows,
        })
    } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
        let bytes = read_bounded_workflow_file(&path, MAX_NSSA_FILE_BYTES)?;
        let src = String::from_utf8(bytes)
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_NSSA, e.to_string()))?;
        let parsed = parse_nssa_for_view(&src)
            .map_err(|e| WorkflowError::fail(E_NCLI_INVALID_NSSA, e.message))?;
        let id = derive_four_layer_identity(
            &parsed,
            None,
            "x86_64-baseline",
            4096,
            src.as_bytes(),
            None,
        )?;
        json!({
            "ok": true,
            "command": "inspect",
            "kind": "nssa_kernel",
            "admitted": false,
            "execution_admitted": false,
            "path": path.display().to_string(),
            "fn_name": parsed.fn_name,
            "ssa_blake3": parsed.ssa_blake3,
            "source_blake3": parsed.source_blake3,
            "spec_id": id.spec_id,
            "contract_id": id.contract_id,
            "abi_id": id.abi_id,
            "has_linear_world": parsed.has_linear_world,
            "pre_count": parsed.pre_directives.len(),
            "post_count": parsed.post_annotations.len(),
            "loop_invariants_total": parsed.loop_invariants_total,
        })
    } else if path.extension().and_then(|s| s.to_str()) == Some("json") {
        let spec_id = extract_dossier_spec_id(&path)?;
        let bytes = read_bounded_workflow_file(&path, MAX_JSON_FILE_BYTES)?;
        let file_blake3 = encode_hex(blake3::hash(&bytes).as_bytes());
        json!({
            "ok": true,
            "command": "inspect",
            "kind": "spec_dossier",
            "admitted": false,
            "execution_admitted": false,
            "path": path.display().to_string(),
            "spec_id": spec_id,
            "dossier_blake3": file_blake3,
        })
    } else {
        let bytes = read_bounded_workflow_file(&path, NPKG_MAX_FILE_BYTES)?;
        let artifact_blake3 = encode_hex(blake3::hash(&bytes).as_bytes());
        if bytes.starts_with(b"NSTO") {
            let _ = enforce_single_executable_container_magic(&bytes).map_err(|e| {
                WorkflowError::fail(
                    E_SECONDARY_CONTAINER_FORBIDDEN,
                    format!("retired .nsto container is forbidden; use .npkg v3 only: {e}"),
                )
            })?;
            return Err(WorkflowError::fail(
                E_SECONDARY_CONTAINER_FORBIDDEN,
                "retired .nsto container is forbidden; use .npkg v3 only",
            ));
        } else if is_unpkg_magic(&bytes) || has_unpkg_extension(&path) {
            let view = verify_unpkg_structural_bytes(&bytes)?;
            let elf_kind = match view.elf_kind() {
                NpkgElfKind::Exec => "et_exec",
                NpkgElfKind::Dyn => "et_dyn",
            };
            json!({
                "ok": true,
                "command": "inspect",
                "kind": "unpkg_unverified",
                "magic": "UNPK\\x01\\x00\\x00\\x00",
                "version": view.version(),
                "proof_present": false,
                "admitted": false,
                "execution_admitted": false,
                "evidence_depth": UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
                "path": path.display().to_string(),
                "elf_kind": elf_kind,
                "is_fat_multi_isa": view.is_fat_multi_isa(),
                "artifact_blake3": artifact_blake3,
                "header_spec_id": encode_hex(view.spec_id()),
                "header_contract_id": encode_hex(view.contract_id()),
                "header_abi_id": encode_hex(view.abi_id()),
                "symbol_count": view.symbols().len(),
                "payload_bytes": view.payload_len(),
            })
        } else if bytes.starts_with(&NPKG_MAGIC_V3_BYTES) {
            let view = verify_npkg_v3_structural_bytes(&bytes)
                .map_err(|e| WorkflowError::fail(e.code, format!("invalid .npkg v3: {e}")))?;
            let (depth, spec_id) = inspect_npkg_embedded_depth(view.metadata_slice());
            let elf_kind = match view.elf_kind() {
                NpkgElfKind::Exec => "et_exec",
                NpkgElfKind::Dyn => "et_dyn",
            };
            json!({
                "ok": true,
                "command": "inspect",
                "kind": "npkg_container",
                "admitted": false,
                "execution_admitted": false,
                "proof_present": true,
                "proof_entry_count": view.proof_entries().len(),
                "path": path.display().to_string(),
                "npkg_format": "npkg/v3-spec-verified",
                "elf_kind": elf_kind,
                "artifact_blake3": artifact_blake3,
                "header_spec_id": encode_hex(view.spec_id()),
                "header_contract_id": encode_hex(view.contract_id()),
                "header_abi_id": encode_hex(view.abi_id()),
                "metadata_spec_id": spec_id,
                "verification_depth": depth.as_str(),
                "symbol_count": view.symbols().len(),
                "payload_bytes": view.payload_slice().len(),
            })
        } else {
            let view = verify_npkg_structural_bytes(&bytes).map_err(|e| {
                WorkflowError::fail(E_NCLI_INVALID_ARTIFACT, format!("invalid .npkg: {e}"))
            })?;
            let (depth, spec_id) = inspect_npkg_embedded_depth(view.metadata_slice());
            let elf_kind = match view.elf_kind() {
                NpkgElfKind::Exec => "et_exec",
                NpkgElfKind::Dyn => "et_dyn",
            };
            json!({
                "ok": true,
                "command": "inspect",
                "kind": "npkg_container",
                "admitted": false,
                "execution_admitted": false,
                "proof_present": false,
                "path": path.display().to_string(),
                "npkg_format": npkg_format_label(view.format()),
                "elf_kind": elf_kind,
                "artifact_blake3": artifact_blake3,
                "header_spec_id": encode_hex(view.spec_id()),
                "header_contract_id": encode_hex(view.contract_id()),
                "header_abi_id": encode_hex(view.abi_id()),
                "metadata_spec_id": spec_id,
                "verification_depth": depth.as_str(),
                "symbol_count": view.symbols().len(),
                "payload_bytes": view.payload_slice().len(),
            })
        }
    };

    match format {
        WorkflowOutputFormat::Json => {
            println!(
                "{}",
                serde_json::to_string_pretty(&payload)
                    .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?
            );
        }
        WorkflowOutputFormat::Text => {
            println!(
                "NOBLE INSPECT ({}): {}",
                payload["kind"].as_str().unwrap_or("unknown"),
                path.display()
            );
            println!("  admitted : false (read-only inspection ONLY)");
            if let Some(obj) = payload.as_object() {
                for (k, v) in obj {
                    if !matches!(
                        k.as_str(),
                        "ok" | "command" | "kind" | "admitted" | "execution_admitted" | "entries"
                    ) {
                        println!("  {k:<22}: {v}");
                    }
                }
            }
        }
    }
    Ok(())
}

/// Unified CLI dispatch helper for `noble-tools workflow <build|verify|pack|run|inspect|view> ...`.
pub fn run_cli(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err(
            "usage: noble-tools workflow <build|verify|pack|run|inspect|view> [args...]"
                .to_string(),
        );
    };
    let rest = &args[1..];
    match sub {
        "build" => cmd_workflow_build(rest, None).map_err(|e| e.to_string()),
        "verify" => cmd_workflow_verify(rest, None).map_err(|e| e.to_string()),
        "pack" => cmd_workflow_pack(rest, None).map_err(|e| e.to_string()),
        "pack-unpkg" => cmd_workflow_pack_unpkg(rest, None).map_err(|e| e.to_string()),
        "run" => cmd_workflow_run(rest, None).map_err(|e| e.to_string()),
        "inspect" => cmd_workflow_inspect(rest).map_err(|e| e.to_string()),
        "view" => run_view_cli(rest).map_err(|e| e.to_string()),
        other => Err(format!("unknown workflow subcommand `{other}`")),
    }
}

fn load_target_artifact(
    npkg_path: Option<&Path>,
    cache_dir: Option<&Path>,
    cache_key_arg: Option<&str>,
) -> Result<(Vec<u8>, Option<CacheEntryRecord>, Option<Vec<u8>>), WorkflowError> {
    if let (Some(cdir), Some(ckey_raw)) = (cache_dir, cache_key_arg) {
        let store = NobleCacheStore::new(cdir);
        let key = CacheKey::parse(ckey_raw)?;
        let hit = store.lookup_verified(&key)?.ok_or_else(|| {
            WorkflowError::fail(
                E_NCLI_CACHE_TAMPERED,
                format!("cache entry `{ckey_raw}` not found in `{}`", cdir.display()),
            )
        })?;
        let bytes = match npkg_path {
            Some(p) => {
                let b = read_bounded_workflow_file(p, NPKG_MAX_FILE_BYTES)?;
                let hex = encode_hex(blake3::hash(&b).as_bytes());
                if hex != hit.record.identity.artifact_blake3 {
                    return Err(WorkflowError::fail(
                        E_NCLI_CACHE_TAMPERED,
                        format!(
                            "disk artifact `{}` digest `{hex}` disagrees with cached artifact_blake3 `{}`",
                            p.display(),
                            hit.record.identity.artifact_blake3
                        ),
                    ));
                }
                b
            }
            None => hit.npkg_bytes.ok_or_else(|| {
                WorkflowError::fail(
                    E_NCLI_CACHE_TAMPERED,
                    "cached entry has no artifact.npkg bytes",
                )
            })?,
        };
        return Ok((bytes, Some(hit.record), hit.nld1_bytes));
    }

    let path = npkg_path.ok_or_else(|| {
        WorkflowError::usage(
            "expected `<ARTIFACT.npkg>` (or `--cache-dir <DIR> --cache-key <HEX>`)",
        )
    })?;
    let bytes = read_bounded_workflow_file(path, NPKG_MAX_FILE_BYTES)?;
    Ok((bytes, None, None))
}

fn resolve_verification_posture(
    header_spec_id: &str,
    embedded_depth: VerificationDepth,
    embedded_spec_id: Option<String>,
    evidence_path: Option<&Path>,
    cached_record: Option<&CacheEntryRecord>,
    nld1_summary: Option<&Nld1ReplaySummary>,
    artifact_blake3: &str,
) -> Result<(VerificationDepth, bool, Option<String>), WorkflowError> {
    // SECURITY INVARIANT (`P0-2`):
    // - Untrusted `--evidence` JSON files, cached JSON booleans, and unauthenticated `.npkg`
    //   metadata MUST NEVER escalate `verification_depth` to `SpecVerified` or set
    //   `proof_replayed = true`!
    // - ONLY live `NoStdLeanKernel` replay that is BOTH statement-bound AND code-bound (theorem
    //   about the exact bytes, every constant it mentions pinned by the consumer) may establish
    //   `(VerificationDepth::SpecVerified, true)`. The name-only `NobleSpecVerified <spec_id>
    //   <exec_text_blake3>` statement alone does not: the package defines those constants
    //   (audit C1) and the theorem never mentions the bytes (audit C2).
    let mut depth = clamp_unauthenticated_depth(embedded_depth);
    let mut spec_id = embedded_spec_id.or_else(|| Some(header_spec_id.to_string()));

    if let Some(rec) = cached_record {
        let clamped_rec_depth = clamp_unauthenticated_depth(rec.verification_depth);
        if clamped_rec_depth != VerificationDepth::Unverified {
            depth = clamped_rec_depth;
        }
        if spec_id.is_none() {
            spec_id = Some(rec.identity.spec_id.clone());
        }
    }

    if let Some(ep) = evidence_path {
        let ev = parse_external_evidence_file(ep)?;
        if let Some(ref ev_art) = ev.artifact_blake3 {
            if ev_art != artifact_blake3 {
                return Err(WorkflowError::fail(
                    E_NCLI_INVALID_ARTIFACT,
                    format!(
                        "evidence artifact_blake3 `{ev_art}` disagrees with target artifact `{artifact_blake3}`"
                    ),
                ));
            }
        }
        // Diagnostic metadata only — never escalates to SpecVerified or proof_replayed=true!
        if ev.diagnostic_depth != VerificationDepth::Unverified {
            depth = ev.diagnostic_depth;
        }
    }

    if let Some(nld1) = nld1_summary {
        if nld1.replayed_by_nostd_kernel && nld1.statement_bound && nld1.code_bound {
            return Ok((
                VerificationDepth::SpecVerified,
                true,
                Some(header_spec_id.to_string()),
            ));
        }
    }

    Ok((clamp_unauthenticated_depth(depth), false, spec_id))
}

fn npkg_format_label(fmt: NpkgContainerFormat) -> &'static str {
    match fmt {
        NpkgContainerFormat::SingleIsaV1 => "npkg/v1",
        NpkgContainerFormat::FatMultiIsaV1 => "npkg/v1-fat",
        NpkgContainerFormat::FatMultiIsaV2 => "npkg/v2",
    }
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, WorkflowError> {
    let val = args
        .get(*idx + 1)
        .ok_or_else(|| WorkflowError::usage(format!("{flag} requires an argument")))?;
    *idx += 2;
    Ok(val.clone())
}

fn require_json_str<'a>(
    obj: &'a serde_json::Map<String, Value>,
    key: &str,
    err_code: &'static str,
) -> Result<&'a str, WorkflowError> {
    obj.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| WorkflowError::fail(err_code, format!("missing string field `{key}`")))
}

fn optional_json_hex64(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    err_code: &'static str,
) -> Result<Option<String>, WorkflowError> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => {
            validate_blake3_hex64(s, key).map_err(|e| WorkflowError::fail(err_code, e.message))?;
            Ok(Some(s.clone()))
        }
        Some(_) => Err(WorkflowError::fail(
            err_code,
            format!("field `{key}` must be a 64-hex string or null"),
        )),
    }
}

fn resolve_no_symlink_path(path: &Path) -> Result<PathBuf, WorkflowError> {
    let resolved =
        resolve_out_dir_path(path).map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
    reject_symlink_in_path(&resolved, false)
        .map_err(|e| WorkflowError::fail(E_NCLI_IO, e.to_string()))?;
    Ok(resolved)
}

fn map_fs_read_err(path: &Path, cap: usize, err: ReadRegularFileError) -> WorkflowError {
    match err {
        ReadRegularFileError::SymlinkAttack(msg) => WorkflowError::fail(E_NCLI_IO, msg),
        ReadRegularFileError::Other => WorkflowError::fail(
            E_NCLI_IO,
            format!(
                "failed to read regular file `{}` within {cap} bytes",
                path.display()
            ),
        ),
    }
}

/// Bounded regular-file reader delegating to `noble_store_core::fs_slot`
/// (rejects ancestor & leaf symlinks, FIFOs via `O_NONBLOCK`, non-regular files, and oversize reads).
fn read_bounded_workflow_file(path: &Path, max_bytes: u64) -> Result<Vec<u8>, WorkflowError> {
    let cap = usize::try_from(max_bytes).map_err(|_| {
        WorkflowError::fail(E_NCLI_IO, format!("byte cap {max_bytes} exceeds usize"))
    })?;
    let resolved = resolve_no_symlink_path(path)?;
    read_regular_file_nofollow(&resolved, cap).map_err(|err| map_fs_read_err(path, cap, err))
}
