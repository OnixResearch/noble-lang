//! Legacy pre-StoreWorld memory/loop/SIMD ELF BTV prover & verifier (`prove-mem-btv`,
//! `verify-mem-pcc`, `verify-nanoda-export`), `.note.noble.proof` ELF note embedding/parsing,
//! and independent `nanoda_bin` / `leanchecker-paranoid` runner.
//!
//! Re-exports all core `noble_pcc::pcc_mem` types, statement builders, and pinned anchors.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
#[cfg(test)]
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use noble_pcc::pcc_elf::{apply_scrubbed_lean_env, apply_scrubbed_lean_env_with_paths, create_exclusive_private_sandbox_dir, create_unique_private_sandbox_root, extract_elf_symbol_text, hash_pcc_ssa_source, normalize_hash_64_hex, resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain, validate_carrier_fn_name, validate_carrier_ssa_ident, LeanTrustOptions, PccElfError, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR, ELF64_EHDR_SIZE, ELF64_SHDR_MIN_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, MAX_PCC_NOTE_BYTES, MAX_PCC_SSA_BYTES, MAX_PCC_TEXT_BYTES, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256, SHN_LORESERVE, SHN_XINDEX, SHT_NOTE};
use crate::pcc_elf_btv::{
    generate_audit_nonce_hex, validate_carrier_hex_bytes,
};
use crate::pcc_elf_btv::{
    build_mem_tcb_disclosure, compute_proof_cache_key, TcbDisclosure, PCC_AUDIT_NONCE_PREFIX, PCC_NOTE_OWNER, PCC_NOTE_SECTION, PCC_NOTE_TYPE_PROOF,
};
use crate::pcc_report::{
    PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3, REQUIRED_NANODA_STACK_BYTES,
};
use noble_pcc::refinement_store::ProofScope;
use crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN;

use crate::pcc_elf_btv::{
    ensure_authenticated_oleans, EnsureOleansRequest, VerifyElfPccFailure,
};

pub use crate::pcc_mem_core::*;

/// Strictly data-only ELF `.note.noble.proof` JSON payload
/// (`noble-pcc-mem-btv/v2` bounded or `noble-pcc-mem-btv/v3` scoped/unbounded).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NoblePccMemProofNote {
    pub schema: String,
    pub fn_name: String,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_source: String,
    pub ssa_blake3: String,
    pub bounded_lengths: Vec<u64>,
    pub max_unroll: usize,
    pub fuel: usize,
    pub writable_buf_params: Vec<String>,
    pub lean_version: String,
    pub verified_axioms: Vec<String>,
    #[serde(default)]
    pub proof_cache_key: String,
    #[serde(default)]
    pub assurance_tier: String,
    pub frame_condition_proved: bool,
    pub btv_proved: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unbounded_loop_spec: Option<UnboundedLoopSpec>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires_avx2_popcnt: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires_avx512bw: Option<bool>,
}

/// Receipt returned by `prove-mem-btv`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct ProveMemBtvReceipt {
    pub status: String,
    pub proved: bool,
    pub schema: String,
    pub proof_mode: ProofMode,
    pub proof_scope: ProofScope,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_admissible_len_str: Option<String>,
    pub fn_name: String,
    pub elf_path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub out_elf_path: Option<String>,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub semantics_blake3: String,
    pub proof_cache_key: String,
    pub assurance_tier: String,
    pub bounded_lengths: Vec<u64>,
    pub max_unroll: usize,
    pub fuel: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbolic_step_bound: Option<String>,
    pub writable_buf_params: Vec<String>,
    pub frame_condition_proved: bool,
    pub requires_avx2_popcnt: bool,
    pub requires_avx512bw: bool,
    pub lean_version: String,
    pub lean_binary_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libleanshared_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libinit_shared_sha256: String,
    pub nix_store_anchored: bool,
    pub source_closure_anchored: bool,
    pub olean_manifest_pinned: bool,
    pub olean_module_blake3: BTreeMap<String, String>,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub standard_axioms_count: usize,
    pub consumer_native_axioms_count: usize,
    pub library_native_axioms_count: usize,
    pub total_axioms_count: usize,
    pub audit_nonce: String,
    pub stmt_blake3: String,
    pub olean_cache_mode: String,
    pub tcb_disclosure: TcbDisclosure,
    pub btv_proved: bool,
}

#[derive(Clone, Debug)]
pub struct ProveMemBtvArgs {
    pub elf_path: PathBuf,
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub out_elf_path: Option<PathBuf>,
    pub bounded_lengths: Vec<u64>,
    pub max_unroll: usize,
    pub fuel: usize,
    pub timeout_ms: u64,
    pub proof_mode: ProofMode,
    pub cold_verify: bool,
    pub trust: LeanTrustOptions,
}

#[derive(Clone, Debug)]
pub struct VerifyMemPccArgs {
    pub elf_path: PathBuf,
    pub expected_ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub bounded_lengths: Option<Vec<u64>>,
    pub max_unroll: Option<usize>,
    pub fuel: Option<usize>,
    pub timeout_ms: u64,
    pub proof_mode: Option<ProofMode>,
    pub cold_verify: bool,
    pub independent_kernel: bool,
    pub trust: LeanTrustOptions,
}

const OLEAN_COMPILE_TIMEOUT_MS: u64 = 300_000;
const LEAN_VERSION_TIMEOUT_MS: u64 = 10_000;

#[cfg(test)]
static MEM_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

const ALLOWED_MEM_V2_NOTE_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "text_bytes_hex",
    "text_blake3",
    "ssa_source",
    "ssa_blake3",
    "bounded_lengths",
    "max_unroll",
    "fuel",
    "writable_buf_params",
    "lean_version",
    "verified_axioms",
    "proof_cache_key",
    "assurance_tier",
    "frame_condition_proved",
    "btv_proved",
];

const ALLOWED_MEM_V3_NOTE_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "text_bytes_hex",
    "text_blake3",
    "ssa_source",
    "ssa_blake3",
    "bounded_lengths",
    "max_unroll",
    "fuel",
    "writable_buf_params",
    "lean_version",
    "verified_axioms",
    "proof_cache_key",
    "assurance_tier",
    "frame_condition_proved",
    "btv_proved",
    "proof_scope",
    "unbounded_loop_spec",
    "requires_avx2_popcnt",
    "requires_avx512bw",
];

/// Strictly validates all carrier grammar fields before emitting any Lean code or note payload.
pub fn validate_mem_proof_note_carrier(note: &NoblePccMemProofNote) -> Result<(), PccElfError> {
    validate_carrier_fn_name(&note.fn_name)?;
    validate_carrier_hex_bytes(&note.text_bytes_hex, MAX_PCC_TEXT_BYTES)?;
    if note.writable_buf_params.len() > 4 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "too many writable_buf_params ({} > 4)",
                note.writable_buf_params.len()
            ),
        ));
    }
    for wp in &note.writable_buf_params {
        validate_carrier_ssa_ident(wp)?;
    }
    validate_mem_bounded_lengths(&note.bounded_lengths, false)?;
    if note.bounded_lengths.iter().any(|&v| v > MAX_MEM_UNROLL as u64) {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("bounded_lengths element exceeds MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"),
        ));
    }
    if let Some(spec) = &note.unbounded_loop_spec {
        validate_carrier_ssa_ident(&spec.loop_bound_param)?;
        validate_carrier_fn_name(&spec.invariant_kind)?;
        if spec.writable_words > 64 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_CARRIER_SYNTAX",
                format!(
                    "unbounded_loop_spec.writable_words ({}) exceeds carrier cap (64)",
                    spec.writable_words
                ),
            ));
        }
        if spec.max_admissible_len == 0 {
            return Err(PccElfError::new(
                "E_PCC_PROOF_SCOPE_MISMATCH",
                "unbounded_loop_spec.max_admissible_len must be > 0",
            ));
        }
        if spec.max_admissible_len > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN {
            return Err(PccElfError::new(
                "E_PCC_PROOF_SCOPE_MISMATCH",
                format!(
                    "unbounded_loop_spec.max_admissible_len ({}) exceeds {DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN}",
                    spec.max_admissible_len
                ),
            ));
        }
        if let Some(s) = &spec.max_admissible_len_str {
            if s.parse::<u64>().ok() != Some(spec.max_admissible_len) {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_CARRIER_SYNTAX",
                    format!(
                        "unbounded_loop_spec.max_admissible_len_str (`{s}`) disagrees with max_admissible_len ({})",
                        spec.max_admissible_len
                    ),
                ));
            }
        }
    }
    if note.schema == PCC_MEM_PROOF_SCHEMA
        && (note.proof_scope.is_some() || note.unbounded_loop_spec.is_some())
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "v2 memory proof note cannot carry v3 proof_scope/unbounded_loop_spec fields",
        ));
    }
    if note.schema == PCC_MEM_PROOF_SCHEMA_V3 && note.proof_scope.is_none() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "v3 memory proof note requires explicit proof_scope",
        ));
    }
    match &note.proof_scope {
        Some(ProofScope::Bounded { lengths }) => {
            validate_mem_bounded_lengths(lengths, true)?;
            if lengths.iter().any(|&v| v > MAX_MEM_UNROLL as u64) {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_CARRIER_SYNTAX",
                    "proof_scope.bounded lengths violate carrier bounds",
                ));
            }
            // R43-P2-C: A v3 bounded note carries both `proof_scope.Bounded.lengths` and
            // `bounded_lengths`; enforce exact fail-closed agreement (including rejecting empty
            // `bounded_lengths` against explicit `proof_scope.Bounded.lengths`) AND `<= note.max_unroll`
            // at the carrier boundary so a contradictory carrier can never survive parsing/encoding.
            if &note.bounded_lengths != lengths {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "proof_scope.Bounded lengths ({lengths:?}) disagree with note.bounded_lengths ({:?})",
                        note.bounded_lengths
                    ),
                ));
            }
            if let Some(&bad_len) = lengths.iter().find(|&&v| v > note.max_unroll as u64) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "proof_scope.Bounded length {bad_len} exceeds note max_unroll ({})",
                        note.max_unroll
                    ),
                ));
            }
            if note.unbounded_loop_spec.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_CARRIER_SYNTAX",
                    "proof_scope.Bounded note cannot carry unbounded_loop_spec",
                ));
            }
        }
        Some(ProofScope::LoopFree) => {
            if !note.bounded_lengths.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "proof_scope.LoopFree note must have empty bounded_lengths (got {:?})",
                        note.bounded_lengths
                    ),
                ));
            }
            if note.unbounded_loop_spec.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_CARRIER_SYNTAX",
                    "proof_scope.LoopFree note cannot carry unbounded_loop_spec",
                ));
            }
        }
        Some(ProofScope::Unbounded { max_admissible_len }) => {
            if !note.bounded_lengths.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "proof_scope.Unbounded note must have empty bounded_lengths (got {:?})",
                        note.bounded_lengths
                    ),
                ));
            }
            if *max_admissible_len == 0 {
                return Err(PccElfError::new(
                    "E_PCC_PROOF_SCOPE_MISMATCH",
                    "proof_scope.Unbounded max_admissible_len must be > 0",
                ));
            }
            if *max_admissible_len > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN {
                return Err(PccElfError::new(
                    "E_PCC_PROOF_SCOPE_MISMATCH",
                    format!(
                        "proof_scope.Unbounded max_admissible_len ({max_admissible_len}) exceeds maximum admissible unbounded length {DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN}"
                    ),
                ));
            }
            if let Some(spec) = &note.unbounded_loop_spec {
                if *max_admissible_len != spec.max_admissible_len {
                    return Err(PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "proof_scope.Unbounded max_admissible_len ({max_admissible_len}) disagrees with unbounded_loop_spec.max_admissible_len ({})",
                            spec.max_admissible_len
                        ),
                    ));
                }
            }
        }
        None => {}
    }
    Ok(())
}

/// R43-P2-6: Enforce exact agreement between a v3 unbounded `.note.noble.proof`'s declared
/// `proof_scope.Unbounded.max_admissible_len` (and optional `unbounded_loop_spec.max_admissible_len`)
/// and the consumer-derived theorem domain `derived_max_admissible_len`. Never silently widen OR
/// narrow a note's claimed unbounded domain into the verified receipt.
fn validate_unbounded_note_max_admissible_len(
    note: &NoblePccMemProofNote,
    fn_name: &str,
    derived_max_admissible_len: u64,
) -> Result<(), PccElfError> {
    let note_max = match &note.proof_scope {
        Some(ProofScope::Unbounded { max_admissible_len }) => *max_admissible_len,
        other => {
            return Err(PccElfError::new(
                "E_PCC_PROOF_SCOPE_MISMATCH",
                format!(
                    "unbounded verification for `{fn_name}` requires note proof_scope.Unbounded (got {other:?})"
                ),
            ));
        }
    };
    if note_max == 0 || note_max != derived_max_admissible_len {
        return Err(PccElfError::new(
            "E_PCC_PROOF_SCOPE_MISMATCH",
            format!(
                "unbounded note for `{fn_name}` claims max_admissible_len={note_max}, which disagrees with consumer-proved unbounded domain max_admissible_len={derived_max_admissible_len} (refusing silent widening/narrowing)"
            ),
        ));
    }
    if let Some(note_spec) = &note.unbounded_loop_spec {
        if note_spec.max_admissible_len != derived_max_admissible_len {
            return Err(PccElfError::new(
                "E_PCC_PROOF_SCOPE_MISMATCH",
                format!(
                    "unbounded note for `{fn_name}` unbounded_loop_spec.max_admissible_len={} disagrees with consumer-proved unbounded domain max_admissible_len={derived_max_admissible_len}",
                    note_spec.max_admissible_len
                ),
            ));
        }
    }
    Ok(())
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let s = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let s = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let s = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn align_up(n: usize, align: usize) -> Option<usize> {
    debug_assert!(align.is_power_of_two());
    n.checked_add(align - 1).map(|v| v & !(align - 1))
}

fn read_cstr(table: &[u8], off: usize) -> Option<&str> {
    let tail = table.get(off..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    std::str::from_utf8(&tail[..nul]).ok()
}

pub fn encode_mem_pcc_note_payload(note: &NoblePccMemProofNote) -> Result<Vec<u8>, PccElfError> {
    if note.schema != PCC_MEM_PROOF_SCHEMA && note.schema != PCC_MEM_PROOF_SCHEMA_V3 {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "refusing to encode unsupported memory note schema `{}` (expected `{PCC_MEM_PROOF_SCHEMA}` or `{PCC_MEM_PROOF_SCHEMA_V3}`)",
                note.schema
            ),
        ));
    }
    if note.schema == PCC_MEM_PROOF_SCHEMA
        && (note.proof_scope.is_some() || note.unbounded_loop_spec.is_some())
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "v2 memory proof note cannot carry v3 proof_scope/unbounded_loop_spec fields",
        ));
    }
    if note.schema == PCC_MEM_PROOF_SCHEMA_V3 && note.proof_scope.is_none() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "v3 memory proof note requires explicit proof_scope",
        ));
    }
    validate_mem_proof_note_carrier(note)?;
    let json = serde_json::to_string(note).map_err(|e| {
        PccElfError::new(
            "E_PCC_NOTE_ENCODE",
            format!("failed serializing NoblePccMemProofNote JSON: {e}"),
        )
    })?;
    if json.bytes().any(|b| b == 0) {
        return Err(PccElfError::new(
            "E_PCC_NOTE_ENCODE",
            "note JSON must not contain NUL bytes",
        ));
    }
    let owner_bytes = b"NOBLE\0";
    let mut desc_bytes = json.into_bytes();
    desc_bytes.push(0);

    let namesz = u32::try_from(owner_bytes.len())
        .map_err(|_| PccElfError::new("E_PCC_NOTE_ENCODE", "owner too large"))?;
    let descsz = u32::try_from(desc_bytes.len())
        .map_err(|_| PccElfError::new("E_PCC_NOTE_ENCODE", "descriptor too large"))?;

    let mut out = Vec::with_capacity(12 + owner_bytes.len() + desc_bytes.len() + 8);
    out.extend_from_slice(&namesz.to_le_bytes());
    out.extend_from_slice(&descsz.to_le_bytes());
    out.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
    out.extend_from_slice(owner_bytes);
    while out.len() % 4 != 0 {
        out.push(0);
    }
    out.extend_from_slice(&desc_bytes);
    while out.len() % 4 != 0 {
        out.push(0);
    }
    if out.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "encoded `.note.noble.proof` payload ({} bytes) exceeds limit ({MAX_PCC_NOTE_BYTES} bytes)",
                out.len()
            ),
        ));
    }
    Ok(out)
}

pub fn parse_mem_pcc_note_payload(note_bytes: &[u8]) -> Result<NoblePccMemProofNote, PccElfError> {
    if note_bytes.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "`.note.noble.proof` payload ({} bytes) exceeds maximum allowed {MAX_PCC_NOTE_BYTES} bytes",
                note_bytes.len()
            ),
        ));
    }

    let mut pos = 0usize;
    let expected_owner = b"NOBLE\0";
    let mut found_note: Option<NoblePccMemProofNote> = None;

    while pos < note_bytes.len() {
        let namesz = read_u32_le(note_bytes, pos).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_namesz in .note.noble.proof",
            )
        })? as usize;
        let descsz = read_u32_le(note_bytes, pos + 4).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_descsz in .note.noble.proof",
            )
        })? as usize;
        let n_type = read_u32_le(note_bytes, pos + 8).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr.n_type in .note.noble.proof",
            )
        })?;

        let name_start = pos
            .checked_add(12)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note header offset overflow"))?;
        let name_end = name_start
            .checked_add(namesz)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note name size overflow"))?;
        let name_bytes = note_bytes.get(name_start..name_end).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "note owner exceeds .note.noble.proof bounds",
            )
        })?;

        let desc_start = name_start
            .checked_add(align_up(namesz, 4).ok_or_else(|| {
                PccElfError::new("E_PCC_INVALID_NOTE", "note name align overflow")
            })?)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note desc offset overflow"))?;
        let desc_end = desc_start
            .checked_add(descsz)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note desc size overflow"))?;
        let desc_bytes = note_bytes.get(desc_start..desc_end).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "note descriptor exceeds .note.noble.proof bounds",
            )
        })?;

        let next_pos = desc_start
            .checked_add(align_up(descsz, 4).ok_or_else(|| {
                PccElfError::new("E_PCC_INVALID_NOTE", "note desc align overflow")
            })?)
            .ok_or_else(|| PccElfError::new("E_PCC_INVALID_NOTE", "note advance overflow"))?;
        if next_pos <= pos {
            return Err(PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "non-advancing Elf64_Nhdr in .note.noble.proof",
            ));
        }
        if next_pos > note_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_INVALID_NOTE",
                "truncated Elf64_Nhdr alignment padding in .note.noble.proof",
            ));
        }

        if n_type == PCC_NOTE_TYPE_PROOF && name_bytes == expected_owner {
            if found_note.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_DUPLICATE_PROOF_NOTE",
                    format!(
                        "duplicate ELF note with owner \"{PCC_NOTE_OWNER}\\0\" and type 0x{PCC_NOTE_TYPE_PROOF:08x} found in {PCC_NOTE_SECTION}"
                    ),
                ));
            }
            let mut end = desc_bytes.len();
            while end > 0 && desc_bytes[end - 1] == 0 {
                end -= 1;
            }
            let raw_json = std::str::from_utf8(&desc_bytes[..end]).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!(".note.noble.proof descriptor is not valid UTF-8: {e}"),
                )
            })?;

            let raw_val = noble_ssa::nssa_call_ir::parse_strict_json_object(raw_json).map_err(
                |e| match e {
                    noble_ssa::nssa_call_ir::StrictJsonError::DuplicateKey(k) => PccElfError::new(
                        "E_PCC_DUPLICATE_JSON_KEY",
                        format!(".note.noble.proof JSON contains duplicate key `{k}`"),
                    ),
                    other => PccElfError::new(
                        "E_PCC_INVALID_NOTE",
                        format!("invalid JSON in .note.noble.proof: {other}"),
                    ),
                },
            )?;
            let obj = raw_val.as_object().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    ".note.noble.proof JSON payload must be an object",
                )
            })?;

            if obj.contains_key("lean_proof_tactic") {
                return Err(PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    "`.note.noble.proof` contains forbidden `lean_proof_tactic` field; v2/v3 carrier is strictly data-only",
                ));
            }
            let schema_str = obj.get("schema").and_then(|v| v.as_str());
            let allowed_keys = match schema_str {
                Some(PCC_MEM_PROOF_SCHEMA) => ALLOWED_MEM_V2_NOTE_KEYS,
                Some(PCC_MEM_PROOF_SCHEMA_V3) => ALLOWED_MEM_V3_NOTE_KEYS,
                _ => {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!(
                            "`.note.noble.proof` schema {:?} is forbidden (required `{PCC_MEM_PROOF_SCHEMA}` or `{PCC_MEM_PROOF_SCHEMA_V3}` data-only schema)",
                            schema_str
                        ),
                    ));
                }
            };
            for key in obj.keys() {
                if !allowed_keys.contains(&key.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!(
                            "`.note.noble.proof` carries forbidden unknown/smuggled field `{key}` under `{}`",
                            schema_str.unwrap_or("")
                        ),
                    ));
                }
            }

            let note: NoblePccMemProofNote = serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!("invalid NoblePccMemProofNote JSON in .note.noble.proof: {e}"),
                )
            })?;
            if note.schema == PCC_MEM_PROOF_SCHEMA_V3 && note.proof_scope.is_none() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_CARRIER_SYNTAX",
                    "v3 `.note.noble.proof` requires explicit `proof_scope`",
                ));
            }
            validate_mem_proof_note_carrier(&note)?;
            found_note = Some(note);
        }

        pos = next_pos;
    }

    found_note.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MISSING_PROOF_NOTE",
            format!(
                "no valid ELF note with owner \"{PCC_NOTE_OWNER}\\0\" and type 0x{PCC_NOTE_TYPE_PROOF:08x} found in {PCC_NOTE_SECTION}"
            ),
        )
    })
}

#[derive(Clone, Debug)]
struct MinimalShdr<'a> {
    name: &'a str,
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
    data: &'a [u8],
}

fn parse_elf64_sections_minimal(
    bytes: &[u8],
) -> Result<(usize, usize, Vec<MinimalShdr<'_>>), PccElfError> {
    if bytes.len() < ELF64_EHDR_SIZE
        || bytes[0..4] != ELF_MAGIC
        || bytes[4] != ELFCLASS64
        || bytes[5] != ELFDATA2LSB
    {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "input is not a little-endian ELF64 binary",
        ));
    }
    let shoff_u64 = read_u64_le(bytes, 40)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shoff"))?;
    let shentsize = read_u16_le(bytes, 58)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shentsize"))?
        as usize;
    let shnum_raw = read_u16_le(bytes, 60)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shstrndx"))?;
    if shoff_u64 == 0 || shentsize < ELF64_SHDR_MIN_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "missing or invalid ELF64 section header table",
        ));
    }
    let shoff = usize::try_from(shoff_u64)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_shoff overflows usize"))?;
    let shnum: usize = if shnum_raw == 0 {
        let sh0_size = read_u64_le(bytes, shoff.saturating_add(32))
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated shdr[0]"))?;
        usize::try_from(sh0_size)
            .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "extended shnum overflow"))?
    } else {
        usize::from(shnum_raw)
    };
    let shstrndx: usize = if shstrndx_raw == SHN_XINDEX {
        read_u32_le(bytes, shoff.saturating_add(40))
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated shdr[0]"))?
            as usize
    } else {
        usize::from(shstrndx_raw)
    };
    let table_end = shoff
        .checked_add(
            shnum
                .checked_mul(shentsize)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table overflow"))?,
        )
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table end overflow"))?;
    if table_end > bytes.len() || shstrndx >= shnum {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "section header table or shstrndx out of bounds",
        ));
    }
    let shstr_hdr_off = shoff + shstrndx * shentsize;
    let shstr_off = usize::try_from(read_u64_le(bytes, shstr_hdr_off + 24).unwrap_or(0))
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab offset overflow"))?;
    let shstr_sz = usize::try_from(read_u64_le(bytes, shstr_hdr_off + 32).unwrap_or(0))
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab size overflow"))?;
    let shstrtab = bytes
        .get(shstr_off..shstr_off.saturating_add(shstr_sz))
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab out of bounds"))?;

    let mut sections = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let off = shoff + i * shentsize;
        let sh_name = read_u32_le(bytes, off).unwrap_or(0);
        let sh_type = read_u32_le(bytes, off + 4).unwrap_or(0);
        let sh_flags = read_u64_le(bytes, off + 8).unwrap_or(0);
        let sh_addr = read_u64_le(bytes, off + 16).unwrap_or(0);
        let sh_offset = read_u64_le(bytes, off + 24).unwrap_or(0);
        let sh_size = read_u64_le(bytes, off + 32).unwrap_or(0);
        let sh_link = read_u32_le(bytes, off + 40).unwrap_or(0);
        let sh_info = read_u32_le(bytes, off + 44).unwrap_or(0);
        let sh_addralign = read_u64_le(bytes, off + 48).unwrap_or(0);
        let sh_entsize = read_u64_le(bytes, off + 56).unwrap_or(0);
        let name = read_cstr(shstrtab, sh_name as usize).unwrap_or("");
        let data = if sh_type == 8 || sh_size == 0 {
            &bytes[0..0]
        } else {
            let so = usize::try_from(sh_offset)
                .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "section offset overflow"))?;
            let ss = usize::try_from(sh_size)
                .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "section size overflow"))?;
            let se = so
                .checked_add(ss)
                .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section end overflow"))?;
            bytes.get(so..se).ok_or_else(|| {
                PccElfError::new("E_PCC_NOT_ELF64", "section exceeds ELF file bounds")
            })?
        };
        sections.push(MinimalShdr {
            name,
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign,
            sh_entsize,
            data,
        });
    }
    Ok((shentsize, shstrndx, sections))
}

pub fn read_mem_pcc_note_from_elf(elf_bytes: &[u8]) -> Result<NoblePccMemProofNote, PccElfError> {
    let (_, _, sections) = parse_elf64_sections_minimal(elf_bytes)?;
    let matches: Vec<&MinimalShdr<'_>> = sections
        .iter()
        .filter(|s| s.name == PCC_NOTE_SECTION)
        .collect();
    if matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_NOTE_MISSING",
            format!("ELF64 `{PCC_NOTE_SECTION}` section not found"),
        ));
    }
    if matches.len() > 1 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_NOTE",
            format!(
                "ELF64 contains {} duplicate `{PCC_NOTE_SECTION}` sections",
                matches.len()
            ),
        ));
    }
    let note_sec = matches[0];
    if note_sec.sh_type != SHT_NOTE {
        return Err(PccElfError::new(
            "E_PCC_INVALID_NOTE",
            format!(
                "`{PCC_NOTE_SECTION}` has sh_type {} (expected SHT_NOTE={SHT_NOTE})",
                note_sec.sh_type
            ),
        ));
    }
    if note_sec.sh_size > MAX_PCC_NOTE_BYTES as u64 || note_sec.data.len() > MAX_PCC_NOTE_BYTES {
        return Err(PccElfError::new(
            "E_PCC_NOTE_TOO_LARGE",
            format!(
                "`{PCC_NOTE_SECTION}` size ({} bytes) exceeds maximum allowed {MAX_PCC_NOTE_BYTES} bytes",
                note_sec.sh_size.max(note_sec.data.len() as u64)
            ),
        ));
    }
    parse_mem_pcc_note_payload(note_sec.data)
}

pub fn embed_mem_pcc_note_in_elf(
    elf_bytes: &[u8],
    note: &NoblePccMemProofNote,
) -> Result<Vec<u8>, PccElfError> {
    let (shentsize, shstrndx, sections) = parse_elf64_sections_minimal(elf_bytes)?;
    let note_payload = encode_mem_pcc_note_payload(note)?;

    #[derive(Clone)]
    struct ShdrOwned {
        sh_name: u32,
        sh_type: u32,
        sh_flags: u64,
        sh_addr: u64,
        sh_offset: u64,
        sh_size: u64,
        sh_link: u32,
        sh_info: u32,
        sh_addralign: u64,
        sh_entsize: u64,
    }
    let mut shdrs: Vec<ShdrOwned> = sections
        .iter()
        .map(|s| ShdrOwned {
            sh_name: s.sh_name,
            sh_type: s.sh_type,
            sh_flags: s.sh_flags,
            sh_addr: s.sh_addr,
            sh_offset: s.sh_offset,
            sh_size: s.sh_size,
            sh_link: s.sh_link,
            sh_info: s.sh_info,
            sh_addralign: s.sh_addralign,
            sh_entsize: s.sh_entsize,
        })
        .collect();

    let mut out = elf_bytes.to_vec();
    let note_off = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(note_off, 0);
    out.extend_from_slice(&note_payload);

    if let Some(existing_idx) = sections.iter().position(|s| s.name == PCC_NOTE_SECTION) {
        shdrs[existing_idx].sh_type = SHT_NOTE;
        shdrs[existing_idx].sh_flags = 0;
        shdrs[existing_idx].sh_addr = 0;
        shdrs[existing_idx].sh_offset = note_off as u64;
        shdrs[existing_idx].sh_size = note_payload.len() as u64;
        shdrs[existing_idx].sh_addralign = 4;
        shdrs[existing_idx].sh_entsize = 0;
    } else {
        let mut new_shstrtab = sections[shstrndx].data.to_vec();
        if new_shstrtab.is_empty() {
            new_shstrtab.push(0);
        }
        let name_off = u32::try_from(new_shstrtab.len())
            .map_err(|_| PccElfError::new("E_PCC_NOTE_EMBED", ".shstrtab offset overflow"))?;
        new_shstrtab.extend_from_slice(PCC_NOTE_SECTION.as_bytes());
        new_shstrtab.push(0);

        let shstr_off = align_up(out.len(), 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
        out.resize(shstr_off, 0);
        out.extend_from_slice(&new_shstrtab);

        shdrs[shstrndx].sh_offset = shstr_off as u64;
        shdrs[shstrndx].sh_size = new_shstrtab.len() as u64;

        shdrs.push(ShdrOwned {
            sh_name: name_off,
            sh_type: SHT_NOTE,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: note_off as u64,
            sh_size: note_payload.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 0,
        });
    }

    let new_shoff = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(new_shoff, 0);

    let new_shnum = shdrs.len();
    if new_shnum >= usize::from(SHN_LORESERVE) {
        shdrs[0].sh_size = new_shnum as u64;
    }
    for s in &shdrs {
        let start = out.len();
        out.extend_from_slice(&s.sh_name.to_le_bytes());
        out.extend_from_slice(&s.sh_type.to_le_bytes());
        out.extend_from_slice(&s.sh_flags.to_le_bytes());
        out.extend_from_slice(&s.sh_addr.to_le_bytes());
        out.extend_from_slice(&s.sh_offset.to_le_bytes());
        out.extend_from_slice(&s.sh_size.to_le_bytes());
        out.extend_from_slice(&s.sh_link.to_le_bytes());
        out.extend_from_slice(&s.sh_info.to_le_bytes());
        out.extend_from_slice(&s.sh_addralign.to_le_bytes());
        out.extend_from_slice(&s.sh_entsize.to_le_bytes());
        while out.len() - start < shentsize {
            out.push(0);
        }
    }

    out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
    let e_shnum_u16 = if new_shnum >= usize::from(SHN_LORESERVE) {
        0u16
    } else {
        new_shnum as u16
    };
    out[60..62].copy_from_slice(&e_shnum_u16.to_le_bytes());

    let roundtrip = read_mem_pcc_note_from_elf(&out)?;
    if &roundtrip != note {
        return Err(PccElfError::new(
            "E_PCC_NOTE_EMBED",
            "embedded .note.noble.proof failed internal round-trip check",
        ));
    }
    Ok(out)
}

/// Splits a consumer-owned Lean verification module into:
/// 1. Pure theorem module (`VerifyMemThm.lean`) with `import Lean` and `section NobleMemPccAudit`
///    stripped (so `leanchecker-paranoid --fresh` and `leanexport -> nanoda_bin` replay ONLY the
///    semantics closure + theorem, never the Lean compiler itself!), and
/// 2. Audit driver (`VerifyMemAudit.lean`) importing `Lean` + `VerifyMemThm` and running the
///    exact nonce/stmt-bound `CommandElabM` audit over the compiled `VerifyMemThm.olean`.
fn split_consumer_lean_for_independent_kernel(
    full_source: &str,
) -> Result<(String, String), PccElfError> {
    let marker = "section NobleMemPccAudit";
    let Some(idx) = full_source.find(marker) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "consumer Lean module missing `section NobleMemPccAudit` boundary",
        ));
    };
    let head = &full_source[..idx];
    let tail = &full_source[idx..];
    let theorem_only: String = head
        .lines()
        .filter(|line| line.trim() != "import Lean")
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let audit_only = format!("import Lean\nimport VerifyMemThm\n\n{tail}");
    Ok((theorem_only, audit_only))
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ExportClosureAudit {
    format_version: String,
    exported_bytes: usize,
    export_blake3: String,
    axioms: Vec<String>,
}

/// Pure safe Rust (`#![forbid(unsafe_code)]`) NDJSON export closure auditor mirroring
/// `compiler-lab/src/validation/lean_recheck.rs::inspect_export`:
/// - Parses every NDJSON line emitted by `leanexport`
/// - Verifies `meta.format.version == "3.1.0"`
/// - Verifies `required_theorem` is exported strictly as a `"thm"` (NOT `"axiom"` or `"opaque"`)
/// - Enforces that EVERY exported `"axiom"` is strictly in `["propext", "Classical.choice", "Quot.sound"]`
fn inspect_lean_export_ndjson(
    export_path: &Path,
    required_theorem: &str,
) -> Result<ExportClosureAudit, PccElfError> {
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output `{}`: {e}", export_path.display()),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty NDJSON export file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();

    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    let reader = BufReader::new(raw_bytes.as_slice());
    for (line_idx, line_res) in reader.lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("failed reading export NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed export NDJSON on line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(meta) = item.get("meta") {
            if let Some(ver) = meta
                .get("format")
                .and_then(|f| f.get("version"))
                .and_then(|v| v.as_str())
            {
                format_version = Some(ver.to_string());
            }
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            let part = item.get("str").or_else(|| item.get("num")).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("unknown exported name entry on line {}", line_idx + 1),
                )
            })?;
            let pre_id = part.get("pre").and_then(|v| v.as_u64()).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("missing name prefix on line {}", line_idx + 1),
                )
            })?;
            let prefix = names.get(&pre_id).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("unknown name prefix id {pre_id} on line {}", line_idx + 1),
                )
            })?;
            let tail = part
                .get("str")
                .and_then(|v| v.as_str())
                .map(ToString::to_string)
                .or_else(|| part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string()))
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_INDEPENDENT_KERNEL_FAILED",
                        format!("missing name suffix on line {}", line_idx + 1),
                    )
                })?;
            let full = if prefix.is_empty() {
                tail
            } else {
                format!("{prefix}.{tail}")
            };
            names.insert(index, full);
        }
        for kind in ["axiom", "def", "thm", "opaque"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|obj| obj.get("name"))
                .and_then(|v| v.as_u64())
            {
                let name = names.get(&id).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_INDEPENDENT_KERNEL_FAILED",
                        format!("unknown declaration name id {id} on line {}", line_idx + 1),
                    )
                })?;
                if kind == "axiom" {
                    axioms.insert(name.clone());
                } else if kind == "thm" {
                    found_theorems.insert(name.clone());
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing `meta.format.version` header",
        )
    })?;
    if format_version != "3.1.0" {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("incompatible leanexport format version `{format_version}` (expected `3.1.0`)"),
        ));
    }
    if !found_theorems.contains(required_theorem) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "exported proof closure omits requested kernel theorem `{required_theorem}`"
            ),
        ));
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|ax| !is_standard_lean_axiom(ax))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "exported proof closure declares unpermitted axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }

    let ordered_axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    Ok(ExportClosureAudit {
        format_version,
        exported_bytes,
        export_blake3,
        axioms: ordered_axioms,
    })
}

fn parse_nanoda_checked_declarations(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Executes pinned `nanoda_bin` (with `env_clear()` and strict `permitted_axioms = [propext,
/// Classical.choice, Quot.sound]`, `unpermitted_axiom_hard_error = true`) over an NDJSON export
/// file, returning `(declarations_checked, nanoda_ms)`. Fails closed with
/// `E_PCC_INDEPENDENT_KERNEL_FAILED` on any error, panic, unpermitted axiom, or malformed output.
fn run_nanoda_on_export_file(
    nanoda_bin: &Path,
    lean_bin: &Path,
    export_path: &Path,
    sandbox: &LeanSandbox,
    timeout_ms: u64,
) -> Result<(usize, u64), PccElfError> {
    let config_path = sandbox.root.join("nanoda-config.json");
    let config_json = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": MEM_NANODA_STRICT_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    let config_bytes = serde_json::to_vec_pretty(&config_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed serializing nanoda config JSON: {e}"),
        )
    })?;
    fs::write(&config_path, &config_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed writing nanoda config `{}`: {e}", config_path.display()),
        )
    })?;
    set_mode_checked(&config_path, 0o400)?;

    let mut cmd = Command::new(nanoda_bin);
    cmd.arg(&config_path);
    apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );

    let out = run_command_with_timeout(cmd, timeout_ms, "nanoda_bin")?;
    let nanoda_ms = out.elapsed_ms;
    set_mode_checked(&config_path, 0o600)?;

    let combined = format!("{}\n{}", out.stdout, out.stderr);
    if !out.success || out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "independent Rust Lean kernel `nanoda_bin` rejected export (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(nanoda_ms, Vec::new(), Some(combined)));
    }
    let Some(checked) = parse_nanoda_checked_declarations(&out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "independent Rust Lean kernel `nanoda_bin` succeeded without positive `Checked N declarations with no errors` sentinel",
        )
        .with_lean_details(nanoda_ms, Vec::new(), Some(combined)));
    };
    Ok((checked, nanoda_ms))
}

/// Standalone CLI/test entrypoint verifying an exported NDJSON file directly through the pinned
/// Rust Lean kernel `nanoda_bin` + `inspect_lean_export_ndjson` closure audit (used for the
/// planted invalid-proof negative control in `milestone-51`).
pub fn run_verify_nanoda_export(
    export_path: &Path,
    required_theorem: &str,
    lean_bin: &Path,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<serde_json::Value, PccElfError> {
    let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    let ind_tools = resolve_and_verify_independent_kernel_tools(&verified_tc.lean_bin, trust)?;
    let sandbox = LeanSandbox::create("nanoda_direct")?;
    // Run nanoda_bin FIRST so corrupted export lines directly trigger nanoda's own kernel check,
    // and then verify the export closure metadata/axioms!
    let (checked, nanoda_ms) = run_nanoda_on_export_file(
        &ind_tools.nanoda_bin,
        &verified_tc.lean_bin,
        export_path,
        &sandbox,
        timeout_ms.max(DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS),
    )?;
    let closure = inspect_lean_export_ndjson(export_path, required_theorem)?;
    Ok(serde_json::json!({
        "status": "ok",
        "verified": true,
        "nanoda_passed": true,
        "nanoda_ms": nanoda_ms,
        "nanoda_declarations_checked": checked,
        "stack_size_bytes": MEM_NANODA_STRICT_STACK_BYTES,
        "exported_bytes": closure.exported_bytes,
        "export_blake3": closure.export_blake3,
        "export_format_version": closure.format_version,
        "axioms": closure.axioms,
        "nanoda_sha256": ind_tools.nanoda_sha256,
    }))
}

#[cfg(unix)]
fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed setting permissions 0o{mode:o} on `{}`: {e}",
                path.display()
            ),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

#[cfg(test)]
fn set_mode(path: &Path, mode: u32) {
    set_mode_checked(path, mode).expect("test set_mode_checked");
}

struct SubprocessOutput {
    exit_code: Option<i32>,
    success: bool,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

fn run_command_with_timeout(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<SubprocessOutput, PccElfError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed spawning `{label}`: {e}"),
        )
    })?;

    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let stdout_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stdout_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let stderr_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stderr_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });

    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed waiting on `{label}`: {e}"),
                ));
            }
        }
    };

    let elapsed_ms = start.elapsed().as_millis() as u64;
    let stdout_bytes = stdout_handle.join().unwrap_or_default();
    let stderr_bytes = stderr_handle.join().unwrap_or_default();
    let stdout = String::from_utf8_lossy(&stdout_bytes).to_string();
    let stderr = String::from_utf8_lossy(&stderr_bytes).to_string();

    let Some(st) = status else {
        let combined = format!("{stdout}{stderr}");
        return Err(PccElfError::new(
            "E_PCC_LEAN_TIMEOUT",
            format!("`{label}` exceeded hard timeout of {timeout_ms} ms"),
        )
        .with_lean_details(
            elapsed_ms,
            Vec::new(),
            if combined.is_empty() {
                None
            } else {
                Some(combined)
            },
        ));
    };

    Ok(SubprocessOutput {
        exit_code: st.code(),
        success: st.success(),
        stdout,
        stderr,
        elapsed_ms,
    })
}

struct LeanSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    out_olean: PathBuf,
    staged_base: PathBuf,
}

impl LeanSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let root = create_unique_private_sandbox_root(
            &std::env::temp_dir(),
            &format!("noble_pcc_mem_{tag}"),
        )?;
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let out_olean = root.join("out_olean");
        let staged_base = root.join("staged_base");
        let init_res: Result<(), PccElfError> = (|| {
            for dir in [&cwd, &home, &tmp, &out_olean, &staged_base] {
                create_exclusive_private_sandbox_dir(dir)?;
            }
            set_mode_checked(&cwd, 0o500)?;
            set_mode_checked(&home, 0o500)?;
            set_mode_checked(&tmp, 0o700)?;
            Ok(())
        })();
        if let Err(err) = init_res {
            for dir in [&cwd, &home, &out_olean, &staged_base, &root] {
                let _ = set_mode_checked(dir, 0o700);
            }
            let _ = fs::remove_dir_all(&root);
            return Err(err);
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            out_olean,
            staged_base,
        })
    }

    fn apply_sanitized_env(&self, cmd: &mut Command, lean_bin: &Path, olean_dir: Option<&Path>) {
        apply_scrubbed_lean_env(cmd, lean_bin, &self.cwd, &self.home, &self.tmp, olean_dir);
    }
}

impl Drop for LeanSandbox {
    fn drop(&mut self) {
        for dir in [
            &self.cwd,
            &self.home,
            &self.out_olean,
            &self.staged_base,
            &self.root,
        ] {
            let _ = set_mode_checked(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn query_lean_version(lean_bin: &Path) -> Result<String, PccElfError> {
    let sandbox = LeanSandbox::create("ver")?;
    let mut cmd = Command::new(lean_bin);
    cmd.arg("--version");
    sandbox.apply_sanitized_env(&mut cmd, lean_bin, None);
    let out = run_command_with_timeout(cmd, LEAN_VERSION_TIMEOUT_MS, "lean --version")?;
    if !out.success || out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!(
                "`{}` --version exited with status {:?}",
                lean_bin.display(),
                out.exit_code
            ),
        ));
    }
    let ver = out.stdout.trim().to_string();
    if ver.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            "empty output from `lean --version`",
        ));
    }
    Ok(ver)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemAxiomBreakdown {
    pub standard_axioms_count: usize,
    pub consumer_native_axioms_count: usize,
    pub library_native_axioms_count: usize,
    pub total_axioms_count: usize,
}

#[derive(Clone, Debug)]
struct LeanCheckResult {
    lean_version: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    libinit_shared_sha256: String,
    nix_store_anchored: bool,
    semantics_blake3: String,
    source_closure_anchored: bool,
    olean_manifest_pinned: bool,
    base_oleans_authenticated: bool,
    olean_module_blake3: BTreeMap<String, String>,
    lean_ms: u64,
    axioms: Vec<String>,
    axiom_breakdown: MemAxiomBreakdown,
    olean_cache_mode: String,
    independent_kernel_recheck: Option<IndependentKernelRecheckReport>,
}

pub fn is_standard_lean_axiom(axiom: &str) -> bool {
    matches!(axiom, "propext" | "Classical.choice" | "Quot.sound")
}

/// Strict anchored match for `^<theorem_name>\._native\.bv_decide\.ax_[0-9]+_[0-9]+$`.
pub fn is_consumer_bv_decide_axiom(axiom: &str, theorem_name: &str) -> bool {
    let consumer_prefix = format!("{theorem_name}._native.bv_decide.ax_");
    if let Some(tail) = axiom.strip_prefix(&consumer_prefix) {
        if let Some((a, b)) = tail.split_once('_') {
            return !a.is_empty()
                && !b.is_empty()
                && a.bytes().all(|c| c.is_ascii_digit())
                && b.bytes().all(|c| c.is_ascii_digit());
        }
    }
    false
}

pub fn classify_mem_axioms(axioms: &[String], theorem_name: &str) -> MemAxiomBreakdown {
    let mut standard = 0usize;
    let mut consumer = 0usize;
    let mut library = 0usize;
    for ax in axioms {
        if is_standard_lean_axiom(ax) {
            standard += 1;
        } else if is_consumer_bv_decide_axiom(ax, theorem_name) {
            consumer += 1;
        } else {
            library += 1;
        }
    }
    MemAxiomBreakdown {
        standard_axioms_count: standard,
        consumer_native_axioms_count: consumer,
        library_native_axioms_count: library,
        total_axioms_count: axioms.len(),
    }
}

/// Mode-aware strict exact-name allowlist (`GPU-HW-49B`):
/// - **`ProofMode::Unbounded`**:
///   1. Standard Lean (3): `propext`, `Classical.choice`, `Quot.sound`
///   2. Consumer theorem's own `bv_decide` strictly matching
///      `^<theorem_name>\._native\.bv_decide\.ax_[0-9]+_[0-9]+$`
///   3. **ZERO library native axioms** (`0` `_private.NobleMemSem.*`, `0` `NobleMemSem.*`,
///      `0` `X86_64MemSem.*`, `0` `X86_64LoopInv.*`)!
/// - **`ProofMode::Bounded`**:
///   Allows the above plus the exact enumerated legacy `ALLOWED_MEM_LIBRARY_AXIOMS`.
pub fn is_allowed_mem_btv_axiom_for_mode(
    axiom: &str,
    theorem_name: &str,
    proof_mode: ProofMode,
) -> bool {
    if is_standard_lean_axiom(axiom) {
        return true;
    }
    match proof_mode {
        // STRICT ZERO NATIVE AXIOMS: only `[propext, Classical.choice, Quot.sound]`!
        ProofMode::Avx2Unbounded | ProofMode::Avx512Unbounded | ProofMode::RespIndexAvx512 => false,
        ProofMode::Unbounded => is_consumer_bv_decide_axiom(axiom, theorem_name),
        ProofMode::Bounded => {
            is_consumer_bv_decide_axiom(axiom, theorem_name)
                || ALLOWED_MEM_LIBRARY_AXIOMS.contains(&axiom)
                || ALLOWED_LOOP_INV_LIBRARY_AXIOMS.contains(&axiom)
        }
    }
}

/// Legacy compatibility helper (bounded allowlist).
pub fn is_allowed_mem_btv_axiom(axiom: &str, theorem_name: &str) -> bool {
    is_allowed_mem_btv_axiom_for_mode(axiom, theorem_name, ProofMode::Bounded)
}

/// Parses and validates the cryptographic nonce-bound Lean audit sentinel for a specific `ProofMode`.
pub fn parse_and_validate_mem_lean_axioms_for_mode(
    stdout: &str,
    theorem_name: &str,
    expected_nonce: &str,
    expected_stmt_blake3: &str,
    proof_mode: ProofMode,
) -> Result<Vec<String>, PccElfError> {
    let mut parsed: Option<Vec<String>> = None;
    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix(PCC_AUDIT_NONCE_PREFIX) {
            if parsed.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    "multiple programmatic Lean audit markers detected",
                ));
            }
            let Some((got_nonce, after_nonce)) = rest.split_once(':') else {
                return Err(PccElfError::new(
                    "E_PCC_AUDIT_NONCE_MISMATCH",
                    format!("malformed nonce-bound audit sentinel: `{line}`"),
                ));
            };
            let Some((got_stmt_blake3, ax_bracket)) = after_nonce.split_once(':') else {
                return Err(PccElfError::new(
                    "E_PCC_AUDIT_NONCE_MISMATCH",
                    format!("malformed stmt_blake3 audit sentinel: `{line}`"),
                ));
            };
            if got_nonce != expected_nonce || got_stmt_blake3 != expected_stmt_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_AUDIT_NONCE_MISMATCH",
                    format!(
                        "Lean audit sentinel nonce/statement mismatch (expected {expected_nonce}:{expected_stmt_blake3}, got {got_nonce}:{got_stmt_blake3})"
                    ),
                ));
            }
            let Some(inner) = ax_bracket.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
                return Err(PccElfError::new(
                    "E_PCC_AUDIT_NONCE_MISMATCH",
                    format!("malformed axiom list in audit sentinel: `{line}`"),
                ));
            };
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            parsed = Some(axioms);
        }
    }
    let axioms = parsed.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_MISSING_AUDIT_SENTINEL",
            format!(
                "Lean output missing programmatic `{PCC_AUDIT_NONCE_PREFIX}<nonce>:<stmt_blake3>:[...]` audit sentinel"
            ),
        )
    })?;
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|ax| !is_allowed_mem_btv_axiom_for_mode(ax, theorem_name, proof_mode))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        let mut err = PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        );
        err.axioms = axioms;
        return Err(err);
    }
    Ok(axioms)
}

/// Parses and validates the cryptographic nonce-bound Lean audit sentinel (bounded allowlist).
pub fn parse_and_validate_mem_lean_axioms(
    stdout: &str,
    theorem_name: &str,
    expected_nonce: &str,
    expected_stmt_blake3: &str,
) -> Result<Vec<String>, PccElfError> {
    parse_and_validate_mem_lean_axioms_for_mode(
        stdout,
        theorem_name,
        expected_nonce,
        expected_stmt_blake3,
        ProofMode::Bounded,
    )
}

struct LeanMemCheckRequest<'a> {
    lean_source: &'a str,
    proof_dir: &'a Path,
    lean_bin: &'a Path,
    timeout_ms: u64,
    proof_mode: ProofMode,
    cold_verify: bool,
    independent_kernel: bool,
    audit_nonce: &'a str,
    stmt_blake3: &'a str,
    trust: &'a LeanTrustOptions,
}

/// Enforces pre-elaboration memory semantics source-closure pinning BEFORE spawning Lean.
/// - If `--expected-source-closure` is supplied, requires exact match (`E_PCC_SOURCE_CLOSURE_MISMATCH`).
/// - For `ProofMode::RespIndexAvx512`, enforces `PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3`
///   pre-elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`) unless `--allow-unpinned-semantics` is passed.
/// - For `ProofMode::Bounded`, enforces `PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3` pre-elaboration
///   (`E_PCC_SEMANTICS_PIN_MISMATCH`) unless `--allow-unpinned-semantics` or `--allow-unpinned-lean`
///   is passed.
/// - For `Unbounded` / `Avx2Unbounded` / `Avx512Unbounded`, enforces the respective compiled-in
///   `ANCHORED_*_SOURCE_CLOSURE` (`E_PCC_SOURCE_CLOSURE_MISMATCH`) unless `--allow-unpinned-lean`
///   or `--allow-unpinned-semantics` is passed.
fn enforce_mem_source_closure_pin(
    proof_mode: ProofMode,
    semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<bool, PccElfError> {
    if let Some(explicit) = &trust.expected_source_closure {
        let exp = normalize_hash_64_hex(explicit, "--expected-source-closure")?;
        if semantics_blake3 != exp {
            return Err(PccElfError::new(
                "E_PCC_SOURCE_CLOSURE_MISMATCH",
                format!(
                    "Lean memory semantics source closure {} != anchored expected {}",
                    semantics_blake3, exp
                ),
            ));
        }
        return Ok(true);
    }

    if proof_mode == ProofMode::RespIndexAvx512 {
        if !trust.allow_unpinned_semantics {
            if semantics_blake3 != PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3 {
                return Err(PccElfError::new(
                    "E_PCC_SEMANTICS_PIN_MISMATCH",
                    format!(
                        "Lean RESP AVX-512 semantics source closure {} != compiled-in pin {} (pass --allow-unpinned-semantics for downgraded unpinned-dev diagnostics)",
                        semantics_blake3, PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3
                    ),
                ));
            }
            return Ok(true);
        }
        return Ok(false);
    }

    if !trust.allow_unpinned_lean && !trust.allow_unpinned_semantics {
        match proof_mode {
            ProofMode::Bounded => {
                if semantics_blake3 != PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3 {
                    return Err(PccElfError::new(
                        "E_PCC_SEMANTICS_PIN_MISMATCH",
                        format!(
                            "Lean bounded memory semantics source closure {} != compiled-in pin {} (pass --allow-unpinned-semantics for downgraded unpinned-dev diagnostics)",
                            semantics_blake3, PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3
                        ),
                    ));
                }
                return Ok(true);
            }
            ProofMode::Unbounded | ProofMode::Avx2Unbounded | ProofMode::Avx512Unbounded => {
                let expected_closure = match proof_mode {
                    ProofMode::Unbounded => ANCHORED_SOURCE_CLOSURE,
                    ProofMode::Avx2Unbounded => ANCHORED_AVX2_SOURCE_CLOSURE,
                    ProofMode::Avx512Unbounded => ANCHORED_AVX512_SOURCE_CLOSURE,
                    ProofMode::RespIndexAvx512 | ProofMode::Bounded => None,
                };
                if let Some(exp) = expected_closure {
                    if semantics_blake3 != exp {
                        return Err(PccElfError::new(
                            "E_PCC_SOURCE_CLOSURE_MISMATCH",
                            format!(
                                "Lean memory semantics source closure {} != anchored expected {}",
                                semantics_blake3, exp
                            ),
                        ));
                    }
                    return Ok(true);
                }
            }
            ProofMode::RespIndexAvx512 => {}
        }
    }

    Ok(false)
}

fn run_lean_mem_btv_check(req: &LeanMemCheckRequest<'_>) -> Result<LeanCheckResult, PccElfError> {
    let LeanMemCheckRequest {
        lean_source,
        proof_dir,
        lean_bin,
        timeout_ms,
        proof_mode,
        cold_verify,
        independent_kernel,
        audit_nonce,
        stmt_blake3,
        trust,
    } = *req;

    // 1. Hash, path-anchor inside immutable `/nix/store/`, and verify `lean` +
    //    `libleanshared.so` + `libInit_shared.so` BEFORE spawning Lean.
    let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    let verified_lean_bin = verified_tc.lean_bin;
    let lean_binary_sha256 = verified_tc.lean_binary_sha256;
    let libleanshared_sha256 = verified_tc.libleanshared_sha256;
    let libinit_shared_sha256 = verified_tc.libinit_shared_sha256;
    let nix_store_anchored = verified_tc.nix_store_anchored;

    // 1b. If `--independent-kernel` is requested, verify `leanexport`, `nanoda_bin`, and
    //     `leanchecker-paranoid` BEFORE spawning anything!
    let ind_tools_opt = if independent_kernel {
        Some(resolve_and_verify_independent_kernel_tools(
            &verified_lean_bin,
            trust,
        )?)
    } else {
        None
    };

    // 2. Read every `.lean` module in the closure ONCE into memory, compute `semantics_blake3`
    //    strictly from those in-memory bytes (R14 P1 #1 zero-TOCTOU), and enforce anchor
    //    BEFORE elaboration (including RespIndexAvx512!).
    let (module_sources, semantics_blake3) = read_mem_semantics_snapshot(proof_dir, proof_mode)?;
    let source_closure_anchored =
        enforce_mem_source_closure_pin(proof_mode, &semantics_blake3, trust)?;

    let lean_version = query_lean_version(&verified_lean_bin)?;
    let closure_mods = mem_closure_modules(proof_mode);
    let modules: Vec<(&str, PathBuf)> = closure_mods
        .iter()
        .map(|&m| (m, proof_dir.join(format!("{m}.lean"))))
        .collect();
    let cache_prefix = match proof_mode {
        ProofMode::Bounded => "mem-v2",
        ProofMode::Unbounded => "mem-v3-unbounded",
        ProofMode::Avx2Unbounded => "mem-v4-avx2-unbounded",
        ProofMode::Avx512Unbounded => "mem-v5-avx512-unbounded",
        ProofMode::RespIndexAvx512 => "mem-v6-resp-index-avx512",
    };
    // Resolve effective `.olean` BLAKE3 pins: explicit CLI `--expected-olean-blake3` takes
    // precedence; otherwise, for compiled-in anchored closures + pinned Lean 4.35, automatically
    // enforce the compiled-in `.olean` pins by default!
    let effective_olean_pins: BTreeMap<String, String> = if !trust.expected_olean_blake3.is_empty()
    {
        trust.expected_olean_blake3.clone()
    } else if proof_mode == ProofMode::Unbounded
        && !trust.allow_unpinned_lean
        && ANCHORED_SOURCE_CLOSURE == Some(semantics_blake3.as_str())
        && lean_binary_sha256 == noble_pcc::pcc_elf::PINNED_LEAN_435_BINARY_SHA256
    {
        ANCHORED_UNBOUNDED_OLEAN_BLAKE3
            .iter()
            .map(|(m, h)| ((*m).to_string(), (*h).to_string()))
            .collect()
    } else if proof_mode == ProofMode::Avx2Unbounded
        && !trust.allow_unpinned_lean
        && !ANCHORED_AVX2_OLEAN_BLAKE3.is_empty()
        && ANCHORED_AVX2_SOURCE_CLOSURE == Some(semantics_blake3.as_str())
        && lean_binary_sha256 == noble_pcc::pcc_elf::PINNED_LEAN_435_BINARY_SHA256
    {
        ANCHORED_AVX2_OLEAN_BLAKE3
            .iter()
            .map(|(m, h)| ((*m).to_string(), (*h).to_string()))
            .collect()
    } else if proof_mode == ProofMode::Avx512Unbounded
        && !trust.allow_unpinned_lean
        && !ANCHORED_AVX512_OLEAN_BLAKE3.is_empty()
        && ANCHORED_AVX512_SOURCE_CLOSURE == Some(semantics_blake3.as_str())
        && lean_binary_sha256 == noble_pcc::pcc_elf::PINNED_LEAN_435_BINARY_SHA256
    {
        ANCHORED_AVX512_OLEAN_BLAKE3
            .iter()
            .map(|(m, h)| ((*m).to_string(), (*h).to_string()))
            .collect()
    } else {
        BTreeMap::new()
    };

    let olean_dir = ensure_authenticated_oleans(&EnsureOleansRequest {
        cache_prefix,
        modules: &modules,
        module_sources: &module_sources,
        lean_bin: &verified_lean_bin,
        lean_version: &lean_version,
        lean_binary_sha256: &lean_binary_sha256,
        source_blake3_closure: &semantics_blake3,
        expected_olean_blake3: &effective_olean_pins,
        require_pinned_oleans: trust.require_pinned_oleans || !effective_olean_pins.is_empty(),
        allow_unpinned_base_cache: trust.allow_unpinned_base_cache,
        cold_verify,
        compile_timeout_ms: OLEAN_COMPILE_TIMEOUT_MS,
    })?;

    let sandbox = LeanSandbox::create("mem_btv")?;
    // Stage ONLY the enumerated authenticated `.olean` modules into private `0o500` `staged_base/`
    // with fresh consumer `out_olean/` STRICTLY FIRST on `LEAN_PATH` (NEVER raw cache `olean_dir`!).
    olean_dir.stage_into_private_dir(closure_mods, &sandbox.staged_base)?;
    let lean_search_paths = [
        sandbox.out_olean.as_path(),
        sandbox.staged_base.as_path(),
    ];

    let (lean_ms, out_stdout, combined, independent_kernel_recheck) =
        if let Some(ind_tools) = ind_tools_opt {
            // Split consumer module into pure theorem `.olean` (NO `import Lean`!) + audit module
            let (thm_src, audit_src) = split_consumer_lean_for_independent_kernel(lean_source)?;
            let thm_lean = sandbox.root.join("VerifyMemThm.lean");
            let thm_olean = sandbox.out_olean.join("VerifyMemThm.olean");
            let audit_lean = sandbox.root.join("VerifyMemAudit.lean");
            fs::write(&thm_lean, &thm_src).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing VerifyMemThm.lean: {e}"),
                )
            })?;
            set_mode_checked(&thm_lean, 0o400)?;

            // Step 1: Compile consumer theorem module to temp `.olean` inside ephemeral `0700` dir
            let mut compile_cmd = Command::new(&verified_lean_bin);
            compile_cmd
                .arg("-R")
                .arg(&sandbox.root)
                .arg("-o")
                .arg(&thm_olean)
                .arg(&thm_lean);
            apply_scrubbed_lean_env_with_paths(
                &mut compile_cmd,
                &verified_lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_search_paths,
            );
            let compile_out = run_command_with_timeout(compile_cmd, timeout_ms, "lean -o VerifyMemThm.olean")?;
            set_mode_checked(&thm_lean, 0o600)?;
            let compile_combined = format!("{}\n{}", compile_out.stdout, compile_out.stderr);
            if !compile_out.success || compile_out.exit_code != Some(0) {
                return Err(PccElfError::new(
                    "E_PCC_LEAN_FAILED",
                    format!(
                        "pinned Lean kernel rejected `{PCC_MEM_THEOREM_NAME}` during .olean compilation (exit {:?})",
                        compile_out.exit_code
                    ),
                )
                .with_lean_details(compile_out.elapsed_ms, Vec::new(), Some(compile_combined)));
            }

            // Step 2: Run programmatic `CommandElabM` nonce/stmt-bound audit against `VerifyMemThm.olean`
            fs::write(&audit_lean, &audit_src).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing VerifyMemAudit.lean: {e}"),
                )
            })?;
            set_mode_checked(&audit_lean, 0o400)?;
            let mut audit_cmd = Command::new(&verified_lean_bin);
            audit_cmd.arg(&audit_lean);
            apply_scrubbed_lean_env_with_paths(
                &mut audit_cmd,
                &verified_lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_search_paths,
            );
            let audit_out = run_command_with_timeout(audit_cmd, timeout_ms, "lean VerifyMemAudit.lean")?;
            set_mode_checked(&audit_lean, 0o600)?;
            let audit_combined = if audit_out.stderr.is_empty() {
                audit_out.stdout.clone()
            } else if audit_out.stdout.is_empty() {
                audit_out.stderr.clone()
            } else {
                format!("{}\n{}", audit_out.stdout, audit_out.stderr)
            };
            let total_lean_ms = compile_out.elapsed_ms.saturating_add(audit_out.elapsed_ms);
            if !audit_out.success || audit_out.exit_code != Some(0) {
                let first_error_is_forbidden_axiom = audit_combined
                    .lines()
                    .find(|line| line.contains(": error"))
                    .is_some_and(|line| line.contains("E_PCC_FORBIDDEN_AXIOM:"));
                let code = if first_error_is_forbidden_axiom {
                    "E_PCC_FORBIDDEN_AXIOM"
                } else {
                    "E_PCC_LEAN_FAILED"
                };
                return Err(PccElfError::new(
                    code,
                    format!(
                        "pinned Lean audit rejected `{PCC_MEM_THEOREM_NAME}` (exit {:?})",
                        audit_out.exit_code
                    ),
                )
                .with_lean_details(total_lean_ms, Vec::new(), Some(audit_combined)));
            }

            // Step 3: Run pinned `leanchecker-paranoid --fresh --verbose VerifyMemThm` (env_clear!)
            let ind_timeout = timeout_ms.max(DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS);
            let mut lc_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
            lc_cmd.args(["--fresh", "--verbose", "VerifyMemThm"]);
            apply_scrubbed_lean_env_with_paths(
                &mut lc_cmd,
                &verified_lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_search_paths,
            );
            let lc_out = run_command_with_timeout(lc_cmd, ind_timeout, "leanchecker-paranoid")?;
            let leanchecker_paranoid_ms = lc_out.elapsed_ms;
            let lc_combined = format!("{}\n{}", lc_out.stdout, lc_out.stderr);
            if !lc_out.success
                || lc_out.exit_code != Some(0)
                || !lc_out.stdout.contains("replaying VerifyMemThm with --fresh")
            {
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!(
                        "pinned `leanchecker-paranoid --fresh` rejected `VerifyMemThm` (exit {:?})",
                        lc_out.exit_code
                    ),
                )
                .with_lean_details(leanchecker_paranoid_ms, Vec::new(), Some(lc_combined)));
            }

            // Step 4: Run pinned `leanexport VerifyMemThm -- noble_mem_btv_sound` (env_clear!)
            let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
            exp_cmd.args(["VerifyMemThm", "--", PCC_MEM_THEOREM_NAME]);
            apply_scrubbed_lean_env_with_paths(
                &mut exp_cmd,
                &verified_lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_search_paths,
            );
            let exp_out = run_command_with_timeout(exp_cmd, ind_timeout, "leanexport")?;
            let leanexport_ms = exp_out.elapsed_ms;
            if !exp_out.success || exp_out.exit_code != Some(0) || exp_out.stdout.is_empty() {
                let exp_combined = format!("{}\n{}", exp_out.stdout, exp_out.stderr);
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!(
                        "pinned `leanexport` failed exporting `{PCC_MEM_THEOREM_NAME}` (exit {:?})",
                        exp_out.exit_code
                    ),
                )
                .with_lean_details(leanexport_ms, Vec::new(), Some(exp_combined)));
            }
            let export_path = sandbox.root.join("accepted.ndjson");
            fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!("failed writing exported NDJSON `{}`: {e}", export_path.display()),
                )
            })?;
            set_mode_checked(&export_path, 0o400)?;

            // Step 5: Audit exported NDJSON closure in pure safe Rust
            let closure = inspect_lean_export_ndjson(&export_path, PCC_MEM_THEOREM_NAME)?;

            // Step 6: Run pinned independent Rust Lean 4 kernel `nanoda_bin` (env_clear!)
            let (nanoda_declarations_checked, nanoda_ms) = run_nanoda_on_export_file(
                &ind_tools.nanoda_bin,
                &verified_lean_bin,
                &export_path,
                &sandbox,
                ind_timeout,
            )?;
            set_mode_checked(&export_path, 0o600)?;

            let report = IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms,
                nanoda_declarations_checked,
                nanoda_stack_size_bytes: MEM_NANODA_STRICT_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms,
                leanexport_ms,
                exported_bytes: closure.exported_bytes,
                export_blake3: closure.export_blake3,
                export_format_version: closure.format_version,
                axioms: closure.axioms,
                leanexport_sha256: ind_tools.leanexport_sha256,
                nanoda_sha256: ind_tools.nanoda_sha256,
                leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
            };

            (total_lean_ms, audit_out.stdout, audit_combined, Some(report))
        } else {
            let tmp_lean = sandbox.root.join("VerifyMem.lean");
            fs::write(&tmp_lean, lean_source).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing temporary Lean verification module: {e}"),
                )
            })?;
            set_mode_checked(&tmp_lean, 0o400)?;

            let mut cmd = Command::new(&verified_lean_bin);
            cmd.arg(&tmp_lean);
            apply_scrubbed_lean_env_with_paths(
                &mut cmd,
                &verified_lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_search_paths,
            );

            let out = run_command_with_timeout(cmd, timeout_ms, "lean")?;
            let lean_ms = out.elapsed_ms;
            set_mode_checked(&tmp_lean, 0o600)?;

            let combined = if out.stderr.is_empty() {
                out.stdout.clone()
            } else if out.stdout.is_empty() {
                out.stderr.clone()
            } else {
                format!("{}\n{}", out.stdout, out.stderr)
            };

            if !out.success || out.exit_code != Some(0) {
                let first_error_is_forbidden_axiom = combined
                    .lines()
                    .find(|line| line.contains(": error"))
                    .is_some_and(|line| line.contains("E_PCC_FORBIDDEN_AXIOM:"));
                let code = if first_error_is_forbidden_axiom {
                    "E_PCC_FORBIDDEN_AXIOM"
                } else {
                    "E_PCC_LEAN_FAILED"
                };
                return Err(PccElfError::new(
                    code,
                    format!(
                        "pinned Lean kernel rejected `{PCC_MEM_THEOREM_NAME}` (exit {:?})",
                        out.exit_code
                    ),
                )
                .with_lean_details(lean_ms, Vec::new(), Some(combined)));
            }
            (lean_ms, out.stdout, combined, None)
        };

    let axioms = parse_and_validate_mem_lean_axioms_for_mode(
        &out_stdout,
        PCC_MEM_THEOREM_NAME,
        audit_nonce,
        stmt_blake3,
        proof_mode,
    )
    .map_err(|err| {
        let found_axioms = err.axioms.clone();
        err.with_lean_details(lean_ms, found_axioms, Some(combined.clone()))
    })?;
    let axiom_breakdown = classify_mem_axioms(&axioms, PCC_MEM_THEOREM_NAME);

    Ok(LeanCheckResult {
        lean_version,
        lean_binary_sha256,
        libleanshared_sha256,
        libinit_shared_sha256,
        nix_store_anchored,
        semantics_blake3,
        source_closure_anchored,
        olean_manifest_pinned: olean_dir.manifest_pinned,
        base_oleans_authenticated: olean_dir.base_oleans_authenticated,
        olean_module_blake3: olean_dir.module_olean_blake3.clone(),
        lean_ms,
        axioms,
        axiom_breakdown,
        olean_cache_mode: olean_dir.cache_mode.to_string(),
        independent_kernel_recheck,
    })
}

// ============================================================================
// Public Subcommand Entrypoints: `prove-mem-btv` & `verify-mem-pcc`
// ============================================================================

pub fn parse_bounds_csv(raw: &str) -> Result<Vec<u64>, PccElfError> {
    let mut out = Vec::new();
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let v = trimmed.parse::<u64>().map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid bounded length `{trimmed}` in --bounds"),
            )
        })?;
        if v > MAX_MEM_UNROLL as u64 {
            return Err(PccElfError::new(
                "E_PCC_BOUND_TOO_LARGE",
                format!("bounded length {v} exceeds MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"),
            ));
        }
        out.push(v);
    }
    validate_mem_bounded_lengths(&out, true)?;
    Ok(out)
}




pub fn run_prove_mem_btv(args: &ProveMemBtvArgs) -> Result<ProveMemBtvReceipt, PccElfError> {
    validate_carrier_fn_name(&args.fn_name)?;
    // R39-P2-2: Reject non-empty `bounded_lengths` in ANY unbounded mode BEFORE normalization!
    if args.proof_mode.is_unbounded() {
        if !args.bounded_lengths.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!(
                    "unbounded proof mode {:?} for `{}` must have empty bounded_lengths (got {:?})",
                    args.proof_mode, args.fn_name, args.bounded_lengths
                ),
            ));
        }
    } else {
        validate_mem_bounded_lengths(&args.bounded_lengths, false)?;
        if args.max_unroll > MAX_MEM_UNROLL
            || args
                .bounded_lengths
                .iter()
                .any(|&n| n > MAX_MEM_UNROLL as u64)
        {
            return Err(PccElfError::new(
                "E_PCC_BOUND_TOO_LARGE",
                format!(
                    "max_unroll/bounds exceed MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"
                ),
            ));
        }
        if args.fuel == 0 || args.fuel > MAX_MEM_FUEL {
            return Err(PccElfError::new(
                "E_PCC_FUEL_INVALID",
                format!("fuel {} must be in 1..={MAX_MEM_FUEL}", args.fuel),
            ));
        }
    }

    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading ELF {}: {e}", args.elf_path.display()),
        )
    })?;
    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading SSA {}: {e}", args.ssa_path.display()),
        )
    })?;

    // Full GPU-HW-45D loader-view ELF64 extraction & hardening.
    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)?;
    let ssa_fn = parse_pcc_mem_ssa_function(&ssa_source, &args.fn_name)?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let writable_buf_params = ssa_fn.writable_buf_param_names();
    let audit_nonce = generate_audit_nonce_hex()?;

    let (
        schema,
        assurance_tier,
        proof_scope,
        unbounded_loop_spec,
        effective_bounds,
        effective_max_unroll,
        effective_fuel,
        symbolic_step_bound,
        lean_module,
        stmt_blake3,
    ) = match args.proof_mode {
        ProofMode::Bounded => {
            // R39-P2-2: Validate original caller `bounded_lengths` BEFORE any normalization so a
            // loop-free function with non-empty `bounded_lengths` NEVER silently normalizes to `[]`!
            if !ssa_fn.has_loop && !args.bounded_lengths.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "loop-free function `{}` must have empty bounded_lengths (got {:?})",
                        ssa_fn.name, args.bounded_lengths
                    ),
                ));
            }
            let eff_bounds = compute_effective_bounded_lengths(&ssa_fn, &args.bounded_lengths);
            let validated_scope = ValidatedBoundedMemScope::new(&ssa_fn, &eff_bounds, args.max_unroll)?;
            let scope = if ssa_fn.has_loop {
                ProofScope::Bounded {
                    lengths: eff_bounds.clone(),
                }
            } else {
                ProofScope::LoopFree
            };
            let (lm, sb) = render_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &validated_scope,
                args.fuel,
                &audit_nonce,
            )?;
            (
                PCC_MEM_PROOF_SCHEMA.to_string(),
                PCC_MEM_ASSURANCE_TIER.to_string(),
                scope,
                None,
                eff_bounds,
                args.max_unroll,
                args.fuel,
                None,
                lm,
                sb,
            )
        }
        ProofMode::Unbounded => {
            let spec = derive_unbounded_loop_spec(&ssa_fn)?;
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )?;
            (
                PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                PCC_MEM_ASSURANCE_TIER_UNBOUNDED.to_string(),
                scope,
                Some(spec),
                Vec::new(),
                0,
                0,
                ProofMode::Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
                lm,
                sb,
            )
        }
        ProofMode::Avx2Unbounded => {
            let mut spec = derive_unbounded_loop_spec(&ssa_fn)?;
            spec.invariant_kind = PCC_AVX2_UNBOUNDED_INVARIANT_KIND.to_string();
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_avx2_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )?;
            (
                PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                PCC_MEM_ASSURANCE_TIER_AVX2_UNBOUNDED.to_string(),
                scope,
                Some(spec),
                Vec::new(),
                0,
                0,
                ProofMode::Avx2Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
                lm,
                sb,
            )
        }
        ProofMode::Avx512Unbounded => {
            let mut spec = derive_unbounded_loop_spec(&ssa_fn)?;
            spec.invariant_kind = PCC_AVX512_UNBOUNDED_INVARIANT_KIND.to_string();
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_avx512_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )?;
            (
                PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                PCC_MEM_ASSURANCE_TIER_AVX512_UNBOUNDED.to_string(),
                scope,
                Some(spec),
                Vec::new(),
                0,
                0,
                ProofMode::Avx512Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
                lm,
                sb,
            )
        }
        ProofMode::RespIndexAvx512 => {
            let mut spec = derive_unbounded_loop_spec(&ssa_fn)?;
            spec.invariant_kind = PCC_RESP_INDEX_AVX512_INVARIANT_KIND.to_string();
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_resp_index_avx512_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )?;
            (
                PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                PCC_MEM_ASSURANCE_TIER_RESP_INDEX_AVX512.to_string(),
                scope,
                Some(spec),
                Vec::new(),
                0,
                0,
                ProofMode::RespIndexAvx512
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
                lm,
                sb,
            )
        }
    };

    let check = run_lean_mem_btv_check(&LeanMemCheckRequest {
        lean_source: &lean_module,
        proof_dir: &args.proof_dir,
        lean_bin: &args.lean_bin,
        timeout_ms: args.timeout_ms,
        proof_mode: args.proof_mode,
        cold_verify: args.cold_verify,
        independent_kernel: false,
        audit_nonce: &audit_nonce,
        stmt_blake3: &stmt_blake3,
        trust: &args.trust,
    })?;
    let proof_cache_key = compute_proof_cache_key(
        &ssa_blake3,
        &extracted.blake3,
        &check.semantics_blake3,
        &check.lean_version,
    );
    let tcb_disclosure = build_mem_tcb_disclosure(
        &check.lean_version,
        &check.lean_binary_sha256,
        &check.libleanshared_sha256,
        &check.libinit_shared_sha256,
        check.nix_store_anchored,
        check.source_closure_anchored,
        check.olean_manifest_pinned,
        args.cold_verify,
        args.proof_mode.is_unbounded(),
        args.proof_mode == ProofMode::Avx2Unbounded,
        args.proof_mode.requires_avx512bw(),
        false,
    );
    let requires_avx2_popcnt = args.proof_mode.requires_avx2_popcnt();
    let requires_avx512bw = args.proof_mode.requires_avx512bw();

    let note = NoblePccMemProofNote {
        schema: schema.clone(),
        fn_name: args.fn_name.clone(),
        text_bytes_hex: extracted.hex.clone(),
        text_blake3: extracted.blake3.clone(),
        ssa_source,
        ssa_blake3: ssa_blake3.clone(),
        bounded_lengths: effective_bounds.clone(),
        max_unroll: effective_max_unroll,
        fuel: effective_fuel,
        writable_buf_params: writable_buf_params.clone(),
        lean_version: check.lean_version.clone(),
        verified_axioms: check.axioms.clone(),
        proof_cache_key: proof_cache_key.clone(),
        assurance_tier: assurance_tier.clone(),
        frame_condition_proved: true,
        btv_proved: true,
        proof_scope: if schema == PCC_MEM_PROOF_SCHEMA_V3 {
            Some(proof_scope.clone())
        } else {
            None
        },
        unbounded_loop_spec,
        requires_avx2_popcnt: if requires_avx2_popcnt {
            Some(true)
        } else {
            None
        },
        requires_avx512bw: if requires_avx512bw {
            Some(true)
        } else {
            None
        },
    };

    let out_elf_path_str = if let Some(out_path) = &args.out_elf_path {
        let embedded_elf = embed_mem_pcc_note_in_elf(&elf_bytes, &note)?;
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_IO",
                        format!("failed creating output dir {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        fs::write(out_path, &embedded_elf).map_err(|e| {
            PccElfError::new(
                "E_PCC_IO",
                format!("failed writing PCC ELF {}: {e}", out_path.display()),
            )
        })?;
        Some(out_path.display().to_string())
    } else {
        None
    };

    let max_admissible_len_str = proof_scope.max_admissible_len_str();
    Ok(ProveMemBtvReceipt {
        status: "ok".to_string(),
        proved: true,
        schema,
        proof_mode: args.proof_mode,
        proof_scope,
        max_admissible_len_str,
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        out_elf_path: out_elf_path_str,
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        text_bytes_hex: extracted.hex,
        text_blake3: extracted.blake3,
        ssa_blake3,
        semantics_blake3: check.semantics_blake3,
        proof_cache_key,
        assurance_tier,
        bounded_lengths: effective_bounds,
        max_unroll: effective_max_unroll,
        fuel: effective_fuel,
        symbolic_step_bound,
        writable_buf_params,
        frame_condition_proved: true,
        requires_avx2_popcnt,
        requires_avx512bw,
        lean_version: check.lean_version,
        lean_binary_sha256: check.lean_binary_sha256,
        libleanshared_sha256: check.libleanshared_sha256,
        libinit_shared_sha256: check.libinit_shared_sha256,
        nix_store_anchored: check.nix_store_anchored,
        source_closure_anchored: check.source_closure_anchored,
        olean_manifest_pinned: check.olean_manifest_pinned,
        olean_module_blake3: check.olean_module_blake3,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        standard_axioms_count: check.axiom_breakdown.standard_axioms_count,
        consumer_native_axioms_count: check.axiom_breakdown.consumer_native_axioms_count,
        library_native_axioms_count: check.axiom_breakdown.library_native_axioms_count,
        total_axioms_count: check.axiom_breakdown.total_axioms_count,
        audit_nonce,
        stmt_blake3,
        olean_cache_mode: check.olean_cache_mode,
        tcb_disclosure,
        btv_proved: true,
    })
}

fn verify_fail(
    error: PccElfError,
    text_blake3: Option<String>,
    ssa_blake3: Option<String>,
) -> Box<VerifyElfPccFailure> {
    Box::new(VerifyElfPccFailure {
        error,
        text_blake3,
        ssa_blake3,
    })
}

pub fn run_verify_mem_pcc(
    args: &VerifyMemPccArgs,
) -> Result<VerifyMemPccReceipt, Box<VerifyElfPccFailure>> {
    validate_carrier_fn_name(&args.fn_name).map_err(|e| verify_fail(e, None, None))?;
    // R35 P2-2: Reject explicitly empty `Some(vec![])` in the public Rust API immediately BEFORE
    // resolving defaults (keeping default `[0, 1, 2, 4]` strictly for `None`).
    if matches!(args.bounded_lengths.as_deref(), Some([])) {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "verify-mem-pcc bounded_lengths cannot be explicitly empty (`Some(vec![])`); pass `None` to use defaults",
            ),
            None,
            None,
        ));
    }
    if args.expected_ssa_path.as_os_str().is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                "verify-mem-pcc requires a non-empty --expected-ssa path",
            ),
            None,
            None,
        ));
    }

    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        verify_fail(
            PccElfError::new(
                "E_PCC_IO",
                format!("failed reading ELF {}: {e}", args.elf_path.display()),
            ),
            None,
            None,
        )
    })?;
    let expected_ssa = fs::read_to_string(&args.expected_ssa_path).map_err(|e| {
        verify_fail(
            PccElfError::new(
                "E_PCC_IO",
                format!(
                    "failed reading expected SSA {}: {e}",
                    args.expected_ssa_path.display()
                ),
            ),
            None,
            None,
        )
    })?;
    if expected_ssa.trim().is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                format!(
                    "expected SSA file {} is empty",
                    args.expected_ssa_path.display()
                ),
            ),
            None,
            None,
        ));
    }
    if expected_ssa.len() > MAX_PCC_SSA_BYTES {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_SSA_TOO_LARGE",
                format!(
                    "expected SSA ({} bytes) exceeds maximum allowed {MAX_PCC_SSA_BYTES} bytes",
                    expected_ssa.len()
                ),
            ),
            None,
            None,
        ));
    }

    let expected_ssa_blake3 = hash_pcc_ssa_source(&expected_ssa);

    // 1. Independently validate full GPU-HW-45D loader view & extract raw `.text` bytes.
    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)
        .map_err(|e| verify_fail(e, None, Some(expected_ssa_blake3.clone())))?;
    let actual_text_blake3 = extracted.blake3.clone();

    // 2. Read strictly data-only v2/v3 `.note.noble.proof` and fail closed on any tamper/smuggling.
    let note = read_mem_pcc_note_from_elf(&elf_bytes).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    if note.schema != PCC_MEM_PROOF_SCHEMA && note.schema != PCC_MEM_PROOF_SCHEMA_V3 {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!(
                    "unexpected memory proof note schema `{}` (expected `{PCC_MEM_PROOF_SCHEMA}` or `{PCC_MEM_PROOF_SCHEMA_V3}`)",
                    note.schema
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if !note.btv_proved || !note.frame_condition_proved {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_NOT_PROVED",
                "embedded .note.noble.proof reports btv_proved == false or frame_condition_proved == false",
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.fn_name != args.fn_name {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_FN_MISMATCH",
                format!(
                    "note fn_name `{}` does not match requested `--fn {}`",
                    note.fn_name, args.fn_name
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.text_blake3 != actual_text_blake3 || note.text_bytes_hex != extracted.hex {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_TEXT_MISMATCH",
                format!(
                    "loader-view `.text` bytes for `{}` do not match embedded `.note.noble.proof`",
                    args.fn_name
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    let note_ssa_blake3 = hash_pcc_ssa_source(&note.ssa_source);
    if note.ssa_blake3 != note_ssa_blake3
        || note_ssa_blake3 != expected_ssa_blake3
        || note.ssa_source != expected_ssa
    {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_SSA_MISMATCH",
                "embedded `.note.noble.proof` SSA source does not match `--expected-ssa`",
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }

    // 3. Re-parse consumer-supplied `--expected-ssa`, resolve ProofMode & ProofScope, and validate bounds/fuel caps.
    let ssa_fn = parse_pcc_mem_ssa_function(&expected_ssa, &args.fn_name).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;
    let note_mode = match note.schema.as_str() {
        PCC_MEM_PROOF_SCHEMA => {
            if note.proof_scope.is_some() || note.unbounded_loop_spec.is_some() {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_INVALID_CARRIER_SYNTAX",
                        "v2 memory proof note cannot carry v3 proof_scope/unbounded_loop_spec fields",
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            ProofMode::Bounded
        }
        PCC_MEM_PROOF_SCHEMA_V3 => match &note.proof_scope {
            Some(ProofScope::Unbounded {
                max_admissible_len: _,
            }) => {
                if note
                    .unbounded_loop_spec
                    .as_ref()
                    .is_some_and(|s| s.invariant_kind == PCC_RESP_INDEX_AVX512_INVARIANT_KIND)
                {
                    ProofMode::RespIndexAvx512
                } else if note.requires_avx512bw == Some(true)
                    || note
                        .unbounded_loop_spec
                        .as_ref()
                        .is_some_and(|s| s.invariant_kind == PCC_AVX512_UNBOUNDED_INVARIANT_KIND)
                {
                    ProofMode::Avx512Unbounded
                } else if note.requires_avx2_popcnt == Some(true)
                    || note
                        .unbounded_loop_spec
                        .as_ref()
                        .is_some_and(|s| s.invariant_kind == PCC_AVX2_UNBOUNDED_INVARIANT_KIND)
                {
                    ProofMode::Avx2Unbounded
                } else {
                    ProofMode::Unbounded
                }
            }
            Some(ProofScope::Bounded { lengths: _ }) | Some(ProofScope::LoopFree) => {
                ProofMode::Bounded
            }
            None => {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_INVALID_CARRIER_SYNTAX",
                        "v3 `.note.noble.proof` requires explicit `proof_scope`",
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
        },
        other => {
            return Err(verify_fail(
                PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    format!("unexpected memory proof note schema `{other}`"),
                ),
                Some(actual_text_blake3),
                Some(expected_ssa_blake3),
            ));
        }
    };
    let effective_mode = match args.proof_mode {
        Some(ProofMode::RespIndexAvx512) => {
            if note_mode != ProofMode::RespIndexAvx512 {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "verify-mem-pcc requested `--proof-mode resp-index-avx512`, but embedded note `{}` does not claim AVX-512 resp-index scope",
                            note.schema
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            ProofMode::RespIndexAvx512
        }
        Some(ProofMode::Avx512Unbounded) => {
            if note_mode != ProofMode::Avx512Unbounded {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "verify-mem-pcc requested `--proof-mode avx512-unbounded`, but embedded note `{}` does not claim AVX-512 unbounded scope",
                            note.schema
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            ProofMode::Avx512Unbounded
        }
        Some(ProofMode::Avx2Unbounded) => {
            if note_mode != ProofMode::Avx2Unbounded {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "verify-mem-pcc requested `--proof-mode avx2-unbounded`, but embedded note `{}` does not claim AVX2 unbounded scope",
                            note.schema
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            ProofMode::Avx2Unbounded
        }
        Some(ProofMode::Unbounded) => {
            if !note_mode.is_unbounded() {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "verify-mem-pcc requested `--proof-mode unbounded`, but embedded note `{}` only claims bounded scope",
                            note.schema
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            ProofMode::Unbounded
        }
        Some(ProofMode::Bounded) => ProofMode::Bounded,
        None => note_mode,
    };

    let writable_buf_params = ssa_fn.writable_buf_param_names();
    let audit_nonce = generate_audit_nonce_hex().map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    // R38-P2-3 + R39-P2-2: ALWAYS validate the embedded note's original `bounded_lengths` AND any
    // caller override `args.bounded_lengths` independently BEFORE normalization across ALL modes!
    validate_mem_bounded_lengths(&note.bounded_lengths, false).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;
    if !ssa_fn.has_loop && !note.bounded_lengths.is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!(
                    "loop-free function `{}` embedded note must have empty bounded_lengths (got {:?})",
                    ssa_fn.name, note.bounded_lengths
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if (effective_mode.is_unbounded() || note_mode.is_unbounded()) && !note.bounded_lengths.is_empty()
    {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!(
                    "unbounded proof mode {effective_mode:?} for `{}` embedded note must have empty bounded_lengths (got {:?})",
                    ssa_fn.name, note.bounded_lengths
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    // R40-P2 + R41-P2-1: For bounded embedded notes, ALWAYS validate the original note's EFFECTIVE
    // bounded scope (including defaulted `DEFAULT_MEM_BOUNDED_LENGTHS` for an empty looping note!)
    // against `note.max_unroll` via `ValidatedBoundedMemScope::new` BEFORE reading any caller
    // override (`args.bounded_lengths` / `args.max_unroll`), so a caller override can NEVER mask a
    // malformed or self-contradictory note (e.g., `bounded_lengths: [], max_unroll: 2` where the
    // defaulted `[0, 1, 2, 4]` has `4 > 2`).
    if note_mode == ProofMode::Bounded {
        let note_eff_lengths = compute_effective_bounded_lengths(&ssa_fn, &note.bounded_lengths);
        // R43-P2-C: For v3 bounded/loop-free notes, enforce strict fail-closed agreement between
        // `note.proof_scope`, `ssa_fn.has_loop`, `note.bounded_lengths`, `note_eff_lengths`, and
        // `note.max_unroll` BEFORE any caller override (`args.bounded_lengths` / `args.max_unroll`).
        match &note.proof_scope {
            Some(ProofScope::Bounded { lengths }) => {
                if !ssa_fn.has_loop {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                            format!(
                                "loop-free function `{}` embedded note cannot claim proof_scope.Bounded ({lengths:?})",
                                ssa_fn.name
                            ),
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
                validate_mem_bounded_lengths(lengths, true).map_err(|e| {
                    verify_fail(
                        e,
                        Some(actual_text_blake3.clone()),
                        Some(expected_ssa_blake3.clone()),
                    )
                })?;
                if lengths != &note.bounded_lengths || lengths != &note_eff_lengths {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                            format!(
                                "embedded note for `{}` has proof_scope.Bounded lengths ({lengths:?}) disagreeing with bounded_lengths ({:?})",
                                ssa_fn.name, note.bounded_lengths
                            ),
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
                if let Some(&bad_len) = lengths.iter().find(|&&l| l > note.max_unroll as u64) {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                            format!(
                                "embedded note for `{}` has proof_scope.Bounded length {bad_len} exceeding note max_unroll ({})",
                                ssa_fn.name, note.max_unroll
                            ),
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
            }
            Some(ProofScope::LoopFree) => {
                if ssa_fn.has_loop {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_PROOF_SCOPE_MISMATCH",
                            format!(
                                "looping function `{}` embedded note cannot claim proof_scope.LoopFree (expected proof_scope.Bounded)",
                                ssa_fn.name
                            ),
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
                if !note.bounded_lengths.is_empty() {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                            format!(
                                "loop-free function `{}` embedded note with proof_scope.LoopFree must have empty bounded_lengths (got {:?})",
                                ssa_fn.name, note.bounded_lengths
                            ),
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
            }
            Some(ProofScope::Unbounded {
                max_admissible_len: _,
            }) => {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_PROOF_SCOPE_MISMATCH",
                        format!(
                            "bounded note mode for `{}` is incompatible with proof_scope.Unbounded",
                            ssa_fn.name
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            None => {
                if note.schema == PCC_MEM_PROOF_SCHEMA_V3 {
                    return Err(verify_fail(
                        PccElfError::new(
                            "E_PCC_INVALID_CARRIER_SYNTAX",
                            "v3 `.note.noble.proof` requires explicit `proof_scope`",
                        ),
                        Some(actual_text_blake3),
                        Some(expected_ssa_blake3),
                    ));
                }
            }
        }
        if ssa_fn.has_loop {
            if let Some(&bad_len) = note_eff_lengths
                .iter()
                .find(|&&l| l > note.max_unroll as u64)
            {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                        format!(
                            "embedded note for `{}` has effective bounded length {bad_len} exceeding note max_unroll ({})",
                            ssa_fn.name, note.max_unroll
                        ),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
        }
        let _validated_note_scope =
            ValidatedBoundedMemScope::new(&ssa_fn, &note_eff_lengths, note.max_unroll).map_err(
                |e| {
                    verify_fail(
                        e,
                        Some(actual_text_blake3.clone()),
                        Some(expected_ssa_blake3.clone()),
                    )
                },
            )?;
    }
    if let Some(ref caller_bounds) = args.bounded_lengths {
        validate_mem_bounded_lengths(caller_bounds, true).map_err(|e| {
            verify_fail(
                e,
                Some(actual_text_blake3.clone()),
                Some(expected_ssa_blake3.clone()),
            )
        })?;
        if !ssa_fn.has_loop {
            return Err(verify_fail(
                PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "loop-free function `{}` cannot accept non-empty caller bounded_lengths (got {caller_bounds:?})",
                        ssa_fn.name
                    ),
                ),
                Some(actual_text_blake3),
                Some(expected_ssa_blake3),
            ));
        }
        if effective_mode.is_unbounded() {
            return Err(verify_fail(
                PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "unbounded proof mode {effective_mode:?} for `{}` must have empty bounded_lengths (got {caller_bounds:?})",
                        ssa_fn.name
                    ),
                ),
                Some(actual_text_blake3),
                Some(expected_ssa_blake3),
            ));
        }
    }

    // 4. Reconstruct consumer-owned Lean 4.35 theorem and independently re-verify in sandbox.
    //    Bounded mode validates `eff_bounds <= max_unroll`, per-loop bound parameters, and
    //    `fuel in 1..=MAX_MEM_FUEL` BEFORE rendering/elaboration. Unbounded modes prove
    //    symbolic linear fuel formulas and never claim an unused constant `fuel` or `bounded_lengths`.
    let (
        proof_scope,
        assurance_tier,
        lean_module,
        stmt_blake3,
        receipt_bounded_lengths,
        receipt_max_unroll,
        receipt_fuel,
        symbolic_step_bound,
    ) = match effective_mode {
        ProofMode::Bounded => {
            if note.max_unroll > MAX_MEM_UNROLL
                || note.bounded_lengths.iter().any(|&n| n > MAX_MEM_UNROLL as u64)
            {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_BOUND_TOO_LARGE",
                        format!("note unroll/bound exceeds MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            let raw_bounded_lengths = args
                .bounded_lengths
                .clone()
                .unwrap_or_else(|| note.bounded_lengths.clone());
            if raw_bounded_lengths.iter().any(|&n| n > MAX_MEM_UNROLL as u64) {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_BOUND_TOO_LARGE",
                        format!("unroll/bound exceeds MAX_MEM_UNROLL ({MAX_MEM_UNROLL})"),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            let max_unroll = args.max_unroll.unwrap_or(note.max_unroll);
            let fuel = args.fuel.unwrap_or(note.fuel);
            let eff_bounds = compute_effective_bounded_lengths(&ssa_fn, &raw_bounded_lengths);
            let validated_scope =
                ValidatedBoundedMemScope::new(&ssa_fn, &eff_bounds, max_unroll).map_err(|e| {
                    verify_fail(
                        e,
                        Some(actual_text_blake3.clone()),
                        Some(expected_ssa_blake3.clone()),
                    )
                })?;
            if fuel == 0 || fuel > MAX_MEM_FUEL {
                return Err(verify_fail(
                    PccElfError::new(
                        "E_PCC_FUEL_INVALID",
                        format!("fuel {fuel} must be in 1..={MAX_MEM_FUEL}"),
                    ),
                    Some(actual_text_blake3),
                    Some(expected_ssa_blake3),
                ));
            }
            let scope = if ssa_fn.has_loop {
                ProofScope::Bounded {
                    lengths: eff_bounds.clone(),
                }
            } else {
                ProofScope::LoopFree
            };
            let (lm, sb) = render_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &validated_scope,
                fuel,
                &audit_nonce,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            (
                scope,
                PCC_MEM_ASSURANCE_TIER.to_string(),
                lm,
                sb,
                eff_bounds,
                max_unroll,
                fuel,
                None,
            )
        }
        ProofMode::Unbounded => {
            let spec = derive_unbounded_loop_spec(&ssa_fn).map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            validate_unbounded_note_max_admissible_len(
                &note,
                &ssa_fn.name,
                spec.max_admissible_len,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            (
                scope,
                PCC_MEM_ASSURANCE_TIER_UNBOUNDED.to_string(),
                lm,
                sb,
                Vec::new(),
                0,
                0,
                ProofMode::Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
            )
        }
        ProofMode::Avx2Unbounded => {
            let spec = derive_unbounded_loop_spec(&ssa_fn).map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            validate_unbounded_note_max_admissible_len(
                &note,
                &ssa_fn.name,
                spec.max_admissible_len,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_avx2_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            (
                scope,
                PCC_MEM_ASSURANCE_TIER_AVX2_UNBOUNDED.to_string(),
                lm,
                sb,
                Vec::new(),
                0,
                0,
                ProofMode::Avx2Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
            )
        }
        ProofMode::Avx512Unbounded => {
            let spec = derive_unbounded_loop_spec(&ssa_fn).map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            validate_unbounded_note_max_admissible_len(
                &note,
                &ssa_fn.name,
                spec.max_admissible_len,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_avx512_unbounded_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            (
                scope,
                PCC_MEM_ASSURANCE_TIER_AVX512_UNBOUNDED.to_string(),
                lm,
                sb,
                Vec::new(),
                0,
                0,
                ProofMode::Avx512Unbounded
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
            )
        }
        ProofMode::RespIndexAvx512 => {
            let spec = derive_unbounded_loop_spec(&ssa_fn).map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            validate_unbounded_note_max_admissible_len(
                &note,
                &ssa_fn.name,
                spec.max_admissible_len,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            let scope = ProofScope::Unbounded {
                max_admissible_len: spec.max_admissible_len,
            };
            let (lm, sb) = render_resp_index_avx512_mem_btv_lean_module_with_nonce(
                &extracted.bytes,
                &ssa_fn,
                &audit_nonce,
            )
            .map_err(|e| {
                verify_fail(
                    e,
                    Some(actual_text_blake3.clone()),
                    Some(expected_ssa_blake3.clone()),
                )
            })?;
            (
                scope,
                PCC_MEM_ASSURANCE_TIER_RESP_INDEX_AVX512.to_string(),
                lm,
                sb,
                Vec::new(),
                0,
                0,
                ProofMode::RespIndexAvx512
                    .proved_symbolic_step_bound()
                    .map(str::to_string),
            )
        }
    };

    let check = run_lean_mem_btv_check(&LeanMemCheckRequest {
        lean_source: &lean_module,
        proof_dir: &args.proof_dir,
        lean_bin: &args.lean_bin,
        timeout_ms: args.timeout_ms,
        proof_mode: effective_mode,
        cold_verify: args.cold_verify,
        independent_kernel: args.independent_kernel,
        audit_nonce: &audit_nonce,
        stmt_blake3: &stmt_blake3,
        trust: &args.trust,
    })
    .map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    let proof_cache_key = compute_proof_cache_key(
        &expected_ssa_blake3,
        &actual_text_blake3,
        &check.semantics_blake3,
        &check.lean_version,
    );
    let independent_kernel_verified = check
        .independent_kernel_recheck
        .as_ref()
        .is_some_and(|r| r.nanoda_passed && r.leanchecker_paranoid_passed);
    let tcb_disclosure = build_mem_tcb_disclosure(
        &check.lean_version,
        &check.lean_binary_sha256,
        &check.libleanshared_sha256,
        &check.libinit_shared_sha256,
        check.nix_store_anchored,
        check.source_closure_anchored,
        check.olean_manifest_pinned,
        args.cold_verify,
        effective_mode.is_unbounded(),
        effective_mode == ProofMode::Avx2Unbounded,
        effective_mode.requires_avx512bw(),
        independent_kernel_verified,
    );
    let requires_avx2_popcnt = effective_mode.requires_avx2_popcnt();
    let requires_avx512bw = effective_mode.requires_avx512bw();
    let max_admissible_len_str = proof_scope.max_admissible_len_str();

    let trust_model = compute_mem_trust_model(
        &check.semantics_blake3,
        &check.lean_binary_sha256,
        args.independent_kernel,
        check.independent_kernel_recheck.as_ref(),
        check.base_oleans_authenticated,
        &args.trust,
    );

    Ok(VerifyMemPccReceipt {
        status: "verified".to_string(),
        verified: true,
        schema: note.schema,
        proof_mode: effective_mode,
        proof_scope,
        max_admissible_len_str,
        error_code: None,
        error: None,
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        text_bytes_hex: extracted.hex.clone(),
        verified_text_bytes_hex: extracted.hex,
        text_blake3: actual_text_blake3,
        ssa_blake3: expected_ssa_blake3,
        semantics_blake3: check.semantics_blake3,
        proof_cache_key,
        assurance_tier,
        bounded_lengths: receipt_bounded_lengths,
        max_unroll: receipt_max_unroll,
        fuel: receipt_fuel,
        symbolic_step_bound,
        writable_buf_params,
        frame_condition_proved: true,
        requires_avx2_popcnt,
        requires_avx512bw,
        lean_version: check.lean_version,
        lean_binary_sha256: check.lean_binary_sha256,
        libleanshared_sha256: check.libleanshared_sha256,
        libinit_shared_sha256: check.libinit_shared_sha256,
        nix_store_anchored: check.nix_store_anchored,
        source_closure_anchored: check.source_closure_anchored,
        olean_manifest_pinned: check.olean_manifest_pinned,
        olean_module_blake3: check.olean_module_blake3,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        standard_axioms_count: check.axiom_breakdown.standard_axioms_count,
        consumer_native_axioms_count: check.axiom_breakdown.consumer_native_axioms_count,
        library_native_axioms_count: check.axiom_breakdown.library_native_axioms_count,
        total_axioms_count: check.axiom_breakdown.total_axioms_count,
        audit_nonce,
        stmt_blake3,
        olean_cache_mode: check.olean_cache_mode,
        independent_kernel_recheck: check.independent_kernel_recheck,
        tcb_disclosure,
        trust_model,
    })
}

/// Compute the canonical `trust_model` label for `VerifyMemPccReceipt`, unified with
/// `pcc_leaf.rs`, `pcc_linked.rs`, `pcc_store_world.rs`, and `pcc_report.rs` so genuine
/// dual-kernel memory receipts round-trip cleanly into strict coverage reports.
///
/// Requires `base_oleans_authenticated == true` (cold build from pinned in-memory `src_snapshot/`
/// OR complete explicit per-module `--require-pinned-oleans --expected-olean-blake3` digests)
/// AND `!trust.allow_unpinned_base_cache` for ALL modes including `RespIndexAvx512` (R14 P1 #1).
pub fn compute_mem_trust_model(
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    independent_kernel_requested: bool,
    ind_recheck: Option<&IndependentKernelRecheckReport>,
    base_oleans_authenticated: bool,
    trust: &LeanTrustOptions,
) -> String {
    let semantics_pinned = semantics_blake3 == PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3
        || semantics_blake3 == PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3
        || [
            ANCHORED_SOURCE_CLOSURE,
            ANCHORED_AVX2_SOURCE_CLOSURE,
            ANCHORED_AVX512_SOURCE_CLOSURE,
        ]
        .into_iter()
        .flatten()
        .any(|pin| semantics_blake3 == pin);

    if !semantics_pinned
        || !base_oleans_authenticated
        || trust.allow_unpinned_semantics
        || trust.allow_unpinned_lean
        || trust.allow_unpinned_base_cache
        || lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256
    {
        return "unpinned-dev".to_string();
    }

    let ind_pinned_passed = independent_kernel_requested
        && ind_recheck.is_some_and(|r| {
            r.nanoda_passed
                && r.leanchecker_paranoid_passed
                && r.nanoda_declarations_checked > 0
                && r.nanoda_stack_size_bytes == REQUIRED_NANODA_STACK_BYTES
                && r.leanexport_sha256 == PINNED_LEANEXPORT_435_SHA256
                && r.nanoda_sha256 == PINNED_NANODA_435_SHA256
                && r.leanchecker_paranoid_sha256 == PINNED_LEANCHECKER_PARANOID_435_SHA256
        });

    if ind_pinned_passed {
        "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
    } else if independent_kernel_requested {
        "unpinned-dev".to_string()
    } else {
        "lean4.35-only".to_string()
    }
}

pub fn default_mem_proof_dir() -> PathBuf {
    PathBuf::from(DEFAULT_PROOF_DIR)
}

pub fn default_mem_lean_bin() -> PathBuf {
    PathBuf::from(DEFAULT_LEAN_BIN)
}


#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::{current_effective_uid, hash_pcc_text_bytes};
use crate::pcc_legacy_runner::{verify_private_cache_dir};
use crate::pcc_elf_btv::{
    PCC_OLEAN_MANIFEST_SCHEMA,
};
    use crate::pcc_elf_btv::{verify_authenticated_olean_entry, OleanCacheManifest};

    #[test]
    fn parse_and_emit_resp_sigil_loop_and_frame_condition() {
        let src = r#"
fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %hit = i64.or %is_bulk, %is_simple
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let parsed = parse_pcc_mem_ssa_function(src, "resp_sigil_scan").unwrap();
        assert_eq!(parsed.params.len(), 3);
        assert_eq!(parsed.params[0].kind, PccMemParamKind::BufU8);
        assert!(parsed.params[0].read);
        assert!(!parsed.params[0].written);
        assert_eq!(parsed.params[1].kind, PccMemParamKind::BufWord64);
        assert!(parsed.params[1].written);
        assert_eq!(parsed.params[1].max_const_elem_idx, Some(0));
        assert!(parsed.has_loop);
        assert_eq!(parsed.loop_bound_param, Some(2));
        assert_eq!(parsed.writable_buf_param_names(), vec!["%out_stats"]);

        let lean_prog = emit_lean_mem_program(&parsed, 8);
        assert!(lean_prog.contains("NobleMemSem.MemProgram"));
        assert!(lean_prog.contains(".forLoop"));
        assert!(lean_prog.contains(".bufLoadU8"));
        assert!(lean_prog.contains(".bufStore"));

        let (readable, writable) = derive_frame_ranges_lean(&parsed, Some(4)).unwrap();
        assert_eq!(readable, vec!["(init.rdi, 4#64)"]);
        assert_eq!(writable, vec!["(init.rsi, 8#64)"]);

        let nonce = "0123456789abcdef0123456789abcdef";
        let scope = ValidatedBoundedMemScope::new(&parsed, &[0, 1, 2], 4).unwrap();
        let (lean_mod, stmt_blake3) =
            render_mem_btv_lean_module_with_nonce(&[0xc3], &scope, 256, nonce).unwrap();
        assert!(lean_mod.contains("import NobleMemSem"));
        assert!(lean_mod.contains("import X86_64MemSem"));
        assert!(lean_mod.contains("NobleMemSem.noWrapB"));
        assert!(lean_mod.contains("NobleMemSem.rangesDisjointB"));
        assert!(lean_mod.contains("NobleMemSem.noWrapB (init.rsp0, 8#64) = true"));
        assert!(lean_mod.contains("NobleMemSem.rangesDisjointB (init.rsp0, 8#64) (init.rsi, 8#64) = true"));
        assert!(lean_mod.contains("X86_64MemSem.memAbiRefinesStackAware"));
        assert!(lean_mod.contains("noble_mem_btv_stack_aware"));
        assert!(lean_mod.contains("Lean.collectAxioms"));
        assert!(lean_mod.contains(&format!("NOBLE_PCC_AUDIT_OK:{nonce}:{stmt_blake3}:[")));
        // Ensure NO loose `startsWith "NobleMemSem."` prefix matching remains!
        assert!(!lean_mod.contains("isBvNative \"NobleMemSem.\""));
        assert!(!lean_mod.contains("isBvNative \"X86_64MemSem.\""));

        // Unbounded Lean module emission (`X86_64LoopInv.memAbiRefinesUnboundedStackAware`, R38-P1-1)
        let (unbounded_mod, u_stmt_blake3) =
            render_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &parsed, nonce).unwrap();
        assert!(unbounded_mod.contains("import X86_64LoopInv"));
        assert!(unbounded_mod.contains("X86_64LoopInv.memAbiRefinesUnboundedStackAware"));
        assert!(unbounded_mod.contains("X86_64LoopInv.memAbiRefinesUnboundedProg"));
        assert!(unbounded_mod.contains("X86_64LoopInv.memAbiRefinesUnbounded_to_stackAware hRef rfl"));
        assert!(unbounded_mod.contains("8#64 0 (X86_64LoopInv.linearFuel 32 64)"));
        assert!(unbounded_mod.contains("NobleMemSem.noWrapB (init.rsp0 - 0#64, 8#64) = true"));
        assert!(unbounded_mod.contains(
            "NobleMemSem.rangesDisjointB (init.rsp0 - 0#64, 8#64) (init.rsi, 8#64) = true"
        ));
        assert!(unbounded_mod.contains("unbounded_loop_btv_prove"));
        assert!(unbounded_mod.contains(&format!("NOBLE_PCC_AUDIT_OK:{nonce}:{u_stmt_blake3}:[")));
    }

    #[test]
    fn parse_slice_views_and_for_loop() {
        let src = r#"
fn slice_copy_u8(buf.u8 %src, buf.u8 %dst, %n: i64) -> i64 {
  %in_s = slice.view.u8 %src, 0, %n
  %out_s = slice.view.u8 %dst, 0, %n
  for %i = 0 .. %n {
    %b = slice.load.u8 %in_s, %i
    slice.store.u8 %out_s, %i, %b
  }
  ret %n
}
"#;
        let parsed = parse_pcc_mem_ssa_function(src, "slice_copy_u8").unwrap();
        assert_eq!(parsed.writable_buf_param_names(), vec!["%dst"]);
        let lean_prog = emit_lean_mem_program(&parsed, 4);
        assert!(lean_prog.contains(".sliceLoadU8"));
        assert!(lean_prog.contains(".sliceStoreU8"));
        assert!(lean_prog.contains(".forLoop"));
    }

    #[test]
    fn data_only_v2_and_v3_notes_reject_tactic_smuggling_bad_grammar_and_oversize() {
        let valid_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "resp_sigil_scan".to_string(),
            text_bytes_hex: "c3".to_string(),
            text_blake3: hash_pcc_text_bytes(&[0xc3]),
            ssa_source: "fn resp_sigil_scan(buf.u8 %in, buf %out, %n: i64) -> i64 { ret 0 }"
                .to_string(),
            ssa_blake3: hash_pcc_ssa_source(
                "fn resp_sigil_scan(buf.u8 %in, buf %out, %n: i64) -> i64 { ret 0 }",
            ),
            bounded_lengths: vec![0, 1, 2, 4],
            max_unroll: 8,
            fuel: 512,
            writable_buf_params: vec!["%out".to_string()],
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: vec!["propext".to_string()],
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let encoded = encode_mem_pcc_note_payload(&valid_note).unwrap();
        let decoded = parse_mem_pcc_note_payload(&encoded).unwrap();
        assert_eq!(decoded, valid_note);

        // v3 note with Unbounded ProofScope + UnboundedLoopSpec roundtrips cleanly
        let mut v3_note = valid_note.clone();
        v3_note.schema = PCC_MEM_PROOF_SCHEMA_V3.to_string();
        v3_note.bounded_lengths = Vec::new();
        v3_note.proof_scope = Some(ProofScope::default_unbounded());
        v3_note.unbounded_loop_spec = Some(UnboundedLoopSpec {
            loop_bound_param: "%n".to_string(),
            max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            max_admissible_len_str: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
            writable_words: 1,
            invariant_kind: PCC_UNBOUNDED_INVARIANT_KIND.to_string(),
        });
        let enc_v3 = encode_mem_pcc_note_payload(&v3_note).unwrap();
        let dec_v3 = parse_mem_pcc_note_payload(&enc_v3).unwrap();
        assert_eq!(dec_v3, v3_note);

        // Bad carrier grammar (injection in fn_name) MUST fail with E_PCC_INVALID_CARRIER_SYNTAX
        let mut bad_fn = valid_note.clone();
        bad_fn.fn_name = "foo; sorry".to_string();
        let bad_fn_err = encode_mem_pcc_note_payload(&bad_fn).unwrap_err();
        assert_eq!(bad_fn_err.code, "E_PCC_INVALID_CARRIER_SYNTAX");

        // Bad carrier grammar (non-hex bytes)
        let mut bad_hex = valid_note.clone();
        bad_hex.text_bytes_hex = "ZZ".to_string();
        assert_eq!(
            encode_mem_pcc_note_payload(&bad_hex).unwrap_err().code,
            "E_PCC_INVALID_CARRIER_SYNTAX"
        );

        // Craft raw ELF note with smuggled `lean_proof_tactic`
        let make_raw_note = |json_str: &str| -> Vec<u8> {
            let owner = b"NOBLE\0";
            let mut desc = json_str.as_bytes().to_vec();
            desc.push(0);
            let mut out = Vec::new();
            out.extend_from_slice(&(owner.len() as u32).to_le_bytes());
            out.extend_from_slice(&(desc.len() as u32).to_le_bytes());
            out.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
            out.extend_from_slice(owner);
            while out.len() % 4 != 0 {
                out.push(0);
            }
            out.extend_from_slice(&desc);
            while out.len() % 4 != 0 {
                out.push(0);
            }
            out
        };

        let smuggled = make_raw_note(
            r#"{"schema":"noble-pcc-mem-btv/v2","lean_proof_tactic":"sorry","fn_name":"f"}"#,
        );
        let err = parse_mem_pcc_note_payload(&smuggled).unwrap_err();
        assert_eq!(err.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");

        let legacy = make_raw_note(r#"{"schema":"noble-pcc-mem-btv/v1","fn_name":"f"}"#);
        let err2 = parse_mem_pcc_note_payload(&legacy).unwrap_err();
        assert_eq!(err2.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");

        let unknown_key =
            make_raw_note(r#"{"schema":"noble-pcc-mem-btv/v3","evil_field":1,"fn_name":"f"}"#);
        let err3 = parse_mem_pcc_note_payload(&unknown_key).unwrap_err();
        assert_eq!(err3.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");

        let huge = vec![0u8; MAX_PCC_NOTE_BYTES + 1];
        let err4 = parse_mem_pcc_note_payload(&huge).unwrap_err();
        assert_eq!(err4.code, "E_PCC_NOTE_TOO_LARGE");
    }

    #[test]
    fn exact_axiom_allowlist_and_nonce_bound_audit_sentinel_fail_closed() {
        let nonce = "aabbccddeeff00112233445566778899";
        let stmt = "11".repeat(32);

        // Allowed standard + strict consumer ax_<d>_<d> in Unbounded mode (ZERO library native axioms!)
        let ok_unbounded = format!(
            "NOBLE_PCC_AUDIT_OK:{nonce}:{stmt}:[propext,Classical.choice,Quot.sound,noble_mem_btv_sound._native.bv_decide.ax_1_5]\n"
        );
        let axs_u = parse_and_validate_mem_lean_axioms_for_mode(
            &ok_unbounded,
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
            ProofMode::Unbounded,
        )
        .unwrap();
        assert_eq!(axs_u.len(), 4);
        let brk = classify_mem_axioms(&axs_u, PCC_MEM_THEOREM_NAME);
        assert_eq!(brk.standard_axioms_count, 3);
        assert_eq!(brk.consumer_native_axioms_count, 1);
        assert_eq!(brk.library_native_axioms_count, 0);
        assert_eq!(brk.total_axioms_count, 4);

        // Library native axiom MUST be REJECTED in Unbounded mode (`E_PCC_FORBIDDEN_AXIOM`)!
        let lib_ax_out = format!(
            "NOBLE_PCC_AUDIT_OK:{nonce}:{stmt}:[propext,Classical.choice,Quot.sound,noble_mem_btv_sound._native.bv_decide.ax_1_5,_private.NobleMemSem.0.NobleMemSem.span_byte_inRange_8._native.bv_decide.ax_1_40]\n"
        );
        let err_lib_u = parse_and_validate_mem_lean_axioms_for_mode(
            &lib_ax_out,
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
            ProofMode::Unbounded,
        )
        .unwrap_err();
        assert_eq!(err_lib_u.code, "E_PCC_FORBIDDEN_AXIOM");

        // Legacy bounded compatibility still parses ALLOWED_MEM_LIBRARY_AXIOMS
        let axs = parse_and_validate_mem_lean_axioms(
            &lib_ax_out,
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
        )
        .unwrap();
        assert_eq!(axs.len(), 5);

        // Wrong nonce MUST fail closed with E_PCC_AUDIT_NONCE_MISMATCH
        let bad_nonce_out = format!("NOBLE_PCC_AUDIT_OK:deadbeef:{stmt}:[propext]\n");
        let e1 = parse_and_validate_mem_lean_axioms(
            &bad_nonce_out,
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
        )
        .unwrap_err();
        assert_eq!(e1.code, "E_PCC_AUDIT_NONCE_MISMATCH");

        // Wrong stmt_blake3 MUST fail closed with E_PCC_AUDIT_NONCE_MISMATCH
        let bad_stmt_out = format!("NOBLE_PCC_AUDIT_OK:{nonce}:{}:[propext]\n", "22".repeat(32));
        let e2 = parse_and_validate_mem_lean_axioms(
            &bad_stmt_out,
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
        )
        .unwrap_err();
        assert_eq!(e2.code, "E_PCC_AUDIT_NONCE_MISMATCH");

        // Missing sentinel MUST fail closed with E_PCC_MISSING_AUDIT_SENTINEL
        let e3 = parse_and_validate_mem_lean_axioms(
            "some unrelated output\n",
            PCC_MEM_THEOREM_NAME,
            nonce,
            &stmt,
        )
        .unwrap_err();
        assert_eq!(e3.code, "E_PCC_MISSING_AUDIT_SENTINEL");

        // Unlisted NobleMemSem / X86_64MemSem / X86_64LoopInv / sorryAx / malformed consumer axiom MUST fail closed!
        for evil in [
            "sorryAx",
            "Lean.ofReduceBool",
            "NobleMemSem.backdoor",
            "NobleMemSem.evil._native.bv_decide.ax_1_5",
            "X86_64MemSem.fake._native.bv_decide.ax_1_5",
            "X86_64LoopInv.unlisted._native.bv_decide.ax_1_5",
            "noble_mem_btv_sound._native.bv_decide.evil",
            "noble_mem_btv_sound._native.bv_decide.ax_1_foo",
            "noble_mem_btv_sound._native.bv_decide.ax_1_2_3",
        ] {
            let evil_out = format!("NOBLE_PCC_AUDIT_OK:{nonce}:{stmt}:[propext,{evil}]\n");
            let e = parse_and_validate_mem_lean_axioms(
                &evil_out,
                PCC_MEM_THEOREM_NAME,
                nonce,
                &stmt,
            )
            .unwrap_err();
            assert_eq!(
                e.code, "E_PCC_FORBIDDEN_AXIOM",
                "expected E_PCC_FORBIDDEN_AXIOM for `{evil}`"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn olean_cache_rejects_tampering_insecure_perms_and_symlinks() {
        let uid = current_effective_uid().unwrap();
        let seq = MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "noble_pcc_cache_unit_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        set_mode(&root, 0o700);
        verify_private_cache_dir(&root, uid).unwrap();

        // World-writable (0777) cache dir MUST fail closed with E_PCC_CACHE_INSECURE_PERMS!
        let bad_perms = root.join("insecure_0777");
        fs::create_dir_all(&bad_perms).unwrap();
        set_mode(&bad_perms, 0o777);
        let err_perms = verify_private_cache_dir(&bad_perms, uid).unwrap_err();
        assert_eq!(err_perms.code, "E_PCC_CACHE_INSECURE_PERMS");

        // Symlinked cache dir MUST fail closed with E_PCC_CACHE_SYMLINK_FORBIDDEN!
        let real_target = root.join("real_0700");
        fs::create_dir_all(&real_target).unwrap();
        set_mode(&real_target, 0o700);
        let link_dir = root.join("symlink_dir");
        std::os::unix::fs::symlink(&real_target, &link_dir).unwrap();
        let err_sym = verify_private_cache_dir(&link_dir, uid).unwrap_err();
        assert_eq!(err_sym.code, "E_PCC_CACHE_SYMLINK_FORBIDDEN");

        // Valid BLAKE3-authenticated .olean cache entry passes; 1-byte flip fails with E_PCC_OLEAN_CACHE_TAMPERED!
        let entry = root.join("entry_0700");
        fs::create_dir_all(&entry).unwrap();
        set_mode(&entry, 0o700);
        let olean_path = entry.join("NobleMemSem.olean");
        let olean_bytes = b"FAKE_OLEAN_PAYLOAD_FOR_BLAKE3_AUTH_TEST";
        fs::write(&olean_path, olean_bytes).unwrap();
        set_mode(&olean_path, 0o600);
        let mut hashes = BTreeMap::new();
        hashes.insert(
            "NobleMemSem".to_string(),
            blake3::hash(olean_bytes).to_hex().to_string(),
        );
        let manifest = OleanCacheManifest {
            schema: PCC_OLEAN_MANIFEST_SCHEMA.to_string(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: "bb".repeat(32),
            source_blake3_closure: "aa".repeat(32),
            module_olean_blake3: hashes.clone(),
        };
        let manifest_path = entry.join("manifest.json");
        fs::write(&manifest_path, serde_json::to_vec(&manifest).unwrap()).unwrap();
        set_mode(&manifest_path, 0o600);

        let mods = vec![("NobleMemSem", PathBuf::from("NobleMemSem.lean"))];
        let empty_pins = BTreeMap::new();
        verify_authenticated_olean_entry(
            &entry,
            uid,
            "Lean 4.35.0",
            &"bb".repeat(32),
            &"aa".repeat(32),
            &mods,
            &hashes,
            true,
        )
        .unwrap();

        // Tamper 1 byte in cached .olean -> MUST fail closed with E_PCC_OLEAN_CACHE_TAMPERED!
        let mut tampered = olean_bytes.to_vec();
        tampered[0] ^= 0x01;
        fs::write(&olean_path, &tampered).unwrap();
        let err_tamper = verify_authenticated_olean_entry(
            &entry,
            uid,
            "Lean 4.35.0",
            &"bb".repeat(32),
            &"aa".repeat(32),
            &mods,
            &empty_pins,
            false,
        )
        .unwrap_err();
        assert_eq!(err_tamper.code, "E_PCC_OLEAN_CACHE_TAMPERED");

        // Same-UID attacker co-edits BOTH .olean AND manifest.json to match -> MUST fail closed
        // with E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED when pinned!
        let mut forged_hashes = BTreeMap::new();
        forged_hashes.insert(
            "NobleMemSem".to_string(),
            blake3::hash(&tampered).to_hex().to_string(),
        );
        let forged_manifest = OleanCacheManifest {
            schema: PCC_OLEAN_MANIFEST_SCHEMA.to_string(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: "bb".repeat(32),
            source_blake3_closure: "aa".repeat(32),
            module_olean_blake3: forged_hashes,
        };
        fs::write(&manifest_path, serde_json::to_vec(&forged_manifest).unwrap()).unwrap();
        set_mode(&manifest_path, 0o600);
        let err_forged = verify_authenticated_olean_entry(
            &entry,
            uid,
            "Lean 4.35.0",
            &"bb".repeat(32),
            &"aa".repeat(32),
            &mods,
            &hashes,
            true,
        )
        .unwrap_err();
        assert_eq!(err_forged.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn hw51_avx512_mode_split_and_ndjson_export_audit_fail_closed() {
        assert_eq!(
            ProofMode::parse_cli("avx512-unbounded").unwrap(),
            ProofMode::Avx512Unbounded
        );
        assert!(ProofMode::Avx512Unbounded.is_unbounded());
        assert!(ProofMode::Avx512Unbounded.requires_avx512bw());
        assert!(ProofMode::Avx512Unbounded.requires_avx2_popcnt());
        assert!(ProofMode::Avx512Unbounded.is_pure_kernel_simd());

        // Strictly zero native axioms in Avx512Unbounded
        assert!(is_allowed_mem_btv_axiom_for_mode(
            "propext",
            PCC_MEM_THEOREM_NAME,
            ProofMode::Avx512Unbounded
        ));
        assert!(!is_allowed_mem_btv_axiom_for_mode(
            "noble_mem_btv_sound._native.bv_decide.ax_1_5",
            PCC_MEM_THEOREM_NAME,
            ProofMode::Avx512Unbounded
        ));
        assert!(!is_allowed_mem_btv_axiom_for_mode(
            "sorryAx",
            PCC_MEM_THEOREM_NAME,
            ProofMode::Avx512Unbounded
        ));

        // Consumer Lean split removes `import Lean` from VerifyMemThm and imports VerifyMemThm in Audit
        let sample = "import Lean\nimport X86_64Avx2Sem\n\ntheorem noble_mem_btv_sound : True := trivial\n\nsection NobleMemPccAudit\n#eval ()\nend NobleMemPccAudit\n";
        let (thm_src, audit_src) = split_consumer_lean_for_independent_kernel(sample).unwrap();
        assert!(!thm_src.contains("import Lean"));
        assert!(thm_src.contains("import X86_64Avx2Sem"));
        assert!(thm_src.contains("theorem noble_mem_btv_sound"));
        assert!(!thm_src.contains("NobleMemPccAudit"));
        assert!(audit_src.contains("import Lean"));
        assert!(audit_src.contains("import VerifyMemThm"));
        assert!(audit_src.contains("section NobleMemPccAudit"));

        // Export NDJSON closure auditor accepts valid theorem + standard axioms, rejects sorryAx/missing theorem
        let tmp = std::env::temp_dir().join(format!(
            "noble_ndjson_audit_{}_{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let good_path = tmp.join("good.ndjson");
        fs::write(
            &good_path,
            concat!(
                "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"noble_mem_btv_sound\"}}\n",
                "{\"axiom\":{\"name\":1}}\n",
                "{\"thm\":{\"name\":2}}\n"
            ),
        )
        .unwrap();
        let ok = inspect_lean_export_ndjson(&good_path, "noble_mem_btv_sound").unwrap();
        assert_eq!(ok.format_version, "3.1.0");
        assert_eq!(ok.axioms, vec!["propext".to_string()]);

        let bad_ax_path = tmp.join("bad_ax.ndjson");
        fs::write(
            &bad_ax_path,
            concat!(
                "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"noble_mem_btv_sound\"}}\n",
                "{\"axiom\":{\"name\":1}}\n",
                "{\"thm\":{\"name\":2}}\n"
            ),
        )
        .unwrap();
        assert_eq!(
            inspect_lean_export_ndjson(&bad_ax_path, "noble_mem_btv_sound")
                .unwrap_err()
                .code,
            "E_PCC_INDEPENDENT_KERNEL_FAILED"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn hw54_nanoda_semantic_negative_controls_reject_valid_ndjson() {
        let lean_dir = PathBuf::from(
            "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0",
        );
        let lean_bin = lean_dir.join("bin/lean");
        let leanexport_bin = lean_dir.join("bin/leanexport");
        if !lean_bin.exists() || !leanexport_bin.exists() {
            return;
        }
        let tmp = std::env::temp_dir().join(format!(
            "noble_nanoda_sem_ctrl_{}_{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();

        let lean_bin_dir = lean_dir.join("bin");
        let run_lean_cmd = |bin: &Path, args: &[&str]| {
            Command::new(bin)
                .args(args)
                .env("LEAN_SYSROOT", &lean_dir)
                .env("LEAN_PATH", &tmp)
                .env(
                    "PATH",
                    format!(
                        "{}:{}",
                        lean_bin_dir.display(),
                        std::env::var("PATH").unwrap_or_default()
                    ),
                )
                .output()
                .expect("spawn lean tool")
        };

        // Control A: 100% syntactically valid NDJSON with an unauthorized extra axiom!
        let ax_lean = tmp.join("AxNeg.lean");
        let ax_olean = tmp.join("AxNeg.olean");
        fs::write(
            &ax_lean,
            "axiom noble_unauthorized_backdoor : False\ntheorem noble_mem_btv_sound : 1 = 2 := False.elim noble_unauthorized_backdoor\n",
        )
        .unwrap();
        let comp_a = run_lean_cmd(
            &lean_bin,
            &[
                "-R",
                tmp.to_str().unwrap(),
                "-o",
                ax_olean.to_str().unwrap(),
                ax_lean.to_str().unwrap(),
            ],
        );
        assert!(comp_a.status.success(), "AxNeg compile failed");
        let exp_a = run_lean_cmd(&leanexport_bin, &["AxNeg", "--", "noble_mem_btv_sound"]);
        assert!(exp_a.status.success(), "AxNeg export failed");
        let ax_ndjson = tmp.join("ax_neg.ndjson");
        fs::write(&ax_ndjson, &exp_a.stdout).unwrap();

        let err_a = run_verify_nanoda_export(
            &ax_ndjson,
            "noble_mem_btv_sound",
            &lean_bin,
            30_000,
            &LeanTrustOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err_a.code, "E_PCC_INDEPENDENT_KERNEL_FAILED");
        assert!(
            err_a
                .lean_output
                .as_deref()
                .unwrap_or("")
                .contains("unpermitted axiom"),
            "expected nanoda unpermitted axiom rejection, got: {:?}",
            err_a.lean_output
        );

        // Control B: 100% syntactically valid NDJSON with a semantic type error (proof term
        // `True.intro : True` swapped into `theorem noble_mem_btv_sound : 1 = 1`)!
        let ty_lean = tmp.join("TyNeg.lean");
        let ty_olean = tmp.join("TyNeg.olean");
        fs::write(
            &ty_lean,
            "theorem helper_true : True := True.intro\ntheorem noble_mem_btv_sound : 1 = 1 := rfl\n",
        )
        .unwrap();
        let comp_b = run_lean_cmd(
            &lean_bin,
            &[
                "-R",
                tmp.to_str().unwrap(),
                "-o",
                ty_olean.to_str().unwrap(),
                ty_lean.to_str().unwrap(),
            ],
        );
        assert!(comp_b.status.success(), "TyNeg compile failed");
        let exp_b = run_lean_cmd(
            &leanexport_bin,
            &["TyNeg", "--", "helper_true", "noble_mem_btv_sound"],
        );
        assert!(exp_b.status.success(), "TyNeg export failed");

        let raw_b = String::from_utf8(exp_b.stdout).unwrap();
        let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
        let mut helper_val_id: Option<u64> = None;
        let mut mutated_lines = Vec::new();
        for line in raw_b.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let mut obj: serde_json::Value = serde_json::from_str(trimmed).unwrap();
            if let Some(idx) = obj.get("in").and_then(|v| v.as_u64()) {
                if let Some(part) = obj.get("str") {
                    let pre_id = part.get("pre").and_then(|v| v.as_u64()).unwrap_or(0);
                    let tail = part.get("str").and_then(|v| v.as_str()).unwrap_or("");
                    let prefix = names.get(&pre_id).cloned().unwrap_or_default();
                    let full = if prefix.is_empty() {
                        tail.to_string()
                    } else {
                        format!("{prefix}.{tail}")
                    };
                    names.insert(idx, full);
                }
            }
            if let Some(thm) = obj.get_mut("thm") {
                if let Some(nid) = thm.get("name").and_then(|v| v.as_u64()) {
                    match names.get(&nid).map(String::as_str) {
                        Some("helper_true") => {
                            helper_val_id = thm.get("value").and_then(|v| v.as_u64());
                        }
                        Some("noble_mem_btv_sound") => {
                            let hval = helper_val_id.expect("helper_true must precede theorem");
                            thm["value"] = serde_json::json!(hval);
                        }
                        _ => {}
                    }
                }
            }
            mutated_lines.push(serde_json::to_string(&obj).unwrap());
        }
        let ty_ndjson = tmp.join("ty_neg.ndjson");
        fs::write(&ty_ndjson, mutated_lines.join("\n") + "\n").unwrap();

        let err_b = run_verify_nanoda_export(
            &ty_ndjson,
            "noble_mem_btv_sound",
            &lean_bin,
            30_000,
            &LeanTrustOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err_b.code, "E_PCC_INDEPENDENT_KERNEL_FAILED");
        assert!(
            err_b
                .lean_output
                .as_deref()
                .unwrap_or("")
                .contains("def_eq"),
            "expected nanoda typechecker def_eq failure, got: {:?}",
            err_b.lean_output
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn anchored_mem_source_closures_match_head() {
        let proof_dir =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        let unbounded = compute_mem_semantics_blake3_for_mode(&proof_dir, ProofMode::Unbounded)
            .expect("compute Unbounded closure");
        assert_eq!(
            ANCHORED_SOURCE_CLOSURE,
            Some(unbounded.as_str()),
            "ANCHORED_SOURCE_CLOSURE out of sync with HEAD"
        );
        let avx2 = compute_mem_semantics_blake3_for_mode(&proof_dir, ProofMode::Avx2Unbounded)
            .expect("compute Avx2Unbounded closure");
        assert_eq!(
            ANCHORED_AVX2_SOURCE_CLOSURE,
            Some(avx2.as_str()),
            "ANCHORED_AVX2_SOURCE_CLOSURE out of sync with HEAD"
        );
        let avx512 = compute_mem_semantics_blake3_for_mode(&proof_dir, ProofMode::Avx512Unbounded)
            .expect("compute Avx512Unbounded closure");
        assert_eq!(
            ANCHORED_AVX512_SOURCE_CLOSURE,
            Some(avx512.as_str()),
            "ANCHORED_AVX512_SOURCE_CLOSURE out of sync with HEAD"
        );
        let (_, bounded) = read_mem_semantics_snapshot(&proof_dir, ProofMode::Bounded)
            .expect("compute Bounded closure snapshot");
        assert_eq!(
            bounded, PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            "PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3 out of sync with HEAD"
        );
        assert_eq!(MEM_NANODA_STRICT_STACK_BYTES, 8_388_608);
    }

    #[test]
    fn mem_trust_model_emits_canonical_strict_string_for_pcc_report_roundtrip() {
        let pinned_sem = ANCHORED_SOURCE_CLOSURE.expect("anchored source closure");
        let default_trust = LeanTrustOptions::default();
        let ind = IndependentKernelRecheckReport {
            nanoda_passed: true,
            nanoda_ms: 100,
            nanoda_declarations_checked: 2048,
            nanoda_stack_size_bytes: 8_388_608,
            leanchecker_paranoid_passed: true,
            leanchecker_paranoid_ms: 150,
            leanexport_ms: 25,
            exported_bytes: 65536,
            export_blake3: blake3::hash(b"export").to_hex().to_string(),
            export_format_version: "3.1.0".to_string(),
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
        };

        // 1. Pinned Lean + pinned semantics + authenticated base oleans + independent kernel -> canonical strict string.
        assert_eq!(
            compute_mem_trust_model(
                pinned_sem,
                PINNED_LEAN_435_BINARY_SHA256,
                true,
                Some(&ind),
                true,
                &default_trust,
            ),
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
        );
        // RespIndexAvx512 with authenticated base oleans + independent kernel -> strict string.
        assert_eq!(
            compute_mem_trust_model(
                PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
                PINNED_LEAN_435_BINARY_SHA256,
                true,
                Some(&ind),
                true,
                &default_trust,
            ),
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
        );

        // 2. Without independent kernel -> "lean4.35-only".
        assert_eq!(
            compute_mem_trust_model(
                pinned_sem,
                PINNED_LEAN_435_BINARY_SHA256,
                false,
                None,
                true,
                &default_trust,
            ),
            "lean4.35-only"
        );

        // 3. Unpinned Lean binary, allow_unpinned_lean, unauthenticated base oleans, or
        //    allow_unpinned_base_cache -> "unpinned-dev" (including RespIndexAvx512!).
        assert_eq!(
            compute_mem_trust_model(
                pinned_sem,
                &"aa".repeat(32),
                true,
                Some(&ind),
                true,
                &default_trust,
            ),
            "unpinned-dev"
        );
        let unpinned_trust = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_mem_trust_model(
                pinned_sem,
                PINNED_LEAN_435_BINARY_SHA256,
                true,
                Some(&ind),
                true,
                &unpinned_trust,
            ),
            "unpinned-dev"
        );
        assert_eq!(
            compute_mem_trust_model(
                PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
                PINNED_LEAN_435_BINARY_SHA256,
                true,
                Some(&ind),
                false,
                &default_trust,
            ),
            "unpinned-dev",
            "R14 P1 #1: RespIndexAvx512 with base_oleans_authenticated=false MUST downgrade to unpinned-dev"
        );
        let diag_base_cache = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_mem_trust_model(
                pinned_sem,
                PINNED_LEAN_435_BINARY_SHA256,
                true,
                Some(&ind),
                true,
                &diag_base_cache,
            ),
            "unpinned-dev",
            "R14 P1 #1: --allow-unpinned-base-cache MUST downgrade to unpinned-dev"
        );
    }

    #[test]
    fn r15_resp_index_avx512_enforces_pre_elaboration_source_pin() {
        let default_trust = LeanTrustOptions::default();

        // 1. Exact compiled-in RESP AVX-512 pin passes pre-elaboration and marks source_closure_anchored = true.
        assert!(
            enforce_mem_source_closure_pin(
                ProofMode::RespIndexAvx512,
                PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
                &default_trust,
            )
            .expect("matching RESP AVX-512 pin must pass pre-elaboration")
        );

        // 2. Mismatched source closure MUST fail closed BEFORE elaboration with E_PCC_SEMANTICS_PIN_MISMATCH.
        let tampered = "ee".repeat(32);
        let err_default = enforce_mem_source_closure_pin(
            ProofMode::RespIndexAvx512,
            &tampered,
            &default_trust,
        )
        .expect_err("tampered RESP AVX-512 source closure must fail closed pre-elaboration");
        assert_eq!(err_default.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        // Even with `--allow-unpinned-lean`, RESP source pin stays enforced unless `--allow-unpinned-semantics` is passed!
        let unpinned_lean_only = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        let err_unpinned_lean = enforce_mem_source_closure_pin(
            ProofMode::RespIndexAvx512,
            &tampered,
            &unpinned_lean_only,
        )
        .expect_err("RESP AVX-512 source pin must stay enforced without --allow-unpinned-semantics");
        assert_eq!(err_unpinned_lean.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        // 3. Explicit `--allow-unpinned-semantics` permits diagnostic elaboration (anchored = false),
        //    and `compute_mem_trust_model` downgrades to `"unpinned-dev"`.
        let allow_unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        assert!(
            !enforce_mem_source_closure_pin(
                ProofMode::RespIndexAvx512,
                &tampered,
                &allow_unpinned_sem,
            )
            .expect("--allow-unpinned-semantics permits diagnostic override")
        );

        // 4. Explicit `--expected-source-closure` matching tampered digest succeeds; mismatching fails closed.
        let explicit_match = LeanTrustOptions {
            expected_source_closure: Some(tampered.clone()),
            ..LeanTrustOptions::default()
        };
        assert!(
            enforce_mem_source_closure_pin(
                ProofMode::RespIndexAvx512,
                &tampered,
                &explicit_match,
            )
            .expect("matching explicit --expected-source-closure must pass")
        );
        let explicit_mismatch = LeanTrustOptions {
            expected_source_closure: Some("dd".repeat(32)),
            ..LeanTrustOptions::default()
        };
        let err_explicit = enforce_mem_source_closure_pin(
            ProofMode::RespIndexAvx512,
            &tampered,
            &explicit_mismatch,
        )
        .expect_err("mismatched explicit --expected-source-closure must fail closed");
        assert_eq!(err_explicit.code, "E_PCC_SOURCE_CLOSURE_MISMATCH");
    }

    #[test]
    fn r16_p1_2_bounded_mode_enforces_pre_elaboration_source_closure_pin() {
        let proof_dir =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        let (_, head_bounded) = read_mem_semantics_snapshot(&proof_dir, ProofMode::Bounded)
            .expect("read HEAD bounded semantics snapshot");
        assert_eq!(head_bounded, PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3);

        let default_trust = LeanTrustOptions::default();

        // 1. Exact compiled-in bounded pin passes pre-elaboration with anchored = true.
        assert!(
            enforce_mem_source_closure_pin(
                ProofMode::Bounded,
                PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                &default_trust,
            )
            .expect("matching bounded pin must pass pre-elaboration")
        );

        // 2. Tampered bounded semantics snapshot fails closed BEFORE elaboration with E_PCC_SEMANTICS_PIN_MISMATCH.
        let seq = MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tampered_dir = std::env::temp_dir().join(format!(
            "noble-pcc-r16-bounded-pin-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tampered_dir);
        fs::create_dir_all(&tampered_dir).unwrap();
        let mut noble_mem = fs::read(proof_dir.join("NobleMemSem.lean")).unwrap();
        noble_mem.extend_from_slice(b"\n-- tampered bounded semantics\n");
        fs::write(tampered_dir.join("NobleMemSem.lean"), &noble_mem).unwrap();
        fs::copy(
            proof_dir.join("X86_64MemSem.lean"),
            tampered_dir.join("X86_64MemSem.lean"),
        )
        .unwrap();

        let (_, tampered_hash) = read_mem_semantics_snapshot(&tampered_dir, ProofMode::Bounded)
            .expect("read tampered bounded snapshot");
        assert_ne!(tampered_hash, PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3);

        let err_pin = enforce_mem_source_closure_pin(
            ProofMode::Bounded,
            &tampered_hash,
            &default_trust,
        )
        .expect_err("tampered bounded snapshot must fail closed pre-elaboration");
        assert_eq!(err_pin.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        // End-to-end pre-elaboration check through `run_lean_mem_btv_check` when pinned Lean exists:
        // rejects BEFORE spawning Lean with `E_PCC_SEMANTICS_PIN_MISMATCH`!
        let lean_bin = PathBuf::from(DEFAULT_LEAN_BIN);
        if lean_bin.exists() {
            let err_check = run_lean_mem_btv_check(&LeanMemCheckRequest {
                lean_source: "theorem bogus : True := trivial",
                proof_dir: &tampered_dir,
                lean_bin: &lean_bin,
                timeout_ms: 5_000,
                proof_mode: ProofMode::Bounded,
                cold_verify: true,
                independent_kernel: false,
                audit_nonce: "00000000000000000000000000000000",
                stmt_blake3: &"11".repeat(32),
                trust: &default_trust,
            })
            .expect_err("tampered bounded proof_dir must fail BEFORE Lean elaboration");
            assert_eq!(err_check.code, "E_PCC_SEMANTICS_PIN_MISMATCH");
        }

        // 3. Diagnostic `--allow-unpinned-semantics` permits override (anchored = false)
        //    and downgrades `compute_mem_trust_model` to `"unpinned-dev"`.
        let allow_unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        assert!(
            !enforce_mem_source_closure_pin(
                ProofMode::Bounded,
                &tampered_hash,
                &allow_unpinned_sem,
            )
            .expect("--allow-unpinned-semantics permits diagnostic override")
        );
        assert_eq!(
            compute_mem_trust_model(
                PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                PINNED_LEAN_435_BINARY_SHA256,
                false,
                None,
                true,
                &default_trust,
            ),
            "lean4.35-only"
        );
        assert_eq!(
            compute_mem_trust_model(
                &tampered_hash,
                PINNED_LEAN_435_BINARY_SHA256,
                false,
                None,
                true,
                &allow_unpinned_sem,
            ),
            "unpinned-dev"
        );

        let _ = fs::remove_dir_all(&tampered_dir);
    }

    #[test]
    fn r16_p1_3_bounded_unroll_cap_and_per_loop_bound_enforcement() {
        let single_loop_src = r#"
fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let single_fn =
            parse_pcc_mem_ssa_function(single_loop_src, "resp_sigil_scan").expect("parse single");

        // (a) Explicit `[4]` with `max_unroll = 0` or `max_unroll = 3` fails closed (`E_PCC_UNROLL_CAP_TOO_SMALL`).
        let err_zero = validate_bounded_mem_loops(&single_fn, &[4], 0)
            .expect_err("explicit [4] with max_unroll=0 MUST fail closed");
        assert_eq!(err_zero.code, "E_PCC_UNROLL_CAP_TOO_SMALL");

        let err_three = validate_bounded_mem_loops(&single_fn, &[4], 3)
            .expect_err("explicit [4] with max_unroll=3 MUST fail closed");
        assert_eq!(err_three.code, "E_PCC_UNROLL_CAP_TOO_SMALL");

        // (b) Implicit default `[0, 1, 2, 4]` with `max_unroll = 2` fails closed (`E_PCC_UNROLL_CAP_TOO_SMALL`).
        let default_bounds = compute_effective_bounded_lengths(&single_fn, &[]);
        assert_eq!(default_bounds, vec![0, 1, 2, 4]);
        let err_default_small = validate_bounded_mem_loops(&single_fn, &default_bounds, 2)
            .expect_err("implicit default [0,1,2,4] with max_unroll=2 MUST fail closed");
        assert_eq!(err_default_small.code, "E_PCC_UNROLL_CAP_TOO_SMALL");

        // (c) Multi-loop with distinct/unconstrained loop bound param fails closed (`E_PCC_UNBOUNDED_LOOP_PARAM`).
        let multi_distinct_src = r#"
fn dual_scan(buf.u8 %input, %n: i64, %m: i64) -> i64 {
  %s1 = iterate %n (%i, %a1 = 0) {
    %b1 = buf.load.u8 %input, %i
    %n1 = i64.add %a1, %b1
    yield %n1
  }
  %s2 = iterate %m (%j, %a2 = %s1) {
    %b2 = buf.load.u8 %input, %j
    %n2 = i64.add %a2, %b2
    yield %n2
  }
  ret %s2
}
"#;
        let multi_distinct_fn =
            parse_pcc_mem_ssa_function(multi_distinct_src, "dual_scan").expect("parse multi");
        let err_multi = validate_bounded_mem_loops(&multi_distinct_fn, &[0, 1, 2, 4], 4)
            .expect_err("multi-loop with distinct unconstrained param MUST fail closed");
        assert_eq!(err_multi.code, "E_PCC_UNBOUNDED_LOOP_PARAM");

        // Computed local SSA variable bound (`%k = i64.add %n, 1`) now fails closed at parse time
        // (`E_PCC_MEM_UNBOUNDED_INDEX_EXPR`, `R39-P1-3`), AND synthetic ASTs carrying a non-param
        // local loop bound variable ALSO fail closed in `validate_bounded_mem_loops`
        // (`E_PCC_UNBOUNDED_LOOP_PARAM`).
        let computed_bound_src = r#"
fn computed_scan(buf.u8 %input, %n: i64) -> i64 {
  %k = i64.add %n, 1
  %s = iterate %k (%i, %a = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %a, %b
    yield %nxt
  }
  ret %s
}
"#;
        let err_computed_parse = parse_pcc_mem_ssa_function(computed_bound_src, "computed_scan")
            .expect_err("computed local loop bound MUST fail closed at parse time");
        assert_eq!(err_computed_parse.code, "E_PCC_MEM_UNBOUNDED_INDEX_EXPR");

        let mut forged_computed_fn = single_fn.clone();
        if let Some(PccMemStmt::ForLoop { bound, .. }) = forged_computed_fn.stmts.first_mut() {
            *bound = PccMemOperand::Var(99);
        }
        let err_computed = validate_bounded_mem_loops(&forged_computed_fn, &[0, 1, 2, 4], 4)
            .expect_err("non-param local loop bound MUST fail closed in validate_bounded_mem_loops");
        assert_eq!(err_computed.code, "E_PCC_UNBOUNDED_LOOP_PARAM");

        // Constant loop bound exceeding `max_unroll` fails closed (`E_PCC_UNBOUNDED_LOOP_PARAM`).
        let const_over_src = r#"
fn const_scan(buf.u8 %input, %n: i64) -> i64 {
  %s = iterate 5 (%i, %a = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %a, %b
    yield %nxt
  }
  ret %s
}
"#;
        let const_over_fn =
            parse_pcc_mem_ssa_function(const_over_src, "const_scan").expect("parse const");
        let err_const = validate_bounded_mem_loops(&const_over_fn, &[0, 1, 2, 4], 4)
            .expect_err("constant loop bound 5 > max_unroll=4 MUST fail closed");
        assert_eq!(err_const.code, "E_PCC_UNBOUNDED_LOOP_PARAM");

        // (d) Valid `[0, 1, 2, 4]` with `max_unroll = 4` passes validation (single loop & shared-param multi-loop).
        validate_bounded_mem_loops(&single_fn, &[0, 1, 2, 4], 4)
            .expect("valid [0, 1, 2, 4] with max_unroll=4 must pass");

        let multi_same_src = r#"
fn dual_same(buf.u8 %input, %n: i64) -> i64 {
  %s1 = iterate %n (%i, %a1 = 0) {
    %b1 = buf.load.u8 %input, %i
    %n1 = i64.add %a1, %b1
    yield %n1
  }
  %s2 = iterate %n (%j, %a2 = %s1) {
    %b2 = buf.load.u8 %input, %j
    %n2 = i64.add %a2, %b2
    yield %n2
  }
  ret %s2
}
"#;
        let multi_same_fn =
            parse_pcc_mem_ssa_function(multi_same_src, "dual_same").expect("parse dual same");
        validate_bounded_mem_loops(&multi_same_fn, &[0, 1, 2, 4], 4)
            .expect("multi-loop sharing quantified param %n with max_unroll=4 must pass");

        // Verify Lean bounded renderer uses concrete `fuel` while unbounded modes expose exact symbolic bounds.
        let bounded_scope = ValidatedBoundedMemScope::new(&single_fn, &[0, 1, 2, 4], 4).unwrap();
        let (lean_bounded, _) = render_mem_btv_lean_module_with_nonce(
            &[0xc3],
            &bounded_scope,
            1024,
            "00000000000000000000000000000000",
        )
        .unwrap();
        assert!(lean_bounded.contains("0 1024 stackMem0 init"));
        assert_eq!(ProofMode::Bounded.proved_symbolic_step_bound(), None);
        assert_eq!(
            ProofMode::Unbounded.proved_symbolic_step_bound(),
            Some("32 + 64*n")
        );
        assert_eq!(
            ProofMode::Avx2Unbounded.proved_symbolic_step_bound(),
            Some("64 + 24*n")
        );
        assert_eq!(
            ProofMode::Avx512Unbounded.proved_symbolic_step_bound(),
            Some("96 + 32*n")
        );
        assert_eq!(
            ProofMode::RespIndexAvx512.proved_symbolic_step_bound(),
            Some("600 + 10*n")
        );
    }

    #[test]
    fn r33_p2_2_p2_3_bounded_lengths_reject_empty_duplicates_and_over_budget_before_rendering() {
        let loop_src = r#"
fn bounded_scan(buf.u8 %input, %n: i64) -> i64 {
  %s = iterate %n (%i, %a = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %a, %b
    yield %nxt
  }
  ret %s
}
"#;
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "bounded_scan").expect("parse loop fn");

        // 1. Empty bounded lengths on a looping function MUST fail closed BEFORE rendering
        //    (never silently defaulting to a 4-case `[0, 1, 2, 4]` theorem!).
        let err_empty_recompute =
            recompute_mem_stmt_blake3(ProofMode::Bounded, &[0xc3], &loop_fn, &[], 4, 256)
                .expect_err("empty bounded_lengths on looping fn must fail closed");
        assert_eq!(err_empty_recompute.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let err_empty_validate = validate_bounded_mem_loops(&loop_fn, &[], 4)
            .expect_err("empty eff_bounds on looping fn must fail closed");
        assert_eq!(err_empty_validate.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");

        // 2. Duplicate entries MUST fail closed BEFORE rendering!
        let err_dup_recompute = recompute_mem_stmt_blake3(
            ProofMode::Bounded,
            &[0xc3],
            &loop_fn,
            &[0, 1, 1, 2],
            4,
            256,
        )
        .expect_err("duplicate bounded_lengths must fail closed");
        assert_eq!(err_dup_recompute.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let err_dup_csv = parse_bounds_csv("0,1,2,1")
            .expect_err("duplicate --bounds CSV must fail closed");
        assert_eq!(err_dup_csv.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");

        // 3. Case count exceeding `MAX_MEM_BOUNDED_LENGTH_CASES` (16) MUST fail closed BEFORE rendering!
        let over_budget: Vec<u64> = (0..=(MAX_MEM_BOUNDED_LENGTH_CASES as u64)).collect();
        assert_eq!(over_budget.len(), MAX_MEM_BOUNDED_LENGTH_CASES + 1);
        let err_budget_recompute = recompute_mem_stmt_blake3(
            ProofMode::Bounded,
            &[0xc3],
            &loop_fn,
            &over_budget,
            MAX_MEM_BOUNDED_LENGTH_CASES + 1,
            256,
        )
        .expect_err("> 16 bounded_lengths must fail closed");
        assert_eq!(err_budget_recompute.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let over_csv = over_budget
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let err_budget_csv = parse_bounds_csv(&over_csv)
            .expect_err("> 16 --bounds CSV must fail closed");
        assert_eq!(err_budget_csv.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");

        // 4. Positive control: exactly `MAX_MEM_BOUNDED_LENGTH_CASES` (16) distinct lengths pass!
        let at_budget: Vec<u64> = (0..(MAX_MEM_BOUNDED_LENGTH_CASES as u64)).collect();
        validate_bounded_mem_loops(&loop_fn, &at_budget, MAX_MEM_BOUNDED_LENGTH_CASES)
            .expect("16 distinct bounded lengths within max_unroll must pass");

        // 5. R34 P2-2: Explicitly empty `--bounds ""` or `--bounds " , "` MUST fail closed
        //    with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID` (default `[0, 1, 2, 4]` applies ONLY when
        //    `--bounds` is omitted!).
        for empty_raw in ["", "   ", ",", " , ", " , , "] {
            let err_empty = parse_bounds_csv(empty_raw)
                .expect_err("explicitly empty --bounds CSV must fail closed");
            assert_eq!(
                err_empty.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "unexpected error for `{empty_raw}`: {err_empty:?}"
            );
        }
        assert_eq!(
            compute_effective_bounded_lengths(&loop_fn, &[]),
            vec![0, 1, 2, 4],
            "omitted --bounds (empty slice) still defaults looping fns to [0, 1, 2, 4]"
        );
    }

    #[test]
    fn r35_p2_2_run_verify_mem_pcc_rejects_explicit_some_empty_bounds() {
        let args = VerifyMemPccArgs {
            elf_path: PathBuf::from("/nonexistent/test.so"),
            expected_ssa_path: PathBuf::from("/nonexistent/test.nssa"),
            fn_name: "r35_mem_empty_bounds".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: Some(Vec::new()),
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        };
        let fail = run_verify_mem_pcc(&args)
            .expect_err("explicit bounded_lengths: Some(vec![]) MUST fail closed immediately");
        assert_eq!(fail.error.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
    }

    #[test]
    fn r35_p1_1_checked_u128_extents_and_joint_entry_inhabitation_regression_pair() {
        let nonce = "0123456789abcdef0123456789abcdef";

        // 1. Jointly impossible frame: two BufWord64 params with max_const_elem_idx = 2^60
        //    (byte_len = 2^63 + 8 each — individually representable in u64, yet sum = 2^64 + 16 > 2^64)
        //    MUST fail closed with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let idx_over = 1u64 << 60;
        let impossible_src = format!(
            "fn r35_joint_impossible(buf %a, buf %b) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_over}\n\
             \x20 buf.store %b, {idx_over}, %v\n\
             \x20 ret %v\n\
             }}\n"
        );
        let impossible_fn =
            parse_pcc_mem_ssa_function(&impossible_src, "r35_joint_impossible").unwrap();
        // Verify each individual buffer fits in u64 (no single-param overflow)
        assert_eq!(
            derive_checked_param_byte_len_u64(&impossible_fn.params[0], &impossible_fn, None)
                .unwrap(),
            Some((1u64 << 63) + 8)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&impossible_fn.params[1], &impossible_fn, None)
                .unwrap(),
            Some((1u64 << 63) + 8)
        );
        let err_joint_witness = compute_mem_clause_entry_witness(&impossible_fn, None)
            .expect_err("sum = 2^64 + 16 > 2^64 MUST fail closed");
        assert_eq!(err_joint_witness.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
        let impossible_scope = ValidatedBoundedMemScope::new(&impossible_fn, &[], 0).unwrap();
        let err_joint_render =
            render_mem_btv_lean_module_with_nonce(&[0xc3], &impossible_scope, 256, nonce)
                .expect_err("bounded Lean renderer MUST fail closed on vacuous frame");
        assert_eq!(err_joint_render.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
        let err_joint_recompute =
            recompute_mem_stmt_blake3(ProofMode::Bounded, &[0xc3], &impossible_fn, &[], 0, 256)
                .expect_err("recompute_mem_stmt_blake3 MUST fail closed on vacuous frame");
        assert_eq!(err_joint_recompute.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        // 2. Exact boundary neighbor (`R35-P1-1` + `R36-P1-3`):
        //    (a) Two WRITABLE BufWord64 buffers of 2^63 bytes each (sum = 2^64, leaving 0 bytes
        //        for the 8-byte saved return-address slot `(init.rsp0, 8#64)`) MUST NOW FAIL CLOSED
        //        with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let idx_exact = (1u64 << 60) - 1;
        let idx_exact_minus_one = (1u64 << 60) - 2;
        let two_wr_full_src = format!(
            "fn r37_two_wr_full(buf %a, buf %b) -> i64 {{\n\
             \x20 buf.store %a, {idx_exact}, 1\n\
             \x20 buf.store %b, {idx_exact}, 2\n\
             \x20 ret 0\n\
             }}\n"
        );
        let two_wr_full_fn =
            parse_pcc_mem_ssa_function(&two_wr_full_src, "r37_two_wr_full").unwrap();
        let err_two_wr_full = compute_mem_clause_entry_witness(&two_wr_full_fn, None)
            .expect_err("two writable 2^63 buffers leave 0 bytes for (rsp0, 8) and MUST fail closed");
        assert_eq!(err_two_wr_full.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
        let two_wr_full_scope = ValidatedBoundedMemScope::new(&two_wr_full_fn, &[], 0).unwrap();
        assert_eq!(
            render_mem_btv_lean_module_with_nonce(&[0xc3], &two_wr_full_scope, 256, nonce)
                .expect_err("two writable 2^63 buffers must fail bounded Lean render")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        //    (b) Exact native-ABI-realizable neighbor: two WRITABLE BufWord64 buffers of 2^63 and
        //        2^63 - 8 bytes (sum = 2^64 - 8, leaving exact 8 bytes for
        //        `rsp0 = 0xffff_ffff_ffff_fff8#64`) MUST PASS with constructive witness!
        let two_wr_abi_src = format!(
            "fn r37_two_wr_abi(buf %a, buf %b) -> i64 {{\n\
             \x20 buf.store %a, {idx_exact}, 1\n\
             \x20 buf.store %b, {idx_exact_minus_one}, 2\n\
             \x20 ret 0\n\
             }}\n"
        );
        let two_wr_abi_fn =
            parse_pcc_mem_ssa_function(&two_wr_abi_src, "r37_two_wr_abi").unwrap();
        let wr_abi_w = compute_mem_clause_entry_witness(&two_wr_abi_fn, None)
            .expect("two writable buffers summing to 2^64 - 8 MUST leave exact 8 bytes for rsp0");
        assert_eq!(wr_abi_w.total_bytes, (1u128 << 64) - 8);
        assert_eq!(wr_abi_w.reg_vals[0], 0);
        assert_eq!(wr_abi_w.reg_vals[1], 0x8000_0000_0000_0000);
        assert_eq!(wr_abi_w.rsp0, 0xffff_ffff_ffff_fff8);
        assert_eq!(
            wr_abi_w.writable_ranges,
            vec![
                (0, 0x8000_0000_0000_0000),
                (0x8000_0000_0000_0000, 0x7fff_ffff_ffff_fff8),
            ]
        );
        let two_wr_abi_scope = ValidatedBoundedMemScope::new(&two_wr_abi_fn, &[], 0).unwrap();
        let (lean_wr_abi, wr_abi_stmt_b3) =
            render_mem_btv_lean_module_with_nonce(&[0xc3], &two_wr_abi_scope, 256, nonce)
                .expect("2^64 - 8 writable boundary MUST render constructive Lean witness");
        assert!(lean_wr_abi.contains("theorem pcc_mem_entry_inhabited_0 :"));
        assert!(lean_wr_abi.contains("NobleMemSem.noWrapB (init.rsp0, 8#64) = true"));
        assert!(lean_wr_abi.contains("NobleMemSem.rangesDisjointB (init.rsp0, 8#64)"));
        assert!(lean_wr_abi.contains(&format!("rsp0 := {}#64", 0xffff_ffff_ffff_fff8u64)));
        assert_eq!(
            recompute_mem_stmt_blake3(ProofMode::Bounded, &[0xc3], &two_wr_abi_fn, &[], 0, 256)
                .expect("2^64 - 8 boundary recompute MUST match"),
            wr_abi_stmt_b3
        );

        //    (c) Two READ-ONLY BufWord64 buffers of 2^63 bytes each (zero writable buffers!)
        //        still pass cleanly with `rsp0 = 0#64` since read-only buffers cannot clobber stack!
        let two_ro_src = format!(
            "fn r37_two_ro_full(buf %a, buf %b) -> i64 {{\n\
             \x20 %v1 = buf.load %a, {idx_exact}\n\
             \x20 %v2 = buf.load %b, {idx_exact}\n\
             \x20 %r = i64.add %v1, %v2\n\
             \x20 ret %r\n\
             }}\n"
        );
        let two_ro_fn = parse_pcc_mem_ssa_function(&two_ro_src, "r37_two_ro_full").unwrap();
        let ro_w = compute_mem_clause_entry_witness(&two_ro_fn, None)
            .expect("two read-only 2^63 buffers (0 writable) MUST pass with rsp0 = 0");
        assert_eq!(ro_w.total_bytes, 1u128 << 64);
        assert_eq!(ro_w.rsp0, 0);
        assert!(ro_w.writable_ranges.is_empty());
        assert_eq!(
            ro_w.read_only_ranges,
            vec![
                (0, 0x8000_0000_0000_0000),
                (0x8000_0000_0000_0000, 0x8000_0000_0000_0000),
            ]
        );

        //    (d) One read-only 2^63 + one writable 2^63 still has rsp0 = 0 disjoint from writable!
        let boundary_src = format!(
            "fn r35_exact_boundary(buf %a, buf %b) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_exact}\n\
             \x20 buf.store %b, {idx_exact}, %v\n\
             \x20 ret %v\n\
             }}\n"
        );
        let boundary_fn =
            parse_pcc_mem_ssa_function(&boundary_src, "r35_exact_boundary").unwrap();
        let witness = compute_mem_clause_entry_witness(&boundary_fn, None)
            .expect("1 read-only 2^63 + 1 writable 2^63 MUST succeed with rsp0=0");
        assert_eq!(witness.total_bytes, 1u128 << 64);
        assert_eq!(witness.reg_vals[0], 0);
        assert_eq!(witness.reg_vals[1], 0x8000_0000_0000_0000);
        assert_eq!(witness.rsp0, 0);
        assert_eq!(witness.read_only_ranges, vec![(0, 0x8000_0000_0000_0000)]);
        assert_eq!(
            witness.writable_ranges,
            vec![(0x8000_0000_0000_0000, 0x8000_0000_0000_0000)]
        );
        let boundary_scope = ValidatedBoundedMemScope::new(&boundary_fn, &[], 0).unwrap();
        let (lean_mod, stmt_b3) =
            render_mem_btv_lean_module_with_nonce(&[0xc3], &boundary_scope, 256, nonce)
                .expect("exact 2^64 ro+wr boundary MUST render constructive Lean witness");
        assert!(lean_mod.contains("theorem pcc_mem_entry_inhabited_0 :"));
        assert!(lean_mod.contains("rdi := 0#64, rsi := 9223372036854775808#64"));
        assert!(lean_mod.contains("exact pcc_mem_entry_inhabited_0"));
        assert_eq!(
            recompute_mem_stmt_blake3(ProofMode::Bounded, &[0xc3], &boundary_fn, &[], 0, 256)
                .expect("exact 2^64 boundary recompute MUST match"),
            stmt_b3
        );

        // 3. Single-param overflowing index (`1u64 << 61` for BufWord64 AND `u64::MAX` directly)
        //    MUST fail closed with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let idx_single_over = 1u64 << 61;
        let single_over_src = format!(
            "fn r35_single_over(buf %a) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_single_over}\n\
             \x20 ret %v\n\
             }}\n"
        );
        let single_over_fn =
            parse_pcc_mem_ssa_function(&single_over_src, "r35_single_over").unwrap();
        let err_single = derive_checked_param_byte_len_u64(
            &single_over_fn.params[0],
            &single_over_fn,
            None,
        )
        .expect_err("BufWord64 with max_const_elem_idx = 2^61 overflows u64");
        assert_eq!(err_single.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
        assert_eq!(
            compute_mem_clause_entry_witness(&single_over_fn, None)
                .expect_err("single-param overflow must fail witness")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        let mut u64_max_fn = single_over_fn.clone();
        u64_max_fn.params[0].kind = PccMemParamKind::BufU8;
        u64_max_fn.params[0].max_const_elem_idx = Some(u64::MAX);
        assert_eq!(
            derive_checked_param_byte_len_u64(&u64_max_fn.params[0], &u64_max_fn, None)
                .expect_err("BufU8 with max_const_elem_idx = u64::MAX overflows u64 (elems = 2^64)")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        // 4. Looping bounded case where `n * stride` across two dynamic BufWord64 buffers
        //    exceeds 2^64 (e.g., n = 2^60 + 1 -> 2 * (2^63 + 8) = 2^64 + 16 > 2^64) MUST fail
        //    closed with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let loop_two_bufs_src = r#"
fn r35_loop_two_bufs(buf %src, buf %dst, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %v = buf.load %src, %i
    buf.store %dst, %i, %v
    %nxt = i64.add %acc, %v
    yield %nxt
  }
  ret %s
}
"#;
        let loop_two_bufs_fn =
            parse_pcc_mem_ssa_function(loop_two_bufs_src, "r35_loop_two_bufs").unwrap();
        let n_over = (1u64 << 60) + 1;
        let err_loop_over = compute_mem_clause_entry_witness(&loop_two_bufs_fn, Some(n_over))
            .expect_err("looping n * stride across two dynamic BufWord64 buffers > 2^64 MUST fail closed");
        assert_eq!(err_loop_over.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
        // ValidatedBoundedMemScope rejects n_over > MAX_MEM_UNROLL before rendering!
        let err_loop_scope = ValidatedBoundedMemScope::new(&loop_two_bufs_fn, &[0, n_over], 4)
            .expect_err("n_over > MAX_MEM_UNROLL MUST fail scope validation");
        assert_eq!(err_loop_scope.code, "E_PCC_BOUND_TOO_LARGE");
        // Exact looping boundary n = 2^60 (ro 2^63 + wr 2^63 = 2^64, rsp0 = 0 disjoint from wr) succeeds:
        let loop_exact_w = compute_mem_clause_entry_witness(&loop_two_bufs_fn, Some(1u64 << 60))
            .expect("looping exact ro 2^63 + wr 2^63 = 2^64 boundary MUST succeed");
        assert_eq!(loop_exact_w.total_bytes, 1u128 << 64);
        assert_eq!(loop_exact_w.reg_vals, [0, 0x8000_0000_0000_0000, 1u64 << 60, 0]);
        assert_eq!(loop_exact_w.rsp0, 0);
        // And single dynamic buffer n * 8 overflow (n = 2^61 -> 2^64 > u64::MAX) fails closed:
        let err_loop_single_over =
            compute_mem_clause_entry_witness(&loop_two_bufs_fn, Some(1u64 << 61))
                .expect_err("single dynamic BufWord64 n * 8 = 2^64 > u64::MAX MUST fail closed");
        assert_eq!(err_loop_single_over.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
    }

    #[test]
    fn r37_p1_1_combines_static_dynamic_high_bit_and_slice_base_extents() {
        let nonce = "0123456789abcdef0123456789abcdef";

        // 1. Mixed dynamic + huge static constant access on same BufWord64 param MUST fail closed
        //    `E_PCC_MEM_VACUOUS_ENTRY_FRAME` (never hidden behind dynamic 128-byte default!).
        let mixed_huge_src = r#"
fn r37_mixed_huge(buf %b, %idx: i64) -> i64 {
  %v1 = buf.load %b, %idx
  %v2 = buf.load %b, 0x2000000000000000
  %r = i64.add %v1, %v2
  ret %r
}
"#;
        let mixed_huge_fn =
            parse_pcc_mem_ssa_function(mixed_huge_src, "r37_mixed_huge").unwrap();
        assert!(mixed_huge_fn.params[0].has_dynamic_idx);
        assert_eq!(
            mixed_huge_fn.params[0].max_const_elem_idx,
            Some(0x2000_0000_0000_0000)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_huge_fn.params[0], &mixed_huge_fn, None)
                .expect_err("mixed dynamic + 0x2000000000000000 static BufWord64 MUST fail closed")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );
        assert_eq!(
            compute_mem_clause_entry_witness(&mixed_huge_fn, None)
                .expect_err("mixed dynamic + huge static MUST fail witness")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        // 1b. Mixed dynamic + moderate static index (e.g. 100 -> 808 bytes > 128 dynamic bytes)
        //     uses the max of static and dynamic extents (`808`).
        let mixed_mod_src = r#"
fn r37_mixed_mod(buf %b, %idx: i64) -> i64 {
  %v1 = buf.load %b, %idx
  %v2 = buf.load %b, 100
  %r = i64.add %v1, %v2
  ret %r
}
"#;
        let mixed_mod_fn = parse_pcc_mem_ssa_function(mixed_mod_src, "r37_mixed_mod").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_mod_fn.params[0], &mixed_mod_fn, None)
                .unwrap(),
            Some(808)
        );

        // 2. High-bit hex literal (`0x8000000000000000`) on BufU8 and BufWord64:
        //    checked as exact unsigned u64 constant index (NOT silently classified as dynamic!).
        let hi_u8_src = r#"
fn r37_hi_u8(buf.u8 %b) -> i64 {
  %v = buf.load.u8 %b, 0x8000000000000000
  ret %v
}
"#;
        let hi_u8_fn = parse_pcc_mem_ssa_function(hi_u8_src, "r37_hi_u8").unwrap();
        assert!(!hi_u8_fn.params[0].has_dynamic_idx);
        assert_eq!(
            derive_checked_param_byte_len_u64(&hi_u8_fn.params[0], &hi_u8_fn, None).unwrap(),
            Some(0x8000_0000_0000_0001)
        );

        let hi_w64_src = r#"
fn r37_hi_w64(buf %b) -> i64 {
  %v = buf.load %b, 0x8000000000000000
  ret %v
}
"#;
        let hi_w64_fn = parse_pcc_mem_ssa_function(hi_w64_src, "r37_hi_w64").unwrap();
        assert!(!hi_w64_fn.params[0].has_dynamic_idx);
        assert_eq!(
            derive_checked_param_byte_len_u64(&hi_w64_fn.params[0], &hi_w64_fn, None)
                .expect_err("0x8000000000000000 on BufWord64 overflows u64")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        // 3. Slice-view with large constant base displacement + constant or dynamic access
        //    exceeding 2^64 MUST fail closed `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let slice_const_over_src = r#"
fn r37_slice_const_over(buf.u8 %b) -> i64 {
  %s = slice.view.u8 %b, 0xfffffffffffffff0, 32
  %v = slice.load.u8 %s, 32
  ret %v
}
"#;
        let slice_const_over_fn =
            parse_pcc_mem_ssa_function(slice_const_over_src, "r37_slice_const_over").unwrap();
        assert!(slice_const_over_fn.params[0].const_idx_overflow);
        let sc_scope = ValidatedBoundedMemScope::new(&slice_const_over_fn, &[], 0).unwrap();
        assert_eq!(
            render_mem_btv_lean_module_with_nonce(&[0xc3], &sc_scope, 256, nonce)
                .expect_err("slice constant base+idx overflow MUST fail closed")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        let slice_dyn_over_src = r#"
fn r37_slice_dyn_over(buf.u8 %b, %idx: i64) -> i64 {
  %s = slice.view.u8 %b, 0xfffffffffffffff8, 16
  %v = slice.load.u8 %s, %idx
  ret %v
}
"#;
        let slice_dyn_over_fn =
            parse_pcc_mem_ssa_function(slice_dyn_over_src, "r37_slice_dyn_over").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&slice_dyn_over_fn.params[0], &slice_dyn_over_fn, None)
                .expect_err("slice constant base + non-loop dynamic 16 overflow MUST fail closed")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        let slice_word_base_over_src = r#"
fn r37_slice_word_base_over(buf %b, %n: i64) -> i64 {
  %s = slice.view %b, 0x2000000000000000, %n
  %acc = iterate %n (%i, %a = 0) {
    %v = slice.load %s, %i
    %nxt = i64.add %a, %v
    yield %nxt
  }
  ret %acc
}
"#;
        let slice_word_base_over_fn =
            parse_pcc_mem_ssa_function(slice_word_base_over_src, "r37_slice_word_base_over")
                .unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(
                &slice_word_base_over_fn.params[0],
                &slice_word_base_over_fn,
                Some(1),
            )
            .expect_err("slice BufWord64 large constant base + loop bound MUST fail closed")
            .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );
    }

    #[test]
    fn r37_p1_2_rejects_nested_source_loops_in_all_unbounded_modes() {
        let nonce = "0123456789abcdef0123456789abcdef";
        let nested_src = r#"
fn r37_nested_loop(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %inner = iterate 3 (%j, %in_acc = %acc) {
      buf.store %out_stats, 0, %in_acc
      %inc = i64.add %in_acc, %b
      yield %inc
    }
    yield %inner
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let nested_fn = parse_pcc_mem_ssa_function(nested_src, "r37_nested_loop").unwrap();
        assert!(has_nested_loop(&nested_fn.stmts));

        // Nested inside an `if` branch within a loop is ALSO detected!
        let nested_ite_src = r#"
fn r37_nested_ite(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %branch = if %b {
      for %j = 0 .. 2 {
        buf.store %out_stats, 0, %b
      }
      yield %b
    } else {
      yield 0
    }
    %nxt = i64.add %acc, %branch
    yield %nxt
  }
  ret %sum
}
"#;
        let nested_ite_fn = parse_pcc_mem_ssa_function(nested_ite_src, "r37_nested_ite").unwrap();
        assert!(has_nested_loop(&nested_ite_fn.stmts));

        for mode in [
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            let err = recompute_mem_stmt_blake3(mode, &[0xc3], &nested_fn, &[], 0, 0)
                .expect_err("nested source loop MUST fail closed in all unbounded modes");
            assert_eq!(
                err.code, "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED",
                "mode {mode:?} returned unexpected error: {err:?}"
            );
            let err_ite = recompute_mem_stmt_blake3(mode, &[0xc3], &nested_ite_fn, &[], 0, 0)
                .expect_err("nested loop inside Ite MUST fail closed in all unbounded modes");
            assert_eq!(err_ite.code, "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED");
        }
        assert_eq!(
            render_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &nested_fn, nonce)
                .unwrap_err()
                .code,
            "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED"
        );
        assert_eq!(
            render_avx2_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &nested_fn, nonce)
                .unwrap_err()
                .code,
            "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED"
        );
        assert_eq!(
            render_avx512_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &nested_fn, nonce)
                .unwrap_err()
                .code,
            "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED"
        );
        assert_eq!(
            render_resp_index_avx512_mem_btv_lean_module_with_nonce(&[0xc3], &nested_fn, nonce)
                .unwrap_err()
                .code,
            "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED"
        );

        // Positive control: single-loop unbounded function passes cleanly in ALL 4 unbounded modes
        // and carries return-slot `(init.rsp0, 8#64)` separation!
        let single_src = r#"
fn r37_single_loop(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let single_fn = parse_pcc_mem_ssa_function(single_src, "r37_single_loop").unwrap();
        assert!(!has_nested_loop(&single_fn.stmts));
        for (label, rendered) in [
            (
                "Unbounded",
                render_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &single_fn, nonce)
                    .expect("single-loop Unbounded must succeed")
                    .0,
            ),
            (
                "Avx2Unbounded",
                render_avx2_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &single_fn, nonce)
                    .expect("single-loop Avx2Unbounded must succeed")
                    .0,
            ),
            (
                "Avx512Unbounded",
                render_avx512_unbounded_mem_btv_lean_module_with_nonce(&[0xc3], &single_fn, nonce)
                    .expect("single-loop Avx512Unbounded must succeed")
                    .0,
            ),
            (
                "RespIndexAvx512",
                render_resp_index_avx512_mem_btv_lean_module_with_nonce(&[0xc3], &single_fn, nonce)
                    .expect("single-loop RespIndexAvx512 must succeed")
                    .0,
            ),
        ] {
            if label == "Unbounded" {
                assert!(
                    rendered.contains("X86_64LoopInv.memAbiRefinesUnboundedStackAware"),
                    "{label} missing memAbiRefinesUnboundedStackAware"
                );
                assert!(
                    rendered.contains("NobleMemSem.noWrapB (init.rsp0 - 0#64, 8#64) = true"),
                    "{label} missing return-slot noWrapB"
                );
                assert!(
                    rendered.contains("NobleMemSem.rangesDisjointB (init.rsp0 - 0#64, 8#64)"),
                    "{label} missing return-slot rangesDisjointB"
                );
            } else {
                assert!(
                    rendered.contains("NobleMemSem.noWrapB (init.rsp0, 8#64) = true"),
                    "{label} missing return-slot noWrapB"
                );
                assert!(
                    rendered.contains("NobleMemSem.rangesDisjointB (init.rsp0, 8#64)"),
                    "{label} missing return-slot rangesDisjointB"
                );
            }
        }
    }

    #[test]
    fn r37_p2_2_rejects_duplicate_json_keys_in_mem_proof_note() {
        let wrap_note = |json: &str| -> Vec<u8> {
            let owner = b"NOBLE\0";
            let mut desc = json.as_bytes().to_vec();
            desc.push(0);
            let mut out = Vec::new();
            out.extend_from_slice(&(owner.len() as u32).to_le_bytes());
            out.extend_from_slice(&(desc.len() as u32).to_le_bytes());
            out.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
            out.extend_from_slice(owner);
            while out.len() % 4 != 0 {
                out.push(0);
            }
            out.extend_from_slice(&desc);
            while out.len() % 4 != 0 {
                out.push(0);
            }
            out
        };

        // Top-level duplicate key (`"schema"` duplicated) -> E_PCC_DUPLICATE_JSON_KEY
        let dup_top_json = r#"{"schema":"noble-pcc-mem-btv/v1","schema":"noble-pcc-mem-btv/v2","fn_name":"f"}"#;
        let err_top = parse_mem_pcc_note_payload(&wrap_note(dup_top_json))
            .expect_err("top-level duplicate JSON key in .note.noble.proof MUST fail closed");
        assert_eq!(err_top.code, "E_PCC_DUPLICATE_JSON_KEY");

        // Nested duplicate key inside `unbounded_loop_spec` -> E_PCC_DUPLICATE_JSON_KEY
        let dup_nested_json = r#"{"schema":"noble-pcc-mem-btv/v3","unbounded_loop_spec":{"loop_bound_param":"%n","loop_bound_param":"%m"}}"#;
        let err_nested = parse_mem_pcc_note_payload(&wrap_note(dup_nested_json))
            .expect_err("nested duplicate JSON key in .note.noble.proof MUST fail closed");
        assert_eq!(err_nested.code, "E_PCC_DUPLICATE_JSON_KEY");
    }

    #[test]
    fn r37_p2_3_validated_bounded_mem_scope_blocks_truncated_and_empty_loop_renders() {
        let loop_src = r#"
fn r37_scope_loop(buf.u8 %input, %n: i64) -> i64 {
  %s = iterate %n (%i, %a = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %a, %b
    yield %nxt
  }
  ret %s
}
"#;
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "r37_scope_loop").unwrap();

        // Truncated evaluator (`length = 8 > max_unroll = 4`) is unrepresentable!
        assert_eq!(
            ValidatedBoundedMemScope::new(&loop_fn, &[0, 1, 8], 4)
                .expect_err("length > max_unroll MUST be rejected by ValidatedBoundedMemScope")
                .code,
            "E_PCC_UNROLL_CAP_TOO_SMALL"
        );
        // Empty bounded lengths on looping function is unrepresentable!
        assert_eq!(
            ValidatedBoundedMemScope::new(&loop_fn, &[], 4)
                .expect_err("empty bounded_lengths on looping fn MUST be rejected")
                .code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );
        // Duplicate lengths rejected!
        assert_eq!(
            ValidatedBoundedMemScope::new(&loop_fn, &[0, 2, 2], 4)
                .expect_err("duplicate bounded_lengths MUST be rejected")
                .code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );

        // Non-empty bounded lengths on loop-free function rejected!
        let lf_src = "fn r37_scope_lf(buf %b) -> i64 { %v = buf.load %b, 0\n ret %v }\n";
        let lf_fn = parse_pcc_mem_ssa_function(lf_src, "r37_scope_lf").unwrap();
        assert_eq!(
            ValidatedBoundedMemScope::new(&lf_fn, &[0, 1], 4)
                .expect_err("non-empty bounded_lengths on loop-free fn MUST be rejected")
                .code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );

        // Valid scope constructs cleanly and renders via `render_mem_btv_lean_module`!
        let ok_scope = ValidatedBoundedMemScope::new(&loop_fn, &[0, 1, 2, 4], 4)
            .expect("valid bounded scope must construct");
        let rendered = render_mem_btv_lean_module(&[0xc3], &ok_scope, 256)
            .expect("valid scope must render cleanly");
        assert!(rendered.contains("theorem noble_mem_btv_sound :"));
        assert!(rendered.contains("NobleMemSem.noWrapB (init.rsp0, 8#64) = true"));
    }

    #[test]
    fn r37_p1_2_bounded_stack_aware_refinement_and_stack_arena_separation() {
        let nonce = "0123456789abcdef0123456789abcdef";

        // 1. Deterministic x86_64 stack-bound derivation distinguishes real pushes / `sub rsp`
        //    from immediate bytes like `0x53` inside `movabs`.
        let push_pop_bytes: [u8; 12] = [
            0x53, 0x48, 0x89, 0xFB, 0x48, 0x01, 0xF3, 0x48, 0x89, 0xD8, 0x5B, 0xC3,
        ];
        assert_eq!(
            derive_vector_stack_bound_bytes(&[0xC3]).expect("ret"),
            0
        );
        assert_eq!(
            derive_vector_stack_bound_bytes(&push_pop_bytes).expect("push/pop"),
            8
        );
        let sub_rsp_8_bytes: [u8; 13] = [
            0x48, 0x83, 0xEC, 0x08, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x83, 0xC4, 0x08, 0xC3,
        ];
        assert_eq!(
            derive_vector_stack_bound_bytes(&sub_rsp_8_bytes).expect("sub rsp, 8"),
            8
        );
        let three_pushes_bytes: [u8; 5] = [0x55, 0x41, 0x56, 0x53, 0xC3];
        assert_eq!(
            derive_vector_stack_bound_bytes(&three_pushes_bytes).expect("three pushes"),
            24
        );
        // `movabs rax, 0x5353535353535353; ret` MUST NOT mistake immediate 0x53 bytes for `push rbx`!
        let movabs_with_53: [u8; 11] = [
            0x48, 0xB8, 0x53, 0x53, 0x53, 0x53, 0x53, 0x53, 0x53, 0x53, 0xC3,
        ];
        assert_eq!(
            derive_vector_stack_bound_bytes(&movabs_with_53).expect("movabs"),
            0
        );

        // 2. Bounded module for `push rbx; ...; pop rbx; ret` quantifies universally over arbitrary
        //    `stackMem0 : NobleMemSem.Mem`, binds `memAbiRefinesStackAware ... 8 ... stackMem0 init`,
        //    discharges with `noble_mem_btv_stack_aware`, and separates `(init.rsp0 - 8#64, 16#64)`
        //    from BOTH read-only AND writable buffers!
        let ro_wr_src = r#"
fn r37_stack_ro_wr(buf %src, buf %dst) -> i64 {
  %v = buf.load %src, 0
  buf.store %dst, 0, %v
  ret %v
}
"#;
        let ro_wr_fn = parse_pcc_mem_ssa_function(ro_wr_src, "r37_stack_ro_wr").unwrap();
        let ro_wr_scope = ValidatedBoundedMemScope::new(&ro_wr_fn, &[], 0).unwrap();
        let (lean_push, _) =
            render_mem_btv_lean_module_with_nonce(&push_pop_bytes, &ro_wr_scope, 64, nonce)
                .expect("push/pop bounded module must render cleanly");
        assert!(lean_push.contains(
            "∀ (init : X86_64MemSem.MemAbiInitState) (stackMem0 : NobleMemSem.Mem),"
        ));
        assert!(lean_push.contains("∃ (init : X86_64MemSem.MemAbiInitState),"));
        assert!(lean_push.contains("X86_64MemSem.memAbiRefinesStackAware"));
        assert!(lean_push.contains("] 8 64 stackMem0 init"));
        assert!(lean_push.contains("noble_mem_btv_stack_aware"));
        assert!(lean_push.contains("NobleMemSem.noWrapB (init.rsp0 - 8#64, 16#64) = true"));
        // Must protect BOTH read-only `(init.rdi, 8#64)` AND writable `(init.rsi, 8#64)`!
        assert!(lean_push.contains(
            "NobleMemSem.rangesDisjointB (init.rsp0 - 8#64, 16#64) (init.rdi, 8#64) = true"
        ));
        assert!(lean_push.contains(
            "NobleMemSem.rangesDisjointB (init.rsp0 - 8#64, 16#64) (init.rsi, 8#64) = true"
        ));
        // Witness has 16 bytes of active buffers [0, 16), so stack arena sits at [16, 32) => rsp0 = 24!
        assert!(lean_push.contains("rsp0 := 24#64"));

        // 3. Two read-only 2^63 buffers pass when stack_bound == 0 (`[0xc3]`),
        //    but FAIL CLOSED with `E_PCC_MEM_VACUOUS_ENTRY_FRAME` when stack_bound == 8 (`push rbx`)
        //    because writing 8 bytes below `rsp0` leaves no room disjoint from both read-only buffers!
        let idx_exact = (1u64 << 60) - 1;
        let two_ro_src = format!(
            "fn r37_two_ro_stack(buf %a, buf %b) -> i64 {{\n\
             \x20 %v1 = buf.load %a, {idx_exact}\n\
             \x20 %v2 = buf.load %b, {idx_exact}\n\
             \x20 %r = i64.add %v1, %v2\n\
             \x20 ret %r\n\
             }}\n"
        );
        let two_ro_fn = parse_pcc_mem_ssa_function(&two_ro_src, "r37_two_ro_stack").unwrap();
        let two_ro_scope = ValidatedBoundedMemScope::new(&two_ro_fn, &[], 0).unwrap();
        render_mem_btv_lean_module_with_nonce(&[0xC3], &two_ro_scope, 64, nonce)
            .expect("0-stack read-only 2^63 + 2^63 must still pass");
        let err_push_two_ro =
            render_mem_btv_lean_module_with_nonce(&push_pop_bytes, &two_ro_scope, 64, nonce)
                .expect_err("8-byte-stack function with 2^64 read-only buffers MUST fail closed");
        assert_eq!(err_push_two_ro.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");
    }

    #[test]
    fn r37_p1_1_unbounded_modes_carry_slot_safe_in_universal_antecedent_and_witness() {
        let nonce = "0123456789abcdef0123456789abcdef";
        let loop_src = r#"
fn r37_unb_slot_safe(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "r37_unb_slot_safe").unwrap();
        let push_bytes: [u8; 3] = [0x53, 0x5B, 0xC3]; // 8-byte stack bound

        let extract_thm_prop = |rendered: &str| -> String {
            let mut lines = rendered.lines();
            while let Some(line) = lines.next() {
                if line.trim() == "theorem noble_mem_btv_sound :" {
                    let prop_line = lines.next().expect("proposition line after theorem header");
                    return prop_line
                        .trim()
                        .strip_suffix(" := by")
                        .expect("theorem prop ends with `:= by`")
                        .to_string();
                }
            }
            panic!("missing `theorem noble_mem_btv_sound :`");
        };

        for (bytes, expected_stack_range) in [
            (&[0xC3u8][..], "(init.rsp0, 8#64)"),
            (&push_bytes[..], "(init.rsp0 - 8#64, 16#64)"),
        ] {
            let modes: [(&str, &str, String); 4] = [
                (
                    "Unbounded",
                    "(init.rsi, 8#64)",
                    render_unbounded_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                        .expect("Unbounded render")
                        .0,
                ),
                (
                    "Avx2Unbounded",
                    "(init.rsi, 8#64)",
                    render_avx2_unbounded_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                        .expect("Avx2Unbounded render")
                        .0,
                ),
                (
                    "Avx512Unbounded",
                    "(init.rsi, 8#64)",
                    render_avx512_unbounded_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                        .expect("Avx512Unbounded render")
                        .0,
                ),
                (
                    "RespIndexAvx512",
                    "(init.rsi, maxOff <<< 3#64)",
                    render_resp_index_avx512_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                        .expect("RespIndexAvx512 render")
                        .0,
                ),
            ];

            for (label, expected_out_range, rendered) in modes {
                let full_prop = extract_thm_prop(&rendered);
                let (univ_conjunct, exist_conjunct) = full_prop
                    .split_once(") ∧ (∃ ")
                    .unwrap_or_else(|| panic!("{label}: missing `) ∧ (∃ ` conjunct split"));
                if label == "Unbounded" {
                    // R38-P1-1: Scalar Unbounded directly binds `X86_64LoopInv.memAbiRefinesUnboundedStackAware`
                    // (which universally quantifies `init`, `stackMem0`, `n`, `unboundedPrecond`,
                    // `noWrapB`, and both `rangesDisjointB` for `(init.rsp0 - stackBound, stackBound + 8)`).
                    let stack_bound = if bytes == [0xC3] { 0u64 } else { 8u64 };
                    let stack_arena_len = stack_bound + 8;
                    let exact_stack_range =
                        format!("(init.rsp0 - {stack_bound}#64, {stack_arena_len}#64)");
                    assert!(
                        univ_conjunct.contains("X86_64LoopInv.memAbiRefinesUnboundedStackAware"),
                        "{label}: universal conjunct MUST bind memAbiRefinesUnboundedStackAware"
                    );
                    assert!(
                        univ_conjunct.contains(&format!(
                            "8#64 {stack_bound} (X86_64LoopInv.linearFuel 32 64)"
                        )),
                        "{label}: universal conjunct MUST carry exact stackBound={stack_bound}"
                    );
                    assert!(
                        rendered.contains(
                            "X86_64LoopInv.memAbiRefinesUnbounded_to_stackAware hRef rfl"
                        ),
                        "{label}: proof MUST discharge via memAbiRefinesUnbounded_to_stackAware hRef rfl"
                    );
                    assert!(
                        exist_conjunct.contains(&format!(
                            "NobleMemSem.noWrapB {exact_stack_range} = true ∧ NobleMemSem.rangesDisjointB {exact_stack_range} (init.rdi, n) = true ∧ NobleMemSem.rangesDisjointB {exact_stack_range} {expected_out_range} = true"
                        )),
                        "{label}: existential witness MUST match exact stack-aware antecedents, got: {exist_conjunct}"
                    );
                } else {
                    let (univ_antecedent, _univ_conclusion) = univ_conjunct
                        .split_once("→ ∃ post,")
                        .unwrap_or_else(|| {
                            panic!("{label}: missing `→ ∃ post,` in universal conjunct")
                        });

                    let expected_slot_safe = format!(
                        "(NobleMemSem.noWrapB {expected_stack_range} = true ∧ NobleMemSem.rangesDisjointB {expected_stack_range} {expected_out_range} = true ∧ NobleMemSem.rangesDisjointB {expected_stack_range} (init.rdi, n) = true)"
                    );
                    assert!(
                        univ_antecedent.contains(&expected_slot_safe),
                        "{label}: universal antecedent BEFORE `→ ∃ post,` MUST contain exact slot_safe_expr `{expected_slot_safe}`, got: {univ_antecedent}"
                    );
                    assert!(
                        exist_conjunct.contains(&expected_slot_safe),
                        "{label}: existential witness conjunct MUST contain the EXACT same slot_safe_expr `{expected_slot_safe}`, got: {exist_conjunct}"
                    );
                }
            }
        }
    }

    #[test]
    fn r37_p2_3_mem_scans_entire_proof_note_section_and_requires_exact_uniqueness() {
        let valid_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r37_note_fn".to_string(),
            text_bytes_hex: "c3".to_string(),
            text_blake3: hash_pcc_text_bytes(&[0xC3]),
            ssa_source: "fn r37_note_fn(buf %b) -> i64 {\n  %v = buf.load %b, 0\n  ret %v\n}\n"
                .to_string(),
            ssa_blake3: hash_pcc_ssa_source(
                "fn r37_note_fn(buf %b) -> i64 {\n  %v = buf.load %b, 0\n  ret %v\n}\n",
            ),
            bounded_lengths: Vec::new(),
            max_unroll: 0,
            fuel: 64,
            writable_buf_params: Vec::new(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let encoded = encode_mem_pcc_note_payload(&valid_note).expect("encode valid mem note");

        // 0. Sanity: single valid note parses cleanly.
        let ok = parse_mem_pcc_note_payload(&encoded).expect("single valid note must parse");
        assert_eq!(ok.fn_name, "r37_note_fn");

        // 1. Duplicate `"NOBLE\0"` proof notes in one section -> E_PCC_DUPLICATE_PROOF_NOTE.
        let mut dup = encoded.clone();
        dup.extend_from_slice(&encoded);
        let err_dup = parse_mem_pcc_note_payload(&dup)
            .expect_err("duplicate NOBLE proof notes in .note.noble.proof MUST fail closed");
        assert_eq!(err_dup.code, "E_PCC_DUPLICATE_PROOF_NOTE");

        // 2. Valid note followed by malformed/truncated trailing bytes -> E_PCC_INVALID_NOTE.
        for trailing in [
            vec![0xde, 0xad, 0xbe],
            vec![
                0x06, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
            ],
        ] {
            let mut with_garbage = encoded.clone();
            with_garbage.extend_from_slice(&trailing);
            let err_trail = parse_mem_pcc_note_payload(&with_garbage)
                .expect_err("malformed/truncated trailing bytes after valid note MUST fail closed");
            assert_eq!(err_trail.code, "E_PCC_INVALID_NOTE");
        }

        // 3. Zero matching proof notes (empty section or non-NOBLE note only) -> E_PCC_MISSING_PROOF_NOTE.
        let err_empty = parse_mem_pcc_note_payload(&[])
            .expect_err("empty .note.noble.proof section MUST fail closed");
        assert_eq!(err_empty.code, "E_PCC_MISSING_PROOF_NOTE");

        let mut other_note = Vec::new();
        other_note.extend_from_slice(&4u32.to_le_bytes()); // namesz = 4 ("GNU\0")
        other_note.extend_from_slice(&4u32.to_le_bytes()); // descsz = 4
        other_note.extend_from_slice(&3u32.to_le_bytes()); // NT_GNU_BUILD_ID
        other_note.extend_from_slice(b"GNU\0");
        other_note.extend_from_slice(&[1, 2, 3, 4]);
        let err_missing = parse_mem_pcc_note_payload(&other_note)
            .expect_err("section without NOBLE proof note MUST fail closed");
        assert_eq!(err_missing.code, "E_PCC_MISSING_PROOF_NOTE");

        // 4. Positive control: one valid `"NOBLE\0"` note + one well-formed non-NOBLE note passes!
        let mut mixed = encoded;
        mixed.extend_from_slice(&other_note);
        let ok_mixed = parse_mem_pcc_note_payload(&mixed)
            .expect("single valid NOBLE proof note plus well-formed non-NOBLE note must pass");
        assert_eq!(ok_mixed.fn_name, "r37_note_fn");
    }

    #[test]
    fn r37_p2_5_rejects_inconsistent_has_loop_vs_ast_in_validated_scope() {
        let loop_src = r#"
fn r37_ast_loop(buf.u8 %input, %n: i64) -> i64 {
  %s = iterate %n (%i, %a = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %a, %b
    yield %nxt
  }
  ret %s
}
"#;
        let mut forged_no_loop = parse_pcc_mem_ssa_function(loop_src, "r37_ast_loop").unwrap();
        assert!(forged_no_loop.has_loop);
        forged_no_loop.has_loop = false;

        assert_eq!(
            ValidatedBoundedMemScope::new(&forged_no_loop, &[], 4)
                .expect_err("ForLoop AST with has_loop=false MUST fail closed")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );
        assert_eq!(
            validate_bounded_mem_loops(&forged_no_loop, &[], 4)
                .expect_err("validate_bounded_mem_loops MUST reject has_loop=false on ForLoop AST")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );
        assert_eq!(
            derive_unbounded_loop_spec(&forged_no_loop)
                .expect_err("derive_unbounded_loop_spec MUST reject has_loop=false on ForLoop AST")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );

        let lf_src = "fn r37_ast_lf(buf %b) -> i64 {\n  %v = buf.load %b, 0\n  ret %v\n}\n";
        let mut forged_has_loop = parse_pcc_mem_ssa_function(lf_src, "r37_ast_lf").unwrap();
        assert!(!forged_has_loop.has_loop);
        forged_has_loop.has_loop = true;

        assert_eq!(
            ValidatedBoundedMemScope::new(&forged_has_loop, &[0, 1], 4)
                .expect_err("loop-free AST with has_loop=true MUST fail closed")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );
        assert_eq!(
            validate_bounded_mem_loops(&forged_has_loop, &[0, 1], 4)
                .expect_err("validate_bounded_mem_loops MUST reject has_loop=true on loop-free AST")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );
        assert_eq!(
            derive_unbounded_loop_spec(&forged_has_loop)
                .expect_err("derive_unbounded_loop_spec MUST reject has_loop=true on loop-free AST")
                .code,
            "E_PCC_MEM_INVALID_AST_INVARIANT"
        );
    }

    #[test]
    fn r38_p1_1_unbounded_scalar_stack_aware_and_strict_opcode_scan() {
        let nonce = "0123456789abcdef0123456789abcdef";
        // Exact LLVM 21 `-O3` bytes of `k1_base` (uses `push rbx` / `pop rbx`, 8-byte stack bound).
        let k1_base_bytes: Vec<u8> = vec![
            0x48, 0x85, 0xD2, 0x7E, 0x1A, 0x53, 0x31, 0xC9, 0x31, 0xC0, 0x0F, 0xB6, 0x1C, 0x0F,
            0x80, 0xFB, 0x2B, 0x0F, 0x94, 0xC3, 0x0F, 0xB6, 0xDB, 0x48, 0x01, 0xD8, 0x48, 0xFF,
            0xC1, 0x48, 0x39, 0xCA, 0x75, 0xE8, 0x5B, 0x48, 0x89, 0x06, 0xC3, 0x31, 0xC0, 0x48,
            0x89, 0x06, 0xC3,
        ];
        assert_eq!(derive_scalar_stack_bound_bytes(&k1_base_bytes).unwrap(), 8);

        let k1_src = r#"
fn k1_base(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_plus = i64.eq %b, 43
    %nxt = i64.add %acc, %is_plus
    yield %nxt
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
"#;
        let k1_fn = parse_pcc_mem_ssa_function(k1_src, "k1_base").unwrap();
        let (lean_src, _) =
            render_unbounded_mem_btv_lean_module_with_nonce(&k1_base_bytes, &k1_fn, nonce)
                .expect("k1_base scalar unbounded render must succeed");
        assert!(lean_src.contains("set_option maxRecDepth 4096 in"));
        assert!(lean_src.contains("X86_64LoopInv.memAbiRefinesUnboundedStackAware"));
        assert!(lean_src.contains("8#64 8 (X86_64LoopInv.linearFuel 32 64)"));
        assert!(lean_src.contains("X86_64LoopInv.memAbiRefinesUnbounded_to_stackAware hRef rfl"));
        assert!(lean_src.contains(
            "(∃ (init : X86_64MemSem.MemAbiInitState) (n : BitVec 64),"
        ));
        assert!(lean_src.contains("NobleMemSem.noWrapB (init.rsp0 - 8#64, 16#64) = true"));
        assert!(lean_src.contains(
            "NobleMemSem.rangesDisjointB (init.rsp0 - 8#64, 16#64) (init.rdi, n) = true"
        ));
        assert!(lean_src.contains(
            "NobleMemSem.rangesDisjointB (init.rsp0 - 8#64, 16#64) (init.rsi, 8#64) = true"
        ));

        // Strict scalar opcode scanner MUST fail closed on unrecognized/invalid opcodes
        // (NEVER silently returning a partial accumulated stack count!).
        for bad_bytes in [
            vec![0x53, 0xCC, 0x5B, 0xC3],                   // INT3 unrecognized
            vec![0x53, 0x0F, 0x1F, 0x08, 0x5B, 0xC3],       // 0F 1F /1 (non-/0 NOP, R38-P2-1)
            vec![0x41, 0x90, 0xC3],                         // REX.B=1 on 0x90 (xchg, not nop)
            vec![0x53, 0x48, 0xB8, 0x01, 0x02],             // truncated movabs
        ] {
            let err = derive_scalar_stack_bound_bytes(&bad_bytes)
                .expect_err("invalid scalar opcode stream MUST fail closed");
            assert_eq!(err.code, "E_PCC_MEM_UNSUPPORTED_OPCODE");

            let err_unb = render_unbounded_mem_btv_lean_module_with_nonce(&bad_bytes, &k1_fn, nonce)
                .expect_err("scalar unbounded render MUST reject unsupported opcodes");
            assert_eq!(err_unb.code, "E_PCC_MEM_UNSUPPORTED_OPCODE");

            let scope = ValidatedBoundedMemScope::new(&k1_fn, &[0, 1], 4).unwrap();
            let err_bnd = render_mem_btv_lean_module_with_nonce(&bad_bytes, &scope, 64, nonce)
                .expect_err("scalar bounded render MUST reject unsupported opcodes");
            assert_eq!(err_bnd.code, "E_PCC_MEM_UNSUPPORTED_OPCODE");
        }
    }

    #[test]
    fn r38_p1_3_accesses_drive_extents_and_param_offset_slice_and_loop_bound_hypotheses() {
        let nonce = "0123456789abcdef0123456789abcdef";

        // 1. Derived SSA `ParamOffset`: `%j = i64.add %p, 2; buf.load %b, %j`
        //    MUST emit `BitVec.ult init.rsi 16#64 = true` AND budget `(16 + 2) * 8 = 144` bytes!
        let param_off_src = r#"
fn r38_param_offset(buf %b, %p: i64) -> i64 {
  %j = i64.add %p, 2
  %v = buf.load %b, %j
  ret %v
}
"#;
        let param_off_fn = parse_pcc_mem_ssa_function(param_off_src, "r38_param_offset").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&param_off_fn.params[0], &param_off_fn, None).unwrap(),
            Some(18 * 8)
        );
        let po_scope = ValidatedBoundedMemScope::new(&param_off_fn, &[], 0).unwrap();
        let (po_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &po_scope, 64, nonce).unwrap();
        assert!(
            po_lean.contains("BitVec.ult init.rsi 16#64 = true"),
            "derived ParamOffset MUST emit BitVec.ult <p> 16#64 = true, got:\n{po_lean}"
        );
        assert!(
            po_lean.contains("(init.rdi, 144#64)"),
            "derived ParamOffset MUST budget (16 + 2) * 8 = 144 bytes, got:\n{po_lean}"
        );

        // 2. `slice.view %b, 3, %len; slice.load %s, %p`
        //    MUST emit `BitVec.ult init.rsi 16#64 = true` AND budget `(16 + 3) * 8 = 152` bytes!
        let slice_param_src = r#"
fn r38_slice_param(buf %b, %p: i64, %len: i64) -> i64 {
  %s = slice.view %b, 3, %len
  %v = slice.load %s, %p
  ret %v
}
"#;
        let slice_param_fn =
            parse_pcc_mem_ssa_function(slice_param_src, "r38_slice_param").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&slice_param_fn.params[0], &slice_param_fn, None)
                .unwrap(),
            Some(19 * 8)
        );
        let sp_scope = ValidatedBoundedMemScope::new(&slice_param_fn, &[], 0).unwrap();
        let (sp_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &sp_scope, 64, nonce).unwrap();
        assert!(
            sp_lean.contains("BitVec.ult init.rsi 16#64 = true"),
            "slice.load with ScalarParam MUST emit BitVec.ult <p> 16#64 = true, got:\n{sp_lean}"
        );
        assert!(
            sp_lean.contains("(init.rdi, 152#64)"),
            "slice.view base 3 + ScalarParam MUST budget (16 + 3) * 8 = 152 bytes, got:\n{sp_lean}"
        );

        // 3. Direct indexing by `loop_bound_param` (`buf.load %b, %n`):
        //    MUST budget `(n + 1) * stride` bytes (NOT `n * stride`!) in bounded mode,
        //    and fail closed (`E_PCC_MEM_VACUOUS_ENTRY_FRAME`) in unbounded mode!
        let lb_idx_src = r#"
fn r38_loop_bound_idx(buf %b, %n: i64) -> i64 {
  %edge = buf.load %b, %n
  %s = iterate %n (%i, %acc = %edge) {
    %v = buf.load %b, %i
    %nxt = i64.add %acc, %v
    yield %nxt
  }
  ret %s
}
"#;
        let lb_idx_fn = parse_pcc_mem_ssa_function(lb_idx_src, "r38_loop_bound_idx").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&lb_idx_fn.params[0], &lb_idx_fn, Some(0)).unwrap(),
            Some(8)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&lb_idx_fn.params[0], &lb_idx_fn, Some(4)).unwrap(),
            Some(5 * 8)
        );
        let lb_scope = ValidatedBoundedMemScope::new(&lb_idx_fn, &[0, 4], 4).unwrap();
        let (lb_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &lb_scope, 128, nonce).unwrap();
        assert!(lb_lean.contains("(init.rdi, 8#64)"));
        assert!(lb_lean.contains("(init.rdi, 40#64)"));
        assert!(!lb_lean.contains("(init.rdi, 32#64)"));

        let err_lb_unb = derive_unbounded_loop_spec(&lb_idx_fn)
            .expect_err("unbounded mode MUST reject direct indexing by loop_bound_param");
        assert_eq!(err_lb_unb.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        // 4. Unbounded static read-only buffer overflow (BOTH BufWord64 and BufU8) MUST fail closed
        //    with `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let ro_w64_over_src = r#"
fn r38_unb_ro_w64_over(buf %ro, buf %out, %n: i64) -> i64 {
  %c = buf.load %ro, 0x2000000000000000
  %s = iterate %n (%i, %acc = %c) {
    %nxt = i64.add %acc, %i
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let ro_w64_over_fn =
            parse_pcc_mem_ssa_function(ro_w64_over_src, "r38_unb_ro_w64_over").unwrap();
        assert_eq!(
            derive_unbounded_loop_spec(&ro_w64_over_fn)
                .expect_err("unbounded read-only BufWord64 static overflow MUST fail closed")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );
        assert_eq!(
            render_unbounded_mem_btv_lean_module_with_nonce(&[0xC3], &ro_w64_over_fn, nonce)
                .expect_err("unbounded render on read-only BufWord64 static overflow MUST fail")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );

        let ro_u8_over_src = r#"
fn r38_unb_ro_u8_over(buf.u8 %ro, buf %out, %n: i64) -> i64 {
  %c = buf.load.u8 %ro, 0xffffffffffffffff
  %s = iterate %n (%i, %acc = %c) {
    %nxt = i64.add %acc, %i
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let ro_u8_over_fn =
            parse_pcc_mem_ssa_function(ro_u8_over_src, "r38_unb_ro_u8_over").unwrap();
        assert_eq!(
            derive_unbounded_loop_spec(&ro_u8_over_fn)
                .expect_err("unbounded read-only BufU8 u64::MAX static overflow MUST fail closed")
                .code,
            "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
        );
    }

    #[test]
    fn r38_p2_3_rejects_noncanonical_bounded_lengths_in_live_and_unbounded_verification() {
        // 1. Offline `recompute_mem_stmt_blake3` MUST reject non-empty `bounded_lengths` for ALL
        //    4 unbounded proof modes with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID`.
        let loop_src = r#"
fn r38_unb_bl(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "r38_unb_bl").unwrap();
        for mode in [
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            let err = recompute_mem_stmt_blake3(mode, &[0xC3], &loop_fn, &[0, 1], 0, 0)
                .expect_err("unbounded recompute_mem_stmt_blake3 with non-empty bounded_lengths MUST fail");
            assert_eq!(
                err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "mode {mode:?} returned unexpected error code"
            );
        }

        // 2. Live `run_verify_mem_pcc` MUST reject a loop-free bounded ELF whose embedded
        //    `.note.noble.proof` carries non-empty `bounded_lengths: [0, 1]` instead of silently
        //    stripping it via `compute_effective_bounded_lengths`!
        let lf_src = "fn r38_live_lf(buf %b) -> i64 {\n  %v = buf.load %b, 0\n  ret %v\n}\n";
        let fn_bytes = [0x48u8, 0x8B, 0x07, 0xC3];
        let base_elf = crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r38_live_lf", &fn_bytes);
        let note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r38_live_lf".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: lf_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(lf_src),
            bounded_lengths: vec![0, 1],
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: Vec::new(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let elf_with_note = embed_mem_pcc_note_in_elf(&base_elf, &note).unwrap();
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r38-p2-3-live-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();
        let elf_path = tmp_dir.join("r38_live_lf.o");
        let ssa_path = tmp_dir.join("r38_live_lf.nssa");
        fs::write(&elf_path, &elf_with_note).unwrap();
        fs::write(&ssa_path, lf_src).unwrap();

        let args = VerifyMemPccArgs {
            elf_path,
            fn_name: "r38_live_lf".to_string(),
            expected_ssa_path: ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        };
        let fail = run_verify_mem_pcc(&args).expect_err(
            "live run_verify_mem_pcc MUST reject non-empty bounded_lengths on loop-free note",
        );
        let _ = fs::remove_dir_all(&tmp_dir);
        assert_eq!(fail.error.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
    }

    #[test]
    fn r38_p2_4_derive_unbounded_loop_spec_bounds_checks_loop_bound_param() {
        let loop_src = r#"
fn r38_bad_bp(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let base_fn = parse_pcc_mem_ssa_function(loop_src, "r38_bad_bp").unwrap();

        // Out-of-bounds `loop_bound_param: Some(99)` MUST return `E_PCC_MEM_INVALID_AST_INVARIANT`
        // without panicking!
        let mut oob_fn = base_fn.clone();
        oob_fn.loop_bound_param = Some(99);
        let err_oob = derive_unbounded_loop_spec(&oob_fn)
            .expect_err("out-of-bounds loop_bound_param MUST fail closed without panicking");
        assert_eq!(err_oob.code, "E_PCC_MEM_INVALID_AST_INVARIANT");

        // Non-I64 `loop_bound_param: Some(0)` (points to `BufU8` param) MUST also return
        // `E_PCC_MEM_INVALID_AST_INVARIANT`!
        let mut non_i64_fn = base_fn;
        non_i64_fn.loop_bound_param = Some(0);
        let err_kind = derive_unbounded_loop_spec(&non_i64_fn)
            .expect_err("non-I64 loop_bound_param MUST fail closed");
        assert_eq!(err_kind.code, "E_PCC_MEM_INVALID_AST_INVARIANT");
    }

    #[test]
    fn r40_p1_3_literal_loop_bound_independent_of_clause_case_both_directions() {
        let nonce = "0123456789abcdef0123456789abcdef";

        // 1. Function with BOTH a parameter-bound loop (`for %i = 0 .. %n` reading `%buf_dyn[%i]`)
        //    AND a literal 1-trip loop (`for %j = 0 .. 1` reading `%buf_lit[%j]`):
        //    - Clause `n = 4`: `%buf_dyn` has length `4#64`, `%buf_lit` has length `1#64` (NOT `4#64`!).
        //    - Clause `n = 0`: `%buf_dyn` has length `0#64`, `%buf_lit` has length `1#64` (NOT `0#64`!).
        let mixed_src = r#"
fn r40_mixed_dyn_lit(buf.u8 %buf_dyn, buf.u8 %buf_lit, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %v1 = buf.load.u8 %buf_dyn, %i
  }
  for %j = 0 .. 1 {
    %v2 = buf.load.u8 %buf_lit, %j
  }
  ret 0
}
"#;
        let mixed_fn = parse_pcc_mem_ssa_function(mixed_src, "r40_mixed_dyn_lit").unwrap();
        assert_eq!(mixed_fn.loop_bound_param, Some(2));

        // Direct checked byte-length derivation for BOTH directions (`n = 4` and `n = 0`).
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_fn.params[0], &mixed_fn, Some(4)).unwrap(),
            Some(4)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_fn.params[1], &mixed_fn, Some(4)).unwrap(),
            Some(1)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_fn.params[0], &mixed_fn, Some(0)).unwrap(),
            Some(0)
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&mixed_fn.params[1], &mixed_fn, Some(0)).unwrap(),
            Some(1)
        );

        // Rendered Lean clauses MUST emit exact `(init.rdi, 4#64), (init.rsi, 1#64)` for `n = 4`
        // and `(init.rdi, 0#64), (init.rsi, 1#64)` for `n = 0`!
        let mixed_scope = ValidatedBoundedMemScope::new(&mixed_fn, &[0, 4], 4).unwrap();
        let (mixed_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &mixed_scope, 64, nonce).unwrap();
        assert!(
            mixed_lean.contains("init.readable = [(init.rdi, 0#64), (init.rsi, 1#64)]"),
            "n=0 clause MUST keep %buf_lit at 1#64 (not 0#64!), got:\n{mixed_lean}"
        );
        assert!(
            mixed_lean.contains("init.readable = [(init.rdi, 4#64), (init.rsi, 1#64)]"),
            "n=4 clause MUST keep %buf_lit at 1#64 (not 4#64!), got:\n{mixed_lean}"
        );
        assert!(!mixed_lean.contains("(init.rsi, 0#64)"));
        assert!(!mixed_lean.contains("(init.rsi, 4#64)"));

        // 2. Literal 0-trip loop (`for %j = 0 .. 0`) -> `0#64` independent of `n`,
        //    and literal 2-trip loop with `offset = 3` -> `5#64` independent of `n`.
        let zero_and_off_src = r#"
fn r40_lit_zero_and_off(buf.u8 %buf_zero, buf.u8 %buf_off, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %nop = i64.add %i, 0
  }
  for %j = 0 .. 0 {
    %v0 = buf.load.u8 %buf_zero, %j
  }
  for %k = 0 .. 2 {
    %idx = i64.add %k, 3
    %v1 = buf.load.u8 %buf_off, %idx
  }
  ret 0
}
"#;
        let zoff_fn =
            parse_pcc_mem_ssa_function(zero_and_off_src, "r40_lit_zero_and_off").unwrap();
        for clause_n in [None, Some(0), Some(1), Some(4)] {
            assert_eq!(
                derive_checked_param_byte_len_u64(&zoff_fn.params[0], &zoff_fn, clause_n).unwrap(),
                Some(0),
                "literal 0-trip loop must yield 0 bytes for clause_n={clause_n:?}"
            );
            assert_eq!(
                derive_checked_param_byte_len_u64(&zoff_fn.params[1], &zoff_fn, clause_n).unwrap(),
                Some(5),
                "literal 2-trip loop with offset 3 must yield 5 bytes for clause_n={clause_n:?}"
            );
        }
        let zoff_scope = ValidatedBoundedMemScope::new(&zoff_fn, &[0, 4], 4).unwrap();
        let (zoff_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &zoff_scope, 64, nonce).unwrap();
        assert!(zoff_lean.contains("init.readable = [(init.rdi, 0#64), (init.rsi, 5#64)]"));
        assert!(!zoff_lean.contains("(init.rdi, 4#64)"));
        assert!(!zoff_lean.contains("(init.rsi, 7#64)"));

        // 3. R40-P1-4: Exact `MonotoneLoopAcc` extent (`0` on zero trips, `(bound + offset) * stride`
        //    on positive trips — NEVER `bound + 1 + offset`!).
        // 3a. Literal 2-trip loop storing at `%acc` (indices 0 and 1, unit stride) -> EXACTLY `2#64` bytes (NOT `3#64`!).
        let lit_acc_src = r#"
fn r40_lit_acc(buf.u8 %out, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %nop = i64.add %i, 0
  }
  %res = iterate 2 (%j, %acc = 0) {
    buf.store.u8 %out, %acc, %j
    %nxt = i64.add %acc, 1
    yield %nxt
  }
  ret %res
}
"#;
        let lit_acc_fn = parse_pcc_mem_ssa_function(lit_acc_src, "r40_lit_acc").unwrap();
        for clause_n in [None, Some(0), Some(4)] {
            assert_eq!(
                derive_checked_param_byte_len_u64(&lit_acc_fn.params[0], &lit_acc_fn, clause_n)
                    .unwrap(),
                Some(2),
                "literal monotone acc with k=2 must yield EXACTLY 2 bytes (NOT 3!) for clause_n={clause_n:?}"
            );
        }
        let lit_acc_scope = ValidatedBoundedMemScope::new(&lit_acc_fn, &[0, 4], 4).unwrap();
        let (lit_acc_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &lit_acc_scope, 64, nonce).unwrap();
        assert!(
            lit_acc_lean.contains("(init.rdi, 2#64)"),
            "literal 2-trip MonotoneLoopAcc must emit 2#64, got:\n{lit_acc_lean}"
        );
        assert!(
            !lit_acc_lean.contains("(init.rdi, 3#64)"),
            "literal 2-trip MonotoneLoopAcc must NOT emit 3#64"
        );

        // 3b. Zero-trip loop (`bound = 0`) storing at `%acc` -> EXACTLY `0#64` bytes (NOT `1#64`!),
        //     and positive `bound = 2` with `offset = 3` -> EXACTLY `5#64` bytes (NOT `6#64`!).
        let acc_zero_and_off_src = r#"
fn r41_acc_zero_and_off(buf.u8 %out_zero, buf.u8 %out_off, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %nop = i64.add %i, 0
  }
  %r0 = iterate 0 (%j, %a0 = 0) {
    buf.store.u8 %out_zero, %a0, %j
    %n0 = i64.add %a0, 1
    yield %n0
  }
  %s_off = slice.view.u8 %out_off, 3, 2
  %r1 = iterate 2 (%k, %a1 = 0) {
    slice.store.u8 %s_off, %a1, %k
    %n1 = i64.add %a1, 1
    yield %n1
  }
  ret %r1
}
"#;
        let acc_zoff_fn =
            parse_pcc_mem_ssa_function(acc_zero_and_off_src, "r41_acc_zero_and_off").unwrap();
        for clause_n in [None, Some(0), Some(4)] {
            assert_eq!(
                derive_checked_param_byte_len_u64(&acc_zoff_fn.params[0], &acc_zoff_fn, clause_n)
                    .unwrap(),
                Some(0),
                "zero-trip MonotoneLoopAcc must yield EXACTLY 0 bytes (NOT 1!) for clause_n={clause_n:?}"
            );
            assert_eq!(
                derive_checked_param_byte_len_u64(&acc_zoff_fn.params[1], &acc_zoff_fn, clause_n)
                    .unwrap(),
                Some(5),
                "k=2 offset=3 MonotoneLoopAcc must yield EXACTLY 5 bytes (NOT 6!) for clause_n={clause_n:?}"
            );
        }
        let acc_zoff_scope = ValidatedBoundedMemScope::new(&acc_zoff_fn, &[0, 4], 4).unwrap();
        let (acc_zoff_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &acc_zoff_scope, 64, nonce).unwrap();
        assert!(acc_zoff_lean.contains("(init.rdi, 0#64)"));
        assert!(!acc_zoff_lean.contains("(init.rdi, 1#64)"));
        assert!(acc_zoff_lean.contains("(init.rsi, 5#64)"));
        assert!(!acc_zoff_lean.contains("(init.rsi, 6#64)"));

        // 3c. Parameter-bound `MonotoneLoopAcc` at `n = 0` -> `0#64` bytes; at `n = 4` -> `4#64` bytes!
        let param_acc_src = r#"
fn r41_param_acc(buf.u8 %out, %n: i64) -> i64 {
  %res = iterate %n (%i, %acc = 0) {
    buf.store.u8 %out, %acc, %i
    %nxt = i64.add %acc, 1
    yield %nxt
  }
  ret %res
}
"#;
        let param_acc_fn = parse_pcc_mem_ssa_function(param_acc_src, "r41_param_acc").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&param_acc_fn.params[0], &param_acc_fn, Some(0))
                .unwrap(),
            Some(0),
            "param-bound MonotoneLoopAcc at n=0 must yield 0 bytes"
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&param_acc_fn.params[0], &param_acc_fn, Some(4))
                .unwrap(),
            Some(4),
            "param-bound MonotoneLoopAcc at n=4 must yield 4 bytes (NOT 5!)"
        );
        let param_acc_scope = ValidatedBoundedMemScope::new(&param_acc_fn, &[0, 4], 4).unwrap();
        let (param_acc_lean, _) =
            render_mem_btv_lean_module_with_nonce(&[0xC3], &param_acc_scope, 64, nonce).unwrap();
        assert!(param_acc_lean.contains("(init.rdi, 0#64)"));
        assert!(param_acc_lean.contains("(init.rdi, 4#64)"));
        assert!(!param_acc_lean.contains("(init.rdi, 5#64)"));

        // 3d. `derive_unbounded_loop_spec` also computes exact `MonotoneLoopAcc` writable words:
        //     `Literal(0)` -> `0` words; `Literal(2)` with `offset = 3` -> `5` words (NOT 6!).
        let unb_acc_zero_src = r#"
fn r41_unb_acc_zero(buf %out, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %nop = i64.add %i, 0
  }
  %r0 = iterate 0 (%j, %acc = 0) {
    buf.store %out, %acc, %j
    %nxt = i64.add %acc, 1
    yield %nxt
  }
  ret %r0
}
"#;
        let unb_acc_zero_fn =
            parse_pcc_mem_ssa_function(unb_acc_zero_src, "r41_unb_acc_zero").unwrap();
        assert_eq!(
            derive_unbounded_loop_spec(&unb_acc_zero_fn)
                .unwrap()
                .writable_words,
            0
        );
        let unb_acc_off_src = r#"
fn r41_unb_acc_off(buf %out, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %nop = i64.add %i, 0
  }
  %s_off = slice.view %out, 3, 2
  %r1 = iterate 2 (%j, %acc = 0) {
    slice.store %s_off, %acc, %j
    %nxt = i64.add %acc, 1
    yield %nxt
  }
  ret %r1
}
"#;
        let unb_acc_off_fn =
            parse_pcc_mem_ssa_function(unb_acc_off_src, "r41_unb_acc_off").unwrap();
        assert_eq!(
            derive_unbounded_loop_spec(&unb_acc_off_fn)
                .unwrap()
                .writable_words,
            5
        );

        // 4. Two distinct parameter loop bounds MUST fail closed with `E_PCC_MEM_UNBOUNDED_INDEX_EXPR`
        //    in `derive_checked_param_byte_len_u64` (never substituting `concrete_bound` for a
        //    mismatched param!).
        let two_param_src = r#"
fn r40_two_param(buf.u8 %a, buf.u8 %b, %n: i64, %m: i64) -> i64 {
  for %i = 0 .. %n {
    %v1 = buf.load.u8 %a, %i
  }
  for %j = 0 .. %m {
    %v2 = buf.load.u8 %b, %j
  }
  ret 0
}
"#;
        let two_param_fn = parse_pcc_mem_ssa_function(two_param_src, "r40_two_param").unwrap();
        assert_eq!(
            derive_checked_param_byte_len_u64(&two_param_fn.params[0], &two_param_fn, Some(4))
                .expect_err("mismatched Param loop bound MUST fail closed")
                .code,
            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR"
        );
        assert_eq!(
            derive_checked_param_byte_len_u64(&two_param_fn.params[1], &two_param_fn, Some(4))
                .expect_err("second mismatched Param loop bound MUST fail closed")
                .code,
            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR"
        );
    }

    #[test]
    fn r40_p2_1_scalar_stack_bound_rejects_unsupported_modrm_extensions() {
        // Negative controls: unsupported ModRM `/reg` extensions MUST fail closed with
        // `E_PCC_MEM_UNSUPPORTED_OPCODE`!
        let unsupported_cases: &[(&str, &[u8])] = &[
            ("0xFF /2 (call r/m64)", &[0xFF, 0xD0, 0xC3]),
            ("0xFF /6 (push [rax])", &[0xFF, 0x30, 0xC3]),
            ("0xFF /6 (push rax)", &[0xFF, 0xF0, 0xC3]),
            ("0xFF /4 (jmp r/m64)", &[0xFF, 0xE0, 0xC3]),
            ("0xFE /2 (invalid 8-bit group)", &[0xFE, 0xD0, 0xC3]),
            (
                "0xC7 /1 (unsupported mov-imm ext)",
                &[0x48, 0xC7, 0xC8, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            ("0xC6 /1 (unsupported mov8-imm ext)", &[0xC6, 0xC8, 0x01, 0xC3]),
            ("0x83 /2 (adc r/m64, imm8)", &[0x48, 0x83, 0xD0, 0x01, 0xC3]),
            ("0x83 /3 (sbb r/m64, imm8)", &[0x48, 0x83, 0xD8, 0x01, 0xC3]),
            (
                "0x81 /2 (adc r/m64, imm32)",
                &[0x48, 0x81, 0xD0, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            ("0x80 /2 (adc r/m8, imm8)", &[0x80, 0xD0, 0x01, 0xC3]),
            ("0xF6 /4 (mul r/m8)", &[0xF6, 0xE0, 0xC3]),
            ("0xF7 /4 (mul r/m64)", &[0x48, 0xF7, 0xE0, 0xC3]),
            ("0xF7 /7 (idiv r/m64)", &[0x48, 0xF7, 0xF8, 0xC3]),
            ("0xC1 /2 (rcl r64, imm8)", &[0x48, 0xC1, 0xD0, 0x01, 0xC3]),
            ("0xD1 /2 (rcl r64, 1)", &[0x48, 0xD1, 0xD0, 0xC3]),
            ("0xD3 /6 (sal alias)", &[0x48, 0xD3, 0xF0, 0xC3]),
            ("0xC1 /4 on memory dst", &[0x48, 0xC1, 0x20, 0x01, 0xC3]),
        ];
        for (label, bytes) in unsupported_cases {
            let err = derive_scalar_stack_bound_bytes(bytes)
                .expect_err(&format!("{label} MUST fail closed"));
            assert_eq!(
                err.code, "E_PCC_MEM_UNSUPPORTED_OPCODE",
                "wrong error code for {label}: {err}"
            );
        }

        // Positive controls: Lean-supported extensions continue to decode accurately.
        let valid_bytes: Vec<u8> = vec![
            0x48, 0x83, 0xEC, 0x10, // sub rsp, 16 (0x83 /5 -> +16 stack bytes)
            0x48, 0xFF, 0xC0, // inc rax (0xFF /0)
            0x48, 0xFF, 0xC8, // dec rax (0xFF /1)
            0x48, 0xC7, 0xC0, 0x01, 0x00, 0x00, 0x00, // mov rax, 1 (0xC7 /0)
            0x48, 0xF7, 0xD8, // neg rax (0xF7 /3)
            0x48, 0xC1, 0xE0, 0x02, // shl rax, 2 (0xC1 /4)
            0x48, 0x83, 0xC4, 0x10, // add rsp, 16 (0x83 /0)
            0xC3, // ret
        ];
        assert_eq!(derive_scalar_stack_bound_bytes(&valid_bytes).unwrap(), 16);
    }

    #[test]
    fn r40_p2_2_validates_original_note_and_caller_bounded_lengths_before_normalization() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r40-p2-2-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let lf_src = "fn r40_p2_2_lf(buf %b) -> i64 {\n  %v = buf.load %b, 0\n  ret %v\n}\n";
        let loop_src = r#"
fn r40_p2_2_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let fn_bytes = [0x48u8, 0x8B, 0x07, 0xC3];
        let lf_elf = crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r40_p2_2_lf", &fn_bytes);
        let loop_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r40_p2_2_loop", &fn_bytes);

        let lf_elf_path = tmp_dir.join("r40_lf.o");
        let lf_ssa_path = tmp_dir.join("r40_lf.nssa");
        let loop_elf_path = tmp_dir.join("r40_loop.o");
        let loop_ssa_path = tmp_dir.join("r40_loop.nssa");
        fs::write(&lf_elf_path, &lf_elf).unwrap();
        fs::write(&lf_ssa_path, lf_src).unwrap();
        fs::write(&loop_elf_path, &loop_elf).unwrap();
        fs::write(&loop_ssa_path, loop_src).unwrap();

        // 1. `run_prove_mem_btv` MUST reject non-empty `bounded_lengths` on a loop-free function!
        let prove_lf_err = run_prove_mem_btv(&ProveMemBtvArgs {
            elf_path: lf_elf_path.clone(),
            ssa_path: lf_ssa_path.clone(),
            fn_name: "r40_p2_2_lf".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            out_elf_path: None,
            bounded_lengths: vec![0, 1],
            max_unroll: 4,
            fuel: 64,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: ProofMode::Bounded,
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("run_prove_mem_btv MUST reject non-empty bounded_lengths on loop-free fn");
        assert_eq!(prove_lf_err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");

        // 2. `run_prove_mem_btv` MUST reject non-empty `bounded_lengths` in ALL unbounded modes!
        for mode in [
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            let err = run_prove_mem_btv(&ProveMemBtvArgs {
                elf_path: loop_elf_path.clone(),
                ssa_path: loop_ssa_path.clone(),
                fn_name: "r40_p2_2_loop".to_string(),
                proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                out_elf_path: None,
                bounded_lengths: vec![0, 1],
                max_unroll: 4,
                fuel: 64,
                timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                proof_mode: mode,
                cold_verify: false,
                trust: LeanTrustOptions::default(),
            })
            .expect_err("run_prove_mem_btv MUST reject non-empty bounded_lengths in unbounded mode");
            assert_eq!(err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        }

        // 3. `run_verify_mem_pcc` MUST validate the embedded note's original `bounded_lengths`
        //    independently BEFORE considering any caller override `args.bounded_lengths`, AND
        //    reject `args.bounded_lengths == Some(nonempty)` on a loop-free function or
        //    `args.bounded_lengths == Some(empty)` on ANY function!
        let make_lf_note = |bounded_lengths: Vec<u64>| NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r40_p2_2_lf".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: lf_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(lf_src),
            bounded_lengths,
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: Vec::new(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };

        // 3a. Bad loop-free note (`bounded_lengths: [0, 1]`) with caller override `Some([0, 2])`:
        let bad_note_elf = embed_mem_pcc_note_in_elf(&lf_elf, &make_lf_note(vec![0, 1])).unwrap();
        let bad_note_elf_path = tmp_dir.join("r40_lf_bad_note.o");
        fs::write(&bad_note_elf_path, &bad_note_elf).unwrap();
        let err_note_and_override = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: bad_note_elf_path,
            fn_name: "r40_p2_2_lf".to_string(),
            expected_ssa_path: lf_ssa_path.clone(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: Some(vec![0, 2]),
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("bad loop-free note with caller override MUST fail closed");
        assert_eq!(
            err_note_and_override.error.code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );
        assert!(
            err_note_and_override.error.message.contains("embedded note"),
            "original note bounded_lengths MUST be validated BEFORE caller override: {}",
            err_note_and_override.error.message
        );

        // 3b. Clean loop-free note (`bounded_lengths: []`) with caller `Some([0, 1])` AND `Some([])`:
        let clean_note_elf = embed_mem_pcc_note_in_elf(&lf_elf, &make_lf_note(Vec::new())).unwrap();
        let clean_note_elf_path = tmp_dir.join("r40_lf_clean_note.o");
        fs::write(&clean_note_elf_path, &clean_note_elf).unwrap();
        for caller_bounds in [Some(vec![0, 1]), Some(Vec::new())] {
            let err = run_verify_mem_pcc(&VerifyMemPccArgs {
                elf_path: clean_note_elf_path.clone(),
                fn_name: "r40_p2_2_lf".to_string(),
                expected_ssa_path: lf_ssa_path.clone(),
                proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                bounded_lengths: caller_bounds.clone(),
                max_unroll: None,
                fuel: None,
                timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                proof_mode: Some(ProofMode::Bounded),
                cold_verify: false,
                independent_kernel: false,
                trust: LeanTrustOptions::default(),
            })
            .expect_err(&format!(
                "loop-free verify with caller bounded_lengths={caller_bounds:?} MUST fail closed"
            ));
            assert_eq!(err.error.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        }

        // 4. `R39-P2-6`: `recompute_mem_stmt_blake3` MUST reject non-zero `max_unroll` across ALL 4
        //    unbounded proof modes with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID`!
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "r40_p2_2_loop").unwrap();
        for mode in [
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            let err = recompute_mem_stmt_blake3(mode, &[0xC3], &loop_fn, &[], 4, 0)
                .expect_err("unbounded recompute_mem_stmt_blake3 with max_unroll=4 MUST fail");
            assert_eq!(
                err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "mode {mode:?} returned unexpected error code"
            );
        }

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r41_p2_validates_note_bounded_lengths_against_note_max_unroll_before_caller_override() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r41-p2-note-pair-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let loop_src = r#"
fn r41_note_pair_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let fn_bytes = [0xC3u8];
        let loop_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r41_note_pair_loop", &fn_bytes);
        let loop_ssa_path = tmp_dir.join("r41_loop.nssa");
        fs::write(&loop_ssa_path, loop_src).unwrap();

        // Embedded note claims `bounded_lengths: [8], max_unroll: 4` (invalid: 8 > 4!).
        let bad_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r41_note_pair_loop".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: loop_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(loop_src),
            bounded_lengths: vec![8],
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: vec!["%out".to_string()],
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let bad_elf = embed_mem_pcc_note_in_elf(&loop_elf, &bad_note).unwrap();
        let bad_elf_path = tmp_dir.join("r41_bad_note_pair.o");
        fs::write(&bad_elf_path, &bad_elf).unwrap();

        // 1. Caller override `args.bounded_lengths = Some(vec![1, 2])` MUST NOT mask the invalid
        //    embedded note `(bounded_lengths: [8], max_unroll: 4)`!
        let err_override_bounds = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: bad_elf_path.clone(),
            fn_name: "r41_note_pair_loop".to_string(),
            expected_ssa_path: loop_ssa_path.clone(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: Some(vec![1, 2]),
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("note with bounded_lengths=[8], max_unroll=4 MUST fail even with caller override [1, 2]");
        assert_eq!(
            err_override_bounds.error.code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );
        assert!(
            err_override_bounds.error.message.contains("exceeding note max_unroll"),
            "expected note max_unroll error message, got: {}",
            err_override_bounds.error.message
        );

        // 2. Caller override `args.max_unroll = Some(8)` MUST ALSO fail closed on the invalid note!
        let err_override_unroll = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: bad_elf_path,
            fn_name: "r41_note_pair_loop".to_string(),
            expected_ssa_path: loop_ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: None,
            max_unroll: Some(8),
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("note with bounded_lengths=[8], max_unroll=4 MUST fail even with caller max_unroll=8");
        assert_eq!(
            err_override_unroll.error.code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r41_p2_tightens_lea_movsxd_and_rip_relative_modrm_in_stack_scanner() {
        let forbidden_cases: &[(&str, &[u8])] = &[
            ("register-operand LEA (mod=3)", &[0x48, 0x8D, 0xC0, 0xC3]),
            (
                "0x66-prefixed LEA",
                &[0x66, 0x48, 0x8D, 0x47, 0x08, 0xC3],
            ),
            ("non-REX.W MOVSXD reg", &[0x63, 0xC0, 0xC3]),
            ("non-REX.W MOVSXD mem", &[0x63, 0x07, 0xC3]),
            (
                "RIP-relative MOV (mod=0, rm=5)",
                &[0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "RIP-relative LEA (mod=0, rm=5)",
                &[0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "RIP-relative MOVSXD (mod=0, rm=5)",
                &[0x48, 0x63, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "RIP-relative 0x0F 0xB6 movzx (mod=0, rm=5)",
                &[0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
        ];
        for (label, bytes) in forbidden_cases {
            let err_scalar = derive_scalar_stack_bound_bytes(bytes)
                .expect_err(&format!("scalar scanner MUST reject {label}"));
            assert_eq!(
                err_scalar.code, "E_PCC_MEM_UNSUPPORTED_OPCODE",
                "wrong scalar error code for {label}: {err_scalar}"
            );
            let err_vec = derive_vector_stack_bound_bytes(bytes)
                .expect_err(&format!("vector scanner MUST reject {label}"));
            assert_eq!(
                err_vec.code, "E_PCC_MEM_UNSUPPORTED_OPCODE",
                "wrong vector error code for {label}: {err_vec}"
            );
        }

        // Positive controls: valid memory-operand `LEA` and `REX.W MOVSXD` succeed.
        let valid_lea_movsxd: &[u8] = &[
            0x48, 0x8D, 0x47, 0x08, // lea rax, [rdi + 8]
            0x48, 0x63, 0xC0, // movsxd rax, eax
            0x48, 0x63, 0x07, // movsxd rax, dword ptr [rdi]
            0xC3, // ret
        ];
        assert_eq!(derive_scalar_stack_bound_bytes(valid_lea_movsxd).unwrap(), 0);
        assert_eq!(derive_vector_stack_bound_bytes(valid_lea_movsxd).unwrap(), 0);
    }

    #[test]
    fn r41_p2_strict_vector_stack_bound_scanner_decodes_all_simd_templates_and_fails_closed() {
        // Real Noble 231-byte AVX2 nibble-LUT template (`AVX2_TEMPLATE_BASE`).
        let avx2_template: &[u8] = &[
            0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xD8, 0x00, 0x00, 0x00, 0x45, 0x31, 0xC0,
            0x48, 0x83, 0xFA, 0x20, 0x0F, 0x82, 0x9D, 0x00, 0x00, 0x00, 0xB9, 0x0F, 0x00, 0x00,
            0x00, 0xC5, 0xF9, 0x6E, 0xC1, 0xC4, 0xE2, 0x7D, 0x78, 0xC0, 0x48, 0xB9, 0x00, 0x00,
            0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9, 0x00,
            0x00, 0x07, 0x02, 0x00, 0x03, 0x00, 0x00, 0xC4, 0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1,
            0x6C, 0xCA, 0xC4, 0xE3, 0x75, 0x38, 0xC9, 0x01, 0xB9, 0x01, 0x00, 0x02, 0x04, 0xC5,
            0xF9, 0x6E, 0xD1, 0xC4, 0xE3, 0x6D, 0x38, 0xD2, 0x01, 0xC5, 0xE1, 0xEF, 0xDB, 0x48,
            0x89, 0xD1, 0x48, 0x83, 0xE1, 0xE0, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
            0xC4, 0xA1, 0x7E, 0x6F, 0x24, 0x07, 0xC5, 0xD5, 0x71, 0xD4, 0x04, 0xC5, 0xDD, 0xDB,
            0xE0, 0xC4, 0xE2, 0x75, 0x00, 0xE4, 0xC5, 0xD5, 0xDB, 0xE8, 0xC4, 0xE2, 0x6D, 0x00,
            0xED, 0xC5, 0xD5, 0xDB, 0xE4, 0xC5, 0xDD, 0x74, 0xE3, 0xC5, 0x7D, 0xD7, 0xCC, 0x41,
            0xF7, 0xD1, 0xF3, 0x45, 0x0F, 0xB8, 0xC9, 0x4C, 0x01, 0xC8, 0x49, 0x83, 0xC0, 0x20,
            0x49, 0x39, 0xC8, 0x72, 0xC3, 0xC5, 0xF8, 0x77, 0x49, 0x39, 0xD0, 0x73, 0x2E, 0x49,
            0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90, 0x42, 0x0F, 0xB6, 0x0C,
            0x07, 0x45, 0x31, 0xD2, 0x80, 0xF9, 0x40, 0x41, 0x0F, 0x92, 0xC2, 0x4D, 0x89, 0xCB,
            0x49, 0xD3, 0xEB, 0x45, 0x21, 0xDA, 0x4C, 0x01, 0xD0, 0x49, 0xFF, 0xC0, 0x49, 0x39,
            0xD0, 0x72, 0xDD, 0x48, 0x89, 0x06, 0xC3,
        ];
        assert_eq!(avx2_template.len(), 231);
        assert_eq!(
            derive_vector_stack_bound_bytes(avx2_template)
                .expect("strict vector scanner must accept real 231-byte AVX2 template"),
            0
        );

        // Real Noble 283-byte AVX-512BW full-u8 nibble-LUT template (`AVX512_SEG0..4`).
        let mut avx512_template: Vec<u8> = Vec::with_capacity(283);
        avx512_template.extend_from_slice(&[
            0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0x0C, 0x01, 0x00, 0x00, 0xB9, 0x0F, 0x00,
            0x00, 0x00, 0x62, 0xF2, 0x7D, 0x48, 0x7A, 0xC1, 0x48, 0xB9,
        ]);
        avx512_template.extend_from_slice(&[0u8; 8]);
        avx512_template.extend_from_slice(&[0xC4, 0xE1, 0xF9, 0x6E, 0xC9, 0x48, 0xB9]);
        avx512_template.extend_from_slice(&[0u8; 8]);
        avx512_template.extend_from_slice(&[
            0xC4, 0xE1, 0xF9, 0x6E, 0xD1, 0xC5, 0xF1, 0x6C, 0xCA, 0x62, 0xF3, 0xF5, 0x48, 0x43,
            0xC9, 0x00, 0x48, 0xB9,
        ]);
        avx512_template.extend_from_slice(&[0u8; 8]);
        avx512_template.extend_from_slice(&[0xC4, 0xE1, 0xF9, 0x6E, 0xD1, 0x48, 0xB9]);
        avx512_template.extend_from_slice(&[0u8; 8]);
        avx512_template.extend_from_slice(&[
            0xC4, 0xE1, 0xF9, 0x6E, 0xD9, 0xC5, 0xE9, 0x6C, 0xD3, 0x62, 0xF3, 0xED, 0x48, 0x43,
            0xD2, 0x00, 0x45, 0x31, 0xC0, 0x48, 0x89, 0xD1, 0x48, 0x83, 0xE1, 0xC0, 0x74, 0x4E,
            0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00, 0x62, 0xB1,
            0x7F, 0x48, 0x6F, 0x24, 0x07, 0x62, 0xF1, 0x55, 0x48, 0x71, 0xD4, 0x04, 0x62, 0xF1,
            0xDD, 0x48, 0xDB, 0xE0, 0x62, 0xF2, 0x75, 0x48, 0x00, 0xE4, 0x62, 0xF1, 0xD5, 0x48,
            0xDB, 0xE8, 0x62, 0xF2, 0x6D, 0x48, 0x00, 0xED, 0x62, 0xF2, 0x55, 0x48, 0x26, 0xCC,
            0xC4, 0x61, 0xFB, 0x93, 0xC9, 0xF3, 0x4D, 0x0F, 0xB8, 0xC9, 0x4C, 0x01, 0xC8, 0x49,
            0x83, 0xC0, 0x40, 0x49, 0x39, 0xC8, 0x72, 0xBE, 0x48, 0x89, 0xD1, 0x4C, 0x29, 0xC1,
            0x74, 0x4A, 0x41, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x49, 0xD3, 0xE1, 0x49, 0xFF, 0xC9,
            0xC4, 0xC1, 0xFB, 0x92, 0xD1, 0x62, 0xB1, 0x7F, 0xCA, 0x6F, 0x24, 0x07, 0x62, 0xF1,
            0x55, 0x48, 0x71, 0xD4, 0x04, 0x62, 0xF1, 0xDD, 0x48, 0xDB, 0xE0, 0x62, 0xF2, 0x75,
            0x48, 0x00, 0xE4, 0x62, 0xF1, 0xD5, 0x48, 0xDB, 0xE8, 0x62, 0xF2, 0x6D, 0x48, 0x00,
            0xED, 0x62, 0xF2, 0x55, 0x4A, 0x26, 0xCC, 0xC4, 0x61, 0xFB, 0x93, 0xC9, 0xF3, 0x4D,
            0x0F, 0xB8, 0xC9, 0x4C, 0x01, 0xC8, 0xC5, 0xF8, 0x77, 0x48, 0x89, 0x06, 0xC3,
        ]);
        assert_eq!(avx512_template.len(), 283);
        assert_eq!(
            derive_vector_stack_bound_bytes(&avx512_template)
                .expect("strict vector scanner must accept real 283-byte AVX-512BW template"),
            0
        );

        // Real Noble 191-byte RESP AVX-512BW + BMI1/BMI2 template (`RESP_INDEX_AVX512_TEMPLATE_BASE`).
        let resp_template: &[u8] = &[
            0x31, 0xC0, 0x48, 0x85, 0xD2, 0x0F, 0x8E, 0xB3, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC9,
            0x0F, 0x8E, 0xAA, 0x00, 0x00, 0x00, 0x41, 0xB8, 0x0A, 0x00, 0x00, 0x00, 0x62, 0xD2,
            0x7D, 0x48, 0x7A, 0xC0, 0x45, 0x31, 0xC9, 0x49, 0x89, 0xD0, 0x49, 0x83, 0xE0, 0xC0,
            0x74, 0x3B, 0x62, 0xB1, 0x7F, 0x48, 0x6F, 0x0C, 0x0F, 0x62, 0xF1, 0x75, 0x48, 0x74,
            0xC8, 0xC4, 0x61, 0xFB, 0x93, 0xD1, 0x4D, 0x85, 0xD2, 0x74, 0x1B, 0xF3, 0x4D, 0x0F,
            0xBC, 0xDA, 0x4D, 0x01, 0xCB, 0x4C, 0x89, 0x1C, 0xC6, 0x48, 0xFF, 0xC0, 0x48, 0x39,
            0xC8, 0x74, 0x64, 0xC4, 0xC2, 0xA8, 0xF3, 0xCA, 0x75, 0xE5, 0x49, 0x83, 0xC1, 0x40,
            0x4D, 0x39, 0xC1, 0x72, 0xC5, 0x49, 0x89, 0xD0, 0x4D, 0x29, 0xC8, 0x74, 0x4C, 0x49,
            0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF, 0x41, 0xBB, 0x40, 0x00, 0x00, 0x00, 0x4D, 0x29,
            0xC3, 0xC4, 0x42, 0xA3, 0xF7, 0xD2, 0xC4, 0xC1, 0xFB, 0x92, 0xD2, 0x62, 0xB1, 0x7F,
            0xCA, 0x6F, 0x0C, 0x0F, 0x62, 0xF1, 0x75, 0x4A, 0x74, 0xC8, 0xC4, 0x61, 0xFB, 0x93,
            0xD1, 0x4D, 0x85, 0xD2, 0x74, 0x1B, 0xF3, 0x4D, 0x0F, 0xBC, 0xDA, 0x4D, 0x01, 0xCB,
            0x4C, 0x89, 0x1C, 0xC6, 0x48, 0xFF, 0xC0, 0x48, 0x39, 0xC8, 0x74, 0x07, 0xC4, 0xC2,
            0xA8, 0xF3, 0xCA, 0x75, 0xE5, 0xC5, 0xF8, 0x77, 0xC3,
        ];
        assert_eq!(resp_template.len(), 191);
        assert_eq!(
            derive_vector_stack_bound_bytes(resp_template)
                .expect("strict vector scanner must accept real 191-byte RESP AVX-512 template"),
            0
        );

        // Strict scalar scanner MUST still reject all three vector templates!
        for (label, bytes) in [
            ("AVX2", avx2_template),
            ("AVX-512BW", avx512_template.as_slice()),
            ("RESP-AVX512", resp_template),
        ] {
            assert_eq!(
                derive_scalar_stack_bound_bytes(bytes)
                    .expect_err(&format!("scalar scanner MUST reject {label} template"))
                    .code,
                "E_PCC_MEM_UNSUPPORTED_OPCODE"
            );
        }

        // Exact stack accounting across VEX + EVEX instructions (`push` before + `sub rsp` after
        // VEX/EVEX + negative `add rsp` after EVEX -> 8 + 16 + 8 = 32 bytes; never stopping early!).
        let mut stacked_vec: Vec<u8> = Vec::new();
        stacked_vec.push(0x53); // push rbx (+8)
        stacked_vec.extend_from_slice(&[0xC5, 0xF9, 0x6E, 0xC1]); // vmovd xmm0, ecx (VEX2)
        stacked_vec.extend_from_slice(&[0x48, 0x83, 0xEC, 0x10]); // sub rsp, 16 (+16)
        stacked_vec.extend_from_slice(&[0x62, 0xF2, 0x7D, 0x48, 0x7A, 0xC1]); // vpbroadcastb zmm0, ecx (EVEX)
        stacked_vec.extend_from_slice(&[0x48, 0x83, 0xC4, 0xF8]); // add rsp, -8 (+8)
        stacked_vec.extend_from_slice(&[0x48, 0x83, 0xC4, 0x18]); // add rsp, 24 (+0)
        stacked_vec.extend_from_slice(&[0xC5, 0xF8, 0x77]); // vzeroupper
        stacked_vec.push(0x5B); // pop rbx (+0)
        stacked_vec.push(0xC3); // ret
        assert_eq!(
            derive_vector_stack_bound_bytes(&stacked_vec).unwrap(),
            32,
            "vector scanner must decode past VEX/EVEX and sum push + sub rsp + negative add rsp"
        );

        // Negative controls: truncated/invalid VEX/EVEX or unrecognized opcode after VEX/EVEX MUST
        // fail closed with `E_PCC_MEM_UNSUPPORTED_OPCODE` in BOTH `derive_vector_stack_bound_bytes`
        // AND all 3 vector renderers!
        let bad_vec_cases: &[(&str, &[u8])] = &[
            ("truncated VEX2", &[0xC5]),
            ("truncated VEX3", &[0xC4, 0xE2]),
            ("truncated EVEX", &[0x62, 0xF2, 0x7D]),
            (
                "invalid EVEX header (ll != 2)",
                &[0x62, 0xF2, 0x7D, 0x08, 0x7A, 0xC1, 0xC3],
            ),
            (
                "RIP-relative VEX vmovdqu",
                &[0xC4, 0xE1, 0x7E, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "unrecognized INT3 after VEX",
                &[0x53, 0xC5, 0xF8, 0x77, 0xCC, 0x5B, 0xC3],
            ),
        ];
        let loop_src = r#"
fn r41_vec_scan_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let loop_fn = parse_pcc_mem_ssa_function(loop_src, "r41_vec_scan_loop").unwrap();
        let nonce = "0123456789abcdef0123456789abcdef";

        for (label, bytes) in bad_vec_cases {
            let err = derive_vector_stack_bound_bytes(bytes)
                .expect_err(&format!("{label} MUST fail closed in vector scanner"));
            assert_eq!(err.code, "E_PCC_MEM_UNSUPPORTED_OPCODE", "{label}: {err}");

            assert_eq!(
                render_avx2_unbounded_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                    .expect_err(&format!("{label} MUST fail Avx2Unbounded render"))
                    .code,
                "E_PCC_MEM_UNSUPPORTED_OPCODE"
            );
            assert_eq!(
                render_avx512_unbounded_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                    .expect_err(&format!("{label} MUST fail Avx512Unbounded render"))
                    .code,
                "E_PCC_MEM_UNSUPPORTED_OPCODE"
            );
            assert_eq!(
                render_resp_index_avx512_mem_btv_lean_module_with_nonce(bytes, &loop_fn, nonce)
                    .expect_err(&format!("{label} MUST fail RespIndexAvx512 render"))
                    .code,
                "E_PCC_MEM_UNSUPPORTED_OPCODE"
            );
        }
    }

    #[test]
    fn r42_p2_1_validates_defaulted_looping_note_scope_against_note_max_unroll_before_override() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r42-p2-1-defaulted-note-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let loop_src = r#"
fn r42_defaulted_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let fn_bytes = [0xC3u8];
        let loop_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r42_defaulted_loop", &fn_bytes);
        let loop_ssa_path = tmp_dir.join("r42_defaulted_loop.nssa");
        fs::write(&loop_ssa_path, loop_src).unwrap();

        // Embedded bounded note has `bounded_lengths: []` (which defaults to `[0, 1, 2, 4]` for a
        // looping function!) and `max_unroll: 2` — contradicting its own effective `4 > 2`!
        let bad_defaulted_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r42_defaulted_loop".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: loop_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(loop_src),
            bounded_lengths: Vec::new(),
            max_unroll: 2,
            fuel: 64,
            writable_buf_params: vec!["%out".to_string()],
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let bad_elf = embed_mem_pcc_note_in_elf(&loop_elf, &bad_defaulted_note).unwrap();
        let bad_elf_path = tmp_dir.join("r42_defaulted_note_bad.o");
        fs::write(&bad_elf_path, &bad_elf).unwrap();

        // Caller overrides (`Some(vec![0, 1])`, `Some(4)`, or both) MUST NOT mask the invalid
        // defaulted note scope `[0, 1, 2, 4]` vs `note.max_unroll = 2`!
        struct OverrideCase {
            label: &'static str,
            caller_bounds: Option<&'static [u64]>,
            caller_unroll: Option<usize>,
        }
        let override_cases = [
            OverrideCase {
                label: "caller bounded_lengths=[0, 1]",
                caller_bounds: Some(&[0, 1]),
                caller_unroll: None,
            },
            OverrideCase {
                label: "caller max_unroll=4",
                caller_bounds: None,
                caller_unroll: Some(4),
            },
            OverrideCase {
                label: "caller bounded_lengths=[0, 1] + max_unroll=4",
                caller_bounds: Some(&[0, 1]),
                caller_unroll: Some(4),
            },
        ];
        for case in &override_cases {
            let err = run_verify_mem_pcc(&VerifyMemPccArgs {
                elf_path: bad_elf_path.clone(),
                fn_name: "r42_defaulted_loop".to_string(),
                expected_ssa_path: loop_ssa_path.clone(),
                proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                bounded_lengths: case.caller_bounds.map(<[u64]>::to_vec),
                max_unroll: case.caller_unroll,
                fuel: None,
                timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                proof_mode: Some(ProofMode::Bounded),
                cold_verify: false,
                independent_kernel: false,
                trust: LeanTrustOptions::default(),
            })
            .expect_err(&format!(
                "defaulted looping note with max_unroll=2 MUST fail closed even with {}",
                case.label
            ));
            assert_eq!(
                err.error.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "unexpected error code for {}: {}",
                case.label, err.error
            );
            assert!(
                err.error.message.contains("exceeding note max_unroll"),
                "expected note max_unroll diagnostic for {}, got: {}",
                case.label, err.error.message
            );
        }

        // Also confirm `ValidatedBoundedMemScope::new` validates the original note's constant loop
        // bound (`iterate 5`) against `note.max_unroll = 4` BEFORE `args.max_unroll = Some(8)`.
        let const_loop_src = r#"
fn r42_const_loop(buf.u8 %input, buf %out) -> i64 {
  %s = iterate 5 (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let const_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r42_const_loop", &fn_bytes);
        let const_ssa_path = tmp_dir.join("r42_const_loop.nssa");
        fs::write(&const_ssa_path, const_loop_src).unwrap();
        let bad_const_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            fn_name: "r42_const_loop".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: const_loop_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(const_loop_src),
            bounded_lengths: vec![0, 1],
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: vec!["%out".to_string()],
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: None,
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let bad_const_elf = embed_mem_pcc_note_in_elf(&const_elf, &bad_const_note).unwrap();
        let bad_const_elf_path = tmp_dir.join("r42_const_note_bad.o");
        fs::write(&bad_const_elf_path, &bad_const_elf).unwrap();
        let err_const = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: bad_const_elf_path,
            fn_name: "r42_const_loop".to_string(),
            expected_ssa_path: const_ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            bounded_lengths: None,
            max_unroll: Some(8),
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("constant loop bound 5 > note.max_unroll=4 MUST fail even with caller max_unroll=8");
        assert_eq!(err_const.error.code, "E_PCC_UNBOUNDED_LOOP_PARAM");

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r42_p2_2_stack_scanner_rejects_has66_imul_matching_lean_decoder() {
        let forbidden_cases: &[(&str, &[u8])] = &[
            // `0x69` (`IMUL r, r/m, imm32`) rejects `has66` (`X86_64MemSem.lean:1547-1558`).
            (
                "0x66-prefixed 0x69 IMUL reg",
                &[0x66, 0x69, 0xC0, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "0x66 + REX.W 0x69 IMUL reg",
                &[0x66, 0x48, 0x69, 0xC0, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "0x66-prefixed 0x69 IMUL mem",
                &[0x66, 0x69, 0x07, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            // `0x6B` (`IMUL r, r/m, imm8`) rejects `has66` (`X86_64MemSem.lean:1539-1546`).
            ("0x66-prefixed 0x6B IMUL reg", &[0x66, 0x6B, 0xC0, 0x03, 0xC3]),
            (
                "0x66 + REX.W 0x6B IMUL reg",
                &[0x66, 0x48, 0x6B, 0xC0, 0x03, 0xC3],
            ),
            ("0x66-prefixed 0x6B IMUL mem", &[0x66, 0x6B, 0x07, 0x03, 0xC3]),
            // Remaining scalar prefix rules reconciled with `X86_64MemSem.lean::decodeOne/decodeOp0F`:
            ("0x66-prefixed 0x0F 0xAF IMUL", &[0x66, 0x0F, 0xAF, 0xC0, 0xC3]),
            (
                "0x66 without REX.W on 0x0F 0xB6 MOVZX",
                &[0x66, 0x0F, 0xB6, 0xC0, 0xC3],
            ),
            (
                "0x66 without REX.W on 0x0F 0x44 CMOVE",
                &[0x66, 0x0F, 0x44, 0xC0, 0xC3],
            ),
            (
                "0x66-prefixed 0x0F 0x84 JE rel32",
                &[0x66, 0x0F, 0x84, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            ("0x66-prefixed 0xEB JMP rel8", &[0x66, 0xEB, 0x00, 0xC3]),
            ("0x66-prefixed 0x74 JE rel8", &[0x66, 0x74, 0x00, 0xC3]),
            (
                "0x66-prefixed 0xE9 JMP rel32",
                &[0x66, 0xE9, 0x00, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "0x66-prefixed 0x05 ADD rAX, imm32",
                &[0x66, 0x05, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            (
                "0x66-prefixed 0xA9 TEST rAX, imm32",
                &[0x66, 0xA9, 0x01, 0x00, 0x00, 0x00, 0xC3],
            ),
            ("0x66-prefixed 0x01 ADD r/m, r", &[0x66, 0x01, 0xC0, 0xC3]),
            ("0x66-prefixed 0x03 ADD r, r/m", &[0x66, 0x03, 0xC0, 0xC3]),
            ("0x66-prefixed 0x85 TEST r/m, r", &[0x66, 0x85, 0xC0, 0xC3]),
            (
                "0x66 without REX.W on reg-reg 0x89 MOV",
                &[0x66, 0x89, 0xC0, 0xC3],
            ),
            (
                "0x66 without REX.W on reg-reg 0x8B MOV",
                &[0x66, 0x8B, 0xC0, 0xC3],
            ),
        ];
        for (label, bytes) in forbidden_cases {
            let err_scalar = derive_scalar_stack_bound_bytes(bytes)
                .expect_err(&format!("scalar scanner MUST reject {label}"));
            assert_eq!(
                err_scalar.code, "E_PCC_MEM_UNSUPPORTED_OPCODE",
                "wrong scalar error code for {label}: {err_scalar}"
            );
            let err_vec = derive_vector_stack_bound_bytes(bytes)
                .expect_err(&format!("vector scanner MUST reject {label}"));
            assert_eq!(
                err_vec.code, "E_PCC_MEM_UNSUPPORTED_OPCODE",
                "wrong vector error code for {label}: {err_vec}"
            );
        }

        // Positive controls: valid non-`0x66` IMUL (`0x69`/`0x6B`/`0x0F 0xAF`), 16-bit memory
        // `0x66 0x89`/`0x66 0x8B`, and `0x66 + REX.W` reg-reg `0x89`/`0x0F 0xB6` succeed.
        let valid_cases: &[u8] = &[
            0x69, 0xC0, 0x05, 0x00, 0x00, 0x00, // imul eax, eax, 5
            0x48, 0x69, 0xC0, 0x05, 0x00, 0x00, 0x00, // imul rax, rax, 5
            0x6B, 0xC0, 0x03, // imul eax, eax, 3
            0x48, 0x6B, 0xC0, 0x03, // imul rax, rax, 3
            0x48, 0x0F, 0xAF, 0xC7, // imul rax, rdi
            0x66, 0x89, 0x07, // mov word ptr [rdi], ax (store16)
            0x66, 0x8B, 0x07, // mov ax, word ptr [rdi] (load16)
            0x66, 0x48, 0x89, 0xC0, // REX.W overrides 0x66 on reg-reg mov
            0x66, 0x48, 0x0F, 0xB6, 0xC0, // REX.W overrides 0x66 on movzx8
            0xC3, // ret
        ];
        assert_eq!(derive_scalar_stack_bound_bytes(valid_cases).unwrap(), 0);
        assert_eq!(derive_vector_stack_bound_bytes(valid_cases).unwrap(), 0);
    }

    #[test]
    fn r43_p2_c_v3_bounded_note_rejects_proof_scope_and_bounded_lengths_disagreement() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r43-p2-c-v3-bounded-scope-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let loop_src = r#"
fn r43_v3_bounded_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let lf_src = r#"
fn r43_v3_loop_free(buf %b) -> i64 {
  %v = buf.load %b, 0
  ret %v
}
"#;
        let fn_bytes = [0xC3u8];
        let loop_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r43_v3_bounded_loop", &fn_bytes);
        let lf_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r43_v3_loop_free", &fn_bytes);
        let loop_ssa_path = tmp_dir.join("r43_v3_bounded_loop.nssa");
        let lf_ssa_path = tmp_dir.join("r43_v3_loop_free.nssa");
        fs::write(&loop_ssa_path, loop_src).unwrap();
        fs::write(&lf_ssa_path, lf_src).unwrap();

        // Helper that embeds a raw unvalidated note JSON directly into `.note.noble.proof`
        // (simulating an adversarial producer bypassing `encode_mem_pcc_note_payload`).
        let embed_raw_note_in_elf = |base_elf: &[u8], note: &NoblePccMemProofNote| -> Vec<u8> {
            let (shentsize, shstrndx, sections) = parse_elf64_sections_minimal(base_elf).unwrap();
            let json = serde_json::to_string(note).unwrap();
            let owner = b"NOBLE\0";
            let mut desc = json.into_bytes();
            desc.push(0);
            let mut note_payload = Vec::new();
            note_payload.extend_from_slice(&(owner.len() as u32).to_le_bytes());
            note_payload.extend_from_slice(&(desc.len() as u32).to_le_bytes());
            note_payload.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
            note_payload.extend_from_slice(owner);
            while note_payload.len() % 4 != 0 {
                note_payload.push(0);
            }
            note_payload.extend_from_slice(&desc);
            while note_payload.len() % 4 != 0 {
                note_payload.push(0);
            }

            #[derive(Clone)]
            struct RawShdr {
                sh_name: u32,
                sh_type: u32,
                sh_flags: u64,
                sh_addr: u64,
                sh_offset: u64,
                sh_size: u64,
                sh_link: u32,
                sh_info: u32,
                sh_addralign: u64,
                sh_entsize: u64,
            }
            let mut shdrs: Vec<RawShdr> = sections
                .iter()
                .map(|s| RawShdr {
                    sh_name: s.sh_name,
                    sh_type: s.sh_type,
                    sh_flags: s.sh_flags,
                    sh_addr: s.sh_addr,
                    sh_offset: s.sh_offset,
                    sh_size: s.sh_size,
                    sh_link: s.sh_link,
                    sh_info: s.sh_info,
                    sh_addralign: s.sh_addralign,
                    sh_entsize: s.sh_entsize,
                })
                .collect();

            let mut out = base_elf.to_vec();
            let note_off = align_up(out.len(), 8).unwrap();
            out.resize(note_off, 0);
            out.extend_from_slice(&note_payload);

            let mut new_shstrtab = sections[shstrndx].data.to_vec();
            if new_shstrtab.is_empty() {
                new_shstrtab.push(0);
            }
            let name_off = u32::try_from(new_shstrtab.len()).unwrap();
            new_shstrtab.extend_from_slice(PCC_NOTE_SECTION.as_bytes());
            new_shstrtab.push(0);

            let shstr_off = align_up(out.len(), 8).unwrap();
            out.resize(shstr_off, 0);
            out.extend_from_slice(&new_shstrtab);
            shdrs[shstrndx].sh_offset = shstr_off as u64;
            shdrs[shstrndx].sh_size = new_shstrtab.len() as u64;

            shdrs.push(RawShdr {
                sh_name: name_off,
                sh_type: SHT_NOTE,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: note_off as u64,
                sh_size: note_payload.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 4,
                sh_entsize: 0,
            });

            let new_shoff = align_up(out.len(), 8).unwrap();
            out.resize(new_shoff, 0);
            let new_shnum = shdrs.len();
            for s in &shdrs {
                let start = out.len();
                out.extend_from_slice(&s.sh_name.to_le_bytes());
                out.extend_from_slice(&s.sh_type.to_le_bytes());
                out.extend_from_slice(&s.sh_flags.to_le_bytes());
                out.extend_from_slice(&s.sh_addr.to_le_bytes());
                out.extend_from_slice(&s.sh_offset.to_le_bytes());
                out.extend_from_slice(&s.sh_size.to_le_bytes());
                out.extend_from_slice(&s.sh_link.to_le_bytes());
                out.extend_from_slice(&s.sh_info.to_le_bytes());
                out.extend_from_slice(&s.sh_addralign.to_le_bytes());
                out.extend_from_slice(&s.sh_entsize.to_le_bytes());
                while out.len() - start < shentsize {
                    out.push(0);
                }
            }
            out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
            out[60..62].copy_from_slice(&(new_shnum as u16).to_le_bytes());
            out
        };

        let make_loop_v3_note =
            |proof_scope: Option<ProofScope>, bounded_lengths: Vec<u64>, max_unroll: usize| {
                NoblePccMemProofNote {
                    schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                    fn_name: "r43_v3_bounded_loop".to_string(),
                    text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
                    text_blake3: hash_pcc_text_bytes(&fn_bytes),
                    ssa_source: loop_src.to_string(),
                    ssa_blake3: hash_pcc_ssa_source(loop_src),
                    bounded_lengths,
                    max_unroll,
                    fuel: 64,
                    writable_buf_params: vec!["%out".to_string()],
                    lean_version: "Lean 4.35.0".to_string(),
                    verified_axioms: Vec::new(),
                    proof_cache_key: "0".repeat(64),
                    assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
                    frame_condition_proved: true,
                    btv_proved: true,
                    proof_scope,
                    unbounded_loop_spec: None,
                    requires_avx2_popcnt: None,
                    requires_avx512bw: None,
                }
            };

        // 1. Contradictory v3 bounded notes MUST fail closed at carrier validation, note encoding,
        //    note parsing, AND `run_verify_mem_pcc` BEFORE any caller overrides are applied!
        struct ContradictionCase {
            label: &'static str,
            scope: ProofScope,
            bounded_lengths: &'static [u64],
            max_unroll: usize,
            expected_code: &'static str,
        }
        let contradiction_cases = [
            ContradictionCase {
                label: "explicit subset mismatch ([0, 1] vs [0, 1, 2, 4])",
                scope: ProofScope::Bounded {
                    lengths: vec![0, 1],
                },
                bounded_lengths: &[0, 1, 2, 4],
                max_unroll: 8,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "explicit element mismatch ([0, 2] vs [0, 1])",
                scope: ProofScope::Bounded {
                    lengths: vec![0, 2],
                },
                bounded_lengths: &[0, 1],
                max_unroll: 8,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "explicit ordering mismatch ([1, 0] vs [0, 1])",
                scope: ProofScope::Bounded {
                    lengths: vec![1, 0],
                },
                bounded_lengths: &[0, 1],
                max_unroll: 8,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "explicit vs empty bounded_lengths ([0, 1] vs [])",
                scope: ProofScope::Bounded {
                    lengths: vec![0, 1],
                },
                bounded_lengths: &[],
                max_unroll: 8,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "explicit default suite vs empty bounded_lengths ([0, 1, 2, 4] vs [])",
                scope: ProofScope::Bounded {
                    lengths: vec![0, 1, 2, 4],
                },
                bounded_lengths: &[],
                max_unroll: 8,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "matching proof_scope.Bounded exceeding note max_unroll ([0, 4] vs max_unroll=2)",
                scope: ProofScope::Bounded {
                    lengths: vec![0, 4],
                },
                bounded_lengths: &[0, 4],
                max_unroll: 2,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "proof_scope.LoopFree with non-empty bounded_lengths ([0, 1])",
                scope: ProofScope::LoopFree,
                bounded_lengths: &[0, 1],
                max_unroll: 4,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
            ContradictionCase {
                label: "proof_scope.Unbounded with non-empty bounded_lengths ([0, 1])",
                scope: ProofScope::default_unbounded(),
                bounded_lengths: &[0, 1],
                max_unroll: 4,
                expected_code: "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            },
        ];

        for (idx, case) in contradiction_cases.iter().enumerate() {
            let note = make_loop_v3_note(
                Some(case.scope.clone()),
                case.bounded_lengths.to_vec(),
                case.max_unroll,
            );
            let carrier_err = validate_mem_proof_note_carrier(&note).expect_err(&format!(
                "carrier validation MUST reject contradictory v3 note: {}",
                case.label
            ));
            assert_eq!(
                carrier_err.code, case.expected_code,
                "unexpected carrier error code for {}: {}",
                case.label, carrier_err
            );
            let enc_err = encode_mem_pcc_note_payload(&note).expect_err(&format!(
                "encode_mem_pcc_note_payload MUST reject contradictory v3 note: {}",
                case.label
            ));
            assert_eq!(enc_err.code, case.expected_code);

            // Bypass encoder by writing raw `.note.noble.proof` bytes into ELF and invoke
            // `run_verify_mem_pcc` BOTH without AND with caller overrides (`args.bounded_lengths`
            // and `args.max_unroll`) — MUST fail closed before caller overrides!
            let raw_elf = embed_raw_note_in_elf(&loop_elf, &note);
            let raw_elf_path = tmp_dir.join(format!("r43_bad_{idx}.o"));
            fs::write(&raw_elf_path, &raw_elf).unwrap();

            for (override_bounds, override_unroll) in [
                (None, None),
                (Some(vec![0, 1]), None),
                (Some(vec![0, 1]), Some(8)),
            ] {
                let verify_err = run_verify_mem_pcc(&VerifyMemPccArgs {
                    elf_path: raw_elf_path.clone(),
                    fn_name: "r43_v3_bounded_loop".to_string(),
                    expected_ssa_path: loop_ssa_path.clone(),
                    proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                    lean_bin: PathBuf::from("/nonexistent/lean"),
                    bounded_lengths: override_bounds.clone(),
                    max_unroll: override_unroll,
                    fuel: None,
                    timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                    proof_mode: Some(ProofMode::Bounded),
                    cold_verify: false,
                    independent_kernel: false,
                    trust: LeanTrustOptions::default(),
                })
                .expect_err(&format!(
                    "run_verify_mem_pcc MUST fail closed for {} (overrides bounds={override_bounds:?}, unroll={override_unroll:?})",
                    case.label
                ));
                assert_eq!(
                    verify_err.error.code, case.expected_code,
                    "unexpected verify error code for {}: {}",
                    case.label, verify_err.error
                );
            }
        }

        // 2. Semantic AST-vs-proof_scope contradictions:
        // 2a. Looping function with v3 `proof_scope: LoopFree` and `bounded_lengths: []` MUST fail
        //     closed with `E_PCC_PROOF_SCOPE_MISMATCH` (never silently default to Bounded!).
        let loop_claiming_lf = make_loop_v3_note(Some(ProofScope::LoopFree), Vec::new(), 4);
        let loop_claiming_lf_elf = embed_mem_pcc_note_in_elf(&loop_elf, &loop_claiming_lf).unwrap();
        let loop_claiming_lf_path = tmp_dir.join("r43_loop_claiming_lf.o");
        fs::write(&loop_claiming_lf_path, &loop_claiming_lf_elf).unwrap();
        let err_loop_lf = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: loop_claiming_lf_path,
            fn_name: "r43_v3_bounded_loop".to_string(),
            expected_ssa_path: loop_ssa_path.clone(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: Some(vec![0, 1]),
            max_unroll: Some(8),
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("looping function claiming v3 proof_scope.LoopFree MUST fail closed");
        assert_eq!(err_loop_lf.error.code, "E_PCC_PROOF_SCOPE_MISMATCH");

        // 2b. Loop-free function with v3 `proof_scope: Bounded { [0, 1] }` and `bounded_lengths: [0, 1]`
        //     MUST fail closed with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID`!
        let lf_claiming_bounded = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: "r43_v3_loop_free".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: lf_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(lf_src),
            bounded_lengths: vec![0, 1],
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: Vec::new(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::Bounded {
                lengths: vec![0, 1],
            }),
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let lf_claiming_bounded_elf =
            embed_mem_pcc_note_in_elf(&lf_elf, &lf_claiming_bounded).unwrap();
        let lf_claiming_bounded_path = tmp_dir.join("r43_lf_claiming_bounded.o");
        fs::write(&lf_claiming_bounded_path, &lf_claiming_bounded_elf).unwrap();
        let err_lf_bounded = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: lf_claiming_bounded_path,
            fn_name: "r43_v3_loop_free".to_string(),
            expected_ssa_path: lf_ssa_path.clone(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Bounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("loop-free function claiming v3 proof_scope.Bounded MUST fail closed");
        assert_eq!(
            err_lf_bounded.error.code,
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
        );

        // 3. Positive controls: matching v3 Bounded (`proof_scope.Bounded.lengths == bounded_lengths`)
        //    and matching v3 LoopFree (`proof_scope.LoopFree` + `bounded_lengths == []`) MUST pass
        //    carrier validation, ELF round-trip, AND all note/scope/theorem-rendering checks in
        //    `run_verify_mem_pcc` (only reaching `E_PCC_LEAN_UNAVAILABLE` on the synthetic lean path).
        let matching_bounded_note = make_loop_v3_note(
            Some(ProofScope::Bounded {
                lengths: vec![0, 1],
            }),
            vec![0, 1],
            4,
        );
        validate_mem_proof_note_carrier(&matching_bounded_note)
            .expect("matching v3 bounded note MUST pass carrier validation");
        let matching_bounded_elf =
            embed_mem_pcc_note_in_elf(&loop_elf, &matching_bounded_note).unwrap();
        let roundtrip_bounded = read_mem_pcc_note_from_elf(&matching_bounded_elf).unwrap();
        assert_eq!(roundtrip_bounded, matching_bounded_note);
        let matching_bounded_path = tmp_dir.join("r43_matching_bounded.o");
        fs::write(&matching_bounded_path, &matching_bounded_elf).unwrap();
        let ok_until_lean = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: matching_bounded_path,
            fn_name: "r43_v3_bounded_loop".to_string(),
            expected_ssa_path: loop_ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: None,
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("synthetic lean path should fail only after passing all note & scope checks");
        assert_eq!(
            ok_until_lean.error.code, "E_PCC_LEAN_UNAVAILABLE",
            "matching v3 bounded note should clear all note/scope/rendering checks and reach Lean: {}",
            ok_until_lean.error
        );

        let matching_lf_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: "r43_v3_loop_free".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: lf_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(lf_src),
            bounded_lengths: Vec::new(),
            max_unroll: 4,
            fuel: 64,
            writable_buf_params: Vec::new(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::LoopFree),
            unbounded_loop_spec: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
        };
        let matching_lf_elf = embed_mem_pcc_note_in_elf(&lf_elf, &matching_lf_note).unwrap();
        let matching_lf_path = tmp_dir.join("r43_matching_lf.o");
        fs::write(&matching_lf_path, &matching_lf_elf).unwrap();
        let ok_lf_until_lean = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: matching_lf_path,
            fn_name: "r43_v3_loop_free".to_string(),
            expected_ssa_path: lf_ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: None,
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("synthetic lean path should fail only after passing all note & scope checks");
        assert_eq!(
            ok_lf_until_lean.error.code, "E_PCC_LEAN_UNAVAILABLE",
            "matching v3 LoopFree note should clear all note/scope/rendering checks and reach Lean: {}",
            ok_lf_until_lean.error
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    fn embed_raw_note_in_elf_for_test(base_elf: &[u8], note: &NoblePccMemProofNote) -> Vec<u8> {
        let (shentsize, shstrndx, sections) = parse_elf64_sections_minimal(base_elf).unwrap();
        let json = serde_json::to_string(note).unwrap();
        let owner = b"NOBLE\0";
        let mut desc = json.into_bytes();
        desc.push(0);
        let mut note_payload = Vec::new();
        note_payload.extend_from_slice(&(owner.len() as u32).to_le_bytes());
        note_payload.extend_from_slice(&(desc.len() as u32).to_le_bytes());
        note_payload.extend_from_slice(&PCC_NOTE_TYPE_PROOF.to_le_bytes());
        note_payload.extend_from_slice(owner);
        while note_payload.len() % 4 != 0 {
            note_payload.push(0);
        }
        note_payload.extend_from_slice(&desc);
        while note_payload.len() % 4 != 0 {
            note_payload.push(0);
        }

        #[derive(Clone)]
        struct RawShdr {
            sh_name: u32,
            sh_type: u32,
            sh_flags: u64,
            sh_addr: u64,
            sh_offset: u64,
            sh_size: u64,
            sh_link: u32,
            sh_info: u32,
            sh_addralign: u64,
            sh_entsize: u64,
        }
        let mut shdrs: Vec<RawShdr> = sections
            .iter()
            .map(|s| RawShdr {
                sh_name: s.sh_name,
                sh_type: s.sh_type,
                sh_flags: s.sh_flags,
                sh_addr: s.sh_addr,
                sh_offset: s.sh_offset,
                sh_size: s.sh_size,
                sh_link: s.sh_link,
                sh_info: s.sh_info,
                sh_addralign: s.sh_addralign,
                sh_entsize: s.sh_entsize,
            })
            .collect();

        let mut out = base_elf.to_vec();
        let note_off = align_up(out.len(), 8).unwrap();
        out.resize(note_off, 0);
        out.extend_from_slice(&note_payload);

        let mut new_shstrtab = sections[shstrndx].data.to_vec();
        if new_shstrtab.is_empty() {
            new_shstrtab.push(0);
        }
        let name_off = u32::try_from(new_shstrtab.len()).unwrap();
        new_shstrtab.extend_from_slice(PCC_NOTE_SECTION.as_bytes());
        new_shstrtab.push(0);

        let shstr_off = align_up(out.len(), 8).unwrap();
        out.resize(shstr_off, 0);
        out.extend_from_slice(&new_shstrtab);
        shdrs[shstrndx].sh_offset = shstr_off as u64;
        shdrs[shstrndx].sh_size = new_shstrtab.len() as u64;

        shdrs.push(RawShdr {
            sh_name: name_off,
            sh_type: SHT_NOTE,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: note_off as u64,
            sh_size: note_payload.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 0,
        });

        let new_shoff = align_up(out.len(), 8).unwrap();
        out.resize(new_shoff, 0);
        let new_shnum = shdrs.len();
        for s in &shdrs {
            let start = out.len();
            out.extend_from_slice(&s.sh_name.to_le_bytes());
            out.extend_from_slice(&s.sh_type.to_le_bytes());
            out.extend_from_slice(&s.sh_flags.to_le_bytes());
            out.extend_from_slice(&s.sh_addr.to_le_bytes());
            out.extend_from_slice(&s.sh_offset.to_le_bytes());
            out.extend_from_slice(&s.sh_size.to_le_bytes());
            out.extend_from_slice(&s.sh_link.to_le_bytes());
            out.extend_from_slice(&s.sh_info.to_le_bytes());
            out.extend_from_slice(&s.sh_addralign.to_le_bytes());
            out.extend_from_slice(&s.sh_entsize.to_le_bytes());
            while out.len() - start < shentsize {
                out.push(0);
            }
        }
        out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
        out[60..62].copy_from_slice(&(new_shnum as u16).to_le_bytes());
        out
    }

    #[test]
    fn r44_p2_5_proof_mode_isa_requirements_and_avx512_note_inference() {
        let scalar = ProofModeIsaRequirements {
            requires_avx2: false,
            requires_popcnt: false,
            requires_avx512bw: false,
            requires_bmi1: false,
            requires_bmi2: false,
            requires_xcr0_ymm: false,
            requires_xcr0_zmm: false,
            requires_xcr0_opmask: false,
        };
        let avx2 = ProofModeIsaRequirements {
            requires_avx2: true,
            requires_popcnt: true,
            requires_avx512bw: false,
            requires_bmi1: false,
            requires_bmi2: false,
            requires_xcr0_ymm: true,
            requires_xcr0_zmm: false,
            requires_xcr0_opmask: false,
        };
        let avx512 = ProofModeIsaRequirements {
            requires_avx2: true,
            requires_popcnt: true,
            requires_avx512bw: true,
            requires_bmi1: false,
            requires_bmi2: false,
            requires_xcr0_ymm: true,
            requires_xcr0_zmm: true,
            requires_xcr0_opmask: true,
        };
        let resp_avx512 = ProofModeIsaRequirements {
            requires_avx2: true,
            requires_popcnt: true,
            requires_avx512bw: true,
            requires_bmi1: true,
            requires_bmi2: true,
            requires_xcr0_ymm: true,
            requires_xcr0_zmm: true,
            requires_xcr0_opmask: true,
        };

        assert_eq!(ProofMode::Bounded.required_isa(), scalar);
        assert_eq!(ProofMode::Unbounded.required_isa(), scalar);
        assert_eq!(ProofMode::Avx2Unbounded.required_isa(), avx2);
        assert_eq!(ProofMode::Avx512Unbounded.required_isa(), avx512);
        assert_eq!(ProofMode::RespIndexAvx512.required_isa(), resp_avx512);

        for mode in [
            ProofMode::Bounded,
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            let req = mode.required_isa();
            assert_eq!(
                mode.requires_avx2_popcnt(),
                req.requires_avx2 && req.requires_popcnt
            );
            assert_eq!(mode.requires_avx512bw(), req.requires_avx512bw);
        }
        assert!(!ProofMode::Bounded.requires_avx2_popcnt());
        assert!(!ProofMode::Unbounded.requires_avx2_popcnt());
        assert!(ProofMode::Avx2Unbounded.requires_avx2_popcnt());
        assert!(ProofMode::Avx512Unbounded.requires_avx2_popcnt());
        assert!(ProofMode::RespIndexAvx512.requires_avx2_popcnt());
        assert!(ProofMode::Avx512Unbounded.requires_avx512bw());
        assert!(ProofMode::RespIndexAvx512.requires_avx512bw());

        // Verify that a v3 AVX-512 note carrying BOTH `requires_avx512bw: Some(true)` AND
        // `requires_avx2_popcnt: Some(true)` STILL classifies as `ProofMode::Avx512Unbounded`
        // (never misclassified as `Avx2Unbounded`).
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r44-p2-5-isa-infer-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();
        let loop_src = r#"
fn r44_avx512_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let fn_bytes = [0xC3u8];
        let base_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r44_avx512_loop", &fn_bytes);
        let ssa_path = tmp_dir.join("r44_avx512_loop.nssa");
        fs::write(&ssa_path, loop_src).unwrap();

        let avx512_note = NoblePccMemProofNote {
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            fn_name: "r44_avx512_loop".to_string(),
            text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_source: loop_src.to_string(),
            ssa_blake3: hash_pcc_ssa_source(loop_src),
            bounded_lengths: Vec::new(),
            max_unroll: 0,
            fuel: 0,
            writable_buf_params: vec!["%out".to_string()],
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: Vec::new(),
            proof_cache_key: "0".repeat(64),
            assurance_tier: PCC_MEM_ASSURANCE_TIER_AVX512_UNBOUNDED.to_string(),
            frame_condition_proved: true,
            btv_proved: true,
            proof_scope: Some(ProofScope::default_unbounded()),
            unbounded_loop_spec: Some(UnboundedLoopSpec {
                loop_bound_param: "%n".to_string(),
                max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
                max_admissible_len_str: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
                writable_words: 1,
                invariant_kind: PCC_AVX512_UNBOUNDED_INVARIANT_KIND.to_string(),
            }),
            requires_avx2_popcnt: Some(true),
            requires_avx512bw: Some(true),
        };
        let elf_with_note = embed_mem_pcc_note_in_elf(&base_elf, &avx512_note).unwrap();
        let elf_path = tmp_dir.join("r44_avx512_loop.o");
        fs::write(&elf_path, &elf_with_note).unwrap();

        // Requesting Avx2Unbounded against this note MUST fail closed with E_PCC_PROOF_SCOPE_MISMATCH
        // because note_mode is Avx512Unbounded (requires_avx512bw checked before requires_avx2_popcnt).
        let err_wrong_mode = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: elf_path.clone(),
            fn_name: "r44_avx512_loop".to_string(),
            expected_ssa_path: ssa_path.clone(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Avx2Unbounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("AVX-512 note with both requires_avx512bw and requires_avx2_popcnt MUST NOT classify as Avx2Unbounded");
        assert_eq!(err_wrong_mode.error.code, "E_PCC_PROOF_SCOPE_MISMATCH");

        // Requesting Avx512Unbounded clears mode matching & scope validation and reaches Lean.
        let ok_until_lean = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path,
            fn_name: "r44_avx512_loop".to_string(),
            expected_ssa_path: ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: Some(ProofMode::Avx512Unbounded),
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("synthetic lean path should fail only after clearing mode & scope checks");
        assert_eq!(
            ok_until_lean.error.code, "E_PCC_LEAN_UNAVAILABLE",
            "AVX-512 note with both ISA flags should clear mode/scope/rendering checks: {}",
            ok_until_lean.error
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r44_p2_6_v3_unbounded_note_rejects_narrower_or_wider_max_admissible_len() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-r44-p2-6-unbounded-max-len-{}-{}",
            std::process::id(),
            MEM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp_dir).unwrap();

        let loop_src = r#"
fn r44_v3_unbounded_loop(buf.u8 %input, buf %out, %n: i64) -> i64 {
  %s = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %nxt = i64.add %acc, %b
    yield %nxt
  }
  buf.store %out, 0, %s
  ret %s
}
"#;
        let fn_bytes = [0xC3u8];
        let base_elf =
            crate::pcc_elf_btv::build_synthetic_elf64_obj_for_test("r44_v3_unbounded_loop", &fn_bytes);
        let ssa_path = tmp_dir.join("r44_v3_unbounded_loop.nssa");
        fs::write(&ssa_path, loop_src).unwrap();

        let make_unbounded_note = |scope_max: u64,
                                   spec_max: Option<u64>,
                                   invariant_kind: &str,
                                   requires_avx2: Option<bool>,
                                   requires_avx512: Option<bool>| {
            NoblePccMemProofNote {
                schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
                fn_name: "r44_v3_unbounded_loop".to_string(),
                text_bytes_hex: noble_ssa::pcc_ssa::bytes_to_hex(&fn_bytes),
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                ssa_source: loop_src.to_string(),
                ssa_blake3: hash_pcc_ssa_source(loop_src),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 0,
                writable_buf_params: vec!["%out".to_string()],
                lean_version: "Lean 4.35.0".to_string(),
                verified_axioms: Vec::new(),
                proof_cache_key: "0".repeat(64),
                assurance_tier: PCC_MEM_ASSURANCE_TIER_UNBOUNDED.to_string(),
                frame_condition_proved: true,
                btv_proved: true,
                proof_scope: Some(ProofScope::Unbounded {
                    max_admissible_len: scope_max,
                }),
                unbounded_loop_spec: spec_max.map(|m| UnboundedLoopSpec {
                    loop_bound_param: "%n".to_string(),
                    max_admissible_len: m,
                    max_admissible_len_str: Some(m.to_string()),
                    writable_words: 1,
                    invariant_kind: invariant_kind.to_string(),
                }),
                requires_avx2_popcnt: requires_avx2,
                requires_avx512bw: requires_avx512,
            }
        };

        // 1. Carrier-invalid max_admissible_len values (`0`, `> 2^62 - 1`, or scope/spec mismatch)
        //    MUST fail closed with `E_PCC_PROOF_SCOPE_MISMATCH` in carrier validation, encoding,
        //    AND `run_verify_mem_pcc` (even when raw note bypasses encoder)!
        let carrier_reject_cases = [
            ("zero max_admissible_len without spec", 0u64, None),
            ("zero max_admissible_len with spec", 0u64, Some(0u64)),
            (
                "wider than 2^62-1 without spec",
                DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN + 1,
                None,
            ),
            (
                "wider than 2^62-1 with spec",
                DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN + 1,
                Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN + 1),
            ),
            (
                "scope/spec disagreement (full vs 1024)",
                DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
                Some(1024u64),
            ),
            (
                "scope/spec disagreement (1024 vs full)",
                1024u64,
                Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN),
            ),
        ];
        for (idx, (label, scope_max, spec_max)) in carrier_reject_cases.iter().enumerate() {
            let note = make_unbounded_note(
                *scope_max,
                *spec_max,
                PCC_UNBOUNDED_INVARIANT_KIND,
                None,
                None,
            );
            let carrier_err = validate_mem_proof_note_carrier(&note).expect_err(&format!(
                "carrier validation MUST reject {label}"
            ));
            assert_eq!(
                carrier_err.code, "E_PCC_PROOF_SCOPE_MISMATCH",
                "unexpected carrier error for {label}: {carrier_err}"
            );
            let enc_err = encode_mem_pcc_note_payload(&note).expect_err(&format!(
                "encode_mem_pcc_note_payload MUST reject {label}"
            ));
            assert_eq!(enc_err.code, "E_PCC_PROOF_SCOPE_MISMATCH");

            let raw_elf = embed_raw_note_in_elf_for_test(&base_elf, &note);
            let raw_path = tmp_dir.join(format!("r44_p2_6_carrier_{idx}.o"));
            fs::write(&raw_path, &raw_elf).unwrap();
            let verify_err = run_verify_mem_pcc(&VerifyMemPccArgs {
                elf_path: raw_path,
                fn_name: "r44_v3_unbounded_loop".to_string(),
                expected_ssa_path: ssa_path.clone(),
                proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                lean_bin: PathBuf::from("/nonexistent/lean"),
                bounded_lengths: None,
                max_unroll: None,
                fuel: None,
                timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                proof_mode: None,
                cold_verify: false,
                independent_kernel: false,
                trust: LeanTrustOptions::default(),
            })
            .expect_err(&format!("run_verify_mem_pcc MUST reject {label}"));
            assert_eq!(
                verify_err.error.code, "E_PCC_PROOF_SCOPE_MISMATCH",
                "unexpected verify error for {label}: {}",
                verify_err.error
            );
        }

        // 2. Narrower v3 unbounded note (`max_admissible_len: 1024`) MUST NEVER be silently widened
        //    to `2^62 - 1` by `run_verify_mem_pcc` across ALL 4 unbounded ProofModes!
        let mode_cases = [
            (
                "Unbounded (no spec)",
                ProofMode::Unbounded,
                None,
                PCC_UNBOUNDED_INVARIANT_KIND,
                None,
                None,
            ),
            (
                "Unbounded (matching spec 1024)",
                ProofMode::Unbounded,
                Some(1024u64),
                PCC_UNBOUNDED_INVARIANT_KIND,
                None,
                None,
            ),
            (
                "Avx2Unbounded (matching spec 1024)",
                ProofMode::Avx2Unbounded,
                Some(1024u64),
                PCC_AVX2_UNBOUNDED_INVARIANT_KIND,
                Some(true),
                None,
            ),
            (
                "Avx512Unbounded (matching spec 1024)",
                ProofMode::Avx512Unbounded,
                Some(1024u64),
                PCC_AVX512_UNBOUNDED_INVARIANT_KIND,
                Some(true),
                Some(true),
            ),
            (
                "RespIndexAvx512 (matching spec 1024)",
                ProofMode::RespIndexAvx512,
                Some(1024u64),
                PCC_RESP_INDEX_AVX512_INVARIANT_KIND,
                Some(true),
                Some(true),
            ),
        ];
        for (idx, (label, mode, spec_max, inv_kind, req_avx2, req_avx512)) in
            mode_cases.iter().enumerate()
        {
            let narrow_note =
                make_unbounded_note(1024, *spec_max, inv_kind, *req_avx2, *req_avx512);
            // Syntactically self-consistent narrow note passes carrier check,
            // then MUST fail closed in `run_verify_mem_pcc` against derived 2^62 - 1!
            let elf_with_note = embed_mem_pcc_note_in_elf(&base_elf, &narrow_note).unwrap();
            let elf_path = tmp_dir.join(format!("r44_p2_6_narrow_{idx}.o"));
            fs::write(&elf_path, &elf_with_note).unwrap();

            for requested_mode in [None, Some(*mode)] {
                let verify_err = run_verify_mem_pcc(&VerifyMemPccArgs {
                    elf_path: elf_path.clone(),
                    fn_name: "r44_v3_unbounded_loop".to_string(),
                    expected_ssa_path: ssa_path.clone(),
                    proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
                    lean_bin: PathBuf::from("/nonexistent/lean"),
                    bounded_lengths: None,
                    max_unroll: None,
                    fuel: None,
                    timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
                    proof_mode: requested_mode,
                    cold_verify: false,
                    independent_kernel: false,
                    trust: LeanTrustOptions::default(),
                })
                .expect_err(&format!(
                    "narrow v3 unbounded note (1024) MUST fail closed for {label} (requested={requested_mode:?})"
                ));
                assert_eq!(
                    verify_err.error.code, "E_PCC_PROOF_SCOPE_MISMATCH",
                    "unexpected error for {label} (requested={requested_mode:?}): {}",
                    verify_err.error
                );
            }
        }

        // 3. Positive control: matching `max_admissible_len == DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN`
        //    clears carrier validation, domain check, and Lean rendering, stopping only at the
        //    synthetic Lean path (`E_PCC_LEAN_UNAVAILABLE`).
        let ok_note = make_unbounded_note(
            DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN),
            PCC_UNBOUNDED_INVARIANT_KIND,
            None,
            None,
        );
        let ok_elf = embed_mem_pcc_note_in_elf(&base_elf, &ok_note).unwrap();
        let ok_path = tmp_dir.join("r44_p2_6_ok.o");
        fs::write(&ok_path, &ok_elf).unwrap();
        let ok_until_lean = run_verify_mem_pcc(&VerifyMemPccArgs {
            elf_path: ok_path,
            fn_name: "r44_v3_unbounded_loop".to_string(),
            expected_ssa_path: ssa_path,
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            bounded_lengths: None,
            max_unroll: None,
            fuel: None,
            timeout_ms: DEFAULT_MEM_LEAN_TIMEOUT_MS,
            proof_mode: None,
            cold_verify: false,
            independent_kernel: false,
            trust: LeanTrustOptions::default(),
        })
        .expect_err("synthetic lean path should fail only after passing all domain checks");
        assert_eq!(
            ok_until_lean.error.code, "E_PCC_LEAN_UNAVAILABLE",
            "matching unbounded v3 note should clear all note/scope/rendering checks: {}",
            ok_until_lean.error
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r45_p2_4_resp_index_avx512_requires_bmi1_and_bmi2() {
        assert!(!ProofMode::Bounded.requires_bmi1_bmi2());
        assert!(!ProofMode::Unbounded.requires_bmi1_bmi2());
        assert!(!ProofMode::Avx2Unbounded.requires_bmi1_bmi2());
        assert!(
            !ProofMode::Avx512Unbounded.requires_bmi1_bmi2(),
            "Avx512Unbounded does not emit BMI1/BMI2 instructions"
        );
        assert!(
            ProofMode::RespIndexAvx512.requires_bmi1_bmi2(),
            "RespIndexAvx512 decodes and uses BMI1 blsr + BMI2 shrx"
        );
        assert!(ProofMode::RespIndexAvx512.requires_avx2_popcnt());
        assert!(ProofMode::RespIndexAvx512.requires_avx512bw());
        assert!(ProofMode::Avx512Unbounded.requires_avx512bw());

        for mode in [
            ProofMode::Bounded,
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ] {
            assert_eq!(ProofMode::parse_cli(mode.as_str()).unwrap(), mode);
        }
    }
}
