#![forbid(unsafe_code)]
//! Minimal ELF64 `.note.noble.proof` data-only carrier reader/validator/embedder
//! used by `crates/noble-lower/src/unikernel.rs`.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use noble_pcc::pcc_elf::{
    validate_carrier_fn_name, validate_carrier_ssa_ident, PccElfError, ELF64_EHDR_SIZE,
    ELF64_SHDR_MIN_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, MAX_PCC_NOTE_BYTES,
    MAX_PCC_TEXT_BYTES, SHN_LORESERVE, SHN_XINDEX, SHT_NOTE,
};

use crate::proof_scope::{ProofScope, DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN};

pub const PCC_NOTE_SECTION: &str = ".note.noble.proof";
pub const PCC_NOTE_OWNER: &str = "NOBLE";
pub const PCC_NOTE_TYPE_PROOF: u32 = 0x4e42_4c50; // "NBLP"
pub const PCC_MEM_PROOF_SCHEMA: &str = "noble-pcc-mem-btv/v2";
pub const PCC_MEM_PROOF_SCHEMA_V3: &str = "noble-pcc-mem-btv/v3";
pub const MAX_MEM_UNROLL: usize = 32;
pub const MAX_MEM_BOUNDED_LENGTH_CASES: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UnboundedLoopSpec {
    pub loop_bound_param: String,
    pub max_admissible_len: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_admissible_len_str: Option<String>,
    pub writable_words: usize,
    pub invariant_kind: String,
}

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

fn validate_carrier_hex_bytes(hex: &str, max_bytes: usize) -> Result<(), PccElfError> {
    if hex.is_empty() || !hex.len().is_multiple_of(2) || (hex.len() / 2) > max_bytes {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid carrier hex bytes length {} (must be non-empty even hex up to {} bytes)",
                hex.len(),
                max_bytes
            ),
        ));
    }
    if !hex
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            "invalid carrier hex bytes: must contain only lowercase [0-9a-f] digits",
        ));
    }
    Ok(())
}

fn validate_mem_bounded_lengths(
    lengths: &[u64],
    require_non_empty: bool,
) -> Result<(), PccElfError> {
    if require_non_empty && lengths.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            "bounded_lengths must be non-empty for bounded-loop proof scope",
        ));
    }
    if lengths.len() > MAX_MEM_BOUNDED_LENGTH_CASES {
        return Err(PccElfError::new(
            "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
            format!(
                "bounded_lengths count ({}) exceeds MAX_MEM_BOUNDED_LENGTH_CASES ({MAX_MEM_BOUNDED_LENGTH_CASES})",
                lengths.len()
            ),
        ));
    }
    let mut seen = BTreeSet::new();
    for &len in lengths {
        if !seen.insert(len) {
            return Err(PccElfError::new(
                "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                format!("duplicate bounded length {len}"),
            ));
        }
    }
    Ok(())
}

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
