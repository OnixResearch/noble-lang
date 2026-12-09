//! Legacy scalar ELF64 BTV prover/verifier (`prove-elf-btv` / `verify-elf-pcc`),
//! `.note.noble.proof` ELF note encoder/parser, and legacy authenticated `.olean` cache.
//!
//! Extracted from `crates/noble-pcc/src/pcc_elf.rs` so the core TCB keeps only the shared
//! loader-view ELF64 extractor, toolchain pins, and sandbox primitives.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{parse_strict_json_object, StrictJsonError};

use noble_pcc::pcc_elf::{
    align_up, apply_scrubbed_lean_env_with_paths, create_exclusive_private_sandbox_dir,
    current_effective_uid, emit_lean_byte_list, extract_elf_symbol_text, hash_pcc_ssa_source,
    normalize_hash_64_hex, parse_elf64_full, read_u32_le, resolve_and_verify_lean_toolchain,
    resolve_private_olean_cache_root, run_command_with_timeout, set_mode_checked,
    verify_private_cache_dir, Elf64ShdrFull, LeanSandbox, LeanTrustOptions, PccElfError,
    DEFAULT_LEAN_TIMEOUT_MS, MAX_PCC_NOTE_BYTES, MAX_PCC_SSA_BYTES,
    PINNED_LEAN_435_BINARY_SHA256, SHN_LORESERVE, SHT_NOTE,
};

/// Carries ZERO proof tactics or Lean source code. Any unknown field or legacy schema
/// is rejected fail-closed with `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NoblePccProofNote {
    pub schema: String,
    pub fn_name: String,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_source: String,
    pub ssa_blake3: String,
    pub lean_version: String,
    pub verified_axioms: Vec<String>,
    #[serde(default)]
    pub proof_cache_key: String,
    #[serde(default)]
    pub assurance_tier: String,
    pub btv_proved: bool,
}

/// Receipt returned by `prove-elf-btv`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct ProveElfBtvReceipt {
    pub status: String,
    pub proved: bool,
    pub schema: String,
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
    pub lean_version: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub btv_proved: bool,
}

#[derive(Clone, Debug)]
pub struct ProveElfBtvArgs {
    pub elf_path: PathBuf,
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub out_elf_path: Option<PathBuf>,
    pub cold_verify: bool,
    pub trust: LeanTrustOptions,
}

#[derive(Clone, Debug)]
pub struct VerifyElfPccArgs {
    pub elf_path: PathBuf,
    pub expected_ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub cold_verify: bool,
    pub trust: LeanTrustOptions,
}

/// Structured failure from `verify-elf-pcc`, boxed to keep `Result` small.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyElfPccFailure {
    pub error: PccElfError,
    pub text_blake3: Option<String>,
    pub ssa_blake3: Option<String>,
}

pub fn read_scalar_semantics_snapshot(
    proof_dir: &Path,
) -> Result<(BTreeMap<String, Vec<u8>>, String), PccElfError> {
    let ssa_lean_path = proof_dir.join("NobleSsaSem.lean");
    let x86_lean_path = proof_dir.join("X86_64Sem.lean");
    let ssa_src = fs::read(&ssa_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", ssa_lean_path.display()),
        )
    })?;
    let x86_src = fs::read(&x86_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", x86_lean_path.display()),
        )
    })?;
    let mut buf = Vec::with_capacity(ssa_src.len() + x86_src.len() + 1);
    buf.extend_from_slice(&ssa_src);
    buf.push(0);
    buf.extend_from_slice(&x86_src);
    let digest = blake3_domain(PCC_SEMANTICS_DOMAIN, &buf);
    let mut sources = BTreeMap::new();
    sources.insert("NobleSsaSem".to_string(), ssa_src);
    sources.insert("X86_64Sem".to_string(), x86_src);
    Ok((sources, digest))
}

pub fn compute_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    read_scalar_semantics_snapshot(proof_dir).map(|(_, h)| h)
}

const OLEAN_COMPILE_TIMEOUT_MS: u64 = 300_000;
const LEAN_VERSION_TIMEOUT_MS: u64 = 10_000;
static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Private-constructor verified `.olean` byte handle for legacy scalar/mem BTV caches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacyVerifiedOleanBytes {
    bytes: Vec<u8>,
    blake3: String,
}

impl LegacyVerifiedOleanBytes {
    pub(crate) fn from_authenticated_bytes(
        bytes: Vec<u8>,
        expected_blake3: &str,
        error_code: &str,
        label: &str,
    ) -> Result<Self, PccElfError> {
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if actual != expected_blake3 {
            return Err(PccElfError::new(
                error_code,
                format!("{label} (got `{actual}`, expected `{expected_blake3}`)"),
            ));
        }
        Ok(Self {
            bytes,
            blake3: actual,
        })
    }

    pub(crate) fn from_private_sandbox_build(path: &Path) -> Result<Self, PccElfError> {
        let bytes = fs::read(path).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed reading cold-built `.olean` `{}`: {e}", path.display()),
            )
        })?;
        let blake3 = blake3::hash(&bytes).to_hex().to_string();
        Ok(Self { bytes, blake3 })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn blake3(&self) -> &str {
        &self.blake3
    }
}

/// Encodes a standard `Elf64_Nhdr` note entry (owner `"NOBLE\0"`, type `"NBLP"`, data-only JSON + NUL).
pub fn encode_pcc_note_payload(note: &NoblePccProofNote) -> Result<Vec<u8>, PccElfError> {
    if note.schema != PCC_PROOF_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "refusing to encode non-v2 note schema `{}` (expected `{PCC_PROOF_SCHEMA}`)",
                note.schema
            ),
        ));
    }
    let json = serde_json::to_string(note).map_err(|e| {
        PccElfError::new(
            "E_PCC_NOTE_ENCODE",
            format!("failed serializing NoblePccProofNote JSON: {e}"),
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

const ALLOWED_V2_NOTE_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "text_bytes_hex",
    "text_blake3",
    "ssa_source",
    "ssa_blake3",
    "lean_version",
    "verified_axioms",
    "proof_cache_key",
    "assurance_tier",
    "btv_proved",
];

/// Parses a strictly data-only `.note.noble.proof` ELF64 `SHT_NOTE` payload (`noble-pcc-btv/v2`).
///
/// Enforces:
/// - `note_bytes.len() <= MAX_PCC_NOTE_BYTES` (`E_PCC_NOTE_TOO_LARGE`)
/// - `schema == "noble-pcc-btv/v2"` and ZERO `lean_proof_tactic` / unknown fields
///   (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
pub fn parse_pcc_note_payload(note_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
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
    let mut found_note: Option<NoblePccProofNote> = None;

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

            // Inspect raw JSON Value via strict duplicate-key-rejecting parser BEFORE schema/field
            // checks or struct deserialization so duplicate keys (`E_PCC_DUPLICATE_JSON_KEY`),
            // untrusted tactic fields, and legacy v1 schemas ALWAYS fail closed (`R37-P2-2`).
            let raw_val: serde_json::Value = parse_strict_json_object(raw_json).map_err(|e| {
                match e {
                    StrictJsonError::DuplicateKey(k) => PccElfError::new(
                        "E_PCC_DUPLICATE_JSON_KEY",
                        format!(".note.noble.proof JSON contains duplicate key `{k}`"),
                    ),
                    StrictJsonError::NonObjectRoot => PccElfError::new(
                        "E_PCC_INVALID_NOTE",
                        ".note.noble.proof JSON payload must be an object",
                    ),
                    StrictJsonError::Syntax(msg) => PccElfError::new(
                        "E_PCC_INVALID_NOTE",
                        format!("invalid JSON in .note.noble.proof: {msg}"),
                    ),
                }
            })?;
            let obj = raw_val.as_object().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    ".note.noble.proof JSON payload must be an object",
                )
            })?;

            if obj.contains_key("lean_proof_tactic") {
                return Err(PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    "`.note.noble.proof` contains forbidden `lean_proof_tactic` field; v2 carrier is strictly data-only",
                ));
            }
            let schema_str = obj.get("schema").and_then(|v| v.as_str());
            if schema_str != Some(PCC_PROOF_SCHEMA) {
                return Err(PccElfError::new(
                    "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                    format!(
                        "`.note.noble.proof` schema {:?} is forbidden (required `{PCC_PROOF_SCHEMA}` data-only schema)",
                        schema_str
                    ),
                ));
            }
            for key in obj.keys() {
                if !ALLOWED_V2_NOTE_KEYS.contains(&key.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!(
                            "`.note.noble.proof` carries forbidden unknown/smuggled field `{key}` under `{PCC_PROOF_SCHEMA}`"
                        ),
                    ));
                }
            }

            let note: NoblePccProofNote = serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!("invalid NoblePccProofNote v2 JSON in .note.noble.proof: {e}"),
                )
            })?;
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

/// Reads `.note.noble.proof` from raw ELF64 bytes with strict size and uniqueness enforcement.
pub fn read_pcc_note_from_elf(elf_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
    let elf = parse_elf64_full(elf_bytes)?;
    let matches: Vec<&Elf64ShdrFull<'_>> = elf
        .sections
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
    parse_pcc_note_payload(note_sec.data)
}

#[derive(Clone, Debug)]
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

fn write_shdr(out: &mut Vec<u8>, s: &ShdrOwned, shentsize: usize) {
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

/// Pure `#![forbid(unsafe_code)]` ELF64 `.note.noble.proof` embedder.
///
/// Appends the non-ALLOC `SHT_NOTE` section, updated `.shstrtab`, and new section header table
/// at the end of the ELF file while keeping ALL existing sections (`.text`, `.dynsym`, `.dynstr`,
/// `.dynamic`, `.symtab`, `.strtab`, `PT_LOAD` segments, and every existing section index) intact.
pub fn embed_pcc_note_in_elf(
    elf_bytes: &[u8],
    note: &NoblePccProofNote,
) -> Result<Vec<u8>, PccElfError> {
    let elf = parse_elf64_full(elf_bytes)?;
    let note_payload = encode_pcc_note_payload(note)?;

    let mut shdrs: Vec<ShdrOwned> = elf
        .sections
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

    // Align and append the new `.note.noble.proof` payload.
    let note_off = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(note_off, 0);
    out.extend_from_slice(&note_payload);

    // Update existing `.note.noble.proof` section header in place, or append a new section.
    if let Some(existing_idx) = elf
        .sections
        .iter()
        .position(|s| s.name == PCC_NOTE_SECTION)
    {
        shdrs[existing_idx].sh_type = SHT_NOTE;
        shdrs[existing_idx].sh_flags = 0;
        shdrs[existing_idx].sh_addr = 0;
        shdrs[existing_idx].sh_offset = note_off as u64;
        shdrs[existing_idx].sh_size = note_payload.len() as u64;
        shdrs[existing_idx].sh_addralign = 4;
        shdrs[existing_idx].sh_entsize = 0;
    } else {
        // Copy `.shstrtab` to an aligned offset at the end and append `.note.noble.proof\0`.
        let mut new_shstrtab = elf.sections[elf.e_shstrndx].data.to_vec();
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

        shdrs[elf.e_shstrndx].sh_offset = shstr_off as u64;
        shdrs[elf.e_shstrndx].sh_size = new_shstrtab.len() as u64;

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

    // Write the updated section header table at an 8-byte aligned offset.
    let new_shoff = align_up(out.len(), 8)
        .ok_or_else(|| PccElfError::new("E_PCC_NOTE_EMBED", "ELF size overflow"))?;
    out.resize(new_shoff, 0);

    let new_shnum = shdrs.len();
    if new_shnum >= usize::from(SHN_LORESERVE) {
        shdrs[0].sh_size = new_shnum as u64;
    }
    for s in &shdrs {
        write_shdr(&mut out, s, elf.e_shentsize);
    }

    // Patch e_shoff (bytes 40..48) and e_shnum (bytes 60..62) in the ELF64 header.
    out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
    let e_shnum_u16 = if new_shnum >= usize::from(SHN_LORESERVE) {
        0u16
    } else {
        new_shnum as u16
    };
    out[60..62].copy_from_slice(&e_shnum_u16.to_le_bytes());

    // Self-check round-trip before returning.
    let roundtrip = read_pcc_note_from_elf(&out)?;
    if &roundtrip != note {
        return Err(PccElfError::new(
            "E_PCC_NOTE_EMBED",
            "embedded .note.noble.proof failed internal round-trip check",
        ));
    }

    Ok(out)
}

fn emit_lean_operand(op: &PccSsaOperand) -> String {
    match op {
        PccSsaOperand::Var(id) => format!("(.var {id})"),
        PccSsaOperand::Imm(v) => {
            let bits = *v as u64;
            format!("(.imm {bits}#64)")
        }
    }
}

fn emit_lean_stmt(stmt: &PccSsaStmt) -> String {
    match stmt {
        PccSsaStmt::Bin { dst, op, lhs, rhs } => format!(
            "(.bin {dst} {} {} {})",
            op.lean_ctor(),
            emit_lean_operand(lhs),
            emit_lean_operand(rhs)
        ),
        PccSsaStmt::Neg { dst, arg } => format!("(.un {dst} .neg {})", emit_lean_operand(arg)),
        PccSsaStmt::Ite {
            dst,
            cond,
            then_stmts,
            then_yield,
            else_stmts,
            else_yield,
        } => {
            let ts: Vec<String> = then_stmts.iter().map(emit_lean_stmt).collect();
            let es: Vec<String> = else_stmts.iter().map(emit_lean_stmt).collect();
            format!(
                "(.ite {dst} {} [{}] {} [{}] {})",
                emit_lean_operand(cond),
                ts.join(", "),
                emit_lean_operand(then_yield),
                es.join(", "),
                emit_lean_operand(else_yield)
            )
        }
    }
}

/// Renders a `PccSsaFunction` into a Lean 4.35 `NobleSsaSem.Program` literal.
pub fn emit_lean_ssa_program(ssa_fn: &PccSsaFunction) -> String {
    let stmts: Vec<String> = ssa_fn.stmts.iter().map(emit_lean_stmt).collect();
    format!(
        "({{ stmts := [{}], ret := {} }} : NobleSsaSem.Program)",
        stmts.join(", "),
        emit_lean_operand(&ssa_fn.ret)
    )
}

/// Constructs the 100% consumer-owned Lean 4.35 verification module from ONLY typed raw `.text`
/// bytes and parsed `NobleSsaSem.Program` constructors (ZERO untrusted strings, ZERO tactics from
/// the producer!).
///
/// Emits:
/// 1. Full universally quantified System V AMD64 ABI + poison-flag theorem:
///    `theorem noble_btv_sound (init : X86_64Sem.AbiInitState) : X86_64Sem.abiRefines [...] ... init := by btv_reduce; all_goals bv_decide`
/// 2. Programmatic `Lean.Elab.Command` / `Lean.Meta` environment verification tail calling
///    `Lean.collectAxioms ``_root_.noble_btv_sound` AND verifying `ConstantInfo.type` + `.thmInfo`
///    in the Lean kernel environment (NO `#print axioms` stdout scraping!).
pub fn render_btv_lean_module(text_bytes: &[u8], ssa_fn: &PccSsaFunction) -> String {
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_ssa_program(ssa_fn);

    [
        "import Lean".to_string(),
        "import Std.Tactic.BVDecide".to_string(),
        "import NobleSsaSem".to_string(),
        "import X86_64Sem".to_string(),
        String::new(),
        format!("theorem {PCC_THEOREM_NAME} (init : X86_64Sem.AbiInitState) :"),
        format!("    X86_64Sem.abiRefines {byte_list} {prog_term} init := by"),
        "  btv_reduce".to_string(),
        "  all_goals bv_decide".to_string(),
        String::new(),
        "section NoblePccAudit".to_string(),
        "open Lean Elab Command Meta in".to_string(),
        "#eval show CommandElabM Unit from do".to_string(),
        "  if (← get).messages.hasErrors then".to_string(),
        "    throwError \"E_PCC_PRIOR_ERRORS: refusing audit after elaboration errors\"".to_string(),
        "  let env ← getEnv".to_string(),
        format!("  let thmName := ``_root_.{PCC_THEOREM_NAME}"),
        "  let some cinfo := env.find? thmName".to_string(),
        "    | throwError \"E_PCC_MISSING_THEOREM: constant not found\"".to_string(),
        "  match cinfo with".to_string(),
        "  | .thmInfo val =>".to_string(),
        "      if !val.levelParams.isEmpty then".to_string(),
        "        throwError \"E_PCC_TYPE_MISMATCH: theorem must have empty universe parameters\""
            .to_string(),
        "  | _ => throwError \"E_PCC_NOT_THEOREM: constant is not a kernel theorem\"".to_string(),
        "  let expectedType ← liftTermElabM do".to_string(),
        format!(
            "    let stx ← `(∀ (init : X86_64Sem.AbiInitState), X86_64Sem.abiRefines {byte_list} {prog_term} init)"
        ),
        "    let e ← Term.elabType stx".to_string(),
        "    Term.synthesizeSyntheticMVarsNoPostponing".to_string(),
        "    instantiateMVars e".to_string(),
        "  let typeOk ← liftTermElabM do".to_string(),
        "    withReducible <| isDefEq cinfo.type expectedType".to_string(),
        "  if !typeOk then".to_string(),
        "    throwError \"E_PCC_TYPE_MISMATCH: ConstantInfo.type does not match consumer abiRefines proposition\""
            .to_string(),
        "  let axioms ← Lean.collectAxioms thmName".to_string(),
        "  let isIdentChar (c : Char) : Bool :=".to_string(),
        "    c.isAlphanum || c == '_' || c == '.'".to_string(),
        "  let allowed (ax : Name) : Bool :=".to_string(),
        "    let s := ax.toString".to_string(),
        format!("    let pfx := \"{PCC_THEOREM_NAME}._native.bv_decide.\""),
        "    s == \"propext\" || s == \"Classical.choice\" || s == \"Quot.sound\" ||".to_string(),
        "    (s.startsWith pfx && s.length > pfx.length && (s.toList.drop pfx.length).all isIdentChar)"
            .to_string(),
        "  let forbidden := axioms.filter (fun ax => !allowed ax)".to_string(),
        "  if !forbidden.isEmpty then".to_string(),
        "    let fStr := String.intercalate \", \" (forbidden.toList.map Name.toString)"
            .to_string(),
        "    throwError \"E_PCC_FORBIDDEN_AXIOM: [{fStr}]\"".to_string(),
        "  let axList := String.intercalate \",\" (axioms.toList.map Name.toString)".to_string(),
        format!("  IO.println s!\"{PCC_AUDIT_MARKER_PREFIX}{{axList}}]\""),
        "end NoblePccAudit".to_string(),
        String::new(),
    ]
    .join("\n")
}

/// Checks whether a single Lean axiom name is strictly in the GPU-HW-45C allowlist.
pub fn is_allowed_btv_axiom(axiom: &str, theorem_name: &str) -> bool {
    if matches!(axiom, "propext" | "Classical.choice" | "Quot.sound") {
        return true;
    }
    let native_prefix = format!("{theorem_name}._native.bv_decide.");
    if let Some(rest) = axiom.strip_prefix(&native_prefix) {
        return !rest.is_empty()
            && rest
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    }
    false
}

/// Parses the structured programmatic audit marker emitted by the consumer-owned Lean
/// `CommandElabM` tail (`NOBLE_PCC_AUDIT_OK:[...]`) and independently re-validates every axiom
/// against `is_allowed_btv_axiom`.
pub fn parse_and_validate_lean_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let mut parsed: Option<Vec<String>> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix(PCC_AUDIT_MARKER_PREFIX) {
            let inner = rest.strip_suffix(']').ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    format!("malformed programmatic Lean audit marker: `{line}`"),
                )
            })?;
            if parsed.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    "multiple programmatic Lean audit markers detected",
                ));
            }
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
            format!("Lean output missing programmatic `{PCC_AUDIT_MARKER_PREFIX}...]` audit sentinel"),
        )
    })?;

    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|ax| !is_allowed_btv_axiom(ax, theorem_name))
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

/// Cryptographic manifest pinning every cached `.olean` file inside a private `0700` directory.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct OleanCacheManifest {
    pub schema: String,
    pub lean_version: String,
    #[serde(default)]
    pub lean_binary_sha256: String,
    pub source_blake3_closure: String,
    pub module_olean_blake3: BTreeMap<String, String>,
}

/// Verified `.olean` bundle handle; holds in-memory `VerifiedOleanBytes` (ZERO re-read from
/// external cache directories!) and stages ONLY explicitly enumerated modules into a private
/// `0o500` `staged_base/` directory for Lean / `leanchecker-paranoid` / `leanexport` imports.
#[derive(Debug)]
pub struct AuthenticatedOleanDir {
    pub path: PathBuf,
    pub cache_mode: &'static str,
    pub module_olean_blake3: BTreeMap<String, String>,
    pub verified_oleans: BTreeMap<String, LegacyVerifiedOleanBytes>,
    pub manifest_pinned: bool,
    /// `true` iff every base `.olean` was either cold-compiled directly from the pinned
    /// in-memory `src_snapshot/` OR authenticated on warm hit against complete explicit
    /// per-module `--require-pinned-oleans --expected-olean-blake3` digests.
    pub base_oleans_authenticated: bool,
    ephemeral_cleanup: Option<PathBuf>,
}

impl AuthenticatedOleanDir {
    /// Stage ONLY the explicitly enumerated `ordered_modules` from in-memory `VerifiedOleanBytes`
    /// into a private `0o500` directory (`0o400` files) — NEVER placing raw cache directories on
    /// `LEAN_PATH` and NEVER re-reading external `.olean` files from disk!
    pub fn stage_into_private_dir(
        &self,
        ordered_modules: &[&str],
        staged_base_dir: &Path,
    ) -> Result<(), PccElfError> {
        set_mode_checked(staged_base_dir, 0o700)?;
        for &mod_name in ordered_modules {
            let verified = self.verified_oleans.get(mod_name).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!("verified `.olean` bundle missing required module `{mod_name}`"),
                )
            })?;
            let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
            fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed staging verified `{mod_name}.olean`: {e}"),
                )
            })?;
            set_mode_checked(&staged_path, 0o400)?;
        }
        set_mode_checked(staged_base_dir, 0o500)?;
        Ok(())
    }
}

impl Drop for AuthenticatedOleanDir {
    fn drop(&mut self) {
        if let Some(dir) = &self.ephemeral_cleanup {
            let _ = set_mode_checked(dir, 0o700);
            let _ = fs::remove_dir_all(dir);
        }
    }
}

struct VerifyOleanEntryParams<'a> {
    entry_dir: &'a Path,
    expected_uid: u32,
    expected_lean_version: &'a str,
    expected_lean_binary_sha256: &'a str,
    expected_source_closure: &'a str,
    modules: &'a [(&'a str, PathBuf)],
    expected_olean_blake3: &'a BTreeMap<String, String>,
    require_pinned_oleans: bool,
}

/// Cryptographically authenticates every `.olean` in `entry_dir` against `manifest.json`
/// (and optional external/compiled-in `expected_olean_blake3` pins) via BLAKE3 +
/// `symlink_metadata` ownership/permission checks.
///
/// Fails closed with:
/// - `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED` when `expected_olean_blake3` is supplied (or
///   `require_pinned_oleans` is set) and `manifest.json` omits or disagrees with a pinned
///   `.olean` hash (defeating a same-UID attacker who co-edits BOTH `.olean` AND `manifest.json`!)
/// - `E_PCC_OLEAN_CACHE_TAMPERED` on any file/manifest mismatch (never silently rebuilds!).
#[allow(clippy::too_many_arguments)]
pub fn verify_authenticated_olean_entry(
    entry_dir: &Path,
    expected_uid: u32,
    expected_lean_version: &str,
    expected_lean_binary_sha256: &str,
    expected_source_closure: &str,
    modules: &[(&str, PathBuf)],
    expected_olean_blake3: &BTreeMap<String, String>,
    require_pinned_oleans: bool,
) -> Result<BTreeMap<String, String>, PccElfError> {
    let verified = verify_authenticated_olean_entry_into_verified_bytes(&VerifyOleanEntryParams {
        entry_dir,
        expected_uid,
        expected_lean_version,
        expected_lean_binary_sha256,
        expected_source_closure,
        modules,
        expected_olean_blake3,
        require_pinned_oleans,
    })?;
    Ok(verified
        .into_iter()
        .map(|(m, v)| (m, v.blake3().to_string()))
        .collect())
}

/// Same authentication as `verify_authenticated_olean_entry`, reading each `.olean` file ONCE
/// into memory and wrapping its authenticated bytes in `VerifiedOleanBytes` (zero TOCTOU).
fn verify_authenticated_olean_entry_into_verified_bytes(
    params: &VerifyOleanEntryParams<'_>,
) -> Result<BTreeMap<String, LegacyVerifiedOleanBytes>, PccElfError> {
    let VerifyOleanEntryParams {
        entry_dir,
        expected_uid,
        expected_lean_version,
        expected_lean_binary_sha256,
        expected_source_closure,
        modules,
        expected_olean_blake3,
        require_pinned_oleans,
    } = *params;
    verify_private_cache_dir(entry_dir, expected_uid)?;

    if require_pinned_oleans && expected_olean_blake3.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required, but no expected .olean BLAKE3 pins were supplied",
        ));
    }

    let manifest_path = entry_dir.join("manifest.json");
    if fs::symlink_metadata(&manifest_path).is_err() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "missing cryptographic `.olean` cache manifest at {}",
                manifest_path.display()
            ),
        ));
    }
    verify_private_cache_file(&manifest_path, expected_uid)?;

    let manifest_raw = fs::read_to_string(&manifest_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "failed reading `.olean` cache manifest {}: {e}",
                manifest_path.display()
            ),
        )
    })?;
    let manifest: OleanCacheManifest = serde_json::from_str(&manifest_raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "corrupt `.olean` cache manifest JSON at {}: {e}",
                manifest_path.display()
            ),
        )
    })?;

    if manifest.schema != PCC_OLEAN_MANIFEST_SCHEMA
        || manifest.lean_version != expected_lean_version
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.source_blake3_closure != expected_source_closure
        || manifest.module_olean_blake3.len() != modules.len()
    {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "`.olean` cache manifest at {} failed metadata/version/binary/closure authentication",
                manifest_path.display()
            ),
        ));
    }

    let has_pins = !expected_olean_blake3.is_empty();
    let mut verified_map: BTreeMap<String, LegacyVerifiedOleanBytes> = BTreeMap::new();

    for (mod_name, _) in modules {
        let Some(manifest_hash) = manifest.module_olean_blake3.get(*mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "`.olean` cache manifest missing BLAKE3 digest for module `{mod_name}`"
                ),
            ));
        };
        if has_pins {
            let Some(pinned_hash) = expected_olean_blake3.get(*mod_name) else {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                    format!(
                        "pinned `.olean` table missing expected BLAKE3 for module `{mod_name}`"
                    ),
                ));
            };
            if manifest_hash != pinned_hash {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                    format!(
                        "`.olean` cache manifest digest for `{mod_name}` ({manifest_hash}) disagrees with pinned expected digest ({pinned_hash}); rejecting forged/unauthenticated manifest"
                    ),
                ));
            }
        }
        let olean_path = entry_dir.join(format!("{mod_name}.olean"));
        verify_private_cache_file(&olean_path, expected_uid)?;
        let bytes = fs::read(&olean_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("failed reading cached `{mod_name}.olean`: {e}"),
            )
        })?;
        let verified = LegacyVerifiedOleanBytes::from_authenticated_bytes(
            bytes,
            manifest_hash,
            "E_PCC_OLEAN_CACHE_TAMPERED",
            &format!("cached `{mod_name}.olean` BLAKE3 mismatch vs manifest"),
        )?;
        if let Some(pinned_hash) = expected_olean_blake3.get(*mod_name) {
            if verified.blake3() != pinned_hash {
                return Err(PccElfError::new(
                    "E_PCC_OLEAN_CACHE_TAMPERED",
                    format!(
                        "cached `{mod_name}.olean` BLAKE3 mismatch vs pinned digest (pinned {pinned_hash}, got {})",
                        verified.blake3()
                    ),
                ));
            }
        }
        verified_map.insert((*mod_name).to_string(), verified);
    }

    Ok(verified_map)
}

/// Request parameters for `ensure_authenticated_oleans` (R14 P1 #1 zero-TOCTOU).
pub struct EnsureOleansRequest<'a> {
    pub cache_prefix: &'a str,
    pub modules: &'a [(&'a str, PathBuf)],
    /// In-memory `.lean` source bytes read ONCE by the caller (from which `source_blake3_closure`
    /// was computed). Cold compilation materializes strictly from these bytes into a private
    /// `0o500`/`0o400` `src_snapshot/` directory and NEVER re-opens external disk `.lean` paths.
    pub module_sources: &'a BTreeMap<String, Vec<u8>>,
    pub lean_bin: &'a Path,
    pub lean_version: &'a str,
    pub lean_binary_sha256: &'a str,
    pub source_blake3_closure: &'a str,
    pub expected_olean_blake3: &'a BTreeMap<String, String>,
    pub require_pinned_oleans: bool,
    pub allow_unpinned_base_cache: bool,
    pub cold_verify: bool,
    pub compile_timeout_ms: u64,
}

/// Compiles and cryptographically authenticates an ordered list of Lean modules using the
/// zero-TOCTOU snapshot pattern (R14 P1 #1):
/// - Materializes `module_sources` into a private `0o500`/`0o400` `src_snapshot/` dir and compiles
///   strictly with `-R <src_snapshot>` inside private `sandbox.build_stage`.
/// - Hashes cold-compiled `.olean` bytes into `VerifiedOleanBytes` BEFORE publishing copies to
///   any external cache via `write_unique_exclusive_tmp` (`create_new(true)`).
/// - On warm hit, requires complete explicit per-module `--require-pinned-oleans --expected-olean-blake3`
///   pins to earn `base_oleans_authenticated = true`; unpinned warm reuse fails closed pre-elaboration
///   (`E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN`) unless `allow_unpinned_base_cache` is passed (which
///   sets `base_oleans_authenticated = false`, downgrading `trust_model` to `"unpinned-dev"`).
pub fn ensure_authenticated_oleans(
    req: &EnsureOleansRequest<'_>,
) -> Result<AuthenticatedOleanDir, PccElfError> {
    let EnsureOleansRequest {
        cache_prefix,
        modules,
        module_sources,
        lean_bin,
        lean_version,
        lean_binary_sha256,
        source_blake3_closure,
        expected_olean_blake3,
        require_pinned_oleans,
        allow_unpinned_base_cache,
        cold_verify,
        compile_timeout_ms,
    } = *req;
    for (mod_name, _) in modules {
        if !module_sources.contains_key(*mod_name) {
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("in-memory source snapshot missing required module `{mod_name}`"),
            ));
        }
    }
    if module_sources.len() != modules.len() {
        return Err(PccElfError::new(
            "E_PCC_SOURCE_CLOSURE_MISMATCH",
            format!(
                "in-memory source snapshot has {} modules, expected {} enumerated modules",
                module_sources.len(),
                modules.len()
            ),
        ));
    }

    let uid = current_effective_uid()?;
    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let nonce = generate_audit_nonce_hex()?;
    let all_modules_externally_pinned = require_pinned_oleans
        && !modules.is_empty()
        && modules
            .iter()
            .all(|(m, _)| expected_olean_blake3.contains_key(*m));
    let manifest_pinned = !expected_olean_blake3.is_empty();

    // Compile strictly from the in-memory `module_sources` snapshot materialized into private
    // `0o500`/`0o400` `sandbox.src_snapshot/`, producing `VerifiedOleanBytes` inside private
    // `sandbox.build_stage` BEFORE any external cache publication!
    let compile_from_snapshot =
        || -> Result<BTreeMap<String, LegacyVerifiedOleanBytes>, PccElfError> {
            let sandbox = LeanSandbox::create("olean")?;
            set_mode_checked(&sandbox.src_snapshot, 0o700)?;
            for (mod_name, _) in modules {
                let src_bytes = module_sources.get(*mod_name).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_PROOF_LIB_MISSING",
                        format!("in-memory source snapshot missing `{mod_name}`"),
                    )
                })?;
                let snap_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
                fs::write(&snap_path, src_bytes).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed writing source snapshot `{mod_name}.lean`: {e}"),
                    )
                })?;
                set_mode_checked(&snap_path, 0o400)?;
            }
            set_mode_checked(&sandbox.src_snapshot, 0o500)?;

            let mut verified_map: BTreeMap<String, LegacyVerifiedOleanBytes> =
                BTreeMap::new();
            for (mod_name, _) in modules {
                let snap_src = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
                let private_tmp_olean = sandbox.build_stage.join(format!(
                    ".{mod_name}.olean.compile.{pid}.{}",
                    TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
                ));
                let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
                let mut cmd = Command::new(lean_bin);
                cmd.arg("-R")
                    .arg(&sandbox.src_snapshot)
                    .arg("-o")
                    .arg(&private_tmp_olean)
                    .arg(&snap_src);
                apply_scrubbed_lean_env_with_paths(
                    &mut cmd,
                    lean_bin,
                    &sandbox.cwd,
                    &sandbox.home,
                    &sandbox.tmp,
                    &[sandbox.build_stage.as_path()],
                );

                let out = run_command_with_timeout(cmd, compile_timeout_ms, mod_name)?;
                if !out.success || out.exit_code != Some(0) {
                    let _ = fs::remove_file(&private_tmp_olean);
                    let combined = format!("{}{}", out.stdout, out.stderr);
                    return Err(PccElfError::new(
                        "E_PCC_PROOF_LIB_COMPILE",
                        format!("failed compiling {mod_name}.lean from src_snapshot with pinned Lean: {combined}"),
                    ));
                }
                let verified =
                    LegacyVerifiedOleanBytes::from_private_sandbox_build(
                        &private_tmp_olean,
                    )?;
                if let Some(expected_hash) = expected_olean_blake3.get(*mod_name) {
                    if verified.blake3() != expected_hash {
                        let _ = fs::remove_file(&private_tmp_olean);
                        return Err(PccElfError::new(
                            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                            format!(
                                "cold-built `{mod_name}.olean` BLAKE3 ({}) disagrees with pinned expected BLAKE3 ({expected_hash})",
                                verified.blake3()
                            ),
                        ));
                    }
                }
                fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
                    let _ = fs::remove_file(&private_tmp_olean);
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging compiled dependency `{mod_name}.olean`: {e}"),
                    )
                })?;
                set_mode_checked(&build_stage_olean, 0o400)?;
                verified_map.insert((*mod_name).to_string(), verified);
            }
            Ok(verified_map)
        };

    if cold_verify {
        let verified_oleans = compile_from_snapshot()?;
        let module_olean_blake3 = verified_oleans
            .iter()
            .map(|(m, v)| (m.clone(), v.blake3().to_string()))
            .collect();
        return Ok(AuthenticatedOleanDir {
            path: PathBuf::new(),
            cache_mode: "cold_ephemeral",
            module_olean_blake3,
            verified_oleans,
            manifest_pinned,
            base_oleans_authenticated: true,
            ephemeral_cleanup: None,
        });
    }

    let cache_root = resolve_private_olean_cache_root()?;
    let mut key_buf = Vec::new();
    key_buf.extend_from_slice(lean_version.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(lean_binary_sha256.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(cache_prefix.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(source_blake3_closure.as_bytes());
    let key = blake3_domain("noble-pcc-olean-cache/v4", &key_buf);
    let entry_dir = cache_root.join(format!("{cache_prefix}-{}", &key[..24]));

    match fs::symlink_metadata(&entry_dir) {
        Ok(_) => {
            if !all_modules_externally_pinned && !allow_unpinned_base_cache {
                return Err(PccElfError::new(
                    "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                    format!(
                        "refusing unpinned warm .olean cache `{}` pre-elaboration (missing complete --require-pinned-oleans --expected-olean-blake3 pins); pass --cold-verify for a clean cold build from pinned src_snapshot, supply complete per-module pins, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                        entry_dir.display()
                    ),
                ));
            }
            let verified_oleans = verify_authenticated_olean_entry_into_verified_bytes(
                &VerifyOleanEntryParams {
                    entry_dir: &entry_dir,
                    expected_uid: uid,
                    expected_lean_version: lean_version,
                    expected_lean_binary_sha256: lean_binary_sha256,
                    expected_source_closure: source_blake3_closure,
                    modules,
                    expected_olean_blake3,
                    require_pinned_oleans,
                },
            )?;
            let module_olean_blake3 = verified_oleans
                .iter()
                .map(|(m, v)| (m.clone(), v.blake3().to_string()))
                .collect();
            return Ok(AuthenticatedOleanDir {
                path: entry_dir,
                cache_mode: if all_modules_externally_pinned {
                    "private_0700_pinned_blake3_authenticated"
                } else {
                    "private_0700_unpinned_diag_warm"
                },
                module_olean_blake3,
                verified_oleans,
                manifest_pinned,
                base_oleans_authenticated: all_modules_externally_pinned,
                ephemeral_cleanup: None,
            });
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!(
                    "failed inspecting .olean cache entry {}: {e}",
                    entry_dir.display()
                ),
            ));
        }
    }

    // Cold cache miss: compile in private `sandbox.build_stage` from `0o500`/`0o400` `src_snapshot/`
    // into `VerifiedOleanBytes` FIRST, then publish copies via `write_unique_exclusive_tmp`
    // (`create_new(true)`) into `staging_dir` and atomically rename into `entry_dir` — NEVER
    // re-reading from `entry_dir`!
    let verified_oleans = compile_from_snapshot()?;
    let module_olean_blake3: BTreeMap<String, String> = verified_oleans
        .iter()
        .map(|(m, v)| (m.clone(), v.blake3().to_string()))
        .collect();

    let staging_dir = cache_root.join(format!(
        ".staging-{cache_prefix}-{pid}-{seq}-{}",
        &nonce[..12]
    ));
    create_exclusive_private_sandbox_dir(&staging_dir)?;
    verify_private_cache_dir(&staging_dir, uid)?;

    let publish_res: Result<(), PccElfError> = (|| {
        for (mod_name, _) in modules {
            let verified = verified_oleans.get(*mod_name).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_CACHE_IO",
                    format!("missing verified `{mod_name}.olean` for cache publication"),
                )
            })?;
            let tmp_path = noble_pcc::pcc_store_world::write_unique_exclusive_tmp(
                &staging_dir,
                &format!("{mod_name}.olean"),
                verified.as_bytes(),
            )?;
            let dst_path = staging_dir.join(format!("{mod_name}.olean"));
            fs::rename(&tmp_path, &dst_path).map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                PccElfError::new(
                    "E_PCC_CACHE_IO",
                    format!("failed moving staged `{mod_name}.olean` into place: {e}"),
                )
            })?;
            set_mode_checked(&dst_path, 0o600)?;
        }
        let manifest = OleanCacheManifest {
            schema: PCC_OLEAN_MANIFEST_SCHEMA.to_string(),
            lean_version: lean_version.to_string(),
            lean_binary_sha256: lean_binary_sha256.to_string(),
            source_blake3_closure: source_blake3_closure.to_string(),
            module_olean_blake3: module_olean_blake3.clone(),
        };
        let manifest_bytes = serde_json::to_vec_pretty(&manifest).map_err(|e| {
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed serializing .olean cache manifest: {e}"),
            )
        })?;
        let tmp_manifest = noble_pcc::pcc_store_world::write_unique_exclusive_tmp(
            &staging_dir,
            "manifest.json",
            &manifest_bytes,
        )?;
        let manifest_path = staging_dir.join("manifest.json");
        fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_manifest);
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed moving staged manifest.json into place: {e}"),
            )
        })?;
        set_mode_checked(&manifest_path, 0o600)?;
        Ok(())
    })();

    if let Err(e) = publish_res {
        let _ = fs::remove_dir_all(&staging_dir);
        return Err(e);
    }

    if let Err(rename_err) = fs::rename(&staging_dir, &entry_dir) {
        let _ = fs::remove_dir_all(&staging_dir);
        if fs::symlink_metadata(&entry_dir).is_err() {
            return Err(PccElfError::new(
                "E_PCC_CACHE_IO",
                format!(
                    "failed atomically publishing .olean cache entry {}: {rename_err}",
                    entry_dir.display()
                ),
            ));
        }
    }

    Ok(AuthenticatedOleanDir {
        path: entry_dir,
        cache_mode: if all_modules_externally_pinned {
            "private_0700_pinned_blake3_authenticated"
        } else {
            "private_0700_cold_built_from_snapshot"
        },
        module_olean_blake3,
        verified_oleans,
        manifest_pinned,
        base_oleans_authenticated: true,
        ephemeral_cleanup: None,
    })
}

pub fn query_lean_version(lean_bin: &Path) -> Result<String, PccElfError> {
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

struct ScalarOleansRequest<'a> {
    proof_dir: &'a Path,
    module_sources: &'a BTreeMap<String, Vec<u8>>,
    lean_bin: &'a Path,
    lean_version: &'a str,
    lean_binary_sha256: &'a str,
    semantics_blake3: &'a str,
    cold_verify: bool,
    trust: &'a LeanTrustOptions,
}

/// Compiles `NobleSsaSem.lean` and `X86_64Sem.lean` from the in-memory `module_sources` snapshot
/// into a private `0700` BLAKE3-authenticated `.olean` cache keyed by
/// `blake3(lean_version || lean_binary_sha256 || semantics_blake3)` (never `/tmp`!).
fn ensure_proof_dir_oleans(
    req: &ScalarOleansRequest<'_>,
) -> Result<AuthenticatedOleanDir, PccElfError> {
    let modules = [
        ("NobleSsaSem", req.proof_dir.join("NobleSsaSem.lean")),
        ("X86_64Sem", req.proof_dir.join("X86_64Sem.lean")),
    ];
    ensure_authenticated_oleans(&EnsureOleansRequest {
        cache_prefix: "scalar-v2",
        modules: &modules,
        module_sources: req.module_sources,
        lean_bin: req.lean_bin,
        lean_version: req.lean_version,
        lean_binary_sha256: req.lean_binary_sha256,
        source_blake3_closure: req.semantics_blake3,
        expected_olean_blake3: &req.trust.expected_olean_blake3,
        require_pinned_oleans: req.trust.require_pinned_oleans,
        allow_unpinned_base_cache: req.trust.allow_unpinned_base_cache,
        cold_verify: req.cold_verify,
        compile_timeout_ms: OLEAN_COMPILE_TIMEOUT_MS,
    })
}

#[derive(Clone, Debug)]
struct LeanCheckResult {
    lean_version: String,
    lean_binary_sha256: String,
    semantics_blake3: String,
    lean_ms: u64,
    axioms: Vec<String>,
    base_oleans_authenticated: bool,
}

/// Enforces pre-elaboration scalar semantics source-closure pinning (`NobleSsaSem.lean` +
/// `X86_64Sem.lean`).
/// - If `--expected-source-closure` is explicitly supplied, requires exact match
///   (`E_PCC_SOURCE_CLOSURE_MISMATCH`).
/// - Otherwise, unless `--allow-unpinned-semantics` is passed, enforces the compiled-in
///   `PINNED_SCALAR_SEMANTICS_BLAKE3` pin BEFORE elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`).
fn enforce_scalar_source_closure_pin(
    semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    if let Some(expected_closure) = &trust.expected_source_closure {
        let norm = normalize_hash_64_hex(expected_closure, "--expected-source-closure")?;
        if semantics_blake3 != norm {
            return Err(PccElfError::new(
                "E_PCC_SOURCE_CLOSURE_MISMATCH",
                format!(
                    "Lean scalar semantics source closure {} != expected {}",
                    semantics_blake3, norm
                ),
            ));
        }
        return Ok(());
    }
    if !trust.allow_unpinned_semantics && semantics_blake3 != PINNED_SCALAR_SEMANTICS_BLAKE3 {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "Lean scalar semantics source closure {} != compiled-in pin {} (pass --allow-unpinned-semantics for downgraded unpinned-dev diagnostics)",
                semantics_blake3, PINNED_SCALAR_SEMANTICS_BLAKE3
            ),
        ));
    }
    Ok(())
}

/// Computes `(trust_model, assurance_tier)` for scalar `verify-elf-pcc` receipts,
/// downgrading honestly to `"unpinned-dev"` / diagnostic whenever base `.olean`s are
/// unauthenticated (`!base_oleans_authenticated`), `--allow-unpinned-base-cache` /
/// `--allow-unpinned-semantics` / `--allow-unpinned-lean` is active, or the Lean binary /
/// scalar semantics source closure differs from compiled-in pins.
pub fn compute_scalar_trust_and_assurance(
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    base_oleans_authenticated: bool,
    trust: &LeanTrustOptions,
) -> (String, String) {
    if !base_oleans_authenticated
        || trust.allow_unpinned_base_cache
        || trust.allow_unpinned_semantics
        || trust.allow_unpinned_lean
        || semantics_blake3 != PINNED_SCALAR_SEMANTICS_BLAKE3
        || lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256
    {
        (
            "unpinned-dev".to_string(),
            PCC_ASSURANCE_TIER_UNPINNED_DIAG.to_string(),
        )
    } else {
        (
            "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
            PCC_ASSURANCE_TIER.to_string(),
        )
    }
}

fn run_lean_btv_check(
    lean_source: &str,
    proof_dir: &Path,
    lean_bin: &Path,
    timeout_ms: u64,
    cold_verify: bool,
    trust: &LeanTrustOptions,
) -> Result<LeanCheckResult, PccElfError> {
    let (verified_lean_bin, lean_binary_sha256) =
        resolve_and_verify_lean_binary(lean_bin, trust)?;
    let (module_sources, semantics_blake3) = read_scalar_semantics_snapshot(proof_dir)?;
    enforce_scalar_source_closure_pin(&semantics_blake3, trust)?;
    let lean_version = query_lean_version(&verified_lean_bin)?;
    let olean_dir = ensure_proof_dir_oleans(&ScalarOleansRequest {
        proof_dir,
        module_sources: &module_sources,
        lean_bin: &verified_lean_bin,
        lean_version: &lean_version,
        lean_binary_sha256: &lean_binary_sha256,
        semantics_blake3: &semantics_blake3,
        cold_verify,
        trust,
    })?;

    let sandbox = LeanSandbox::create("btv")?;
    olean_dir.stage_into_private_dir(&["NobleSsaSem", "X86_64Sem"], &sandbox.staged_base)?;
    let tmp_lean = sandbox.root.join("Verify.lean");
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
        &[sandbox.out_olean.as_path(), sandbox.staged_base.as_path()],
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
                "pinned Lean kernel rejected `{PCC_THEOREM_NAME}` (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(lean_ms, Vec::new(), Some(combined)));
    }

    let axioms = parse_and_validate_lean_axioms(&out.stdout, PCC_THEOREM_NAME).map_err(|err| {
        let found_axioms = err.axioms.clone();
        err.with_lean_details(lean_ms, found_axioms, Some(combined.clone()))
    })?;

    Ok(LeanCheckResult {
        lean_version,
        lean_binary_sha256,
        semantics_blake3,
        lean_ms,
        axioms,
        base_oleans_authenticated: olean_dir.base_oleans_authenticated,
    })
}

// ============================================================================
// Public Subcommand Entrypoints: `prove-elf-btv` & `verify-elf-pcc`
// ============================================================================

/// Producer: proves an ELF64 function's loader-view `.text` bytes satisfy the full universally
/// quantified System V ABI + poison-flag refinement (`X86_64Sem.abiRefines`) via pinned
/// Lean 4.35.0, and optionally embeds a data-only v2 `.note.noble.proof` into `--out-elf`.
pub fn run_prove_elf_btv(args: &ProveElfBtvArgs) -> Result<ProveElfBtvReceipt, PccElfError> {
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

    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)?;
    let ssa_fn = parse_pcc_ssa_function(&ssa_source, &args.fn_name)?;
    let ssa_blake3 = hash_pcc_ssa_source(&ssa_source);
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn);
    let check = run_lean_btv_check(
        &lean_module,
        &args.proof_dir,
        &args.lean_bin,
        DEFAULT_LEAN_TIMEOUT_MS,
        args.cold_verify,
        &args.trust,
    )?;
    let proof_cache_key = compute_proof_cache_key(
        &ssa_blake3,
        &extracted.blake3,
        &check.semantics_blake3,
        &check.lean_version,
    );

    let note = NoblePccProofNote {
        schema: PCC_PROOF_SCHEMA.to_string(),
        fn_name: args.fn_name.clone(),
        text_bytes_hex: extracted.hex.clone(),
        text_blake3: extracted.blake3.clone(),
        ssa_source,
        ssa_blake3: ssa_blake3.clone(),
        lean_version: check.lean_version.clone(),
        verified_axioms: check.axioms.clone(),
        proof_cache_key: proof_cache_key.clone(),
        assurance_tier: PCC_ASSURANCE_TIER.to_string(),
        btv_proved: true,
    };

    let out_elf_path_str = if let Some(out_path) = &args.out_elf_path {
        let embedded_elf = embed_pcc_note_in_elf(&elf_bytes, &note)?;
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

    Ok(ProveElfBtvReceipt {
        status: "ok".to_string(),
        proved: true,
        schema: PCC_PROOF_SCHEMA.to_string(),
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
        assurance_tier: PCC_ASSURANCE_TIER.to_string(),
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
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

/// Zero-trust Consumer: enforces mandatory `--expected-ssa`, loader-view ELF64 validation
/// (`PT_LOAD` + `PT_DYNAMIC` + `.dynsym` + relocation & W+X & init refusal), data-only v2 note
/// enforcement (ZERO untrusted tactics!), consumer-owned Lean 4.35 ABI theorem reconstruction,
/// sandboxed execution with 30s timeout, and programmatic Lean environment axiom & type audit.
pub fn run_verify_elf_pcc(
    args: &VerifyElfPccArgs,
) -> Result<VerifyElfPccReceipt, Box<VerifyElfPccFailure>> {
    if args.expected_ssa_path.as_os_str().is_empty() {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                "verify-elf-pcc requires a non-empty --expected-ssa path",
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

    // 1. Independently validate ELF64 loader view & extract raw machine bytes for `<fn_name>`.
    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)
        .map_err(|e| verify_fail(e, None, Some(expected_ssa_blake3.clone())))?;
    let actual_text_blake3 = extracted.blake3.clone();

    // 2. Read strictly data-only v2 `.note.noble.proof` and fail closed on any tamper/legacy/smuggling.
    let note = read_pcc_note_from_elf(&elf_bytes).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    if note.schema != PCC_PROOF_SCHEMA {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!(
                    "unexpected proof note schema `{}` (expected `{PCC_PROOF_SCHEMA}`)",
                    note.schema
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if !note.btv_proved {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_NOT_PROVED",
                "embedded .note.noble.proof reports btv_proved == false",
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
                    ".note.noble.proof fn_name `{}` != requested `{}`",
                    note.fn_name, args.fn_name
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.text_bytes_hex != extracted.hex || note.text_blake3 != actual_text_blake3 {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_TEXT_MISMATCH",
                format!(
                    "actual ELF `.text` for `{}` disagrees with `.note.noble.proof` (actual_blake3={}, note_blake3={})",
                    args.fn_name, actual_text_blake3, note.text_blake3
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }
    if note.ssa_blake3 != expected_ssa_blake3 || note.ssa_source != expected_ssa {
        return Err(verify_fail(
            PccElfError::new(
                "E_PCC_SPEC_MISMATCH",
                format!(
                    "expected SSA disagrees with `.note.noble.proof` (expected_blake3={}, note_blake3={})",
                    expected_ssa_blake3, note.ssa_blake3
                ),
            ),
            Some(actual_text_blake3),
            Some(expected_ssa_blake3),
        ));
    }

    // 3. Independently parse `--expected-ssa`.
    let ssa_fn = parse_pcc_ssa_function(&expected_ssa, &args.fn_name).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    // 4. Independently reconstruct the 100% consumer-owned Lean 4.35 ABI theorem & programmatic
    //    environment audit tail from `(actual_elf_text_bytes, expected_ssa)` and run pinned Lean
    //    from scratch inside an isolated sandbox with 30s timeout.
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn);
    let check = run_lean_btv_check(
        &lean_module,
        &args.proof_dir,
        &args.lean_bin,
        DEFAULT_LEAN_TIMEOUT_MS,
        args.cold_verify,
        &args.trust,
    )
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
    let (trust_model, assurance_tier) = compute_scalar_trust_and_assurance(
        &check.semantics_blake3,
        &check.lean_binary_sha256,
        check.base_oleans_authenticated,
        &args.trust,
    );

    Ok(VerifyElfPccReceipt {
        status: "verified".to_string(),
        verified: true,
        schema: PCC_PROOF_SCHEMA.to_string(),
        error_code: None,
        error: None,
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        verified_text_bytes_hex: extracted.hex.clone(),
        text_bytes_hex: extracted.hex,
        text_blake3: actual_text_blake3,
        ssa_blake3: expected_ssa_blake3,
        semantics_blake3: check.semantics_blake3,
        proof_cache_key,
        assurance_tier,
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        base_oleans_authenticated: check.base_oleans_authenticated,
        trust_model,
    })
}

#[cfg(test)]
pub(crate) fn build_synthetic_elf64_obj_for_test(fn_name: &str, text_bytes: &[u8]) -> Vec<u8> {
    tests::build_synthetic_elf64_obj(fn_name, text_bytes)
}


// === Extracted from noble_pcc::pcc_elf (Phase 3 TCB slimming) ===

pub const PCC_NOTE_SECTION: &str = ".note.noble.proof";
pub const PCC_NOTE_OWNER: &str = "NOBLE";
pub const PCC_NOTE_TYPE_PROOF: u32 = 0x4e42_4c50; // "NBLP"
pub const PCC_PROOF_SCHEMA: &str = "noble-pcc-btv/v2";
pub const PCC_SEMANTICS_DOMAIN: &str = "noble-pcc-semantics/v2";
pub const PCC_CACHE_KEY_DOMAIN: &str = "noble-pcc-cache-key/v2";
pub const PCC_THEOREM_NAME: &str = "noble_btv_sound";
pub const PCC_AUDIT_MARKER_PREFIX: &str = "NOBLE_PCC_AUDIT_OK:[";
pub const PCC_AUDIT_NONCE_PREFIX: &str = "NOBLE_PCC_AUDIT_OK:";
pub const PCC_OLEAN_MANIFEST_SCHEMA: &str = "noble-pcc-olean-manifest/v1";
pub const PCC_TCB_DISCLOSURE_SCHEMA: &str = "noble-pcc-tcb-disclosure/v1";
pub const PCC_ASSURANCE_TIER: &str = "Tier A (4-arg scalar leaf, System V ABI + poison flags, translation revalidation via Lean 4.35 ofReduceBool)";
pub const PCC_ASSURANCE_TIER_UNPINNED_DIAG: &str = "Diagnostic (unpinned-dev: unauthenticated base .oleans or unpinned Lean/semantics — NOT production-admissible)";
/// Compiled-in BLAKE3 anchor for the scalar semantics source closure
/// (`NobleSsaSem.lean` + `X86_64Sem.lean` under `PCC_SEMANTICS_DOMAIN`).
/// Enforced pre-elaboration (`E_PCC_SEMANTICS_PIN_MISMATCH`) unless `--expected-source-closure`
/// or `--allow-unpinned-semantics` is explicitly passed.
pub const PINNED_SCALAR_SEMANTICS_BLAKE3: &str =
    "3746916619e75ed22b1d4b7cd77ed275f6f631d311fabd5aca3ebdb896529f59";

/// Receipt returned by `verify-elf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfPccReceipt {
    pub status: String,
    pub verified: bool,
    pub schema: String,
    pub error_code: Option<String>,
    pub error: Option<String>,
    pub fn_name: String,
    pub elf_path: String,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub verified_text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub semantics_blake3: String,
    pub proof_cache_key: String,
    pub assurance_tier: String,
    pub lean_version: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    #[serde(default)]
    pub base_oleans_authenticated: bool,
    pub trust_model: String,
}


/// Operand in a pure-`i64` `noble-ssa/0` program (`NobleSsaSem.Operand`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccSsaOperand {
    Var(usize),
    Imm(i64),
}

/// Binary scalar `i64` operations (`NobleSsaSem.BinOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccBinOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    Lt,
    Eq,
}

impl PccBinOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            PccBinOp::Add => ".add",
            PccBinOp::Sub => ".sub",
            PccBinOp::Mul => ".mul",
            PccBinOp::Xor => ".xor",
            PccBinOp::And => ".and",
            PccBinOp::Or => ".or",
            PccBinOp::Shl => ".shl",
            PccBinOp::Shr => ".shr",
            PccBinOp::Lt => ".lt",
            PccBinOp::Eq => ".eq",
        }
    }
}

/// Structured SSA statement (`NobleSsaSem.Stmt`), preserving DAG sharing and nested `if`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccSsaStmt {
    Bin {
        dst: usize,
        op: PccBinOp,
        lhs: PccSsaOperand,
        rhs: PccSsaOperand,
    },
    Neg {
        dst: usize,
        arg: PccSsaOperand,
    },
    Ite {
        dst: usize,
        cond: PccSsaOperand,
        then_stmts: Vec<PccSsaStmt>,
        then_yield: PccSsaOperand,
        else_stmts: Vec<PccSsaStmt>,
        else_yield: PccSsaOperand,
    },
}

/// Parsed pure-`i64` `noble-ssa/0` function matching `NobleSsaSem.Program`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccSsaFunction {
    pub name: String,
    pub params: Vec<String>,
    pub stmts: Vec<PccSsaStmt>,
    pub ret: PccSsaOperand,
}


pub fn compute_proof_cache_key(
    source_blake3: &str,
    text_blake3: &str,
    semantics_blake3: &str,
    lean_version: &str,
) -> String {
    let mut buf = Vec::with_capacity(
        source_blake3.len() + text_blake3.len() + semantics_blake3.len() + lean_version.len() + 3,
    );
    buf.extend_from_slice(source_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_version.as_bytes());
    blake3_domain(PCC_CACHE_KEY_DOMAIN, &buf)
}


// ============================================================================
// Pure-i64 `noble-ssa/0` Parser (12 ops: add/sub/mul/neg/xor/and/or/shl/shr/lt/eq/if)
// ============================================================================

#[derive(Clone, Debug)]
enum SsaOperand {
    Var(String),
    Int(i64),
}

fn tokenize_pcc_ssa(src: &str) -> Vec<String> {
    let mut toks = Vec::new();
    for line in src.lines() {
        let code = line.split("//").next().unwrap_or(line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && &code[i..i + 2] == "->" {
                toks.push("->".into());
                i += 2;
                continue;
            }
            if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
                toks.push(ch.to_string());
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_ascii_whitespace()
                    || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';')
                {
                    break;
                }
                if i + 1 < bytes.len() && &code[i..i + 2] == "->" {
                    break;
                }
                i += 1;
            }
            toks.push(code[start..i].to_string());
        }
    }
    toks
}

struct PccSsaParser<'a> {
    toks: &'a [String],
    pos: usize,
    defined: BTreeSet<String>,
    next_var_id: usize,
}

impl<'a> PccSsaParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<String, PccElfError> {
        let t = self
            .toks
            .get(self.pos)
            .ok_or_else(|| {
                PccElfError::new("E_PCC_SSA_PARSE", "unexpected end of noble-ssa/0 input")
            })?
            .clone();
        self.pos += 1;
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<(), PccElfError> {
        let got = self.next()?;
        if got != expected {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("expected `{expected}`, got `{got}`"),
            ));
        }
        Ok(())
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos += 1;
        }
    }

    fn define_var(&mut self, name: &str) -> Result<usize, PccElfError> {
        if !name.starts_with('%') {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("SSA variable `{name}` must start with `%`"),
            ));
        }
        if !self.defined.insert(name.to_string()) {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("SSA variable `{name}` defined more than once"),
            ));
        }
        let id = self.next_var_id;
        self.next_var_id += 1;
        Ok(id)
    }

    fn parse_operand(&mut self) -> Result<SsaOperand, PccElfError> {
        let tok = self.next()?;
        if tok.starts_with('%') {
            return Ok(SsaOperand::Var(tok));
        }
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16).map_err(|_| {
                PccElfError::new("E_PCC_SSA_PARSE", format!("invalid hex literal `{tok}`"))
            })?;
            return Ok(SsaOperand::Int(u as i64));
        }
        if let Ok(v) = tok.parse::<i64>() {
            return Ok(SsaOperand::Int(v));
        }
        Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("unsupported or invalid i64 operand `{tok}`"),
        ))
    }

    fn resolve_operand(
        op: &SsaOperand,
        env: &BTreeMap<String, usize>,
    ) -> Result<PccSsaOperand, PccElfError> {
        match op {
            SsaOperand::Int(v) => Ok(PccSsaOperand::Imm(*v)),
            SsaOperand::Var(name) => env
                .get(name)
                .copied()
                .map(PccSsaOperand::Var)
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SSA_PARSE",
                        format!("undefined SSA variable `{name}`"),
                    )
                }),
        }
    }

    fn parse_block(
        &mut self,
        parent_env: &BTreeMap<String, usize>,
        expect_yield: bool,
    ) -> Result<(Vec<PccSsaStmt>, PccSsaOperand), PccElfError> {
        self.expect("{")?;
        let mut env = parent_env.clone();
        let mut stmts = Vec::new();
        let mut result: Option<PccSsaOperand> = None;

        loop {
            self.skip_semis();
            match self.peek() {
                Some("}") => {
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    if !expect_yield {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `yield` outside `if` branch",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(Self::resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some("ret") => {
                    if expect_yield {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `ret` inside `if` branch (expected `yield`)",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(Self::resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some(tok) if tok.starts_with('%') => {
                    let dst = self.next()?;
                    let dst_id = self.define_var(&dst)?;
                    self.expect("=")?;
                    let stmt = match self.peek() {
                        Some("if") => {
                            self.next()?;
                            let cond_op = self.parse_operand()?;
                            let cond = Self::resolve_operand(&cond_op, &env)?;
                            let (then_stmts, then_yield) = self.parse_block(&env, true)?;
                            self.expect("else")?;
                            let (else_stmts, else_yield) = self.parse_block(&env, true)?;
                            PccSsaStmt::Ite {
                                dst: dst_id,
                                cond,
                                then_stmts,
                                then_yield,
                                else_stmts,
                                else_yield,
                            }
                        }
                        Some(_) => {
                            let op = self.next()?;
                            let mut args = vec![self.parse_operand()?];
                            while self.peek() == Some(",") {
                                self.next()?;
                                args.push(self.parse_operand()?);
                            }
                            match (op.as_str(), args.as_slice()) {
                                ("i64.neg", [a]) => PccSsaStmt::Neg {
                                    dst: dst_id,
                                    arg: Self::resolve_operand(a, &env)?,
                                },
                                (
                                    bin_name @ ("i64.add" | "i64.sub" | "i64.mul" | "i64.xor"
                                    | "i64.and" | "i64.or" | "i64.shl" | "i64.shr" | "i64.lt"
                                    | "i64.eq"),
                                    [a, b],
                                ) => {
                                    let bin_op = match bin_name {
                                        "i64.add" => PccBinOp::Add,
                                        "i64.sub" => PccBinOp::Sub,
                                        "i64.mul" => PccBinOp::Mul,
                                        "i64.xor" => PccBinOp::Xor,
                                        "i64.and" => PccBinOp::And,
                                        "i64.or" => PccBinOp::Or,
                                        "i64.shl" => PccBinOp::Shl,
                                        "i64.shr" => PccBinOp::Shr,
                                        "i64.lt" => PccBinOp::Lt,
                                        "i64.eq" => PccBinOp::Eq,
                                        _ => unreachable!(),
                                    };
                                    PccSsaStmt::Bin {
                                        dst: dst_id,
                                        op: bin_op,
                                        lhs: Self::resolve_operand(a, &env)?,
                                        rhs: Self::resolve_operand(b, &env)?,
                                    }
                                }
                                _ => {
                                    return Err(PccElfError::new(
                                        "E_PCC_UNSUPPORTED_SSA",
                                        format!(
                                            "unsupported noble-ssa/0 op `{op}` with {} arg(s)",
                                            args.len()
                                        ),
                                    ));
                                }
                            }
                        }
                        None => {
                            return Err(PccElfError::new(
                                "E_PCC_SSA_PARSE",
                                "unexpected EOF after `=`",
                            ));
                        }
                    };
                    env.insert(dst, dst_id);
                    stmts.push(stmt);
                }
                other => {
                    return Err(PccElfError::new(
                        "E_PCC_SSA_PARSE",
                        format!("unexpected token in noble-ssa/0 block: {other:?}"),
                    ));
                }
            }
        }

        let ret_op = result.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SSA_PARSE",
                if expect_yield {
                    "missing `yield` at end of `if` branch"
                } else {
                    "missing `ret` at end of function body"
                },
            )
        })?;
        Ok((stmts, ret_op))
    }

    fn parse_fn(&mut self) -> Result<PccSsaFunction, PccElfError> {
        self.defined.clear();
        self.next_var_id = 0;
        self.expect("fn")?;
        let name = self.next()?;
        self.expect("(")?;
        let mut params = Vec::new();
        let mut env = BTreeMap::new();
        while self.peek() != Some(")") {
            if self.peek() == Some("buf") {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "buffer parameters are outside the pure-i64 BTV subset",
                ));
            }
            let pname = self.next()?;
            let id = self.define_var(&pname)?;
            self.expect(":")?;
            let ty = self.next()?;
            if ty != "i64" {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    format!("unsupported parameter type `{ty}` (expected `i64`)"),
                ));
            }
            if id >= 4 {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "functions with >4 scalar i64 parameters are outside the 4-arg System V BTV subset",
                ));
            }
            env.insert(pname.clone(), id);
            params.push(pname);
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.next()?;
        if ret_ty != "i64" {
            return Err(PccElfError::new(
                "E_PCC_UNSUPPORTED_SSA",
                format!("unsupported return type `{ret_ty}` (expected `i64`)"),
            ));
        }
        let (stmts, ret) = self.parse_block(&env, false)?;
        Ok(PccSsaFunction {
            name,
            params,
            stmts,
            ret,
        })
    }
}

/// Parses a `noble-ssa/0` source string and selects the requested function `<fn_name>`,
/// enforcing the strict `MAX_PCC_SSA_BYTES` DoS cap.
pub fn parse_pcc_ssa_function(
    ssa_source: &str,
    expected_fn_name: &str,
) -> Result<PccSsaFunction, PccElfError> {
    if ssa_source.len() > MAX_PCC_SSA_BYTES {
        return Err(PccElfError::new(
            "E_PCC_SSA_TOO_LARGE",
            format!(
                "SSA source ({} bytes) exceeds maximum allowed {MAX_PCC_SSA_BYTES} bytes",
                ssa_source.len()
            ),
        ));
    }
    let toks = tokenize_pcc_ssa(ssa_source);
    if toks.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            "empty noble-ssa/0 source",
        ));
    }
    let mut parser = PccSsaParser {
        toks: &toks,
        pos: 0,
        defined: BTreeSet::new(),
        next_var_id: 0,
    };
    let mut found = Vec::new();
    while parser.peek().is_some() {
        parser.skip_semis();
        if parser.peek().is_none() {
            break;
        }
        found.push(parser.parse_fn()?);
    }
    let matches: Vec<PccSsaFunction> = found
        .into_iter()
        .filter(|f| f.name == expected_fn_name)
        .collect();
    match matches.len() {
        0 => Err(PccElfError::new(
            "E_PCC_SSA_FN_MISMATCH",
            format!("function `{expected_fn_name}` not found in noble-ssa/0 source"),
        )),
        1 => Ok(matches.into_iter().next().unwrap()),
        _ => Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("duplicate function `{expected_fn_name}` in noble-ssa/0 source"),
        )),
    }
}


/// Candid Trusted Computing Base (TCB) disclosure embedded in every PCC JSON receipt.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TcbDisclosure {
    pub schema: String,
    pub lean_kernel: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub lean_binary_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libleanshared_sha256: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub libinit_shared_sha256: String,
    #[serde(default)]
    pub nix_store_anchored: bool,
    pub source_closure_anchored: bool,
    pub olean_manifest_pinned: bool,
    pub bv_decide_native_checker: String,
    pub isa_semantics_model: String,
    pub rust_verifier_frontend: String,
    pub host_wx_execution_harness: String,
    pub olean_cache_trust_model: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<String>,
}

#[allow(clippy::too_many_arguments)]
pub fn build_mem_tcb_disclosure(
    lean_version: &str,
    lean_binary_sha256: &str,
    libleanshared_sha256: &str,
    libinit_shared_sha256: &str,
    nix_store_anchored: bool,
    source_closure_anchored: bool,
    olean_manifest_pinned: bool,
    cold_verify: bool,
    unbounded: bool,
    avx2_pure_kernel: bool,
    avx512_pure_kernel: bool,
    independent_kernel_verified: bool,
) -> TcbDisclosure {
    let pure_kernel = avx2_pure_kernel || avx512_pure_kernel;
    TcbDisclosure {
        schema: PCC_TCB_DISCLOSURE_SCHEMA.to_string(),
        lean_kernel: format!(
            "{lean_version} kernel typechecker (lean SHA-256 {lean_binary_sha256}, libleanshared.so SHA-256 {libleanshared_sha256}, libInit_shared.so SHA-256 {libinit_shared_sha256}, nix_store_anchored={nix_store_anchored}, scrubbed env)"
        ),
        lean_binary_sha256: lean_binary_sha256.to_string(),
        libleanshared_sha256: libleanshared_sha256.to_string(),
        libinit_shared_sha256: libinit_shared_sha256.to_string(),
        nix_store_anchored,
        source_closure_anchored,
        olean_manifest_pinned,
        bv_decide_native_checker: if pure_kernel {
            "NONE (100% pure Lean 4.35 kernel proofs ONLY: [propext, Classical.choice, Quot.sound], ZERO bv_decide/ofReduceBool native axioms!)".to_string()
        } else if unbounded {
            "Lean 4.35 ofReduceBool native LRAT proof checker + Lean C/LLVM native codegen for consumer-theorem bv_decide ONLY (ZERO library native axioms allowed)".to_string()
        } else {
            "Lean 4.35 ofReduceBool native LRAT proof checker + Lean C/LLVM native codegen for bv_decide (audited strictly against exact enumerated theorem and library axioms)".to_string()
        },
        isa_semantics_model: if avx512_pure_kernel {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv + X86_64Avx2Sem 512-bit ZMM AVX-512BW + k-mask + POPCNT full-u8 (0..255) decoder, ISA semantics, and pure-kernel arbitrary-n nibble-LUT BTV tactic (silicon-fuzzed against host Zen 5 CPU)".to_string()
        } else if avx2_pure_kernel {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv + X86_64Avx2Sem 256-bit YMM AVX2 + POPCNT decoder, ISA semantics, and pure-kernel arbitrary-n nibble-LUT BTV tactic (silicon-fuzzed against host Zen 5 CPU)".to_string()
        } else if unbounded {
            "NobleMemSem + X86_64MemSem + X86_64LoopInv x86_64 decoder, ISA semantics, and arbitrary-n inductive loop-invariant soundness lemmas (silicon-fuzzed against host x86_64 CPU)".to_string()
        } else {
            "NobleMemSem + X86_64MemSem x86_64 decoder and ISA semantics (silicon-fuzzed against host x86_64 CPU)".to_string()
        },
        rust_verifier_frontend: "Pure safe Rust (#![forbid(unsafe_code)]) pcc_mem.rs + pcc_elf.rs loader-view ELF64 parser, strict carrier grammar sanitizer, SSA parser, immutable /nix/store/ path-anchored lean + libleanshared.so + libInit_shared.so + leanexport + nanoda_bin + leanchecker-paranoid SHA-256 pinning, env_clear() child scrubbing, unified BLAKE3 text hash domain, and nonce-bound Lean audit verifier".to_string(),
        host_wx_execution_harness: "Zero-dlopen post-mprotect(RX) reusable opaque checked handle (CPUID+XGETBV -> mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX) -> BLAKE3 directly on finalized RX page -> live hardware rsp/scope/disjointness checked invoke)".to_string(),
        olean_cache_trust_model: if cold_verify {
            "--cold-verify: zero pre-existing .olean reuse; compiled fresh inside ephemeral 0700 directory".to_string()
        } else if olean_manifest_pinned {
            "Private 0700 user-owned directory with atomic publication, per-file BLAKE3 manifest authentication, AND pinned external/compiled-in .olean BLAKE3 verification (fail-closed E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED / E_PCC_OLEAN_CACHE_TAMPERED)".to_string()
        } else {
            "Private 0700 user-owned directory ($NOBLE_PCC_CACHE_DIR -> $XDG_CACHE_HOME/noble-pcc-olean -> $HOME/.cache/noble-pcc-olean) with atomic publication and mandatory per-file BLAKE3 manifest authentication (fail-closed E_PCC_OLEAN_CACHE_TAMPERED on mismatch)".to_string()
        },
        independent_kernel_recheck: if independent_kernel_verified {
            Some("Verified by independent third-party Rust Lean 4 kernel (`leanexport` -> `nanoda_bin` with permitted_axioms=[propext,Classical.choice,Quot.sound] & unpermitted_axiom_hard_error=true) AND `leanchecker-paranoid --fresh`".to_string())
        } else {
            None
        },
    }
}




// === Extracted in Phase 3 TCB slimming ===
/// Resolves the actual `lean` executable file on disk, hashes its raw bytes (plus sibling
/// `../lib/lean/libleanshared.so`) with SHA-256, and enforces fail-closed pinning BEFORE spawning
/// `lean` (`E_PCC_LEAN_BINARY_MISMATCH` / `E_PCC_LIBLEANSHARED_MISMATCH`).
///
/// Defeats `PATH`-swapped fake `lean` scripts/binaries and sibling `libleanshared.so` hijacks.
pub fn resolve_and_verify_lean_binary(
    lean_bin: &Path,
    trust: &LeanTrustOptions,
) -> Result<(PathBuf, String), PccElfError> {
    let tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
    Ok((tc.lean_bin, tc.lean_binary_sha256))
}

/// Generates a fresh 128-bit cryptographic random hex nonce (32 lowercase hex chars)
/// by reading 16 bytes from `/dev/urandom` in pure safe Rust.
pub fn generate_audit_nonce_hex() -> Result<String, PccElfError> {
    let mut raw = [0u8; 16];
    let mut f = fs::File::open("/dev/urandom").map_err(|e| {
        PccElfError::new(
            "E_PCC_ENTROPY_UNAVAILABLE",
            format!("failed opening /dev/urandom for audit nonce: {e}"),
        )
    })?;
    f.read_exact(&mut raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_ENTROPY_UNAVAILABLE",
            format!("failed reading 16 bytes from /dev/urandom: {e}"),
        )
    })?;
    let mut hex = String::with_capacity(32);
    for b in raw {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    Ok(hex)
}

/// Verifies `path` is a regular file (NEVER a symlink), owned by `expected_uid`,
/// with `mode & 0o022 == 0` (not group- or world-writable).
pub fn verify_private_cache_file(path: &Path, expected_uid: u32) -> Result<(), PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("missing or unreadable cached file {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(PccElfError::new(
            "E_PCC_CACHE_SYMLINK_FORBIDDEN",
            format!("refusing symlinked PCC `.olean` cache file: {}", path.display()),
        ));
    }
    if !meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("cached `.olean` entry is not a regular file: {}", path.display()),
        ));
    }
    #[cfg(unix)]
    {
        if meta.uid() != expected_uid {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "cached `.olean` file {} owned by uid {} (expected current uid {expected_uid})",
                    path.display(),
                    meta.uid()
                ),
            ));
        }
        let mode = meta.mode() & 0o7777;
        if (mode & 0o022) != 0 {
            return Err(PccElfError::new(
                "E_PCC_CACHE_INSECURE_PERMS",
                format!(
                    "cached `.olean` file {} has insecure writable mode {:04o} (must satisfy mode & 0o022 == 0)",
                    path.display(),
                    mode
                ),
            ));
        }
    }
    Ok(())
}

/// Validates strict carrier grammar for function names (`^[A-Za-z_][A-Za-z0-9_]{0,63}$`).
/// Validates strict lowercase hex byte string (`^([0-9a-f]{2}){1,MAX_PCC_TEXT_BYTES}$`).
pub fn validate_carrier_hex_bytes(hex: &str, max_bytes: usize) -> Result<(), PccElfError> {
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



#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::{
    DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR, ELF64_EHDR_SIZE, ELF64_SHDR_MIN_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, MAX_PCC_TEXT_BYTES,
};

    const ELF64_PHDR_MIN_SIZE: usize = 56;
    const ELF64_SYM_SIZE: usize = 24;
    const ELF64_DYN_SIZE: usize = 16;
    const ELF64_RELA_SIZE: usize = 24;
    const ELF64_REL_SIZE: usize = 16;
    const STV_DEFAULT: u8 = 0;
    const ET_REL: u16 = 1;
    const ET_DYN: u16 = 3;
    const EM_X86_64: u16 = 62;
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_TLS: u32 = 7;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    const SHT_SYMTAB: u32 = 2;
    const SHT_STRTAB: u32 = 3;
    const SHT_RELA: u32 = 4;
    const SHT_DYNAMIC: u32 = 6;
    const SHT_DYNSYM: u32 = 11;
    const SHT_FINI_ARRAY: u32 = 15;
    const SHT_RELR: u32 = 19;
    const SHF_EXECINSTR: u64 = 4;
    const DT_NULL: i64 = 0;
    const DT_NEEDED: i64 = 1;
    const DT_PLTRELSZ: i64 = 2;
    const DT_HASH: i64 = 4;
    const DT_STRTAB: i64 = 5;
    const DT_SYMTAB: i64 = 6;
    const DT_RELA: i64 = 7;
    const DT_RELASZ: i64 = 8;
    const DT_RELAENT: i64 = 9;
    const DT_STRSZ: i64 = 10;
    const DT_SYMENT: i64 = 11;
    const DT_INIT: i64 = 12;
    const DT_FINI: i64 = 13;
    const DT_REL: i64 = 17;
    const DT_RELSZ: i64 = 18;
    const DT_RELENT: i64 = 19;
    const DT_PLTREL: i64 = 20;
    const DT_TEXTREL: i64 = 22;
    const DT_JMPREL: i64 = 23;
    const DT_FINI_ARRAY: i64 = 26;
    const DT_FINI_ARRAYSZ: i64 = 28;
    const DT_RELRSZ: i64 = 35;
    const DT_RELR: i64 = 36;
    const DT_RELRENT: i64 = 37;
    const DT_GNU_HASH: i64 = 0x6fff_fef5;

    pub(super) fn build_synthetic_elf64_obj(fn_name: &str, text_bytes: &[u8]) -> Vec<u8> {
        let mut shstrtab = Vec::new();
        shstrtab.push(0);
        let sh_text_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");

        let mut strtab = Vec::new();
        strtab.push(0);
        let sym_fn_name_off = strtab.len() as u32;
        strtab.extend_from_slice(fn_name.as_bytes());
        strtab.push(0);

        let mut symtab = vec![0u8; 24];
        symtab.extend_from_slice(&sym_fn_name_off.to_le_bytes());
        symtab.push((1u8 << 4) | 2u8); // STB_GLOBAL | STT_FUNC
        symtab.push(0u8);
        symtab.extend_from_slice(&1u16.to_le_bytes());
        symtab.extend_from_slice(&0u64.to_le_bytes());
        symtab.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&5u16.to_le_bytes());
        elf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let text_off = elf.len() as u64;
        elf.extend_from_slice(text_bytes);
        let pad1 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad1, 0);

        let symtab_off = elf.len() as u64;
        elf.extend_from_slice(&symtab);
        let pad2 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad2, 0);

        let strtab_off = elf.len() as u64;
        elf.extend_from_slice(&strtab);
        let pad3 = align_up(elf.len(), 8).unwrap();
        elf.resize(pad3, 0);

        let shstrtab_off = elf.len() as u64;
        elf.extend_from_slice(&shstrtab);
        let shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(shoff, 0);
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());

        let shdrs = [
            ShdrOwned {
                sh_name: 0,
                sh_type: 0,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 0,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_EXECINSTR | 0x2,
                sh_addr: 0,
                sh_offset: text_off,
                sh_size: text_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 16,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_symtab_name,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: symtab_off,
                sh_size: symtab.len() as u64,
                sh_link: 3,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: 24,
            },
            ShdrOwned {
                sh_name: sh_strtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: strtab_off,
                sh_size: strtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_shstrtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shstrtab_off,
                sh_size: shstrtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
        ];
        for s in &shdrs {
            write_shdr(&mut elf, s, ELF64_SHDR_MIN_SIZE);
        }
        elf
    }

    #[allow(clippy::too_many_arguments)]
    fn write_phdr(
        out: &mut Vec<u8>,
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_filesz: u64,
        p_memsz: u64,
        p_align: u64,
    ) {
        out.extend_from_slice(&p_type.to_le_bytes());
        out.extend_from_slice(&p_flags.to_le_bytes());
        out.extend_from_slice(&p_offset.to_le_bytes());
        out.extend_from_slice(&p_vaddr.to_le_bytes());
        out.extend_from_slice(&p_vaddr.to_le_bytes()); // p_paddr
        out.extend_from_slice(&p_filesz.to_le_bytes());
        out.extend_from_slice(&p_memsz.to_le_bytes());
        out.extend_from_slice(&p_align.to_le_bytes());
    }

    /// Synthesizes a minimal valid ELF64 `ET_DYN` shared library with `PT_LOAD` (R, R+X, R+W),
    /// `PT_DYNAMIC`, `.dynsym`, `.dynstr`, `.text`, `.symtab`, `.strtab`, and `.shstrtab`.
    #[derive(Clone)]
    struct SyntheticDynOpts {
        wx_text: bool,
        add_textrel: bool,
        add_dt_init: bool,
        add_dt_needed: bool,
        add_dt_fini: bool,
        add_dt_fini_array: bool,
        add_fini_section: bool,
        add_dt_relr: bool,
        add_sht_relr: bool,
        split_dt_symtab: bool,
        split_dt_strtab: bool,
        omit_dt_symtab: bool,
        omit_dt_syment: bool,
        dt_syment_override: Option<u64>,
        omit_dt_null: bool,
        overlapping_pt_load: bool,
        multiple_exec_segments: bool,
        exec_gnu_stack: bool,
        add_pt_tls: bool,
        sym_info: u8,
        duplicate_dynsym: bool,
        split_symtab_vaddr: bool,
        split_text_sh_offset: bool,
        reloc_in_fn: bool,
        /// Custom `(r_offset, r_info)` entries emitted in `.rela.dyn` (`SHT_RELA`, and `DT_RELA` when `publish_dt_rela`).
        rela_dyn_entries: Vec<(u64, u64)>,
        publish_dt_rela: bool,
        /// Custom `(r_offset, r_info)` `Elf64_Rela` entries emitted in `DT_JMPREL` (mapped in RW `PT_LOAD`, NOT in `SHT_RELA`).
        dt_jmprel_entries: Vec<(u64, u64)>,
        /// Custom `(r_offset, r_info)` `Elf64_Rel` entries emitted in `DT_REL` (mapped in RW `PT_LOAD`, NOT in `SHT_REL`).
        dt_rel_entries: Vec<(u64, u64)>,
        /// Extra non-target symbols `(name, st_info, st_shndx, st_value, st_size)` appended to `.dynsym` (and `.dynstr`).
        extra_dynsym_entries: Vec<(String, u8, u16, u64, u64)>,
        /// Optional override for `.rela.dyn` `sh_entsize` (defaults to 24).
        rela_sh_entsize_override: Option<u64>,
        /// Optional override for `DT_RELAENT` (defaults to 24).
        dt_relaent_override: Option<u64>,
        /// Optional raw bytes override for `.rela.dyn` (e.g., to test noncanonical 32-byte stride records).
        rela_raw_bytes_override: Option<Vec<u8>>,
        /// Optional override for `.dynsym` `sh_entsize` (defaults to 24).
        dynsym_sh_entsize_override: Option<u64>,
        /// Optional override for `.symtab` `sh_entsize` (defaults to 24).
        symtab_sh_entsize_override: Option<u64>,
        /// Extra `(d_tag, d_val)` dynamic entries appended before `DT_NULL`.
        extra_dyn_entries: Vec<(i64, u64)>,
        /// Optional second `PT_DYNAMIC` header `(prepend_before_main, entries)` mapped in RW `PT_LOAD`.
        second_pt_dynamic: Option<(bool, Vec<(i64, u64)>)>,
        /// Optional overrides for the executable `PT_LOAD` (`p_offset`, `p_filesz`/`p_memsz`, `p_align`).
        text_load_offset_override: Option<u64>,
        text_load_size_override: Option<u64>,
        text_load_align_override: Option<u64>,
        /// Extra `PT_LOAD` program headers `(p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)`.
        extra_pt_loads: Vec<(u32, u64, u64, u64, u64, u64)>,
        /// Omit the default SysV `DT_HASH` table (for testing missing hash or `DT_GNU_HASH`-only ELFs).
        omit_dt_hash: bool,
        /// Optional raw bytes override for SysV `DT_HASH` mapped in the RO `PT_LOAD` segment.
        dt_hash_raw_override: Option<Vec<u8>>,
        /// Optional raw bytes for `DT_GNU_HASH` mapped in the RO `PT_LOAD` segment.
        dt_gnu_hash_raw_override: Option<Vec<u8>>,
        /// Optional raw bytes appended immediately after `.dynsym` in RO `PT_LOAD` without growing `SHT_DYNSYM.sh_size`.
        dynsym_trailing_hidden_bytes: Vec<u8>,
        /// Target symbol `st_other` visibility byte in `.dynsym` (defaults to `STV_DEFAULT = 0`).
        sym_other: u8,
        /// Optional override for target symbol `(st_info, st_other)` in `.symtab`.
        symtab_target_info_other: Option<(u8, u8)>,
        /// Omit `DT_STRSZ` from `PT_DYNAMIC`.
        omit_dt_strsz: bool,
        /// Override the `d_val` emitted for `DT_STRSZ` (defaults to `dynstr.len()`).
        dt_strsz_override: Option<u64>,
        /// Extra raw `.dynsym` entries `(st_name, st_info, st_other, st_shndx, st_value, st_size)` appended verbatim without mutating `.dynstr`.
        extra_raw_dynsym_entries: Vec<(u32, u8, u8, u16, u64, u64)>,
        /// Append raw bytes (without trailing NUL) to `.dynstr` (e.g. for testing unterminated `st_name`).
        dynstr_append_raw_bytes: Vec<u8>,
        /// Optional GNU version section type (`SHT_GNU_VERSYM` / `SHT_GNU_VERDEF` / `SHT_GNU_VERNEED`) to emit.
        add_version_section_type: Option<u32>,
        /// Omit the default non-executable `PT_GNU_STACK` program header (tests `E_PCC_MISSING_NONEXEC_STACK`).
        omit_gnu_stack: bool,
        /// Extra raw program headers `(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)`.
        extra_phdrs: Vec<(u32, u32, u64, u64, u64, u64, u64)>,
        /// Optional override for `PT_DYNAMIC.p_flags` (defaults to `PF_R | PF_W`).
        pt_dynamic_flags_override: Option<u32>,
        /// Optional override for the RW `PT_LOAD.p_flags` containing `PT_DYNAMIC` (defaults to `PF_R | PF_W`).
        rw_load_flags_override: Option<u32>,
    }

    impl Default for SyntheticDynOpts {
        fn default() -> Self {
            Self {
                wx_text: false,
                add_textrel: false,
                add_dt_init: false,
                add_dt_needed: false,
                add_dt_fini: false,
                add_dt_fini_array: false,
                add_fini_section: false,
                add_dt_relr: false,
                add_sht_relr: false,
                split_dt_symtab: false,
                split_dt_strtab: false,
                omit_dt_symtab: false,
                omit_dt_syment: false,
                dt_syment_override: None,
                omit_dt_null: false,
                overlapping_pt_load: false,
                multiple_exec_segments: false,
                exec_gnu_stack: false,
                add_pt_tls: false,
                sym_info: (1u8 << 4) | 2u8, // STB_GLOBAL | STT_FUNC
                duplicate_dynsym: false,
                split_symtab_vaddr: false,
                split_text_sh_offset: false,
                reloc_in_fn: false,
                rela_dyn_entries: Vec::new(),
                publish_dt_rela: false,
                dt_jmprel_entries: Vec::new(),
                dt_rel_entries: Vec::new(),
                extra_dynsym_entries: Vec::new(),
                rela_sh_entsize_override: None,
                dt_relaent_override: None,
                rela_raw_bytes_override: None,
                dynsym_sh_entsize_override: None,
                symtab_sh_entsize_override: None,
                extra_dyn_entries: Vec::new(),
                second_pt_dynamic: None,
                text_load_offset_override: None,
                text_load_size_override: None,
                text_load_align_override: None,
                extra_pt_loads: Vec::new(),
                omit_dt_hash: false,
                dt_hash_raw_override: None,
                dt_gnu_hash_raw_override: None,
                dynsym_trailing_hidden_bytes: Vec::new(),
                sym_other: STV_DEFAULT,
                symtab_target_info_other: None,
                omit_dt_strsz: false,
                dt_strsz_override: None,
                extra_raw_dynsym_entries: Vec::new(),
                dynstr_append_raw_bytes: Vec::new(),
                add_version_section_type: None,
                omit_gnu_stack: false,
                extra_phdrs: Vec::new(),
                pt_dynamic_flags_override: None,
                rw_load_flags_override: None,
            }
        }
    }

    fn build_synthetic_elf64_dyn(
        fn_name: &str,
        text_bytes: &[u8],
        opts: &SyntheticDynOpts,
    ) -> Vec<u8> {
        let mut shstrtab = vec![0u8];
        let sh_dynsym_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynsym\0");
        let sh_dynstr_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynstr\0");
        let sh_text_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_dynamic_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".dynamic\0");
        let sh_rela_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".rela.dyn\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let sh_fini_array_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".fini_array\0");
        let sh_relr_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".relr.dyn\0");
        let sh_versym_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".gnu.version\0");

        let mut dynstr = vec![0u8];
        let fn_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(fn_name.as_bytes());
        dynstr.push(0);

        let text_vaddr: u64 = 0x1000;
        let mut dynsym = vec![0u8; 24];
        dynsym.extend_from_slice(&fn_name_off.to_le_bytes());
        dynsym.push(opts.sym_info);
        dynsym.push(opts.sym_other);
        dynsym.extend_from_slice(&3u16.to_le_bytes()); // section 3 = .text
        dynsym.extend_from_slice(&text_vaddr.to_le_bytes());
        dynsym.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
        if opts.duplicate_dynsym {
            dynsym.extend_from_slice(&fn_name_off.to_le_bytes());
            dynsym.push(opts.sym_info);
            dynsym.push(opts.sym_other);
            dynsym.extend_from_slice(&3u16.to_le_bytes());
            dynsym.extend_from_slice(&text_vaddr.to_le_bytes());
            dynsym.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
        }
        for (extra_name, st_info, st_shndx, st_value, st_size) in &opts.extra_dynsym_entries {
            let extra_off = dynstr.len() as u32;
            dynstr.extend_from_slice(extra_name.as_bytes());
            dynstr.push(0);
            dynsym.extend_from_slice(&extra_off.to_le_bytes());
            dynsym.push(*st_info);
            dynsym.push(0);
            dynsym.extend_from_slice(&st_shndx.to_le_bytes());
            dynsym.extend_from_slice(&st_value.to_le_bytes());
            dynsym.extend_from_slice(&st_size.to_le_bytes());
        }
        for &(st_name, st_info, st_other, st_shndx, st_value, st_size) in
            &opts.extra_raw_dynsym_entries
        {
            dynsym.extend_from_slice(&st_name.to_le_bytes());
            dynsym.push(st_info);
            dynsym.push(st_other);
            dynsym.extend_from_slice(&st_shndx.to_le_bytes());
            dynsym.extend_from_slice(&st_value.to_le_bytes());
            dynsym.extend_from_slice(&st_size.to_le_bytes());
        }
        if !opts.dynstr_append_raw_bytes.is_empty() {
            dynstr.extend_from_slice(&opts.dynstr_append_raw_bytes);
        }

        let mut symtab = vec![0u8; 24];
        let (symtab_info, symtab_other) = opts
            .symtab_target_info_other
            .unwrap_or(((1u8 << 4) | 2u8, 0));
        symtab.extend_from_slice(&fn_name_off.to_le_bytes());
        symtab.push(symtab_info);
        symtab.push(symtab_other);
        symtab.extend_from_slice(&3u16.to_le_bytes());
        let symtab_vaddr = if opts.split_symtab_vaddr {
            text_vaddr + 1
        } else {
            text_vaddr
        };
        symtab.extend_from_slice(&symtab_vaddr.to_le_bytes());
        symtab.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let mut rela_dyn: Vec<u8> = if let Some(raw) = &opts.rela_raw_bytes_override {
            raw.clone()
        } else {
            let mut buf = Vec::new();
            if opts.reloc_in_fn {
                buf.extend_from_slice(&text_vaddr.to_le_bytes()); // r_offset inside fn!
                buf.extend_from_slice(&8u64.to_le_bytes()); // r_info = R_X86_64_RELATIVE
                buf.extend_from_slice(&0i64.to_le_bytes()); // r_addend
            }
            for &(r_offset, r_info) in &opts.rela_dyn_entries {
                buf.extend_from_slice(&r_offset.to_le_bytes());
                buf.extend_from_slice(&r_info.to_le_bytes());
                buf.extend_from_slice(&0i64.to_le_bytes());
            }
            buf
        };
        let _ = &mut rela_dyn;
        let mut jmprel_bytes: Vec<u8> = Vec::new();
        for &(r_offset, r_info) in &opts.dt_jmprel_entries {
            jmprel_bytes.extend_from_slice(&r_offset.to_le_bytes());
            jmprel_bytes.extend_from_slice(&r_info.to_le_bytes());
            jmprel_bytes.extend_from_slice(&0i64.to_le_bytes());
        }
        let mut dt_rel_bytes: Vec<u8> = Vec::new();
        for &(r_offset, r_info) in &opts.dt_rel_entries {
            dt_rel_bytes.extend_from_slice(&r_offset.to_le_bytes());
            dt_rel_bytes.extend_from_slice(&r_info.to_le_bytes());
        }

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        let phoff = ELF64_EHDR_SIZE as u64;
        let mut phnum: u16 = if opts.omit_gnu_stack { 4 } else { 5 }; // PT_LOAD(R), PT_LOAD(RX), PT_LOAD(RW), PT_DYNAMIC[, PT_GNU_STACK]
        if opts.multiple_exec_segments {
            phnum += 1;
        }
        if opts.add_pt_tls {
            phnum += 1;
        }
        if opts.second_pt_dynamic.is_some() {
            phnum += 1;
        }
        phnum += u16::try_from(opts.extra_pt_loads.len()).unwrap();
        phnum += u16::try_from(opts.extra_phdrs.len()).unwrap();
        elf.resize(ELF64_EHDR_SIZE + (phnum as usize) * ELF64_PHDR_MIN_SIZE, 0);

        let dynsym_off = align_up(elf.len(), 8).unwrap();
        elf.resize(dynsym_off, 0);
        elf.extend_from_slice(&dynsym);
        if !opts.dynsym_trailing_hidden_bytes.is_empty() {
            elf.extend_from_slice(&opts.dynsym_trailing_hidden_bytes);
        }

        let dynstr_off = elf.len();
        elf.extend_from_slice(&dynstr);

        let dt_hash_off = if let Some(raw) = &opts.dt_hash_raw_override {
            let off = align_up(elf.len(), 4).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(raw);
            Some(off)
        } else if !opts.omit_dt_hash {
            let nchain = (dynsym.len() / ELF64_SYM_SIZE) as u32;
            let nbucket: u32 = 1;
            let mut hash_buf = Vec::with_capacity(8 + ((nbucket + nchain) as usize) * 4);
            hash_buf.extend_from_slice(&nbucket.to_le_bytes());
            hash_buf.extend_from_slice(&nchain.to_le_bytes());
            let first_sym: u32 = if nchain > 1 { 1 } else { 0 };
            hash_buf.extend_from_slice(&first_sym.to_le_bytes());
            for i in 0..nchain {
                let next: u32 = if i == 0 || i + 1 >= nchain { 0 } else { i + 1 };
                hash_buf.extend_from_slice(&next.to_le_bytes());
            }
            let off = align_up(elf.len(), 4).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(&hash_buf);
            Some(off)
        } else {
            None
        };

        let dt_gnu_hash_off = opts.dt_gnu_hash_raw_override.as_ref().map(|raw| {
            let off = align_up(elf.len(), 8).unwrap();
            elf.resize(off, 0);
            elf.extend_from_slice(raw);
            off
        });

        let ro_filesz = elf.len() as u64;

        // Place .text at offset 0x1000 matching vaddr 0x1000
        let text_off = 0x1000usize;
        elf.resize(text_off, 0);
        elf.extend_from_slice(text_bytes);
        // Optional decoy copy for split_text_sh_offset attack
        let decoy_off = align_up(elf.len(), 16).unwrap();
        elf.resize(decoy_off, 0);
        elf.extend_from_slice(text_bytes);

        // Place .dynamic at offset 0x2000 matching vaddr 0x2000
        let dynamic_off = 0x2000usize;
        elf.resize(dynamic_off, 0);
        let mut dyn_entries: Vec<(i64, u64)> = Vec::new();
        if !opts.omit_dt_symtab {
            let symtab_dt = if opts.split_dt_symtab {
                (dynsym_off as u64) + 8
            } else {
                dynsym_off as u64
            };
            dyn_entries.push((DT_SYMTAB, symtab_dt));
        }
        if !opts.omit_dt_syment {
            dyn_entries.push((
                DT_SYMENT,
                opts.dt_syment_override.unwrap_or(ELF64_SYM_SIZE as u64),
            ));
        }
        let strtab_dt = if opts.split_dt_strtab {
            (dynstr_off as u64) + 1
        } else {
            dynstr_off as u64
        };
        dyn_entries.push((DT_STRTAB, strtab_dt));
        if !opts.omit_dt_strsz {
            dyn_entries.push((
                DT_STRSZ,
                opts.dt_strsz_override.unwrap_or(dynstr.len() as u64),
            ));
        }
        if let Some(hash_off) = dt_hash_off {
            dyn_entries.push((DT_HASH, hash_off as u64));
        }
        if let Some(gnu_hash_off) = dt_gnu_hash_off {
            dyn_entries.push((DT_GNU_HASH, gnu_hash_off as u64));
        }
        if opts.add_dt_needed {
            dyn_entries.push((DT_NEEDED, 1));
        }
        if opts.add_textrel {
            dyn_entries.push((DT_TEXTREL, 0));
        }
        if opts.add_dt_init {
            dyn_entries.push((DT_INIT, text_vaddr));
        }
        if opts.add_dt_fini {
            dyn_entries.push((DT_FINI, text_vaddr));
        }
        if opts.add_dt_fini_array {
            dyn_entries.push((DT_FINI_ARRAY, 0x2000));
            dyn_entries.push((DT_FINI_ARRAYSZ, 8));
        }
        if opts.add_dt_relr {
            dyn_entries.push((DT_RELR, 0x2000));
            dyn_entries.push((DT_RELRSZ, 8));
            dyn_entries.push((DT_RELRENT, 8));
        }
        let dyn_rela_slot = if opts.publish_dt_rela && !rela_dyn.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_RELA, 0));
            dyn_entries.push((DT_RELASZ, rela_dyn.len() as u64));
            dyn_entries.push((
                DT_RELAENT,
                opts.dt_relaent_override.unwrap_or(ELF64_RELA_SIZE as u64),
            ));
            Some(idx)
        } else {
            None
        };
        let dyn_jmprel_slot = if !jmprel_bytes.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_JMPREL, 0));
            dyn_entries.push((DT_PLTRELSZ, jmprel_bytes.len() as u64));
            dyn_entries.push((DT_PLTREL, DT_RELA as u64));
            Some(idx)
        } else {
            None
        };
        let dyn_rel_slot = if !dt_rel_bytes.is_empty() {
            let idx = dyn_entries.len();
            dyn_entries.push((DT_REL, 0));
            dyn_entries.push((DT_RELSZ, dt_rel_bytes.len() as u64));
            dyn_entries.push((DT_RELENT, ELF64_REL_SIZE as u64));
            Some(idx)
        } else {
            None
        };
        for &(tag, val) in &opts.extra_dyn_entries {
            dyn_entries.push((tag, val));
        }
        if !opts.omit_dt_null {
            dyn_entries.push((DT_NULL, 0));
        }
        let dyn_byte_len = dyn_entries.len() * ELF64_DYN_SIZE;
        elf.resize(dynamic_off + dyn_byte_len, 0);

        let rela_off = align_up(elf.len(), 8).unwrap();
        elf.resize(rela_off, 0);
        elf.extend_from_slice(&rela_dyn);
        if let Some(idx) = dyn_rela_slot {
            dyn_entries[idx].1 = rela_off as u64;
        }

        let jmprel_off = align_up(elf.len(), 8).unwrap();
        elf.resize(jmprel_off, 0);
        elf.extend_from_slice(&jmprel_bytes);
        if let Some(idx) = dyn_jmprel_slot {
            dyn_entries[idx].1 = jmprel_off as u64;
        }

        let dt_rel_off = align_up(elf.len(), 8).unwrap();
        elf.resize(dt_rel_off, 0);
        elf.extend_from_slice(&dt_rel_bytes);
        if let Some(idx) = dyn_rel_slot {
            dyn_entries[idx].1 = dt_rel_off as u64;
        }

        let mut dyn_bytes = Vec::with_capacity(dyn_byte_len);
        for (tag, val) in dyn_entries {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }
        elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);

        let second_dyn_span: Option<(bool, usize, usize)> =
            opts.second_pt_dynamic.as_ref().map(|(prepend, entries)| {
                let sec_off = align_up(elf.len(), 8).unwrap();
                elf.resize(sec_off, 0);
                let mut sec_bytes = Vec::with_capacity(entries.len() * ELF64_DYN_SIZE);
                for &(tag, val) in entries {
                    sec_bytes.extend_from_slice(&tag.to_le_bytes());
                    sec_bytes.extend_from_slice(&val.to_le_bytes());
                }
                elf.extend_from_slice(&sec_bytes);
                (*prepend, sec_off, sec_bytes.len())
            });
        // Reserve a dedicated writable non-exec `.got`/`.data` scratch region at
        // `[SYNTHETIC_GOT_VADDR, 0x2600)` inside the RW `PT_LOAD` segment, strictly disjoint
        // from `PT_DYNAMIC`, `.rela.dyn`, `DT_JMPREL`, and `DT_REL`.
        if elf.len() < 0x2600 {
            elf.resize(0x2600, 0);
        }
        let rw_filesz = (elf.len() - dynamic_off) as u64;

        let fini_off = align_up(elf.len(), 8).unwrap();
        elf.resize(fini_off, 0);
        let fini_bytes = if opts.add_fini_section {
            text_vaddr.to_le_bytes().to_vec()
        } else {
            Vec::new()
        };
        elf.extend_from_slice(&fini_bytes);

        let relr_off = align_up(elf.len(), 8).unwrap();
        elf.resize(relr_off, 0);
        let relr_bytes = if opts.add_sht_relr {
            0x2000u64.to_le_bytes().to_vec()
        } else {
            Vec::new()
        };
        elf.extend_from_slice(&relr_bytes);

        let symtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(symtab_off, 0);
        elf.extend_from_slice(&symtab);

        let strtab_off = elf.len();
        elf.extend_from_slice(&dynstr);

        let shstrtab_off = elf.len();
        elf.extend_from_slice(&shstrtab);

        let shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(shoff, 0);

        // Write program headers
        let mut ph_buf = Vec::new();
        let ro_memsz = if opts.overlapping_pt_load {
            text_vaddr + 8
        } else {
            ro_filesz
        };
        write_phdr(&mut ph_buf, PT_LOAD, 4, 0, 0, ro_filesz, ro_memsz, 0x1000);
        let text_flags = if opts.wx_text { 4 | PF_W | PF_X } else { 4 | PF_X };
        let text_load_off = opts.text_load_offset_override.unwrap_or(text_off as u64);
        let text_load_sz = opts
            .text_load_size_override
            .unwrap_or(text_bytes.len() as u64);
        let text_load_align = opts.text_load_align_override.unwrap_or(0x1000);
        write_phdr(
            &mut ph_buf,
            PT_LOAD,
            text_flags,
            text_load_off,
            text_vaddr,
            text_load_sz,
            text_load_sz,
            text_load_align,
        );
        for &(p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_pt_loads {
            write_phdr(
                &mut ph_buf,
                PT_LOAD,
                p_flags,
                p_offset,
                p_vaddr,
                p_filesz,
                p_memsz,
                p_align,
            );
        }
        let rw_load_flags = opts.rw_load_flags_override.unwrap_or(PF_R | PF_W);
        write_phdr(
            &mut ph_buf,
            PT_LOAD,
            rw_load_flags,
            dynamic_off as u64,
            dynamic_off as u64,
            rw_filesz,
            rw_filesz,
            0x1000,
        );
        if opts.multiple_exec_segments {
            write_phdr(
                &mut ph_buf,
                PT_LOAD,
                PF_R | PF_X,
                text_off as u64,
                0x3000,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000,
            );
        }
        let dyn_flags = opts.pt_dynamic_flags_override.unwrap_or(PF_R | PF_W);
        if let Some((true, sec_off, sec_len)) = second_dyn_span {
            write_phdr(
                &mut ph_buf,
                PT_DYNAMIC,
                dyn_flags,
                sec_off as u64,
                sec_off as u64,
                sec_len as u64,
                sec_len as u64,
                8,
            );
        }
        write_phdr(
            &mut ph_buf,
            PT_DYNAMIC,
            dyn_flags,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            dyn_bytes.len() as u64,
            8,
        );
        if let Some((false, sec_off, sec_len)) = second_dyn_span {
            write_phdr(
                &mut ph_buf,
                PT_DYNAMIC,
                dyn_flags,
                sec_off as u64,
                sec_off as u64,
                sec_len as u64,
                sec_len as u64,
                8,
            );
        }
        if !opts.omit_gnu_stack {
            let stack_flags = if opts.exec_gnu_stack {
                PF_R | PF_W | PF_X
            } else {
                PF_R | PF_W
            };
            write_phdr(&mut ph_buf, PT_GNU_STACK, stack_flags, 0, 0, 0, 0, 0x10);
        }
        if opts.add_pt_tls {
            write_phdr(&mut ph_buf, PT_TLS, PF_R, 0, 0x4000, 0, 8, 8);
        }
        for &(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_phdrs {
            write_phdr(
                &mut ph_buf,
                p_type,
                p_flags,
                p_offset,
                p_vaddr,
                p_filesz,
                p_memsz,
                p_align,
            );
        }
        elf[ELF64_EHDR_SIZE..ELF64_EHDR_SIZE + ph_buf.len()].copy_from_slice(&ph_buf);

        let text_sh_off = if opts.split_text_sh_offset {
            decoy_off as u64
        } else {
            text_off as u64
        };
        let mut shdrs = vec![
            ShdrOwned {
                sh_name: 0,
                sh_type: 0,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 0,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_dynsym_name,
                sh_type: SHT_DYNSYM,
                sh_flags: 0x2,
                sh_addr: dynsym_off as u64,
                sh_offset: dynsym_off as u64,
                sh_size: dynsym.len() as u64,
                sh_link: 2,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: opts.dynsym_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_dynstr_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0x2,
                sh_addr: dynstr_off as u64,
                sh_offset: dynstr_off as u64,
                sh_size: dynstr.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_EXECINSTR | 0x2,
                sh_addr: text_vaddr,
                sh_offset: text_sh_off,
                sh_size: text_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 16,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_dynamic_name,
                sh_type: SHT_DYNAMIC,
                sh_flags: 0x3,
                sh_addr: dynamic_off as u64,
                sh_offset: dynamic_off as u64,
                sh_size: dyn_bytes.len() as u64,
                sh_link: 2,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 16,
            },
            ShdrOwned {
                sh_name: sh_rela_name,
                sh_type: SHT_RELA,
                sh_flags: 0x2,
                sh_addr: rela_off as u64,
                sh_offset: rela_off as u64,
                sh_size: rela_dyn.len() as u64,
                sh_link: 1,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: opts.rela_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_symtab_name,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: symtab_off as u64,
                sh_size: symtab.len() as u64,
                sh_link: 7,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: opts.symtab_sh_entsize_override.unwrap_or(24),
            },
            ShdrOwned {
                sh_name: sh_strtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: strtab_off as u64,
                sh_size: dynstr.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ShdrOwned {
                sh_name: sh_shstrtab_name,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shstrtab_off as u64,
                sh_size: shstrtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
        ];
        if opts.add_fini_section {
            shdrs.push(ShdrOwned {
                sh_name: sh_fini_array_name,
                sh_type: SHT_FINI_ARRAY,
                sh_flags: 0x3,
                sh_addr: 0x2080,
                sh_offset: fini_off as u64,
                sh_size: fini_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 8,
            });
        }
        if opts.add_sht_relr {
            shdrs.push(ShdrOwned {
                sh_name: sh_relr_name,
                sh_type: SHT_RELR,
                sh_flags: 0x2,
                sh_addr: 0x2090,
                sh_offset: relr_off as u64,
                sh_size: relr_bytes.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 8,
                sh_entsize: 8,
            });
        }
        if let Some(ver_sh_type) = opts.add_version_section_type {
            shdrs.push(ShdrOwned {
                sh_name: sh_versym_name,
                sh_type: ver_sh_type,
                sh_flags: 0x2,
                sh_addr: 0x20a0,
                sh_offset: relr_off as u64,
                sh_size: 0,
                sh_link: 1,
                sh_info: 0,
                sh_addralign: 2,
                sh_entsize: 2,
            });
        }

        // Patch ELF header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&phoff.to_le_bytes());
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&(ELF64_PHDR_MIN_SIZE as u16).to_le_bytes());
        elf[56..58].copy_from_slice(&phnum.to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&(shdrs.len() as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&8u16.to_le_bytes());

        for s in &shdrs {
            write_shdr(&mut elf, s, ELF64_SHDR_MIN_SIZE);
        }
        elf
    }

    fn encode_raw_note_json(raw_json: &str) -> Vec<u8> {
        let owner = b"NOBLE\0";
        let mut desc = raw_json.as_bytes().to_vec();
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
    }

    #[test]
    fn elf_symbol_text_extraction_and_v2_note_roundtrip() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3]; // leaq (%rdi,%rsi), %rax; retq
        let elf = build_synthetic_elf64_obj("sum_ab", &code);

        let extracted = extract_elf_symbol_text(&elf, "sum_ab").unwrap();
        assert_eq!(extracted.bytes, code);
        assert_eq!(extracted.hex, "488d0437c3");
        assert_eq!(extracted.section_name, ".text");
        assert_eq!(extracted.file_offset, 64);

        // Missing symbol fails closed
        let missing = extract_elf_symbol_text(&elf, "nonexistent").unwrap_err();
        assert_eq!(missing.code, "E_PCC_SYMBOL_MISSING");

        // Empty symbol fails closed
        let empty_elf = build_synthetic_elf64_obj("empty_fn", &[]);
        let empty_err = extract_elf_symbol_text(&empty_elf, "empty_fn").unwrap_err();
        assert_eq!(empty_err.code, "E_PCC_SYMBOL_EMPTY");

        // Oversized .text fails closed
        let huge_code = vec![0x90u8; MAX_PCC_TEXT_BYTES + 1];
        let huge_elf = build_synthetic_elf64_obj("huge_fn", &huge_code);
        assert_eq!(
            extract_elf_symbol_text(&huge_elf, "huge_fn").unwrap_err().code,
            "E_PCC_TEXT_TOO_LARGE"
        );

        // Embed v2 data-only `.note.noble.proof` and verify `.text` stays byte-identical
        let ssa = "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n";
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: ssa.to_string(),
            ssa_blake3: hash_pcc_ssa_source(ssa),
            lean_version: "Lean (version 4.35.0)".to_string(),
            verified_axioms: vec!["propext".to_string()],
            proof_cache_key: "abc123".to_string(),
            assurance_tier: PCC_ASSURANCE_TIER.to_string(),
            btv_proved: true,
        };
        let embedded = embed_pcc_note_in_elf(&elf, &note).unwrap();
        let extracted_after = extract_elf_symbol_text(&embedded, "sum_ab").unwrap();
        assert_eq!(extracted_after.bytes, code);
        assert_eq!(extracted_after.file_offset, extracted.file_offset);
        assert_eq!(read_pcc_note_from_elf(&embedded).unwrap(), note);
    }

    #[test]
    fn data_only_v2_note_forbids_legacy_tactics_and_oversized_notes() {
        // Legacy v1 note with lean_proof_tactic -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v1_json = serde_json::json!({
            "schema": "noble-pcc-btv/v1",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "lean_proof_tactic": "exact True.intro",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v1_json))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // v2 note smuggling lean_proof_tactic -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v2_smuggle = serde_json::json!({
            "schema": "noble-pcc-btv/v2",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "lean_proof_tactic": "sorry",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v2_smuggle))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // v2 note smuggling extra unknown field -> E_PCC_UNTRUSTED_TACTIC_FORBIDDEN
        let v2_extra = serde_json::json!({
            "schema": "noble-pcc-btv/v2",
            "fn_name": "sum_ab",
            "text_bytes_hex": "488d0437c3",
            "text_blake3": "aa",
            "ssa_source": "fn sum_ab(%a: i64) -> i64 { ret %a }",
            "ssa_blake3": "bb",
            "extra_script": "#print axioms",
            "lean_version": "Lean 4.35.0",
            "verified_axioms": [],
            "btv_proved": true
        })
        .to_string();
        assert_eq!(
            parse_pcc_note_payload(&encode_raw_note_json(&v2_extra))
                .unwrap_err()
                .code,
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN"
        );

        // Oversized note payload (>64 KiB) -> E_PCC_NOTE_TOO_LARGE
        let oversized = vec![0u8; MAX_PCC_NOTE_BYTES + 4];
        assert_eq!(
            parse_pcc_note_payload(&oversized).unwrap_err().code,
            "E_PCC_NOTE_TOO_LARGE"
        );
    }

    #[test]
    fn r37_p2_2_rejects_duplicate_json_keys_in_elf_proof_note() {
        // 1. Duplicate top-level `schema` key (smuggling legacy v1 before v2) -> E_PCC_DUPLICATE_JSON_KEY
        let dup_schema_json = r#"{"schema":"noble-pcc-btv/v1","schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let err_schema = parse_pcc_note_payload(&encode_raw_note_json(dup_schema_json))
            .expect_err("duplicate top-level `schema` key in .note.noble.proof MUST fail closed");
        assert_eq!(err_schema.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 2. Duplicate top-level `fn_name` key -> E_PCC_DUPLICATE_JSON_KEY
        let dup_fn_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"evil_fn","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let err_fn = parse_pcc_note_payload(&encode_raw_note_json(dup_fn_json))
            .expect_err("duplicate top-level `fn_name` key in .note.noble.proof MUST fail closed");
        assert_eq!(err_fn.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 3. Duplicate key inside nested JSON object -> E_PCC_DUPLICATE_JSON_KEY
        let dup_nested_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[{"k":1,"k":2}],"btv_proved":true}"#;
        let err_nested = parse_pcc_note_payload(&encode_raw_note_json(dup_nested_json))
            .expect_err("duplicate nested key in .note.noble.proof MUST fail closed");
        assert_eq!(err_nested.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 4. Non-object JSON root and malformed JSON preserve E_PCC_INVALID_NOTE
        let err_non_obj = parse_pcc_note_payload(&encode_raw_note_json(r#"["noble-pcc-btv/v2"]"#))
            .expect_err("non-object .note.noble.proof payload MUST fail closed");
        assert_eq!(err_non_obj.code, "E_PCC_INVALID_NOTE");

        let err_malformed = parse_pcc_note_payload(&encode_raw_note_json(r#"{"schema":"#))
            .expect_err("malformed JSON in .note.noble.proof MUST fail closed");
        assert_eq!(err_malformed.code, "E_PCC_INVALID_NOTE");
    }

    #[test]
    fn r37_p2_3_scans_entire_proof_note_section_and_requires_exact_uniqueness() {
        let valid_json = r#"{"schema":"noble-pcc-btv/v2","fn_name":"sum_ab","text_bytes_hex":"488d0437c3","text_blake3":"aa","ssa_source":"fn sum_ab(%a: i64) -> i64 { ret %a }","ssa_blake3":"bb","lean_version":"Lean 4.35.0","verified_axioms":[],"btv_proved":true}"#;
        let valid_note = encode_raw_note_json(valid_json);

        // 0. Sanity: single valid note succeeds cleanly.
        let ok = parse_pcc_note_payload(&valid_note).expect("single valid note must parse");
        assert_eq!(ok.fn_name, "sum_ab");

        // 1. Two `"NOBLE\0"` proof notes in the same `.note.noble.proof` section -> E_PCC_DUPLICATE_PROOF_NOTE.
        let mut dup_notes = valid_note.clone();
        dup_notes.extend_from_slice(&valid_note);
        let err_dup = parse_pcc_note_payload(&dup_notes)
            .expect_err("duplicate NOBLE proof notes in one section MUST fail closed");
        assert_eq!(err_dup.code, "E_PCC_DUPLICATE_PROOF_NOTE");

        // 2. Valid note followed by malformed/truncated trailing bytes -> E_PCC_INVALID_NOTE.
        for trailing in [vec![0xde, 0xad, 0xbe], vec![0x06, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]] {
            let mut with_garbage = valid_note.clone();
            with_garbage.extend_from_slice(&trailing);
            let err_trail = parse_pcc_note_payload(&with_garbage)
                .expect_err("malformed/truncated trailing bytes after valid note MUST fail closed");
            assert_eq!(err_trail.code, "E_PCC_INVALID_NOTE");
        }

        // 3. Zero matching proof notes (empty section or only non-NOBLE note) -> E_PCC_MISSING_PROOF_NOTE.
        let err_empty = parse_pcc_note_payload(&[])
            .expect_err("empty .note.noble.proof section MUST fail closed");
        assert_eq!(err_empty.code, "E_PCC_MISSING_PROOF_NOTE");

        let mut other_note = Vec::new();
        other_note.extend_from_slice(&4u32.to_le_bytes()); // namesz = 4 ("GNU\0")
        other_note.extend_from_slice(&4u32.to_le_bytes()); // descsz = 4
        other_note.extend_from_slice(&3u32.to_le_bytes()); // NT_GNU_BUILD_ID
        other_note.extend_from_slice(b"GNU\0");
        other_note.extend_from_slice(&[1, 2, 3, 4]);
        let err_missing = parse_pcc_note_payload(&other_note)
            .expect_err("section without NOBLE proof note MUST fail closed");
        assert_eq!(err_missing.code, "E_PCC_MISSING_PROOF_NOTE");

        // 4. Positive control: one valid `"NOBLE\0"` proof note + one well-formed non-NOBLE note passes!
        let mut mixed = valid_note;
        mixed.extend_from_slice(&other_note);
        let ok_mixed = parse_pcc_note_payload(&mixed)
            .expect("single valid NOBLE proof note plus well-formed non-NOBLE note must pass");
        assert_eq!(ok_mixed.fn_name, "sum_ab");
    }

    #[test]
    fn ssa_parser_all_12_ops_and_nested_if_to_lean() {
        let src = r#"
fn clamp_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %t0 = i64.add %a, %b
  %t1 = i64.sub %t0, %c
  %t2 = i64.mul %t1, 3
  %t3 = i64.neg %t2
  %t4 = i64.xor %t3, %d
  %t5 = i64.and %t4, 255
  %t6 = i64.or %t5, 1
  %t7 = i64.shl %t6, 2
  %t8 = i64.shr %t7, 1
  %c0 = i64.lt %t8, 0
  %out = if %c0 {
    yield 0
  } else {
    %c1 = i64.eq %a, %b
    %inner = if %c1 {
      yield 64
    } else {
      yield %t8
    }
    yield %inner
  }
  ret %out
}
"#;
        let parsed = parse_pcc_ssa_function(src, "clamp_mix").unwrap();
        assert_eq!(parsed.name, "clamp_mix");
        assert_eq!(parsed.params, vec!["%a", "%b", "%c", "%d"]);
        let lean_prog = emit_lean_ssa_program(&parsed);
        for needle in [
            ".add",
            ".sub",
            ".mul",
            ".un ",
            ".neg",
            ".xor",
            ".and",
            ".or",
            ".shl",
            ".shr",
            ".lt",
            ".eq",
            ".ite",
            ".var 0",
            ".var 3",
            ".imm 64#64",
            "NobleSsaSem.Program",
        ] {
            assert!(
                lean_prog.contains(needle),
                "expected `{needle}` in Lean Program: {lean_prog}"
            );
        }

        // Consumer-owned rendered module uses AbiInitState + abiRefines + fail-closed programmatic audit
        let rendered = render_btv_lean_module(&[0x48, 0x8d, 0x04, 0x37, 0xc3], &parsed);
        assert!(rendered.contains("X86_64Sem.AbiInitState"));
        assert!(rendered.contains("X86_64Sem.abiRefines"));
        assert!(rendered.contains("Lean.collectAxioms"));
        assert!(rendered.contains("E_PCC_PRIOR_ERRORS"));
        assert!(rendered.contains("NOBLE_PCC_AUDIT_OK:["));
        assert!(!rendered.contains("if (← get).messages.hasErrors then\n    return"));
        assert!(!rendered.contains("#print axioms"));
    }

    #[test]
    fn programmatic_axiom_audit_and_allowlist_enforcement() {
        let ok1 = "NOBLE_PCC_AUDIT_OK:[propext,Classical.choice,Quot.sound,noble_btv_sound._native.bv_decide.ax_1_5]\n";
        let axs = parse_and_validate_lean_axioms(ok1, PCC_THEOREM_NAME).unwrap();
        assert_eq!(axs.len(), 4);

        let ok0 = "NOBLE_PCC_AUDIT_OK:[]\n";
        assert!(parse_and_validate_lean_axioms(ok0, PCC_THEOREM_NAME)
            .unwrap()
            .is_empty());

        let bad_sorry = "NOBLE_PCC_AUDIT_OK:[propext,sorryAx,Classical.choice]\n";
        let err_sorry = parse_and_validate_lean_axioms(bad_sorry, PCC_THEOREM_NAME).unwrap_err();
        assert_eq!(err_sorry.code, "E_PCC_FORBIDDEN_AXIOM");
        assert!(err_sorry.axioms.contains(&"sorryAx".to_string()));

        let bad_custom = "NOBLE_PCC_AUDIT_OK:[propext,evil]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(bad_custom, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_FORBIDDEN_AXIOM"
        );

        let bad_rb = "NOBLE_PCC_AUDIT_OK:[Lean.ofReduceBool]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(bad_rb, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_FORBIDDEN_AXIOM"
        );

        // Old `#print axioms` output or empty output without positive sentinel MUST fail closed
        let spoofed_print = "'noble_btv_sound' depends on axioms: [propext]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(spoofed_print, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_MISSING_AUDIT_SENTINEL"
        );
        assert_eq!(
            parse_and_validate_lean_axioms("", PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_MISSING_AUDIT_SENTINEL"
        );
    }

    #[test]
    fn verify_elf_pcc_fail_closed_metadata_and_tamper_checks() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let ssa = "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n";
        let other_ssa =
            "fn diff_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.sub %a, %b\n  ret %o\n}\n";

        let base_elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let extracted = extract_elf_symbol_text(&base_elf, "sum_ab").unwrap();

        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_unit_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let ssa_path = tmp.join("sum_ab.nssa");
        let other_ssa_path = tmp.join("diff_ab.nssa");
        let empty_ssa_path = tmp.join("empty.nssa");
        fs::write(&ssa_path, ssa).unwrap();
        fs::write(&other_ssa_path, other_ssa).unwrap();
        fs::write(&empty_ssa_path, "   \n").unwrap();

        // 0. Empty --expected-ssa -> E_PCC_MISSING_EXPECTED_SSA
        let no_note_path = tmp.join("no_note.so");
        fs::write(&no_note_path, &base_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: no_note_path.clone(),
            expected_ssa_path: empty_ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_MISSING_EXPECTED_SSA");

        // 1. Missing `.note.noble.proof` -> E_PCC_NOTE_MISSING
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: no_note_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_NOTE_MISSING");

        // Build ELF with embedded v2 note
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: ssa.to_string(),
            ssa_blake3: hash_pcc_ssa_source(ssa),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: vec!["propext".to_string()],
            proof_cache_key: "deadbeef".to_string(),
            assurance_tier: PCC_ASSURANCE_TIER.to_string(),
            btv_proved: true,
        };
        let proved_elf = embed_pcc_note_in_elf(&base_elf, &note).unwrap();

        // 2. 1-byte bitflip inside `.text` -> E_PCC_TEXT_MISMATCH
        let mut flipped_elf = proved_elf.clone();
        flipped_elf[extracted.file_offset as usize] ^= 0x01;
        let flipped_path = tmp.join("flipped.so");
        fs::write(&flipped_path, &flipped_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: flipped_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_TEXT_MISMATCH");

        // 3. Spec swap -> E_PCC_SPEC_MISMATCH
        let proved_path = tmp.join("proved.so");
        fs::write(&proved_path, &proved_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: proved_path,
            expected_ssa_path: other_ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            cold_verify: false,
            trust: LeanTrustOptions::default(),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_SPEC_MISMATCH");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r15_scalar_source_closure_pin_matches_head_and_enforces_pre_elaboration() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join(DEFAULT_PROOF_DIR);
        let head_digest = compute_semantics_blake3(&proof_dir)
            .expect("compute scalar semantics closure against HEAD");
        assert_eq!(
            head_digest, PINNED_SCALAR_SEMANTICS_BLAKE3,
            "PINNED_SCALAR_SEMANTICS_BLAKE3 out of sync with HEAD"
        );

        let default_trust = LeanTrustOptions::default();
        enforce_scalar_source_closure_pin(&head_digest, &default_trust)
            .expect("matching scalar semantics pin must pass pre-elaboration");

        let tampered = "ff".repeat(32);
        let err_mismatch = enforce_scalar_source_closure_pin(&tampered, &default_trust)
            .expect_err("mismatched scalar semantics must fail closed pre-elaboration");
        assert_eq!(err_mismatch.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        let allow_unpinned = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        enforce_scalar_source_closure_pin(&tampered, &allow_unpinned)
            .expect("explicit --allow-unpinned-semantics permits diagnostic override");

        let explicit_match = LeanTrustOptions {
            expected_source_closure: Some(tampered.clone()),
            ..LeanTrustOptions::default()
        };
        enforce_scalar_source_closure_pin(&tampered, &explicit_match)
            .expect("explicit --expected-source-closure matching digest must pass");

        let explicit_mismatch = LeanTrustOptions {
            expected_source_closure: Some("aa".repeat(32)),
            ..LeanTrustOptions::default()
        };
        let err_explicit = enforce_scalar_source_closure_pin(&tampered, &explicit_mismatch)
            .expect_err("mismatched --expected-source-closure must fail closed");
        assert_eq!(err_explicit.code, "E_PCC_SOURCE_CLOSURE_MISMATCH");
    }

    #[test]
    fn r15_scalar_receipt_discloses_base_oleans_authenticated_and_downgrades_unpinned() {
        let default_trust = LeanTrustOptions::default();

        // 1. Authenticated base .oleans + pinned scalar semantics + pinned Lean 4.35 -> authenticated label.
        let (tm_ok, tier_ok) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &default_trust,
        );
        assert_eq!(
            tm_ok,
            "data_only_v2_loader_view_consumer_reconstructed_lean_kernel"
        );
        assert_eq!(tier_ok, PCC_ASSURANCE_TIER);

        // 2. Unauthenticated base .oleans (`base_oleans_authenticated = false`) -> downgraded to unpinned-dev + diagnostic tier!
        let (tm_unauth, tier_unauth) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            false,
            &default_trust,
        );
        assert_eq!(tm_unauth, "unpinned-dev");
        assert_eq!(tier_unauth, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 3. Explicit `--allow-unpinned-base-cache` -> downgraded even if base_oleans_authenticated were true!
        let diag_cache_trust = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };
        let (tm_diag, tier_diag) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &diag_cache_trust,
        );
        assert_eq!(tm_diag, "unpinned-dev");
        assert_eq!(tier_diag, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 4. Explicit `--allow-unpinned-semantics` or unpinned Lean SHA -> downgraded.
        let unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let (tm_sem, tier_sem) = compute_scalar_trust_and_assurance(
            PINNED_SCALAR_SEMANTICS_BLAKE3,
            PINNED_LEAN_435_BINARY_SHA256,
            true,
            &unpinned_sem,
        );
        assert_eq!(tm_sem, "unpinned-dev");
        assert_eq!(tier_sem, PCC_ASSURANCE_TIER_UNPINNED_DIAG);

        // 5. VerifyElfPccReceipt JSON explicitly serializes `base_oleans_authenticated`.
        let receipt = VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "sum_ab".to_string(),
            elf_path: "sum_ab.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1000,
            text_size_bytes: 4,
            text_bytes_hex: "01f789f8".to_string(),
            verified_text_bytes_hex: "01f789f8".to_string(),
            text_blake3: "11".repeat(32),
            ssa_blake3: "22".repeat(32),
            semantics_blake3: PINNED_SCALAR_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: "33".repeat(32),
            assurance_tier: tier_unauth.clone(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: false,
            trust_model: tm_unauth.clone(),
        };
        let json: serde_json::Value = serde_json::to_value(&receipt).unwrap();
        assert_eq!(json["base_oleans_authenticated"], serde_json::json!(false));
        assert_eq!(json["trust_model"], serde_json::json!("unpinned-dev"));
        assert_eq!(
            json["assurance_tier"],
            serde_json::json!(PCC_ASSURANCE_TIER_UNPINNED_DIAG)
        );
    }

    #[test]
    fn r35_p2_4_read_pcc_note_rejects_non_current_e_version() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let base = build_synthetic_elf64_obj("sum_ab", &code);
        for bad_version in [0u32, 2u32, u32::MAX] {
            let mut bad = base.clone();
            bad[20..24].copy_from_slice(&bad_version.to_le_bytes());
            assert_eq!(
                read_pcc_note_from_elf(&bad)
                    .expect_err("non-current e_version must fail read_pcc_note_from_elf")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
        }
    }
}
