use std::collections::BTreeMap;
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;

pub const ELF_NOTE_SECTION: &str = ".note.noble.cert";
pub const ELF_TEXT_SECTION: &str = ".text";

pub const LEAN_NOALIAS_THEOREM: &str = "NobleAffineNoAlias.bufPairKernel_noalias_sound";

/// Canonical payload of the tamper-evident ELF `.note.noble.cert` integrity receipt.
///
/// NOTE: `.note.noble.cert` is a tamper-evident integrity receipt binding execution-relevant ELF
/// sections and build-time proof metadata. Against full binary + receipt replacement, consumers
/// must pin `--expected-cert` or `--expected-exec-hash` from an externally trusted record.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NobleFfiCertPayload {
    pub schema: String,
    pub receipt_kind: String,
    pub lib_name: String,
    pub functions: Vec<String>,
    pub text_blake3: String,
    pub text_size_bytes: u64,
    pub exec_sections: BTreeMap<String, SectionDigest>,
    pub exec_sections_blake3: String,
    pub alpha_blake3: String,
    pub affine_proven_disjoint: bool,
    pub llvm_audit_passed: bool,
    pub alive2_scope: String,
    pub alive2_outcome: String,
    pub alive2_per_function: BTreeMap<String, String>,
    pub alive2_verified_functions: Vec<String>,
    pub alive2_skipped_loop_functions: Vec<String>,
    pub lean_theorem: String,
}

/// Tamper-evident ELF `.note.noble.cert` integrity receipt (not standalone adversarial semantic
/// proof without external commitment pinning).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NobleFfiCert {
    pub schema: String,
    pub receipt_kind: String,
    pub lib_name: String,
    pub functions: Vec<String>,
    pub text_blake3: String,
    pub text_size_bytes: u64,
    pub exec_sections: BTreeMap<String, SectionDigest>,
    pub exec_sections_blake3: String,
    pub alpha_blake3: String,
    pub affine_proven_disjoint: bool,
    pub llvm_audit_passed: bool,
    pub alive2_scope: String,
    pub alive2_outcome: String,
    pub alive2_per_function: BTreeMap<String, String>,
    pub alive2_verified_functions: Vec<String>,
    pub alive2_skipped_loop_functions: Vec<String>,
    pub lean_theorem: String,
    pub cert_blake3: String,
}

impl NobleFfiCert {
    /// Serializes the canonical integrity receipt payload (all fields except `cert_blake3`) in fixed field order.
    pub fn canonical_payload_json(&self) -> Result<String, String> {
        let payload = NobleFfiCertPayload {
            schema: self.schema.clone(),
            receipt_kind: self.receipt_kind.clone(),
            lib_name: self.lib_name.clone(),
            functions: self.functions.clone(),
            text_blake3: self.text_blake3.clone(),
            text_size_bytes: self.text_size_bytes,
            exec_sections: self.exec_sections.clone(),
            exec_sections_blake3: self.exec_sections_blake3.clone(),
            alpha_blake3: self.alpha_blake3.clone(),
            affine_proven_disjoint: self.affine_proven_disjoint,
            llvm_audit_passed: self.llvm_audit_passed,
            alive2_scope: self.alive2_scope.clone(),
            alive2_outcome: self.alive2_outcome.clone(),
            alive2_per_function: self.alive2_per_function.clone(),
            alive2_verified_functions: self.alive2_verified_functions.clone(),
            alive2_skipped_loop_functions: self.alive2_skipped_loop_functions.clone(),
            lean_theorem: self.lean_theorem.clone(),
        };
        serde_json::to_string(&payload).map_err(|e| e.to_string())
    }

    /// Computes `blake3_domain("noble-ffi-cert/v1", &canonical_payload_json)` committing to all
    /// execution-relevant ELF sections and build-time proof metadata.
    pub fn compute_cert_blake3(&self) -> Result<String, String> {
        let payload_json = self.canonical_payload_json()?;
        Ok(blake3_domain("noble-ffi-cert/v1", payload_json.as_bytes()))
    }
}

pub const ELF_NOTE_OWNER: &str = "NOBLE";
pub const ELF_NOTE_TYPE_CERT: u32 = 0x4e42_4c31; // "NBL1"
pub const ELF_TEXT_DOMAIN: &str = "noble-elf-text/v1";
pub const ELF_SECTION_DOMAIN: &str = "noble-elf-section/v1";
pub const ELF_EXEC_SECTIONS_DOMAIN: &str = "noble-elf-exec-sections/v1";
pub const ELF_CERT_SCHEMA: &str = "noble-ffi-cert/v1";
pub const ELF_RECEIPT_KIND: &str = "integrity_receipt";

/// Execution-relevant ELF64 sections covered by the tamper-evident integrity receipt
/// committed inside `.note.noble.cert`.
pub const EXEC_RELEVANT_SECTIONS: &[&str] = &[
    ".text",
    ".rodata",
    ".plt",
    ".plt.got",
    ".plt.sec",
    ".rela.dyn",
    ".rela.plt",
    ".init",
    ".fini",
    ".init_array",
    ".fini_array",
    ".got",
    ".got.plt",
    ".data.rel.ro",
    ".eh_frame",
    ".eh_frame_hdr",
];

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct SectionDigest {
    pub size: u64,
    pub blake3: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VerifyElfExpectations {
    pub expected_cert_blake3: Option<String>,
    pub expected_exec_sections_blake3: Option<String>,
}

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_SHDR_MIN_SIZE: usize = 64;
const SHN_XINDEX: u16 = 0xffff;
const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Elf64Section<'a> {
    pub name: &'a str,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub data: &'a [u8],
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfErrorDetails {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected_text_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual_text_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected_text_size_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual_text_size_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected_cert_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual_cert_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected_exec_sections_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual_exec_sections_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mismatched_sections: Option<Vec<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfError {
    pub code: String,
    pub message: String,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    pub details: Option<Box<VerifyElfErrorDetails>>,
}

impl VerifyElfError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            details: None,
        }
    }

    pub fn with_details(mut self, details: VerifyElfErrorDetails) -> Self {
        self.details = Some(Box::new(details));
        self
    }

    pub fn to_json(&self, path: Option<&str>) -> serde_json::Value {
        let mut obj = serde_json::json!({
            "status": "rejected",
            "verified": false,
            "code": self.code,
            "error": self.message,
        });
        if let Some(p) = path {
            obj["path"] = serde_json::Value::String(p.to_string());
        }
        if let Some(d) = &self.details {
            if let Some(v) = &d.expected_text_blake3 {
                obj["expected_text_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = &d.actual_text_blake3 {
                obj["actual_text_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = d.expected_text_size_bytes {
                obj["expected_text_size_bytes"] = serde_json::Value::from(v);
            }
            if let Some(v) = d.actual_text_size_bytes {
                obj["actual_text_size_bytes"] = serde_json::Value::from(v);
            }
            if let Some(v) = &d.expected_cert_blake3 {
                obj["expected_cert_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = &d.actual_cert_blake3 {
                obj["actual_cert_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = &d.expected_exec_sections_blake3 {
                obj["expected_exec_sections_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = &d.actual_exec_sections_blake3 {
                obj["actual_exec_sections_blake3"] = serde_json::Value::String(v.clone());
            }
            if let Some(v) = &d.mismatched_sections {
                obj["mismatched_sections"] = serde_json::json!(v);
            }
        }
        obj
    }
}

impl std::fmt::Display for VerifyElfError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfReport {
    pub status: String,
    pub verified: bool,
    pub code: String,
    pub receipt_kind: String,
    pub trust_model: String,
    pub external_commitment_checked: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    pub elf_bytes: usize,
    pub text_section_offset: u64,
    pub text_size_bytes: u64,
    pub text_blake3: String,
    pub exec_sections: BTreeMap<String, SectionDigest>,
    pub exec_sections_blake3: String,
    pub note_section_offset: u64,
    pub note_size_bytes: u64,
    pub note_owner: String,
    pub note_type_hex: String,
    pub cert_blake3: String,
    pub alive2_scope: String,
    pub alive2_per_function: BTreeMap<String, String>,
    pub certificate: NobleFfiCert,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice = bytes.get(off..off.checked_add(2)?)?;
    Some(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn align_up_4(n: usize) -> Option<usize> {
    n.checked_add(3).map(|v| v & !3)
}

fn read_cstr(table: &[u8], off: usize) -> Option<&str> {
    let tail = table.get(off..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    std::str::from_utf8(&tail[..nul]).ok()
}

/// Computes the domain-separated BLAKE3 digest of an ELF `.text` section.
pub fn hash_elf_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(ELF_TEXT_DOMAIN, text_bytes)
}

/// Returns true if an ELF64 section name is execution-relevant and must be covered by the
/// tamper-evident integrity receipt committed in `.note.noble.cert`.
pub fn is_exec_relevant_section(name: &str) -> bool {
    EXEC_RELEVANT_SECTIONS.contains(&name)
        || name.starts_with(".rodata.")
        || name.starts_with(".text.")
        || name.starts_with(".rela.text")
        || name.starts_with(".rela.rodata")
}

/// Computes the domain-separated BLAKE3 digest of a named ELF64 section.
/// Uses `ELF_TEXT_DOMAIN` for `.text` so `exec_sections[".text"].blake3 == text_blake3`.
pub fn hash_elf_section_bytes(section_name: &str, data: &[u8]) -> String {
    if section_name == ELF_TEXT_SECTION {
        hash_elf_text_bytes(data)
    } else {
        let domain = format!("{ELF_SECTION_DOMAIN}:{section_name}");
        blake3_domain(&domain, data)
    }
}

/// Computes the combined deterministic BLAKE3 digest over all execution-relevant sections.
pub fn hash_exec_sections_map(
    sections: &BTreeMap<String, SectionDigest>,
) -> Result<String, String> {
    let canonical = serde_json::to_string(sections).map_err(|e| e.to_string())?;
    Ok(blake3_domain(
        ELF_EXEC_SECTIONS_DOMAIN,
        canonical.as_bytes(),
    ))
}

fn collect_exec_sections_from_parsed(
    sections: &[Elf64Section<'_>],
) -> Result<(BTreeMap<String, SectionDigest>, String), VerifyElfError> {
    let mut map: BTreeMap<String, SectionDigest> = BTreeMap::new();
    for sec in sections {
        if sec.sh_type == SHT_NOBITS || !is_exec_relevant_section(sec.name) {
            continue;
        }
        let digest = SectionDigest {
            size: sec.data.len() as u64,
            blake3: hash_elf_section_bytes(sec.name, sec.data),
        };
        if map.insert(sec.name.to_string(), digest).is_some() {
            return Err(VerifyElfError::new(
                "E_ELF_DUPLICATE_SECTION",
                format!("duplicate execution-relevant ELF64 section `{}`", sec.name),
            ));
        }
    }
    let combined = hash_exec_sections_map(&map).map_err(|e| {
        VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!("failed hashing execution-relevant sections map: {e}"),
        )
    })?;
    Ok((map, combined))
}

/// Extracts and hashes all execution-relevant ELF64 sections present in `bytes`.
pub fn collect_exec_sections(
    bytes: &[u8],
) -> Result<(BTreeMap<String, SectionDigest>, String), VerifyElfError> {
    let sections = parse_elf64_sections(bytes)?;
    collect_exec_sections_from_parsed(&sections)
}

/// Pure `#![forbid(unsafe_code)]` ELF64 section-header parser.
pub fn parse_elf64_sections(bytes: &[u8]) -> Result<Vec<Elf64Section<'_>>, VerifyElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!(
                "file too small for ELF64 header ({} < {ELF64_EHDR_SIZE} bytes)",
                bytes.len()
            ),
        ));
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            "missing ELF magic bytes (\\x7fELF)",
        ));
    }
    if bytes[4] != ELFCLASS64 {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!("unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]),
        ));
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!(
                "unsupported ELF endianness {} (expected ELFDATA2LSB=1)",
                bytes[5]
            ),
        ));
    }

    let shoff_u64 = read_u64_le(bytes, 40)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "failed reading e_shoff"))?;
    let shentsize = read_u16_le(bytes, 58)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "failed reading e_shentsize"))?
        as usize;
    let shnum_raw = read_u16_le(bytes, 60)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "failed reading e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "failed reading e_shstrndx"))?;

    if shoff_u64 == 0 {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            "ELF64 has no section header table (e_shoff == 0)",
        ));
    }
    if shentsize < ELF64_SHDR_MIN_SIZE {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!("invalid e_shentsize {shentsize} (expected >= {ELF64_SHDR_MIN_SIZE})"),
        ));
    }

    let shoff = usize::try_from(shoff_u64)
        .map_err(|_| VerifyElfError::new("E_NOT_ELF64", "e_shoff overflows usize"))?;

    // Handle ELF64 extended section numbering (SHN_XINDEX) when e_shnum == 0 or e_shstrndx == 0xffff.
    let shnum: usize = if shnum_raw == 0 {
        let sh0_size = read_u64_le(bytes, shoff.saturating_add(32)).ok_or_else(|| {
            VerifyElfError::new("E_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        usize::try_from(sh0_size)
            .map_err(|_| VerifyElfError::new("E_NOT_ELF64", "extended shnum overflows usize"))?
    } else {
        usize::from(shnum_raw)
    };
    if shnum == 0 {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            "ELF64 section header table has zero entries",
        ));
    }

    let shstrndx: usize = if shstrndx_raw == SHN_XINDEX {
        let sh0_link = read_u32_le(bytes, shoff.saturating_add(40)).ok_or_else(|| {
            VerifyElfError::new("E_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        sh0_link as usize
    } else {
        usize::from(shstrndx_raw)
    };

    let table_bytes = shnum
        .checked_mul(shentsize)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "section table size overflow"))?;
    let table_end = shoff
        .checked_add(table_bytes)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "section table end overflow"))?;
    if table_end > bytes.len() {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!(
                "section header table exceeds file bounds ({table_end} > {})",
                bytes.len()
            ),
        ));
    }
    if shstrndx >= shnum {
        return Err(VerifyElfError::new(
            "E_NOT_ELF64",
            format!("e_shstrndx ({shstrndx}) out of bounds for shnum ({shnum})"),
        ));
    }

    let shstr_hdr_off = shoff + shstrndx * shentsize;
    let shstr_file_off = read_u64_le(bytes, shstr_hdr_off + 24)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "invalid .shstrtab offset"))?;
    let shstr_size = read_u64_le(bytes, shstr_hdr_off + 32)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "invalid .shstrtab size"))?;
    let shstr_end = shstr_file_off
        .checked_add(shstr_size)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", ".shstrtab bounds overflow"))?;
    let shstrtab = bytes
        .get(shstr_file_off..shstr_end)
        .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", ".shstrtab exceeds file bounds"))?;

    let mut sections = Vec::with_capacity(shnum);
    for idx in 0..shnum {
        let base = shoff + idx * shentsize;
        let sh_name = read_u32_le(bytes, base)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_name"))?
            as usize;
        let sh_type = read_u32_le(bytes, base + 4)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_type"))?;
        let sh_flags = read_u64_le(bytes, base + 8)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_flags"))?;
        let sh_addr = read_u64_le(bytes, base + 16)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_addr"))?;
        let sh_offset = read_u64_le(bytes, base + 24)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_offset"))?;
        let sh_size = read_u64_le(bytes, base + 32)
            .ok_or_else(|| VerifyElfError::new("E_NOT_ELF64", "truncated sh_size"))?;

        let name = read_cstr(shstrtab, sh_name).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            let off_usize = usize::try_from(sh_offset).map_err(|_| {
                VerifyElfError::new(
                    "E_NOT_ELF64",
                    format!("section `{name}` sh_offset overflows usize"),
                )
            })?;
            let size_usize = usize::try_from(sh_size).map_err(|_| {
                VerifyElfError::new(
                    "E_NOT_ELF64",
                    format!("section `{name}` sh_size overflows usize"),
                )
            })?;
            let end = off_usize.checked_add(size_usize).ok_or_else(|| {
                VerifyElfError::new("E_NOT_ELF64", format!("section `{name}` bounds overflow"))
            })?;
            bytes.get(off_usize..end).ok_or_else(|| {
                VerifyElfError::new(
                    "E_NOT_ELF64",
                    format!(
                        "section `{name}` exceeds file bounds ({end} > {})",
                        bytes.len()
                    ),
                )
            })?
        };

        sections.push(Elf64Section {
            name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            data,
        });
    }

    Ok(sections)
}

/// Extracts a named section from raw ELF64 bytes.
pub fn extract_elf64_section<'a>(
    bytes: &'a [u8],
    section_name: &str,
) -> Result<Elf64Section<'a>, VerifyElfError> {
    let sections = parse_elf64_sections(bytes)?;
    sections
        .into_iter()
        .find(|s| s.name == section_name)
        .ok_or_else(|| {
            let code = if section_name == ELF_NOTE_SECTION {
                "E_CERT_MISSING"
            } else if section_name == ELF_TEXT_SECTION {
                "E_TEXT_MISSING"
            } else {
                "E_SECTION_MISSING"
            };
            VerifyElfError::new(code, format!("ELF64 section `{section_name}` not found"))
        })
}

/// Parses an `Elf64_Nhdr` note payload from `.note.noble.cert` and returns the JSON receipt string.
fn parse_noble_cert_note(note_bytes: &[u8]) -> Result<String, VerifyElfError> {
    let mut pos = 0usize;
    let expected_owner = b"NOBLE\0";

    while pos < note_bytes.len() {
        let namesz = read_u32_le(note_bytes, pos).ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_TAMPERED",
                "truncated Elf64_Nhdr.n_namesz in .note.noble.cert",
            )
        })? as usize;
        let descsz = read_u32_le(note_bytes, pos + 4).ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_TAMPERED",
                "truncated Elf64_Nhdr.n_descsz in .note.noble.cert",
            )
        })? as usize;
        let n_type = read_u32_le(note_bytes, pos + 8).ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_TAMPERED",
                "truncated Elf64_Nhdr.n_type in .note.noble.cert",
            )
        })?;

        let name_start = pos
            .checked_add(12)
            .ok_or_else(|| VerifyElfError::new("E_CERT_TAMPERED", "note header offset overflow"))?;
        let name_end = name_start
            .checked_add(namesz)
            .ok_or_else(|| VerifyElfError::new("E_CERT_TAMPERED", "note name size overflow"))?;
        let name_bytes = note_bytes.get(name_start..name_end).ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_TAMPERED",
                "note owner exceeds .note.noble.cert bounds",
            )
        })?;

        let desc_start = name_start
            .checked_add(align_up_4(namesz).ok_or_else(|| {
                VerifyElfError::new("E_CERT_TAMPERED", "note name align overflow")
            })?)
            .ok_or_else(|| VerifyElfError::new("E_CERT_TAMPERED", "note desc offset overflow"))?;
        let desc_end = desc_start
            .checked_add(descsz)
            .ok_or_else(|| VerifyElfError::new("E_CERT_TAMPERED", "note desc size overflow"))?;
        let desc_bytes = note_bytes.get(desc_start..desc_end).ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_TAMPERED",
                "note descriptor exceeds .note.noble.cert bounds",
            )
        })?;

        let next_pos = desc_start
            .checked_add(align_up_4(descsz).ok_or_else(|| {
                VerifyElfError::new("E_CERT_TAMPERED", "note desc align overflow")
            })?)
            .ok_or_else(|| VerifyElfError::new("E_CERT_TAMPERED", "note advance overflow"))?;
        if next_pos <= pos {
            return Err(VerifyElfError::new(
                "E_CERT_TAMPERED",
                "non-advancing Elf64_Nhdr in .note.noble.cert",
            ));
        }

        if n_type == ELF_NOTE_TYPE_CERT && name_bytes == expected_owner {
            // Strip trailing NUL terminator(s) emitted by `.asciz`
            let mut end = desc_bytes.len();
            while end > 0 && desc_bytes[end - 1] == 0 {
                end -= 1;
            }
            let raw_json = std::str::from_utf8(&desc_bytes[..end]).map_err(|e| {
                VerifyElfError::new(
                    "E_CERT_TAMPERED",
                    format!(".note.noble.cert descriptor is not valid UTF-8: {e}"),
                )
            })?;
            return Ok(raw_json.to_string());
        }

        pos = next_pos;
    }

    Err(VerifyElfError::new(
        "E_CERT_TAMPERED",
        format!(
            "no valid ELF note with owner \"{ELF_NOTE_OWNER}\\0\" and type 0x{ELF_NOTE_TYPE_CERT:08x} found in {ELF_NOTE_SECTION}"
        ),
    ))
}

/// Fail-closed tamper-evident integrity receipt verifier for ELF64 binaries containing
/// `.note.noble.cert`.
///
/// NOTE ON TRUST MODEL: Without external pinning (`--expected-cert` or `--expected-exec-hash`),
/// `.note.noble.cert` proves self-consistent tamper-evidence over all execution-relevant ELF
/// sections. Supply `VerifyElfExpectations` from a trusted build receipt / lockfile to defeat
/// full binary + receipt replacement.
pub fn verify_elf_bytes_with_expectations(
    bytes: &[u8],
    path_label: Option<&str>,
    expectations: &VerifyElfExpectations,
) -> Result<VerifyElfReport, VerifyElfError> {
    let sections = parse_elf64_sections(bytes)?;

    let text_sec = sections
        .iter()
        .find(|s| s.name == ELF_TEXT_SECTION && s.sh_type != SHT_NOBITS)
        .ok_or_else(|| VerifyElfError::new("E_TEXT_MISSING", "ELF64 `.text` section not found"))?;
    if text_sec.data.is_empty() {
        return Err(VerifyElfError::new(
            "E_TEXT_MISSING",
            "ELF64 `.text` section is empty",
        ));
    }

    let note_sec = sections
        .iter()
        .find(|s| s.name == ELF_NOTE_SECTION)
        .ok_or_else(|| {
            VerifyElfError::new(
                "E_CERT_MISSING",
                format!("ELF64 `{ELF_NOTE_SECTION}` section not found"),
            )
        })?;
    if note_sec.sh_type != SHT_NOTE {
        return Err(VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!(
                "`{ELF_NOTE_SECTION}` has sh_type {} (expected SHT_NOTE={SHT_NOTE})",
                note_sec.sh_type
            ),
        ));
    }

    let cert_json = parse_noble_cert_note(note_sec.data)?;
    let cert: NobleFfiCert = serde_json::from_str(&cert_json).map_err(|e| {
        VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!("invalid NobleFfiCert JSON in `{ELF_NOTE_SECTION}`: {e}"),
        )
    })?;

    if cert.schema != ELF_CERT_SCHEMA {
        return Err(VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!(
                "unexpected integrity receipt schema `{}` (expected `{ELF_CERT_SCHEMA}`)",
                cert.schema
            ),
        ));
    }
    if cert.receipt_kind != ELF_RECEIPT_KIND {
        return Err(VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!(
                "unexpected receipt_kind `{}` (expected `{ELF_RECEIPT_KIND}`)",
                cert.receipt_kind
            ),
        ));
    }

    // 1. Verify integrity receipt self-consistency (`cert_blake3` over canonical payload without `cert_blake3`).
    // Checking this BEFORE section digests guarantees any 1-byte tamper inside `.note.noble.cert` reports `E_CERT_TAMPERED`.
    let recomputed_cert_blake3 = cert.compute_cert_blake3().map_err(|e| {
        VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!("failed recomputing canonical cert_blake3: {e}"),
        )
    })?;
    if recomputed_cert_blake3 != cert.cert_blake3 {
        return Err(VerifyElfError::new(
            "E_CERT_TAMPERED",
            format!(
                "integrity receipt BLAKE3 mismatch: embedded={}, recomputed={}",
                cert.cert_blake3, recomputed_cert_blake3
            ),
        )
        .with_details(VerifyElfErrorDetails {
            expected_cert_blake3: Some(cert.cert_blake3),
            actual_cert_blake3: Some(recomputed_cert_blake3),
            ..Default::default()
        }));
    }

    // 2. Recompute `.text` BLAKE3 digest & exact byte size and check against receipt commitment.
    let actual_text_size = text_sec.data.len() as u64;
    let actual_text_blake3 = hash_elf_text_bytes(text_sec.data);
    if actual_text_size != cert.text_size_bytes || actual_text_blake3 != cert.text_blake3 {
        return Err(VerifyElfError::new(
            "E_TEXT_TAMPERED",
            format!(
                "ELF `.text` section tampered: expected ({} bytes, {}), actual ({} bytes, {})",
                cert.text_size_bytes, cert.text_blake3, actual_text_size, actual_text_blake3
            ),
        )
        .with_details(VerifyElfErrorDetails {
            expected_text_blake3: Some(cert.text_blake3),
            actual_text_blake3: Some(actual_text_blake3),
            expected_text_size_bytes: Some(cert.text_size_bytes),
            actual_text_size_bytes: Some(actual_text_size),
            ..Default::default()
        }));
    }

    // 3. Recompute digests over ALL execution-relevant ELF64 sections (`.text`, `.rodata`, `.plt`,
    //    `.rela.dyn`, `.rela.plt`, `.init`, `.fini`, `.got`, `.data.rel.ro`, `.eh_frame`, etc.)
    //    and fail closed on any section modification, insertion, or removal.
    let (actual_exec_sections, actual_exec_sections_blake3) =
        collect_exec_sections_from_parsed(&sections)?;
    let mut mismatched_sections = Vec::new();
    for (name, exp_digest) in &cert.exec_sections {
        match actual_exec_sections.get(name) {
            Some(act_digest) if act_digest == exp_digest => {}
            _ => mismatched_sections.push(name.clone()),
        }
    }
    for name in actual_exec_sections.keys() {
        if !cert.exec_sections.contains_key(name) {
            mismatched_sections.push(name.clone());
        }
    }
    mismatched_sections.sort();
    mismatched_sections.dedup();
    if !mismatched_sections.is_empty()
        || actual_exec_sections_blake3 != cert.exec_sections_blake3
        || !cert.exec_sections.contains_key(ELF_TEXT_SECTION)
    {
        return Err(VerifyElfError::new(
            "E_EXEC_SECTION_TAMPERED",
            format!(
                "execution-relevant ELF sections tampered ({:?}): expected {}, actual {}",
                mismatched_sections, cert.exec_sections_blake3, actual_exec_sections_blake3
            ),
        )
        .with_details(VerifyElfErrorDetails {
            expected_exec_sections_blake3: Some(cert.exec_sections_blake3),
            actual_exec_sections_blake3: Some(actual_exec_sections_blake3),
            mismatched_sections: Some(mismatched_sections),
            ..Default::default()
        }));
    }

    // 4. Verify formal proof obligations & accurate per-function Alive2 scope in receipt.
    if !cert.affine_proven_disjoint {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            "integrity receipt reports affine_proven_disjoint == false",
        ));
    }
    if !cert.llvm_audit_passed {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            "integrity receipt reports llvm_audit_passed == false",
        ));
    }
    if cert.alpha_blake3.is_empty() || cert.lean_theorem.is_empty() {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            "integrity receipt missing required alpha_blake3 or lean_theorem metadata",
        ));
    }
    if cert.functions.is_empty() {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            "integrity receipt declares zero exported functions",
        ));
    }
    if cert.alive2_per_function.len() != cert.functions.len() {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            format!(
                "alive2_per_function count ({}) does not match exported functions count ({})",
                cert.alive2_per_function.len(),
                cert.functions.len()
            ),
        ));
    }
    let mut sound_count = 0usize;
    let mut skipped_loop_count = 0usize;
    let mut skipped_noalias_count = 0usize;
    for fn_name in &cert.functions {
        match cert.alive2_per_function.get(fn_name).map(String::as_str) {
            Some("sound") => sound_count += 1,
            Some("skipped_loop") => skipped_loop_count += 1,
            Some("skipped_noalias_attr") => skipped_noalias_count += 1,
            Some(other) => {
                return Err(VerifyElfError::new(
                    "E_PROOF_FAILED",
                    format!(
                        "function `{fn_name}` has unsupported alive2 status `{other}` (expected `sound`, `skipped_loop`, or `skipped_noalias_attr`)"
                    ),
                ));
            }
            None => {
                return Err(VerifyElfError::new(
                    "E_PROOF_FAILED",
                    format!("function `{fn_name}` missing from alive2_per_function"),
                ));
            }
        }
    }
    let (expected_scope, expected_outcome) = if sound_count == cert.functions.len() {
        ("complete", "sound")
    } else if sound_count > 0 && (skipped_loop_count + skipped_noalias_count) > 0 {
        ("partial", "partial_sound")
    } else if skipped_loop_count == cert.functions.len() {
        ("none", "skipped_loops_only")
    } else {
        ("none", "skipped_unverified")
    };
    if cert.alive2_scope != expected_scope || cert.alive2_outcome != expected_outcome {
        return Err(VerifyElfError::new(
            "E_PROOF_FAILED",
            format!(
                "inconsistent Alive2 scope/outcome: receipt claims ({}, {}), per-function map implies ({}, {})",
                cert.alive2_scope, cert.alive2_outcome, expected_scope, expected_outcome
            ),
        ));
    }

    // 5. External trusted commitment pinning (defeats full binary + receipt replacement).
    let external_commitment_checked = expectations.expected_cert_blake3.is_some()
        || expectations.expected_exec_sections_blake3.is_some();
    if let Some(exp_cert) = &expectations.expected_cert_blake3 {
        if recomputed_cert_blake3 != *exp_cert {
            return Err(VerifyElfError::new(
                "E_UNEXPECTED_COMMITMENT",
                format!(
                    "integrity receipt cert_blake3 does not match trusted --expected-cert: expected {exp_cert}, actual {recomputed_cert_blake3}"
                ),
            )
            .with_details(VerifyElfErrorDetails {
                expected_cert_blake3: Some(exp_cert.clone()),
                actual_cert_blake3: Some(recomputed_cert_blake3),
                ..Default::default()
            }));
        }
    }
    if let Some(exp_exec) = &expectations.expected_exec_sections_blake3 {
        if actual_exec_sections_blake3 != *exp_exec {
            return Err(VerifyElfError::new(
                "E_UNEXPECTED_COMMITMENT",
                format!(
                    "ELF exec_sections_blake3 does not match trusted --expected-exec-hash: expected {exp_exec}, actual {actual_exec_sections_blake3}"
                ),
            )
            .with_details(VerifyElfErrorDetails {
                expected_exec_sections_blake3: Some(exp_exec.clone()),
                actual_exec_sections_blake3: Some(actual_exec_sections_blake3),
                ..Default::default()
            }));
        }
    }

    let trust_model = if external_commitment_checked {
        "externally_pinned_tamper_evident_integrity_receipt".to_string()
    } else {
        "self_consistent_tamper_evident_integrity_receipt_unpinned".to_string()
    };

    Ok(VerifyElfReport {
        status: "ok".to_string(),
        verified: true,
        code: "OK".to_string(),
        receipt_kind: cert.receipt_kind.clone(),
        trust_model,
        external_commitment_checked,
        path: path_label.map(ToString::to_string),
        elf_bytes: bytes.len(),
        text_section_offset: text_sec.sh_offset,
        text_size_bytes: actual_text_size,
        text_blake3: actual_text_blake3,
        exec_sections: actual_exec_sections,
        exec_sections_blake3: actual_exec_sections_blake3,
        note_section_offset: note_sec.sh_offset,
        note_size_bytes: note_sec.sh_size,
        note_owner: ELF_NOTE_OWNER.to_string(),
        note_type_hex: format!("0x{ELF_NOTE_TYPE_CERT:08x}"),
        cert_blake3: recomputed_cert_blake3,
        alive2_scope: cert.alive2_scope.clone(),
        alive2_per_function: cert.alive2_per_function.clone(),
        certificate: cert,
    })
}

/// Fail-closed tamper-evident integrity receipt verifier (self-consistency only, no external pin).
pub fn verify_elf_bytes(
    bytes: &[u8],
    path_label: Option<&str>,
) -> Result<VerifyElfReport, VerifyElfError> {
    verify_elf_bytes_with_expectations(bytes, path_label, &VerifyElfExpectations::default())
}

/// Reads an ELF64 file from disk and runs fail-closed integrity receipt verification with optional
/// external trusted commitments (`--expected-cert`, `--expected-exec-hash`).
pub fn verify_elf_file_with_expectations(
    path: &Path,
    expectations: &VerifyElfExpectations,
) -> Result<VerifyElfReport, VerifyElfError> {
    let path_str = path.display().to_string();
    let bytes = std::fs::read(path)
        .map_err(|e| VerifyElfError::new("E_IO", format!("failed reading `{path_str}`: {e}")))?;
    verify_elf_bytes_with_expectations(&bytes, Some(&path_str), expectations)
}

/// Reads an ELF64 file from disk and runs fail-closed integrity receipt verification.
pub fn verify_elf_file(path: &Path) -> Result<VerifyElfReport, VerifyElfError> {
    verify_elf_file_with_expectations(path, &VerifyElfExpectations::default())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_synthetic_elf64(
        text_bytes: &[u8],
        rodata_bytes: Option<&[u8]>,
        note_payload: Option<&[u8]>,
    ) -> Vec<u8> {
        let mut shstrtab = Vec::new();
        shstrtab.push(0);
        let shstr_text_off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let shstr_rodata_off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".rodata\0");
        let shstr_note_off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".note.noble.cert\0");
        let shstr_shstrtab_off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");

        let mut buf = vec![0u8; ELF64_EHDR_SIZE];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = 1; // EV_CURRENT

        let text_off = buf.len() as u64;
        buf.extend_from_slice(text_bytes);
        while !buf.len().is_multiple_of(4) {
            buf.push(0);
        }

        let rodata_off = buf.len() as u64;
        let rodata_size = if let Some(r) = rodata_bytes {
            buf.extend_from_slice(r);
            while !buf.len().is_multiple_of(4) {
                buf.push(0);
            }
            r.len() as u64
        } else {
            0
        };

        let note_off = buf.len() as u64;
        let note_size = if let Some(n) = note_payload {
            buf.extend_from_slice(n);
            while !buf.len().is_multiple_of(4) {
                buf.push(0);
            }
            n.len() as u64
        } else {
            0
        };

        let shstr_off = buf.len() as u64;
        buf.extend_from_slice(&shstrtab);
        while !buf.len().is_multiple_of(8) {
            buf.push(0);
        }

        let shoff = buf.len() as u64;
        let mut shdrs: Vec<[u8; 64]> = Vec::new();
        // 0: SHT_NULL
        shdrs.push([0u8; 64]);

        let make_shdr = |name: u32, ty: u32, off: u64, size: u64| -> [u8; 64] {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[24..32].copy_from_slice(&off.to_le_bytes());
            h[32..40].copy_from_slice(&size.to_le_bytes());
            h
        };

        // 1: .text (SHT_PROGBITS = 1)
        shdrs.push(make_shdr(
            shstr_text_off,
            1,
            text_off,
            text_bytes.len() as u64,
        ));
        // optional: .rodata (SHT_PROGBITS = 1)
        if rodata_bytes.is_some() {
            shdrs.push(make_shdr(shstr_rodata_off, 1, rodata_off, rodata_size));
        }
        // optional: .note.noble.cert
        if note_payload.is_some() {
            shdrs.push(make_shdr(shstr_note_off, SHT_NOTE, note_off, note_size));
        }
        // last: .shstrtab (SHT_STRTAB = 3)
        let shstrndx = shdrs.len() as u16;
        shdrs.push(make_shdr(
            shstr_shstrtab_off,
            3,
            shstr_off,
            shstrtab.len() as u64,
        ));

        let shnum = shdrs.len() as u16;
        for h in &shdrs {
            buf.extend_from_slice(h);
        }

        buf[40..48].copy_from_slice(&shoff.to_le_bytes());
        buf[58..60].copy_from_slice(&(64u16).to_le_bytes());
        buf[60..62].copy_from_slice(&shnum.to_le_bytes());
        buf[62..64].copy_from_slice(&shstrndx.to_le_bytes());
        buf
    }

    fn build_note_bytes(owner: &[u8], n_type: u32, desc: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(owner.len() as u32).to_le_bytes());
        out.extend_from_slice(&(desc.len() as u32).to_le_bytes());
        out.extend_from_slice(&n_type.to_le_bytes());
        out.extend_from_slice(owner);
        while !out.len().is_multiple_of(4) {
            out.push(0);
        }
        out.extend_from_slice(desc);
        while !out.len().is_multiple_of(4) {
            out.push(0);
        }
        out
    }

    fn sample_cert_for_sections(text: &[u8], rodata: Option<&[u8]>) -> NobleFfiCert {
        let mut exec_sections = BTreeMap::new();
        exec_sections.insert(
            ".text".to_string(),
            SectionDigest {
                size: text.len() as u64,
                blake3: hash_elf_section_bytes(".text", text),
            },
        );
        if let Some(r) = rodata {
            exec_sections.insert(
                ".rodata".to_string(),
                SectionDigest {
                    size: r.len() as u64,
                    blake3: hash_elf_section_bytes(".rodata", r),
                },
            );
        }
        let exec_sections_blake3 = hash_exec_sections_map(&exec_sections).unwrap();
        let mut alive2_per_function = BTreeMap::new();
        alive2_per_function.insert("f".to_string(), "sound".to_string());
        let mut cert = NobleFfiCert {
            schema: ELF_CERT_SCHEMA.to_string(),
            receipt_kind: ELF_RECEIPT_KIND.to_string(),
            lib_name: "synthetic_lib".to_string(),
            functions: vec!["f".to_string()],
            text_blake3: hash_elf_text_bytes(text),
            text_size_bytes: text.len() as u64,
            exec_sections,
            exec_sections_blake3,
            alpha_blake3: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
                .to_string(),
            affine_proven_disjoint: true,
            llvm_audit_passed: true,
            alive2_scope: "complete".to_string(),
            alive2_outcome: "sound".to_string(),
            alive2_per_function,
            alive2_verified_functions: vec!["f".to_string()],
            alive2_skipped_loop_functions: vec![],
            lean_theorem: LEAN_NOALIAS_THEOREM.to_string(),
            cert_blake3: String::new(),
        };
        cert.cert_blake3 = cert.compute_cert_blake3().unwrap();
        cert
    }

    #[test]
    fn verifies_valid_elf_and_catches_all_tamper_modes() {
        let text = [0x48u8, 0x89, 0xf8, 0xc3]; // mov rax, rdi; ret
        let rodata = b"NOBLE_RODATA_CONST_42\0\0\0";
        let cert = sample_cert_for_sections(&text, Some(rodata));
        let mut desc = serde_json::to_string(&cert).unwrap().into_bytes();
        desc.push(0);
        let note = build_note_bytes(b"NOBLE\0", ELF_NOTE_TYPE_CERT, &desc);
        let valid_elf = build_synthetic_elf64(&text, Some(rodata), Some(&note));

        // 1. Positive PASS (unpinned + externally pinned)
        let rep = verify_elf_bytes(&valid_elf, Some("valid.so")).unwrap();
        assert!(rep.verified);
        assert_eq!(rep.code, "OK");
        assert_eq!(rep.receipt_kind, ELF_RECEIPT_KIND);
        assert!(!rep.external_commitment_checked);
        assert_eq!(rep.text_size_bytes, text.len() as u64);
        assert_eq!(rep.text_blake3, cert.text_blake3);
        assert_eq!(rep.exec_sections_blake3, cert.exec_sections_blake3);
        assert_eq!(rep.cert_blake3, cert.cert_blake3);

        let pinned_rep = verify_elf_bytes_with_expectations(
            &valid_elf,
            Some("valid.so"),
            &VerifyElfExpectations {
                expected_cert_blake3: Some(cert.cert_blake3.clone()),
                expected_exec_sections_blake3: Some(cert.exec_sections_blake3.clone()),
            },
        )
        .unwrap();
        assert!(pinned_rep.external_commitment_checked);

        // 2. 1-byte `.text` tamper -> E_TEXT_TAMPERED
        let mut text_tampered = valid_elf.clone();
        text_tampered[rep.text_section_offset as usize] ^= 0x01;
        let err = verify_elf_bytes(&text_tampered, None).unwrap_err();
        assert_eq!(err.code, "E_TEXT_TAMPERED");

        // 2b. 1-byte `.rodata` tamper -> E_EXEC_SECTION_TAMPERED
        let mut rodata_tampered = valid_elf.clone();
        let ro_sec = extract_elf64_section(&valid_elf, ".rodata").unwrap();
        rodata_tampered[ro_sec.sh_offset as usize] ^= 0x01;
        let err = verify_elf_bytes(&rodata_tampered, None).unwrap_err();
        assert_eq!(err.code, "E_EXEC_SECTION_TAMPERED");
        assert_eq!(
            err.details.unwrap().mismatched_sections,
            Some(vec![".rodata".to_string()])
        );

        // 3. 1-byte `.note.noble.cert` tamper inside JSON value -> E_CERT_TAMPERED
        let mut note_val_tampered = valid_elf.clone();
        let needle = b"synthetic_lib";
        let idx = note_val_tampered
            .windows(needle.len())
            .position(|w| w == needle)
            .unwrap();
        note_val_tampered[idx] = b'S';
        let err = verify_elf_bytes(&note_val_tampered, None).unwrap_err();
        assert_eq!(err.code, "E_CERT_TAMPERED");

        // 4. 1-byte `.note.noble.cert` tamper corrupting JSON syntax -> E_CERT_TAMPERED
        let mut note_json_tampered = valid_elf.clone();
        let note_off = rep.note_section_offset as usize;
        note_json_tampered[note_off + 20] = b'!';
        let err = verify_elf_bytes(&note_json_tampered, None).unwrap_err();
        assert_eq!(err.code, "E_CERT_TAMPERED");

        // 5. Missing `.note.noble.cert` -> E_CERT_MISSING
        let missing_cert = build_synthetic_elf64(&text, Some(rodata), None);
        let err = verify_elf_bytes(&missing_cert, None).unwrap_err();
        assert_eq!(err.code, "E_CERT_MISSING");

        // 6. Forged cert with valid hashes but failed proof -> E_PROOF_FAILED
        let mut forged = cert.clone();
        forged.affine_proven_disjoint = false;
        forged.cert_blake3 = forged.compute_cert_blake3().unwrap();
        let mut forged_desc = serde_json::to_string(&forged).unwrap().into_bytes();
        forged_desc.push(0);
        let forged_note = build_note_bytes(b"NOBLE\0", ELF_NOTE_TYPE_CERT, &forged_desc);
        let forged_elf = build_synthetic_elf64(&text, Some(rodata), Some(&forged_note));
        let err = verify_elf_bytes(&forged_elf, None).unwrap_err();
        assert_eq!(err.code, "E_PROOF_FAILED");

        // 6b. Forged partial-module cert claiming alive2_outcome = "sound" -> E_PROOF_FAILED
        let mut forged_scope = cert.clone();
        forged_scope.functions = vec!["f".to_string(), "g_loop".to_string()];
        forged_scope
            .alive2_per_function
            .insert("g_loop".to_string(), "skipped_loop".to_string());
        forged_scope.alive2_scope = "complete".to_string();
        forged_scope.alive2_outcome = "sound".to_string();
        forged_scope.cert_blake3 = forged_scope.compute_cert_blake3().unwrap();
        let mut forged_scope_desc = serde_json::to_string(&forged_scope).unwrap().into_bytes();
        forged_scope_desc.push(0);
        let forged_scope_note =
            build_note_bytes(b"NOBLE\0", ELF_NOTE_TYPE_CERT, &forged_scope_desc);
        let forged_scope_elf = build_synthetic_elf64(&text, Some(rodata), Some(&forged_scope_note));
        let err = verify_elf_bytes(&forged_scope_elf, None).unwrap_err();
        assert_eq!(err.code, "E_PROOF_FAILED");

        // 6c. Adversarial full binary + receipt replacement defeated by --expected-cert / --expected-exec-hash
        let evil_text = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
        let evil_cert = sample_cert_for_sections(&evil_text, Some(rodata));
        let mut evil_desc = serde_json::to_string(&evil_cert).unwrap().into_bytes();
        evil_desc.push(0);
        let evil_note = build_note_bytes(b"NOBLE\0", ELF_NOTE_TYPE_CERT, &evil_desc);
        let evil_elf = build_synthetic_elf64(&evil_text, Some(rodata), Some(&evil_note));
        // Unpinned passes self-consistency, but pinned MUST fail closed with E_UNEXPECTED_COMMITMENT!
        assert!(verify_elf_bytes(&evil_elf, None).is_ok());
        let err = verify_elf_bytes_with_expectations(
            &evil_elf,
            None,
            &VerifyElfExpectations {
                expected_cert_blake3: Some(cert.cert_blake3.clone()),
                expected_exec_sections_blake3: None,
            },
        )
        .unwrap_err();
        assert_eq!(err.code, "E_UNEXPECTED_COMMITMENT");
        let err = verify_elf_bytes_with_expectations(
            &evil_elf,
            None,
            &VerifyElfExpectations {
                expected_cert_blake3: None,
                expected_exec_sections_blake3: Some(cert.exec_sections_blake3.clone()),
            },
        )
        .unwrap_err();
        assert_eq!(err.code, "E_UNEXPECTED_COMMITMENT");

        // 7. Non-ELF input -> E_NOT_ELF64
        let err = verify_elf_bytes(b"not an elf", None).unwrap_err();
        assert_eq!(err.code, "E_NOT_ELF64");
    }
}
