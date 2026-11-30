//! GPU-HW-45B: End-to-End Proof-Carrying ELF + Consumer-Reconstructed Binary Translation Validator.
//!
//! Zero-trust PCC architecture (`#![forbid(unsafe_code)]`):
//! - Producer (`prove-elf-btv`): parses actual ELF64 `.symtab`/`.strtab`/`.text` bytes for `<fn_name>`,
//!   parses the `noble-ssa/0` specification, emits a consumer-reconstructible Lean 4.35 theorem
//!   asserting `X86_64Sem.execX86Bytes [...] a b c d = some (NobleSsaSem.evalProgram ... [a, b, c, d])`,
//!   runs pinned Lean 4.35.0 (`bv_decide` LRAT kernel check), enforces zero `sorryAx` and strict
//!   axiom allowlist, and optionally embeds a structured `.note.noble.proof` ELF64 `SHT_NOTE` section.
//! - Consumer (`verify-elf-pcc`): trusts NOTHING in `noble-gpu-lower`, LLVM `opt`/`llc`, `lld`,
//!   Alive2, or `.note.noble.proof` claims. Independently extracts the actual raw `.text` machine
//!   bytes for `<fn_name>` directly from the ELF, independently parses `--expected-ssa`, checks
//!   consistency against `.note.noble.proof`, independently reconstructs the exact target Lean
//!   theorem from `(actual_elf_text_bytes, expected_ssa)`, and runs the pinned Lean 4.35.0 kernel
//!   checker from scratch.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;

pub const PCC_NOTE_SECTION: &str = ".note.noble.proof";
pub const PCC_NOTE_OWNER: &str = "NOBLE";
pub const PCC_NOTE_TYPE_PROOF: u32 = 0x4e42_4c50; // "NBLP"
pub const PCC_PROOF_SCHEMA: &str = "noble-pcc-btv/v1";
pub const PCC_TEXT_DOMAIN: &str = "noble-pcc-text/v1";
pub const PCC_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";
pub const PCC_THEOREM_NAME: &str = "noble_btv_sound";
pub const DEFAULT_LEAN_BIN: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";
pub const DEFAULT_PROOF_DIR: &str = "verification/gpu-lower/proofs";

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_SHDR_MIN_SIZE: usize = 64;
const ELF64_SYM_MIN_SIZE: usize = 24;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;
const SHT_SYMTAB_SHNDX: u32 = 18;
const SHF_EXECINSTR: u64 = 0x4;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;
const SHN_XINDEX: u16 = 0xffff;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct PccElfError {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_ms: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub axioms: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_output: Option<String>,
}

impl PccElfError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            lean_ms: None,
            axioms: Vec::new(),
            lean_output: None,
        }
    }

    pub fn with_lean_details(
        mut self,
        lean_ms: u64,
        axioms: Vec<String>,
        lean_output: Option<String>,
    ) -> Self {
        self.lean_ms = Some(lean_ms);
        self.axioms = axioms;
        self.lean_output = lean_output;
        self
    }

    pub fn to_verify_json(
        &self,
        fn_name: &str,
        text_blake3: Option<&str>,
        ssa_blake3: Option<&str>,
    ) -> serde_json::Value {
        serde_json::json!({
            "status": "rejected",
            "verified": false,
            "error_code": self.code,
            "error": self.message,
            "fn_name": fn_name,
            "text_blake3": text_blake3,
            "ssa_blake3": ssa_blake3,
            "lean_ms": self.lean_ms.unwrap_or(0),
            "axioms": self.axioms,
            "lean_output": self.lean_output,
        })
    }
}

impl std::fmt::Display for PccElfError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Structured ELF `.note.noble.proof` JSON payload.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NoblePccProofNote {
    pub schema: String,
    pub fn_name: String,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_source: String,
    pub ssa_blake3: String,
    pub lean_proof_tactic: String,
    pub lean_version: String,
    pub verified_axioms: Vec<String>,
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
    pub lean_version: String,
    pub lean_ms: u64,
    pub lean_proof_tactic: String,
    pub axioms: Vec<String>,
    pub btv_proved: bool,
}

/// Receipt returned by `verify-elf-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct VerifyElfPccReceipt {
    pub status: String,
    pub verified: bool,
    pub error_code: Option<String>,
    pub error: Option<String>,
    pub fn_name: String,
    pub elf_path: String,
    pub text_section: String,
    pub text_file_offset: u64,
    pub text_size_bytes: usize,
    pub text_bytes_hex: String,
    pub text_blake3: String,
    pub ssa_blake3: String,
    pub lean_version: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub trust_model: String,
}

#[derive(Clone, Debug)]
pub struct ProveElfBtvArgs {
    pub elf_path: PathBuf,
    pub ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub out_elf_path: Option<PathBuf>,
}

#[derive(Clone, Debug)]
pub struct VerifyElfPccArgs {
    pub elf_path: PathBuf,
    pub expected_ssa_path: PathBuf,
    pub fn_name: String,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
}

/// Raw `.text` bytes extracted for a specific function symbol from an ELF64 file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedSymbolText {
    pub fn_name: String,
    pub section_name: String,
    pub section_index: usize,
    pub file_offset: u64,
    pub vaddr: u64,
    pub bytes: Vec<u8>,
    pub hex: String,
    pub blake3: String,
}

/// Structured failure from `verify-elf-pcc`, boxed to keep `Result` small.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyElfPccFailure {
    pub error: PccElfError,
    pub text_blake3: Option<String>,
    pub ssa_blake3: Option<String>,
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
    fn lean_ctor(self) -> &'static str {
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

// ============================================================================
// Pure Safe Rust ELF64 Parsing, Symbol Extraction & `.note.noble.proof` I/O
// ============================================================================

#[derive(Clone, Debug)]
struct Elf64ShdrFull<'a> {
    index: usize,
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

#[derive(Clone, Debug)]
struct Elf64Parsed<'a> {
    e_type: u16,
    e_machine: u16,
    e_shentsize: usize,
    e_shstrndx: usize,
    sections: Vec<Elf64ShdrFull<'a>>,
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

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

pub fn hash_pcc_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(PCC_TEXT_DOMAIN, text_bytes)
}

pub fn hash_pcc_ssa_source(ssa_source: &str) -> String {
    blake3_domain(PCC_SSA_DOMAIN, ssa_source.as_bytes())
}

fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "file too small for ELF64 header ({} < {ELF64_EHDR_SIZE} bytes)",
                bytes.len()
            ),
        ));
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "missing ELF magic bytes (\\x7fELF)",
        ));
    }
    if bytes[4] != ELFCLASS64 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]),
        ));
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "unsupported ELF endianness {} (expected ELFDATA2LSB=1)",
                bytes[5]
            ),
        ));
    }

    let e_type = read_u16_le(bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_type"))?;
    let e_machine = read_u16_le(bytes, 18)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_machine"))?;
    let shoff_u64 = read_u64_le(bytes, 40)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shoff"))?;
    let shentsize = read_u16_le(bytes, 58)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shentsize"))?
        as usize;
    let shnum_raw = read_u16_le(bytes, 60)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "failed reading e_shstrndx"))?;

    if shoff_u64 == 0 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "ELF64 has no section header table (e_shoff == 0)",
        ));
    }
    if shentsize < ELF64_SHDR_MIN_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("invalid e_shentsize {shentsize} (expected >= {ELF64_SHDR_MIN_SIZE})"),
        ));
    }
    let shoff = usize::try_from(shoff_u64)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_shoff overflows usize"))?;

    let shnum: usize = if shnum_raw == 0 {
        let sh0_size = read_u64_le(bytes, shoff.saturating_add(32)).ok_or_else(|| {
            PccElfError::new("E_PCC_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        usize::try_from(sh0_size)
            .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "extended shnum overflows usize"))?
    } else {
        usize::from(shnum_raw)
    };
    if shnum == 0 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "ELF64 section header table has zero entries",
        ));
    }

    let shstrndx: usize = if shstrndx_raw == SHN_XINDEX {
        let sh0_link = read_u32_le(bytes, shoff.saturating_add(40)).ok_or_else(|| {
            PccElfError::new("E_PCC_NOT_ELF64", "truncated ELF64 section header 0")
        })?;
        sh0_link as usize
    } else {
        usize::from(shstrndx_raw)
    };

    let table_bytes = shnum
        .checked_mul(shentsize)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table size overflow"))?;
    let table_end = shoff
        .checked_add(table_bytes)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "section table end overflow"))?;
    if table_end > bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "section header table exceeds file bounds ({table_end} > {})",
                bytes.len()
            ),
        ));
    }
    if shstrndx >= shnum {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("e_shstrndx ({shstrndx}) out of bounds for shnum ({shnum})"),
        ));
    }

    let shstr_hdr_off = shoff + shstrndx * shentsize;
    let shstr_file_off = read_u64_le(bytes, shstr_hdr_off + 24)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "invalid .shstrtab offset"))?;
    let shstr_size = read_u64_le(bytes, shstr_hdr_off + 32)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "invalid .shstrtab size"))?;
    let shstr_end = shstr_file_off
        .checked_add(shstr_size)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab bounds overflow"))?;
    let shstrtab = bytes
        .get(shstr_file_off..shstr_end)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", ".shstrtab exceeds file bounds"))?;

    let mut sections = Vec::with_capacity(shnum);
    for index in 0..shnum {
        let base = shoff + index * shentsize;
        let sh_name = read_u32_le(bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_name"))?;
        let sh_type = read_u32_le(bytes, base + 4)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_type"))?;
        let sh_flags = read_u64_le(bytes, base + 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_flags"))?;
        let sh_addr = read_u64_le(bytes, base + 16)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_addr"))?;
        let sh_offset = read_u64_le(bytes, base + 24)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_offset"))?;
        let sh_size = read_u64_le(bytes, base + 32)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_size"))?;
        let sh_link = read_u32_le(bytes, base + 40)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_link"))?;
        let sh_info = read_u32_le(bytes, base + 44)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_info"))?;
        let sh_addralign = read_u64_le(bytes, base + 48)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_addralign"))?;
        let sh_entsize = read_u64_le(bytes, base + 56)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated sh_entsize"))?;

        let name = read_cstr(shstrtab, sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            let off_usize = usize::try_from(sh_offset).map_err(|_| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("section `{name}` sh_offset overflows usize"),
                )
            })?;
            let size_usize = usize::try_from(sh_size).map_err(|_| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!("section `{name}` sh_size overflows usize"),
                )
            })?;
            let end = off_usize.checked_add(size_usize).ok_or_else(|| {
                PccElfError::new("E_PCC_NOT_ELF64", format!("section `{name}` bounds overflow"))
            })?;
            bytes.get(off_usize..end).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_NOT_ELF64",
                    format!(
                        "section `{name}` exceeds file bounds ({end} > {})",
                        bytes.len()
                    ),
                )
            })?
        };

        sections.push(Elf64ShdrFull {
            index,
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

    Ok(Elf64Parsed {
        e_type,
        e_machine,
        e_shentsize: shentsize,
        e_shstrndx: shstrndx,
        sections,
    })
}

/// Extracts the exact raw `.text` machine bytes for symbol `fn_name` directly from an ELF64
/// object/shared library/executable (`.symtab` + `.strtab` + `.text`).
/// Fails closed if the ELF is invalid, non-x86_64, missing symbol tables, missing `fn_name`,
/// or if the symbol is empty / outside executable `.text`.
pub fn extract_elf_symbol_text(
    elf_bytes: &[u8],
    fn_name: &str,
) -> Result<ExtractedSymbolText, PccElfError> {
    if fn_name.trim().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_FN",
            "symbol name must be non-empty",
        ));
    }
    let elf = parse_elf64_full(elf_bytes)?;
    if elf.e_machine != EM_X86_64 {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ARCH",
            format!(
                "unsupported ELF machine {} (expected EM_X86_64={EM_X86_64})",
                elf.e_machine
            ),
        ));
    }
    if !matches!(elf.e_type, ET_REL | ET_EXEC | ET_DYN) {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ELF_TYPE",
            format!(
                "unsupported ELF e_type {} (expected ET_REL/ET_EXEC/ET_DYN)",
                elf.e_type
            ),
        ));
    }

    // Prefer `.symtab` (SHT_SYMTAB); fall back to `.dynsym` (SHT_DYNSYM) if stripped.
    let symtab = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB)
        .or_else(|| elf.sections.iter().find(|s| s.sh_type == SHT_DYNSYM))
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SYMTAB_MISSING",
                "ELF64 has no .symtab or .dynsym symbol table",
            )
        })?;

    let strtab_idx = symtab.sh_link as usize;
    let strtab = elf.sections.get(strtab_idx).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_STRTAB_MISSING",
            format!("symbol table sh_link ({strtab_idx}) out of bounds"),
        )
    })?;
    if strtab.sh_type != SHT_STRTAB {
        return Err(PccElfError::new(
            "E_PCC_STRTAB_MISSING",
            format!(
                "linked string table section `{}` has sh_type {} (expected SHT_STRTAB={SHT_STRTAB})",
                strtab.name, strtab.sh_type
            ),
        ));
    }

    let shndx_table = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB_SHNDX && s.sh_link as usize == symtab.index);

    let entsize = if symtab.sh_entsize == 0 {
        ELF64_SYM_MIN_SIZE
    } else {
        usize::try_from(symtab.sh_entsize).map_err(|_| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "symtab sh_entsize overflows usize")
        })?
    };
    if entsize < ELF64_SYM_MIN_SIZE || symtab.data.len() % entsize != 0 {
        return Err(PccElfError::new(
            "E_PCC_SYMTAB_INVALID",
            format!(
                "invalid symbol table geometry (size={}, entsize={entsize})",
                symtab.data.len()
            ),
        ));
    }

    let sym_count = symtab.data.len() / entsize;
    let mut matched: Option<(usize, u64, u64)> = None;

    for sym_idx in 0..sym_count {
        let base = sym_idx * entsize;
        let st_name = read_u32_le(symtab.data, base).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_name")
        })? as usize;
        let st_shndx_raw = read_u16_le(symtab.data, base + 6).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_shndx")
        })?;
        let st_value = read_u64_le(symtab.data, base + 8).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_value")
        })?;
        let st_size = read_u64_le(symtab.data, base + 16).ok_or_else(|| {
            PccElfError::new("E_PCC_SYMTAB_INVALID", "truncated Elf64_Sym.st_size")
        })?;

        let Some(name) = read_cstr(strtab.data, st_name) else {
            continue;
        };
        if name != fn_name {
            continue;
        }
        if st_shndx_raw == SHN_UNDEF {
            continue;
        }
        let sec_idx = if st_shndx_raw == SHN_XINDEX {
            let ext = shndx_table
                .and_then(|t| read_u32_le(t.data, sym_idx * 4))
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SYMTAB_INVALID",
                        format!("symbol `{fn_name}` uses SHN_XINDEX without valid SHT_SYMTAB_SHNDX"),
                    )
                })?;
            ext as usize
        } else if st_shndx_raw >= SHN_LORESERVE {
            return Err(PccElfError::new(
                "E_PCC_SYMBOL_INVALID_SECTION",
                format!(
                    "symbol `{fn_name}` resides in reserved section index 0x{st_shndx_raw:04x}"
                ),
            ));
        } else {
            usize::from(st_shndx_raw)
        };

        if let Some(prev) = matched {
            if prev != (sec_idx, st_value, st_size) {
                return Err(PccElfError::new(
                    "E_PCC_SYMBOL_AMBIGUOUS",
                    format!("multiple conflicting definitions for symbol `{fn_name}`"),
                ));
            }
        } else {
            matched = Some((sec_idx, st_value, st_size));
        }
    }

    let (sec_idx, st_value, st_size) = matched.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_MISSING",
            format!("defined symbol `{fn_name}` not found in ELF symbol table"),
        )
    })?;

    if st_size == 0 {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_EMPTY",
            format!("symbol `{fn_name}` has st_size == 0 (empty machine code)"),
        ));
    }

    let sec = elf.sections.get(sec_idx).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_INVALID_SECTION",
            format!("symbol `{fn_name}` references out-of-bounds section {sec_idx}"),
        )
    })?;

    let is_text_name = sec.name == ".text" || sec.name.starts_with(".text.");
    if sec.sh_type == SHT_NOBITS || (sec.sh_flags & SHF_EXECINSTR) == 0 || !is_text_name {
        return Err(PccElfError::new(
            "E_PCC_SYMBOL_NOT_TEXT",
            format!(
                "symbol `{fn_name}` is in section `{}` (type={}, flags=0x{:x}), not executable `.text`",
                sec.name, sec.sh_type, sec.sh_flags
            ),
        ));
    }

    let rel_off_u64 = if elf.e_type == ET_REL {
        st_value
    } else {
        st_value.checked_sub(sec.sh_addr).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SYMBOL_OOB",
                format!(
                    "symbol `{fn_name}` vaddr 0x{st_value:x} < section `{}` sh_addr 0x{:x}",
                    sec.name, sec.sh_addr
                ),
            )
        })?
    };

    let rel_off = usize::try_from(rel_off_u64)
        .map_err(|_| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol offset overflows usize"))?;
    let size_usize = usize::try_from(st_size)
        .map_err(|_| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol size overflows usize"))?;
    let rel_end = rel_off
        .checked_add(size_usize)
        .ok_or_else(|| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol range overflows usize"))?;
    let slice = sec.data.get(rel_off..rel_end).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SYMBOL_OOB",
            format!(
                "symbol `{fn_name}` range [{rel_off}..{rel_end}) exceeds section `{}` len {}",
                sec.name,
                sec.data.len()
            ),
        )
    })?;

    let file_offset = sec
        .sh_offset
        .checked_add(rel_off_u64)
        .ok_or_else(|| PccElfError::new("E_PCC_SYMBOL_OOB", "symbol file_offset overflow"))?;
    let bytes = slice.to_vec();
    let hex = bytes_to_hex(&bytes);
    let blake3 = hash_pcc_text_bytes(&bytes);

    Ok(ExtractedSymbolText {
        fn_name: fn_name.to_string(),
        section_name: sec.name.to_string(),
        section_index: sec_idx,
        file_offset,
        vaddr: st_value,
        bytes,
        hex,
        blake3,
    })
}

/// Encodes a standard `Elf64_Nhdr` note entry (owner `"NOBLE\0"`, type `"NBLP"`, JSON + NUL).
pub fn encode_pcc_note_payload(note: &NoblePccProofNote) -> Result<Vec<u8>, PccElfError> {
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
    Ok(out)
}

/// Parses a `.note.noble.proof` ELF64 `SHT_NOTE` payload.
pub fn parse_pcc_note_payload(note_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
    let mut pos = 0usize;
    let expected_owner = b"NOBLE\0";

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

        if n_type == PCC_NOTE_TYPE_PROOF && name_bytes == expected_owner {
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
            let note: NoblePccProofNote = serde_json::from_str(raw_json).map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_NOTE",
                    format!("invalid NoblePccProofNote JSON in .note.noble.proof: {e}"),
                )
            })?;
            return Ok(note);
        }

        pos = next_pos;
    }

    Err(PccElfError::new(
        "E_PCC_INVALID_NOTE",
        format!(
            "no valid ELF note with owner \"{PCC_NOTE_OWNER}\\0\" and type 0x{PCC_NOTE_TYPE_PROOF:08x} found in {PCC_NOTE_SECTION}"
        ),
    ))
}

/// Reads `.note.noble.proof` from raw ELF64 bytes.
pub fn read_pcc_note_from_elf(elf_bytes: &[u8]) -> Result<NoblePccProofNote, PccElfError> {
    let elf = parse_elf64_full(elf_bytes)?;
    let note_sec = elf
        .sections
        .iter()
        .find(|s| s.name == PCC_NOTE_SECTION)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_NOTE_MISSING",
                format!("ELF64 `{PCC_NOTE_SECTION}` section not found"),
            )
        })?;
    if note_sec.sh_type != SHT_NOTE {
        return Err(PccElfError::new(
            "E_PCC_INVALID_NOTE",
            format!(
                "`{PCC_NOTE_SECTION}` has sh_type {} (expected SHT_NOTE={SHT_NOTE})",
                note_sec.sh_type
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
/// at the end of the ELF file while keeping ALL existing sections (`.text`, `.rodata`, `.symtab`,
/// `.strtab`, `PT_LOAD` segments, and every existing section index `0..shnum-1`) completely intact.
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
            SsaOperand::Var(name) => env.get(name).copied().map(PccSsaOperand::Var).ok_or_else(|| {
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

/// Parses a `noble-ssa/0` source string and selects the requested function `<fn_name>`.
pub fn parse_pcc_ssa_function(
    ssa_source: &str,
    expected_fn_name: &str,
) -> Result<PccSsaFunction, PccElfError> {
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

// ============================================================================
// Lean 4.35 Code Generation, Tactic Screening, Execution & Strict Axiom Audit
// ============================================================================

/// Default proof tactic emitted by `prove-elf-btv`.
///
/// Uses `X86_64Sem`'s `btv_reduce` (zero-axiom definitional reduction) followed directly by
/// Lean 4.35 `bv_decide` (CaDiCaL LRAT kernel-checked bit-vector proof, refuting semantic
/// mismatches with a concrete counterexample).
pub fn default_btv_proof_tactic() -> String {
    "btv_reduce\nall_goals bv_decide".to_string()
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

/// Renders raw `.text` machine bytes as a Lean `List UInt8` literal.
pub fn emit_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

/// Screens an untrusted tactic string (from `.note.noble.proof`) against top-level command
/// escapes, custom axioms, metaprogramming injections, and `#exit` suppression.
///
/// Note: `sorry` / `admit` and `True.intro` are intentionally left for Lean 4.35 itself to
/// reject via `#print axioms` (`sorryAx` -> `E_PCC_FORBIDDEN_AXIOM`) and kernel type checking
/// (`E_PCC_LEAN_FAILED`), demonstrating end-to-end kernel enforcement.
pub fn validate_untrusted_tactic(tactic: &str) -> Result<(), PccElfError> {
    if tactic.trim().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_HOSTILE_TACTIC",
            "empty Lean proof tactic in .note.noble.proof",
        ));
    }
    if tactic
        .bytes()
        .any(|b| b == 0 || (b < 0x20 && !matches!(b, b'\n' | b'\r' | b'\t')))
    {
        return Err(PccElfError::new(
            "E_PCC_HOSTILE_TACTIC",
            "Lean proof tactic contains forbidden control characters or NUL bytes",
        ));
    }

    // Reject any line containing `#` directives (`#exit`, `#eval`, `#print`, `#check`, etc.)
    // or Lean comment escapes that could smuggle top-level commands or comment out `#print axioms`.
    for line in tactic.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('#') {
            return Err(PccElfError::new(
                "E_PCC_HOSTILE_TACTIC",
                format!("forbidden Lean `#` command in tactic: `{trimmed}`"),
            ));
        }
    }
    if tactic.contains("#exit")
        || tactic.contains("/-")
        || tactic.contains("-/")
        || tactic.contains("Lean.ofReduceBool")
        || tactic.contains("Lean.trustCompiler")
        || tactic.contains("lcProof")
    {
        return Err(PccElfError::new(
            "E_PCC_HOSTILE_TACTIC",
            "forbidden Lean directive, block comment, or unsafe kernel escape in tactic",
        ));
    }

    const FORBIDDEN_KEYWORDS: &[&str] = &[
        "axiom",
        "opaque",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
        "namespace",
        "section",
        "end",
        "import",
        "open",
        "variable",
        "universe",
        "set_option",
        "attribute",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "elab_rules",
        "unsafe",
        "partial",
        "noncomputable",
        "extern",
        "implemented_by",
        "init_fn",
        "builtin_initialize",
        "initialize",
        "local",
        "scoped",
        "private",
        "protected",
    ];

    for token in tactic.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '#')) {
        if token.is_empty() {
            continue;
        }
        if token.starts_with('#') || FORBIDDEN_KEYWORDS.contains(&token) {
            return Err(PccElfError::new(
                "E_PCC_HOSTILE_TACTIC",
                format!("forbidden Lean keyword/command `{token}` in proof tactic"),
            ));
        }
    }

    Ok(())
}

/// Constructs the consumer-owned Lean 4.35 verification module from actual ELF `.text` bytes,
/// parsed `noble-ssa/0` function, and proof tactic.
pub fn render_btv_lean_module(
    text_bytes: &[u8],
    ssa_fn: &PccSsaFunction,
    tactic: &str,
) -> Result<String, PccElfError> {
    validate_untrusted_tactic(tactic)?;
    let byte_list = emit_lean_byte_list(text_bytes);
    let prog_term = emit_lean_ssa_program(ssa_fn);
    let indented_tactic: String = tactic
        .lines()
        .map(|line| format!("  {}", line.trim_end()))
        .collect::<Vec<_>>()
        .join("\n");

    Ok(format!(
        "import Std.Tactic.BVDecide\n\
         import NobleSsaSem\n\
         import X86_64Sem\n\n\
         theorem {PCC_THEOREM_NAME} (a b c d : BitVec 64) :\n\
           X86_64Sem.execX86Bytes {byte_list} a b c d = some (NobleSsaSem.evalProgram {prog_term} [a, b, c, d]) := by\n\
         {indented_tactic}\n\n\
         #print axioms {PCC_THEOREM_NAME}\n"
    ))
}

/// Checks whether a single Lean axiom name is strictly in the GPU-HW-45 allowlist.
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

/// Parses `#print axioms <theorem_name>` output from Lean stdout and strictly enforces
/// zero `sorryAx` and the exact axiom allowlist.
pub fn parse_and_validate_lean_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let no_axioms_line = format!("'{theorem_name}' does not depend on any axioms");
    let depends_prefix = format!("'{theorem_name}' depends on axioms: [");

    let mut parsed: Option<Vec<String>> = None;

    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if line == no_axioms_line {
            if parsed.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    format!("multiple `#print axioms {theorem_name}` lines detected"),
                ));
            }
            parsed = Some(Vec::new());
        } else if let Some(rest) = line.strip_prefix(&depends_prefix) {
            let inner = rest.strip_suffix(']').ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    format!("malformed `#print axioms` line: `{line}`"),
                )
            })?;
            if parsed.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_AXIOMS",
                    format!("multiple `#print axioms {theorem_name}` lines detected"),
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
            "E_PCC_MISSING_AXIOMS",
            format!("Lean output missing `#print axioms {theorem_name}` report"),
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

fn query_lean_version(lean_bin: &Path) -> Result<String, PccElfError> {
    let out = Command::new(lean_bin)
        .arg("--version")
        .output()
        .map_err(|e| {
            PccElfError::new(
                "E_PCC_LEAN_UNAVAILABLE",
                format!("failed executing `{}` --version: {e}", lean_bin.display()),
            )
        })?;
    if !out.status.success() {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!(
                "`{}` --version exited with status {:?}",
                lean_bin.display(),
                out.status.code()
            ),
        ));
    }
    let ver = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if ver.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            "empty output from `lean --version`",
        ));
    }
    Ok(ver)
}

fn build_lean_env_path(lean_bin: &Path) -> String {
    let existing = std::env::var("PATH").unwrap_or_default();
    if let Some(bin_dir) = lean_bin.parent() {
        let dir_str = bin_dir.display().to_string();
        if existing.is_empty() {
            dir_str
        } else {
            format!("{dir_str}:{existing}")
        }
    } else {
        existing
    }
}

/// Compiles `NobleSsaSem.lean` and `X86_64Sem.lean` into a content-addressed `.olean` cache
/// keyed by `blake3(lean_version || NobleSsaSem.lean || X86_64Sem.lean)` so the git workspace
/// stays spotless and stale `.olean`s can never be reused.
fn ensure_proof_dir_oleans(
    proof_dir: &Path,
    lean_bin: &Path,
    lean_version: &str,
) -> Result<PathBuf, PccElfError> {
    let ssa_lean_path = proof_dir.join("NobleSsaSem.lean");
    let x86_lean_path = proof_dir.join("X86_64Sem.lean");

    let ssa_src = fs::read_to_string(&ssa_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", ssa_lean_path.display()),
        )
    })?;
    let x86_src = fs::read_to_string(&x86_lean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", x86_lean_path.display()),
        )
    })?;

    let mut key_buf = Vec::new();
    key_buf.extend_from_slice(lean_version.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(ssa_src.as_bytes());
    key_buf.push(0);
    key_buf.extend_from_slice(x86_src.as_bytes());
    let key = blake3_domain("noble-pcc-olean-cache/v1", &key_buf);
    let cache_dir = std::env::temp_dir().join(format!("noble-pcc-lean-cache-{}", &key[..16]));

    let ssa_olean = cache_dir.join("NobleSsaSem.olean");
    let x86_olean = cache_dir.join("X86_64Sem.olean");
    if ssa_olean.exists() && x86_olean.exists() {
        return Ok(cache_dir);
    }

    fs::create_dir_all(&cache_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_CACHE_IO",
            format!("failed creating cache dir {}: {e}", cache_dir.display()),
        )
    })?;

    let env_path = build_lean_env_path(lean_bin);
    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);

    for (mod_name, src_path, dst_olean) in [
        ("NobleSsaSem", &ssa_lean_path, &ssa_olean),
        ("X86_64Sem", &x86_lean_path, &x86_olean),
    ] {
        if dst_olean.exists() {
            continue;
        }
        let tmp_olean = cache_dir.join(format!("{mod_name}.{pid}.{seq}.olean.tmp"));
        let out = Command::new(lean_bin)
            .arg("-R")
            .arg(proof_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(src_path)
            .env("PATH", &env_path)
            .env("LEAN_PATH", &cache_dir)
            .output()
            .map_err(|e| {
                PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed compiling {mod_name}.lean: {e}"),
                )
            })?;
        if !out.status.success() {
            let _ = fs::remove_file(&tmp_olean);
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_COMPILE",
                format!("failed compiling {mod_name}.lean with pinned Lean: {combined}"),
            ));
        }
        fs::rename(&tmp_olean, dst_olean).map_err(|e| {
            let _ = fs::remove_file(&tmp_olean);
            PccElfError::new(
                "E_PCC_CACHE_IO",
                format!("failed installing {}: {e}", dst_olean.display()),
            )
        })?;
    }

    Ok(cache_dir)
}

#[derive(Clone, Debug)]
struct LeanCheckResult {
    lean_version: String,
    lean_ms: u64,
    axioms: Vec<String>,
}

fn run_lean_btv_check(
    lean_source: &str,
    proof_dir: &Path,
    lean_bin: &Path,
) -> Result<LeanCheckResult, PccElfError> {
    let lean_version = query_lean_version(lean_bin)?;
    let olean_dir = ensure_proof_dir_oleans(proof_dir, lean_bin, &lean_version)?;

    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_lean = std::env::temp_dir().join(format!("noble_pcc_btv_{pid}_{seq}.lean"));
    fs::write(&tmp_lean, lean_source).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing temporary Lean verification module: {e}"),
        )
    })?;

    let env_path = build_lean_env_path(lean_bin);
    let start = Instant::now();
    let output_res = Command::new(lean_bin)
        .arg(&tmp_lean)
        .env("PATH", &env_path)
        .env("LEAN_PATH", &olean_dir)
        .output();
    let lean_ms = start.elapsed().as_millis() as u64;
    let _ = fs::remove_file(&tmp_lean);

    let out = output_res.map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed invoking `{}`: {e}", lean_bin.display()),
        )
    })?;

    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let combined = if stderr.is_empty() {
        stdout.clone()
    } else if stdout.is_empty() {
        stderr.clone()
    } else {
        format!("{stdout}\n{stderr}")
    };

    if !out.status.success() {
        return Err(PccElfError::new(
            "E_PCC_LEAN_FAILED",
            format!(
                "pinned Lean kernel rejected `{PCC_THEOREM_NAME}` (exit {:?})",
                out.status.code()
            ),
        )
        .with_lean_details(lean_ms, Vec::new(), Some(combined)));
    }

    let axioms = parse_and_validate_lean_axioms(&stdout, PCC_THEOREM_NAME).map_err(|err| {
        let found_axioms = err.axioms.clone();
        err.with_lean_details(lean_ms, found_axioms, Some(combined.clone()))
    })?;

    Ok(LeanCheckResult {
        lean_version,
        lean_ms,
        axioms,
    })
}

// ============================================================================
// Public Subcommand Entrypoints: `prove-elf-btv` & `verify-elf-pcc`
// ============================================================================

/// Producer: proves an ELF64 function's raw `.text` bytes equivalent to its `noble-ssa/0`
/// specification via pinned Lean 4.35.0, and optionally embeds `.note.noble.proof` into `--out-elf`.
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
    let tactic = default_btv_proof_tactic();
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn, &tactic)?;
    let check = run_lean_btv_check(&lean_module, &args.proof_dir, &args.lean_bin)?;

    let note = NoblePccProofNote {
        schema: PCC_PROOF_SCHEMA.to_string(),
        fn_name: args.fn_name.clone(),
        text_bytes_hex: extracted.hex.clone(),
        text_blake3: extracted.blake3.clone(),
        ssa_source,
        ssa_blake3: ssa_blake3.clone(),
        lean_proof_tactic: tactic.clone(),
        lean_version: check.lean_version.clone(),
        verified_axioms: check.axioms.clone(),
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
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        lean_proof_tactic: tactic,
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

/// Zero-trust Consumer: independently extracts actual raw `.text` bytes for `<fn_name>` from
/// `--elf`, independently parses `--expected-ssa`, checks `.note.noble.proof` consistency,
/// independently reconstructs the exact target Lean theorem from `(actual_elf_text_bytes, expected_ssa)`,
/// and runs the pinned Lean 4.35.0 kernel check from scratch.
pub fn run_verify_elf_pcc(
    args: &VerifyElfPccArgs,
) -> Result<VerifyElfPccReceipt, Box<VerifyElfPccFailure>> {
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

    let expected_ssa_blake3 = hash_pcc_ssa_source(&expected_ssa);

    // 1. Independently extract actual raw `.text` bytes for `<fn_name>` from ELF `.text`.
    let extracted = extract_elf_symbol_text(&elf_bytes, &args.fn_name)
        .map_err(|e| verify_fail(e, None, Some(expected_ssa_blake3.clone())))?;
    let actual_text_blake3 = extracted.blake3.clone();

    // 2. Read `.note.noble.proof` and fail closed on any missing/malformed/mismatched metadata.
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
                "E_PCC_INVALID_NOTE",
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

    // 4. Independently reconstruct the exact target Lean theorem from `(actual_elf_text_bytes, expected_ssa)`
    //    and run the pinned Lean 4.35.0 kernel check from scratch (ZERO trust in `.note.noble.proof` claims!).
    let lean_module = render_btv_lean_module(&extracted.bytes, &ssa_fn, &note.lean_proof_tactic)
        .map_err(|e| {
            verify_fail(
                e,
                Some(actual_text_blake3.clone()),
                Some(expected_ssa_blake3.clone()),
            )
        })?;
    let check = run_lean_btv_check(&lean_module, &args.proof_dir, &args.lean_bin).map_err(|e| {
        verify_fail(
            e,
            Some(actual_text_blake3.clone()),
            Some(expected_ssa_blake3.clone()),
        )
    })?;

    Ok(VerifyElfPccReceipt {
        status: "ok".to_string(),
        verified: true,
        error_code: None,
        error: None,
        fn_name: args.fn_name.clone(),
        elf_path: args.elf_path.display().to_string(),
        text_section: extracted.section_name,
        text_file_offset: extracted.file_offset,
        text_size_bytes: extracted.bytes.len(),
        text_bytes_hex: extracted.hex,
        text_blake3: actual_text_blake3,
        ssa_blake3: expected_ssa_blake3,
        lean_version: check.lean_version,
        lean_ms: check.lean_ms,
        axioms: check.axioms,
        trust_model: "consumer_reconstructed_lean_kernel_zero_compiler_trust".to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Synthesizes a minimal valid ELF64 x86_64 relocatable object (`.o`) containing
    /// `.text`, `.symtab`, `.strtab`, and `.shstrtab` for unit tests.
    fn build_synthetic_elf64_obj(fn_name: &str, text_bytes: &[u8]) -> Vec<u8> {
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

        // Two Elf64_Sym entries: index 0 (STN_UNDEF) and index 1 (`fn_name` in section 1 `.text`)
        let mut symtab = vec![0u8; 24];
        symtab.extend_from_slice(&sym_fn_name_off.to_le_bytes());
        symtab.push((1u8 << 4) | 2u8); // STB_GLOBAL | STT_FUNC
        symtab.push(0u8); // st_other
        symtab.extend_from_slice(&1u16.to_le_bytes()); // st_shndx = 1 (.text)
        symtab.extend_from_slice(&0u64.to_le_bytes()); // st_value = 0
        symtab.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes()); // st_size

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // e_version
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&5u16.to_le_bytes()); // e_shnum = 5
        elf[62..64].copy_from_slice(&4u16.to_le_bytes()); // e_shstrndx = 4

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
                sh_type: 1, // SHT_PROGBITS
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
                sh_link: 3, // .strtab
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

    #[test]
    fn elf_symbol_text_extraction_and_note_roundtrip() {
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

        // Embed `.note.noble.proof` and verify `.text` stays byte-identical
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n"
                .to_string(),
            ssa_blake3: hash_pcc_ssa_source(
                "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n",
            ),
            lean_proof_tactic: default_btv_proof_tactic(),
            lean_version: "Lean (version 4.35.0)".to_string(),
            verified_axioms: vec!["propext".to_string()],
            btv_proved: true,
        };
        let embedded = embed_pcc_note_in_elf(&elf, &note).unwrap();
        let extracted_after = extract_elf_symbol_text(&embedded, "sum_ab").unwrap();
        assert_eq!(extracted_after.bytes, code);
        assert_eq!(extracted_after.file_offset, extracted.file_offset);
        assert_eq!(read_pcc_note_from_elf(&embedded).unwrap(), note);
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
    }

    #[test]
    fn axiom_allowlist_and_hostile_tactic_enforcement() {
        // Allowed: standard + bv_decide LRAT native axiom
        let ok1 = "'noble_btv_sound' depends on axioms: [propext, Classical.choice, Quot.sound, noble_btv_sound._native.bv_decide.ax_1_5]\n";
        let axs = parse_and_validate_lean_axioms(ok1, PCC_THEOREM_NAME).unwrap();
        assert_eq!(axs.len(), 4);

        // Allowed: zero axioms (`rfl` / `simp`)
        let ok0 = "'noble_btv_sound' does not depend on any axioms\n";
        assert!(parse_and_validate_lean_axioms(ok0, PCC_THEOREM_NAME)
            .unwrap()
            .is_empty());

        // Rejected: sorryAx
        let bad_sorry =
            "'noble_btv_sound' depends on axioms: [propext, sorryAx, Classical.choice]\n";
        let err_sorry = parse_and_validate_lean_axioms(bad_sorry, PCC_THEOREM_NAME).unwrap_err();
        assert_eq!(err_sorry.code, "E_PCC_FORBIDDEN_AXIOM");
        assert!(err_sorry.axioms.contains(&"sorryAx".to_string()));

        // Rejected: custom evil axiom
        let bad_custom = "'noble_btv_sound' depends on axioms: [propext, evil]\n";
        let err_custom = parse_and_validate_lean_axioms(bad_custom, PCC_THEOREM_NAME).unwrap_err();
        assert_eq!(err_custom.code, "E_PCC_FORBIDDEN_AXIOM");

        // Rejected: Lean.ofReduceBool / trustCompiler
        let bad_rb = "'noble_btv_sound' depends on axioms: [Lean.ofReduceBool]\n";
        assert_eq!(
            parse_and_validate_lean_axioms(bad_rb, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_FORBIDDEN_AXIOM"
        );

        // Rejected: missing `#print axioms` output (e.g. `#exit`)
        let missing = "no axioms printed here\n";
        assert_eq!(
            parse_and_validate_lean_axioms(missing, PCC_THEOREM_NAME)
                .unwrap_err()
                .code,
            "E_PCC_MISSING_AXIOMS"
        );

        // Hostile tactic screening
        assert_eq!(
            validate_untrusted_tactic("axiom evil : False").unwrap_err().code,
            "E_PCC_HOSTILE_TACTIC"
        );
        assert_eq!(
            validate_untrusted_tactic("#exit").unwrap_err().code,
            "E_PCC_HOSTILE_TACTIC"
        );
        assert_eq!(
            validate_untrusted_tactic("rfl\n#exit").unwrap_err().code,
            "E_PCC_HOSTILE_TACTIC"
        );
        assert_eq!(
            validate_untrusted_tactic("unsafe def x := 0").unwrap_err().code,
            "E_PCC_HOSTILE_TACTIC"
        );
        assert!(validate_untrusted_tactic(&default_btv_proof_tactic()).is_ok());
        // `sorry` and `exact True.intro` pass syntactic screening so Lean kernel rejects them directly
        assert!(validate_untrusted_tactic("sorry").is_ok());
        assert!(validate_untrusted_tactic("exact True.intro").is_ok());
    }

    #[test]
    fn verify_elf_pcc_fail_closed_metadata_and_tamper_checks() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let ssa = "fn sum_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.add %a, %b\n  ret %o\n}\n";
        let other_ssa =
            "fn diff_ab(%a: i64, %b: i64) -> i64 {\n  %o = i64.sub %a, %b\n  ret %o\n}\n";

        let base_elf = build_synthetic_elf64_obj("sum_ab", &code);
        let extracted = extract_elf_symbol_text(&base_elf, "sum_ab").unwrap();

        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_unit_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let ssa_path = tmp.join("sum_ab.nssa");
        let other_ssa_path = tmp.join("diff_ab.nssa");
        fs::write(&ssa_path, ssa).unwrap();
        fs::write(&other_ssa_path, other_ssa).unwrap();

        // 1. Missing `.note.noble.proof` -> E_PCC_NOTE_MISSING
        let no_note_path = tmp.join("no_note.o");
        fs::write(&no_note_path, &base_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: no_note_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_NOTE_MISSING");

        // Build ELF with embedded note
        let note = NoblePccProofNote {
            schema: PCC_PROOF_SCHEMA.to_string(),
            fn_name: "sum_ab".to_string(),
            text_bytes_hex: extracted.hex.clone(),
            text_blake3: extracted.blake3.clone(),
            ssa_source: ssa.to_string(),
            ssa_blake3: hash_pcc_ssa_source(ssa),
            lean_proof_tactic: default_btv_proof_tactic(),
            lean_version: "Lean 4.35.0".to_string(),
            verified_axioms: vec!["propext".to_string()],
            btv_proved: true,
        };
        let proved_elf = embed_pcc_note_in_elf(&base_elf, &note).unwrap();

        // 2. 1-byte bitflip inside `.text` -> E_PCC_TEXT_MISMATCH
        let mut flipped_elf = proved_elf.clone();
        flipped_elf[extracted.file_offset as usize] ^= 0x01;
        let flipped_path = tmp.join("flipped.o");
        fs::write(&flipped_path, &flipped_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: flipped_path,
            expected_ssa_path: ssa_path.clone(),
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_TEXT_MISMATCH");

        // 3. Spec swap -> E_PCC_SPEC_MISMATCH
        let proved_path = tmp.join("proved.o");
        fs::write(&proved_path, &proved_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: proved_path,
            expected_ssa_path: other_ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_SPEC_MISMATCH");

        // 4. Hostile axiom tactic injection -> E_PCC_HOSTILE_TACTIC
        let mut evil_note = note.clone();
        evil_note.lean_proof_tactic = "axiom evil : False\nexact False.elim evil".to_string();
        let evil_elf = embed_pcc_note_in_elf(&base_elf, &evil_note).unwrap();
        let evil_path = tmp.join("evil.o");
        fs::write(&evil_path, &evil_elf).unwrap();
        let err = run_verify_elf_pcc(&VerifyElfPccArgs {
            elf_path: evil_path,
            expected_ssa_path: ssa_path,
            fn_name: "sum_ab".to_string(),
            proof_dir: PathBuf::from(DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
        })
        .unwrap_err();
        assert_eq!(err.error.code, "E_PCC_HOSTILE_TACTIC");

        let _ = fs::remove_dir_all(&tmp);
    }
}
