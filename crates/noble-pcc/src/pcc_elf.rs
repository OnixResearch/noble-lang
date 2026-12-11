//! Hardened Tier-A Proof-Carrying ELF64 + Zero-Trust Loader-View Consumer (`#![forbid(unsafe_code)]`).
//!
//! - **Loader-view ELF64 binding**: Enforces `EV_CURRENT`, forbids `PN_XNUM` on `ET_DYN`/`ET_EXEC`,
//!   closed PHDR allowlist (`PT_NULL`, `PT_LOAD`, `PT_DYNAMIC`, single non-exec `PT_GNU_STACK`),
//!   W^X + page/align congruence + ascending non-overlapping `PT_LOAD`s, `PT_DYNAMIC` mapped-byte
//!   & permission equality + metadata disjointness, closed `DT_*` allowlist, `.dynsym`/`.dynstr`/
//!   `DT_HASH`/`DT_GNU_HASH` equivalence, IFUNC/weak/non-exported rejection, budgeted linear scans
//!   for string/symbol/relocation tables, and writable-non-metadata relocation destination policy.
//! - **Toolchain & Sandbox Pinning**: BLAKE3-primary (with legacy SHA-256 compat) + `/nix/store/`
//!   or hygienic dir anchoring for Lean 4.35, `libleanshared.so`, `libInit_shared.so`,
//!   `leanexport`, `nanoda_bin`, `con-ron`, and `leanchecker-paranoid`, scrubbed child env,
//!   and exclusive `0o700` sandbox creation.

use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pcc_core::elf64_loader::{
    elf_gnu_hash as core_elf_gnu_hash, elf_sysv_hash as core_elf_sysv_hash,
    find_containing_pt_load as core_find_containing_pt_load,
    parse_elf64_header as core_parse_elf64_header, read_u16_le as core_read_u16_le,
    read_u32_le as core_read_u32_le, read_u64_le as core_read_u64_le,
    validate_pt_load_geometry as core_validate_pt_load_geometry, ElfCoreError, PtLoadEntry,
};

pub const DEFAULT_LEAN_BIN: &str = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";
pub const PINNED_LEAN_435_BINARY_PATH: &str = DEFAULT_LEAN_BIN;
pub const NOBLE_TOOLCHAIN_DIR_ENV: &str = "NOBLE_TOOLCHAIN_DIR";
/// Compiled-in Nix store fallback prefix for the pinned Lean 4.35.0 release toolchain closure.
pub const PINNED_LEAN_435_STORE_PREFIX: &str = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/";
/// Primary BLAKE3-256 pins for the Lean 4.35.0 verifier toolchain closure (enforced by default).
pub const PINNED_LEAN_435_BINARY_BLAKE3: &str = "5207829387ba5b34576b0f558535ba239d4c5df5dedf78362f563e4da15961cf";
pub const PINNED_LIBLEANSHARED_435_BLAKE3: &str = "2f28e96803da9aeab54aa07c680e713ffef2d035dff45a42a109487279913fcc";
pub const PINNED_LIBINIT_SHARED_435_BLAKE3: &str = "f8a0209f2bdd738f170e855cef837e4a78d39e427b82bdd885f53c48573df01e";
pub const PINNED_LEANEXPORT_435_BLAKE3: &str = "c5ba6c7e39749e762a15da058986e721774aa0606202a4ef889cad0c12650b70";
pub const PINNED_NANODA_435_BLAKE3: &str = "9b860d9e30bd76204c63772c5a779a6e35a9562b079da3561a960dcad4269983";
pub const PINNED_CON_RON_435_BLAKE3: &str = "0a43f56c7a3ab6094e8ae02ccaa5fb140946572a625bd1c304a69124b3f7ccd8";
pub const PINNED_LEANCHECKER_PARANOID_435_BLAKE3: &str = "92540a60e67f5aae979eb8b3dff18d79fd4d6dd5b7d199aaf5853d70c0469c7c";
/// Legacy SHA-256 compatibility pins for the Lean 4.35.0 verifier toolchain closure.
pub const PINNED_LEAN_435_BINARY_SHA256: &str = "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
pub const PINNED_LIBLEANSHARED_435_SHA256: &str = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
pub const PINNED_LIBINIT_SHARED_435_SHA256: &str = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
pub const PINNED_LEANEXPORT_435_SHA256: &str = "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
pub const PINNED_NANODA_435_SHA256: &str = "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
pub const PINNED_CON_RON_435_SHA256: &str = "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
pub const PINNED_LEANCHECKER_PARANOID_435_SHA256: &str = "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
pub const DEFAULT_PROOF_DIR: &str = "verification/gpu-lower/proofs";

/// Strict DoS bounds enforced fail-closed by both producer and zero-trust consumer.
pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
/// Maximum executable `.text` image size allowed for linked compositional PCC binaries (256 KiB).
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const DEFAULT_LEAN_TIMEOUT_MS: u64 = 30_000;

pub const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
pub const ELFCLASS64: u8 = 2;
pub const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
pub const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_MIN_SIZE: usize = 56;
pub const ELF64_SHDR_MIN_SIZE: usize = 64;
const ELF64_SYM_SIZE: usize = 24;
const ELF64_RELA_SIZE: usize = 24;
const ELF64_REL_SIZE: usize = 16;
const ELF64_DYN_SIZE: usize = 16;
const ELF_PAGE_SIZE: u64 = 4096;
const ELF_PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;

const PT_NULL: u32 = 0;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
const PT_TLS: u32 = 7;
const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PT_GNU_PROPERTY: u32 = 0x6474_e553;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;
const PF_R: u32 = 0x4;
const PN_XNUM: u16 = 0xffff;

const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
pub const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;
const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_RELR: u32 = 19;
const SHT_GNU_VERDEF: u32 = 0x6fff_fffd;
const SHT_GNU_VERNEED: u32 = 0x6fff_fffe;
const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHN_UNDEF: u16 = 0;
pub const SHN_LORESERVE: u16 = 0xff00;
pub const SHN_XINDEX: u16 = 0xffff;

#[cfg(test)]
const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
#[cfg(test)]
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;
#[cfg(test)]
const STV_INTERNAL: u8 = 1;
#[cfg(test)]
const STV_HIDDEN: u8 = 2;
const STV_PROTECTED: u8 = 3;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTGOT: i64 = 3;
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
const DT_BIND_NOW: i64 = 24;
const DT_INIT_ARRAY: i64 = 25;
const DT_FINI_ARRAY: i64 = 26;
const DT_INIT_ARRAYSZ: i64 = 27;
const DT_FINI_ARRAYSZ: i64 = 28;
const DT_FLAGS: i64 = 30;
const DT_PREINIT_ARRAY: i64 = 32;
const DT_PREINIT_ARRAYSZ: i64 = 33;
const DT_RELRSZ: i64 = 35;
const DT_RELR: i64 = 36;
const DT_RELRENT: i64 = 37;
const DT_GNU_HASH: i64 = 0x6fff_fef5;
const DT_DEPAUDIT: i64 = 0x6fff_fefb;
const DT_AUDIT: i64 = 0x6fff_fefc;
const DT_VERSYM: i64 = 0x6fff_fff0;
const DT_RELACOUNT: i64 = 0x6fff_fff9;
const DT_RELCOUNT: i64 = 0x6fff_fffa;
const DT_FLAGS_1: i64 = 0x6fff_fffb;
const DT_VERDEF: i64 = 0x6fff_fffc;
const DT_VERDEFNUM: i64 = 0x6fff_fffd;
const DT_VERNEED: i64 = 0x6fff_fffe;
const DT_VERNEEDNUM: i64 = 0x6fff_ffff;
const DT_AUXILIARY: i64 = 0x7fff_fffd;
const DT_FILTER: i64 = 0x7fff_ffff;
const DF_TEXTREL: u64 = 0x4;

// Standard non-resolver x86_64 relocation types permitted strictly outside the certified function.
const R_X86_64_NONE: u32 = 0;
const R_X86_64_64: u32 = 1;
const R_X86_64_PC32: u32 = 2;
const R_X86_64_GOT32: u32 = 3;
const R_X86_64_PLT32: u32 = 4;
/// Forbidden relocation with symbol-size-dependent write width (rejected fail-closed with
/// `E_PCC_ELF_UNSUPPORTED_RELOCATION`).
#[cfg(test)]
const R_X86_64_COPY: u32 = 5;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8;
const R_X86_64_GOTPCREL: u32 = 9;
const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11;
const R_X86_64_PC64: u32 = 24;
/// Indirect resolver-bearing relocation: executes arbitrary resolver code at load time -> FORBIDDEN!
const R_X86_64_IRELATIVE: u32 = 37;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

pub use noble_ssa_ast::pcc_types::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, validate_carrier_fn_name,
    validate_carrier_ssa_ident, PccElfError, MAX_PCC_SSA_BYTES, PCC_SSA_DOMAIN, PCC_TEXT_DOMAIN,
};

macro_rules! bail_elf {
    ($code:expr, $($arg:tt)+) => {
        return Err(PccElfError::new($code, format!($($arg)+)))
    };
}

macro_rules! ensure_elf {
    ($cond:expr, $code:expr, $($arg:tt)+) => {
        if !($cond) {
            return Err(PccElfError::new($code, format!($($arg)+)));
        }
    };
}

fn elf_err(code: &str, msg: impl Into<String>) -> PccElfError { PccElfError::new(code, msg) }

fn checked_word_off(base: usize, idx: usize, stride: usize, code: &str, msg: &str) -> Result<usize, PccElfError> {
    idx.checked_mul(stride)
        .and_then(|d| base.checked_add(d))
        .ok_or_else(|| elf_err(code, msg))
}

#[derive(Clone, Copy, Debug)]
struct RawElf64Sym {
    st_name: usize,
    st_info: u8,
    st_other: u8,
    st_shndx_raw: u16,
    st_value: u64,
    st_size: u64,
}

fn read_elf64_sym(data: &[u8], base: usize, ctx: &str) -> Result<RawElf64Sym, PccElfError> {
    let e = |f: &str| elf_err("E_PCC_SYMTAB_INVALID", format!("truncated Elf64_Sym.{f}{ctx}"));
    Ok(RawElf64Sym {
        st_name: read_u32_le(data, base).ok_or_else(|| e("st_name"))? as usize,
        st_info: *data.get(base.saturating_add(4)).ok_or_else(|| e("st_info"))?,
        st_other: *data.get(base.saturating_add(5)).ok_or_else(|| e("st_other"))?,
        st_shndx_raw: read_u16_le(data, base.saturating_add(6)).ok_or_else(|| e("st_shndx"))?,
        st_value: read_u64_le(data, base.saturating_add(8)).ok_or_else(|| e("st_value"))?,
        st_size: read_u64_le(data, base.saturating_add(16)).ok_or_else(|| e("st_size"))?,
    })
}

/// Cryptographic trust-root options enforced before spawning Lean or trusting cached `.olean`s.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanTrustOptions {
    /// Primary optional override for expected 64-hex BLAKE3 of `lean` (defaults to `PINNED_LEAN_435_BINARY_BLAKE3`).
    pub expected_lean_blake3: Option<String>,
    /// Primary optional override for expected 64-hex BLAKE3 of sibling `libleanshared.so`.
    pub expected_libleanshared_blake3: Option<String>,
    /// Legacy optional override for expected 64-hex SHA-256 of `lean`.
    pub expected_lean_sha256: Option<String>,
    /// Legacy optional override for expected 64-hex SHA-256 of sibling `libleanshared.so`.
    pub expected_libleanshared_sha256: Option<String>,
    /// Explicit opt-in to bypass default pinned Lean 4.35 binary/lib verification (default: `false`).
    pub allow_unpinned_lean: bool,
    /// Explicit opt-in to bypass compiled-in semantics closure pinning (`trust_model = "unpinned-dev"`).
    pub allow_unpinned_semantics: bool,
    /// Optional expected 64-hex BLAKE3 digest of the Lean semantics source closure.
    pub expected_source_closure: Option<String>,
    /// Optional explicit per-module `.olean` BLAKE3 pins (`mod_name -> 64-hex`).
    pub expected_olean_blake3: BTreeMap<String, String>,
    /// When `true`, refuses any cached `.olean` without an explicit BLAKE3 pin.
    pub require_pinned_oleans: bool,
    /// Explicit diagnostic opt-in for unpinned warm `--olean-dir` (always forbidden on `--register-store`).
    pub allow_unpinned_base_cache: bool,
}

/// Raw `.text` bytes extracted via the loader view (`PT_LOAD` + `.dynsym`, cross-checked
/// against `.symtab` and `.text`) for a specific function symbol from an ELF64 file.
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

// ============================================================================
// Pure Safe Rust ELF64 Parsing, Loader-View Binding & `.note.noble.proof` I/O
// ============================================================================

#[derive(Clone, Debug)]
pub struct Elf64Phdr {
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_align: u64,
}

#[derive(Clone, Debug)]
pub struct Elf64ShdrFull<'a> {
    pub index: usize,
    pub name: &'a str,
    pub sh_name: u32,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_addralign: u64,
    pub sh_entsize: u64,
    pub data: &'a [u8],
}

#[derive(Clone, Debug)]
pub struct Elf64Parsed<'a> {
    pub file_len: usize,
    pub e_type: u16,
    pub e_machine: u16,
    pub e_phoff: u64,
    pub phdr_table_bytes: u64,
    pub e_shentsize: usize,
    pub e_shstrndx: usize,
    pub phdrs: Vec<Elf64Phdr>,
    pub sections: Vec<Elf64ShdrFull<'a>>,
    /// Pre-indexed `SHT_SYMTAB_SHNDX` lookup: `symtab_sh_idx -> shndx_sh_idx`.
    /// Built once in `parse_elf64_full` (rejecting duplicate `SHT_SYMTAB_SHNDX` for the same
    /// `sh_link`) so `find_symbol_in_table` resolves `SHN_XINDEX` in `O(log s)` without
    /// rescanning all sections per symbol table.
    pub symtab_shndx_by_symtab: BTreeMap<usize, usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ResolvedSymbol {
    sym_idx: usize,
    sec_idx: usize,
    st_shndx_raw: u16,
    st_info: u8,
    st_other: u8,
    st_value: u64,
    st_size: u64,
    st_bind: u8,
    st_type: u8,
    st_vis: u8,
}

#[derive(Clone, Debug, Default)]
struct DynamicInfo {
    dt_hash: Option<u64>,
    dt_gnu_hash: Option<u64>,
    dt_symtab: Option<u64>,
    dt_strtab: Option<u64>,
    dt_strsz: Option<u64>,
    dt_syment: Option<u64>,
    dt_rela: Option<u64>,
    dt_relasz: Option<u64>,
    dt_relaent: Option<u64>,
    dt_relacount: Option<u64>,
    dt_rel: Option<u64>,
    dt_relsz: Option<u64>,
    dt_relent: Option<u64>,
    dt_relcount: Option<u64>,
}

pub fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    core_read_u16_le(bytes, off)
}

pub fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    core_read_u32_le(bytes, off)
}

pub fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    core_read_u64_le(bytes, off)
}

fn read_i64_le(bytes: &[u8], off: usize) -> Option<i64> {
    read_u64_le(bytes, off).map(|v| v as i64)
}

pub fn align_up(n: usize, align: usize) -> Option<usize> {
    debug_assert!(align.is_power_of_two());
    n.checked_add(align.saturating_sub(1)).map(|v| v & !align.saturating_sub(1))
}

/// Pre-indexed ELF string table (`.dynstr`, `.shstrtab`, `.strtab`) providing strict `O(1)`
/// NUL-terminated UTF-8 C-string lookup after a single linear `O(strtab_len)` prepass
/// (`#![forbid(unsafe_code)]`).
///
/// Immune to shared-suffix quadratic DoS across ALL ELF string tables: total lookup cost across
/// `count` entries is strictly `O(strtab_len + count)`.
#[derive(Clone, Debug)]
struct IndexedStrtab<'a> {
    byte_len: usize,
    /// Validated NUL-terminated UTF-8 suffix slices `(valid_suffix_start_offset, slice)`.
    segments: Vec<(usize, &'a str)>,
    /// Maps each byte offset `i` in `0..byte_len` to its index in `segments`, or `usize::MAX`
    /// if `i` does not start a valid NUL-terminated UTF-8 C-string within `raw`.
    slot_segment: Vec<usize>,
}

impl<'a> IndexedStrtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let byte_len = raw.len();
        let mut segments: Vec<(usize, &'a str)> = Vec::with_capacity(byte_len.min(64));
        let mut slot_segment = vec![usize::MAX; byte_len];

        let mut seg_start = 0usize;
        while seg_start < byte_len {
            let Some(rel_nul) = raw[seg_start..].iter().position(|&b| b == 0) else {
                // Trailing bytes after the last NUL terminator are unterminated; leave as usize::MAX.
                break;
            };
            let nul_pos = seg_start.saturating_add(rel_nul);

            // Find the earliest byte offset `valid_suffix_start` in `seg_start..=nul_pos`
            // such that `&raw[valid_suffix_start..nul_pos]` is valid UTF-8.
            // Each byte in `[seg_start..nul_pos)` is scanned at most once -> O(seg_len).
            let mut cursor = seg_start;
            let mut valid_suffix_start = seg_start;
            let valid_slice: &'a str = loop {
                match std::str::from_utf8(&raw[cursor..nul_pos]) {
                    Ok(s) => break s,
                    Err(err) => {
                        let err_pos = cursor.saturating_add(err.valid_up_to());
                        let advance = err.error_len().unwrap_or(nul_pos.saturating_sub(err_pos));
                        cursor = err_pos.saturating_add(advance);
                        valid_suffix_start = cursor;
                    }
                }
            };

            let seg_id = segments.len();
            segments.push((valid_suffix_start, valid_slice));
            for (rel, slot) in slot_segment[valid_suffix_start..=nul_pos]
                .iter_mut()
                .enumerate()
            {
                let offset = valid_suffix_start.saturating_add(rel);
                if offset == nul_pos || (raw[offset] & 0xc0) != 0x80 {
                    *slot = seg_id;
                }
            }

            seg_start = nul_pos.saturating_add(1);
        }

        Self {
            byte_len,
            segments,
            slot_segment,
        }
    }

    /// Reads a NUL-terminated UTF-8 C-string at byte offset `off` in strict `O(1)` time,
    /// returning `None` on out-of-bounds offset, missing NUL terminator, mid-UTF-8 continuation
    /// byte, or invalid UTF-8 bytes.
    fn get_cstr_opt(&self, off: usize) -> Option<&'a str> {
        let seg_id = *self.slot_segment.get(off)?;
        if seg_id == usize::MAX {
            return None;
        }
        let (seg_start, seg_str) = self.segments[seg_id];
        let rel = off.saturating_sub(seg_start);
        seg_str.get(rel..)
    }

    /// Strictly reads a NUL-terminated UTF-8 symbol name at byte offset `st_name` in O(1) time.
    /// Fails closed with `E_PCC_ELF_INVALID_DYNSTR_NAME` on out-of-bounds `st_name`, missing NUL
    /// terminator, mid-UTF-8 continuation byte, or non-UTF-8 bytes.
    fn get_cstr(&self, st_name: usize, sym_idx: usize, table_label: &str) -> Result<&'a str, PccElfError> {
        let seg_id = *self.slot_segment.get(st_name).ok_or_else(|| {
            elf_err("E_PCC_ELF_INVALID_DYNSTR_NAME", format!("{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} is out of bounds for mapped DT_STRTAB/DT_STRSZ ({} bytes)", self.byte_len))
        })?;
        ensure_elf!(seg_id != usize::MAX, "E_PCC_ELF_INVALID_DYNSTR_NAME", "{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} has no NUL terminator or is not valid UTF-8 within mapped DT_STRTAB/DT_STRSZ ({} bytes)", self.byte_len);
        let (seg_start, seg_str) = self.segments[seg_id];
        seg_str.get(st_name.saturating_sub(seg_start)..).ok_or_else(|| {
            elf_err("E_PCC_ELF_INVALID_DYNSTR_NAME", format!("{table_label} symbol[{sym_idx}] st_name=0x{st_name:x} is not on a valid UTF-8 boundary within mapped DT_STRTAB/DT_STRSZ"))
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct StrtabPhysicalSpan { file_offset: usize, byte_len: usize }

impl StrtabPhysicalSpan {
    fn for_section(sh: &Elf64ShdrFull<'_>) -> Self {
        if sh.data.is_empty() {
            Self { file_offset: 0, byte_len: 0 }
        } else {
            Self { file_offset: sh.sh_offset as usize, byte_len: sh.data.len() }
        }
    }
}

/// Physical-span deduplicated, file-size-budgeted lazy cache of pre-indexed `SHT_STRTAB` tables.
#[derive(Debug)]
struct StrtabIndexCache<'a> {
    by_physical_span: BTreeMap<StrtabPhysicalSpan, IndexedStrtab<'a>>,
    cumulative_indexed_bytes: usize,
    max_indexed_bytes: usize,
    #[cfg(test)]
    build_count: usize,
}

impl<'a> StrtabIndexCache<'a> {
    fn new(max_indexed_bytes: usize) -> Self {
        Self {
            by_physical_span: BTreeMap::new(),
            cumulative_indexed_bytes: 0,
            max_indexed_bytes,
            #[cfg(test)]
            build_count: 0,
        }
    }

    fn charge_span(
        cumulative: &mut usize,
        max_bytes: usize,
        byte_len: usize,
        span: StrtabPhysicalSpan,
        sec_name: &str,
        verb: &str,
    ) -> Result<(), PccElfError> {
        let next = cumulative.checked_add(byte_len).ok_or_else(|| {
            elf_err("E_PCC_ELF_STRTAB_BUDGET_EXCEEDED", format!("cumulative indexed SHT_STRTAB bytes overflowed while {verb} `{sec_name}` ({byte_len} bytes, budget={max_bytes} bytes)"))
        })?;
        ensure_elf!(next <= max_bytes, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED", "cumulative indexed SHT_STRTAB bytes ({next}) exceeds ELF file size budget ({max_bytes}) while {verb} `{sec_name}` [0x{:x}, +0x{:x})", span.file_offset, span.byte_len);
        *cumulative = next;
        Ok(())
    }

    fn insert_preindexed(&mut self, strtab: &Elf64ShdrFull<'a>, indexed: IndexedStrtab<'a>) -> Result<(), PccElfError> {
        use std::collections::btree_map::Entry;
        let span = StrtabPhysicalSpan::for_section(strtab);
        if let Entry::Vacant(vac) = self.by_physical_span.entry(span) {
            Self::charge_span(&mut self.cumulative_indexed_bytes, self.max_indexed_bytes, indexed.byte_len, span, strtab.name, "seeding")?;
            vac.insert(indexed);
        }
        Ok(())
    }

    fn get_or_build_required(&mut self, elf: &Elf64Parsed<'a>, strtab_idx: usize, table_label: &str) -> Result<&IndexedStrtab<'a>, PccElfError> {
        use std::collections::btree_map::Entry;
        let strtab = elf.sections.get(strtab_idx)
            .ok_or_else(|| elf_err("E_PCC_STRTAB_MISSING", format!("{table_label} sh_link ({strtab_idx}) out of bounds")))?;
        ensure_elf!(strtab.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", "{table_label} linked string table `{}` has sh_type {} (expected SHT_STRTAB={SHT_STRTAB})", strtab.name, strtab.sh_type);
        let span = StrtabPhysicalSpan::for_section(strtab);
        let data = strtab.data;
        let entry = match self.by_physical_span.entry(span) {
            Entry::Occupied(occ) => occ.into_mut(),
            Entry::Vacant(vac) => {
                Self::charge_span(&mut self.cumulative_indexed_bytes, self.max_indexed_bytes, span.byte_len, span, strtab.name, "indexing")?;
                #[cfg(test)]
                { self.build_count += 1; }
                vac.insert(IndexedStrtab::new(data))
            }
        };
        Ok(entry)
    }

    fn get_or_build_optional(&mut self, elf: &Elf64Parsed<'a>, strtab_idx: usize) -> Option<&IndexedStrtab<'a>> {
        use std::collections::btree_map::Entry;
        let strtab = elf.sections.get(strtab_idx).filter(|s| s.sh_type == SHT_STRTAB)?;
        let span = StrtabPhysicalSpan::for_section(strtab);
        let data = strtab.data;
        let entry = match self.by_physical_span.entry(span) {
            Entry::Occupied(occ) => occ.into_mut(),
            Entry::Vacant(vac) => {
                let next = self.cumulative_indexed_bytes.checked_add(span.byte_len)?;
                if next > self.max_indexed_bytes { return None; }
                self.cumulative_indexed_bytes = next;
                #[cfg(test)]
                { self.build_count += 1; }
                vac.insert(IndexedStrtab::new(data))
            }
        };
        Some(entry)
    }

    #[cfg(test)]
    fn build_count(&self) -> usize { self.build_count }
    #[cfg(test)]
    fn cached_strtab_count(&self) -> usize { self.by_physical_span.len() }
    #[cfg(test)]
    fn cumulative_indexed_bytes(&self) -> usize { self.cumulative_indexed_bytes }
}

/// Cumulative logical symbol-row scan budget (`max_sym_rows = file_len / ELF64_SYM_SIZE`).
#[derive(Debug)]
struct SymtabScanBudget { cumulative_sym_rows: usize, max_sym_rows: usize }

impl SymtabScanBudget {
    fn new(file_len: usize) -> Self { Self { cumulative_sym_rows: 0, max_sym_rows: file_len / ELF64_SYM_SIZE } }

    fn charge(&mut self, row_count: usize, sh_offset: u64, byte_len: usize, table_label: &str) -> Result<(), PccElfError> {
        let next = self.cumulative_sym_rows.checked_add(row_count).ok_or_else(|| {
            elf_err("E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", format!("cumulative scanned symbol rows overflowed while charging `{table_label}` ({row_count} rows, budget={} rows)", self.max_sym_rows))
        })?;
        ensure_elf!(next <= self.max_sym_rows, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "cumulative scanned symbol rows ({next}) exceeds physical ELF capacity ({} rows) while scanning `{table_label}` [0x{sh_offset:x}, +0x{byte_len:x})", self.max_sym_rows);
        self.cumulative_sym_rows = next;
        Ok(())
    }

    #[cfg(test)]
    fn cumulative_sym_rows(&self) -> usize { self.cumulative_sym_rows }
    #[cfg(test)]
    fn max_sym_rows(&self) -> usize { self.max_sym_rows }
}

/// Cumulative relocation-byte scan budget (`max_reloc_bytes = file_len.saturating_mul(2)`).
#[derive(Debug)]
struct RelocScanBudget { cumulative_reloc_bytes: usize, max_reloc_bytes: usize }

impl RelocScanBudget {
    fn new(file_len: usize) -> Self { Self { cumulative_reloc_bytes: 0, max_reloc_bytes: file_len.saturating_mul(2) } }

    fn charge(&mut self, entry_count: usize, entry_size: usize, table_label: &str) -> Result<(), PccElfError> {
        let charge_bytes = entry_count.checked_mul(entry_size).ok_or_else(|| {
            elf_err("E_PCC_ELF_RELOC_BUDGET_EXCEEDED", format!("relocation scan byte charge overflowed while charging `{table_label}` ({entry_count} entries * {entry_size} bytes, budget={} bytes)", self.max_reloc_bytes))
        })?;
        let next = self.cumulative_reloc_bytes.checked_add(charge_bytes).ok_or_else(|| {
            elf_err("E_PCC_ELF_RELOC_BUDGET_EXCEEDED", format!("cumulative scanned relocation bytes overflowed while charging `{table_label}` ({charge_bytes} bytes, budget={} bytes)", self.max_reloc_bytes))
        })?;
        ensure_elf!(next <= self.max_reloc_bytes, "E_PCC_ELF_RELOC_BUDGET_EXCEEDED", "cumulative scanned relocation bytes ({next}) exceeds ELF relocation scan budget ({} bytes) while scanning `{table_label}` ({entry_count} entries * {entry_size} bytes)", self.max_reloc_bytes);
        self.cumulative_reloc_bytes = next;
        Ok(())
    }

    #[cfg(test)]
    fn cumulative_reloc_bytes(&self) -> usize { self.cumulative_reloc_bytes }
    #[cfg(test)]
    fn max_reloc_bytes(&self) -> usize { self.max_reloc_bytes }
}

/// Validates `e_version == EV_CURRENT (1)` at bytes `[20..24]` (`E_PCC_ELF_BAD_VERSION`).
pub(crate) fn validate_elf64_e_version(bytes: &[u8]) -> Result<(), PccElfError> {
    let e_version = read_u32_le(bytes, 20).ok_or_else(|| elf_err("E_PCC_NOT_ELF64", "failed reading e_version"))?;
    ensure_elf!(e_version == u32::from(EV_CURRENT), "E_PCC_ELF_BAD_VERSION", "unsupported ELF header version e_version={e_version} (expected EV_CURRENT={EV_CURRENT})");
    Ok(())
}

/// Unconditionally rejects `e_phnum == PN_XNUM (0xffff)` for `ET_DYN`/`ET_EXEC` loader-view ELFs.
pub(crate) fn reject_pn_xnum_for_loader_view(e_phnum: u16) -> Result<(), PccElfError> {
    ensure_elf!(e_phnum != PN_XNUM, "E_PCC_ELF_PN_XNUM_FORBIDDEN", "extended program header count e_phnum == PN_XNUM (0x{PN_XNUM:04x}) is forbidden in ET_DYN/ET_EXEC loader-view mode");
    Ok(())
}

pub fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    let not_elf = |msg: &str| elf_err("E_PCC_NOT_ELF64", msg);
    ensure_elf!(bytes.len() >= ELF64_EHDR_SIZE, "E_PCC_NOT_ELF64", "file too small for ELF64 header ({} < {ELF64_EHDR_SIZE} bytes)", bytes.len());
    ensure_elf!(bytes[0..4] == ELF_MAGIC, "E_PCC_NOT_ELF64", "missing ELF magic bytes (\\x7fELF)");
    ensure_elf!(bytes[4] == ELFCLASS64, "E_PCC_NOT_ELF64", "unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]);
    ensure_elf!(bytes[5] == ELFDATA2LSB, "E_PCC_NOT_ELF64", "unsupported ELF endianness {} (expected ELFDATA2LSB=1)", bytes[5]);
    ensure_elf!(bytes[6] == EV_CURRENT, "E_PCC_ELF_BAD_VERSION", "unsupported ELF ident version EI_VERSION={} (expected EV_CURRENT={EV_CURRENT})", bytes[6]);

    let e_type = read_u16_le(bytes, 16).ok_or_else(|| not_elf("failed reading e_type"))?;
    let e_machine = read_u16_le(bytes, 18).ok_or_else(|| not_elf("failed reading e_machine"))?;
    validate_elf64_e_version(bytes)?;
    let phoff_u64 = read_u64_le(bytes, 32).ok_or_else(|| not_elf("failed reading e_phoff"))?;
    let shoff_u64 = read_u64_le(bytes, 40).ok_or_else(|| not_elf("failed reading e_shoff"))?;
    let phentsize = read_u16_le(bytes, 54).ok_or_else(|| not_elf("failed reading e_phentsize"))? as usize;
    let phnum_raw = read_u16_le(bytes, 56).ok_or_else(|| not_elf("failed reading e_phnum"))?;
    if matches!(e_type, ET_DYN | ET_EXEC) {
        reject_pn_xnum_for_loader_view(phnum_raw)?;
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_elf64_header(bytes).map_err(|err| match err {
                ElfCoreError::BadVersion => elf_err("E_PCC_ELF_BAD_VERSION", "unsupported ELF header version (expected EV_CURRENT=1)"),
                ElfCoreError::BadMachine => elf_err("E_PCC_UNSUPPORTED_ARCH", format!("unsupported ELF machine {e_machine} (expected EM_X86_64={EM_X86_64})")),
                ElfCoreError::ExtendedPhnum => elf_err("E_PCC_ELF_PN_XNUM_FORBIDDEN", "extended program header count e_phnum == PN_XNUM is forbidden in loader-view mode"),
                ElfCoreError::BadPhentsize => elf_err("E_PCC_NOT_ELF64", format!("invalid e_phentsize {phentsize} (expected {ELF64_PHDR_MIN_SIZE})")),
                ElfCoreError::PhdrTableOutOfBounds => elf_err("E_PCC_NOT_ELF64", format!("program header table out of bounds for file size {}", bytes.len())),
                other => elf_err("E_PCC_NOT_ELF64", format!("ELF64 header validation failed: {other:?}")),
            })?;
        }
    }
    let shentsize = read_u16_le(bytes, 58).ok_or_else(|| not_elf("failed reading e_shentsize"))? as usize;
    let shnum_raw = read_u16_le(bytes, 60).ok_or_else(|| not_elf("failed reading e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62).ok_or_else(|| not_elf("failed reading e_shstrndx"))?;

    ensure_elf!(shoff_u64 != 0, "E_PCC_NOT_ELF64", "ELF64 has no section header table (e_shoff == 0)");
    ensure_elf!(shentsize >= ELF64_SHDR_MIN_SIZE, "E_PCC_NOT_ELF64", "invalid e_shentsize {shentsize} (expected >= {ELF64_SHDR_MIN_SIZE})");
    let shoff = usize::try_from(shoff_u64).map_err(|_| not_elf("e_shoff overflows usize"))?;

    let shnum = if shnum_raw == 0 {
        let sh0_size = read_u64_le(bytes, shoff.saturating_add(32)).ok_or_else(|| not_elf("truncated ELF64 section header 0"))?;
        usize::try_from(sh0_size).map_err(|_| not_elf("extended shnum overflows usize"))?
    } else {
        usize::from(shnum_raw)
    };
    ensure_elf!(shnum != 0, "E_PCC_NOT_ELF64", "ELF64 section header table has zero entries");

    let shstrndx = if shstrndx_raw == SHN_XINDEX {
        read_u32_le(bytes, shoff.saturating_add(40)).ok_or_else(|| not_elf("truncated ELF64 section header 0"))? as usize
    } else {
        usize::from(shstrndx_raw)
    };
    let table_end = checked_word_off(shoff, shnum, shentsize, "E_PCC_NOT_ELF64", "section table bounds overflow")?;
    ensure_elf!(table_end <= bytes.len(), "E_PCC_NOT_ELF64", "section header table exceeds file bounds ({table_end} > {})", bytes.len());
    ensure_elf!(shstrndx < shnum, "E_PCC_NOT_ELF64", "e_shstrndx ({shstrndx}) out of bounds for shnum ({shnum})");

    let phnum = if phnum_raw == PN_XNUM {
        read_u32_le(bytes, shoff.saturating_add(44)).ok_or_else(|| not_elf("truncated ELF64 section header 0"))? as usize
    } else {
        usize::from(phnum_raw)
    };
    let (phdrs, phdr_table_bytes) = if phnum == 0 {
        (Vec::new(), 0u64)
    } else {
        ensure_elf!(phoff_u64 != 0, "E_PCC_NOT_ELF64", "ELF64 declares {phnum} program headers with e_phoff == 0");
        ensure_elf!(phentsize == ELF64_PHDR_MIN_SIZE, "E_PCC_NOT_ELF64", "invalid e_phentsize {phentsize} (expected {ELF64_PHDR_MIN_SIZE})");
        let phoff = usize::try_from(phoff_u64).map_err(|_| not_elf("e_phoff overflows usize"))?;
        let ph_table_bytes = phnum.checked_mul(ELF64_PHDR_MIN_SIZE).ok_or_else(|| not_elf("program header table overflow"))?;
        let ph_table_end = phoff.checked_add(ph_table_bytes).ok_or_else(|| not_elf("program header end overflow"))?;
        ensure_elf!(ph_table_end <= bytes.len(), "E_PCC_NOT_ELF64", "program header table exceeds file bounds ({ph_table_end} > {})", bytes.len());
        let mut phdrs = Vec::with_capacity(phnum);
        for i in 0..phnum {
            let b = phoff.saturating_add(i.saturating_mul(ELF64_PHDR_MIN_SIZE));
            let p_type = read_u32_le(bytes, b).ok_or_else(|| not_elf("truncated p_type"))?;
            let p_flags = read_u32_le(bytes, b.saturating_add(4)).ok_or_else(|| not_elf("truncated p_flags"))?;
            let p_offset = read_u64_le(bytes, b.saturating_add(8)).ok_or_else(|| not_elf("truncated p_offset"))?;
            let p_vaddr = read_u64_le(bytes, b.saturating_add(16)).ok_or_else(|| not_elf("truncated p_vaddr"))?;
            let p_paddr = read_u64_le(bytes, b.saturating_add(24)).ok_or_else(|| not_elf("truncated p_paddr"))?;
            let p_filesz = read_u64_le(bytes, b.saturating_add(32)).ok_or_else(|| not_elf("truncated p_filesz"))?;
            let p_memsz = read_u64_le(bytes, b.saturating_add(40)).ok_or_else(|| not_elf("truncated p_memsz"))?;
            let p_align = read_u64_le(bytes, b.saturating_add(48)).ok_or_else(|| not_elf("truncated p_align"))?;
            if matches!(p_type, PT_LOAD | PT_DYNAMIC) && p_filesz > 0 {
                let off_u = usize::try_from(p_offset).map_err(|_| not_elf("program header p_offset overflows usize"))?;
                let sz_u = usize::try_from(p_filesz).map_err(|_| not_elf("program header p_filesz overflows usize"))?;
                let end = off_u.checked_add(sz_u).ok_or_else(|| not_elf("program header file range overflow"))?;
                ensure_elf!(end <= bytes.len(), "E_PCC_NOT_ELF64", "program header {i} (type={p_type}) exceeds file bounds ({end} > {})", bytes.len());
            }
            phdrs.push(Elf64Phdr { p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align });
        }
        (phdrs, ph_table_bytes as u64)
    };

    let shstr_hdr_off = shoff.saturating_add(shstrndx.saturating_mul(shentsize));
    let shstr_file_off = read_u64_le(bytes, shstr_hdr_off.saturating_add(24)).and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| not_elf("invalid .shstrtab offset"))?;
    let shstr_size = read_u64_le(bytes, shstr_hdr_off.saturating_add(32)).and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| not_elf("invalid .shstrtab size"))?;
    let shstr_end = shstr_file_off.checked_add(shstr_size).ok_or_else(|| not_elf(".shstrtab bounds overflow"))?;
    let shstrtab = bytes.get(shstr_file_off..shstr_end).ok_or_else(|| not_elf(".shstrtab exceeds file bounds"))?;
    let shstrtab_indexed = IndexedStrtab::new(shstrtab);

    let mut sections = Vec::with_capacity(shnum);
    let mut symtab_shndx_by_symtab: BTreeMap<usize, usize> = BTreeMap::new();
    for index in 0..shnum {
        let b = shoff.saturating_add(index.saturating_mul(shentsize));
        let sh_name = read_u32_le(bytes, b).ok_or_else(|| not_elf("truncated sh_name"))?;
        let sh_type = read_u32_le(bytes, b.saturating_add(4)).ok_or_else(|| not_elf("truncated sh_type"))?;
        let sh_flags = read_u64_le(bytes, b.saturating_add(8)).ok_or_else(|| not_elf("truncated sh_flags"))?;
        let sh_addr = read_u64_le(bytes, b.saturating_add(16)).ok_or_else(|| not_elf("truncated sh_addr"))?;
        let sh_offset = read_u64_le(bytes, b.saturating_add(24)).ok_or_else(|| not_elf("truncated sh_offset"))?;
        let sh_size = read_u64_le(bytes, b.saturating_add(32)).ok_or_else(|| not_elf("truncated sh_size"))?;
        let sh_link = read_u32_le(bytes, b.saturating_add(40)).ok_or_else(|| not_elf("truncated sh_link"))?;
        let sh_info = read_u32_le(bytes, b.saturating_add(44)).ok_or_else(|| not_elf("truncated sh_info"))?;
        let sh_addralign = read_u64_le(bytes, b.saturating_add(48)).ok_or_else(|| not_elf("truncated sh_addralign"))?;
        let sh_entsize = read_u64_le(bytes, b.saturating_add(56)).ok_or_else(|| not_elf("truncated sh_entsize"))?;

        let name = shstrtab_indexed.get_cstr_opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            let off_u = usize::try_from(sh_offset).map_err(|_| elf_err("E_PCC_NOT_ELF64", format!("section `{name}` sh_offset overflows usize")))?;
            let sz_u = usize::try_from(sh_size).map_err(|_| elf_err("E_PCC_NOT_ELF64", format!("section `{name}` sh_size overflows usize")))?;
            let end = off_u.checked_add(sz_u).ok_or_else(|| elf_err("E_PCC_NOT_ELF64", format!("section `{name}` bounds overflow")))?;
            bytes.get(off_u..end).ok_or_else(|| elf_err("E_PCC_NOT_ELF64", format!("section `{name}` exceeds file bounds ({end} > {})", bytes.len())))?
        };
        if sh_type == SHT_SYMTAB_SHNDX {
            if let Some(prev_idx) = symtab_shndx_by_symtab.insert(sh_link as usize, index) {
                bail_elf!("E_PCC_SYMTAB_INVALID", "duplicate SHT_SYMTAB_SHNDX sections ({prev_idx} and {index}) linked to symbol table section {sh_link}");
            }
        }
        sections.push(Elf64ShdrFull {
            index, name, sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize, data,
        });
    }

    Ok(Elf64Parsed {
        file_len: bytes.len(), e_type, e_machine, e_phoff: phoff_u64, phdr_table_bytes,
        e_shentsize: shentsize, e_shstrndx: shstrndx, phdrs, sections, symtab_shndx_by_symtab,
    })
}

fn set_unique_dyn_tag_err(slot: &mut Option<u64>, d_val: u64, err_code: &str, tag_name: &str) -> Result<(), PccElfError> {
    if let Some(prev) = *slot {
        bail_elf!(err_code, "ELF dynamic table contains duplicate {tag_name} entries (previous=0x{prev:x}, duplicate=0x{d_val:x})");
    }
    *slot = Some(d_val);
    Ok(())
}

fn set_unique_dyn_tag(slot: &mut Option<u64>, d_val: u64, tag_name: &str) -> Result<(), PccElfError> {
    set_unique_dyn_tag_err(slot, d_val, "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG", tag_name)
}

fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<DynamicInfo, PccElfError> {
    ensure_elf!(
        dyn_bytes.len() >= ELF64_DYN_SIZE && dyn_bytes.len().is_multiple_of(ELF64_DYN_SIZE),
        "E_PCC_LOADER_VIEW_MISMATCH",
        "invalid PT_DYNAMIC/.dynamic size {} (not a multiple of {ELF64_DYN_SIZE})",
        dyn_bytes.len()
    );
    let mut info = DynamicInfo::default();
    let count = dyn_bytes.len() / ELF64_DYN_SIZE;
    let mut saw_dt_null = false;
    for i in 0..count {
        let base = i.saturating_mul(ELF64_DYN_SIZE);
        let d_tag = read_i64_le(dyn_bytes, base).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated Elf64_Dyn.d_tag"))?;
        let d_val = read_u64_le(dyn_bytes, base.saturating_add(8)).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated Elf64_Dyn.d_val"))?;
        if d_tag == DT_NULL {
            saw_dt_null = true;
            break;
        }
        match d_tag {
            DT_NEEDED => bail_elf!("E_PCC_DT_NEEDED_FORBIDDEN", "ELF dynamic table contains forbidden DT_NEEDED dependency (d_val=0x{d_val:x})"),
            DT_FILTER | DT_AUXILIARY | DT_AUDIT | DT_DEPAUDIT => bail_elf!("E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP", "ELF dynamic table contains forbidden loader-recognized dependency/audit tag 0x{d_tag:x} (d_val=0x{d_val:x})"),
            DT_TEXTREL => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "ELF dynamic table contains forbidden DT_TEXTREL entry"),
            DT_FLAGS if (d_val & DF_TEXTREL) != 0 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "ELF DT_FLAGS (0x{d_val:x}) sets forbidden DF_TEXTREL bit"),
            DT_FLAGS | DT_FLAGS_1 => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "ELF dynamic table contains unsupported flag tag 0x{d_tag:x} (d_val=0x{d_val:x})"),
            DT_INIT | DT_INIT_ARRAY | DT_INIT_ARRAYSZ | DT_PREINIT_ARRAY | DT_PREINIT_ARRAYSZ => {
                bail_elf!("E_PCC_UNVERIFIED_INIT_ARRAY", "ELF dynamic table contains forbidden initializer tag {d_tag} (d_val=0x{d_val:x})");
            }
            DT_FINI | DT_FINI_ARRAY | DT_FINI_ARRAYSZ => {
                bail_elf!("E_PCC_UNVERIFIED_FINI_ARRAY", "ELF dynamic table contains forbidden finalizer tag {d_tag} (d_val=0x{d_val:x})");
            }
            DT_RELR | DT_RELRSZ | DT_RELRENT => {
                bail_elf!("E_PCC_RELR_FORBIDDEN", "ELF dynamic table contains forbidden packed RELR dynamic tag {d_tag} (d_val=0x{d_val:x})");
            }
            DT_PLTGOT | DT_JMPREL | DT_PLTRELSZ | DT_PLTREL | DT_BIND_NOW => {
                bail_elf!("E_PCC_ELF_FORBIDDEN_PLT_GOT", "ELF dynamic table contains forbidden PLT/GOT setup tag {d_tag} (d_val=0x{d_val:x})");
            }
            DT_VERSYM | DT_VERDEF | DT_VERDEFNUM | DT_VERNEED | DT_VERNEEDNUM => {
                bail_elf!("E_PCC_ELF_UNSUPPORTED_VERSION_META", "ELF dynamic table contains forbidden GNU symbol versioning tag 0x{d_tag:x} (d_val=0x{d_val:x})");
            }
            DT_HASH => set_unique_dyn_tag_err(&mut info.dt_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH")?,
            DT_GNU_HASH => set_unique_dyn_tag_err(&mut info.dt_gnu_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH")?,
            DT_SYMTAB => set_unique_dyn_tag(&mut info.dt_symtab, d_val, "DT_SYMTAB")?,
            DT_STRTAB => set_unique_dyn_tag(&mut info.dt_strtab, d_val, "DT_STRTAB")?,
            DT_STRSZ => set_unique_dyn_tag(&mut info.dt_strsz, d_val, "DT_STRSZ")?,
            DT_SYMENT => {
                ensure_elf!(d_val == ELF64_SYM_SIZE as u64, "E_PCC_ELF_BAD_SYM_STRIDE", "ELF dynamic table sets noncanonical DT_SYMENT={d_val} (expected exact ABI size {ELF64_SYM_SIZE})");
                set_unique_dyn_tag(&mut info.dt_syment, d_val, "DT_SYMENT")?;
            }
            DT_RELA => set_unique_dyn_tag(&mut info.dt_rela, d_val, "DT_RELA")?,
            DT_RELASZ => set_unique_dyn_tag(&mut info.dt_relasz, d_val, "DT_RELASZ")?,
            DT_RELAENT => {
                ensure_elf!(d_val == ELF64_RELA_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "ELF dynamic table sets noncanonical DT_RELAENT={d_val} (expected exact ABI size {ELF64_RELA_SIZE})");
                set_unique_dyn_tag(&mut info.dt_relaent, d_val, "DT_RELAENT")?;
            }
            DT_REL => set_unique_dyn_tag(&mut info.dt_rel, d_val, "DT_REL")?,
            DT_RELSZ => set_unique_dyn_tag(&mut info.dt_relsz, d_val, "DT_RELSZ")?,
            DT_RELENT => {
                ensure_elf!(d_val == ELF64_REL_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "ELF dynamic table sets noncanonical DT_RELENT={d_val} (expected exact ABI size {ELF64_REL_SIZE})");
                set_unique_dyn_tag(&mut info.dt_relent, d_val, "DT_RELENT")?;
            }
            DT_RELACOUNT => set_unique_dyn_tag_err(&mut info.dt_relacount, d_val, "E_PCC_ELF_BAD_RELACOUNT", "DT_RELACOUNT")?,
            DT_RELCOUNT => set_unique_dyn_tag_err(&mut info.dt_relcount, d_val, "E_PCC_ELF_BAD_RELCOUNT", "DT_RELCOUNT")?,
            other => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "ELF dynamic table contains unsupported/non-allowlisted dynamic tag 0x{other:x} ({other}, d_val=0x{d_val:x})"),
        }
    }
    ensure_elf!(saw_dt_null, "E_PCC_ELF_DYNAMIC_UNTERMINATED", "ELF dynamic table ({} bytes, {count} entries) exhausted without explicit DT_NULL (0) terminator", dyn_bytes.len());
    if info.dt_symtab.is_some() {
        ensure_elf!(info.dt_syment.is_some(), "E_PCC_ELF_MISSING_DT_SYMENT", "ELF dynamic table specifies DT_SYMTAB without required DT_SYMENT (expected {ELF64_SYM_SIZE})");
        ensure_elf!(info.dt_hash.is_some() || info.dt_gnu_hash.is_some(), "E_PCC_ELF_MISSING_DYNSYM_HASH", "ELF dynamic table specifies DT_SYMTAB without required DT_HASH or DT_GNU_HASH symbol-count table");
        ensure_elf!(info.dt_strtab.is_some(), "E_PCC_LOADER_VIEW_MISMATCH", "ELF dynamic table specifies DT_SYMTAB without required DT_STRTAB");
        ensure_elf!(info.dt_strsz.is_some_and(|sz| sz > 0), "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "ELF dynamic table specifies DT_SYMTAB without required positive DT_STRSZ");
    }
    validate_dynamic_reloc_groups_and_counts(&info)?;
    Ok(info)
}

fn validate_one_dynamic_reloc_group(info: &DynamicInfo, is_rela: bool) -> Result<(), PccElfError> {
    let (addr, sz, ent, count, abi_size, base, count_err) = if is_rela {
        (info.dt_rela, info.dt_relasz, info.dt_relaent, info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "E_PCC_ELF_BAD_RELACOUNT")
    } else {
        (info.dt_rel, info.dt_relsz, info.dt_relent, info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "E_PCC_ELF_BAD_RELCOUNT")
    };
    if let Some(cnt) = count {
        let (Some(_), Some(relsz)) = (addr, sz) else {
            bail_elf!(count_err, "ELF dynamic table sets {base}COUNT={cnt} without required {base} and {base}SZ");
        };
        let prefix_bytes = cnt.checked_mul(abi_size as u64)
            .ok_or_else(|| elf_err(count_err, format!("ELF dynamic table {base}COUNT={cnt} * {abi_size} overflows u64")))?;
        ensure_elf!(prefix_bytes <= relsz, count_err, "ELF dynamic table {base}COUNT={cnt} ({prefix_bytes} bytes) exceeds {base}SZ ({relsz} bytes)");
    }
    if addr.is_some() || sz.is_some() || ent.is_some() || count.is_some() {
        let (Some(_), Some(_), Some(e)) = (addr, sz, ent) else {
            bail_elf!(
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                "ELF dynamic table has incomplete {base} relocation-tag group ({base}={}, {base}SZ={}, {base}ENT={}, {base}COUNT={})",
                addr.is_some(), sz.is_some(), ent.is_some(), count.is_some()
            );
        };
        ensure_elf!(e == abi_size as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "ELF dynamic table sets noncanonical {base}ENT={e} (expected exact ABI size {abi_size})");
    }
    Ok(())
}

fn validate_dynamic_reloc_groups_and_counts(info: &DynamicInfo) -> Result<(), PccElfError> {
    validate_one_dynamic_reloc_group(info, true)?;
    validate_one_dynamic_reloc_group(info, false)
}

fn validate_symtab_stride(symtab: &Elf64ShdrFull<'_>, table_label: &str) -> Result<usize, PccElfError> {
    let entsize = usize::try_from(symtab.sh_entsize).map_err(|_| {
        elf_err("E_PCC_ELF_BAD_SYM_STRIDE", format!("{table_label} sh_entsize ({}) overflows usize (required exact ABI stride={ELF64_SYM_SIZE})", symtab.sh_entsize))
    })?;
    ensure_elf!(
        entsize == ELF64_SYM_SIZE && symtab.data.len().is_multiple_of(ELF64_SYM_SIZE),
        "E_PCC_ELF_BAD_SYM_STRIDE",
        "invalid {table_label} geometry (size={}, sh_entsize={}, required exact ABI stride={ELF64_SYM_SIZE})",
        symtab.data.len(), symtab.sh_entsize
    );
    Ok(ELF64_SYM_SIZE)
}

enum SymbolTableStrtab<'b, 'a> {
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    CachedSectionStrtab(&'b mut StrtabIndexCache<'a>),
}

#[derive(Clone, Copy, Debug)]
enum ResolvedTableStrtab<'b, 'a> {
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    SectionStrtab(&'b IndexedStrtab<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymbolAddressMode { LoadedVirtualAddress, RelocatableSectionOffset }

/// Shared glibc 2.42 `check_match` candidate predicate (`elf/dl-lookup.c:68-90`).
fn is_glibc_exportable_dynamic_symbol(st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64) -> bool {
    let (st_bind, st_vis) = (st_info >> 4, st_other & 0x03);
    st_shndx_raw != SHN_UNDEF
        && st_value != 0
        && matches!(st_bind, STB_GLOBAL | STB_WEAK)
        && matches!(st_vis, STV_DEFAULT | STV_PROTECTED)
}

fn validate_exported_func_symbol(
    sym: &ResolvedSymbol,
    fn_name: &str,
    table_label: &str,
    addr_mode: SymbolAddressMode,
) -> Result<(), PccElfError> {
    if matches!(addr_mode, SymbolAddressMode::LoadedVirtualAddress)
        && !is_glibc_exportable_dynamic_symbol(sym.st_info, sym.st_other, sym.st_shndx_raw, sym.st_value)
    {
        if sym.st_value == 0 && sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT && sym.st_shndx_raw != SHN_UNDEF {
            bail_elf!("E_PCC_ELF_SYMBOL_ZERO_VADDR", "symbol `{fn_name}` in {table_label} has forbidden st_value == 0 in loaded ET_DYN/ET_EXEC image");
        }
        bail_elf!("E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC", "symbol `{fn_name}` in {table_label} fails glibc exportable dynamic symbol predicate (st_bind={}, st_type={}, st_vis={}, st_shndx=0x{:x}, st_value=0x{:x})", sym.st_bind, sym.st_type, sym.st_vis, sym.st_shndx_raw, sym.st_value);
    }
    ensure_elf!(
        sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT,
        "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
        "symbol `{fn_name}` in {table_label} is not a strictly exported default-visibility global function (st_bind={}, st_type={}, st_vis={}; required STB_GLOBAL={STB_GLOBAL}, STT_FUNC={STT_FUNC}, STV_DEFAULT={STV_DEFAULT})",
        sym.st_bind, sym.st_type, sym.st_vis
    );
    Ok(())
}

fn find_symbol_in_table<'a>(
    elf: &Elf64Parsed<'a>,
    symtab: &Elf64ShdrFull<'a>,
    fn_name: &str,
    table_label: &str,
    strtab_mode: SymbolTableStrtab<'_, 'a>,
    symtab_budget: &mut SymtabScanBudget,
) -> Result<Option<ResolvedSymbol>, PccElfError> {
    let entsize = validate_symtab_stride(symtab, table_label)?;
    let sym_count = symtab.data.len().checked_div(entsize).ok_or_else(|| elf_err("E_PCC_ELF_BAD_SYMTAB", format!("zero entsize in `{table_label}`")))?;
    symtab_budget.charge(sym_count, symtab.sh_offset, symtab.data.len(), table_label)?;

    let resolved_strtab = match strtab_mode {
        SymbolTableStrtab::StrictMappedDynstr(d) => ResolvedTableStrtab::StrictMappedDynstr(d),
        SymbolTableStrtab::CachedSectionStrtab(cache) => {
            ResolvedTableStrtab::SectionStrtab(cache.get_or_build_required(elf, symtab.sh_link as usize, table_label)?)
        }
    };
    let shndx_table = elf.symtab_shndx_by_symtab.get(&symtab.index).and_then(|&idx| elf.sections.get(idx));

    let mut name_hits = 0usize;
    let mut matched: Option<ResolvedSymbol> = None;
    for sym_idx in 0..sym_count {
        let raw = read_elf64_sym(symtab.data, sym_idx.saturating_mul(entsize), "")?;
        let (st_bind, st_type, st_vis) = (raw.st_info >> 4, raw.st_info & 0x0f, raw.st_other & 0x03);
        let sym_name = match resolved_strtab {
            ResolvedTableStrtab::StrictMappedDynstr(d) => Some(d.get_cstr(raw.st_name, sym_idx, table_label)?),
            ResolvedTableStrtab::SectionStrtab(s) => s.get_cstr_opt(raw.st_name),
        };
        if st_type == STT_GNU_IFUNC {
            if sym_name == Some(fn_name) {
                bail_elf!("E_PCC_IFUNC_FORBIDDEN", "symbol `{fn_name}` in {table_label} uses forbidden STT_GNU_IFUNC (10)");
            }
            bail_elf!("E_PCC_ELF_IFUNC_FORBIDDEN", "symbol[{sym_idx}] (`{}`) in {table_label} uses forbidden STT_GNU_IFUNC (10)", sym_name.unwrap_or("<unnamed>"));
        }
        if sym_name != Some(fn_name) { continue; }
        name_hits = name_hits.saturating_add(1);
        ensure_elf!(name_hits <= 1, "E_PCC_DUPLICATE_SYMBOL", "duplicate symbol `{fn_name}` in {table_label}");
        ensure_elf!(st_bind != STB_WEAK, "E_PCC_WEAK_SYMBOL_FORBIDDEN", "symbol `{fn_name}` in {table_label} uses forbidden STB_WEAK binding");
        if raw.st_shndx_raw == SHN_UNDEF { continue; }

        let sec_idx = if raw.st_shndx_raw == SHN_XINDEX {
            shndx_table
                .and_then(|t| sym_idx.checked_mul(4).and_then(|off| read_u32_le(t.data, off)))
                .ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", format!("symbol `{fn_name}` uses SHN_XINDEX without valid SHT_SYMTAB_SHNDX")))? as usize
        } else if raw.st_shndx_raw >= SHN_LORESERVE {
            bail_elf!("E_PCC_SYMBOL_INVALID_SECTION", "symbol `{fn_name}` resides in reserved section index 0x{:04x}", raw.st_shndx_raw);
        } else {
            usize::from(raw.st_shndx_raw)
        };
        matched = Some(ResolvedSymbol {
            sym_idx, sec_idx, st_shndx_raw: raw.st_shndx_raw, st_info: raw.st_info,
            st_other: raw.st_other, st_value: raw.st_value, st_size: raw.st_size,
            st_bind, st_type, st_vis,
        });
    }
    Ok(matched)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MappedMetadataLookup<'a> {
    /// Range `[vaddr, vaddr + size)` is wholly contained in a runtime-readable (`PF_R`)
    /// `PT_LOAD` segment's file-backed extent.
    Readable(&'a [u8]),
    /// Range `[vaddr, vaddr + size)` is contained in a `PT_LOAD` segment whose `p_flags`
    /// lacks `PF_R` (non-readable at runtime).
    NotReadable { p_vaddr: u64, p_flags: u32 },
    /// Range is not contained in any `PT_LOAD` segment's file-backed extent (or overflows /
    /// exceeds file bounds).
    NotMapped,
}

fn collect_pt_load_entries(phdrs: &[Elf64Phdr]) -> Vec<PtLoadEntry> {
    phdrs
        .iter()
        .filter(|ph| ph.p_type == PT_LOAD)
        .map(|ph| PtLoadEntry {
            p_flags: ph.p_flags,
            p_offset: ph.p_offset,
            p_vaddr: ph.p_vaddr,
            p_paddr: ph.p_paddr,
            p_filesz: ph.p_filesz,
            p_memsz: ph.p_memsz,
        })
        .collect()
}

fn vaddr_range_to_file_slice<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    vaddr: u64,
    size: u64,
) -> MappedMetadataLookup<'a> {
    let Some(end_vaddr) = vaddr.checked_add(size) else { return MappedMetadataLookup::NotMapped; };
    let slice_from = |p_vaddr: u64, p_offset: u64, p_filesz: u64| -> Option<&'a [u8]> {
        let seg_file_end = p_vaddr.checked_add(p_filesz)?;
        if vaddr < p_vaddr || end_vaddr > seg_file_end { return None; }
        let file_off = usize::try_from(p_offset.checked_add(vaddr.saturating_sub(p_vaddr))?).ok()?;
        let file_end = file_off.checked_add(usize::try_from(size).ok()?)?;
        elf_bytes.get(file_off..file_end)
    };
    if size > 0 {
        let pt_loads = collect_pt_load_entries(phdrs);
        if core_validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64).is_ok() {
            return match core_find_containing_pt_load(&pt_loads, vaddr, size, PF_R, 0) {
                Ok(idx) => slice_from(pt_loads[idx].p_vaddr, pt_loads[idx].p_offset, pt_loads[idx].p_filesz)
                    .map_or(MappedMetadataLookup::NotMapped, MappedMetadataLookup::Readable),
                Err(ElfCoreError::SegmentFlagsMismatch) => {
                    match core_find_containing_pt_load(&pt_loads, vaddr, size, 0, 0) {
                        Ok(idx) if slice_from(pt_loads[idx].p_vaddr, pt_loads[idx].p_offset, pt_loads[idx].p_filesz).is_some() => {
                            MappedMetadataLookup::NotReadable { p_vaddr: pt_loads[idx].p_vaddr, p_flags: pt_loads[idx].p_flags }
                        }
                        Ok(_) | Err(_) => MappedMetadataLookup::NotMapped,
                    }
                }
                Err(_) => MappedMetadataLookup::NotMapped,
            };
        }
    }
    for ph in phdrs {
        if ph.p_type != PT_LOAD { continue; }
        if let Some(slice) = slice_from(ph.p_vaddr, ph.p_offset, ph.p_filesz) {
            return if (ph.p_flags & PF_R) == 0 {
                MappedMetadataLookup::NotReadable { p_vaddr: ph.p_vaddr, p_flags: ph.p_flags }
            } else {
                MappedMetadataLookup::Readable(slice)
            };
        }
    }
    MappedMetadataLookup::NotMapped
}

fn vaddr_range_to_readable_file_slice<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    vaddr: u64,
    size: u64,
    metadata_label: &str,
    unmapped_err: impl FnOnce() -> PccElfError,
) -> Result<&'a [u8], PccElfError> {
    match vaddr_range_to_file_slice(elf_bytes, phdrs, vaddr, size) {
        MappedMetadataLookup::Readable(slice) => Ok(slice),
        MappedMetadataLookup::NotReadable { p_vaddr, p_flags } => bail_elf!(
            "E_PCC_ELF_METADATA_NOT_READABLE",
            "{metadata_label} range [0x{vaddr:x}, +0x{size:x}) resides in non-readable PT_LOAD segment at 0x{p_vaddr:x} (p_flags=0x{p_flags:x}, missing PF_R)"
        ),
        MappedMetadataLookup::NotMapped => Err(unmapped_err()),
    }
}

fn elf_hash(name: &[u8]) -> u32 { core_elf_sysv_hash(name) }
fn gnu_hash(name: &[u8]) -> u32 { core_elf_gnu_hash(name) }

fn check_hash_sym_match(
    dynsym: &Elf64ShdrFull<'_>,
    validated_dynstr: &IndexedStrtab<'_>,
    cur: usize,
    fn_name: &str,
    hash_kind: &str,
) -> Result<bool, PccElfError> {
    let sym_base = cur.checked_mul(ELF64_SYM_SIZE)
        .ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", format!("{hash_kind} symbol offset overflow")))?;
    let raw = read_elf64_sym(dynsym.data, sym_base, &format!(" during {hash_kind} lookup"))?;
    let sym_name = validated_dynstr.get_cstr(raw.st_name, cur, ".dynsym")?;
    Ok(is_glibc_exportable_dynamic_symbol(raw.st_info, raw.st_other, raw.st_shndx_raw, raw.st_value) && sym_name == fn_name)
}

#[derive(Clone, Copy, Debug)]
struct ValidatedSysvHash<'a> {
    vaddr: u64, byte_len: u64, nbucket: u32, nchain: u32, chains_base: usize, table: &'a [u8],
}

impl<'a> ValidatedSysvHash<'a> {
    fn lookup_symbol_index(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str) -> Result<Option<usize>, PccElfError> {
        let bucket_rem = elf_hash(fn_name.as_bytes()).checked_rem(self.nbucket).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nbucket is zero"))?;
        let bucket = usize::try_from(bucket_rem)
            .map_err(|_| elf_err("E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_HASH bucket index overflows usize"))?;
        let b_off = checked_word_off(8, bucket, 4, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_HASH bucket byte offset overflow")?;
        let mut cur = read_u32_le(self.table, b_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH bucket entry"))? as usize;
        let nchain_usize = usize::try_from(self.nchain).map_err(|_| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nchain overflows usize"))?;
        let mut steps = 0usize;
        while cur != 0 {
            ensure_elf!(steps < nchain_usize && cur < nchain_usize, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH lookup for `{fn_name}` exceeded acyclic chain bound (cur={cur}, nchain={nchain_usize})");
            steps = steps.saturating_add(1);
            if check_hash_sym_match(dynsym, validated_dynstr, cur, fn_name, "DT_HASH")? {
                return Ok(Some(cur));
            }
            let c_off = checked_word_off(self.chains_base, cur, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")?;
            cur = read_u32_le(self.table, c_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_HASH chain entry"))? as usize;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug)]
struct ValidatedGnuHash<'a> {
    vaddr: u64, byte_len: u64, nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32,
    buckets_rel: usize, chains_rel: usize, dynsym_count: u64, table: &'a [u8],
}

impl<'a> ValidatedGnuHash<'a> {
    fn lookup_symbol_index(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str) -> Result<Option<usize>, PccElfError> {
        let h = gnu_hash(fn_name.as_bytes());
        let bloom_size_usize = usize::try_from(self.bloom_size).map_err(|_| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH bloom_size overflows usize"))?;
        let bloom_idx = ((h / 64) as usize) & bloom_size_usize.saturating_sub(1);
        let bloom_off = checked_word_off(16, bloom_idx, 8, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH bloom byte offset overflow")?;
        let bloom_word = read_u64_le(self.table, bloom_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_GNU_HASH bloom word"))?;
        let bloom_mask: u64 = (1u64 << (h % 64)) | (1u64 << ((h >> self.bloom_shift) % 64));
        if (bloom_word & bloom_mask) != bloom_mask { return Ok(None); }

        let bucket_rem = h.checked_rem(self.nbuckets).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH nbuckets is zero"))?;
        let bucket_idx = usize::try_from(bucket_rem).map_err(|_| elf_err("E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH bucket index overflows usize"))?;
        let b_off = checked_word_off(self.buckets_rel, bucket_idx, 4, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH bucket byte offset overflow")?;
        let mut sym_idx = read_u32_le(self.table, b_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_GNU_HASH bucket entry"))?;
        if sym_idx == 0 || sym_idx < self.symoffset { return Ok(None); }

        let target_hash_top = h & !1u32;
        while u64::from(sym_idx) < self.dynsym_count {
            let chain_idx = usize::try_from(sym_idx.saturating_sub(self.symoffset)).map_err(|_| elf_err("E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH chain index overflows usize"))?;
            let c_off = checked_word_off(self.chains_rel, chain_idx, 4, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH chain byte offset overflow")?;
            let chain_val = read_u32_le(self.table, c_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated DT_GNU_HASH chain entry"))?;
            if (chain_val & !1u32) == target_hash_top {
                let cur = usize::try_from(sym_idx).map_err(|_| elf_err("E_PCC_SYMTAB_INVALID", "DT_GNU_HASH sym_idx overflows usize"))?;
                if check_hash_sym_match(dynsym, validated_dynstr, cur, fn_name, "DT_GNU_HASH")? {
                    return Ok(Some(cur));
                }
            }
            if (chain_val & 1u32) != 0 { break; }
            let Some(next_sym) = sym_idx.checked_add(1) else { break; };
            sym_idx = next_sym;
        }
        Ok(None)
    }
}

#[derive(Clone, Copy, Debug)]
struct ValidatedDynsymHashTables<'a> {
    sysv: Option<ValidatedSysvHash<'a>>,
    gnu: Option<ValidatedGnuHash<'a>>,
}

impl<'a> ValidatedDynsymHashTables<'a> {
    fn verify_lookup_agreement(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str, expected_sym_idx: usize) -> Result<(), PccElfError> {
        if let Some(sysv) = self.sysv {
            let resolved = sysv.lookup_symbol_index(dynsym, validated_dynstr, fn_name)?;
            ensure_elf!(resolved == Some(expected_sym_idx), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "SysV DT_HASH loader-equivalent lookup for `{fn_name}` resolved to {resolved:?} (expected exact .dynsym index {expected_sym_idx})");
        }
        if let Some(gnu) = self.gnu {
            let resolved = gnu.lookup_symbol_index(dynsym, validated_dynstr, fn_name)?;
            ensure_elf!(resolved == Some(expected_sym_idx), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH loader-equivalent lookup for `{fn_name}` resolved to {resolved:?} (expected exact .dynsym index {expected_sym_idx})");
        }
        Ok(())
    }
}

fn validate_dt_hash_extent<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dt_hash_vaddr: u64,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedSysvHash<'a>, PccElfError> {
    let bad = |msg: String| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", msg);
    let hdr = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_hash_vaddr, 8, "DT_HASH", || {
        bad(format!("DT_HASH header at 0x{dt_hash_vaddr:x} (8 bytes) is not mapped by PT_LOAD"))
    })?;
    let nbucket = read_u32_le(hdr, 0).ok_or_else(|| bad("truncated DT_HASH.nbucket".into()))?;
    let nchain = read_u32_le(hdr, 4).ok_or_else(|| bad("truncated DT_HASH.nchain".into()))?;
    ensure_elf!(nbucket != 0, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH header has invalid nbucket == 0");
    let entries_bytes = u64::from(nbucket).checked_add(u64::from(nchain))
        .and_then(|w| w.checked_mul(4))
        .ok_or_else(|| bad(format!("DT_HASH byte length overflows u64 (nbucket={nbucket}, nchain={nchain})")))?;
    let table_bytes = 8u64.checked_add(entries_bytes)
        .ok_or_else(|| bad(format!("DT_HASH total byte length overflows u64 (entries_bytes={entries_bytes})")))?;
    let table = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_hash_vaddr, table_bytes, "DT_HASH", || {
        bad(format!("DT_HASH table at 0x{dt_hash_vaddr:x} ({table_bytes} bytes, nbucket={nbucket}, nchain={nchain}) exceeds mapped PT_LOAD file extent"))
    })?;

    let nbucket_usize = usize::try_from(nbucket).map_err(|_| bad("DT_HASH nbucket overflows usize".into()))?;
    let nchain_usize = usize::try_from(nchain).map_err(|_| bad("DT_HASH nchain overflows usize".into()))?;
    for b in 0..nbucket_usize {
        let off = checked_word_off(8, b, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH bucket offset overflow")?;
        let idx = read_u32_le(table, off).ok_or_else(|| bad("truncated DT_HASH bucket entry".into()))?;
        ensure_elf!(!((nchain == 0 && idx != 0) || (nchain > 0 && idx >= nchain)), "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH bucket[{b}] = {idx} out of bounds for nchain = {nchain}");
    }
    let chains_base = checked_word_off(8, nbucket_usize, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chains base overflow")?;
    for c in 0..nchain_usize {
        let off = checked_word_off(chains_base, c, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")?;
        let idx = read_u32_le(table, off).ok_or_else(|| bad("truncated DT_HASH chain entry".into()))?;
        ensure_elf!(idx < nchain, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain[{c}] = {idx} out of bounds for nchain = {nchain}");
    }

    let mut visited = vec![false; nchain_usize];
    for b in 0..nbucket_usize {
        let b_off = checked_word_off(8, b, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH bucket offset overflow")?;
        let mut cur = read_u32_le(table, b_off).ok_or_else(|| bad("truncated DT_HASH bucket entry".into()))? as usize;
        let mut steps = 0usize;
        while cur != 0 {
            ensure_elf!(!visited[cur] && steps < nchain_usize, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH bucket[{b}] chain contains cycle or revisited symbol index {cur}");
            visited[cur] = true;
            steps = steps.saturating_add(1);
            let c_off = checked_word_off(chains_base, cur, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain offset overflow")?;
            cur = read_u32_le(table, c_off).ok_or_else(|| bad("truncated DT_HASH chain entry".into()))? as usize;
        }
    }

    let nchain_u64 = u64::from(nchain);
    ensure_elf!(nchain_u64 == dynsym_count, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_HASH nchain ({nchain_u64}) disagrees with .dynsym entry count ({dynsym_count})");
    let nchain_sym_bytes = nchain_u64.checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("DT_HASH nchain ({nchain_u64}) * {ELF64_SYM_SIZE} overflows u64")))?;
    let _ = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_symtab_vaddr, nchain_sym_bytes, "DT_SYMTAB", || {
        elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("DT_SYMTAB at 0x{dt_symtab_vaddr:x} ({nchain_sym_bytes} bytes for DT_HASH nchain={nchain_u64}) is not mapped by PT_LOAD"))
    })?;
    Ok(ValidatedSysvHash { vaddr: dt_hash_vaddr, byte_len: table_bytes, nbucket, nchain, chains_base, table })
}

fn validate_dt_gnu_hash_extent<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dt_gnu_hash_vaddr: u64,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedGnuHash<'a>, PccElfError> {
    let bad = |msg: String| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", msg);
    let hdr = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_gnu_hash_vaddr, 16, "DT_GNU_HASH", || {
        bad(format!("DT_GNU_HASH header at 0x{dt_gnu_hash_vaddr:x} (16 bytes) is not mapped by PT_LOAD"))
    })?;
    let nbuckets = read_u32_le(hdr, 0).ok_or_else(|| bad("truncated DT_GNU_HASH.nbuckets".into()))?;
    let symoffset = read_u32_le(hdr, 4).ok_or_else(|| bad("truncated DT_GNU_HASH.symoffset".into()))?;
    let bloom_size = read_u32_le(hdr, 8).ok_or_else(|| bad("truncated DT_GNU_HASH.bloom_size".into()))?;
    let bloom_shift = read_u32_le(hdr, 12).ok_or_else(|| bad("truncated DT_GNU_HASH.bloom_shift".into()))?;
    ensure_elf!(bloom_size != 0 && bloom_size.is_power_of_two(), "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH header has invalid bloom_size={bloom_size} (must be a non-zero power of two)");
    ensure_elf!(bloom_shift < 32, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH header has invalid bloom_shift {bloom_shift} (must be < 32)");
    ensure_elf!(nbuckets != 0, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH header has invalid nbuckets == 0");

    let buckets_rel = u64::from(bloom_size).checked_mul(8).and_then(|b| 16u64.checked_add(b))
        .ok_or_else(|| bad("DT_GNU_HASH buckets offset overflows u64".into()))?;
    let chains_rel = u64::from(nbuckets).checked_mul(4).and_then(|b| buckets_rel.checked_add(b))
        .ok_or_else(|| bad("DT_GNU_HASH chains offset overflows u64".into()))?;
    let prefix_slice = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_gnu_hash_vaddr, chains_rel, "DT_GNU_HASH", || {
        bad(format!("DT_GNU_HASH header+bloom+buckets at 0x{dt_gnu_hash_vaddr:x} ({chains_rel} bytes) exceeds mapped PT_LOAD file extent"))
    })?;

    let symoffset_u64 = u64::from(symoffset);
    ensure_elf!(symoffset_u64 <= dynsym_count, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH symoffset ({symoffset_u64}) exceeds .dynsym entry count ({dynsym_count})");
    let hashed_sym_count = dynsym_count.saturating_sub(symoffset_u64);
    let full_table_bytes = hashed_sym_count.checked_mul(4).and_then(|c| chains_rel.checked_add(c))
        .ok_or_else(|| bad("DT_GNU_HASH total byte length overflows u64".into()))?;
    let full_table = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_gnu_hash_vaddr, full_table_bytes, "DT_GNU_HASH", || {
        elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("DT_GNU_HASH chains array for .dynsym count {dynsym_count} (symoffset={symoffset_u64}, total {full_table_bytes} bytes) exceeds mapped PT_LOAD file extent"))
    })?;

    let sym_bytes = dynsym_count.checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("dynsym_count ({dynsym_count}) * {ELF64_SYM_SIZE} overflows u64")))?;
    let _ = vaddr_range_to_readable_file_slice(elf_bytes, phdrs, dt_symtab_vaddr, sym_bytes, "DT_SYMTAB", || {
        elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("DT_SYMTAB at 0x{dt_symtab_vaddr:x} ({sym_bytes} bytes for .dynsym count={dynsym_count}) is not mapped by PT_LOAD"))
    })?;

    let buckets_rel_usize = usize::try_from(buckets_rel).map_err(|_| bad("DT_GNU_HASH buckets offset overflows usize".into()))?;
    let chains_rel_usize = usize::try_from(chains_rel).map_err(|_| bad("DT_GNU_HASH chains offset overflows usize".into()))?;
    let nbuckets_usize = usize::try_from(nbuckets).map_err(|_| bad("DT_GNU_HASH nbuckets overflows usize".into()))?;
    let hashed_sym_usize = usize::try_from(hashed_sym_count).map_err(|_| bad("DT_GNU_HASH hashed symbol count overflows usize".into()))?;

    let mut visited = vec![false; hashed_sym_usize];
    for b in 0..nbuckets_usize {
        let b_off = checked_word_off(buckets_rel_usize, b, 4, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH bucket offset overflow")?;
        let sym_idx = read_u32_le(prefix_slice, b_off).ok_or_else(|| bad("truncated DT_GNU_HASH bucket entry".into()))?;
        if sym_idx == 0 { continue; }
        ensure_elf!(sym_idx >= symoffset, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH bucket[{b}] = {sym_idx} is below symoffset ({symoffset})");
        let sym_idx_u64 = u64::from(sym_idx);
        ensure_elf!(sym_idx_u64 < dynsym_count, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH bucket[{b}] = {sym_idx_u64} exceeds .dynsym entry count ({dynsym_count})");

        let mut chain_idx_u64 = sym_idx_u64.saturating_sub(symoffset_u64);
        loop {
            let cur_sym_u64 = symoffset_u64.checked_add(chain_idx_u64)
                .ok_or_else(|| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH chain symbol index overflow"))?;
            ensure_elf!(cur_sym_u64 < dynsym_count, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH bucket[{b}] chain ran past .dynsym entry count ({dynsym_count}) without a stop bit");
            let chain_idx_usize = usize::try_from(chain_idx_u64)
                .map_err(|_| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH chain index overflows usize"))?;
            ensure_elf!(!visited[chain_idx_usize], "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH bucket[{b}] overlaps previously visited chain index {chain_idx_usize} (sym {cur_sym_u64})");
            visited[chain_idx_usize] = true;

            let c_off = checked_word_off(chains_rel_usize, chain_idx_usize, 4, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH chain byte offset overflow")?;
            let chain_val = read_u32_le(full_table, c_off).ok_or_else(|| {
                elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", format!("DT_GNU_HASH chain[{chain_idx_usize}] exceeds mapped PT_LOAD file bounds"))
            })?;
            if (chain_val & 1) != 0 { break; }
            chain_idx_u64 = chain_idx_u64.checked_add(1)
                .ok_or_else(|| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_GNU_HASH chain index overflow"))?;
        }
    }

    Ok(ValidatedGnuHash {
        vaddr: dt_gnu_hash_vaddr, byte_len: full_table_bytes, nbuckets, symoffset, bloom_size,
        bloom_shift, buckets_rel: buckets_rel_usize, chains_rel: chains_rel_usize, dynsym_count, table: full_table,
    })
}

fn validate_dynsym_hash_tables<'a>(
    elf_bytes: &'a [u8],
    phdrs: &[Elf64Phdr],
    dyn_info: &DynamicInfo,
    dt_symtab_vaddr: u64,
    dynsym_count: u64,
) -> Result<ValidatedDynsymHashTables<'a>, PccElfError> {
    ensure_elf!(
        dyn_info.dt_hash.is_some() || dyn_info.dt_gnu_hash.is_some(),
        "E_PCC_ELF_MISSING_DYNSYM_HASH",
        "PT_DYNAMIC specifies DT_SYMTAB (0x{dt_symtab_vaddr:x}) without required DT_HASH or DT_GNU_HASH symbol-count table"
    );
    let sysv = dyn_info.dt_hash.map(|v| validate_dt_hash_extent(elf_bytes, phdrs, v, dt_symtab_vaddr, dynsym_count)).transpose()?;
    let gnu = dyn_info.dt_gnu_hash.map(|v| validate_dt_gnu_hash_extent(elf_bytes, phdrs, v, dt_symtab_vaddr, dynsym_count)).transpose()?;
    Ok(ValidatedDynsymHashTables { sysv, gnu })
}

fn reloc_write_width_bytes(r_type: u32) -> Option<u64> {
    match r_type {
        R_X86_64_NONE => Some(0),
        R_X86_64_64 | R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT | R_X86_64_RELATIVE | R_X86_64_PC64 => Some(8),
        R_X86_64_PC32 | R_X86_64_GOT32 | R_X86_64_PLT32 | R_X86_64_GOTPCREL | R_X86_64_32
        | R_X86_64_32S | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => Some(4),
        _ => None,
    }
}

fn reloc_write_interval_overlaps_fn(r_offset: u64, r_end: u64, write_width: u64, fn_start: u64, fn_end: u64) -> bool {
    write_width > 0 && r_offset < fn_end && r_end > fn_start
}

fn classify_x86_64_reloc_type(r_type: u32, r_offset: u64, label: &str) -> Result<u64, PccElfError> {
    ensure_elf!(r_type != R_X86_64_IRELATIVE, "E_PCC_ELF_RESOLVER_RELOCATION", "relocation in `{label}` at r_offset=0x{r_offset:x} uses forbidden resolver-bearing R_X86_64_IRELATIVE ({R_X86_64_IRELATIVE})");
    reloc_write_width_bytes(r_type).ok_or_else(|| {
        elf_err("E_PCC_ELF_UNSUPPORTED_RELOCATION", format!("relocation in `{label}` at r_offset=0x{r_offset:x} uses unsupported/non-allowlisted x86_64 relocation type {r_type}"))
    })
}

fn scan_symbol_table_for_ifunc<'a>(
    elf: &Elf64Parsed<'a>,
    symtab: &Elf64ShdrFull<'a>,
    table_label: &str,
    strtab_cache: &mut StrtabIndexCache<'a>,
    symtab_budget: &mut SymtabScanBudget,
) -> Result<(), PccElfError> {
    let entsize = validate_symtab_stride(symtab, table_label)?;
    let sym_count = symtab.data.len().checked_div(entsize).ok_or_else(|| elf_err("E_PCC_ELF_BAD_SYMTAB", format!("zero entsize in `{table_label}`")))?;
    symtab_budget.charge(sym_count, symtab.sh_offset, symtab.data.len(), table_label)?;
    for sym_idx in 0..sym_count {
        let raw = read_elf64_sym(symtab.data, sym_idx.saturating_mul(entsize), "")?;
        if (raw.st_info & 0x0f) == STT_GNU_IFUNC {
            let sym_name = strtab_cache.get_or_build_optional(elf, symtab.sh_link as usize)
                .and_then(|s| s.get_cstr_opt(raw.st_name))
                .unwrap_or("<unnamed>");
            bail_elf!("E_PCC_ELF_IFUNC_FORBIDDEN", "symbol[{sym_idx}] (`{sym_name}`) in {table_label} uses forbidden STT_GNU_IFUNC (10)");
        }
    }
    Ok(())
}

fn reloc_type_references_symbol(r_type: u32) -> bool { !matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE) }

fn validate_reloc_referenced_symbol(
    symtab: Option<&Elf64ShdrFull<'_>>,
    r_sym: u32,
    r_type: u32,
    r_offset: u64,
    label: &str,
) -> Result<(), PccElfError> {
    let st = symtab.ok_or_else(|| {
        elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", format!("symbol-referencing relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, r_sym={r_sym}) has no valid associated symbol table"))
    })?;
    let st_entsize = validate_symtab_stride(st, st.name)?;
    let sym_count = st.data.len().checked_div(st_entsize).ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", format!("zero entsize in `{}`", st.name)))?;
    let sym_idx = r_sym as usize;
    ensure_elf!(sym_idx < sym_count, "E_PCC_ELF_BAD_RELOC_SYMBOL", "relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}) references out-of-bounds symbol index {r_sym} (symtab `{}` count={sym_count})", st.name);
    let st_info = *st.data.get((sym_idx.saturating_mul(st_entsize)).saturating_add(4))
        .ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", format!("truncated Elf64_Sym[{r_sym}] in `{}`", st.name)))?;
    ensure_elf!((st_info & 0x0f) != STT_GNU_IFUNC, "E_PCC_ELF_RESOLVER_RELOCATION", "relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}) references forbidden STT_GNU_IFUNC symbol index {r_sym} in `{}`", st.name);
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VaddrInterval { start: u64, end: u64 }

impl VaddrInterval {
    fn new(start: u64, end: u64) -> Option<Self> { (start < end).then_some(Self { start, end }) }
    fn from_len(start: u64, len: u64, label: &str) -> Result<Option<Self>, PccElfError> {
        if len == 0 { return Ok(None); }
        let end = start.checked_add(len).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("{label} virtual address range overflow (start=0x{start:x}, len={len})")))?;
        Ok(Some(Self { start, end }))
    }
    fn contains(self, inner: Self) -> bool { inner.start >= self.start && inner.end <= self.end }
    fn overlaps(self, other: Self) -> bool { self.start < other.end && self.end > other.start }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LoaderMetadataRange { label: &'static str, span: VaddrInterval }

fn sort_and_merge_loader_metadata(mut ranges: Vec<LoaderMetadataRange>) -> Vec<LoaderMetadataRange> {
    if ranges.is_empty() { return ranges; }
    ranges.sort_unstable_by_key(|r| (r.span.start, r.span.end));
    let mut merged: Vec<LoaderMetadataRange> = Vec::with_capacity(ranges.len());
    for r in ranges {
        if let Some(last) = merged.last_mut() {
            if r.span.start <= last.span.end {
                last.span.end = last.span.end.max(r.span.end);
                continue;
            }
        }
        merged.push(r);
    }
    merged
}

#[derive(Clone, Debug)]
struct DynamicRelocDestPolicy {
    writable_nonexec_loads: Vec<VaddrInterval>,
    protected_metadata: Vec<LoaderMetadataRange>,
}

impl DynamicRelocDestPolicy {
    fn new(mut writable_nonexec_loads: Vec<VaddrInterval>, protected_metadata: Vec<LoaderMetadataRange>) -> Self {
        writable_nonexec_loads.sort_unstable_by_key(|iv| (iv.start, iv.end));
        debug_assert!(writable_nonexec_loads.windows(2).all(|w| w[0].end <= w[1].start));
        Self { writable_nonexec_loads, protected_metadata: sort_and_merge_loader_metadata(protected_metadata) }
    }

    fn check_write_interval(&self, write_span: VaddrInterval, r_type: u32, reloc_table_label: &str) -> Result<(), PccElfError> {
        let load_idx = self.writable_nonexec_loads.partition_point(|seg| seg.start <= write_span.start);
        ensure_elf!(
            load_idx > 0 && self.writable_nonexec_loads[load_idx.saturating_sub(1)].contains(write_span),
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
            "relocation in `{reloc_table_label}` write interval [0x{:x}, 0x{:x}) (r_type={r_type}) is not wholly contained in a writable non-executable PT_LOAD segment (PF_W && !PF_X)",
            write_span.start, write_span.end
        );
        let meta_idx = self.protected_metadata.partition_point(|meta| meta.span.end <= write_span.start);
        if let Some(meta) = self.protected_metadata.get(meta_idx) {
            ensure_elf!(
                !meta.span.overlaps(write_span),
                "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA",
                "relocation in `{reloc_table_label}` write interval [0x{:x}, 0x{:x}) (r_type={r_type}) overlaps loader-consumed metadata `{}` [0x{:x}, 0x{:x})",
                write_span.start, write_span.end, meta.label, meta.span.start, meta.span.end
            );
        }
        Ok(())
    }
}

fn validate_mapped_phdr_table_readable(phdrs: &[Elf64Phdr], e_phoff: u64, phdr_table_bytes: u64) -> Result<(), PccElfError> {
    if phdr_table_bytes == 0 { return Ok(()); }
    let phdr_file_end = e_phoff.checked_add(phdr_table_bytes)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "program header table file end overflow"))?;
    for (idx, ph) in phdrs.iter().enumerate() {
        if ph.p_type != PT_LOAD { continue; }
        let seg_file_end = ph.p_offset.checked_add(ph.p_filesz)
            .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD segment {idx} p_offset+p_filesz overflow")))?;
        let mapoff = ph.p_offset & !ELF_PAGE_MASK;
        ensure_elf!(
            !(mapoff <= e_phoff && phdr_file_end <= seg_file_end && (ph.p_flags & PF_R) == 0),
            "E_PCC_ELF_METADATA_NOT_READABLE",
            "program header table [0x{e_phoff:x}, 0x{phdr_file_end:x}) is mapped by non-readable PT_LOAD segment {idx} (p_offset=0x{:x}, mapoff=0x{mapoff:x}, p_filesz=0x{:x}, p_vaddr=0x{:x}, p_flags=0x{:x}, missing PF_R)",
            ph.p_offset, ph.p_filesz, ph.p_vaddr, ph.p_flags
        );
    }
    Ok(())
}

fn push_file_range_mapped_vaddrs(
    phdrs: &[Elf64Phdr],
    file_start: u64,
    file_end: u64,
    label: &'static str,
    out: &mut Vec<LoaderMetadataRange>,
) -> Result<(), PccElfError> {
    if file_start >= file_end { return Ok(()); }
    for ph in phdrs {
        if ph.p_type != PT_LOAD { continue; }
        let seg_file_end = ph.p_offset.checked_add(ph.p_filesz)
            .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD p_offset+p_filesz overflow"))?;
        let (mapoff, mapstart) = (ph.p_offset & !ELF_PAGE_MASK, ph.p_vaddr & !ELF_PAGE_MASK);
        let (ov_start, ov_end) = (file_start.max(mapoff), file_end.min(seg_file_end));
        if ov_start < ov_end {
            let v_start = mapstart.checked_add(ov_start.saturating_sub(mapoff)).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "mapped header vaddr overflow"))?;
            let v_end = mapstart.checked_add(ov_end.saturating_sub(mapoff)).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "mapped header vaddr overflow"))?;
            if let Some(span) = VaddrInterval::new(v_start, v_end) {
                out.push(LoaderMetadataRange { label, span });
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RelativePrefixCheck { count: u64, error_code: &'static str, tag_name: &'static str }

#[derive(Clone, Copy, Debug)]
enum RelocTablePolicy<'a> {
    DynamicSelfContained(&'a DynamicRelocDestPolicy),
    Relocatable,
}

#[derive(Clone, Copy, Debug)]
struct RelocTableScanCtx<'a> {
    symtab: Option<&'a Elf64ShdrFull<'a>>,
    fn_overlap: Option<(u64, u64)>,
    policy: RelocTablePolicy<'a>,
    relative_prefix: Option<RelativePrefixCheck>,
}

fn scan_reloc_table(
    table_bytes: &[u8],
    entsize: usize,
    expected_entsize: usize,
    ctx: RelocTableScanCtx<'_>,
    reloc_budget: &mut RelocScanBudget,
    label: &str,
) -> Result<(), PccElfError> {
    let RelocTableScanCtx { symtab, fn_overlap, policy, relative_prefix } = ctx;
    ensure_elf!(
        entsize == expected_entsize && table_bytes.len().is_multiple_of(expected_entsize),
        "E_PCC_ELF_BAD_RELOC_STRIDE",
        "invalid relocation table `{label}` geometry (size={}, entsize={entsize}, required exact ABI stride={expected_entsize})",
        table_bytes.len()
    );
    let count = table_bytes.len().checked_div(expected_entsize).ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", format!("zero relocation stride for `{label}`")))?;
    let rel_prefix = match relative_prefix {
        Some(RelativePrefixCheck { count: prefix_count, error_code, tag_name }) if prefix_count > 0 => {
            let prefix_usize = usize::try_from(prefix_count)
                .map_err(|_| elf_err(error_code, format!("{tag_name} ({prefix_count}) overflows entry count for `{label}` ({count} entries)")))?;
            ensure_elf!(prefix_usize <= count, error_code, "{tag_name} ({prefix_usize}) exceeds `{label}` entry count ({count})");
            Some((prefix_usize, error_code, tag_name))
        }
        Some(RelativePrefixCheck { count: _, error_code: _, tag_name: _ }) | None => None,
    };
    reloc_budget.charge(count, expected_entsize, label)?;
    if table_bytes.is_empty() { return Ok(()); }
    for i in 0..count {
        let base = i.saturating_mul(expected_entsize);
        let r_offset = read_u64_le(table_bytes, base)
            .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("truncated relocation entry {i} r_offset in `{label}`")))?;
        let r_info = read_u64_le(table_bytes, base.saturating_add(8))
            .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("truncated relocation entry {i} r_info in `{label}`")))?;
        let rb = r_info.to_le_bytes();
        let (r_type, r_sym) = (u32::from_le_bytes([rb[0], rb[1], rb[2], rb[3]]), u32::from_le_bytes([rb[4], rb[5], rb[6], rb[7]]));
        if let Some((prefix_len, error_code, tag_name)) = rel_prefix {
            ensure_elf!(i >= prefix_len || r_type == R_X86_64_RELATIVE, error_code, "{tag_name} prefix entry {i} (of {prefix_len}) in `{label}` at r_offset=0x{r_offset:x} has r_type={r_type} (expected R_X86_64_RELATIVE={R_X86_64_RELATIVE})");
        }
        let write_width = classify_x86_64_reloc_type(r_type, r_offset, label)?;
        if matches!(policy, RelocTablePolicy::Relocatable) && reloc_type_references_symbol(r_type) {
            validate_reloc_referenced_symbol(symtab, r_sym, r_type, r_offset, label)?;
        }
        let r_end = r_offset.checked_add(write_width)
            .ok_or_else(|| elf_err("E_PCC_ELF_RELOC_OVERFLOW", format!("relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, width={write_width}) overflows 64-bit write interval")))?;
        if let Some((fn_start, fn_end)) = fn_overlap {
            ensure_elf!(!reloc_write_interval_overlaps_fn(r_offset, r_end, write_width, fn_start, fn_end), "E_PCC_RELOC_IN_FUNC", "relocation in `{label}` write interval [0x{r_offset:x}, 0x{r_end:x}) (r_type={r_type}, width={write_width}) overlaps certified function range [0x{fn_start:x}, 0x{fn_end:x})");
        }
        if let RelocTablePolicy::DynamicSelfContained(dest_policy) = policy {
            ensure_elf!(matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE) && r_sym == 0, "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN", "dynamic relocation in `{label}` at r_offset=0x{r_offset:x} (r_type={r_type}, r_sym={r_sym}) is forbidden in self-contained certified dynamic carriers");
            if let Some(write_span) = VaddrInterval::new(r_offset, r_end) {
                dest_policy.check_write_interval(write_span, r_type, label)?;
            }
        }
    }
    Ok(())
}

/// Extracts the exact raw `.text` machine bytes for symbol `fn_name` directly from an ELF64
/// shared library / executable / relocatable object using full loader-view validation.
///
/// For `ET_DYN`/`ET_EXEC` ELFs:
/// - Rejects any `W+X` `PT_LOAD` segment (`E_PCC_WX_SEGMENT`)
/// - Rejects `DT_TEXTREL` / `DF_TEXTREL` (`E_PCC_TEXTREL_FORBIDDEN`)
/// - Rejects non-zero `DT_INIT` / `DT_INIT_ARRAYSZ` / `DT_PREINIT_ARRAYSZ` and any non-empty
///   `.init_array` / `.preinit_array` / `.init` section (`E_PCC_UNVERIFIED_INIT_ARRAY`)
/// - Resolves `<fn_name>` via `.dynsym` (`E_PCC_DYNSYM_MISSING`), rejecting duplicates
///   (`E_PCC_DUPLICATE_SYMBOL`), `STT_GNU_IFUNC` (`E_PCC_IFUNC_FORBIDDEN`), and `STB_WEAK`
///   (`E_PCC_WEAK_SYMBOL_FORBIDDEN`)
/// - Maps `[st_value, st_value + st_size)` through the executable `PT_LOAD` (`PF_X`) segment,
///   cross-checks `.symtab` and `.text` section header bytes & file offsets (`E_PCC_LOADER_VIEW_MISMATCH`)
/// - Scans ALL `SHT_RELA`/`SHT_REL` sections and `PT_DYNAMIC` relocation tables rejecting any
///   relocation targeting the certified function range (`E_PCC_RELOC_IN_FUNC`)
pub fn extract_elf_symbol_text(
    elf_bytes: &[u8],
    fn_name: &str,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_with_max_bytes(elf_bytes, fn_name, MAX_PCC_TEXT_BYTES)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ElfSymbolExtractionPolicy {
    /// Accept `ET_DYN`/`ET_EXEC` via loader-view `PT_LOAD`+`PT_DYNAMIC` OR `ET_REL` via `.symtab`.
    AllowRelocatable,
    /// Strict loader-view-only extraction (`ET_DYN`/`ET_EXEC` via `PT_LOAD`+`PT_DYNAMIC` ONLY;
    /// `ET_REL` is rejected fail-closed with `E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW`).
    LoaderViewOnly,
}

/// Zero-trust loader-view ELF64 `.text` extractor with an explicit upper bound `max_text_bytes`
/// (enforcing all W^X, `PT_LOAD`, `PT_DYNAMIC`, `DT_NEEDED`, `PT_TLS`, `PT_GNU_STACK`,
/// `.dynsym == DT_SYMTAB`, `.symtab`/`.text` cross-check, and relocation-overlap invariants).
pub fn extract_elf_symbol_text_with_max_bytes(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(
        elf_bytes,
        fn_name,
        max_text_bytes,
        ElfSymbolExtractionPolicy::AllowRelocatable,
    )
}

/// Strict loader-view-only ELF64 `.text` extractor for `DynamicSymbol` / `PT_LOAD` provenance
/// (R14 P1 #3).
///
/// Rejects `ET_REL` relocatable objects fail-closed with `E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW`
/// so a section-relative `.symtab` offset can NEVER be reported as a loaded executable `vaddr`
/// under `DynamicSymbol` / `PT_LOAD` provenance.
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(
        elf_bytes,
        fn_name,
        max_text_bytes,
        ElfSymbolExtractionPolicy::LoaderViewOnly,
    )
}

fn validate_symbol_size(fn_name: &str, st_size: u64, max_text_bytes: usize) -> Result<(), PccElfError> {
    ensure_elf!(st_size != 0, "E_PCC_SYMBOL_EMPTY", "symbol `{fn_name}` has st_size == 0 (empty machine code)");
    ensure_elf!(st_size <= max_text_bytes as u64, "E_PCC_TEXT_TOO_LARGE", "symbol `{fn_name}` size {st_size} exceeds maximum allowed {max_text_bytes} bytes");
    Ok(())
}

fn validate_text_section(sec: &Elf64ShdrFull<'_>, fn_name: &str) -> Result<(), PccElfError> {
    let is_text_name = sec.name == ".text" || sec.name.starts_with(".text.");
    ensure_elf!(
        sec.sh_type != SHT_NOBITS && (sec.sh_flags & SHF_EXECINSTR) != 0 && is_text_name,
        "E_PCC_SYMBOL_NOT_TEXT",
        "symbol `{fn_name}` is in section `{}` (type={}, flags=0x{:x}), not executable `.text`",
        sec.name, sec.sh_type, sec.sh_flags
    );
    Ok(())
}

fn scan_section_reloc(
    elf: &Elf64Parsed<'_>,
    rsec: &Elf64ShdrFull<'_>,
    fn_overlap: Option<(u64, u64)>,
    policy: RelocTablePolicy<'_>,
    reloc_budget: &mut RelocScanBudget,
) -> Result<(), PccElfError> {
    let expected = match rsec.sh_type {
        SHT_RELA => ELF64_RELA_SIZE,
        SHT_REL => ELF64_REL_SIZE,
        _ => return Ok(()),
    };
    let ent = usize::try_from(rsec.sh_entsize).map_err(|_| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", format!("section `{}` sh_entsize {} overflows usize", rsec.name, rsec.sh_entsize)))?;
    let linked_symtab = elf.sections.get(rsec.sh_link as usize)
        .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
    scan_reloc_table(
        rsec.data, ent, expected,
        RelocTableScanCtx { symtab: linked_symtab, fn_overlap, policy, relative_prefix: None },
        reloc_budget, rsec.name,
    )
}

fn build_extracted_symbol_text(
    fn_name: &str,
    section_name: &str,
    section_index: usize,
    file_offset: u64,
    vaddr: u64,
    raw_bytes: &[u8],
) -> ExtractedSymbolText {
    let bytes = raw_bytes.to_vec();
    let hex = bytes_to_hex(&bytes);
    let blake3 = hash_pcc_text_bytes(&bytes);
    ExtractedSymbolText {
        fn_name: fn_name.to_string(), section_name: section_name.to_string(),
        section_index, file_offset, vaddr, bytes, hex, blake3,
    }
}

fn extract_elf_symbol_text_impl(
    elf_bytes: &[u8],
    fn_name: &str,
    max_text_bytes: usize,
    policy: ElfSymbolExtractionPolicy,
) -> Result<ExtractedSymbolText, PccElfError> {
    ensure_elf!(!fn_name.trim().is_empty(), "E_PCC_INVALID_FN", "symbol name must be non-empty");
    let elf = parse_elf64_full(elf_bytes)?;
    ensure_elf!(elf.e_machine == EM_X86_64, "E_PCC_UNSUPPORTED_ARCH", "unsupported ELF machine {} (expected EM_X86_64={EM_X86_64})", elf.e_machine);
    ensure_elf!(matches!(elf.e_type, ET_REL | ET_EXEC | ET_DYN), "E_PCC_UNSUPPORTED_ELF_TYPE", "unsupported ELF e_type {} (expected ET_REL/ET_EXEC/ET_DYN)", elf.e_type);
    ensure_elf!(!(matches!(policy, ElfSymbolExtractionPolicy::LoaderViewOnly) && elf.e_type == ET_REL), "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW", "ET_REL relocatable object is forbidden for loader-view DynamicSymbol/PT_LOAD extraction (expected ET_DYN or ET_EXEC)");

    // 1. Validate Program Headers against closed PHDR allowlist + W^X + congruence + PT_GNU_STACK.
    let mut load_ranges: Vec<(usize, u64, u64, u64, u64)> = Vec::with_capacity(elf.phdrs.len());
    let (mut exec_load_count, mut gnu_stack_count, mut has_pt_dynamic) = (0usize, 0usize, false);
    for (idx, ph) in elf.phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                ensure_elf!((ph.p_flags & (PF_W | PF_X)) != (PF_W | PF_X), "E_PCC_WX_SEGMENT", "PT_LOAD segment {idx} (vaddr=0x{:x}) has forbidden W+X flags (0x{:x})", ph.p_vaddr, ph.p_flags);
                ensure_elf!(ph.p_filesz <= ph.p_memsz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD segment {idx} has p_filesz ({}) > p_memsz ({})", ph.p_filesz, ph.p_memsz);
                ensure_elf!(ph.p_memsz != 0, "E_PCC_ELF_EMPTY_PT_LOAD", "PT_LOAD segment {idx} (vaddr=0x{:x}, offset=0x{:x}) has forbidden zero p_memsz", ph.p_vaddr, ph.p_offset);
                let seg_end = ph.p_vaddr.checked_add(ph.p_memsz)
                    .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD segment {idx} vaddr+memsz overflow")))?;
                ensure_elf!((ph.p_offset & ELF_PAGE_MASK) == (ph.p_vaddr & ELF_PAGE_MASK), "E_PCC_ELF_PAGE_CONGRUENCE", "PT_LOAD segment {idx} violates 4 KiB page congruence: p_offset=0x{:x} != p_vaddr=0x{:x} (mod 0x{:x})", ph.p_offset, ph.p_vaddr, ELF_PAGE_SIZE);
                if ph.p_align > 1 {
                    ensure_elf!(ph.p_align.is_power_of_two(), "E_PCC_ELF_PAGE_CONGRUENCE", "PT_LOAD segment {idx} has non-power-of-two p_align=0x{:x}", ph.p_align);
                    ensure_elf!(ph.p_offset.checked_rem(ph.p_align) == ph.p_vaddr.checked_rem(ph.p_align), "E_PCC_ELF_PAGE_CONGRUENCE", "PT_LOAD segment {idx} violates p_align=0x{:x} congruence: p_offset=0x{:x} != p_vaddr=0x{:x}", ph.p_align, ph.p_offset, ph.p_vaddr);
                }
                let page_start = ph.p_vaddr & !ELF_PAGE_MASK;
                let page_end = seg_end.checked_add(ELF_PAGE_MASK).map(|v| v & !ELF_PAGE_MASK)
                    .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD segment {idx} page-rounded end overflow (vaddr=0x{:x}, memsz=0x{:x})", ph.p_vaddr, ph.p_memsz)))?;
                load_ranges.push((idx, ph.p_vaddr, seg_end, page_start, page_end));
                if (ph.p_flags & PF_X) != 0 { exec_load_count = exec_load_count.saturating_add(1); }
            }
            PT_NULL => {}
            PT_DYNAMIC => { has_pt_dynamic = true; }
            PT_GNU_STACK if (ph.p_flags & PF_X) == 0 => { gnu_stack_count = gnu_stack_count.saturating_add(1); }
            PT_GNU_STACK => bail_elf!("E_PCC_EXEC_STACK_FORBIDDEN", "PT_GNU_STACK segment {idx} has forbidden executable stack flag PF_X (flags=0x{:x})", ph.p_flags),
            PT_TLS => bail_elf!("E_PCC_TLS_FORBIDDEN", "ELF contains forbidden PT_TLS segment {idx}"),
            PT_INTERP => bail_elf!("E_PCC_ELF_INTERP_FORBIDDEN", "ELF contains forbidden PT_INTERP program header {idx}"),
            PT_PHDR | PT_NOTE | PT_GNU_EH_FRAME | PT_GNU_PROPERTY | PT_GNU_RELRO => {
                bail_elf!("E_PCC_ELF_UNSUPPORTED_PHDR", "ELF contains unsupported/forbidden program header {idx} (p_type=0x{:x})", ph.p_type);
            }
            other => {
                bail_elf!("E_PCC_ELF_UNSUPPORTED_PHDR", "ELF contains unsupported/non-allowlisted program header {idx} (p_type=0x{other:x})");
            }
        }
    }
    if elf.e_type == ET_DYN || has_pt_dynamic {
        ensure_elf!(gnu_stack_count != 0, "E_PCC_MISSING_NONEXEC_STACK", "dynamic ELF64 carrier is missing required non-executable PT_GNU_STACK program header");
    }
    ensure_elf!(gnu_stack_count <= 1, "E_PCC_DUPLICATE_GNU_STACK", "ELF64 contains {gnu_stack_count} PT_GNU_STACK program headers (at most 1 non-executable PT_GNU_STACK allowed)");

    // Delegate authoritative PT_LOAD geometry/order/overlap checks to Verus-verified `noble_pcc_core`.
    let pt_load_entries = collect_pt_load_entries(&elf.phdrs);
    if let Err(core_err) = core_validate_pt_load_geometry(&pt_load_entries, elf_bytes.len() as u64) {
        return Err(match core_err {
            ElfCoreError::SegmentWxViolation => elf_err("E_PCC_WX_SEGMENT", "PT_LOAD segment has forbidden W+X flags"),
            ElfCoreError::SegmentFileszExceedsMemsz => elf_err("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD segment has p_filesz > p_memsz"),
            ElfCoreError::SegmentFileOutOfBounds => elf_err("E_PCC_NOT_ELF64", "PT_LOAD segment file range exceeds ELF file bounds"),
            ElfCoreError::SegmentVaddrOverflow | ElfCoreError::SegmentPaddrOverflow => {
                elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD segment address range overflow: {core_err:?}"))
            }
            ElfCoreError::SegmentUnsortedOrPageOverlap => {
                for w in load_ranges.windows(2) {
                    let ((pi, ps, _, _, _), (ci, cs, _, _, _)) = (w[0], w[1]);
                    ensure_elf!(cs >= ps, "E_PCC_ELF_PT_LOAD_UNORDERED", "PT_LOAD segment {ci} (p_vaddr=0x{cs:x}) appears out of ascending order after PT_LOAD segment {pi} (p_vaddr=0x{ps:x})");
                }
                for w in load_ranges.windows(2) {
                    let ((pi, ps, pe, _, _), (ci, cs, ce, _, _)) = (w[0], w[1]);
                    ensure_elf!(pe <= cs, "E_PCC_OVERLAPPING_PT_LOAD", "PT_LOAD segment {ci} [0x{cs:x}, 0x{ce:x}) overlaps PT_LOAD segment {pi} [0x{ps:x}, 0x{pe:x})");
                }
                for w in load_ranges.windows(2) {
                    let ((pi, ps, pe, pps, ppe), (ci, cs, ce, cps, cpe)) = (w[0], w[1]);
                    ensure_elf!(ppe <= cps, "E_PCC_ELF_PAGE_OVERLAP", "PT_LOAD segment {ci} page-rounded range [0x{cps:x}, 0x{cpe:x}) (vaddr [0x{cs:x}, 0x{ce:x})) overlaps PT_LOAD segment {pi} page-rounded range [0x{pps:x}, 0x{ppe:x}) (vaddr [0x{ps:x}, 0x{pe:x}))");
                }
                elf_err("E_PCC_OVERLAPPING_PT_LOAD", "PT_LOAD segments are unsorted or overlap at byte/page granularity")
            }
            other => elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD geometry validation failed: {other:?}")),
        });
    }
    ensure_elf!(exec_load_count <= 1, "E_PCC_MULTIPLE_EXEC_SEGMENTS", "ELF contains {exec_load_count} executable (PF_X) PT_LOAD segments (at most 1 allowed)");
    if matches!(elf.e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(exec_load_count == 1, "E_PCC_LOADER_VIEW_MISMATCH", "ET_DYN/ET_EXEC ELF64 must contain exactly one executable (PF_X) PT_LOAD segment");
        return extract_loader_view_symbol_text(elf_bytes, &elf, fn_name, max_text_bytes);
    }
    extract_relocatable_symbol_text(&elf, fn_name, max_text_bytes)
}

fn extract_loader_view_symbol_text(
    elf_bytes: &[u8],
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    let lvm = |msg: &str| elf_err("E_PCC_LOADER_VIEW_MISMATCH", msg);
    ensure_elf!(!elf.phdrs.is_empty(), "E_PCC_LOADER_VIEW_MISMATCH", "ET_DYN/ET_EXEC ELF64 is missing Program Headers (PT_LOAD)");

    // 2. Reject any non-empty initializer/finalizer sections, SHT_RELR, and GNU version sections.
    for sec in &elf.sections {
        if sec.sh_size > 0 {
            ensure_elf!(
                !(matches!(sec.name, ".init_array" | ".preinit_array" | ".init") || matches!(sec.sh_type, SHT_INIT_ARRAY | SHT_PREINIT_ARRAY)),
                "E_PCC_UNVERIFIED_INIT_ARRAY",
                "ELF contains forbidden non-empty initializer section `{}` (type={}, size={})", sec.name, sec.sh_type, sec.sh_size
            );
            ensure_elf!(
                !(matches!(sec.name, ".fini_array" | ".fini") || sec.sh_type == SHT_FINI_ARRAY),
                "E_PCC_UNVERIFIED_FINI_ARRAY",
                "ELF contains forbidden non-empty finalizer section `{}` (type={}, size={})", sec.name, sec.sh_type, sec.sh_size
            );
        }
        ensure_elf!(sec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "ELF contains forbidden SHT_RELR packed relocation section `{}` (size={})", sec.name, sec.sh_size);
        ensure_elf!(
            !matches!(sec.sh_type, SHT_GNU_VERSYM | SHT_GNU_VERDEF | SHT_GNU_VERNEED),
            "E_PCC_ELF_UNSUPPORTED_VERSION_META",
            "ELF contains forbidden GNU symbol versioning section `{}` (type=0x{:x}, size={})", sec.name, sec.sh_type, sec.sh_size
        );
    }

    // 3. Require exact ONE `PT_DYNAMIC`, verify mapped-byte equality, and scan entries.
    let mut pt_dynamic_phdr: Option<&Elf64Phdr> = None;
    for ph in elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC) {
        ensure_elf!(pt_dynamic_phdr.is_none(), "E_PCC_ELF_MULTIPLE_PT_DYNAMIC", "ELF contains multiple PT_DYNAMIC program headers (at most 1 allowed)");
        pt_dynamic_phdr = Some(ph);
    }
    let dyn_ph = pt_dynamic_phdr.ok_or_else(|| lvm("ET_DYN/ET_EXEC ELF64 is missing required PT_DYNAMIC program header"))?;
    ensure_elf!(dyn_ph.p_memsz == dyn_ph.p_filesz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC has p_memsz ({}) != p_filesz ({})", dyn_ph.p_memsz, dyn_ph.p_filesz);
    let off = usize::try_from(dyn_ph.p_offset).map_err(|_| lvm("PT_DYNAMIC offset overflow"))?;
    let sz = usize::try_from(dyn_ph.p_filesz).map_err(|_| lvm("PT_DYNAMIC filesz overflow"))?;
    let dyn_end = off.checked_add(sz).ok_or_else(|| lvm("PT_DYNAMIC file range overflow"))?;
    let dyn_slice = elf_bytes.get(off..dyn_end).ok_or_else(|| lvm("PT_DYNAMIC out of file bounds"))?;
    let mapped_dyn_slice = vaddr_range_to_readable_file_slice(elf_bytes, &elf.phdrs, dyn_ph.p_vaddr, dyn_ph.p_filesz, "PT_DYNAMIC", || {
        elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_DYNAMIC range [0x{:x}, 0x{:x}) is not mapped by any PT_LOAD segment", dyn_ph.p_vaddr, dyn_ph.p_vaddr.saturating_add(dyn_ph.p_filesz)))
    })?;
    ensure_elf!(mapped_dyn_slice == dyn_slice, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD mapped bytes at PT_DYNAMIC p_vaddr disagree with PT_DYNAMIC file slice");
    let dyn_info = scan_dynamic_entries(dyn_slice)?;
    for sec in elf.sections.iter().filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty()) {
        let _ = scan_dynamic_entries(sec.data)?;
    }

    // 4. Resolve `<fn_name>` strictly via `.dynsym` + `DT_SYMTAB`/`DT_STRTAB`/`DT_HASH`/`DT_GNU_HASH`.
    let dynsym = elf.sections.iter().find(|s| s.sh_type == SHT_DYNSYM)
        .ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", "ET_DYN/ET_EXEC ELF64 is missing `.dynsym` (SHT_DYNSYM)"))?;
    let dt_symtab = dyn_info.dt_symtab.ok_or_else(|| lvm("PT_DYNAMIC is missing required DT_SYMTAB entry"))?;
    let dt_syment = dyn_info.dt_syment.ok_or_else(|| elf_err("E_PCC_ELF_MISSING_DT_SYMENT", format!("PT_DYNAMIC specifies DT_SYMTAB (0x{dt_symtab:x}) without required DT_SYMENT (expected {ELF64_SYM_SIZE})")))?;
    ensure_elf!(dt_syment == ELF64_SYM_SIZE as u64, "E_PCC_ELF_BAD_SYM_STRIDE", "PT_DYNAMIC sets noncanonical DT_SYMENT={dt_syment} (expected exact ABI size {ELF64_SYM_SIZE})");
    let dt_strtab = dyn_info.dt_strtab.ok_or_else(|| lvm("PT_DYNAMIC is missing required DT_STRTAB entry"))?;
    let dt_strsz = dyn_info.dt_strsz.filter(|&s| s > 0)
        .ok_or_else(|| elf_err("E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "PT_DYNAMIC is missing required positive DT_STRSZ entry"))?;
    ensure_elf!(dynsym.sh_addr == dt_symtab, "E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB (0x{dt_symtab:x}) disagrees with .dynsym sh_addr (0x{:x})", dynsym.sh_addr);
    let dynstr = elf.sections.get(dynsym.sh_link as usize)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!(".dynsym sh_link ({}) out of bounds when cross-checking DT_STRTAB", dynsym.sh_link)))?;
    ensure_elf!(dynstr.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", ".dynsym linked string table `{}` has sh_type {} (expected SHT_STRTAB={SHT_STRTAB})", dynstr.name, dynstr.sh_type);
    ensure_elf!(dynstr.sh_addr == dt_strtab, "E_PCC_LOADER_VIEW_MISMATCH", "DT_STRTAB (0x{dt_strtab:x}) disagrees with .dynstr sh_addr (0x{:x})", dynstr.sh_addr);
    ensure_elf!(dynstr.sh_size == dt_strsz, "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "DT_STRSZ ({dt_strsz}) disagrees with .dynstr sh_size ({})", dynstr.sh_size);
    for sec in elf.sections.iter().filter(|s| s.name == ".dynstr") {
        ensure_elf!(sec.sh_addr == dt_strtab && sec.sh_size == dt_strsz, "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "section `.dynstr` [0x{:x}, +0x{:x}) disagrees with DT_STRTAB/DT_STRSZ [0x{dt_strtab:x}, +0x{dt_strsz:x})", sec.sh_addr, sec.sh_size);
    }

    let dynsym_entsize = validate_symtab_stride(dynsym, ".dynsym")?;
    let dynsym_count = dynsym.data.len().checked_div(dynsym_entsize).ok_or_else(|| elf_err("E_PCC_ELF_BAD_SYMTAB", "zero .dynsym entsize"))? as u64;
    let pt_dynsym = vaddr_range_to_readable_file_slice(elf_bytes, &elf.phdrs, dt_symtab, dynsym.sh_size, "DT_SYMTAB", || lvm("DT_SYMTAB range is not mapped by PT_LOAD"))?;
    ensure_elf!(pt_dynsym == dynsym.data, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD bytes at DT_SYMTAB disagree with .dynsym section bytes");
    let mapped_dynstr = vaddr_range_to_readable_file_slice(elf_bytes, &elf.phdrs, dt_strtab, dt_strsz, "DT_STRTAB", || {
        elf_err("E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", format!("DT_STRTAB/DT_STRSZ range [0x{dt_strtab:x}, +0x{dt_strsz:x}) is not mapped by PT_LOAD"))
    })?;
    ensure_elf!(mapped_dynstr == dynstr.data, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD bytes at DT_STRTAB disagree with .dynstr section bytes");

    let validated_hashes = validate_dynsym_hash_tables(elf_bytes, &elf.phdrs, &dyn_info, dt_symtab, dynsym_count)?;
    let validated_dynstr = IndexedStrtab::new(mapped_dynstr);
    let mut symtab_budget = SymtabScanBudget::new(elf.file_len);

    let dyn_sym = find_symbol_in_table(elf, dynsym, fn_name, ".dynsym", SymbolTableStrtab::StrictMappedDynstr(&validated_dynstr), &mut symtab_budget)?
        .ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", format!("defined symbol `{fn_name}` not found in `.dynsym`")))?;
    validate_exported_func_symbol(&dyn_sym, fn_name, ".dynsym", SymbolAddressMode::LoadedVirtualAddress)?;
    validated_hashes.verify_lookup_agreement(dynsym, &validated_dynstr, fn_name, dyn_sym.sym_idx)?;
    validate_symbol_size(fn_name, dyn_sym.st_size, max_text_bytes)?;

    let fn_start = dyn_sym.st_value;
    let fn_end = fn_start.checked_add(dyn_sym.st_size).ok_or_else(|| lvm("symbol vaddr+size overflow"))?;

    // 5. Map `[st_value, st_value + st_size)` through executable `PT_LOAD` (`PF_X && !PF_W`).
    let fn_page_start = fn_start & !ELF_PAGE_MASK;
    let fn_page_end = fn_end.checked_add(ELF_PAGE_MASK).map(|v| v & !ELF_PAGE_MASK).ok_or_else(|| lvm("symbol page-rounded end overflow"))?;
    let pt_loads = collect_pt_load_entries(&elf.phdrs);
    let exec_phdr = match core_find_containing_pt_load(&pt_loads, fn_start, dyn_sym.st_size, PF_X, PF_W) {
        Ok(idx) => {
            let seg = pt_loads[idx];
            let seg_file_end = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| lvm("PT_LOAD vaddr+filesz overflow"))?;
            ensure_elf!(fn_start >= seg.p_vaddr && fn_end <= seg_file_end, "E_PCC_LOADER_VIEW_MISMATCH", "symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x}) exceeds executable PT_LOAD file range [0x{:x}, 0x{seg_file_end:x})", seg.p_vaddr);
            seg
        }
        Err(ElfCoreError::VaddrRangeOverflow) => return Err(lvm("symbol vaddr+size overflow")),
        Err(ElfCoreError::SegmentFlagsMismatch) => bail_elf!("E_PCC_LOADER_VIEW_MISMATCH", "symbol `{fn_name}` resides in non-executable or W+X PT_LOAD segment"),
        Err(_) => {
            let page_hits = pt_loads.iter().filter(|seg| {
                let seg_mem_end = seg.p_vaddr.saturating_add(seg.p_memsz.max(seg.p_filesz));
                let seg_ps = seg.p_vaddr & !ELF_PAGE_MASK;
                let seg_pe = match seg_mem_end.checked_add(ELF_PAGE_MASK) { Some(v) => v & !ELF_PAGE_MASK, None => u64::MAX };
                (fn_start < seg_mem_end && fn_end > seg.p_vaddr) || (fn_page_start < seg_pe && fn_page_end > seg_ps)
            }).count();
            ensure_elf!(page_hits <= 1, "E_PCC_ELF_PAGE_OVERLAP", "symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x}) (pages [0x{fn_page_start:x}, 0x{fn_page_end:x})) overlaps multiple PT_LOAD segments");
            bail_elf!("E_PCC_LOADER_VIEW_MISMATCH", "symbol `{fn_name}` [0x{fn_start:x}, 0x{fn_end:x}) is not mapped by any executable PT_LOAD segment");
        }
    };

    let loader_file_off = exec_phdr.p_offset.checked_add(fn_start.saturating_sub(exec_phdr.p_vaddr)).ok_or_else(|| lvm("PT_LOAD file_offset overflow"))?;
    let loader_off_usize = usize::try_from(loader_file_off).map_err(|_| lvm("loader file offset overflows usize"))?;
    let size_usize = usize::try_from(dyn_sym.st_size).map_err(|_| lvm("symbol size overflows usize"))?;
    let loader_end_usize = loader_off_usize.checked_add(size_usize).ok_or_else(|| lvm("loader byte range overflow"))?;
    let loader_bytes = elf_bytes.get(loader_off_usize..loader_end_usize)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD slice [{loader_off_usize}..{loader_end_usize}) exceeds ELF file size {}", elf_bytes.len())))?;

    // 6. Cross-check `.symtab` against `.dynsym` and scan all symbol tables for IFUNC.
    let mut strtab_cache = StrtabIndexCache::new(elf.file_len);
    strtab_cache.insert_preindexed(dynstr, validated_dynstr)?;
    for sym_sec in &elf.sections {
        match sym_sec.sh_type {
            SHT_SYMTAB => {
                if let Some(static_sym) = find_symbol_in_table(elf, sym_sec, fn_name, sym_sec.name, SymbolTableStrtab::CachedSectionStrtab(&mut strtab_cache), &mut symtab_budget)? {
                    validate_exported_func_symbol(&static_sym, fn_name, sym_sec.name, SymbolAddressMode::LoadedVirtualAddress)?;
                    ensure_elf!(
                        static_sym.st_value == dyn_sym.st_value && static_sym.st_size == dyn_sym.st_size && static_sym.sec_idx == dyn_sym.sec_idx,
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        ".symtab disagrees with .dynsym for `{fn_name}` (.symtab=(sec={}, val=0x{:x}, sz={}) vs .dynsym=(sec={}, val=0x{:x}, sz={}))",
                        static_sym.sec_idx, static_sym.st_value, static_sym.st_size, dyn_sym.sec_idx, dyn_sym.st_value, dyn_sym.st_size
                    );
                }
            }
            SHT_DYNSYM if sym_sec.index != dynsym.index => {
                scan_symbol_table_for_ifunc(elf, sym_sec, sym_sec.name, &mut strtab_cache, &mut symtab_budget)?;
            }
            _ => {}
        }
    }

    // 7. Cross-check `.text` section header against `PT_LOAD` loader view.
    let sec = elf.sections.get(dyn_sym.sec_idx)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("symbol `{fn_name}` references out-of-bounds section {}", dyn_sym.sec_idx)))?;
    validate_text_section(sec, fn_name)?;
    let sec_rel_off_u64 = fn_start.checked_sub(sec.sh_addr)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("symbol `{fn_name}` vaddr 0x{fn_start:x} < section `{}` sh_addr 0x{:x}", sec.name, sec.sh_addr)))?;
    let sec_file_off = sec.sh_offset.checked_add(sec_rel_off_u64).ok_or_else(|| lvm("section file_offset overflow"))?;
    let sec_rel_off = usize::try_from(sec_rel_off_u64).map_err(|_| lvm("section relative offset overflow"))?;
    let sec_rel_end = sec_rel_off.checked_add(size_usize).ok_or_else(|| lvm("section slice range overflow"))?;
    let sec_bytes = sec.data.get(sec_rel_off..sec_rel_end)
        .ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("symbol `{fn_name}` range [{sec_rel_off}..{sec_rel_end}) exceeds section `{}` len {}", sec.name, sec.data.len())))?;
    ensure_elf!(sec_file_off == loader_file_off && sec_bytes == loader_bytes, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD loader view (file_off=0x{loader_file_off:x}) disagrees with `{}` section header (file_off=0x{sec_file_off:x}) for `{fn_name}`", sec.name);

    for other in elf.sections.iter().filter(|o| o.index != sec.index && o.sh_type != SHT_NOBITS && o.sh_size > 0 && (o.sh_flags & SHF_EXECINSTR) != 0) {
        let o_end = other.sh_addr.saturating_add(other.sh_size);
        ensure_elf!(!(fn_start < o_end && fn_end > other.sh_addr), "E_PCC_LOADER_VIEW_MISMATCH", "executable section `{}` overlaps certified symbol `{fn_name}` range [0x{fn_start:x}, 0x{fn_end:x})", other.name);
    }

    // 8. Reconcile `PT_DYNAMIC` perms, collect protected loader metadata, and scan ALL relocations.
    let fn_overlap = Some((fn_start, fn_end));
    let mut writable_nonexec_loads: Vec<VaddrInterval> = Vec::with_capacity(elf.phdrs.len());
    for ph in elf.phdrs.iter().filter(|p| p.p_type == PT_LOAD && (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0) {
        if let Some(span) = VaddrInterval::from_len(ph.p_vaddr, ph.p_memsz, "PT_LOAD")? {
            writable_nonexec_loads.push(span);
        }
    }
    let pt_dynamic_span = VaddrInterval::from_len(dyn_ph.p_vaddr, dyn_ph.p_memsz, "PT_DYNAMIC")?
        .ok_or_else(|| lvm("PT_DYNAMIC has empty virtual address span"))?;
    let containing_load = elf.phdrs.iter().find(|ph| {
        ph.p_type == PT_LOAD && ph.p_vaddr.checked_add(ph.p_memsz)
            .and_then(|end| VaddrInterval::new(ph.p_vaddr, end))
            .is_some_and(|seg| seg.contains(pt_dynamic_span))
    }).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_DYNAMIC [0x{:x}, 0x{:x}) is not wholly contained in a single PT_LOAD segment", pt_dynamic_span.start, pt_dynamic_span.end)))?;
    ensure_elf!(
        (dyn_ph.p_flags & PF_X) == 0 && (containing_load.p_flags & PF_X) == 0
            && (dyn_ph.p_flags & PF_R) != 0 && (containing_load.p_flags & PF_R) != 0
            && (dyn_ph.p_flags & PF_W) == (containing_load.p_flags & PF_W),
        "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
        "PT_DYNAMIC p_flags (0x{:x}) disagrees with containing PT_LOAD p_flags (0x{:x}): both must be readable (PF_R), non-executable (!PF_X), and agree on PF_W",
        dyn_ph.p_flags, containing_load.p_flags
    );

    let mut loader_metadata: Vec<LoaderMetadataRange> = Vec::with_capacity(elf.sections.len().saturating_add(16));
    let mut push_meta = |label: &'static str, addr: u64, len: u64| -> Result<(), PccElfError> {
        if let Some(span) = VaddrInterval::from_len(addr, len, label)? {
            loader_metadata.push(LoaderMetadataRange { label, span });
        }
        Ok(())
    };
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rela, dyn_info.dt_relasz) { push_meta("DT_RELA", addr, sz)?; }
    if let (Some(addr), Some(sz)) = (dyn_info.dt_rel, dyn_info.dt_relsz) { push_meta("DT_REL", addr, sz)?; }
    let dynsym_meta_len = dynsym_count.checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| lvm("DT_SYMTAB byte length overflow"))?;
    push_meta("DT_SYMTAB", dt_symtab, dynsym_meta_len)?;
    push_meta("DT_STRTAB", dt_strtab, dt_strsz)?;
    if let Some(sysv) = validated_hashes.sysv { push_meta("DT_HASH", sysv.vaddr, sysv.byte_len)?; }
    if let Some(gnu) = validated_hashes.gnu { push_meta("DT_GNU_HASH", gnu.vaddr, gnu.byte_len)?; }
    push_file_range_mapped_vaddrs(&elf.phdrs, 0, ELF64_EHDR_SIZE as u64, "Elf64_Ehdr", &mut loader_metadata)?;
    if elf.phdr_table_bytes > 0 {
        validate_mapped_phdr_table_readable(&elf.phdrs, elf.e_phoff, elf.phdr_table_bytes)?;
        let phdr_file_end = elf.e_phoff.checked_add(elf.phdr_table_bytes).ok_or_else(|| lvm("program header table file end overflow"))?;
        push_file_range_mapped_vaddrs(&elf.phdrs, elf.e_phoff, phdr_file_end, "Elf64_Phdr", &mut loader_metadata)?;
    }
    for rsec in elf.sections.iter().filter(|r| matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & SHF_ALLOC) != 0 && r.sh_size > 0) {
        let label = if rsec.sh_type == SHT_RELA { "SHT_RELA" } else { "SHT_REL" };
        if let Some(span) = VaddrInterval::from_len(rsec.sh_addr, rsec.sh_size, label)? {
            loader_metadata.push(LoaderMetadataRange { label, span });
        }
    }

    if let Some(fn_span) = VaddrInterval::new(fn_start, fn_end) {
        ensure_elf!(!pt_dynamic_span.overlaps(fn_span), "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA", "PT_DYNAMIC [0x{:x}, 0x{:x}) overlaps certified function `{fn_name}` [0x{:x}, 0x{:x})", pt_dynamic_span.start, pt_dynamic_span.end, fn_span.start, fn_span.end);
    }
    for meta in &loader_metadata {
        ensure_elf!(!pt_dynamic_span.overlaps(meta.span), "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA", "PT_DYNAMIC [0x{:x}, 0x{:x}) overlaps loader-consumed metadata `{}` [0x{:x}, 0x{:x})", pt_dynamic_span.start, pt_dynamic_span.end, meta.label, meta.span.start, meta.span.end);
    }
    loader_metadata.push(LoaderMetadataRange { label: "PT_DYNAMIC", span: pt_dynamic_span });

    let reloc_dest_policy = DynamicRelocDestPolicy::new(writable_nonexec_loads, loader_metadata);
    validate_dynamic_reloc_groups_and_counts(&dyn_info)?;
    let mut reloc_budget = RelocScanBudget::new(elf.file_len);
    for (addr_opt, sz_opt, ent_opt, cnt_opt, abi_sz, label, ent_tag, cnt_tag, cnt_err) in [
        (dyn_info.dt_rela, dyn_info.dt_relasz, dyn_info.dt_relaent, dyn_info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "DT_RELAENT", "DT_RELACOUNT", "E_PCC_ELF_BAD_RELACOUNT"),
        (dyn_info.dt_rel, dyn_info.dt_relsz, dyn_info.dt_relent, dyn_info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "DT_RELENT", "DT_RELCOUNT", "E_PCC_ELF_BAD_RELCOUNT"),
    ] {
        if let (Some(addr), Some(sz)) = (addr_opt, sz_opt) {
            if sz > 0 {
                let ent_u64 = ent_opt.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", format!("PT_DYNAMIC {label} (size={sz}) is missing required {ent_tag} (expected {abi_sz})")))?;
                let ent = usize::try_from(ent_u64).map_err(|_| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", format!("PT_DYNAMIC {ent_tag} ({ent_u64}) overflows usize")))?;
                let slice = vaddr_range_to_readable_file_slice(elf_bytes, &elf.phdrs, addr, sz, label, || {
                    elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("{label} range not mapped by PT_LOAD"))
                })?;
                let relative_prefix = cnt_opt.map(|count| RelativePrefixCheck { count, error_code: cnt_err, tag_name: cnt_tag });
                scan_reloc_table(
                    slice, ent, abi_sz,
                    RelocTableScanCtx { symtab: Some(dynsym), fn_overlap, policy: RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy), relative_prefix },
                    &mut reloc_budget, label,
                )?;
            }
        }
    }
    for rsec in &elf.sections {
        scan_section_reloc(elf, rsec, fn_overlap, RelocTablePolicy::DynamicSelfContained(&reloc_dest_policy), &mut reloc_budget)?;
    }

    Ok(build_extracted_symbol_text(fn_name, sec.name, dyn_sym.sec_idx, loader_file_off, dyn_sym.st_value, loader_bytes))
}

fn extract_relocatable_symbol_text(
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    let symtab = elf.sections.iter().find(|s| s.sh_type == SHT_SYMTAB)
        .ok_or_else(|| elf_err("E_PCC_SYMTAB_MISSING", "ET_REL ELF64 has no .symtab symbol table"))?;
    let mut strtab_cache = StrtabIndexCache::new(elf.file_len);
    let mut symtab_budget = SymtabScanBudget::new(elf.file_len);
    let sym = find_symbol_in_table(elf, symtab, fn_name, ".symtab", SymbolTableStrtab::CachedSectionStrtab(&mut strtab_cache), &mut symtab_budget)?
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_MISSING", format!("defined symbol `{fn_name}` not found in ELF .symtab")))?;
    validate_exported_func_symbol(&sym, fn_name, ".symtab", SymbolAddressMode::RelocatableSectionOffset)?;
    for sym_sec in elf.sections.iter().filter(|s| matches!(s.sh_type, SHT_SYMTAB | SHT_DYNSYM) && s.index != symtab.index) {
        scan_symbol_table_for_ifunc(elf, sym_sec, sym_sec.name, &mut strtab_cache, &mut symtab_budget)?;
    }

    validate_symbol_size(fn_name, sym.st_size, max_text_bytes)?;
    let sec = elf.sections.get(sym.sec_idx)
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_INVALID_SECTION", format!("symbol `{fn_name}` references out-of-bounds section {}", sym.sec_idx)))?;
    validate_text_section(sec, fn_name)?;

    let rel_off = usize::try_from(sym.st_value).map_err(|_| elf_err("E_PCC_SYMBOL_OOB", "symbol offset overflows usize"))?;
    let size_usize = usize::try_from(sym.st_size).map_err(|_| elf_err("E_PCC_SYMBOL_OOB", "symbol size overflows usize"))?;
    let rel_end = rel_off.checked_add(size_usize).ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", "symbol range overflows usize"))?;
    let slice = sec.data.get(rel_off..rel_end)
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", format!("symbol `{fn_name}` range [{rel_off}..{rel_end}) exceeds section `{}` len {}", sec.name, sec.data.len())))?;

    let (fn_start, fn_end) = (sym.st_value, sym.st_value.saturating_add(sym.st_size));
    let mut reloc_budget = RelocScanBudget::new(elf.file_len);
    for rsec in &elf.sections {
        ensure_elf!(rsec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "ELF contains forbidden SHT_RELR packed relocation section `{}`", rsec.name);
        let fn_overlap = (rsec.sh_info as usize == sym.sec_idx).then_some((fn_start, fn_end));
        scan_section_reloc(elf, rsec, fn_overlap, RelocTablePolicy::Relocatable, &mut reloc_budget)?;
    }
    let file_offset = sec.sh_offset.checked_add(sym.st_value)
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", "symbol file_offset overflow"))?;
    Ok(build_extracted_symbol_text(fn_name, sec.name, sym.sec_idx, file_offset, sym.st_value, slice))
}


// ============================================================================
// Consumer-Owned Lean 4.35 Code Generation, Sandboxed Execution & Meta Audit
// ============================================================================


/// Renders raw `.text` machine bytes as a Lean `List UInt8` literal.
pub fn emit_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}


fn minimal_lean_env_path(lean_bin: &Path) -> String {
    lean_bin
        .parent()
        .map(|d| d.display().to_string())
        .unwrap_or_else(|| "/usr/bin:/bin".to_string())
}

#[cfg(unix)]
pub fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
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
pub fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

/// Applies a minimal scrubbed child environment before EVERY `lean` / `leanexport` /
/// `leanchecker-paranoid` / `nanoda_bin` spawn:
/// calls `cmd.env_clear()` (stripping `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`, etc.)
/// and sets ONLY minimal `PATH` (lean bin dir only), `HOME` (ephemeral/read-only),
/// `TMPDIR`, `LANG`, optional `LEAN_SYSROOT`, `LEAN_ABORT_ON_PANIC=1`, and optional `LEAN_PATH`.
pub fn apply_scrubbed_lean_env_with_paths(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    lean_path_dirs: &[&Path],
) {
    cmd.current_dir(cwd)
        .env_clear()
        .env("PATH", minimal_lean_env_path(lean_bin))
        .env("HOME", home)
        .env("TMPDIR", tmp)
        .env("LANG", "C.UTF-8")
        .env("LEAN_ABORT_ON_PANIC", "1");
    if let Some(sysroot) = lean_bin.parent().and_then(|p| p.parent()) {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if !lean_path_dirs.is_empty() {
        if let Ok(joined) = std::env::join_paths(lean_path_dirs.iter().copied()) {
            cmd.env("LEAN_PATH", joined);
        }
    }
}

/// Applies a minimal scrubbed child environment before EVERY `lean` spawn:
/// calls `cmd.env_clear()` (stripping `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`, etc.)
/// and sets ONLY minimal `PATH` (lean bin dir only), `HOME` (ephemeral/read-only),
/// `TMPDIR`, `LANG`, `LEAN_SYSROOT`, `LEAN_ABORT_ON_PANIC=1`, and optional `LEAN_PATH`.
pub fn apply_scrubbed_lean_env(
    cmd: &mut Command,
    lean_bin: &Path,
    cwd: &Path,
    home: &Path,
    tmp: &Path,
    olean_dir: Option<&Path>,
) {
    if let Some(dir) = olean_dir {
        apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[dir]);
    } else {
        apply_scrubbed_lean_env_with_paths(cmd, lean_bin, cwd, home, tmp, &[]);
    }
}
/// Pure safe Rust (`#![forbid(unsafe_code)]`, zero external deps) FIPS 180-4 SHA-256.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let compress = |state: &mut [u32; 8], block: &[u8; 64]| {
        let mut w = [0u32; 64];
        for (i, chunk) in block.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
        for i in 16usize..64 {
            let s0 = w[i.saturating_sub(15)].rotate_right(7) ^ w[i.saturating_sub(15)].rotate_right(18) ^ (w[i.saturating_sub(15)] >> 3);
            let s1 = w[i.saturating_sub(2)].rotate_right(17) ^ w[i.saturating_sub(2)].rotate_right(19) ^ (w[i.saturating_sub(2)] >> 10);
            w[i] = w[i.saturating_sub(16)]
                .wrapping_add(s0)
                .wrapping_add(w[i.saturating_sub(7)])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(hh);
    };

    let mut chunks = data.chunks_exact(64);
    for chunk in &mut chunks {
        let mut blk = [0u8; 64];
        blk.copy_from_slice(chunk);
        compress(&mut h, &blk);
    }

    let rem = chunks.remainder();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total_tail: usize = if rem.len().saturating_add(1).saturating_add(8) <= 64 { 64 } else { 128 };
    tail[total_tail.saturating_sub(8)..total_tail].copy_from_slice(&bit_len.to_be_bytes());
    let mut b0 = [0u8; 64];
    b0.copy_from_slice(&tail[0..64]);
    compress(&mut h, &b0);
    if total_tail == 128 {
        let mut b1 = [0u8; 64];
        b1.copy_from_slice(&tail[64..128]);
        compress(&mut h, &b1);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i.saturating_mul(4)..(i.saturating_add(1)).saturating_mul(4)].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String { bytes_to_hex(&sha256_bytes(data)) }

pub fn hash_file_blake3_hex(path: &Path) -> Result<String, PccElfError> {
    let mut f = fs::File::open(path).map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed opening `{}` for BLAKE3 verification: {e}", path.display())))?;
    let mut h = blake3::Hasher::new();
    h.update_reader(&mut f).map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed reading `{}` for BLAKE3 verification: {e}", path.display())))?;
    Ok(h.finalize().to_hex().to_string())
}

pub fn hash_file_sha256_hex(path: &Path) -> Result<String, PccElfError> {
    let bytes = fs::read(path)
        .map_err(|e| elf_err("E_PCC_LEAN_UNAVAILABLE", format!("failed reading `{}` for SHA-256 verification: {e}", path.display())))?;
    Ok(sha256_hex(&bytes))
}

pub fn normalize_hash_64_hex(raw: &str, flag_name: &str) -> Result<String, PccElfError> {
    let trimmed = raw.trim().to_ascii_lowercase();
    ensure_elf!(trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()), "E_USAGE", "invalid {flag_name} `{raw}` (expected 64 lowercase/uppercase hex characters)");
    Ok(trimmed)
}

/// Parses `--expected-olean-blake3 <ModA=hex,ModB=hex,...>` into a canonical map.
pub fn parse_expected_olean_blake3_csv(raw: &str) -> Result<BTreeMap<String, String>, PccElfError> {
    let mut entries = Vec::with_capacity(raw.split(',').count());
    for item in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let Some((mod_name, hex)) = item.split_once('=') else { bail_elf!("E_USAGE", "invalid --expected-olean-blake3 entry `{item}` (expected `<Module>=<64-hex>`)"); };
        let m = mod_name.trim();
        ensure_elf!(!m.is_empty() && m.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.'), "E_USAGE", "invalid module name `{m}` in --expected-olean-blake3");
        entries.push((m.to_string(), normalize_hash_64_hex(hex, "--expected-olean-blake3")?));
    }
    let map: BTreeMap<String, String> = entries.into_iter().collect();
    ensure_elf!(!map.is_empty(), "E_USAGE", "--expected-olean-blake3 requires at least one `<Module>=<64-hex>` pair");
    Ok(map)
}

/// Explicit shell-captured toolchain environment (FCIS: zero ambient `std::env` reads in core).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ToolchainSearchEnv {
    pub toolchain_dir: Option<PathBuf>,
    pub path_dirs: Vec<PathBuf>,
}

/// Resolves a pinned Lean 4.35 toolchain binary in strict precedence order:
/// explicit path -> `$NOBLE_TOOLCHAIN_DIR/bin/<tool>` -> sibling of `lean` -> `PATH` -> Nix fallback.
pub fn resolve_portable_tool_path(tool_name: &str, explicit: Option<&Path>, sibling_lean: Option<&Path>, env: &ToolchainSearchEnv) -> PathBuf {
    if let Some(p) = explicit.filter(|p| !p.as_os_str().is_empty() && !(tool_name == "lean" && *p == Path::new(PINNED_LEAN_435_BINARY_PATH))) {
        return p.to_path_buf();
    }
    if let Some(dir) = env.toolchain_dir.as_deref().filter(|d| !d.as_os_str().is_empty()) {
        return dir.join("bin").join(tool_name);
    }
    if let Some(sib) = sibling_lean.and_then(Path::parent).map(|d| d.join(tool_name)).filter(|p| p.symlink_metadata().is_ok()) {
        return sib;
    }
    if let Some(found) = env.path_dirs.iter().filter(|d| !d.as_os_str().is_empty()).map(|d| d.join(tool_name)).find(|p| p.symlink_metadata().is_ok()) {
        return found;
    }
    Path::new(PINNED_LEAN_435_STORE_PREFIX).join("bin").join(tool_name)
}

pub fn resolve_default_lean_bin(env: &ToolchainSearchEnv) -> PathBuf { resolve_portable_tool_path("lean", None, None, env) }

fn resolve_lean_executable_path(lean_bin: &Path, env: &ToolchainSearchEnv) -> Result<PathBuf, PccElfError> {
    let cand = resolve_portable_tool_path("lean", Some(lean_bin), None, env);
    ensure_elf!(cand.exists(), "E_PCC_LEAN_UNAVAILABLE", "Lean executable `{}` does not exist", cand.display());
    Ok(cand)
}

/// Verified Lean 4.35 toolchain closure (BLAKE3-primary + legacy SHA-256 compatibility).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLeanToolchain {
    pub lean_bin: PathBuf,
    pub lean_binary_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_path: Option<PathBuf>,
    pub libleanshared_blake3: String,
    pub libleanshared_sha256: String,
    pub libinit_shared_path: Option<PathBuf>,
    pub libinit_shared_blake3: String,
    pub libinit_shared_sha256: String,
    pub nix_store_anchored: bool,
}

/// Verified pinned independent Lean kernel replay tools (BLAKE3-primary + legacy SHA-256 compat).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedIndependentKernelTools {
    pub leanexport_bin: PathBuf,
    pub leanexport_blake3: String,
    pub leanexport_sha256: String,
    pub nanoda_bin: PathBuf,
    pub nanoda_blake3: String,
    pub nanoda_sha256: String,
    pub con_ron_bin: PathBuf,
    pub con_ron_blake3: String,
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_bin: PathBuf,
    pub leanchecker_paranoid_blake3: String,
    pub leanchecker_paranoid_sha256: String,
}

fn sibling_lean_lib_path(lean_bin: &Path, filename: &str) -> Option<PathBuf> {
    lean_bin.parent().and_then(|d| d.parent()).map(|p| p.join("lib").join("lean").join(filename))
}

fn verify_hygienic_relocated_tool_path(path: &Path, label: &str) -> Result<PathBuf, PccElfError> {
    ensure_elf!(!path.components().any(|c| matches!(c, std::path::Component::ParentDir)), "E_PCC_LEAN_UNANCHORED_PATH", "refusing {label} `{}` with `..`", path.display());
    let raw_meta = fs::symlink_metadata(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat {label} `{}`: {e}", path.display())))?;
    ensure_elf!(!raw_meta.file_type().is_symlink() && raw_meta.file_type().is_file(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-regular {label} `{}`", path.display());
    let abs = if path.is_absolute() { path.to_path_buf() } else {
        fs::canonicalize(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("canonicalize {label} `{}`: {e}", path.display())))?
    };
    let fmeta = fs::symlink_metadata(&abs).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat {label} `{}`: {e}", abs.display())))?;
    ensure_elf!(!fmeta.file_type().is_symlink() && fmeta.file_type().is_file(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-regular {label} `{}`", abs.display());
    #[cfg(unix)]
    {
        let euid = current_effective_uid()?;
        ensure_elf!((fmeta.mode() & 0o022) == 0 && (fmeta.uid() == 0 || fmeta.uid() == euid), "E_PCC_LEAN_UNANCHORED_PATH", "refusing writable/foreign {label} `{}` (mode=0o{:o})", abs.display(), fmeta.mode() & 0o7777);
        let strict_depth: usize = if label.ends_with(".so") { 3 } else { 2 };
        let (mut depth, mut cur) = (0usize, abs.parent());
        while let Some(dir) = cur {
            depth = depth.saturating_add(1);
            let dm = fs::symlink_metadata(dir).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("stat ancestor `{}` for {label}: {e}", dir.display())))?;
            ensure_elf!(!dm.file_type().is_symlink() && dm.file_type().is_dir(), "E_PCC_LEAN_UNANCHORED_PATH", "refusing symlink/non-dir ancestor `{}` for {label}", dir.display());
            let sticky_root_ok = depth > strict_depth && dm.uid() == 0 && (dm.mode() & 0o1000) != 0;
            ensure_elf!((dm.uid() == 0 || dm.uid() == euid) && ((dm.mode() & 0o022) == 0 || sticky_root_ok), "E_PCC_LEAN_UNANCHORED_PATH", "refusing writable/foreign dir `{}` (mode=0o{:o}) for {label}", dir.display(), dm.mode() & 0o7777);
            cur = dir.parent();
        }
    }
    Ok(abs)
}

/// Verifies immutable `/nix/store/` anchoring OR (for content-addressed pinned 4.35 tools)
/// strict non-symlink, regular-file, non-group/world-writable directory hygiene.
pub fn verify_nix_store_anchored_path(path: &Path, expected_prefix: &str, label: &str) -> Result<PathBuf, PccElfError> {
    if expected_prefix == PINNED_LEAN_435_STORE_PREFIX {
        if path.to_string_lossy().starts_with("/nix/store/") {
            let canon = fs::canonicalize(path).map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("failed canonicalizing {label} `{}`: {e}", path.display())))?;
            ensure_elf!(canon.to_string_lossy().starts_with("/nix/store/"), "E_PCC_LEAN_UNANCHORED_PATH", "refusing canonical {label} `{}` outside /nix/store/", canon.display());
            return Ok(canon);
        }
        return verify_hygienic_relocated_tool_path(path, label);
    }
    ensure_elf!(path.to_string_lossy().starts_with(expected_prefix), "E_PCC_LEAN_UNANCHORED_PATH", "refusing unanchored {label} path `{}` outside immutable Nix store prefix `{expected_prefix}`", path.display());
    let canon = fs::canonicalize(path)
        .map_err(|e| elf_err("E_PCC_LEAN_UNANCHORED_PATH", format!("failed canonicalizing {label} path `{}` for Nix store anchoring: {e}", path.display())))?;
    ensure_elf!(canon.to_string_lossy().starts_with(expected_prefix), "E_PCC_LEAN_UNANCHORED_PATH", "refusing unanchored canonical {label} path `{}` (from `{}`) outside immutable Nix store prefix `{expected_prefix}`", canon.display(), path.display());
    Ok(canon)
}

fn verify_pinned_file_digests(
    path: &Path, label: &str, err_code: &str, exp_b3: Option<&str>, exp_sha: Option<&str>, pinned_b3: &str, pinned_sha: &str,
) -> Result<(String, String), PccElfError> {
    let actual_b3 = hash_file_blake3_hex(path).map_err(|e| elf_err(err_code, e.message))?;
    if let Some(expected) = exp_b3 {
        ensure_elf!(actual_b3 == expected, err_code, "refusing unauthenticated {label} `{}`: BLAKE3 {actual_b3} != pinned expected {expected}", path.display());
    }
    let actual_sha = if actual_b3 == pinned_b3 { pinned_sha.to_string() } else { hash_file_sha256_hex(path).map_err(|e| elf_err(err_code, e.message))? };
    if let Some(expected) = exp_sha {
        ensure_elf!(actual_sha == expected, err_code, "refusing unauthenticated {label} `{}`: SHA-256 {actual_sha} != expected {expected}", path.display());
    }
    Ok((actual_b3, actual_sha))
}

pub fn resolve_and_verify_lean_toolchain(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<VerifiedLeanToolchain, PccElfError> {
    resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
}
pub fn resolve_and_verify_lean_toolchain_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<VerifiedLeanToolchain, PccElfError> {
    let resolved = resolve_lean_executable_path(lean_bin, env)?;
    let exp_lean_b3 = if let Some(e) = &trust.expected_lean_blake3 { Some(normalize_hash_64_hex(e, "--expected-lean-blake3")?) }
        else if trust.expected_lean_sha256.is_none() && !trust.allow_unpinned_lean { Some(PINNED_LEAN_435_BINARY_BLAKE3.to_string()) } else { None };
    let exp_lean_sha = trust.expected_lean_sha256.as_deref().map(|e| normalize_hash_64_hex(e, "--expected-lean-sha256")).transpose()?;
    let (lean_binary_blake3, lean_binary_sha256) = verify_pinned_file_digests(
        &resolved, "Lean binary", "E_PCC_LEAN_BINARY_MISMATCH", exp_lean_b3.as_deref(), exp_lean_sha.as_deref(), PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_SHA256,
    )?;

    let using_pinned_435 = (trust.expected_lean_blake3.is_none() && trust.expected_lean_sha256.is_none()) || lean_binary_blake3 == PINNED_LEAN_435_BINARY_BLAKE3;
    let exp_lib_b3 = if let Some(e) = &trust.expected_libleanshared_blake3 { Some(normalize_hash_64_hex(e, "--expected-libleanshared-blake3")?) }
        else if trust.expected_libleanshared_sha256.is_none() && !trust.allow_unpinned_lean && using_pinned_435 { Some(PINNED_LIBLEANSHARED_435_BLAKE3.to_string()) } else { None };
    let exp_lib_sha = trust.expected_libleanshared_sha256.as_deref().map(|e| normalize_hash_64_hex(e, "--expected-libleanshared-sha256")).transpose()?;

    let mut candidate_lib_paths: Vec<PathBuf> = sibling_lean_lib_path(&resolved, "libleanshared.so").into_iter().collect();
    if let Some(canon_sib) = fs::canonicalize(&resolved).ok().and_then(|c| sibling_lean_lib_path(&c, "libleanshared.so")) {
        if !candidate_lib_paths.iter().any(|p| p == &canon_sib) { candidate_lib_paths.push(canon_sib); }
    }
    let existing_libs: Vec<PathBuf> = candidate_lib_paths.iter().filter(|p| p.exists()).cloned().collect();

    let (libleanshared_path, libleanshared_blake3, libleanshared_sha256) = if exp_lib_b3.is_some() || exp_lib_sha.is_some() {
        if existing_libs.is_empty() {
            let searched = candidate_lib_paths.iter().map(|p| p.display().to_string()).collect::<Vec<_>>().join(", ");
            bail_elf!("E_PCC_LIBLEANSHARED_MISMATCH", "refusing Lean binary `{}`: sibling `../lib/lean/libleanshared.so` missing (searched: [{searched}])", resolved.display());
        }
        let (mut vb3, mut vsha) = (String::new(), String::new());
        for lib_path in &existing_libs {
            (vb3, vsha) = verify_pinned_file_digests(lib_path, "sibling libleanshared.so", "E_PCC_LIBLEANSHARED_MISMATCH", exp_lib_b3.as_deref(), exp_lib_sha.as_deref(), PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256)?;
        }
        (existing_libs.into_iter().next(), vb3, vsha)
    } else if let Some(first_lib) = existing_libs.into_iter().next() {
        let (b3, sha) = verify_pinned_file_digests(&first_lib, "sibling libleanshared.so", "E_PCC_LIBLEANSHARED_MISMATCH", None, None, PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256).unwrap_or_default();
        (Some(first_lib), b3, sha)
    } else {
        (None, String::new(), String::new())
    };

    let (final_lean_bin, final_lib_path, nix_store_anchored) = if !trust.allow_unpinned_lean {
        let prefix = if using_pinned_435 { PINNED_LEAN_435_STORE_PREFIX } else { "/nix/store/" };
        let anchored_lean = verify_nix_store_anchored_path(&resolved, prefix, "lean")?;
        let anchored_lib = libleanshared_path.as_deref().map(|lp| verify_nix_store_anchored_path(lp, prefix, "libleanshared.so")).transpose()?;
        (anchored_lean, anchored_lib, true)
    } else {
        (resolved, libleanshared_path, false)
    };

    let (libinit_shared_path, libinit_shared_blake3, libinit_shared_sha256) = if !trust.allow_unpinned_lean && using_pinned_435 {
        let init_path = sibling_lean_lib_path(&final_lean_bin, "libInit_shared.so")
            .ok_or_else(|| elf_err("E_PCC_LIBINIT_SHARED_MISMATCH", format!("refusing Lean binary `{}`: unable to resolve sibling ../lib/lean/libInit_shared.so", final_lean_bin.display())))?;
        ensure_elf!(init_path.exists(), "E_PCC_LIBINIT_SHARED_MISMATCH", "refusing Lean binary `{}`: sibling `{}` missing (expected BLAKE3 {PINNED_LIBINIT_SHARED_435_BLAKE3})", final_lean_bin.display(), init_path.display());
        let anchored_init = verify_nix_store_anchored_path(&init_path, PINNED_LEAN_435_STORE_PREFIX, "libInit_shared.so")?;
        let (b3, sha) = verify_pinned_file_digests(&anchored_init, "sibling libInit_shared.so", "E_PCC_LIBINIT_SHARED_MISMATCH", Some(PINNED_LIBINIT_SHARED_435_BLAKE3), None, PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256)?;
        (Some(anchored_init), b3, sha)
    } else if let Some(init_path) = sibling_lean_lib_path(&final_lean_bin, "libInit_shared.so").filter(|p| p.exists()) {
        let (b3, sha) = verify_pinned_file_digests(&init_path, "sibling libInit_shared.so", "E_PCC_LIBINIT_SHARED_MISMATCH", None, None, PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256).unwrap_or_default();
        (Some(init_path), b3, sha)
    } else {
        (None, String::new(), String::new())
    };

    Ok(VerifiedLeanToolchain {
        lean_bin: final_lean_bin, lean_binary_blake3, lean_binary_sha256,
        libleanshared_path: final_lib_path, libleanshared_blake3, libleanshared_sha256,
        libinit_shared_path, libinit_shared_blake3, libinit_shared_sha256, nix_store_anchored,
    })
}

pub fn resolve_and_verify_independent_kernel_tools(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    resolve_and_verify_independent_kernel_tools_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
}
pub fn resolve_and_verify_independent_kernel_tools_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<VerifiedIndependentKernelTools, PccElfError> {
    let verify_tool = |name: &str, expected_b3: &str, expected_sha: &str| -> Result<(PathBuf, String, String), PccElfError> {
        let p = resolve_portable_tool_path(name, None, Some(lean_bin), env);
        ensure_elf!(p.is_file(), "E_PCC_INDEPENDENT_KERNEL_FAILED", "missing required independent kernel tool `{}`", p.display());
        let exp_b3 = (!trust.allow_unpinned_lean).then_some(expected_b3);
        let (actual_b3, actual_sha) = verify_pinned_file_digests(&p, name, "E_PCC_INDEPENDENT_KERNEL_FAILED", exp_b3, None, expected_b3, expected_sha)?;
        let out_path = if !trust.allow_unpinned_lean { verify_nix_store_anchored_path(&p, PINNED_LEAN_435_STORE_PREFIX, name)? } else { p };
        Ok((out_path, actual_b3, actual_sha))
    };
    let (leanexport_bin, leanexport_blake3, leanexport_sha256) = verify_tool("leanexport", PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEANEXPORT_435_SHA256)?;
    let (nanoda_bin, nanoda_blake3, nanoda_sha256) = verify_tool("nanoda_bin", PINNED_NANODA_435_BLAKE3, PINNED_NANODA_435_SHA256)?;
    let (con_ron_bin, con_ron_blake3, con_ron_sha256) = verify_tool("con-ron", PINNED_CON_RON_435_BLAKE3, PINNED_CON_RON_435_SHA256)?;
    let (leanchecker_paranoid_bin, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256) = verify_tool("leanchecker-paranoid", PINNED_LEANCHECKER_PARANOID_435_BLAKE3, PINNED_LEANCHECKER_PARANOID_435_SHA256)?;
    Ok(VerifiedIndependentKernelTools {
        leanexport_bin, leanexport_blake3, leanexport_sha256, nanoda_bin, nanoda_blake3, nanoda_sha256,
        con_ron_bin, con_ron_blake3, con_ron_sha256, leanchecker_paranoid_bin, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256,
    })
}

/// Returns the current process effective UID using pure safe Rust (`#![forbid(unsafe_code)]`).
#[cfg(unix)]
pub fn current_effective_uid() -> Result<u32, PccElfError> {
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("Uid:") {
                if let Some(Ok(euid)) = rest.split_whitespace().nth(1).map(str::parse::<u32>) {
                    return Ok(euid);
                }
            }
        }
    }
    fs::metadata("/proc/self").map(|m| m.uid())
        .map_err(|e| elf_err("E_PCC_CACHE_IO", format!("unable to determine current effective UID: {e}")))
}

#[cfg(not(unix))]
pub fn current_effective_uid() -> Result<u32, PccElfError> { Ok(0) }

fn create_private_0700_dir_raw(dir: &Path) -> std::io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(dir)
}

/// Exclusively creates a brand-new private `0o700` sandbox directory (NEVER reuses existing paths).
pub fn create_exclusive_private_sandbox_dir(dir: &Path) -> Result<(), PccElfError> {
    create_private_0700_dir_raw(dir).map_err(|e| {
        let prefix = if e.kind() == std::io::ErrorKind::AlreadyExists {
            "refusing pre-existing path/symlink while exclusively creating private 0700 sandbox dir"
        } else {
            "failed exclusively creating private 0700 sandbox dir"
        };
        elf_err("E_PCC_TEMP_IO", format!("{prefix} {}: {e}", dir.display()))
    })?;
    if let Err(err) = set_mode_checked(dir, 0o700) {
        if fs::remove_dir(dir).is_err() {}
        return Err(err);
    }
    Ok(())
}

/// Creates a brand-new exclusive private `0o700` sandbox root under `parent` using a unique nonce.
pub fn create_unique_private_sandbox_root(parent: &Path, prefix: &str) -> Result<PathBuf, PccElfError> {
    let pid = std::process::id();
    for attempt in 0u64..16 {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!("{prefix}_{pid}_{seq}_{attempt}"));
        match create_private_0700_dir_raw(&candidate) {
            Ok(()) => {
                if let Err(err) = set_mode_checked(&candidate, 0o700) {
                    if fs::remove_dir(&candidate).is_err() {}
                    return Err(err);
                }
                return Ok(candidate);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => bail_elf!("E_PCC_TEMP_IO", "failed exclusively creating private 0700 sandbox root {}: {e}", candidate.display()),
        }
    }
    bail_elf!("E_PCC_TEMP_IO", "exhausted unique nonce attempts creating exclusive private 0700 sandbox root under {}", parent.display());
}


#[cfg(test)]
mod tests {
    use super::*;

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

    /// Synthesizes a minimal valid ELF64 x86_64 relocatable object (`.o`) containing
    /// `.text`, `.symtab`, `.strtab`, and `.shstrtab` for unit tests.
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

    struct PhdrSpec {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_filesz: u64,
        p_memsz: u64,
        p_align: u64,
    }

    fn write_phdr(out: &mut Vec<u8>, ph: PhdrSpec) {
        let PhdrSpec {
            p_type,
            p_flags,
            p_offset,
            p_vaddr,
            p_filesz,
            p_memsz,
            p_align,
        } = ph;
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

    /// Dedicated writable non-executable `.got`/`.data` scratch slot inside the RW `PT_LOAD`
    /// segment `[0x2000, 0x2600)` of `build_synthetic_elf64_dyn`, strictly disjoint from
    /// `PT_DYNAMIC`, `.rela.dyn`, `DT_JMPREL`, and `DT_REL`.
    const SYNTHETIC_GOT_VADDR: u64 = 0x2400;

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
        write_phdr(&mut ph_buf, PhdrSpec { p_type: PT_LOAD, p_flags: 4, p_offset: 0, p_vaddr: 0, p_filesz: ro_filesz, p_memsz: ro_memsz, p_align: 0x1000 });
        let text_flags = if opts.wx_text { 4 | PF_W | PF_X } else { 4 | PF_X };
        let text_load_off = opts.text_load_offset_override.unwrap_or(text_off as u64);
        let text_load_sz = opts
            .text_load_size_override
            .unwrap_or(text_bytes.len() as u64);
        let text_load_align = opts.text_load_align_override.unwrap_or(0x1000);
        write_phdr(&mut ph_buf, PhdrSpec {
            p_type: PT_LOAD,
            p_flags: text_flags,
            p_offset: text_load_off,
            p_vaddr: text_vaddr,
            p_filesz: text_load_sz,
            p_memsz: text_load_sz,
            p_align: text_load_align,
        });
        for &(p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_pt_loads {
            write_phdr(&mut ph_buf, PhdrSpec { p_type: PT_LOAD, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align });
        }
        let rw_load_flags = opts.rw_load_flags_override.unwrap_or(PF_R | PF_W);
        write_phdr(&mut ph_buf, PhdrSpec {
            p_type: PT_LOAD,
            p_flags: rw_load_flags,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: rw_filesz,
            p_memsz: rw_filesz,
            p_align: 0x1000,
        });
        if opts.multiple_exec_segments {
            write_phdr(&mut ph_buf, PhdrSpec {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: text_off as u64,
                p_vaddr: 0x3000,
                p_filesz: text_bytes.len() as u64,
                p_memsz: text_bytes.len() as u64,
                p_align: 0x1000,
            });
        }
        let dyn_flags = opts.pt_dynamic_flags_override.unwrap_or(PF_R | PF_W);
        if let Some((true, sec_off, sec_len)) = second_dyn_span {
            write_phdr(&mut ph_buf, PhdrSpec {
                p_type: PT_DYNAMIC,
                p_flags: dyn_flags,
                p_offset: sec_off as u64,
                p_vaddr: sec_off as u64,
                p_filesz: sec_len as u64,
                p_memsz: sec_len as u64,
                p_align: 8,
            });
        }
        write_phdr(&mut ph_buf, PhdrSpec {
            p_type: PT_DYNAMIC,
            p_flags: dyn_flags,
            p_offset: dynamic_off as u64,
            p_vaddr: dynamic_off as u64,
            p_filesz: dyn_bytes.len() as u64,
            p_memsz: dyn_bytes.len() as u64,
            p_align: 8,
        });
        if let Some((false, sec_off, sec_len)) = second_dyn_span {
            write_phdr(&mut ph_buf, PhdrSpec {
                p_type: PT_DYNAMIC,
                p_flags: dyn_flags,
                p_offset: sec_off as u64,
                p_vaddr: sec_off as u64,
                p_filesz: sec_len as u64,
                p_memsz: sec_len as u64,
                p_align: 8,
            });
        }
        if !opts.omit_gnu_stack {
            let stack_flags = if opts.exec_gnu_stack {
                PF_R | PF_W | PF_X
            } else {
                PF_R | PF_W
            };
            write_phdr(&mut ph_buf, PhdrSpec { p_type: PT_GNU_STACK, p_flags: stack_flags, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0, p_align: 0x10 });
        }
        if opts.add_pt_tls {
            write_phdr(&mut ph_buf, PhdrSpec { p_type: PT_TLS, p_flags: PF_R, p_offset: 0, p_vaddr: 0x4000, p_filesz: 0, p_memsz: 8, p_align: 8 });
        }
        for &(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in &opts.extra_phdrs {
            write_phdr(&mut ph_buf, PhdrSpec { p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align });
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



    #[test]
    fn loader_view_elf_hardening_rejects_all_tamper_classes() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Clean ET_DYN passes loader-view binding
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let ex = extract_elf_symbol_text(&clean, "sum_ab").unwrap();
        assert_eq!(ex.bytes, code);
        assert_eq!(ex.file_offset, 0x1000);
        assert_eq!(ex.vaddr, 0x1000);

        // Missing dynsym symbol -> E_PCC_DYNSYM_MISSING
        assert_eq!(
            extract_elf_symbol_text(&clean, "other_fn").unwrap_err().code,
            "E_PCC_DYNSYM_MISSING"
        );

        // W+X PT_LOAD -> E_PCC_WX_SEGMENT
        let wx = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                wx_text: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&wx, "sum_ab").unwrap_err().code,
            "E_PCC_WX_SEGMENT"
        );

        // DT_TEXTREL -> E_PCC_TEXTREL_FORBIDDEN
        let textrel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_textrel: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&textrel, "sum_ab").unwrap_err().code,
            "E_PCC_TEXTREL_FORBIDDEN"
        );

        // DT_INIT -> E_PCC_UNVERIFIED_INIT_ARRAY
        let dt_init = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_init: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_init, "sum_ab").unwrap_err().code,
            "E_PCC_UNVERIFIED_INIT_ARRAY"
        );

        // STT_GNU_IFUNC -> E_PCC_IFUNC_FORBIDDEN
        let ifunc = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                sym_info: (1u8 << 4) | STT_GNU_IFUNC,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&ifunc, "sum_ab").unwrap_err().code,
            "E_PCC_IFUNC_FORBIDDEN"
        );

        // STB_WEAK -> E_PCC_WEAK_SYMBOL_FORBIDDEN
        let weak = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                sym_info: (STB_WEAK << 4) | 2u8,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&weak, "sum_ab").unwrap_err().code,
            "E_PCC_WEAK_SYMBOL_FORBIDDEN"
        );

        // Duplicate symbol in .dynsym -> E_PCC_DUPLICATE_SYMBOL
        let dup = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                duplicate_dynsym: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup, "sum_ab").unwrap_err().code,
            "E_PCC_DUPLICATE_SYMBOL"
        );

        // .symtab vs .dynsym split -> E_PCC_LOADER_VIEW_MISMATCH
        let split_sym = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_symtab_vaddr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_sym, "sum_ab").unwrap_err().code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // PT_LOAD vs .text section offset split -> E_PCC_LOADER_VIEW_MISMATCH
        let split_sec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_text_sh_offset: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_sec, "sum_ab").unwrap_err().code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // .rela.dyn targeting function bytes -> E_PCC_RELOC_IN_FUNC
        let reloc = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                reloc_in_fn: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&reloc, "sum_ab").unwrap_err().code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // DT_NEEDED -> E_PCC_DT_NEEDED_FORBIDDEN
        let dt_needed = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_needed: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_needed, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_DT_NEEDED_FORBIDDEN"
        );

        // DT_FINI -> E_PCC_UNVERIFIED_FINI_ARRAY
        let dt_fini = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_fini: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_fini, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // DT_FINI_ARRAY / DT_FINI_ARRAYSZ -> E_PCC_UNVERIFIED_FINI_ARRAY
        let dt_fini_arr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_fini_array: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_fini_arr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // .fini_array section -> E_PCC_UNVERIFIED_FINI_ARRAY
        let fini_sec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_fini_section: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&fini_sec, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_UNVERIFIED_FINI_ARRAY"
        );

        // DT_RELR / DT_RELRSZ / DT_RELRENT -> E_PCC_RELR_FORBIDDEN
        let dt_relr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_dt_relr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dt_relr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELR_FORBIDDEN"
        );

        // SHT_RELR section -> E_PCC_RELR_FORBIDDEN
        let sht_relr = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_sht_relr: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sht_relr, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELR_FORBIDDEN"
        );

        // DT_SYMTAB != SHT_DYNSYM -> E_PCC_LOADER_VIEW_MISMATCH
        let split_dt_symtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_dt_symtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_dt_symtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // DT_STRTAB != .dynstr -> E_PCC_LOADER_VIEW_MISMATCH
        let split_dt_strtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                split_dt_strtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_dt_strtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // Missing required DT_SYMTAB -> E_PCC_LOADER_VIEW_MISMATCH
        let omit_dt_symtab = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_symtab: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&omit_dt_symtab, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_LOADER_VIEW_MISMATCH"
        );

        // Overlapping PT_LOAD ranges -> E_PCC_OVERLAPPING_PT_LOAD
        let overlap_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                overlapping_pt_load: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&overlap_load, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_OVERLAPPING_PT_LOAD"
        );

        // Multiple executable PF_X PT_LOAD segments -> E_PCC_MULTIPLE_EXEC_SEGMENTS
        let multi_exec = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                multiple_exec_segments: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&multi_exec, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_MULTIPLE_EXEC_SEGMENTS"
        );

        // Executable PT_GNU_STACK -> E_PCC_EXEC_STACK_FORBIDDEN
        let exec_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                exec_gnu_stack: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&exec_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_EXEC_STACK_FORBIDDEN"
        );

        // PT_TLS segment -> E_PCC_TLS_FORBIDDEN
        let pt_tls = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                add_pt_tls: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&pt_tls, "sum_ab").unwrap_err().code,
            "E_PCC_TLS_FORBIDDEN"
        );
    }


    #[test]
    fn sha256_fips_vectors_and_pinned_lean_binary_fail_closed() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );

        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_lean_pin_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&tmp).unwrap();
        let fake_lean = tmp.join("fake_lean");
        fs::write(&fake_lean, b"#!/bin/sh\necho 'NOBLE_PCC_AUDIT_OK:[propext]'\n").unwrap();

        // Default strict policy MUST reject fake lean BEFORE spawning (via BLAKE3 primary pin)!
        let resolve_and_verify_lean_binary = |p: &Path, t: &LeanTrustOptions| {
            resolve_and_verify_lean_toolchain(p, t)
                .map(|tc| (tc.lean_bin, tc.lean_binary_sha256))
        };
        let err = resolve_and_verify_lean_binary(&fake_lean, &LeanTrustOptions::default())
            .unwrap_err();
        assert_eq!(err.code, "E_PCC_LEAN_BINARY_MISMATCH");
        assert!(err.message.contains("BLAKE3"), "default check must fail via BLAKE3: {}", err.message);

        // Explicit --expected-lean-blake3 on a writable /tmp binary WITHOUT --allow-unpinned-lean
        // MUST fail closed with E_PCC_LEAN_UNANCHORED_PATH!
        let fake_b3 = hash_file_blake3_hex(&fake_lean).unwrap();
        let unanchored_b3 = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_blake3: Some(fake_b3.clone()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(unanchored_b3.code, "E_PCC_LEAN_UNANCHORED_PATH");
        let ok_b3_tc = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_blake3: Some(fake_b3.clone()),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(ok_b3_tc.lean_binary_blake3, fake_b3);
        let bad_b3 = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_blake3: Some("0".repeat(64)),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(bad_b3.code, "E_PCC_LEAN_BINARY_MISMATCH");
        assert!(bad_b3.message.contains("BLAKE3"));

        // Explicit --expected-lean-sha256 on a writable /tmp binary WITHOUT --allow-unpinned-lean
        // MUST fail closed with E_PCC_LEAN_UNANCHORED_PATH (closes Fable's relocation attack!).
        let fake_sha = hash_file_sha256_hex(&fake_lean).unwrap();
        let unanchored_err = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_sha.clone()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(unanchored_err.code, "E_PCC_LEAN_UNANCHORED_PATH");

        // With explicit --allow-unpinned-lean + matching --expected-lean-sha256, it succeeds;
        // wrong hash STILL fails closed with E_PCC_LEAN_BINARY_MISMATCH!
        let (resolved, got_sha) = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_sha.clone()),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(resolved, fake_lean);
        assert_eq!(got_sha, fake_sha);

        let bad_override = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some("0".repeat(64)),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(bad_override.code, "E_PCC_LEAN_BINARY_MISMATCH");

        // Explicit --allow-unpinned-lean opts out of default pin
        let (_, opt_out_sha) = resolve_and_verify_lean_binary(
            &fake_lean,
            &LeanTrustOptions {
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(opt_out_sha, fake_sha);

        // CSV parser for --expected-olean-blake3
        let csv = format!("NobleMemSem={},X86_64LoopInv={}", "a".repeat(64), "B".repeat(64));
        let parsed = parse_expected_olean_blake3_csv(&csv).unwrap();
        assert_eq!(parsed.get("NobleMemSem").map(String::as_str), Some("a".repeat(64).as_str()));
        assert_eq!(parsed.get("X86_64LoopInv").map(String::as_str), Some("b".repeat(64).as_str()));
        assert!(parse_expected_olean_blake3_csv("NobleMemSem=short").is_err());

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn hw50_libleanshared_pin_and_env_scrub_fail_closed() {
        let tmp = std::env::temp_dir().join(format!(
            "noble_pcc_hw50_lib_pin_{}_{}",
            std::process::id(),
            TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let bin_dir = tmp.join("bin");
        let lib_dir = tmp.join("lib").join("lean");
        fs::create_dir_all(&bin_dir).unwrap();
        fs::create_dir_all(&lib_dir).unwrap();

        let fake_lean = bin_dir.join("lean");
        let fake_lib = lib_dir.join("libleanshared.so");
        fs::write(&fake_lean, b"#!/bin/sh\necho lean\n").unwrap();
        fs::write(&fake_lib, b"FAKE_LIBLEANSHARED_PAYLOAD_V1").unwrap();
        let fake_lean_sha = hash_file_sha256_hex(&fake_lean).unwrap();
        let fake_lib_sha = hash_file_sha256_hex(&fake_lib).unwrap();

        // 1. Tampered libleanshared.so against expected hash MUST fail closed with E_PCC_LIBLEANSHARED_MISMATCH!
        let err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(PINNED_LIBLEANSHARED_435_SHA256.to_string()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(err.code, "E_PCC_LIBLEANSHARED_MISMATCH");

        // 2. Exact matching --expected-libleanshared-sha256 in /tmp WITHOUT --allow-unpinned-lean
        //    MUST fail closed with E_PCC_LEAN_UNANCHORED_PATH!
        let reloc_err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(fake_lib_sha.clone()),
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(reloc_err.code, "E_PCC_LEAN_UNANCHORED_PATH");

        // 2b. With explicit --allow-unpinned-lean + matching hashes, it succeeds and records SHA-256
        let ok_tc = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha.clone()),
                expected_libleanshared_sha256: Some(fake_lib_sha.clone()),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap();
        assert_eq!(ok_tc.lean_binary_sha256, fake_lean_sha);
        assert_eq!(ok_tc.libleanshared_sha256, fake_lib_sha);
        assert!(!ok_tc.nix_store_anchored);

        // 3. Missing sibling libleanshared.so when pinned MUST fail closed with E_PCC_LIBLEANSHARED_MISMATCH!
        fs::remove_file(&fake_lib).unwrap();
        let missing_err = resolve_and_verify_lean_toolchain(
            &fake_lean,
            &LeanTrustOptions {
                expected_lean_sha256: Some(fake_lean_sha),
                expected_libleanshared_sha256: Some(fake_lib_sha),
                allow_unpinned_lean: true,
                ..LeanTrustOptions::default()
            },
        )
        .unwrap_err();
        assert_eq!(missing_err.code, "E_PCC_LIBLEANSHARED_MISMATCH");

        // 4. If real pinned Lean 4.35 exists on host, verify FULL closure (lean + libleanshared.so +
        //    libInit_shared.so + leanexport + nanoda_bin + leanchecker-paranoid + /nix/store/ anchor)!
        let default_lean = Path::new(DEFAULT_LEAN_BIN);
        if default_lean.exists() {
            let real_tc =
                resolve_and_verify_lean_toolchain(default_lean, &LeanTrustOptions::default())
                    .unwrap();
            assert_eq!(real_tc.lean_binary_blake3, PINNED_LEAN_435_BINARY_BLAKE3);
            assert_eq!(real_tc.libleanshared_blake3, PINNED_LIBLEANSHARED_435_BLAKE3);
            assert_eq!(real_tc.libinit_shared_blake3, PINNED_LIBINIT_SHARED_435_BLAKE3);
            assert_eq!(real_tc.lean_binary_sha256, PINNED_LEAN_435_BINARY_SHA256);
            assert_eq!(real_tc.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
            assert_eq!(real_tc.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
            assert!(real_tc.nix_store_anchored);

            let ind_tools = resolve_and_verify_independent_kernel_tools(
                &real_tc.lean_bin,
                &LeanTrustOptions::default(),
            )
            .unwrap();
            assert_eq!(ind_tools.leanexport_blake3, PINNED_LEANEXPORT_435_BLAKE3);
            assert_eq!(ind_tools.nanoda_blake3, PINNED_NANODA_435_BLAKE3);
            assert_eq!(ind_tools.con_ron_blake3, PINNED_CON_RON_435_BLAKE3);
            assert_eq!(
                ind_tools.leanchecker_paranoid_blake3,
                PINNED_LEANCHECKER_PARANOID_435_BLAKE3
            );
            assert_eq!(ind_tools.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
            assert_eq!(ind_tools.nanoda_sha256, PINNED_NANODA_435_SHA256);
            assert_eq!(ind_tools.con_ron_sha256, PINNED_CON_RON_435_SHA256);
            assert!(ind_tools
                .con_ron_bin
                .to_string_lossy()
                .starts_with(PINNED_LEAN_435_STORE_PREFIX));
            assert_eq!(
                ind_tools.leanchecker_paranoid_sha256,
                PINNED_LEANCHECKER_PARANOID_435_SHA256
            );

            // Fable relocation attack: symlink real lean + libleanshared.so into /tmp -> E_PCC_LEAN_UNANCHORED_PATH!
            #[cfg(unix)]
            {
                let reloc_dir = tmp.join("reloc");
                let reloc_bin = reloc_dir.join("bin");
                let reloc_lib = reloc_dir.join("lib").join("lean");
                fs::create_dir_all(&reloc_bin).unwrap();
                fs::create_dir_all(&reloc_lib).unwrap();
                let reloc_lean = reloc_bin.join("lean");
                let reloc_so = reloc_lib.join("libleanshared.so");
                fs::copy(default_lean, &reloc_lean).unwrap();
                std::os::unix::fs::symlink(
                    real_tc.libleanshared_path.as_ref().unwrap(),
                    &reloc_so,
                )
                .unwrap();
                let reloc_fail = resolve_and_verify_lean_toolchain(
                    &reloc_lean,
                    &LeanTrustOptions::default(),
                )
                .unwrap_err();
                assert_eq!(reloc_fail.code, "E_PCC_LEAN_UNANCHORED_PATH");
            }
        }

        // 5. Verify apply_scrubbed_lean_env strips LD_PRELOAD, LD_LIBRARY_PATH, LD_AUDIT completely!
        let sb_root =
            create_unique_private_sandbox_root(&std::env::temp_dir(), "env_scrub_test").unwrap();
        let sb_cwd = sb_root.join("cwd");
        let sb_home = sb_root.join("home");
        let sb_tmp = sb_root.join("tmp");
        fs::create_dir_all(&sb_cwd).unwrap();
        fs::create_dir_all(&sb_home).unwrap();
        fs::create_dir_all(&sb_tmp).unwrap();
        let mut cmd = Command::new("/bin/sh");
        cmd.env("LD_PRELOAD", "/tmp/evil_hijack.so")
            .env("LD_LIBRARY_PATH", "/tmp/evil_lib")
            .env("LD_AUDIT", "/tmp/evil_audit.so")
            .arg("-c")
            .arg("printf 'LD_PRELOAD=%s|LD_LIBRARY_PATH=%s|LD_AUDIT=%s|PATH=%s|LEAN_PATH=%s' \"$LD_PRELOAD\" \"$LD_LIBRARY_PATH\" \"$LD_AUDIT\" \"$PATH\" \"$LEAN_PATH\"");
        let fake_olean_dir = tmp.join("oleans");
        apply_scrubbed_lean_env(
            &mut cmd,
            &fake_lean,
            &sb_cwd,
            &sb_home,
            &sb_tmp,
            Some(&fake_olean_dir),
        );
        let out = cmd.output().unwrap();
        assert!(out.status.success());
        let stdout = String::from_utf8_lossy(&out.stdout);
        let expected = format!(
            "LD_PRELOAD=|LD_LIBRARY_PATH=|LD_AUDIT=|PATH={}|LEAN_PATH={}",
            bin_dir.display(),
            fake_olean_dir.display()
        );
        assert_eq!(stdout, expected);

        let _ = fs::remove_dir_all(&sb_root);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn pt_dynamic_loader_view_mismatch_fails_closed() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        // Baseline synthetic ET_DYN passes.
        assert_eq!(extract_elf_symbol_text(&base, "sum_ab").unwrap().bytes, code);

        // Locate PT_DYNAMIC program header inside `base` (phoff = 64, phentsize = 56, phnum = 5).
        let phoff = u64::from_le_bytes(base[32..40].try_into().unwrap()) as usize;
        let phentsize = u16::from_le_bytes(base[54..56].try_into().unwrap()) as usize;
        let phnum = u16::from_le_bytes(base[56..58].try_into().unwrap()) as usize;
        let mut pt_dyn_base = None;
        for i in 0..phnum {
            let off = phoff + i * phentsize;
            let p_type = u32::from_le_bytes(base[off..off + 4].try_into().unwrap());
            if p_type == PT_DYNAMIC {
                pt_dyn_base = Some(off);
                break;
            }
        }
        let dyn_ph = pt_dyn_base.expect("PT_DYNAMIC phdr must exist");
        let dyn_file_off = u64::from_le_bytes(base[dyn_ph + 8..dyn_ph + 16].try_into().unwrap()) as usize;
        let dyn_vaddr = u64::from_le_bytes(base[dyn_ph + 16..dyn_ph + 24].try_into().unwrap());
        let dyn_filesz = u64::from_le_bytes(base[dyn_ph + 32..dyn_ph + 40].try_into().unwrap()) as usize;

        // Attack A: Dual-view PT_DYNAMIC smuggling!
        // Keep benign dynamic table at a non-PT_LOAD file offset pointed to by `PT_DYNAMIC.p_offset`,
        // while overwriting the PT_LOAD-mapped bytes at `PT_DYNAMIC.p_vaddr` with a malicious `DT_INIT`!
        let mut split_dyn = base.clone();
        let benign_copy_off = split_dyn.len();
        let benign_dyn_bytes = split_dyn[dyn_file_off..dyn_file_off + dyn_filesz].to_vec();
        split_dyn.extend_from_slice(&benign_dyn_bytes);
        // Point PT_DYNAMIC.p_offset at the benign copy while PT_DYNAMIC.p_vaddr still points into PT_LOAD.
        split_dyn[dyn_ph + 8..dyn_ph + 16].copy_from_slice(&(benign_copy_off as u64).to_le_bytes());
        // Mutate the PT_LOAD-mapped dynamic table (e.g., inject DT_INIT at the first entry).
        split_dyn[dyn_file_off..dyn_file_off + 8].copy_from_slice(&DT_INIT.to_le_bytes());
        split_dyn[dyn_file_off + 8..dyn_file_off + 16].copy_from_slice(&0x1000u64.to_le_bytes());

        let err_split = extract_elf_symbol_text(&split_dyn, "sum_ab")
            .expect_err("PT_DYNAMIC file slice vs PT_LOAD mapped bytes mismatch must fail closed");
        assert_eq!(err_split.code, "E_PCC_LOADER_VIEW_MISMATCH");

        // Attack B: PT_DYNAMIC p_memsz != p_filesz -> E_PCC_LOADER_VIEW_MISMATCH
        let mut bad_memsz = base.clone();
        bad_memsz[dyn_ph + 40..dyn_ph + 48]
            .copy_from_slice(&((dyn_filesz as u64) + 16).to_le_bytes());
        let err_memsz = extract_elf_symbol_text(&bad_memsz, "sum_ab")
            .expect_err("PT_DYNAMIC p_memsz != p_filesz must fail closed");
        assert_eq!(err_memsz.code, "E_PCC_LOADER_VIEW_MISMATCH");

        // Attack C: PT_DYNAMIC p_vaddr outside any PT_LOAD segment -> E_PCC_LOADER_VIEW_MISMATCH
        let mut unmapped_dyn = base.clone();
        unmapped_dyn[dyn_ph + 16..dyn_ph + 24]
            .copy_from_slice(&(dyn_vaddr + 0x90000).to_le_bytes());
        let err_unmapped = extract_elf_symbol_text(&unmapped_dyn, "sum_ab")
            .expect_err("unmapped PT_DYNAMIC p_vaddr must fail closed");
        assert_eq!(err_unmapped.code, "E_PCC_LOADER_VIEW_MISMATCH");
    }

    #[test]
    fn r14_loader_view_only_rejects_et_rel() {
        let obj = build_synthetic_elf64_obj("rel_fn", &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]);
        // Permissive extractor still accepts ET_REL for legacy .o callers.
        let ok = extract_elf_symbol_text_with_max_bytes(&obj, "rel_fn", MAX_PCC_LINKED_TEXT_BYTES)
            .expect("permissive extractor accepts ET_REL");
        assert_eq!(ok.bytes, vec![0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]);

        // Strict loader-view-only extractor MUST reject ET_REL fail-closed!
        let err = extract_elf_dynamic_symbol_text_loader_view_only(
            &obj,
            "rel_fn",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect_err("loader-view-only extractor MUST reject ET_REL");
        assert_eq!(err.code, "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW");
    }

    #[test]
    fn r15_create_exclusive_private_sandbox_dir_fails_closed_on_preexisting_dir_and_symlink() {
        let base = create_unique_private_sandbox_root(
            &std::env::temp_dir(),
            "noble_pcc_r15_exclusive_test",
        )
        .expect("fresh unique sandbox root must succeed");

        // 1. Fresh child path succeeds exclusively with 0o700 mode.
        let fresh = base.join("fresh_child");
        create_exclusive_private_sandbox_dir(&fresh)
            .expect("brand-new private sandbox child must succeed");
        #[cfg(unix)]
        {
            let mode = fs::symlink_metadata(&fresh).unwrap().mode() & 0o7777;
            assert_eq!(mode, 0o700, "exclusive sandbox dir must have 0o700 mode");
        }

        // 2. Pre-existing directory MUST fail closed (NEVER silently reused!).
        let err_existing = create_exclusive_private_sandbox_dir(&fresh)
            .expect_err("pre-existing directory MUST fail closed");
        assert_eq!(err_existing.code, "E_PCC_TEMP_IO");
        assert!(
            err_existing.message.contains("refusing pre-existing"),
            "unexpected error message: {}",
            err_existing.message
        );

        // 3. Pre-existing symlink MUST fail closed (NEVER followed or reused!).
        #[cfg(unix)]
        {
            let symlink_path = base.join("symlink_child");
            std::os::unix::fs::symlink(&fresh, &symlink_path).expect("create symlink");
            let err_sym = create_exclusive_private_sandbox_dir(&symlink_path)
                .expect_err("pre-existing symlink MUST fail closed");
            assert_eq!(err_sym.code, "E_PCC_TEMP_IO");
            assert!(
                err_sym.message.contains("refusing pre-existing"),
                "unexpected error message: {}",
                err_sym.message
            );
        }

        let _ = fs::remove_dir_all(&base);
    }


    #[test]
    fn r17_p1_5_rejects_irelative_and_unsupported_relocs_outside_certified_fn() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        // Certified function sits at [0x1000, 0x1005); place relocation targets completely outside
        // (at SYNTHETIC_GOT_VADDR in RW data, disjoint from loader metadata) so overlap checks
        // would NOT catch them!
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;
        let irelative_info: u64 = (5u64 << 32) | u64::from(R_X86_64_IRELATIVE);

        // (a1) R_X86_64_IRELATIVE in SHT_RELA (`.rela.dyn`) pointing outside fn -> REJECT!
        let irel_sht_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, irelative_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&irel_sht_rela, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_sht_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );

        // (a2) Loader-view DT_JMPREL (`.rela.plt`) is now unconditionally forbidden under R30 P1-A
        //      (`E_PCC_ELF_FORBIDDEN_PLT_GOT`) before relocation scanning even begins.
        let irel_jmprel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(outside_vaddr, u64::from(R_X86_64_IRELATIVE))],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_jmprel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );

        // (a3) R_X86_64_IRELATIVE in loader-view DT_REL (`Elf64_Rel`) pointing outside fn -> REJECT!
        let irel_dt_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, irelative_info)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &irel_dt_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RESOLVER_RELOCATION"
        );

        // (b) Unknown / non-allowlisted relocation type (e.g. 99 or TLS R_X86_64_DTPMOD64=16)
        //     pointing outside fn -> E_PCC_ELF_UNSUPPORTED_RELOCATION!
        for bad_type in [16u32, 38u32, 99u32] {
            let bad_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, u64::from(bad_type))],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_UNSUPPORTED_RELOCATION",
                "expected E_PCC_ELF_UNSUPPORTED_RELOCATION for r_type={bad_type}"
            );
        }

        // (c) Benign self-contained R_X86_64_RELATIVE (8, r_sym=0) and R_X86_64_NONE (0) pointing
        //     completely outside the certified function in writable non-exec data are accepted cleanly;
        //     symbol-referencing R_X86_64_GLOB_DAT is rejected fail-closed (R30 P1-E).
        let benign_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, u64::from(R_X86_64_RELATIVE)),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &benign_elf,
            "sum_ab",
            MAX_PCC_TEXT_BYTES,
        )
        .expect("benign outside R_X86_64_RELATIVE (r_sym=0) and R_X86_64_NONE must be accepted");
        assert_eq!(extracted.bytes, code);
        assert_eq!(extracted.vaddr, 0x1000);
    }

    #[test]
    fn r18_p1_3_rejects_non_target_ifunc_bad_reloc_stride_and_oob_reloc_sym() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;
        let ifunc_info: u8 = (1u8 << 4) | STT_GNU_IFUNC; // STB_GLOBAL | STT_GNU_IFUNC

        // (a) Non-target `STT_GNU_IFUNC` symbol (index 2 in `.dynsym`) referenced by
        //     `R_X86_64_GLOB_DAT`, `R_X86_64_JUMP_SLOT`, and `R_X86_64_64` completely outside
        //     the certified function MUST be rejected fail-closed!
        for reloc_type in [R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_64] {
            let r_info = (2u64 << 32) | u64::from(reloc_type);
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dynsym_entries: vec![(
                        "evil_resolver".to_string(),
                        ifunc_info,
                        3,
                        0x1000,
                        code.len() as u64,
                    )],
                    rela_dyn_entries: vec![(outside_vaddr, r_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            let err = extract_elf_dynamic_symbol_text_loader_view_only(
                &elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES,
            )
            .unwrap_err();
            assert!(
                err.code == "E_PCC_ELF_IFUNC_FORBIDDEN"
                    || err.code == "E_PCC_ELF_RESOLVER_RELOCATION",
                "non-target IFUNC referenced by r_type={reloc_type} must fail closed, got {}",
                err.code
            );

            // Independently verify `scan_reloc_table` itself rejects the IFUNC symbol reference
            // with `E_PCC_ELF_RESOLVER_RELOCATION` even without the whole-table pre-scan!
            let parsed = parse_elf64_full(&elf).unwrap();
            let dynsym_sec = parsed
                .sections
                .iter()
                .find(|s| s.sh_type == SHT_DYNSYM)
                .unwrap();
            let mut rela_entry = Vec::with_capacity(ELF64_RELA_SIZE);
            rela_entry.extend_from_slice(&outside_vaddr.to_le_bytes());
            rela_entry.extend_from_slice(&r_info.to_le_bytes());
            rela_entry.extend_from_slice(&0i64.to_le_bytes());
            let mut reloc_budget = RelocScanBudget::new(parsed.file_len);
            let scan_err = scan_reloc_table(
                &rela_entry,
                ELF64_RELA_SIZE,
                ELF64_RELA_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym_sec),
                    fn_overlap: None,
                    policy: RelocTablePolicy::Relocatable,
                    relative_prefix: None,
                },
                &mut reloc_budget,
                ".rela.dyn",
            )
            .unwrap_err();
            assert_eq!(scan_err.code, "E_PCC_ELF_RESOLVER_RELOCATION");
        }

        // (b) Unreferenced non-target `STT_GNU_IFUNC` in `.dynsym` (no relocations at all)
        //     MUST be rejected fail-closed with `E_PCC_ELF_IFUNC_FORBIDDEN`!
        let unref_ifunc_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dynsym_entries: vec![(
                    "unreferenced_ifunc".to_string(),
                    ifunc_info,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&unref_ifunc_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unref_ifunc_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );

        // (c1) Noncanonical `SHT_RELA` stride (`sh_entsize = 32` with 32-byte padded entry)
        //      MUST be rejected fail-closed with `E_PCC_ELF_BAD_RELOC_STRIDE`!
        let mut padded_32 = Vec::with_capacity(32);
        padded_32.extend_from_slice(&outside_vaddr.to_le_bytes());
        padded_32.extend_from_slice(&u64::from(R_X86_64_RELATIVE).to_le_bytes());
        padded_32.extend_from_slice(&0i64.to_le_bytes());
        padded_32.extend_from_slice(&0u64.to_le_bytes()); // 8 bytes padding -> 32-byte stride!

        let bad_sht_stride = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_raw_bytes_override: Some(padded_32.clone()),
                rela_sh_entsize_override: Some(32),
                publish_dt_rela: false,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_sht_stride,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_STRIDE"
        );

        // (c2) Noncanonical `DT_RELAENT = 32` MUST be rejected fail-closed with
        //      `E_PCC_ELF_BAD_RELOC_STRIDE`!
        let bad_dt_stride = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_raw_bytes_override: Some(padded_32),
                rela_sh_entsize_override: Some(24),
                publish_dt_rela: true,
                dt_relaent_override: Some(32),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_dt_stride,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_STRIDE"
        );

        // (d) Symbol-referencing relocation (`R_X86_64_GLOB_DAT` / `R_X86_64_JUMP_SLOT`) with
        //     out-of-bounds `r_sym`:
        //     - In `ET_DYN`, `R_X86_64_GLOB_DAT` fails closed with `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`
        //       and `DT_JMPREL` fails closed with `E_PCC_ELF_FORBIDDEN_PLT_GOT`.
        //     - In `RelocTablePolicy::Relocatable` (`ET_REL`), out-of-bounds `r_sym` fails closed
        //       with `E_PCC_ELF_BAD_RELOC_SYMBOL`.
        let oob_r_info = (99u64 << 32) | u64::from(R_X86_64_GLOB_DAT);
        let oob_sym_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, oob_r_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_sym_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
        let parsed_oob = parse_elf64_full(&oob_sym_elf).unwrap();
        let dynsym_oob = parsed_oob
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let mut oob_rela_entry = Vec::with_capacity(ELF64_RELA_SIZE);
        oob_rela_entry.extend_from_slice(&outside_vaddr.to_le_bytes());
        oob_rela_entry.extend_from_slice(&oob_r_info.to_le_bytes());
        oob_rela_entry.extend_from_slice(&0i64.to_le_bytes());
        let mut oob_reloc_budget = RelocScanBudget::new(parsed_oob.file_len);
        assert_eq!(
            scan_reloc_table(
                &oob_rela_entry,
                ELF64_RELA_SIZE,
                ELF64_RELA_SIZE,
                RelocTableScanCtx {
                    symtab: Some(dynsym_oob),
                    fn_overlap: None,
                    policy: RelocTablePolicy::Relocatable,
                    relative_prefix: None,
                },
                &mut oob_reloc_budget,
                ".rela.text",
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELOC_SYMBOL"
        );

        let oob_jmprel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(
                    outside_vaddr,
                    (42u64 << 32) | u64::from(R_X86_64_JUMP_SLOT),
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_jmprel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );
    }

    #[test]
    fn r19_p1_5_and_r18_p1_3_reloc_write_interval_copy_rejection_and_strict_sym_stride() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        // Certified function sits at [0x1000, 0x1005) and `text_section_start == 0x1000`.
        let fn_start: u64 = 0x1000;
        let outside_vaddr: u64 = SYNTHETIC_GOT_VADDR;

        // (a1) Relocation starting BEFORE `text_section_start` (`fn_start - 4 = 0x0ffc`) with an
        //      8-byte `R_X86_64_RELATIVE` writes [0x0ffc, 0x1004), spilling 4 bytes into
        //      [0x1000, 0x1005) -> MUST be rejected fail-closed with `E_PCC_RELOC_IN_FUNC`!
        let spill_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(fn_start - 4, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&spill_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_RELOC_IN_FUNC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // Loader-view `DT_JMPREL` is unconditionally rejected fail-closed (`E_PCC_ELF_FORBIDDEN_PLT_GOT`).
        let spill_jmprel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_jmprel_entries: vec![(
                    fn_start - 4,
                    (1u64 << 32) | u64::from(R_X86_64_JUMP_SLOT),
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_jmprel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_FORBIDDEN_PLT_GOT"
        );

        // (a2) 4-byte `R_X86_64_PC32` at `fn_start - 3` writes [0x0ffd, 0x1001) -> overlaps -> REJECT!
        let spill_4b_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(
                    fn_start - 3,
                    (1u64 << 32) | u64::from(R_X86_64_PC32),
                )],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &spill_4b_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_RELOC_IN_FUNC"
        );

        // (a3) 8-byte `R_X86_64_RELATIVE` at `fn_start - 8` writes [0x0ff8, 0x1000) -> strictly disjoint
        //      from `[fn_start, fn_end)` (does NOT trigger `E_PCC_RELOC_IN_FUNC`), and is rejected
        //      as a non-writable destination (`E_PCC_ELF_RELOC_NONWRITABLE_DEST`); while an 8-byte
        //      `R_X86_64_RELATIVE` (`r_sym == 0`) targeting writable `.got`/`.data` (`outside_vaddr`)
        //      succeeds (and symbol-referencing `R_X86_64_PC32` outside fn fails with
        //      `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`).
        let disjoint_unmapped_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(fn_start - 8, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_unmapped_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("8-byte reloc at unmapped [fn_start-8, fn_start) must fail as non-writable")
            .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
        let disjoint_writable_pc32_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(
                    outside_vaddr,
                    (1u64 << 32) | u64::from(R_X86_64_PC32),
                )],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_writable_pc32_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("symbol-referencing R_X86_64_PC32 in ET_DYN must fail closed")
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
        let disjoint_writable_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &disjoint_writable_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("disjoint R_X86_64_RELATIVE in writable .got/.data must be accepted")
            .bytes,
            code
        );

        // (a4) Overflowing write interval (`r_offset = u64::MAX - 3` with 8-byte reloc) MUST fail
        //      closed with `E_PCC_ELF_RELOC_OVERFLOW`!
        let overflow_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(u64::MAX - 3, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overflow_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_RELOC_OVERFLOW"
        );

        // (b) `R_X86_64_COPY` (5) MUST be rejected fail-closed with `E_PCC_ELF_UNSUPPORTED_RELOCATION`!
        let copy_r_info = (1u64 << 32) | u64::from(R_X86_64_COPY);
        let copy_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, copy_r_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&copy_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_UNSUPPORTED_RELOCATION"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &copy_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_UNSUPPORTED_RELOCATION"
        );

        // (c) Symbol tables (`.dynsym` AND `.symtab`) declaring `sh_entsize == 0` or
        //     `sh_entsize == 32` MUST be rejected fail-closed with `E_PCC_ELF_BAD_SYM_STRIDE`!
        for bad_entsize in [0u64, 32u64] {
            let bad_dynsym_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dynsym_sh_entsize_override: Some(bad_entsize),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_dynsym_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .dynsym sh_entsize={bad_entsize}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dynsym_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .dynsym sh_entsize={bad_entsize}"
            );

            let bad_symtab_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    symtab_sh_entsize_override: Some(bad_entsize),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_symtab_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .symtab sh_entsize={bad_entsize}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_symtab_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for .symtab sh_entsize={bad_entsize}"
            );
        }
    }

    #[test]
    fn r21_pt_dynamic_requires_dt_null_terminator_and_mandatory_dt_syment() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 0. Valid baseline with DT_SYMTAB + DT_SYMENT(24) + DT_STRTAB + DT_NULL succeeds.
        let valid_elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_symbol_text(&valid_elf, "sum_ab")
                .expect("valid ET_DYN with DT_SYMENT=24 and DT_NULL must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid loader-view ET_DYN with DT_SYMENT=24 and DT_NULL must succeed")
            .bytes,
            code
        );

        // 1. R20 P1 #5: PT_DYNAMIC exhausting without explicit DT_NULL (0) terminator MUST fail
        //    closed with `E_PCC_ELF_DYNAMIC_UNTERMINATED`!
        let unterminated_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_null: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&unterminated_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_DYNAMIC_UNTERMINATED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unterminated_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_UNTERMINATED"
        );

        // 2. R18 residual: PT_DYNAMIC with DT_SYMTAB + DT_STRTAB + DT_NULL but missing DT_SYMENT
        //    MUST fail closed with `E_PCC_ELF_MISSING_DT_SYMENT`!
        let missing_syment_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_syment_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MISSING_DT_SYMENT"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_syment_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MISSING_DT_SYMENT"
        );

        // 3. Noncanonical DT_SYMENT (0, 16, 32) continues to fail closed with `E_PCC_ELF_BAD_SYM_STRIDE`.
        for bad_syment in [0u64, 16u64, 32u64] {
            let bad_syment_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_syment_override: Some(bad_syment),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_syment_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for DT_SYMENT={bad_syment}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_syment_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_SYM_STRIDE",
                "expected E_PCC_ELF_BAD_SYM_STRIDE for DT_SYMENT={bad_syment}"
            );
        }
    }

    #[test]
    fn r21_p1_2_rejects_multiple_pt_dynamic_headers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Case A (Astra P1-2 PoC): first PT_DYNAMIC supplies DT_SYMENT=24 + DT_NULL,
        // second PT_DYNAMIC carries DT_SYMTAB + DT_STRTAB without DT_SYMENT.
        // Must fail closed with `E_PCC_ELF_MULTIPLE_PT_DYNAMIC` rather than merging tags.
        let split_syment_before = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                second_pt_dynamic: Some((
                    true,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_syment_before, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &split_syment_before,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );

        // Case B (reversed order): first PT_DYNAMIC omits DT_SYMENT, second supplies DT_SYMENT=24.
        // Counting PT_DYNAMIC headers first guarantees `E_PCC_ELF_MULTIPLE_PT_DYNAMIC` regardless of order.
        let split_syment_after = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_syment: true,
                second_pt_dynamic: Some((
                    false,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&split_syment_after, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &split_syment_after,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );

        // Case C: even two individually well-formed PT_DYNAMIC headers must fail closed.
        let two_valid_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                second_pt_dynamic: Some((
                    false,
                    vec![(DT_SYMENT, ELF64_SYM_SIZE as u64), (DT_NULL, 0)],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &two_valid_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_MULTIPLE_PT_DYNAMIC"
        );
    }

    #[test]
    fn r21_p1_3_rejects_page_rounded_pt_load_overlap_and_page_incongruence() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // (a) Two PT_LOAD segments with strictly disjoint byte ranges:
        //     - [0x1000..0x1200) (PF_R | PF_X, p_offset=0x1000)
        //     - [0x1200..0x1400) (PF_R | PF_W, p_offset=0x1200)
        //     Both are 4 KiB page-congruent and byte-disjoint, yet share 4 KiB page 0x1000
        //     ([0x1000..0x2000)). Must be rejected fail-closed with `E_PCC_ELF_PAGE_OVERLAP`!
        let same_page_overlap = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x200),
                extra_pt_loads: vec![(4 | PF_W, 0x1200, 0x1200, 0x200, 0x200, 0x1000)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&same_page_overlap, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PAGE_OVERLAP"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &same_page_overlap,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_OVERLAP"
        );

        // (b) PT_LOAD with p_offset=0x1080, p_vaddr=0x1000 violates 4 KiB page congruence
        //     ((0x1080 & 0xfff) = 0x80 != (0x1000 & 0xfff) = 0x0).
        //     Must be rejected fail-closed with `E_PCC_ELF_PAGE_CONGRUENCE`!
        let bad_page_congruence = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_offset_override: Some(0x1080),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_page_congruence, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_page_congruence,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );

        // (c1) Non-power-of-two p_align (0x3000) on PT_LOAD -> `E_PCC_ELF_PAGE_CONGRUENCE`.
        let bad_non_pow2_align = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_align_override: Some(0x3000),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_non_pow2_align,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );

        // (c2) 4 KiB page-congruent (both 0 mod 0x1000) but violates p_align=0x2000 congruence
        //      (p_offset=0x1000 % 0x2000 == 0x1000 != p_vaddr=0x4000 % 0x2000 == 0).
        let bad_p_align_congruence = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_pt_loads: vec![(4, 0x1000, 0x4000, 0x100, 0x100, 0x2000)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_p_align_congruence,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PAGE_CONGRUENCE"
        );
    }

    #[test]
    fn r21_p1_4_rejects_forbidden_dynamic_dependency_and_audit_tags() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        for (tag_name, tag_val) in [
            ("DT_FILTER", DT_FILTER),
            ("DT_AUXILIARY", DT_AUXILIARY),
            ("DT_AUDIT", DT_AUDIT),
            ("DT_DEPAUDIT", DT_DEPAUDIT),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 1)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
                "expected E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP for {tag_name} (0x{tag_val:x})"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
                "expected E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP in loader-view-only mode for {tag_name} (0x{tag_val:x})"
            );
        }
    }

    #[test]
    fn r22_p1_1_rejects_zero_memsz_pt_load_headers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Reject ANY `PT_LOAD` program header with `p_memsz == 0 && p_filesz == 0` at both
        // page-aligned (`0x2000`, `0x4000`) and non-page-aligned (`0x1080`) addresses, since
        // glibc 2.40 computes `[align_down(vaddr), align_up(vaddr + filesz))` which still maps
        // a page at a non-page-aligned vaddr even when `p_memsz == 0 && p_filesz == 0`.
        for (label, p_offset, p_vaddr) in [
            ("page-aligned 0x2000", 0x2000u64, 0x2000u64),
            ("page-aligned 0x4000", 0x2000u64, 0x4000u64),
            ("non-page-aligned 0x1080", 0x1080u64, 0x1080u64),
            ("non-page-aligned 0x1080 offset=0", 0x0u64, 0x1080u64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_pt_loads: vec![(4 | PF_W, p_offset, p_vaddr, 0, 0, 0x1000)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_EMPTY_PT_LOAD",
                "expected E_PCC_ELF_EMPTY_PT_LOAD for {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_EMPTY_PT_LOAD",
                "expected E_PCC_ELF_EMPTY_PT_LOAD in loader-view-only mode for {label}"
            );
        }
    }

    #[test]
    fn r22_p1_2_validates_dt_relacount_and_dt_relcount_prefix_bounds_and_types() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr = SYNTHETIC_GOT_VADDR;
        let rel_r_info = u64::from(R_X86_64_RELATIVE);
        let glob_dat_r_info = (1u64 << 32) | u64::from(R_X86_64_GLOB_DAT);

        // (a) `DT_RELACOUNT` > `DT_RELASZ / 24` (and `u64::MAX` overflow) -> `E_PCC_ELF_BAD_RELACOUNT`.
        for bad_cnt in [2u64, u64::MAX] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                    publish_dt_rela: true,
                    extra_dyn_entries: vec![(DT_RELACOUNT, bad_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={bad_cnt} > DT_RELASZ/24"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELACOUNT"
            );
        }

        // (b) `DT_RELACOUNT = 0` or `1` with no `DT_RELA`/`DT_RELASZ` -> `E_PCC_ELF_BAD_RELACOUNT`.
        for missing_cnt in [0u64, 1u64] {
            let missing_rela_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(DT_RELACOUNT, missing_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&missing_rela_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={missing_cnt} without DT_RELA"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &missing_rela_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELACOUNT",
                "expected loader-view E_PCC_ELF_BAD_RELACOUNT for DT_RELACOUNT={missing_cnt} without DT_RELA"
            );
        }

        // (c) `DT_RELACOUNT = 1` where entry 0 is `R_X86_64_GLOB_DAT` instead of `R_X86_64_RELATIVE`
        //     -> `E_PCC_ELF_BAD_RELACOUNT`.
        let wrong_type_rela_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, glob_dat_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&wrong_type_rela_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &wrong_type_rela_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );

        // (c2) Duplicate `DT_RELACOUNT` tags -> `E_PCC_ELF_BAD_RELACOUNT`.
        let dup_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1), (DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_relacount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELACOUNT"
        );

        // (d) Symmetric `DT_RELCOUNT` checks against `DT_REL`/`DT_RELSZ`:
        //     (d1) `DT_RELCOUNT` > `DT_RELSZ / 16` -> `E_PCC_ELF_BAD_RELCOUNT`.
        for bad_cnt in [2u64, u64::MAX] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                    extra_dyn_entries: vec![(DT_RELCOUNT, bad_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={bad_cnt} > DT_RELSZ/16"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELCOUNT"
            );
        }

        //     (d2) `DT_RELCOUNT = 0` or `1` with no `DT_REL`/`DT_RELSZ` -> `E_PCC_ELF_BAD_RELCOUNT`.
        for missing_cnt in [0u64, 1u64] {
            let missing_rel_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(DT_RELCOUNT, missing_cnt)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&missing_rel_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={missing_cnt} without DT_REL"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &missing_rel_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELCOUNT",
                "expected loader-view E_PCC_ELF_BAD_RELCOUNT for DT_RELCOUNT={missing_cnt} without DT_REL"
            );
        }

        //     (d3) `DT_RELCOUNT = 1` where entry 0 is `R_X86_64_GLOB_DAT` -> `E_PCC_ELF_BAD_RELCOUNT`.
        let wrong_type_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, glob_dat_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &wrong_type_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELCOUNT"
        );

        //     (d4) Duplicate `DT_RELCOUNT` tags -> `E_PCC_ELF_BAD_RELCOUNT`.
        let dup_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1), (DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_BAD_RELCOUNT"
        );

        // (e) Valid `DT_RELACOUNT = 1` with 1 `R_X86_64_RELATIVE` entry outside certified fn -> ACCEPTED!
        let valid_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, rel_r_info)],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_relacount_elf, "sum_ab")
                .expect("valid DT_RELACOUNT=1 with 1 R_X86_64_RELATIVE entry must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relacount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid loader-view DT_RELACOUNT=1 must succeed")
            .bytes,
            code
        );

        // (e2) Valid `DT_RELACOUNT = 1` with 1 `R_X86_64_RELATIVE` prefix entry followed by
        //      a non-relative `R_X86_64_NONE` entry outside certified fn -> ACCEPTED!
        let valid_relacount_mixed_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, rel_r_info),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relacount_mixed_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELACOUNT=1 prefix followed by R_X86_64_NONE outside fn must succeed")
            .bytes,
            code
        );

        // (e3) Valid `DT_RELCOUNT = 1` with 1 `R_X86_64_RELATIVE` entry outside certified fn -> ACCEPTED!
        let valid_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, rel_r_info)],
                extra_dyn_entries: vec![(DT_RELCOUNT, 1)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELCOUNT=1 with 1 R_X86_64_RELATIVE entry must succeed")
            .bytes,
            code
        );

        // (e4) Valid `DT_RELACOUNT = 0` WITH `DT_RELA`/`DT_RELASZ` and `DT_RELCOUNT = 0` WITH
        //      `DT_REL`/`DT_RELSZ` (carrying self-contained `R_X86_64_NONE`) are accepted cleanly.
        let valid_zero_relacount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(outside_vaddr, u64::from(R_X86_64_NONE))],
                publish_dt_rela: true,
                extra_dyn_entries: vec![(DT_RELACOUNT, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_zero_relacount_elf, "sum_ab")
                .expect("valid DT_RELACOUNT=0 with DT_RELA/DT_RELASZ must succeed")
                .bytes,
            code
        );
        let valid_zero_relcount_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(outside_vaddr, u64::from(R_X86_64_NONE))],
                extra_dyn_entries: vec![(DT_RELCOUNT, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_zero_relcount_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_RELCOUNT=0 with DT_REL/DT_RELSZ must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r23_p2_2_elf_phnum_validates_extent_before_allocation() {
        // Build a tiny 192-byte ELF64 buffer (64B Ehdr + 2 * 64B Shdr) whose extended program
        // header count (`e_phnum = PN_XNUM = 0xffff`, `shdr[0].sh_info = 0x1000_0000`) claims
        // 268,435,456 program headers (~15 GiB of Elf64Phdr!). Validation MUST fail cleanly
        // BEFORE any `Vec::with_capacity(phnum)` allocation:
        // - For `ET_DYN`/`ET_EXEC` (R31 P0), `PN_XNUM` fails closed unconditionally with
        //   `E_PCC_ELF_PN_XNUM_FORBIDDEN` BEFORE consulting section header 0.
        // - For `ET_REL`, extent bounds reject with `E_PCC_NOT_ELF64` before allocation.
        let build_tiny_xnum_elf =
            |e_type: u16, phoff: u64, phentsize: u16, sh0_info_phnum: u32| -> Vec<u8> {
                let mut buf = vec![0u8; ELF64_EHDR_SIZE + 2 * ELF64_SHDR_MIN_SIZE];
                buf[0..4].copy_from_slice(&ELF_MAGIC);
                buf[4] = ELFCLASS64;
                buf[5] = ELFDATA2LSB;
                buf[6] = EV_CURRENT;
                buf[16..18].copy_from_slice(&e_type.to_le_bytes());
                buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
                buf[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
                buf[32..40].copy_from_slice(&phoff.to_le_bytes());
                buf[40..48].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_shoff = 64
                buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
                buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
                buf[56..58].copy_from_slice(&PN_XNUM.to_le_bytes()); // e_phnum = 0xffff
                buf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes()); // e_shentsize
                buf[60..62].copy_from_slice(&2u16.to_le_bytes()); // e_shnum = 2
                buf[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx = 1
                // Section header 0 starts at offset 64; sh_info is at +44..+48.
                let sh0_base = ELF64_EHDR_SIZE;
                buf[sh0_base + 44..sh0_base + 48].copy_from_slice(&sh0_info_phnum.to_le_bytes());
                buf
            };

        // ET_DYN / ET_EXEC: unconditional PN_XNUM rejection before consulting section 0 or allocating.
        for e_type in [ET_DYN, ET_EXEC] {
            let dyn_xnum = build_tiny_xnum_elf(e_type, 64, 56, 0x1000_0000);
            assert_eq!(
                parse_elf64_full(&dyn_xnum).unwrap_err().code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN"
            );
            assert_eq!(
                extract_elf_symbol_text(&dyn_xnum, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN"
            );
        }

        // ET_REL: extended phnum=0x1000_0000 validates bounds before allocation (no OOM).
        let oob_elf = build_tiny_xnum_elf(ET_REL, 64, 56, 0x1000_0000);
        let err_oob = parse_elf64_full(&oob_elf)
            .expect_err("extended phnum=0x1000_0000 on tiny buffer must reject before allocation");
        assert_eq!(err_oob.code, "E_PCC_NOT_ELF64");
        assert_eq!(
            extract_elf_symbol_text(&oob_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_NOT_ELF64"
        );

        let null_phoff_elf = build_tiny_xnum_elf(ET_REL, 0, 56, 0x1000_0000);
        let err_null = parse_elf64_full(&null_phoff_elf)
            .expect_err("non-zero extended phnum with e_phoff=0 must reject before allocation");
        assert_eq!(err_null.code, "E_PCC_NOT_ELF64");

        for bad_phentsize in [0u16, 40u16, 64u16] {
            let bad_ent_elf = build_tiny_xnum_elf(ET_REL, 64, bad_phentsize, 0x1000_0000);
            let err_ent = parse_elf64_full(&bad_ent_elf)
                .expect_err("non-56 e_phentsize must reject before allocation");
            assert_eq!(err_ent.code, "E_PCC_NOT_ELF64");
        }
    }

    #[test]
    fn r27_p1_a_validates_dt_hash_and_dt_gnu_hash_dynsym_extent() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        let encode_sysv_hash = |nbucket: u32, nchain: u32, buckets: &[u32], chains: &[u32]| {
            let mut buf = Vec::with_capacity(8 + (buckets.len() + chains.len()) * 4);
            buf.extend_from_slice(&nbucket.to_le_bytes());
            buf.extend_from_slice(&nchain.to_le_bytes());
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };

        let encode_gnu_hash =
            |nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32, bloom: &[u64], buckets: &[u32], chains: &[u32]| {
                let mut buf = Vec::with_capacity(
                    16 + bloom.len() * 8 + (buckets.len() + chains.len()) * 4,
                );
                buf.extend_from_slice(&nbuckets.to_le_bytes());
                buf.extend_from_slice(&symoffset.to_le_bytes());
                buf.extend_from_slice(&bloom_size.to_le_bytes());
                buf.extend_from_slice(&bloom_shift.to_le_bytes());
                for &w in bloom {
                    buf.extend_from_slice(&w.to_le_bytes());
                }
                for &b in buckets {
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                for &c in chains {
                    buf.extend_from_slice(&c.to_le_bytes());
                }
                buf
            };

        // Construct a hidden trailing `STT_GNU_IFUNC` symbol (24 bytes) placed right after
        // `SHT_DYNSYM` inside mapped RO `PT_LOAD` memory without increasing `SHT_DYNSYM.sh_size`.
        let mut hidden_ifunc_sym = Vec::with_capacity(ELF64_SYM_SIZE);
        hidden_ifunc_sym.extend_from_slice(&1u32.to_le_bytes()); // st_name -> "sum_ab"
        hidden_ifunc_sym.push((1u8 << 4) | STT_GNU_IFUNC); // STB_GLOBAL | STT_GNU_IFUNC
        hidden_ifunc_sym.push(0); // st_other
        hidden_ifunc_sym.extend_from_slice(&3u16.to_le_bytes()); // shndx = .text
        hidden_ifunc_sym.extend_from_slice(&0x1000u64.to_le_bytes()); // st_value
        hidden_ifunc_sym.extend_from_slice(&(code.len() as u64).to_le_bytes()); // st_size

        // 1. DT_HASH.nchain > SHT_DYNSYM.sh_size / 24 (hiding a trailing STT_GNU_IFUNC symbol!)
        //    MUST fail closed with `E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`.
        let hidden_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_hash_raw_override: Some(encode_sysv_hash(1, 3, &[1], &[0, 2, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&hidden_dt_hash_elf, "sum_ab")
                .expect_err("DT_HASH.nchain > dynsym_count hiding IFUNC must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &hidden_dt_hash_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_HASH.nchain > dynsym_count must fail closed")
            .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 1b. DT_HASH.nchain < SHT_DYNSYM.sh_size / 24 also fails closed.
        let short_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 1, &[0], &[0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&short_dt_hash_elf, "sum_ab")
                .expect_err("DT_HASH.nchain < dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 2. DT_HASH bucket or chain pointing >= nchain MUST be rejected (`E_PCC_ELF_BAD_DYNSYM_HASH`).
        let bad_bucket_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[2], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_bucket_hash_elf, "sum_ab")
                .expect_err("DT_HASH bucket >= nchain must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let bad_chain_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[1], &[0, 2])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&bad_chain_hash_elf, "sum_ab")
                .expect_err("DT_HASH chain >= nchain must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 2b. Duplicate DT_HASH and nbucket == 0 fail closed (`E_PCC_ELF_BAD_DYNSYM_HASH`).
        let dup_dt_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_HASH, 0x100)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_dt_hash_elf, "sum_ab")
                .expect_err("duplicate DT_HASH must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let zero_bucket_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(0, 2, &[], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&zero_bucket_hash_elf, "sum_ab")
                .expect_err("DT_HASH nbucket == 0 must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 3. DT_GNU_HASH bucket pointing >= dynsym_count (to hidden trailing IFUNC) MUST fail closed.
        let gnu_oob_bucket_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    6,
                    &[0xffff_ffff_ffff_ffff],
                    &[2],
                    &[0x1234_5678, 0x1234_5679],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_oob_bucket_elf, "sum_ab")
                .expect_err("DT_GNU_HASH bucket >= dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 3b. DT_GNU_HASH chain missing stop bit so chain walks past dynsym_count into hidden IFUNC
        //     MUST fail closed with `E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`.
        let gnu_no_stop_bit_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym.clone(),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    6,
                    &[0xffff_ffff_ffff_ffff],
                    &[1],
                    &[0x1234_5678, 0x1234_5679], // chain[0] LSB=0 -> walks to hidden sym 2!
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_no_stop_bit_elf, "sum_ab")
                .expect_err("DT_GNU_HASH chain missing stop bit must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &gnu_no_stop_bit_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_GNU_HASH missing stop bit must fail closed")
            .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        // 3c. DT_GNU_HASH symoffset > dynsym_count fails closed (`E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH`),
        //     and bloom_size == 0 / bucket < symoffset / overlapping buckets / duplicate DT_GNU_HASH fail closed.
        let gnu_bad_symoffset_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(1, 3, 1, 6, &[1], &[0], &[])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_bad_symoffset_elf, "sum_ab")
                .expect_err("DT_GNU_HASH symoffset > dynsym_count must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );

        let gnu_zero_bloom_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(1, 1, 0, 6, &[], &[1], &[1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_zero_bloom_elf, "sum_ab")
                .expect_err("DT_GNU_HASH bloom_size == 0 must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        let gnu_overlapping_buckets_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    2,
                    1,
                    1,
                    6,
                    &[1],
                    &[1, 1],
                    &[0x1234_5679],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_overlapping_buckets_elf, "sum_ab")
                .expect_err("DT_GNU_HASH overlapping buckets must fail closed")
                .code,
            "E_PCC_ELF_BAD_DYNSYM_HASH"
        );

        // 4. PT_DYNAMIC with DT_SYMTAB lacking BOTH DT_HASH and DT_GNU_HASH MUST fail closed
        //    with `E_PCC_ELF_MISSING_DYNSYM_HASH`.
        let missing_hash_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_hash_elf, "sum_ab")
                .expect_err("DT_SYMTAB without DT_HASH or DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_MISSING_DYNSYM_HASH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_hash_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view DT_SYMTAB without hash table must fail closed")
            .code,
            "E_PCC_ELF_MISSING_DYNSYM_HASH"
        );

        // 5. Valid DT_HASH-only, valid DT_GNU_HASH-only (including multi-symbol chain),
        //    and valid BOTH DT_HASH + DT_GNU_HASH matching dynsym_count MUST succeed!
        let valid_sysv_elf =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_symbol_text(&valid_sysv_elf, "sum_ab")
                .expect("valid DT_HASH matching dynsym_count must succeed")
                .bytes,
            code
        );

        let h_sum = gnu_hash(b"sum_ab");
        let h_helper = gnu_hash(b"helper_fn");
        let bloom_shift: u32 = 6;
        let bloom_bits = |h: u32| (1u64 << (u64::from(h) % 64)) | (1u64 << ((u64::from(h) >> bloom_shift) % 64));
        let gnu_bloom_multi = bloom_bits(h_sum) | bloom_bits(h_helper);
        let (gnu_buckets_multi, gnu_chains_multi) = if (h_sum % 2) == (h_helper % 2) {
            let mut b = [0u32; 2];
            b[(h_sum % 2) as usize] = 1;
            (b, [h_sum & !1u32, (h_helper & !1u32) | 1u32])
        } else {
            let mut b = [0u32; 2];
            b[(h_sum % 2) as usize] = 1;
            b[(h_helper % 2) as usize] = 2;
            (b, [(h_sum & !1u32) | 1u32, (h_helper & !1u32) | 1u32])
        };
        let valid_gnu_only_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                extra_dynsym_entries: vec![(
                    "helper_fn".to_string(),
                    (1u8 << 4) | 2u8, // STB_GLOBAL | STT_FUNC
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    2,
                    1,
                    1,
                    bloom_shift,
                    &[gnu_bloom_multi],
                    &gnu_buckets_multi,
                    &gnu_chains_multi,
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_gnu_only_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("valid DT_GNU_HASH matching 3-symbol .dynsym must succeed")
            .bytes,
            code
        );

        let valid_both_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[bloom_bits(h_sum)],
                    &[1],
                    &[(h_sum & !1u32) | 1u32], // exact gnu_hash("sum_ab") + stop bit at sym 1
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&valid_both_elf, "sum_ab")
                .expect("valid DT_HASH + DT_GNU_HASH matching dynsym_count must succeed")
                .bytes,
            code
        );

        // 5b. Valid DT_HASH paired with mismatched DT_GNU_HASH STILL fails closed!
        let mixed_mismatch_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynsym_trailing_hidden_bytes: hidden_ifunc_sym,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[bloom_bits(h_sum)],
                    &[1],
                    &[h_sum & !1u32, (h_sum & !1u32) | 1u32], // missing stop bit on sym 1
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&mixed_mismatch_elf, "sum_ab")
                .expect_err("valid DT_HASH + mismatched DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH"
        );
    }

    #[test]
    fn r29_p1_2_loader_equivalent_hash_lookup_and_sysv_cycle_rejection() {
        // Known glibc reference vectors for SysV `elf_hash` and GNU `gnu_hash`.
        assert_eq!(elf_hash(b""), 0);
        assert_eq!(elf_hash(b"printf"), 0x0779_05a6);
        assert_eq!(gnu_hash(b""), 5381);
        assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);

        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let encode_sysv_hash = |nbucket: u32, nchain: u32, buckets: &[u32], chains: &[u32]| {
            let mut buf = Vec::with_capacity(8 + (buckets.len() + chains.len()) * 4);
            buf.extend_from_slice(&nbucket.to_le_bytes());
            buf.extend_from_slice(&nchain.to_le_bytes());
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };
        let encode_gnu_hash =
            |nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32, bloom: &[u64], buckets: &[u32], chains: &[u32]| {
                let mut buf = Vec::with_capacity(
                    16 + bloom.len() * 8 + (buckets.len() + chains.len()) * 4,
                );
                buf.extend_from_slice(&nbuckets.to_le_bytes());
                buf.extend_from_slice(&symoffset.to_le_bytes());
                buf.extend_from_slice(&bloom_size.to_le_bytes());
                buf.extend_from_slice(&bloom_shift.to_le_bytes());
                for &w in bloom {
                    buf.extend_from_slice(&w.to_le_bytes());
                }
                for &b in buckets {
                    buf.extend_from_slice(&b.to_le_bytes());
                }
                for &c in chains {
                    buf.extend_from_slice(&c.to_le_bytes());
                }
                buf
            };

        let h_gnu = gnu_hash(b"sum_ab");
        let bloom_shift: u32 = 6;
        let bit1 = 1u64 << (u64::from(h_gnu) % 64);
        let bit2 = 1u64 << ((u64::from(h_gnu) >> bloom_shift) % 64);
        assert_ne!(bit1, bit2, "test symbol sum_ab should set two distinct bloom bits");
        let full_bloom = bit1 | bit2;

        // (a) GNU-only ELF with mismatched chain hash MUST fail closed (`E_PCC_ELF_HASH_LOOKUP_MISMATCH`).
        let gnu_bad_chain_hash = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[((h_gnu ^ 0x0010_0000) & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&gnu_bad_chain_hash, "sum_ab")
                .expect_err("GNU-only ELF with mismatched chain hash must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &gnu_bad_chain_hash,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view GNU-only ELF with mismatched chain hash must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );

        // (b) GNU-only ELF with missing bloom bit (either bit1 or bit2 cleared) MUST fail closed.
        for (label, partial_bloom) in [("missing bit1", bit2), ("missing bit2", bit1), ("zero bloom", 0u64)] {
            let gnu_missing_bloom = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                        1,
                        1,
                        1,
                        bloom_shift,
                        &[partial_bloom],
                        &[1],
                        &[(h_gnu & !1u32) | 1u32],
                    )),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &gnu_missing_bloom,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU-only ELF with missing bloom bit must fail closed")
                .code,
                "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                "expected E_PCC_ELF_HASH_LOOKUP_MISMATCH for {label}"
            );
        }

        // (c) SysV DT_HASH with a self-cycle (`chains[1] = 1`), 2-cycle (`1 -> 2 -> 1`), or
        //     cross-bucket converging chains MUST fail closed with `E_PCC_ELF_SYSV_HASH_CYCLE`.
        let sysv_self_cycle = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(1, 2, &[1], &[0, 1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sysv_self_cycle, "sum_ab")
                .expect_err("SysV DT_HASH self-cycle chains[1]=1 must fail closed")
                .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );
        let sysv_two_cycle = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dynsym_entries: vec![(
                    "helper_fn".to_string(),
                    (1u8 << 4) | 2u8,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                dt_hash_raw_override: Some(encode_sysv_hash(1, 3, &[1], &[0, 2, 1])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_two_cycle,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("SysV DT_HASH 2-node cycle 1->2->1 must fail closed")
            .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );
        let sysv_converging_buckets = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &[1, 1], &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&sysv_converging_buckets, "sum_ab")
                .expect_err("SysV DT_HASH cross-bucket revisited node must fail closed")
                .code,
            "E_PCC_ELF_SYSV_HASH_CYCLE"
        );

        // (d) SysV DT_HASH with `nbucket = 2` placing `sum_ab` in the WRONG bucket MUST fail
        //     closed with `E_PCC_ELF_HASH_LOOKUP_MISMATCH`, while the RIGHT bucket succeeds.
        let right_bucket = (elf_hash(b"sum_ab") % 2) as usize;
        let wrong_bucket = 1 - right_bucket;
        let mut wrong_buckets = [0u32; 2];
        wrong_buckets[wrong_bucket] = 1;
        let sysv_wrong_bucket = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &wrong_buckets, &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_wrong_bucket,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("SysV DT_HASH placing fn_name in wrong bucket must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );

        let mut right_buckets = [0u32; 2];
        right_buckets[right_bucket] = 1;
        let sysv_right_bucket = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &right_buckets, &[0, 0])),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &sysv_right_bucket,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("SysV DT_HASH placing fn_name in exact elf_hash%2 bucket must succeed")
            .bytes,
            code
        );

        // (e) When BOTH DT_HASH and DT_GNU_HASH are present, mismatching EITHER fails closed!
        let both_bad_gnu = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[((h_gnu ^ 0x0001_0000) & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&both_bad_gnu, "sum_ab")
                .expect_err("valid DT_HASH + mismatching DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
        let both_bad_sysv = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_hash_raw_override: Some(encode_sysv_hash(2, 2, &wrong_buckets, &[0, 0])),
                dt_gnu_hash_raw_override: Some(encode_gnu_hash(
                    1,
                    1,
                    1,
                    bloom_shift,
                    &[full_bloom],
                    &[1],
                    &[(h_gnu & !1u32) | 1u32],
                )),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&both_bad_sysv, "sum_ab")
                .expect_err("mismatching DT_HASH + valid DT_GNU_HASH must fail closed")
                .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
    }

    #[test]
    fn r29_p1_3_reloc_dest_writable_and_disjoint_from_loader_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let rel_info = u64::from(R_X86_64_RELATIVE);

        // Baseline valid relocation targeting dedicated RW `.got`/`.data` slot succeeds, and
        // R_X86_64_NONE anywhere is ignored.
        let valid_reloc_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (0x0, u64::from(R_X86_64_NONE)),
                    (SYNTHETIC_GOT_VADDR, rel_info),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_reloc_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("R_X86_64_NONE + writable non-metadata relocation must succeed")
            .bytes,
            code
        );

        // (a) Relocation targeting `PT_DYNAMIC` (inside RW PT_LOAD at 0x2000) MUST fail closed
        //     with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`.
        let overwrite_pt_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(0x2000, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&overwrite_pt_dyn, "sum_ab")
                .expect_err("relocation targeting PT_DYNAMIC must fail closed")
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overwrite_pt_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view relocation targeting PT_DYNAMIC must fail closed")
            .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );

        // (b) Relocation targeting `.rela.dyn` (`DT_RELA`) itself inside RW PT_LOAD MUST fail
        //     closed with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`.
        let parsed_valid = parse_elf64_full(&valid_reloc_elf).unwrap();
        let rela_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .unwrap()
            .sh_addr;
        let overwrite_rela_dyn = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(rela_vaddr, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &overwrite_rela_dyn,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("relocation targeting .rela.dyn/DT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );

        // (c) Relocation targeting read-only `PT_LOAD` metadata (ELF header at 0x0, phdrs at 0x40,
        //     `.dynsym`, `.dynstr`, `.hash`) MUST fail closed with `E_PCC_ELF_RELOC_NONWRITABLE_DEST`.
        let dynsym_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap()
            .sh_addr;
        let dynstr_vaddr = parsed_valid
            .sections
            .iter()
            .find(|s| s.name == ".dynstr")
            .unwrap()
            .sh_addr;
        let dyn_sec = parsed_valid
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNAMIC)
            .unwrap();
        let dyn_info = scan_dynamic_entries(dyn_sec.data).unwrap();
        let hash_vaddr = dyn_info.dt_hash.unwrap();

        for (label, target_vaddr) in [
            ("ELF header (RO)", 0x0u64),
            ("Program headers (RO)", 0x40u64),
            (".dynsym (RO)", dynsym_vaddr),
            (".dynstr (RO)", dynstr_vaddr),
            ("DT_HASH (RO)", hash_vaddr),
        ] {
            let ro_target_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(target_vaddr, rel_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &ro_target_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("relocation targeting RO PT_LOAD metadata must fail closed")
                .code,
                "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
                "expected E_PCC_ELF_RELOC_NONWRITABLE_DEST for {label} at 0x{target_vaddr:x}"
            );

            // (d) Even if an adversarial ELF marks PT_LOAD[0] as writable (PF_R | PF_W),
            //     targeting ELF header / phdrs / `.dynsym` / `.dynstr` / `DT_HASH` STILL fails
            //     closed with `E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA`!
            let mut rw_meta_elf = ro_target_elf;
            // PT_LOAD[0] is phdr index 0 at file offset 64; p_flags is at +4..+8.
            rw_meta_elf[ELF64_EHDR_SIZE + 4..ELF64_EHDR_SIZE + 8]
                .copy_from_slice(&(4u32 | PF_W).to_le_bytes());
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rw_meta_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("relocation targeting RW-mapped loader metadata must fail closed")
                .code,
                "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA",
                "expected E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA for RW-mapped {label} at 0x{target_vaddr:x}"
            );
        }

        // (e) Relocation targeting RX PT_LOAD outside certified function (`0x1010` inside extended
        //     RX segment [0x1000, 0x1100)) MUST fail closed with `E_PCC_ELF_RELOC_NONWRITABLE_DEST`.
        let rx_outside_fn_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x100),
                rela_dyn_entries: vec![(0x1010, rel_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &rx_outside_fn_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("relocation targeting RX PT_LOAD outside fn must fail closed")
            .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
    }

    #[test]
    fn r29_p1_4_rejects_dt_init_and_dt_fini_unconditionally_even_when_zero() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // glibc dispatches `DT_INIT` and `DT_FINI` on tag PRESENCE (`load_bias + d_val`), so
        // `d_val == 0` invokes `load_bias + 0`! All init/preinit/fini tags MUST fail closed
        // unconditionally on tag presence even when `d_val == 0`.
        for (tag_name, tag_val, expected_code) in [
            ("DT_INIT (d_val=0)", DT_INIT, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_INIT_ARRAY (d_val=0)", DT_INIT_ARRAY, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_INIT_ARRAYSZ (d_val=0)", DT_INIT_ARRAYSZ, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_PREINIT_ARRAY (d_val=0)", DT_PREINIT_ARRAY, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_PREINIT_ARRAYSZ (d_val=0)", DT_PREINIT_ARRAYSZ, "E_PCC_UNVERIFIED_INIT_ARRAY"),
            ("DT_FINI (d_val=0)", DT_FINI, "E_PCC_UNVERIFIED_FINI_ARRAY"),
            ("DT_FINI_ARRAY (d_val=0)", DT_FINI_ARRAY, "E_PCC_UNVERIFIED_FINI_ARRAY"),
            ("DT_FINI_ARRAYSZ (d_val=0)", DT_FINI_ARRAYSZ, "E_PCC_UNVERIFIED_FINI_ARRAY"),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 0)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab")
                    .expect_err("zero-valued init/fini dynamic tag must fail closed")
                    .code,
                expected_code,
                "expected {expected_code} for {tag_name}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view zero-valued init/fini dynamic tag must fail closed")
                .code,
                expected_code,
                "expected loader-view {expected_code} for {tag_name}"
            );
        }
    }

    #[test]
    fn r30_p1_a_strict_closed_dynamic_tag_allowlist_and_duplicate_rejection() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. PLT/GOT setup & rewrite tags MUST fail closed with `E_PCC_ELF_FORBIDDEN_PLT_GOT`.
        for (tag_name, tag_val, d_val) in [
            ("DT_PLTGOT", DT_PLTGOT, SYNTHETIC_GOT_VADDR),
            ("DT_JMPREL", DT_JMPREL, SYNTHETIC_GOT_VADDR),
            ("DT_PLTRELSZ", DT_PLTRELSZ, 0),
            ("DT_PLTREL", DT_PLTREL, DT_RELA as u64),
            ("DT_BIND_NOW", DT_BIND_NOW, 0),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, d_val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("PLT/GOT dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_FORBIDDEN_PLT_GOT",
                "expected E_PCC_ELF_FORBIDDEN_PLT_GOT for {tag_name}"
            );
        }

        // 2. Symbol versioning dynamic tags MUST fail closed with `E_PCC_ELF_UNSUPPORTED_VERSION_META`.
        for (tag_name, tag_val) in [
            ("DT_VERSYM", DT_VERSYM),
            ("DT_VERDEF", DT_VERDEF),
            ("DT_VERDEFNUM", DT_VERDEFNUM),
            ("DT_VERNEED", DT_VERNEED),
            ("DT_VERNEEDNUM", DT_VERNEEDNUM),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag_val, 0)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU version dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                "expected E_PCC_ELF_UNSUPPORTED_VERSION_META for {tag_name}"
            );
        }

        // 3. `DT_FLAGS` with `DF_TEXTREL` preserves `E_PCC_TEXTREL_FORBIDDEN`;
        //    any other `DT_FLAGS` (including 0 or `DF_BIND_NOW=8`), `DT_FLAGS_1`, and any
        //    unrecognized dynamic tag MUST fail closed with `E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG`.
        let df_textrel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_FLAGS, DF_TEXTREL)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &df_textrel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_TEXTREL_FORBIDDEN"
        );

        for (label, tag, val) in [
            ("DT_FLAGS(0)", DT_FLAGS, 0u64),
            ("DT_FLAGS(DF_BIND_NOW)", DT_FLAGS, 0x8u64),
            ("DT_FLAGS_1(0)", DT_FLAGS_1, 0u64),
            ("DT_FLAGS_1(DF_1_NOW)", DT_FLAGS_1, 0x1u64),
            ("DT_SONAME(14)", 14i64, 0u64),
            ("DT_RPATH(15)", 15i64, 0u64),
            ("DT_SYMBOLIC(16)", 16i64, 0u64),
            ("DT_RUNPATH(29)", 29i64, 0u64),
            ("unknown(0x1234)", 0x1234i64, 0xdead_beefu64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(tag, val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-allowlisted dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
                "expected E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG for {label}"
            );
        }

        // 4. Duplicate single-valued allowlisted dynamic tags MUST fail closed with
        //    `E_PCC_ELF_DUPLICATE_DYNAMIC_TAG`.
        for (label, dup_tag, dup_val) in [
            ("duplicate DT_SYMTAB", DT_SYMTAB, 0x200u64),
            ("duplicate DT_STRTAB", DT_STRTAB, 0x200u64),
            ("duplicate DT_STRSZ", DT_STRSZ, 16u64),
            ("duplicate DT_SYMENT", DT_SYMENT, ELF64_SYM_SIZE as u64),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: vec![(dup_tag, dup_val)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("duplicate dynamic tag must fail closed")
                .code,
                "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG",
                "expected E_PCC_ELF_DUPLICATE_DYNAMIC_TAG for {label}"
            );
        }
    }

    #[test]
    fn r30_p1_b_exact_gnu_bloom_filter_geometry() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let build_gnu = |nbuckets: u32,
                         symoffset: u32,
                         bloom_size: u32,
                         bloom_shift: u32,
                         bloom: &[u64],
                         buckets: &[u32],
                         chains: &[u32]| {
            let mut buf = Vec::new();
            buf.extend_from_slice(&nbuckets.to_le_bytes());
            buf.extend_from_slice(&symoffset.to_le_bytes());
            buf.extend_from_slice(&bloom_size.to_le_bytes());
            buf.extend_from_slice(&bloom_shift.to_le_bytes());
            for &w in bloom {
                buf.extend_from_slice(&w.to_le_bytes());
            }
            for &b in buckets {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            for &c in chains {
                buf.extend_from_slice(&c.to_le_bytes());
            }
            buf
        };

        let h_gnu = gnu_hash(b"sum_ab");

        // 1. Non-power-of-two `bloom_size` (e.g., 3 and 6) -> `E_PCC_ELF_BAD_DYNSYM_HASH`.
        for bad_bloom_size in [3u32, 6u32] {
            let gnu_raw = build_gnu(
                1,
                1,
                bad_bloom_size,
                6,
                &vec![u64::MAX; bad_bloom_size as usize],
                &[1],
                &[h_gnu | 1],
            );
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-power-of-two bloom_size must fail closed")
                .code,
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "expected E_PCC_ELF_BAD_DYNSYM_HASH for bloom_size={bad_bloom_size}"
            );
        }

        // 2. `bloom_shift >= 32` (e.g., 32, 40, 63) -> `E_PCC_ELF_BAD_DYNSYM_HASH`.
        for bad_shift in [32u32, 40u32, 63u32] {
            let gnu_raw = build_gnu(1, 1, 1, bad_shift, &[u64::MAX], &[1], &[h_gnu | 1]);
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    omit_dt_hash: true,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("bloom_shift >= 32 must fail closed")
                .code,
                "E_PCC_ELF_BAD_DYNSYM_HASH",
                "expected E_PCC_ELF_BAD_DYNSYM_HASH for bloom_shift={bad_shift}"
            );
        }

        // 3. Exact power-of-two `bloom_size = 2` with `bloom_shift = 26` using exact glibc math:
        //    `word_idx = ((h / 64) as usize) & (bloom_size - 1)`, `h2 = h >> bloom_shift` (u32),
        //    `mask = (1u64 << (h % 64)) | (1u64 << (h2 % 64))`.
        let bloom_size: u32 = 2;
        let bloom_shift: u32 = 26;
        let word_idx = ((h_gnu / 64) as usize) & ((bloom_size as usize) - 1);
        let h2: u32 = h_gnu >> bloom_shift;
        let mask: u64 = (1u64 << (h_gnu % 64)) | (1u64 << (h2 % 64));
        let mut bloom = vec![0u64; bloom_size as usize];
        bloom[word_idx] = mask;
        let valid_gnu = build_gnu(1, 1, bloom_size, bloom_shift, &bloom, &[1], &[h_gnu | 1]);
        let valid_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(valid_gnu),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &valid_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("exact glibc power-of-two bloom geometry must succeed")
            .bytes,
            code
        );

        // Put the mask in the OTHER bloom word -> must miss bloom filter (`E_PCC_ELF_HASH_LOOKUP_MISMATCH`).
        let mut wrong_word_bloom = vec![0u64; bloom_size as usize];
        wrong_word_bloom[word_idx ^ 1] = mask;
        let miss_gnu = build_gnu(
            1,
            1,
            bloom_size,
            bloom_shift,
            &wrong_word_bloom,
            &[1],
            &[h_gnu | 1],
        );
        let miss_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_hash: true,
                dt_gnu_hash_raw_override: Some(miss_gnu),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &miss_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("wrong bloom word index must fail closed")
            .code,
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH"
        );
    }

    #[test]
    fn r30_p1_c_strict_export_eligibility_and_version_section_rejection() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Target symbol in `.dynsym` with non-default visibility (`STV_HIDDEN`, `STV_INTERNAL`,
        //    `STV_PROTECTED`), non-global binding (`STB_LOCAL`), or non-function type (`STT_OBJECT`)
        //    MUST fail closed with `E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC`.
        for (label, sym_info, sym_other) in [
            ("STV_HIDDEN", (STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN),
            ("STV_INTERNAL", (STB_GLOBAL << 4) | STT_FUNC, STV_INTERNAL),
            ("STV_PROTECTED", (STB_GLOBAL << 4) | STT_FUNC, STV_PROTECTED),
            ("STB_LOCAL", (STB_LOCAL << 4) | STT_FUNC, STV_DEFAULT),
            ("STT_OBJECT", (STB_GLOBAL << 4) | STT_OBJECT, STV_DEFAULT),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    sym_info,
                    sym_other,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-exported or non-func target in .dynsym must fail closed")
                .code,
                "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
                "expected E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC for .dynsym {label}"
            );
        }

        // 2. Non-default / non-global / non-func target in `.symtab` of a dynamic ELF ALSO fails closed!
        let bad_symtab_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                symtab_target_info_other: Some(((STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN)),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_symtab_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("STV_HIDDEN target in .symtab must fail closed")
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 3. Direct unit test of SysV `DT_HASH` and GNU `DT_GNU_HASH` lookup helpers:
        //    hidden/internal/local symbols MUST NOT be treated as loader hits!
        for (label, sym_info, sym_other) in [
            ("STV_HIDDEN", (STB_GLOBAL << 4) | STT_FUNC, STV_HIDDEN),
            ("STV_INTERNAL", (STB_GLOBAL << 4) | STT_FUNC, STV_INTERNAL),
            ("STB_LOCAL", (STB_LOCAL << 4) | STT_FUNC, STV_DEFAULT),
        ] {
            let h_gnu = gnu_hash(b"sum_ab");
            let bloom_shift: u32 = 6;
            let h2: u32 = h_gnu >> bloom_shift;
            let bloom_mask = (1u64 << (h_gnu % 64)) | (1u64 << (h2 % 64));
            let mut gnu_raw = Vec::new();
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // symoffset
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
            gnu_raw.extend_from_slice(&bloom_shift.to_le_bytes());
            gnu_raw.extend_from_slice(&bloom_mask.to_le_bytes());
            gnu_raw.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] = 1
            gnu_raw.extend_from_slice(&(h_gnu | 1).to_le_bytes()); // chain[0]

            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    sym_info,
                    sym_other,
                    dt_gnu_hash_raw_override: Some(gnu_raw),
                    ..Default::default()
                },
            );
            let parsed = parse_elf64_full(&elf).unwrap();
            let dynsym = parsed
                .sections
                .iter()
                .find(|s| s.sh_type == SHT_DYNSYM)
                .unwrap();
            let dynstr = &parsed.sections[dynsym.sh_link as usize];
            let dyn_ph = parsed
                .phdrs
                .iter()
                .find(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_slice = &elf[dyn_ph.p_offset as usize..(dyn_ph.p_offset + dyn_ph.p_filesz) as usize];
            let dyn_info = scan_dynamic_entries(dyn_slice).unwrap();
            let hashes = validate_dynsym_hash_tables(
                &elf,
                &parsed.phdrs,
                &dyn_info,
                dyn_info.dt_symtab.unwrap(),
                (dynsym.data.len() / ELF64_SYM_SIZE) as u64,
            )
            .unwrap();
            let validated_dynstr = IndexedStrtab::new(dynstr.data);
            assert_eq!(
                hashes
                    .sysv
                    .unwrap()
                    .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                    .unwrap(),
                None,
                "SysV DT_HASH lookup must skip non-exportable {label} symbol"
            );
            assert_eq!(
                hashes
                    .gnu
                    .unwrap()
                    .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                    .unwrap(),
                None,
                "GNU DT_GNU_HASH lookup must skip non-exportable {label} symbol"
            );
        }

        // 4. GNU symbol versioning sections (`SHT_GNU_VERSYM`, `SHT_GNU_VERDEF`, `SHT_GNU_VERNEED`)
        //    MUST fail closed with `E_PCC_ELF_UNSUPPORTED_VERSION_META`.
        for (label, sh_type) in [
            ("SHT_GNU_VERSYM", SHT_GNU_VERSYM),
            ("SHT_GNU_VERDEF", SHT_GNU_VERDEF),
            ("SHT_GNU_VERNEED", SHT_GNU_VERNEED),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    add_version_section_type: Some(sh_type),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("GNU version section must fail closed")
                .code,
                "E_PCC_ELF_UNSUPPORTED_VERSION_META",
                "expected E_PCC_ELF_UNSUPPORTED_VERSION_META for {label}"
            );
        }
    }

    #[test]
    fn r30_p1_d_authoritative_dynstr_extent_and_mandatory_valid_st_name() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Duplicate `DT_STRSZ` -> `E_PCC_ELF_DUPLICATE_DYNAMIC_TAG` (no `.max()` merging!).
        let dup_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![(DT_STRSZ, 4096)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("duplicate DT_STRSZ must fail closed")
            .code,
            "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG"
        );

        // 2. Missing `DT_STRSZ` and `DT_STRSZ == 0` -> `E_PCC_ELF_DYNSTR_EXTENT_MISMATCH`.
        let omit_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_dt_strsz: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &omit_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("missing DT_STRSZ must fail closed")
            .code,
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH"
        );

        let zero_strsz = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_strsz_override: Some(0),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_strsz,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("DT_STRSZ == 0 must fail closed")
            .code,
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH"
        );

        // 3. `DT_STRSZ != .dynstr sh_size` (both smaller and larger) -> `E_PCC_ELF_DYNSTR_EXTENT_MISMATCH`.
        for bad_sz in [4u64, 64u64] {
            let mismatch_strsz = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_strsz_override: Some(bad_sz),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &mismatch_strsz,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("DT_STRSZ != .dynstr sh_size must fail closed")
                .code,
                "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
                "expected E_PCC_ELF_DYNSTR_EXTENT_MISMATCH for DT_STRSZ={bad_sz}"
            );
        }

        // 4. Unrelated `.dynsym` entry with out-of-bounds `st_name` -> `E_PCC_ELF_INVALID_DYNSTR_NAME`.
        let oob_st_name_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_raw_dynsym_entries: vec![(
                    9999u32, // strictly >= mapped_dynstr.len()
                    (STB_GLOBAL << 4) | STT_FUNC,
                    STV_DEFAULT,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &oob_st_name_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("unrelated .dynsym entry with OOB st_name must fail closed")
            .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );

        // 5. Unrelated `.dynsym` entry pointing to unterminated bytes at end of `.dynstr`
        //    -> `E_PCC_ELF_INVALID_DYNSTR_NAME`.
        //    Initial `.dynstr` is `b"\0sum_ab\0"` (8 bytes); appended raw `"unterm"` starts at offset 8
        //    with ZERO trailing NUL within `DT_STRSZ`!
        let unterm_st_name_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dynstr_append_raw_bytes: b"unterm".to_vec(),
                extra_raw_dynsym_entries: vec![(
                    8u32,
                    (STB_GLOBAL << 4) | STT_FUNC,
                    STV_DEFAULT,
                    3,
                    0x1000,
                    code.len() as u64,
                )],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unterm_st_name_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("unrelated .dynsym entry with unterminated st_name must fail closed")
            .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
    }

    #[test]
    fn r30_p1_e_forbids_external_relocations_in_dynamic_carriers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let outside_vaddr = SYNTHETIC_GOT_VADDR;

        // 1. All symbol-referencing dynamic relocations in `ET_DYN` MUST fail closed with
        //    `E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN`.
        for (label, r_info) in [
            ("R_X86_64_GLOB_DAT", (1u64 << 32) | u64::from(R_X86_64_GLOB_DAT)),
            ("R_X86_64_64", (1u64 << 32) | u64::from(R_X86_64_64)),
            ("R_X86_64_JUMP_SLOT", (1u64 << 32) | u64::from(R_X86_64_JUMP_SLOT)),
            ("R_X86_64_PC32", (1u64 << 32) | u64::from(R_X86_64_PC32)),
            ("R_X86_64_32", (1u64 << 32) | u64::from(R_X86_64_32)),
            ("R_X86_64_32S", (1u64 << 32) | u64::from(R_X86_64_32S)),
            ("R_X86_64_PC64", (1u64 << 32) | u64::from(R_X86_64_PC64)),
            ("R_X86_64_GOTPCREL", (1u64 << 32) | u64::from(R_X86_64_GOTPCREL)),
            ("R_X86_64_GOT32", (1u64 << 32) | u64::from(R_X86_64_GOT32)),
            ("R_X86_64_PLT32", (1u64 << 32) | u64::from(R_X86_64_PLT32)),
            ("R_X86_64_RELATIVE with r_sym != 0", (1u64 << 32) | u64::from(R_X86_64_RELATIVE)),
        ] {
            let rela_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rela_dyn_entries: vec![(outside_vaddr, r_info)],
                    publish_dt_rela: true,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rela_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("external DT_RELA relocation in ET_DYN must fail closed")
                .code,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                "expected E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN for DT_RELA {label}"
            );

            let rel_elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    dt_rel_entries: vec![(outside_vaddr, r_info)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &rel_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("external DT_REL relocation in ET_DYN must fail closed")
                .code,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                "expected E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN for DT_REL {label}"
            );
        }

        // 2. Clean self-contained `R_X86_64_RELATIVE` with `r_sym == 0` and `R_X86_64_NONE`
        //    in writable non-exec data disjoint from loader metadata MUST succeed!
        let clean_rel_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (outside_vaddr, u64::from(R_X86_64_RELATIVE)),
                    (outside_vaddr + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &clean_rel_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("clean R_X86_64_RELATIVE (r_sym==0) + R_X86_64_NONE must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r30_p2_c_reloc_dest_policy_sorted_merged_binary_search_intervals() {
        // Construct unsorted, disjoint, touching writable loads (NOT merged — R31 P2-2) and
        // unsorted, overlapping, and touching protected metadata ranges (merged for O(log m)).
        let policy = DynamicRelocDestPolicy::new(
            vec![
                VaddrInterval { start: 0x5000, end: 0x6000 },
                VaddrInterval { start: 0x2000, end: 0x2400 },
                VaddrInterval { start: 0x2400, end: 0x2800 }, // adjacent to [0x2000, 0x2400)
            ],
            vec![
                LoaderMetadataRange {
                    label: "DT_HASH",
                    span: VaddrInterval { start: 0x5100, end: 0x5140 },
                },
                LoaderMetadataRange {
                    label: "PT_DYNAMIC",
                    span: VaddrInterval { start: 0x2000, end: 0x2100 },
                },
                LoaderMetadataRange {
                    label: "DT_RELA",
                    span: VaddrInterval { start: 0x20e0, end: 0x2180 }, // overlaps PT_DYNAMIC
                },
                LoaderMetadataRange {
                    label: "DT_STRTAB",
                    span: VaddrInterval { start: 0x2180, end: 0x21c0 }, // adjacent to DT_RELA
                },
            ],
        );

        // Verify writable PT_LOAD intervals stay unmerged in sorted order while protected
        // metadata ranges are collapsed to exact sorted disjoint spans.
        assert_eq!(
            policy.writable_nonexec_loads,
            vec![
                VaddrInterval { start: 0x2000, end: 0x2400 },
                VaddrInterval { start: 0x2400, end: 0x2800 },
                VaddrInterval { start: 0x5000, end: 0x6000 },
            ]
        );
        assert_eq!(policy.protected_metadata.len(), 2);
        assert_eq!(
            policy.protected_metadata[0].span,
            VaddrInterval { start: 0x2000, end: 0x21c0 }
        );
        assert_eq!(
            policy.protected_metadata[1].span,
            VaddrInterval { start: 0x5100, end: 0x5140 }
        );

        // Exact boundary checks (R31 P2-2):
        // - Write spanning the seam 0x2400 between two touching writable PT_LOAD segments MUST be REJECTED!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x23fc, end: 0x2404 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST"
        );
        // - Writes wholly within the first segment (ending at 0x2400) or second segment (starting at 0x2400) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x23f8, end: 0x2400 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write wholly within first adjacent writable load must succeed");
        policy
            .check_write_interval(
                VaddrInterval { start: 0x2400, end: 0x2408 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write wholly within second adjacent writable load must succeed");
        // - Exact right after protected metadata [0x2000, 0x21c0) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x21c0, end: 0x21c8 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write immediately after metadata end must succeed");
        // - Exact right before second metadata [0x5100, 0x5140) -> Ok!
        policy
            .check_write_interval(
                VaddrInterval { start: 0x50f8, end: 0x5100 },
                R_X86_64_RELATIVE,
                "DT_RELA",
            )
            .expect("write ending exactly at metadata start must succeed");
        // - 1-byte overlap with tail of first merged metadata [0x2000, 0x21c0) -> OVERWRITE error!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x21bf, end: 0x21c7 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        // - 1-byte overlap with head of second metadata [0x5100, 0x5140) -> OVERWRITE error!
        assert_eq!(
            policy
                .check_write_interval(
                    VaddrInterval { start: 0x50f9, end: 0x5101 },
                    R_X86_64_RELATIVE,
                    "DT_RELA",
                )
                .unwrap_err()
                .code,
            "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA"
        );
        // - Completely outside writable loads (before first, across seam, in gap, or spilling past end) -> NONWRITABLE error!
        for bad_span in [
            VaddrInterval { start: 0x1ff8, end: 0x2000 },
            VaddrInterval { start: 0x23ff, end: 0x2401 },
            VaddrInterval { start: 0x27fc, end: 0x2804 },
            VaddrInterval { start: 0x3000, end: 0x3008 },
            VaddrInterval { start: 0x5ff9, end: 0x6001 },
        ] {
            assert_eq!(
                policy
                    .check_write_interval(bad_span, R_X86_64_RELATIVE, "DT_RELA")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
                "expected E_PCC_ELF_RELOC_NONWRITABLE_DEST for {bad_span:?}"
            );
        }
    }

    #[test]
    fn r31_p0_rejects_pn_xnum_in_dynamic_and_exec_loader_view() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        assert!(reject_pn_xnum_for_loader_view(5).is_ok());
        assert_eq!(
            reject_pn_xnum_for_loader_view(PN_XNUM).unwrap_err().code,
            "E_PCC_ELF_PN_XNUM_FORBIDDEN"
        );

        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(extract_elf_symbol_text(&clean, "sum_ab").unwrap().bytes, code);

        // Rewrite `e_phnum = PN_XNUM (0xffff)` and store the real program header count in
        // `shdr[0].sh_info` (which pre-R31 `parse_elf64_full` used to accept!).
        // Both `ET_DYN` and `ET_EXEC` MUST fail closed unconditionally with
        // `E_PCC_ELF_PN_XNUM_FORBIDDEN` across EVERY loader-view entry point.
        for (label, e_type) in [("ET_DYN", ET_DYN), ("ET_EXEC", ET_EXEC)] {
            let mut xnum_elf = clean.clone();
            let real_phnum = read_u16_le(&xnum_elf, 56).unwrap();
            let shoff = read_u64_le(&xnum_elf, 40).unwrap() as usize;
            xnum_elf[16..18].copy_from_slice(&e_type.to_le_bytes());
            xnum_elf[56..58].copy_from_slice(&PN_XNUM.to_le_bytes());
            xnum_elf[shoff + 44..shoff + 48].copy_from_slice(&u32::from(real_phnum).to_le_bytes());

            assert_eq!(
                extract_elf_symbol_text(&xnum_elf, "sum_ab")
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_symbol_text must reject PN_XNUM for {label}"
            );
            assert_eq!(
                extract_elf_symbol_text_with_max_bytes(&xnum_elf, "sum_ab", MAX_PCC_TEXT_BYTES)
                    .unwrap_err()
                    .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_symbol_text_with_max_bytes must reject PN_XNUM for {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &xnum_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                "extract_elf_dynamic_symbol_text_loader_view_only must reject PN_XNUM for {label}"
            );
        }
    }

    #[test]
    fn r31_p1_3_rejects_zero_st_value_dynamic_func_and_skips_in_hash_lookup() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Direct shared candidate predicate check.
        assert!(!is_glibc_exportable_dynamic_symbol(
            (STB_GLOBAL << 4) | STT_FUNC,
            STV_DEFAULT,
            3,
            0
        ));
        assert!(is_glibc_exportable_dynamic_symbol(
            (STB_GLOBAL << 4) | STT_FUNC,
            STV_DEFAULT,
            3,
            0x1000
        ));

        // 2. Construct an ET_DYN where `sum_ab` (STB_GLOBAL|STT_FUNC|STV_DEFAULT) has `st_value == 0`
        //    mapped inside a file-backed executable PT_LOAD starting at vaddr 0, with both
        //    DT_HASH and DT_GNU_HASH pointing to it.
        let h_gnu = gnu_hash(b"sum_ab");
        let bloom_word: u64 = (1u64 << (h_gnu % 64)) | (1u64 << ((h_gnu >> 6) % 64));
        let mut gnu_hash_buf = Vec::new();
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // symoffset
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
        gnu_hash_buf.extend_from_slice(&6u32.to_le_bytes()); // bloom_shift
        gnu_hash_buf.extend_from_slice(&bloom_word.to_le_bytes());
        gnu_hash_buf.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] = 1
        gnu_hash_buf.extend_from_slice(&(h_gnu | 1u32).to_le_bytes()); // chain[0] stop bit

        let mut zero_val_elf = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_gnu_hash_raw_override: Some(gnu_hash_buf),
                ..Default::default()
            },
        );
        let parsed_orig = parse_elf64_full(&zero_val_elf).unwrap();
        let dynsym_off = parsed_orig
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap()
            .sh_offset as usize;
        let symtab_off = parsed_orig
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap()
            .sh_offset as usize;
        let text_sh_idx = parsed_orig
            .sections
            .iter()
            .position(|s| s.name == ".text")
            .unwrap();
        let shoff = read_u64_le(&zero_val_elf, 40).unwrap() as usize;

        // Patch target symbol[1].st_value = 0 in both .dynsym and .symtab, make the vaddr-0
        // PT_LOAD executable (PF_R|PF_X) and the vaddr-0x1000 PT_LOAD read-only (PF_R), and point
        // .text sh_addr/sh_offset to 0 so the ONLY defect is st_value == 0!
        zero_val_elf[dynsym_off + ELF64_SYM_SIZE + 8..dynsym_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        zero_val_elf[symtab_off + ELF64_SYM_SIZE + 8..symtab_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        let text_shdr_off = shoff + text_sh_idx * ELF64_SHDR_MIN_SIZE;
        zero_val_elf[text_shdr_off + 16..text_shdr_off + 24].copy_from_slice(&0u64.to_le_bytes());
        zero_val_elf[text_shdr_off + 24..text_shdr_off + 32].copy_from_slice(&0u64.to_le_bytes());
        // PHDR 0 (vaddr 0) -> PF_R|PF_X; PHDR 1 (vaddr 0x1000) -> PF_R
        let ph0 = ELF64_EHDR_SIZE;
        let ph1 = ELF64_EHDR_SIZE + ELF64_PHDR_MIN_SIZE;
        zero_val_elf[ph0 + 4..ph0 + 8].copy_from_slice(&(4u32 | PF_X).to_le_bytes());
        zero_val_elf[ph1 + 4..ph1 + 8].copy_from_slice(&4u32.to_le_bytes());

        // Both SysV DT_HASH and GNU DT_GNU_HASH lookups MUST reject/skip the st_value == 0 entry.
        let parsed_zero = parse_elf64_full(&zero_val_elf).unwrap();
        let dynsym = parsed_zero
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let dynstr = &parsed_zero.sections[dynsym.sh_link as usize];
        let dyn_ph = parsed_zero
            .phdrs
            .iter()
            .find(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let dyn_slice = &zero_val_elf
            [dyn_ph.p_offset as usize..(dyn_ph.p_offset + dyn_ph.p_filesz) as usize];
        let dyn_info = scan_dynamic_entries(dyn_slice).unwrap();
        let hashes = validate_dynsym_hash_tables(
            &zero_val_elf,
            &parsed_zero.phdrs,
            &dyn_info,
            dyn_info.dt_symtab.unwrap(),
            (dynsym.data.len() / ELF64_SYM_SIZE) as u64,
        )
        .unwrap();
        let validated_dynstr = IndexedStrtab::new(dynstr.data);
        assert_eq!(
            hashes
                .sysv
                .unwrap()
                .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                .unwrap(),
            None,
            "SysV DT_HASH lookup must skip st_value == 0 symbol"
        );
        assert_eq!(
            hashes
                .gnu
                .unwrap()
                .lookup_symbol_index(dynsym, &validated_dynstr, "sum_ab")
                .unwrap(),
            None,
            "GNU DT_GNU_HASH lookup must skip st_value == 0 symbol"
        );

        // Both extraction entry points MUST fail closed with `E_PCC_ELF_SYMBOL_ZERO_VADDR`.
        assert_eq!(
            extract_elf_symbol_text(&zero_val_elf, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_val_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 3. `.symtab` st_value == 0 with valid `.dynsym` st_value == 0x1000 ALSO fails closed.
        let mut zero_symtab_elf =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_clean = parse_elf64_full(&zero_symtab_elf).unwrap();
        let st_off = parsed_clean
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap()
            .sh_offset as usize;
        zero_symtab_elf[st_off + ELF64_SYM_SIZE + 8..st_off + ELF64_SYM_SIZE + 16]
            .copy_from_slice(&0u64.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &zero_symtab_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 4. Positive control: ET_REL relocatable object with section-relative st_value == 0 still succeeds!
        let rel_obj = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_obj, "sum_ab").unwrap().bytes,
            code
        );
    }

    #[test]
    fn r31_p1_4_rejects_pt_dynamic_overlapping_other_loader_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // (a) PT_DYNAMIC overlapping DT_RELA / .rela.dyn (extend PT_DYNAMIC's p_filesz/p_memsz
        //     past DT_NULL into the adjacent .rela.dyn table inside the RW PT_LOAD).
        let mut dyn_overlaps_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let parsed_r = parse_elf64_full(&dyn_overlaps_rela).unwrap();
        let dyn_idx = parsed_r
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let rela_sec = parsed_r
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .unwrap();
        let dyn_vaddr = parsed_r.phdrs[dyn_idx].p_vaddr;
        let extended_dyn_sz = (rela_sec.sh_addr + rela_sec.sh_size - dyn_vaddr)
            .next_multiple_of(ELF64_DYN_SIZE as u64);
        let dyn_ph_off = ELF64_EHDR_SIZE + dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_overlaps_rela[dyn_ph_off + 32..dyn_ph_off + 40]
            .copy_from_slice(&extended_dyn_sz.to_le_bytes());
        dyn_overlaps_rela[dyn_ph_off + 40..dyn_ph_off + 48]
            .copy_from_slice(&extended_dyn_sz.to_le_bytes());
        assert_eq!(
            extract_elf_symbol_text(&dyn_overlaps_rela, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_overlaps_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );

        // (b) PT_DYNAMIC overlapping DT_REL (extend PT_DYNAMIC across DT_REL inside RW PT_LOAD).
        let mut dyn_overlaps_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))],
                ..Default::default()
            },
        );
        let parsed_rel = parse_elf64_full(&dyn_overlaps_rel).unwrap();
        let rel_dyn_idx = parsed_rel
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let rel_dyn_ph = &parsed_rel.phdrs[rel_dyn_idx];
        let rel_dyn_slice = &dyn_overlaps_rel
            [rel_dyn_ph.p_offset as usize..(rel_dyn_ph.p_offset + rel_dyn_ph.p_filesz) as usize];
        let rel_dyn_info = scan_dynamic_entries(rel_dyn_slice).unwrap();
        let dt_rel_end = rel_dyn_info.dt_rel.unwrap() + rel_dyn_info.dt_relsz.unwrap();
        let ext_rel_sz =
            (dt_rel_end - rel_dyn_ph.p_vaddr).next_multiple_of(ELF64_DYN_SIZE as u64);
        let rel_dyn_ph_off = ELF64_EHDR_SIZE + rel_dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_overlaps_rel[rel_dyn_ph_off + 32..rel_dyn_ph_off + 40]
            .copy_from_slice(&ext_rel_sz.to_le_bytes());
        dyn_overlaps_rel[rel_dyn_ph_off + 40..rel_dyn_ph_off + 48]
            .copy_from_slice(&ext_rel_sz.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_overlaps_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA"
        );

        // (c) PT_DYNAMIC overlapping `.dynsym`, `.dynstr`, and `.hash` (`DT_HASH`):
        //     Place `.dynsym`, `.dynstr`, or `DT_HASH` directly inside the tail of `PT_DYNAMIC`
        //     (after `DT_NULL`, still wholly inside the RW `PT_LOAD`) so `PT_DYNAMIC` and every
        //     table parse validly on their own yet overlap in virtual address space!
        for target_kind in ["dynsym", "dynstr", "hash"] {
            let mut elf = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
            let parsed = parse_elf64_full(&elf).unwrap();
            let dyn_ph_idx = parsed
                .phdrs
                .iter()
                .position(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_off = parsed.phdrs[dyn_ph_idx].p_offset as usize;
            let dyn_sz = parsed.phdrs[dyn_ph_idx].p_filesz as usize;
            let shoff = read_u64_le(&elf, 40).unwrap() as usize;

            // Place the copied table immediately after the original PT_DYNAMIC entries (after DT_NULL),
            // and grow PT_DYNAMIC's p_filesz/p_memsz to cover it too!
            let copy_off = align_up(dyn_off + dyn_sz, 8).unwrap();
            let orig_dyn_bytes = elf[dyn_off..dyn_off + dyn_sz].to_vec();
            let orig_info = scan_dynamic_entries(&orig_dyn_bytes).unwrap();

            let (src_off, src_len, tag_to_patch, sec_idx_to_patch) = match target_kind {
                "dynsym" => {
                    let s = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    (s.sh_offset as usize, s.sh_size as usize, DT_SYMTAB, Some(s.index))
                }
                "dynstr" => {
                    let s = parsed.sections.iter().find(|s| s.name == ".dynstr").unwrap();
                    (s.sh_offset as usize, s.sh_size as usize, DT_STRTAB, Some(s.index))
                }
                "hash" => {
                    let dynsym_cnt = (parsed
                        .sections
                        .iter()
                        .find(|s| s.sh_type == SHT_DYNSYM)
                        .unwrap()
                        .sh_size as usize)
                        / ELF64_SYM_SIZE;
                    let hash_off = orig_info.dt_hash.unwrap() as usize;
                    let hash_len = 8 + (1 + dynsym_cnt) * 4;
                    (hash_off, hash_len, DT_HASH, None)
                }
                _ => unreachable!(),
            };
            let table_bytes = elf[src_off..src_off + src_len].to_vec();
            elf[copy_off..copy_off + src_len].copy_from_slice(&table_bytes);

            // Rewrite the dynamic tag in PT_DYNAMIC (and SHT_DYNAMIC) to point to `copy_off`.
            let entry_cnt = dyn_sz / ELF64_DYN_SIZE;
            for i in 0..entry_cnt {
                let pos = dyn_off + i * ELF64_DYN_SIZE;
                let tag = read_i64_le(&elf, pos).unwrap();
                if tag == tag_to_patch {
                    elf[pos + 8..pos + 16].copy_from_slice(&(copy_off as u64).to_le_bytes());
                }
            }
            if let Some(sec_idx) = sec_idx_to_patch {
                let s_base = shoff + sec_idx * ELF64_SHDR_MIN_SIZE;
                elf[s_base + 16..s_base + 24].copy_from_slice(&(copy_off as u64).to_le_bytes());
                elf[s_base + 24..s_base + 32].copy_from_slice(&(copy_off as u64).to_le_bytes());
            }

            // Extend PT_DYNAMIC p_filesz/p_memsz to span across `copy_off..copy_off + src_len`.
            let new_dyn_sz = ((copy_off + src_len - dyn_off) as u64)
                .next_multiple_of(ELF64_DYN_SIZE as u64);
            let ph_base = ELF64_EHDR_SIZE + dyn_ph_idx * ELF64_PHDR_MIN_SIZE;
            elf[ph_base + 32..ph_base + 40].copy_from_slice(&new_dyn_sz.to_le_bytes());
            elf[ph_base + 40..ph_base + 48].copy_from_slice(&new_dyn_sz.to_le_bytes());

            assert_eq!(
                extract_elf_symbol_text(&elf, "sum_ab").unwrap_err().code,
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                "PT_DYNAMIC overlapping {target_kind} must fail closed"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
                "loader-view-only must reject PT_DYNAMIC overlapping {target_kind}"
            );
        }
    }

    #[test]
    fn r31_p1_5_rejects_unordered_pt_load_segments_in_original_order() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(extract_elf_symbol_text(&clean, "sum_ab").unwrap().bytes, code);

        // Swap PHDR 1 (RX PT_LOAD at 0x1000) and PHDR 2 (RW PT_LOAD at 0x2000) so the PT_LOAD
        // segments remain pairwise byte- and page-disjoint yet appear in descending order
        // (0x0, 0x2000, 0x1000). Must fail closed with `E_PCC_ELF_PT_LOAD_UNORDERED`.
        let mut swapped = clean.clone();
        let ph1_off = ELF64_EHDR_SIZE + ELF64_PHDR_MIN_SIZE;
        let ph2_off = ELF64_EHDR_SIZE + 2 * ELF64_PHDR_MIN_SIZE;
        let ph1 = swapped[ph1_off..ph1_off + ELF64_PHDR_MIN_SIZE].to_vec();
        let ph2 = swapped[ph2_off..ph2_off + ELF64_PHDR_MIN_SIZE].to_vec();
        swapped[ph1_off..ph1_off + ELF64_PHDR_MIN_SIZE].copy_from_slice(&ph2);
        swapped[ph2_off..ph2_off + ELF64_PHDR_MIN_SIZE].copy_from_slice(&ph1);

        assert_eq!(
            extract_elf_symbol_text(&swapped, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_PT_LOAD_UNORDERED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &swapped,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_PT_LOAD_UNORDERED"
        );
    }

    #[test]
    fn r31_p1_6_enforces_strict_closed_program_header_allowlist() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Forbidden / non-allowlisted program headers MUST fail closed with exact error codes
        //    even when a valid non-exec PT_GNU_STACK is present (R32 P1-D narrowed allowlist).
        for (label, p_type, expected_code) in [
            ("PT_INTERP", PT_INTERP, "E_PCC_ELF_INTERP_FORBIDDEN"),
            ("PT_TLS", PT_TLS, "E_PCC_TLS_FORBIDDEN"),
            ("PT_PHDR", PT_PHDR, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_NOTE", PT_NOTE, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_EH_FRAME", PT_GNU_EH_FRAME, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_PROPERTY", PT_GNU_PROPERTY, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("PT_GNU_RELRO", PT_GNU_RELRO, "E_PCC_ELF_UNSUPPORTED_PHDR"),
            ("unknown 0x6fff_1234", 0x6fff_1234, "E_PCC_ELF_UNSUPPORTED_PHDR"),
        ] {
            let mutated = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_phdrs: vec![(p_type, PF_R, 0, 0, 0, 0, 8)],
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&mutated, "sum_ab")
                    .unwrap_err()
                    .code,
                expected_code,
                "extract_elf_symbol_text must reject {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &mutated,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                expected_code,
                "loader-view-only must reject {label}"
            );
        }

        // 2. Positive controls: strictly allowlisted program headers (`PT_LOAD`, `PT_DYNAMIC`,
        //    non-exec `PT_GNU_STACK`, and optional `PT_NULL`) succeed.
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&clean, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("baseline PT_LOAD + PT_DYNAMIC + non-exec PT_GNU_STACK must succeed")
                .bytes,
            code
        );
        let with_pt_null = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_NULL, 0, 0, 0, 0, 0, 0)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &with_pt_null,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("allowlisted PT_NULL alongside valid PT_GNU_STACK must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r31_p2_1_rejects_incomplete_reloc_tag_groups_and_zero_size_bad_stride() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Partial DT_RELA groups -> `E_PCC_ELF_INCOMPLETE_RELOC_GROUP`.
        for (label, tags) in [
            ("DT_RELA only", vec![(DT_RELA, SYNTHETIC_GOT_VADDR)]),
            ("DT_RELASZ only", vec![(DT_RELASZ, 0)]),
            ("DT_RELAENT only", vec![(DT_RELAENT, ELF64_RELA_SIZE as u64)]),
            (
                "DT_RELA + DT_RELASZ(0) missing DT_RELAENT",
                vec![(DT_RELA, SYNTHETIC_GOT_VADDR), (DT_RELASZ, 0)],
            ),
            (
                "DT_RELA + DT_RELASZ(24) + DT_RELACOUNT(0) missing DT_RELAENT",
                vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 24),
                    (DT_RELACOUNT, 0),
                ],
            ),
            // Partial DT_REL groups -> `E_PCC_ELF_INCOMPLETE_RELOC_GROUP`.
            ("DT_REL only", vec![(DT_REL, SYNTHETIC_GOT_VADDR)]),
            ("DT_RELSZ only", vec![(DT_RELSZ, 0)]),
            ("DT_RELENT only", vec![(DT_RELENT, ELF64_REL_SIZE as u64)]),
            (
                "DT_REL + DT_RELSZ(0) missing DT_RELENT",
                vec![(DT_REL, SYNTHETIC_GOT_VADDR), (DT_RELSZ, 0)],
            ),
            (
                "DT_REL + DT_RELSZ(16) + DT_RELCOUNT(0) missing DT_RELENT",
                vec![
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 16),
                    (DT_RELCOUNT, 0),
                ],
            ),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: tags,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                "expected E_PCC_ELF_INCOMPLETE_RELOC_GROUP for {label}"
            );
        }

        // 2. Noncanonical DT_RELAENT / DT_RELENT MUST fail closed even when DT_RELASZ / DT_RELSZ == 0.
        for (label, tags) in [
            (
                "DT_RELA + DT_RELASZ(0) + DT_RELAENT(32)",
                vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 0),
                    (DT_RELAENT, 32),
                ],
            ),
            (
                "DT_REL + DT_RELSZ(0) + DT_RELENT(24)",
                vec![
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 0),
                    (DT_RELENT, 24),
                ],
            ),
        ] {
            let elf = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    extra_dyn_entries: tags,
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_BAD_RELOC_STRIDE",
                "expected E_PCC_ELF_BAD_RELOC_STRIDE for {label}"
            );
        }

        // 3. Complete zero-size groups with exact ABI entry strides pass cleanly.
        let complete_zero_groups = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_dyn_entries: vec![
                    (DT_RELA, SYNTHETIC_GOT_VADDR),
                    (DT_RELASZ, 0),
                    (DT_RELAENT, ELF64_RELA_SIZE as u64),
                    (DT_REL, SYNTHETIC_GOT_VADDR),
                    (DT_RELSZ, 0),
                    (DT_RELENT, ELF64_REL_SIZE as u64),
                ],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &complete_zero_groups,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("complete zero-size DT_RELA/DT_REL groups with exact ABI stride must succeed")
            .bytes,
            code
        );
    }

    #[test]
    fn r31_p2_3_rejects_r_x86_64_none_with_nonzero_r_sym() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let nonzero_sym_none_info = (1u64 << 32) | u64::from(R_X86_64_NONE);

        // DT_RELA with R_X86_64_NONE and r_sym == 1 -> E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN.
        let bad_rela = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![(SYNTHETIC_GOT_VADDR, nonzero_sym_none_info)],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );

        // DT_REL with R_X86_64_NONE and r_sym == 1 -> E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN.
        let bad_rel = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                dt_rel_entries: vec![(SYNTHETIC_GOT_VADDR, nonzero_sym_none_info)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &bad_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN"
        );
    }

    #[test]
    fn r31_p2_4_validated_dynstr_linear_shared_suffix_and_edge_cases() {
        // 1. Exact edge-case semantics: empty, shared suffixes, multi-byte UTF-8, continuation
        //    byte mid-scalar, invalid UTF-8 prefix before valid suffix, invalid UTF-8 tail,
        //    unterminated trailing bytes, and OOB offsets.
        let mut buf: Vec<u8> = Vec::new();
        buf.push(0); // [0] = ""
        let off_hello = buf.len();
        buf.extend_from_slice(b"hello_world\0"); // [1..13]
        let off_utf8 = buf.len();
        buf.extend_from_slice("a¢€\0".as_bytes()); // 'a'(1) + '¢'(2: c2 a2) + '€'(3: e2 82 ac) + '\0'
        let off_bad_prefix = buf.len();
        buf.extend_from_slice(&[0xff, b'o', b'k', 0]); // invalid 0xff then valid suffix "ok"
        let off_bad_tail = buf.len();
        buf.extend_from_slice(&[b'a', b'b', 0xff, 0]); // invalid tail invalidates entire segment
        let off_unterm = buf.len();
        buf.extend_from_slice(b"no_nul"); // trailing unterminated bytes

        let idx = IndexedStrtab::new(&buf);
        assert_eq!(idx.get_cstr(0, 0, ".dynsym").unwrap(), "");
        assert_eq!(idx.get_cstr_opt(0), Some(""));
        assert_eq!(idx.get_cstr(off_hello, 1, ".dynsym").unwrap(), "hello_world");
        assert_eq!(idx.get_cstr_opt(off_hello + 6), Some("world"));
        assert_eq!(idx.get_cstr(off_hello + 6, 2, ".dynsym").unwrap(), "world");
        assert_eq!(idx.get_cstr(off_hello + 11, 3, ".dynsym").unwrap(), "");
        assert_eq!(idx.get_cstr(off_utf8, 4, ".dynsym").unwrap(), "a¢€");
        assert_eq!(idx.get_cstr(off_utf8 + 1, 5, ".dynsym").unwrap(), "¢€");
        // Continuation byte of '¢' must be rejected fail-closed!
        assert_eq!(
            idx.get_cstr(off_utf8 + 2, 6, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(idx.get_cstr_opt(off_utf8 + 2), None);
        assert_eq!(idx.get_cstr(off_utf8 + 3, 7, ".dynsym").unwrap(), "€");
        assert_eq!(
            idx.get_cstr(off_utf8 + 4, 8, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(
            idx.get_cstr(off_utf8 + 5, 9, ".dynsym").unwrap_err().code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        // Invalid prefix rejected, valid suffix "ok" accepted!
        assert_eq!(
            idx.get_cstr(off_bad_prefix, 10, ".dynsym")
                .unwrap_err()
                .code,
            "E_PCC_ELF_INVALID_DYNSTR_NAME"
        );
        assert_eq!(idx.get_cstr_opt(off_bad_prefix), None);
        assert_eq!(
            idx.get_cstr(off_bad_prefix + 1, 11, ".dynsym").unwrap(),
            "ok"
        );
        assert_eq!(idx.get_cstr_opt(off_bad_prefix + 1), Some("ok"));
        // Invalid tail invalidates every offset before the NUL.
        for off in off_bad_tail..off_bad_tail + 3 {
            assert_eq!(
                idx.get_cstr(off, 12, ".dynsym").unwrap_err().code,
                "E_PCC_ELF_INVALID_DYNSTR_NAME"
            );
            assert_eq!(idx.get_cstr_opt(off), None);
        }
        assert_eq!(idx.get_cstr(off_bad_tail + 3, 13, ".dynsym").unwrap(), "");
        // Unterminated trailing bytes and OOB offset rejected.
        for off in [off_unterm, off_unterm + 3, buf.len(), buf.len() + 100] {
            assert_eq!(
                idx.get_cstr(off, 14, ".dynsym").unwrap_err().code,
                "E_PCC_ELF_INVALID_DYNSTR_NAME"
            );
            assert_eq!(idx.get_cstr_opt(off), None);
        }

        // 2. Shared-suffix linear-time stress check (32 KiB string + 8,192 overlapping suffix
        //    lookups must complete in O(strtab_len + count)).
        let mut big = vec![b'a'; 32_768];
        big.push(0);
        let big_idx = IndexedStrtab::new(&big);
        for i in 0..8_192usize {
            let s = big_idx.get_cstr(i, i, ".dynsym").unwrap();
            assert_eq!(s.len(), 32_768 - i);
            assert_eq!(big_idx.get_cstr_opt(i), Some(s));
        }
    }

    #[test]
    fn r32_p1_e_requires_exact_single_nonexec_pt_gnu_stack_for_dynamic_carriers() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Missing PT_GNU_STACK (gnu_stack_count == 0) on ET_DYN -> E_PCC_MISSING_NONEXEC_STACK.
        let missing_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                omit_gnu_stack: true,
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&missing_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );

        // 2. Missing PT_GNU_STACK on ET_EXEC with PT_DYNAMIC -> E_PCC_MISSING_NONEXEC_STACK.
        let mut missing_stack_exec = missing_stack.clone();
        missing_stack_exec[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &missing_stack_exec,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_MISSING_NONEXEC_STACK"
        );

        // 3. Duplicate non-exec PT_GNU_STACK (gnu_stack_count == 2) -> E_PCC_DUPLICATE_GNU_STACK.
        let dup_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0x10)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_stack, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_DUPLICATE_GNU_STACK"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dup_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_DUPLICATE_GNU_STACK"
        );

        // 4. Non-exec PT_GNU_STACK paired with an executable PT_GNU_STACK -> E_PCC_EXEC_STACK_FORBIDDEN.
        let mixed_exec_stack = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(PT_GNU_STACK, PF_R | PF_W | PF_X, 0, 0, 0, 0, 0x10)],
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &mixed_exec_stack,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_EXEC_STACK_FORBIDDEN"
        );

        // 5. Positive control: exactly one non-exec PT_GNU_STACK succeeds; ET_REL with 0 PHDRs still succeeds.
        let clean = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&clean, "sum_ab", MAX_PCC_TEXT_BYTES)
                .unwrap()
                .bytes,
            code
        );
        let rel_obj = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_obj, "sum_ab").unwrap().bytes,
            code
        );
    }

    #[test]
    fn r32_p2_a_reconciles_pt_dynamic_flags_with_containing_pt_load() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // 1. Positive controls:
        //    (a) RW PT_DYNAMIC (PF_R | PF_W) in RW PT_LOAD (PF_R | PF_W) succeeds.
        let rw_dyn_in_rw_load =
            build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &rw_dyn_in_rw_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("RW PT_DYNAMIC in RW PT_LOAD must succeed")
            .bytes,
            code
        );
        //    (b) RO PT_DYNAMIC (PF_R) in RO PT_LOAD (PF_R) succeeds.
        let ro_dyn_in_ro_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rw_load_flags_override: Some(PF_R),
                pt_dynamic_flags_override: Some(PF_R),
                ..Default::default()
            },
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &ro_dyn_in_ro_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("RO PT_DYNAMIC in RO PT_LOAD must succeed")
            .bytes,
            code
        );

        // 2. Negative controls -> E_PCC_ELF_DYNAMIC_PERMS_MISMATCH (and E_PCC_ELF_METADATA_NOT_READABLE
        //    when the containing PT_LOAD itself lacks PF_R, caught earlier by R33 P2-5):
        for (label, load_flags, dyn_flags, expected_code) in [
            (
                "writable PT_DYNAMIC in RO PT_LOAD",
                PF_R,
                PF_R | PF_W,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "RO PT_DYNAMIC in RW PT_LOAD",
                PF_R | PF_W,
                PF_R,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "executable PT_DYNAMIC (PF_R|PF_X) in RO PT_LOAD",
                PF_R,
                PF_R | PF_X,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "executable PT_DYNAMIC (PF_R|PF_W|PF_X) in RW PT_LOAD",
                PF_R | PF_W,
                PF_R | PF_W | PF_X,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "non-readable PT_DYNAMIC (PF_W) in RW PT_LOAD",
                PF_R | PF_W,
                PF_W,
                "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            ),
            (
                "writable PT_DYNAMIC in non-readable PT_LOAD (PF_W)",
                PF_W,
                PF_R | PF_W,
                "E_PCC_ELF_METADATA_NOT_READABLE",
            ),
        ] {
            let bad = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rw_load_flags_override: Some(load_flags),
                    pt_dynamic_flags_override: Some(dyn_flags),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_symbol_text(&bad, "sum_ab").unwrap_err().code,
                expected_code,
                "extract_elf_symbol_text must reject {label}"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                expected_code,
                "loader-view-only must reject {label}"
            );
        }

        // 3. RO PT_DYNAMIC placed inside the executable RX PT_LOAD (disjoint from function bytes)
        //    MUST also fail closed with `E_PCC_ELF_DYNAMIC_PERMS_MISMATCH`.
        let mut dyn_in_rx_load = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                text_load_size_override: Some(0x200),
                pt_dynamic_flags_override: Some(PF_R),
                ..Default::default()
            },
        );
        let parsed_rx = parse_elf64_full(&dyn_in_rx_load).unwrap();
        let dyn_idx = parsed_rx
            .phdrs
            .iter()
            .position(|p| p.p_type == PT_DYNAMIC)
            .unwrap();
        let orig_dyn_off = parsed_rx.phdrs[dyn_idx].p_offset as usize;
        let orig_dyn_sz = parsed_rx.phdrs[dyn_idx].p_filesz as usize;
        let dyn_copy = dyn_in_rx_load[orig_dyn_off..orig_dyn_off + orig_dyn_sz].to_vec();
        // Copy PT_DYNAMIC bytes to 0x1080 (inside RX PT_LOAD [0x1000, 0x1200), disjoint from code [0x1000, 0x1005)).
        let rx_dyn_off = 0x1080usize;
        dyn_in_rx_load[rx_dyn_off..rx_dyn_off + orig_dyn_sz].copy_from_slice(&dyn_copy);
        let dyn_ph_off = ELF64_EHDR_SIZE + dyn_idx * ELF64_PHDR_MIN_SIZE;
        dyn_in_rx_load[dyn_ph_off + 8..dyn_ph_off + 16]
            .copy_from_slice(&(rx_dyn_off as u64).to_le_bytes());
        dyn_in_rx_load[dyn_ph_off + 16..dyn_ph_off + 24]
            .copy_from_slice(&(rx_dyn_off as u64).to_le_bytes());
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_in_rx_load,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
            "RO PT_DYNAMIC inside RX PT_LOAD must fail closed"
        );
    }

    #[test]
    fn r32_p2_c_linear_strtab_preindexing_covers_shstrtab_and_symtab_strtab() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // Construct an ET_REL ELF with a large shared-suffix `.shstrtab` (4 KiB + ".text\0")
        // and shared-suffix `.strtab` (4 KiB + "sum_ab\0") with many section headers and
        // `.symtab` entries pointing at overlapping suffixes, ensuring parse_elf64_full and
        // extract_elf_symbol_text resolve both cleanly via O(1) IndexedStrtab lookups.
        let prefix = "x".repeat(4096);
        let mut shstrtab = vec![0u8];
        let sh_text_base = shstrtab.len();
        shstrtab.extend_from_slice(prefix.as_bytes());
        let sh_text_name = (shstrtab.len()) as u32;
        shstrtab.extend_from_slice(b".text\0");
        let sh_symtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let sh_strtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let sh_shstrtab_name = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");

        let mut strtab = vec![0u8];
        let sym_prefix_base = strtab.len();
        strtab.extend_from_slice(prefix.as_bytes());
        let target_sym_name_off = strtab.len() as u32;
        strtab.extend_from_slice(b"sum_ab\0");

        // Build .symtab with 256 shared-suffix dummy symbols + target symbol `sum_ab`.
        let mut symtab = vec![0u8; ELF64_SYM_SIZE]; // index 0: STN_UNDEF
        for i in 0..256usize {
            let mut e = [0u8; ELF64_SYM_SIZE];
            let name_off = (sym_prefix_base + i) as u32;
            e[0..4].copy_from_slice(&name_off.to_le_bytes());
            e[4] = (STB_LOCAL << 4) | STT_FUNC;
            e[6..8].copy_from_slice(&1u16.to_le_bytes());
            symtab.extend_from_slice(&e);
        }
        let mut target_sym = [0u8; ELF64_SYM_SIZE];
        target_sym[0..4].copy_from_slice(&target_sym_name_off.to_le_bytes());
        target_sym[4] = (STB_GLOBAL << 4) | STT_FUNC;
        target_sym[5] = STV_DEFAULT;
        target_sym[6..8].copy_from_slice(&1u16.to_le_bytes());
        target_sym[8..16].copy_from_slice(&0u64.to_le_bytes());
        target_sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&target_sym);

        let mut elf = vec![0u8; ELF64_EHDR_SIZE];
        let text_off = elf.len() as u64;
        elf.extend_from_slice(&code);
        while !elf.len().is_multiple_of(8) {
            elf.push(0);
        }
        let symtab_off = elf.len() as u64;
        elf.extend_from_slice(&symtab);
        let strtab_off = elf.len() as u64;
        elf.extend_from_slice(&strtab);
        let shstrtab_off = elf.len() as u64;
        elf.extend_from_slice(&shstrtab);
        while !elf.len().is_multiple_of(8) {
            elf.push(0);
        }
        let shoff = elf.len() as u64;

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
                sh_name: sh_text_name,
                sh_type: 1,
                sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                sh_addr: 0,
                sh_offset: text_off,
                sh_size: code.len() as u64,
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
                sh_info: 257,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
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
        // Append 128 non-alloc dummy sections sharing overlapping suffixes in `.shstrtab`.
        for i in 0..128usize {
            shdrs.push(ShdrOwned {
                sh_name: (sh_text_base + i) as u32,
                sh_type: 1,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: 0,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            });
        }

        for s in &shdrs {
            elf.extend_from_slice(&s.sh_name.to_le_bytes());
            elf.extend_from_slice(&s.sh_type.to_le_bytes());
            elf.extend_from_slice(&s.sh_flags.to_le_bytes());
            elf.extend_from_slice(&s.sh_addr.to_le_bytes());
            elf.extend_from_slice(&s.sh_offset.to_le_bytes());
            elf.extend_from_slice(&s.sh_size.to_le_bytes());
            elf.extend_from_slice(&s.sh_link.to_le_bytes());
            elf.extend_from_slice(&s.sh_info.to_le_bytes());
            elf.extend_from_slice(&s.sh_addralign.to_le_bytes());
            elf.extend_from_slice(&s.sh_entsize.to_le_bytes());
        }
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_REL.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[40..48].copy_from_slice(&shoff.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[58..60].copy_from_slice(&(ELF64_SHDR_MIN_SIZE as u16).to_le_bytes());
        elf[60..62].copy_from_slice(&(shdrs.len() as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let parsed = parse_elf64_full(&elf).expect("shared-suffix .shstrtab must parse cleanly");
        assert_eq!(parsed.sections[1].name, ".text");
        assert_eq!(parsed.sections[5].name.len(), 4096 + ".text".len());
        assert_eq!(parsed.sections[6].name.len(), 4095 + ".text".len());

        let extracted = extract_elf_symbol_text(&elf, "sum_ab")
            .expect("shared-suffix .shstrtab and .strtab must extract target symbol cleanly");
        assert_eq!(extracted.bytes, code);
    }

    #[test]
    fn r32_p1_3_validate_exported_func_delegates_to_shared_glibc_predicate_first() {
        let make_sym = |st_bind: u8, st_type: u8, st_vis: u8, st_shndx_raw: u16, st_value: u64| {
            ResolvedSymbol {
                sym_idx: 1,
                sec_idx: usize::from(st_shndx_raw),
                st_shndx_raw,
                st_info: (st_bind << 4) | st_type,
                st_other: st_vis,
                st_value,
                st_size: 5,
                st_bind,
                st_type,
                st_vis,
            }
        };

        // 1. Fails shared glibc base predicate (`st_shndx == SHN_UNDEF`) -> E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC.
        let undef = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, SHN_UNDEF, 0x1000);
        assert!(!is_glibc_exportable_dynamic_symbol(
            undef.st_info,
            undef.st_other,
            undef.st_shndx_raw,
            undef.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &undef,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 2. Fails shared glibc base predicate (`st_value == 0` on valid global default func) -> E_PCC_ELF_SYMBOL_ZERO_VADDR.
        let zero_val = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, 3, 0);
        assert!(!is_glibc_exportable_dynamic_symbol(
            zero_val.st_info,
            zero_val.st_other,
            zero_val.st_shndx_raw,
            zero_val.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &zero_val,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_ZERO_VADDR"
        );

        // 3. Passes shared glibc base predicate (`STV_PROTECTED`), then rejected by stricter Noble profile.
        let protected = make_sym(STB_GLOBAL, STT_FUNC, STV_PROTECTED, 3, 0x1000);
        assert!(is_glibc_exportable_dynamic_symbol(
            protected.st_info,
            protected.st_other,
            protected.st_shndx_raw,
            protected.st_value
        ));
        assert_eq!(
            validate_exported_func_symbol(
                &protected,
                "sum_ab",
                ".dynsym",
                SymbolAddressMode::LoadedVirtualAddress
            )
            .unwrap_err()
            .code,
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC"
        );

        // 4. Valid strictly exported default-visibility global function passes both predicates.
        let good = make_sym(STB_GLOBAL, STT_FUNC, STV_DEFAULT, 3, 0x1000);
        assert!(is_glibc_exportable_dynamic_symbol(
            good.st_info,
            good.st_other,
            good.st_shndx_raw,
            good.st_value
        ));
        validate_exported_func_symbol(
            &good,
            "sum_ab",
            ".dynsym",
            SymbolAddressMode::LoadedVirtualAddress,
        )
        .expect("valid global default STT_FUNC with non-zero vaddr must pass");
    }

    #[test]
    fn r33_p2_1_caches_indexed_strtab_across_multiple_symtabs_sharing_strtab() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).unwrap();
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("synthetic ELF has .symtab");
        let shared_strtab_idx = orig_symtab.sh_link;
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);

        // Append 15 additional `SHT_SYMTAB` section headers pointing to the SAME `shared_strtab_idx`,
        // plus one distinct `SHT_STRTAB` + `SHT_SYMTAB` pair to prove distinct string tables are
        // cached independently.
        let extra_shared_symtabs = 15usize;
        let mut elf = base.clone();

        // Build a second distinct string table + matching symtab with a benign non-target symbol.
        let mut alt_strtab = Vec::new();
        alt_strtab.push(0);
        let alt_name_off = alt_strtab.len() as u32;
        alt_strtab.extend_from_slice(b"other_helper\0");
        let alt_strtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(alt_strtab_off, 0);
        elf.extend_from_slice(&alt_strtab);

        let mut alt_symtab = vec![0u8; ELF64_SYM_SIZE];
        alt_symtab.extend_from_slice(&alt_name_off.to_le_bytes());
        alt_symtab.push((STB_GLOBAL << 4) | STT_FUNC);
        alt_symtab.push(STV_DEFAULT);
        alt_symtab.extend_from_slice(&3u16.to_le_bytes());
        alt_symtab.extend_from_slice(&0x1000u64.to_le_bytes());
        alt_symtab.extend_from_slice(&(code.len() as u64).to_le_bytes());
        let alt_symtab_off = align_up(elf.len(), 8).unwrap();
        elf.resize(alt_symtab_off, 0);
        elf.extend_from_slice(&alt_symtab);

        // Relocate the section header table to the end of `elf` with all original shdrs +
        // 15 duplicate `SHT_SYMTAB`s sharing `shared_strtab_idx` + `alt_strtab` + `alt_symtab`.
        let new_shoff = align_up(elf.len(), 8).unwrap();
        elf.resize(new_shoff, 0);
        let orig_shdr_bytes = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();
        elf.extend_from_slice(&orig_shdr_bytes);

        let symtab_shdr_start = orig_symtab.index * orig_shentsize;
        let symtab_shdr_template =
            orig_shdr_bytes[symtab_shdr_start..symtab_shdr_start + orig_shentsize].to_vec();
        for _ in 0..extra_shared_symtabs {
            elf.extend_from_slice(&symtab_shdr_template);
        }

        let alt_strtab_idx = (orig_shnum + extra_shared_symtabs) as u32;
        write_shdr(
            &mut elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: alt_strtab_off as u64,
                sh_size: alt_strtab.len() as u64,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: alt_symtab_off as u64,
                sh_size: alt_symtab.len() as u64,
                sh_link: alt_strtab_idx,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );

        let total_shnum = (orig_shnum + extra_shared_symtabs + 2) as u16;
        elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
        elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());

        // 1. Direct cache verification: scanning all 16 SHT_SYMTAB sections sharing
        //    `shared_strtab_idx` builds `IndexedStrtab` ONCE; scanning the 17th SHT_SYMTAB
        //    linked to `alt_strtab_idx` builds a second entry (total 2 builds for 17 symtabs).
        let parsed = parse_elf64_full(&elf).expect("parse multi-symtab ELF");
        let mut cache = StrtabIndexCache::new(parsed.file_len);
        let mut symtab_budget = SymtabScanBudget::new(parsed.file_len);
        let mut shared_hits = 0usize;
        let mut alt_scans = 0usize;
        for sym_sec in parsed.sections.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
            let found = find_symbol_in_table(
                &parsed,
                sym_sec,
                "sum_ab",
                sym_sec.name,
                SymbolTableStrtab::CachedSectionStrtab(&mut cache),
                &mut symtab_budget,
            )
            .expect("cached SHT_SYMTAB scan must succeed");
            if sym_sec.sh_link == shared_strtab_idx {
                let sym = found.expect("shared-strtab SHT_SYMTAB must resolve `sum_ab`");
                assert_eq!(sym.st_value, 0x1000);
                assert_eq!(sym.st_size, code.len() as u64);
                shared_hits += 1;
                assert_eq!(
                    cache.build_count(),
                    1,
                    "shared SHT_STRTAB must be indexed at most ONCE across all sharing SHT_SYMTABs"
                );
            } else {
                assert!(found.is_none());
                alt_scans += 1;
            }
        }
        assert_eq!(shared_hits, 1 + extra_shared_symtabs);
        assert_eq!(alt_scans, 1);
        assert_eq!(cache.build_count(), 2);
        assert_eq!(cache.cached_strtab_count(), 2);

        // 2. End-to-end dynamic extraction succeeds cleanly with all 17 SHT_SYMTAB sections.
        assert_eq!(
            extract_elf_symbol_text(&elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with cached multi-symtab ELF")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&elf, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only must succeed with cached multi-symtab ELF")
                .bytes,
            code
        );

        // 3. Negative control: corrupting a single symbol in the 17th symtab to STT_GNU_IFUNC
        //    STILL fails closed with `E_PCC_ELF_IFUNC_FORBIDDEN` even with caching active.
        let mut bad_ifunc = elf;
        bad_ifunc[alt_symtab_off + ELF64_SYM_SIZE + 4] = (STB_GLOBAL << 4) | STT_GNU_IFUNC;
        assert_eq!(
            extract_elf_symbol_text(&bad_ifunc, "sum_ab")
                .unwrap_err()
                .code,
            "E_PCC_ELF_IFUNC_FORBIDDEN"
        );
    }

    #[test]
    fn r33_p2_5_rejects_non_readable_pt_load_for_dynamic_metadata() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let meta_vaddr: u64 = 0x4000;
        let meta_size: u64 = 0x400;

        // Helper: rewrite a single dynamic entry `(target_tag -> new_val)` inside `PT_DYNAMIC`.
        let patch_dt_val = |elf: &mut [u8], dyn_off: usize, dyn_sz: usize, target_tag: i64, new_val: u64| {
            let mut patched = false;
            for off in (dyn_off..dyn_off + dyn_sz).step_by(ELF64_DYN_SIZE) {
                let tag = i64::from_le_bytes(elf[off..off + 8].try_into().unwrap());
                if tag == target_tag {
                    elf[off + 8..off + 16].copy_from_slice(&new_val.to_le_bytes());
                    patched = true;
                }
                if tag == DT_NULL {
                    break;
                }
            }
            assert!(patched, "failed to find DT tag {target_tag} in PT_DYNAMIC");
        };

        // Helper: rewrite `sh_addr` and `sh_offset` of a named section header.
        let patch_section_addr_off = |elf: &mut [u8], sec_idx: usize, new_addr: u64, new_off: u64| {
            let shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
            let shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
            let base = shoff + sec_idx * shentsize;
            elf[base + 16..base + 24].copy_from_slice(&new_addr.to_le_bytes());
            elf[base + 24..base + 32].copy_from_slice(&new_off.to_le_bytes());
        };

        // Helper: build a dynamic ELF with an extra `PT_LOAD` at `meta_vaddr = 0x4000` carrying
        // `meta_load_flags`, then relocate ONLY the selected metadata table to `0x4000` so every
        // other dynamic table remains in readable `PF_R` segments.
        let build_relocated_meta_elf = |target: &str, meta_load_flags: u32| -> Vec<u8> {
            let mut opts = SyntheticDynOpts {
                extra_phdrs: vec![(
                    PT_LOAD,
                    meta_load_flags,
                    meta_vaddr,
                    meta_vaddr,
                    meta_size,
                    meta_size,
                    0x1000,
                )],
                ..Default::default()
            };
            if target == ".rela.dyn" {
                opts.rela_dyn_entries = vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))];
                opts.publish_dt_rela = true;
            } else if target == ".rel.dyn" {
                opts.dt_rel_entries = vec![(SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE))];
            } else if target == ".gnu.hash" {
                let mut gh = Vec::new();
                gh.extend_from_slice(&1u32.to_le_bytes()); // nbuckets
                gh.extend_from_slice(&1u32.to_le_bytes()); // symoffset
                gh.extend_from_slice(&1u32.to_le_bytes()); // bloom_size
                gh.extend_from_slice(&6u32.to_le_bytes()); // bloom_shift
                gh.extend_from_slice(&u64::MAX.to_le_bytes()); // bloom[0]
                gh.extend_from_slice(&1u32.to_le_bytes()); // bucket[0] -> sym 1
                let chain0 = (gnu_hash(b"sum_ab") & !1u32) | 1u32;
                gh.extend_from_slice(&chain0.to_le_bytes()); // chain[0] with stop bit
                opts.omit_dt_hash = true;
                opts.dt_gnu_hash_raw_override = Some(gh);
            }

            let mut elf = build_synthetic_elf64_dyn("sum_ab", &code, &opts);
            let min_len = (meta_vaddr + meta_size) as usize;
            if elf.len() < min_len {
                elf.resize(min_len, 0);
            }
            let parsed = parse_elf64_full(&elf).unwrap();
            let dyn_ph = parsed
                .phdrs
                .iter()
                .find(|p| p.p_type == PT_DYNAMIC)
                .unwrap();
            let dyn_off = dyn_ph.p_offset as usize;
            let dyn_sz = dyn_ph.p_filesz as usize;
            let dyn_info = scan_dynamic_entries(&elf[dyn_off..dyn_off + dyn_sz]).unwrap();

            match target {
                ".dynsym" => {
                    let sec = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    let data = sec.data.to_vec();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + data.len()]
                        .copy_from_slice(&data);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_SYMTAB, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".dynstr" => {
                    let dynsym = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
                    let sec = &parsed.sections[dynsym.sh_link as usize];
                    let data = sec.data.to_vec();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + data.len()]
                        .copy_from_slice(&data);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_STRTAB, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".hash" => {
                    let hash_vaddr = dyn_info.dt_hash.unwrap() as usize;
                    // Copy 64 bytes (well past the 20-byte synthetic SysV hash table).
                    let hash_bytes = elf[hash_vaddr..hash_vaddr + 64].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + hash_bytes.len()]
                        .copy_from_slice(&hash_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_HASH, meta_vaddr);
                }
                ".gnu.hash" => {
                    let ghash_vaddr = dyn_info.dt_gnu_hash.unwrap() as usize;
                    let ghash_bytes = elf[ghash_vaddr..ghash_vaddr + 64].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + ghash_bytes.len()]
                        .copy_from_slice(&ghash_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_GNU_HASH, meta_vaddr);
                }
                ".rela.dyn" => {
                    let rela_vaddr = dyn_info.dt_rela.unwrap() as usize;
                    let rela_sz = dyn_info.dt_relasz.unwrap() as usize;
                    let rela_bytes = elf[rela_vaddr..rela_vaddr + rela_sz].to_vec();
                    let sec = parsed.sections.iter().find(|s| s.sh_type == SHT_RELA).unwrap();
                    let sec_idx = sec.index;
                    elf[meta_vaddr as usize..meta_vaddr as usize + rela_bytes.len()]
                        .copy_from_slice(&rela_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_RELA, meta_vaddr);
                    patch_section_addr_off(&mut elf, sec_idx, meta_vaddr, meta_vaddr);
                }
                ".rel.dyn" => {
                    let rel_vaddr = dyn_info.dt_rel.unwrap() as usize;
                    let rel_sz = dyn_info.dt_relsz.unwrap() as usize;
                    let rel_bytes = elf[rel_vaddr..rel_vaddr + rel_sz].to_vec();
                    elf[meta_vaddr as usize..meta_vaddr as usize + rel_bytes.len()]
                        .copy_from_slice(&rel_bytes);
                    patch_dt_val(&mut elf, dyn_off, dyn_sz, DT_REL, meta_vaddr);
                }
                other => panic!("unexpected metadata target {other}"),
            }
            elf
        };

        for target in [".dynsym", ".dynstr", ".hash", ".gnu.hash", ".rela.dyn", ".rel.dyn"] {
            // 1. Positive control: identical relocated layout with `PF_R` set succeeds cleanly.
            let readable_elf = build_relocated_meta_elf(target, PF_R);
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &readable_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_or_else(|e| panic!("readable PF_R {target} must succeed, got: {e}"))
                .bytes,
                code
            );

            // 2. Negative controls: removing `PF_R` (`p_flags = 0` or `PF_W`) MUST fail closed
            //    with `E_PCC_ELF_METADATA_NOT_READABLE` on both extraction entrypoints!
            for bad_flags in [0u32, PF_W] {
                let unreadable_elf = build_relocated_meta_elf(target, bad_flags);
                let err_sym = extract_elf_symbol_text(&unreadable_elf, "sum_ab")
                    .expect_err("non-readable PT_LOAD metadata must fail closed");
                assert_eq!(
                    err_sym.code, "E_PCC_ELF_METADATA_NOT_READABLE",
                    "extract_elf_symbol_text for {target} in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
                );
                let err_lv = extract_elf_dynamic_symbol_text_loader_view_only(
                    &unreadable_elf,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES,
                )
                .expect_err("loader-view-only non-readable PT_LOAD metadata must fail closed");
                assert_eq!(
                    err_lv.code, "E_PCC_ELF_METADATA_NOT_READABLE",
                    "loader-view-only for {target} in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
                );
            }
        }

        // 3. PT_DYNAMIC itself in a `PF_R == 0` `PT_LOAD` (`p_flags = 0` or `PF_W`) also fails
        //    closed with `E_PCC_ELF_METADATA_NOT_READABLE`.
        for bad_flags in [0u32, PF_W] {
            let bad_dyn = build_synthetic_elf64_dyn(
                "sum_ab",
                &code,
                &SyntheticDynOpts {
                    rw_load_flags_override: Some(bad_flags),
                    pt_dynamic_flags_override: Some(bad_flags),
                    ..Default::default()
                },
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dyn,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .unwrap_err()
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "PT_DYNAMIC in PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }
    }

    #[test]
    fn r34_p2_3_physical_span_strtab_cache_budget_and_preindexed_shndx() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Physical-span deduplication: distinct SHT_STRTAB section headers
        //     aliasing the exact same physical `(sh_offset, sh_size)` share ONE
        //     single `IndexedStrtab` build (both for `.strtab` aliases and for
        //     `.dynstr` aliases seeded via `insert_preindexed`).
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).unwrap();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        let orig_shnum = u16::from_le_bytes(base[60..62].try_into().unwrap()) as usize;
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .unwrap();
        let orig_strtab = &parsed_base.sections[orig_symtab.sh_link as usize];
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .unwrap();
        let orig_dynstr = &parsed_base.sections[orig_dynsym.sh_link as usize];
        assert_ne!(
            orig_strtab.sh_offset, orig_dynstr.sh_offset,
            "synthetic ELF .strtab and .dynstr should occupy distinct physical offsets"
        );

        let mut alias_elf = base.clone();
        let alias_shoff = align_up(alias_elf.len(), 8).unwrap();
        alias_elf.resize(alias_shoff, 0);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();
        alias_elf.extend_from_slice(&orig_shdrs);

        // Append alias SHT_STRTAB #1 -> exact same physical span as `.strtab`
        let strtab_alias_idx = orig_shnum as u32;
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_strtab.sh_offset,
                sh_size: orig_strtab.sh_size,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append extra SHT_SYMTAB pointing to `strtab_alias_idx`
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_symtab.sh_offset,
                sh_size: orig_symtab.sh_size,
                sh_link: strtab_alias_idx,
                sh_info: orig_symtab.sh_info,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append alias SHT_STRTAB #2 -> exact same physical span as `.dynstr`
        let dynstr_alias_idx = (orig_shnum + 2) as u32;
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_dynstr.sh_offset,
                sh_size: orig_dynstr.sh_size,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        // Append extra SHT_SYMTAB pointing to `dynstr_alias_idx`
        write_shdr(
            &mut alias_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: orig_symtab.sh_offset,
                sh_size: orig_symtab.sh_size,
                sh_link: dynstr_alias_idx,
                sh_info: orig_symtab.sh_info,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        let alias_shnum = (orig_shnum + 4) as u16;
        alias_elf[40..48].copy_from_slice(&(alias_shoff as u64).to_le_bytes());
        alias_elf[60..62].copy_from_slice(&alias_shnum.to_le_bytes());

        let parsed_alias = parse_elf64_full(&alias_elf).expect("parse aliased strtab ELF");
        let mut cache = StrtabIndexCache::new(parsed_alias.file_len);
        // Seed `.dynstr` first (matching `extract_loader_view_symbol_text`).
        let dynstr_sec = &parsed_alias.sections[orig_dynstr.index];
        cache
            .insert_preindexed(dynstr_sec, IndexedStrtab::new(dynstr_sec.data))
            .expect("seeding .dynstr must fit budget");
        assert_eq!(cache.build_count(), 0);
        assert_eq!(cache.cached_strtab_count(), 1);
        assert_eq!(cache.cumulative_indexed_bytes(), dynstr_sec.data.len());

        // Scan all three SHT_SYMTAB sections:
        //  1. original `.symtab` -> `.strtab` (builds 1 new index)
        //  2. alias symtab #1 -> `strtab_alias_idx` (same physical span as `.strtab` -> 0 new builds!)
        //  3. alias symtab #2 -> `dynstr_alias_idx` (same physical span as `.dynstr` -> 0 new builds!)
        let symtabs: Vec<&Elf64ShdrFull<'_>> = parsed_alias
            .sections
            .iter()
            .filter(|s| s.sh_type == SHT_SYMTAB)
            .collect();
        assert_eq!(symtabs.len(), 3);
        let mut alias_budget = SymtabScanBudget::new(parsed_alias.file_len);
        for sym_sec in symtabs {
            let found = find_symbol_in_table(
                &parsed_alias,
                sym_sec,
                "sum_ab",
                sym_sec.name,
                SymbolTableStrtab::CachedSectionStrtab(&mut cache),
                &mut alias_budget,
            )
            .expect("aliased SHT_STRTAB scan must succeed")
            .expect("sum_ab must resolve");
            assert_eq!(found.st_value, 0x1000);
        }
        assert_eq!(
            cache.build_count(),
            1,
            "two distinct SHT_STRTAB headers aliasing `.strtab` + one aliasing `.dynstr` must perform ONLY 1 new IndexedStrtab build"
        );
        assert_eq!(cache.cached_strtab_count(), 2);
        assert_eq!(
            cache.cumulative_indexed_bytes(),
            dynstr_sec.data.len() + orig_strtab.data.len()
        );
        assert_eq!(
            extract_elf_symbol_text(&alias_elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with aliased SHT_STRTABs")
                .bytes,
            code
        );

        // ---------------------------------------------------------------------
        // (b) Cumulative budget enforcement: overlapping non-identical string
        //     tables whose total indexed bytes exceed `elf_bytes.len()` MUST
        //     fail closed with `E_PCC_ELF_STRTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let mut budget_elf = base.clone();
        // Append a valid single-entry (STN_UNDEF only) symtab payload so extra symtabs scan cleanly.
        let empty_symtab_off = align_up(budget_elf.len(), 8).unwrap();
        budget_elf.resize(empty_symtab_off, 0);
        budget_elf.extend_from_slice(&[0u8; ELF64_SYM_SIZE]);

        let budget_shoff = align_up(budget_elf.len(), 8).unwrap();
        budget_elf.resize(budget_shoff, 0);
        let budget_shnum = (orig_shnum + 4) as u16;
        let final_budget_len = budget_shoff + (budget_shnum as usize) * ELF64_SHDR_MIN_SIZE;
        let overlap_len = (final_budget_len - 16) as u64;
        assert!(
            (overlap_len as usize) * 2 > final_budget_len,
            "two overlapping spans must exceed total ELF file length"
        );

        budget_elf.extend_from_slice(&orig_shdrs);
        let ov_strtab_0 = orig_shnum as u32;
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 0,
                sh_size: overlap_len,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: empty_symtab_off as u64,
                sh_size: ELF64_SYM_SIZE as u64,
                sh_link: ov_strtab_0,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        let ov_strtab_1 = (orig_shnum + 2) as u32;
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: 1,
                sh_size: overlap_len,
                sh_link: 0,
                sh_info: 0,
                sh_addralign: 1,
                sh_entsize: 0,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        write_shdr(
            &mut budget_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: empty_symtab_off as u64,
                sh_size: ELF64_SYM_SIZE as u64,
                sh_link: ov_strtab_1,
                sh_info: 1,
                sh_addralign: 8,
                sh_entsize: ELF64_SYM_SIZE as u64,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        assert_eq!(budget_elf.len(), final_budget_len);
        budget_elf[40..48].copy_from_slice(&(budget_shoff as u64).to_le_bytes());
        budget_elf[60..62].copy_from_slice(&budget_shnum.to_le_bytes());

        assert_eq!(
            extract_elf_symbol_text(&budget_elf, "sum_ab")
                .expect_err("overlapping string tables exceeding file size must fail closed")
                .code,
            "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &budget_elf,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only overlapping string tables must fail closed")
            .code,
            "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (c) Pre-indexed `SHT_SYMTAB_SHNDX` map: resolves `SHN_XINDEX` in
        //     O(log s) without rescanning all sections, and rejects duplicate
        //     `SHT_SYMTAB_SHNDX` sections linked to the same `sh_link`.
        // ---------------------------------------------------------------------
        let mut shndx_elf = base.clone();
        // Patch `.symtab` entry 1 (`sum_ab`) `st_shndx` to `SHN_XINDEX` (0xffff).
        let sym1_shndx_off = orig_symtab.sh_offset as usize + ELF64_SYM_SIZE + 6;
        shndx_elf[sym1_shndx_off..sym1_shndx_off + 2].copy_from_slice(&SHN_XINDEX.to_le_bytes());
        // Append SHT_SYMTAB_SHNDX payload: [0 (STN_UNDEF), 3 (.text)]
        let shndx_data_off = align_up(shndx_elf.len(), 4).unwrap();
        shndx_elf.resize(shndx_data_off, 0);
        shndx_elf.extend_from_slice(&0u32.to_le_bytes());
        shndx_elf.extend_from_slice(&3u32.to_le_bytes());

        let shndx_shoff = align_up(shndx_elf.len(), 8).unwrap();
        shndx_elf.resize(shndx_shoff, 0);
        shndx_elf.extend_from_slice(&orig_shdrs);
        let shndx_sec_idx = orig_shnum;
        write_shdr(
            &mut shndx_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB_SHNDX,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shndx_data_off as u64,
                sh_size: 8,
                sh_link: orig_symtab.index as u32,
                sh_info: 0,
                sh_addralign: 4,
                sh_entsize: 4,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        shndx_elf[40..48].copy_from_slice(&(shndx_shoff as u64).to_le_bytes());
        shndx_elf[60..62].copy_from_slice(&((orig_shnum + 1) as u16).to_le_bytes());

        let parsed_shndx = parse_elf64_full(&shndx_elf).expect("parse SHT_SYMTAB_SHNDX ELF");
        assert_eq!(
            parsed_shndx.symtab_shndx_by_symtab.get(&orig_symtab.index),
            Some(&shndx_sec_idx),
            "parse_elf64_full must pre-index SHT_SYMTAB_SHNDX by symtab sh_link"
        );
        let mut shndx_cache = StrtabIndexCache::new(parsed_shndx.file_len);
        let mut shndx_budget = SymtabScanBudget::new(parsed_shndx.file_len);
        let resolved_xindex = find_symbol_in_table(
            &parsed_shndx,
            &parsed_shndx.sections[orig_symtab.index],
            "sum_ab",
            ".symtab",
            SymbolTableStrtab::CachedSectionStrtab(&mut shndx_cache),
            &mut shndx_budget,
        )
        .expect("SHN_XINDEX resolution must succeed")
        .expect("sum_ab must resolve via SHT_SYMTAB_SHNDX");
        assert_eq!(resolved_xindex.st_shndx_raw, SHN_XINDEX);
        assert_eq!(resolved_xindex.sec_idx, 3);
        assert_eq!(
            extract_elf_symbol_text(&shndx_elf, "sum_ab")
                .expect("extract_elf_symbol_text must succeed with pre-indexed SHT_SYMTAB_SHNDX")
                .bytes,
            code
        );

        // Negative control: duplicate `SHT_SYMTAB_SHNDX` linked to the same symbol table MUST
        // fail closed with `E_PCC_SYMTAB_INVALID` in `parse_elf64_full`.
        let mut dup_shndx_elf = shndx_elf;
        write_shdr(
            &mut dup_shndx_elf,
            &ShdrOwned {
                sh_name: 0,
                sh_type: SHT_SYMTAB_SHNDX,
                sh_flags: 0,
                sh_addr: 0,
                sh_offset: shndx_data_off as u64,
                sh_size: 8,
                sh_link: orig_symtab.index as u32,
                sh_info: 0,
                sh_addralign: 4,
                sh_entsize: 4,
            },
            ELF64_SHDR_MIN_SIZE,
        );
        dup_shndx_elf[60..62].copy_from_slice(&((orig_shnum + 2) as u16).to_le_bytes());
        assert_eq!(
            parse_elf64_full(&dup_shndx_elf)
                .expect_err("duplicate SHT_SYMTAB_SHNDX for same sh_link must fail closed")
                .code,
            "E_PCC_SYMTAB_INVALID"
        );
        assert_eq!(
            extract_elf_symbol_text(&dup_shndx_elf, "sum_ab")
                .expect_err("extract_elf_symbol_text must reject duplicate SHT_SYMTAB_SHNDX")
                .code,
            "E_PCC_SYMTAB_INVALID"
        );
    }

    #[test]
    fn r34_p2_4_rejects_non_readable_pt_load_covering_phdr_table_and_allows_unmapped_fallback() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let meta_vaddr: u64 = 0x4000;
        let meta_size: u64 = 0x400;

        // Build a synthetic ET_DYN where ALL dynamic metadata (`.dynsym`, `.dynstr`, `DT_HASH`)
        // resides in a dedicated readable `PF_R` PT_LOAD at `0x4000`, so page-0 `PT_LOAD[0]`
        // ONLY maps the header region containing `Elf64_Ehdr` + `Elf64_Phdr`.
        let mut base = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                extra_phdrs: vec![(
                    PT_LOAD,
                    PF_R,
                    meta_vaddr,
                    meta_vaddr,
                    meta_size,
                    meta_size,
                    0x1000,
                )],
                ..Default::default()
            },
        );
        let min_len = (meta_vaddr + meta_size) as usize;
        if base.len() < min_len {
            base.resize(min_len, 0);
        }

        let patch_dt_val = |elf: &mut [u8], dyn_off: usize, dyn_sz: usize, target_tag: i64, new_val: u64| {
            let mut patched = false;
            for off in (dyn_off..dyn_off + dyn_sz).step_by(ELF64_DYN_SIZE) {
                let tag = i64::from_le_bytes(elf[off..off + 8].try_into().unwrap());
                if tag == target_tag {
                    elf[off + 8..off + 16].copy_from_slice(&new_val.to_le_bytes());
                    patched = true;
                }
                if tag == DT_NULL {
                    break;
                }
            }
            assert!(patched, "failed to find DT tag {target_tag}");
        };
        let patch_section_addr_off = |elf: &mut [u8], sec_idx: usize, new_addr: u64, new_off: u64| {
            let shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
            let shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
            let base_off = shoff + sec_idx * shentsize;
            elf[base_off + 16..base_off + 24].copy_from_slice(&new_addr.to_le_bytes());
            elf[base_off + 24..base_off + 32].copy_from_slice(&new_off.to_le_bytes());
        };
        let patch_phdr = |elf: &mut [u8],
                          ph_idx: usize,
                          p_type: u32,
                          p_flags: u32,
                          p_offset: u64,
                          p_vaddr: u64,
                          p_filesz: u64,
                          p_memsz: u64| {
            let phoff = u64::from_le_bytes(elf[32..40].try_into().unwrap()) as usize;
            let off = phoff + ph_idx * ELF64_PHDR_MIN_SIZE;
            elf[off..off + 4].copy_from_slice(&p_type.to_le_bytes());
            elf[off + 4..off + 8].copy_from_slice(&p_flags.to_le_bytes());
            elf[off + 8..off + 16].copy_from_slice(&p_offset.to_le_bytes());
            elf[off + 16..off + 24].copy_from_slice(&p_vaddr.to_le_bytes());
            elf[off + 24..off + 32].copy_from_slice(&p_vaddr.to_le_bytes());
            elf[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
            elf[off + 40..off + 48].copy_from_slice(&p_memsz.to_le_bytes());
        };

        // Relocate `.dynsym`, `.dynstr`, and `DT_HASH` into `[0x4000, 0x4400)`.
        let parsed = parse_elf64_full(&base).unwrap();
        let phdr_end = parsed.e_phoff + parsed.phdr_table_bytes;
        let dyn_ph = parsed.phdrs.iter().find(|p| p.p_type == PT_DYNAMIC).unwrap();
        let dyn_off = dyn_ph.p_offset as usize;
        let dyn_sz = dyn_ph.p_filesz as usize;
        let dyn_info = scan_dynamic_entries(&base[dyn_off..dyn_off + dyn_sz]).unwrap();

        let dynsym = parsed.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).unwrap();
        let dynsym_bytes = dynsym.data.to_vec();
        let dynsym_idx = dynsym.index;
        let dynstr = &parsed.sections[dynsym.sh_link as usize];
        let dynstr_bytes = dynstr.data.to_vec();
        let dynstr_idx = dynstr.index;
        let hash_vaddr = dyn_info.dt_hash.unwrap() as usize;
        let hash_bytes = base[hash_vaddr..hash_vaddr + 64].to_vec();

        let new_dynsym = meta_vaddr as usize;
        let new_dynstr = new_dynsym + 0x100;
        let new_hash = new_dynsym + 0x200;
        base[new_dynsym..new_dynsym + dynsym_bytes.len()].copy_from_slice(&dynsym_bytes);
        base[new_dynstr..new_dynstr + dynstr_bytes.len()].copy_from_slice(&dynstr_bytes);
        base[new_hash..new_hash + hash_bytes.len()].copy_from_slice(&hash_bytes);

        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_SYMTAB, new_dynsym as u64);
        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_STRTAB, new_dynstr as u64);
        patch_dt_val(&mut base, dyn_off, dyn_sz, DT_HASH, new_hash as u64);
        patch_section_addr_off(&mut base, dynsym_idx, new_dynsym as u64, new_dynsym as u64);
        patch_section_addr_off(&mut base, dynstr_idx, new_dynstr as u64, new_dynstr as u64);

        assert!(
            phdr_end <= 0x200,
            "synthetic PHDR table end 0x{phdr_end:x} must fit below 0x200 for page-rounding test"
        );

        // 1. Positive control: page-0 PT_LOAD maps `[0, 0x300)` with `PF_R` -> succeeds.
        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("readable PF_R PHDR PT_LOAD must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only readable PF_R PHDR PT_LOAD must succeed")
                .bytes,
            code
        );

        // 2. Positive control (glibc file-copy fallback): NO `PT_LOAD` covers
        //    `[e_phoff, e_phoff + e_phnum * 56)` (replace page-0 `PT_LOAD` with `PT_NULL`).
        let mut unmapped_phdr = base.clone();
        patch_phdr(&mut unmapped_phdr, 0, PT_NULL, 0, 0, 0, 0, 0);
        assert_eq!(
            extract_elf_symbol_text(&unmapped_phdr, "sum_ab")
                .expect("unmapped PHDR table (glibc file-copy fallback) must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &unmapped_phdr,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("loader-view-only unmapped PHDR table (glibc file-copy fallback) must succeed")
            .bytes,
            code
        );

        // 3. Negative controls (direct containment `[p_offset, p_offset + p_filesz)`):
        //    page-0 `PT_LOAD` covering `[e_phoff, phdr_end)` with `PF_R == 0` (`0` or `PF_W`)
        //    MUST fail closed with `E_PCC_ELF_METADATA_NOT_READABLE`.
        for bad_flags in [0u32, PF_W] {
            let mut bad_direct = base.clone();
            patch_phdr(&mut bad_direct, 0, PT_LOAD, bad_flags, 0, 0, 0x300, 0x300);
            assert_eq!(
                extract_elf_symbol_text(&bad_direct, "sum_ab")
                    .expect_err("non-readable PT_LOAD covering PHDR table must fail closed")
                    .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "direct PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_direct,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view-only non-readable PT_LOAD covering PHDR table must fail")
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "loader-view-only direct PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }

        // 4. Negative controls (4 KiB page-rounded containment `[p_offset & !0xfff, p_offset + p_filesz)`):
        //    `p_offset = 0x200 > e_phoff (0x40)` so direct containment is false, YET glibc maps
        //    from `mapoff = 0x0` through `p_offset + p_filesz = 0x400 >= phdr_end` and selects
        //    `l_phdr` inside this segment. With `PF_R == 0`, MUST fail closed with
        //    `E_PCC_ELF_METADATA_NOT_READABLE`; with `PF_R`, MUST succeed.
        let mut page_rounded_ok = base.clone();
        patch_phdr(&mut page_rounded_ok, 0, PT_LOAD, PF_R, 0x200, 0x200, 0x200, 0x200);
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &page_rounded_ok,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("page-rounded PF_R PT_LOAD covering PHDR table must succeed")
            .bytes,
            code
        );
        for bad_flags in [0u32, PF_W] {
            let mut bad_page_rounded = base.clone();
            patch_phdr(
                &mut bad_page_rounded,
                0,
                PT_LOAD,
                bad_flags,
                0x200,
                0x200,
                0x200,
                0x200,
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_page_rounded, "sum_ab")
                    .expect_err("page-rounded non-readable PT_LOAD covering PHDR must fail closed")
                    .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "page-rounded PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_page_rounded,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("loader-view-only page-rounded non-readable PT_LOAD covering PHDR must fail")
                .code,
                "E_PCC_ELF_METADATA_NOT_READABLE",
                "loader-view-only page-rounded PHDR PT_LOAD(flags=0x{bad_flags:x}) must fail with E_PCC_ELF_METADATA_NOT_READABLE"
            );
        }

        // 5. Negative control: execute-only (`PF_X` without `PF_R`) single `PT_LOAD` mapping
        //    both `[e_phoff, phdr_end)` and `.text` MUST also fail closed with
        //    `E_PCC_ELF_METADATA_NOT_READABLE`.
        let mut exec_only_phdr = base;
        patch_phdr(&mut exec_only_phdr, 0, PT_NULL, 0, 0, 0, 0, 0);
        let combined_sz = 0x1000u64 + (code.len() as u64);
        patch_phdr(
            &mut exec_only_phdr,
            1,
            PT_LOAD,
            PF_X,
            0,
            0,
            combined_sz,
            combined_sz,
        );
        assert_eq!(
            extract_elf_symbol_text(&exec_only_phdr, "sum_ab")
                .expect_err("execute-only (PF_X, !PF_R) PT_LOAD covering PHDR must fail closed")
                .code,
            "E_PCC_ELF_METADATA_NOT_READABLE"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exec_only_phdr,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only execute-only PT_LOAD covering PHDR must fail closed")
            .code,
            "E_PCC_ELF_METADATA_NOT_READABLE"
        );
    }

    #[test]
    fn r35_p2_4_rejects_non_current_e_version() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];
        let dyn_base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);

        // Positive controls: `e_version == EV_CURRENT (1)` passes cleanly.
        validate_elf64_e_version(&dyn_base).expect("ET_DYN e_version=1 must pass");
        validate_elf64_e_version(&rel_base).expect("ET_REL e_version=1 must pass");
        assert_eq!(
            extract_elf_symbol_text(&dyn_base, "sum_ab")
                .expect("ET_DYN e_version=1 extraction must pass")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &dyn_base,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect("loader-view-only ET_DYN e_version=1 must pass")
            .bytes,
            code
        );
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("ET_REL e_version=1 extraction must pass")
                .bytes,
            code
        );

        // Negative controls: `e_version != 1` (0, 2, u32::MAX) MUST fail closed with
        // `E_PCC_ELF_BAD_VERSION` across `validate_elf64_e_version`, `parse_elf64_full`,
        // `extract_elf_symbol_text`, `extract_elf_dynamic_symbol_text_loader_view_only`,
        // and `read_pcc_note_from_elf`.
        for bad_version in [0u32, 2u32, u32::MAX] {
            let mut bad_dyn = dyn_base.clone();
            bad_dyn[20..24].copy_from_slice(&bad_version.to_le_bytes());
            assert_eq!(
                validate_elf64_e_version(&bad_dyn)
                    .expect_err("non-current e_version must fail validate_elf64_e_version")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                parse_elf64_full(&bad_dyn)
                    .expect_err("non-current e_version must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_dyn, "sum_ab")
                    .expect_err("non-current e_version must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_dynamic_symbol_text_loader_view_only(
                    &bad_dyn,
                    "sum_ab",
                    MAX_PCC_TEXT_BYTES
                )
                .expect_err("non-current e_version must fail loader-view-only extraction")
                .code,
                "E_PCC_ELF_BAD_VERSION"
            );

            let mut bad_rel = rel_base.clone();
            bad_rel[20..24].copy_from_slice(&bad_version.to_le_bytes());
            assert_eq!(
                parse_elf64_full(&bad_rel)
                    .expect_err("ET_REL non-current e_version must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_rel, "sum_ab")
                    .expect_err("ET_REL non-current e_version must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
        }

        // Negative controls: `EI_VERSION` (e_ident[6]) != EV_CURRENT (1) also fails closed
        // with `E_PCC_ELF_BAD_VERSION`.
        for bad_ei_version in [0u8, 2u8] {
            let mut bad_ident = dyn_base.clone();
            bad_ident[6] = bad_ei_version;
            assert_eq!(
                parse_elf64_full(&bad_ident)
                    .expect_err("non-current EI_VERSION must fail parse_elf64_full")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
            assert_eq!(
                extract_elf_symbol_text(&bad_ident, "sum_ab")
                    .expect_err("non-current EI_VERSION must fail extract_elf_symbol_text")
                    .code,
                "E_PCC_ELF_BAD_VERSION"
            );
        }
    }

    #[test]
    fn r35_p2_5_bounds_cumulative_symbol_rows_across_aliased_symtabs() {
        let code = [0x48u8, 0x8d, 0x04, 0x37, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Positive control: normal distinct `.dynsym` + `.symtab` pass cleanly
        //     and stay strictly within physical ELF capacity (`file_len / 24`).
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn("sum_ab", &code, &SyntheticDynOpts::default());
        let parsed_base = parse_elf64_full(&base).expect("parse base ET_DYN");
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .expect("base ET_DYN has .dynsym");
        let orig_symtab = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("base ET_DYN has .symtab");
        let orig_strtab_idx = orig_symtab.sh_link;
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();

        let mut direct_budget = SymtabScanBudget::new(parsed_base.file_len);
        let mut direct_cache = StrtabIndexCache::new(parsed_base.file_len);
        let orig_dynstr = &parsed_base.sections[orig_dynsym.sh_link as usize];
        let indexed_dynstr = IndexedStrtab::new(orig_dynstr.data);
        find_symbol_in_table(
            &parsed_base,
            orig_dynsym,
            "sum_ab",
            ".dynsym",
            SymbolTableStrtab::StrictMappedDynstr(&indexed_dynstr),
            &mut direct_budget,
        )
        .expect("direct .dynsym scan must succeed")
        .expect("sum_ab in .dynsym");
        find_symbol_in_table(
            &parsed_base,
            orig_symtab,
            "sum_ab",
            ".symtab",
            SymbolTableStrtab::CachedSectionStrtab(&mut direct_cache),
            &mut direct_budget,
        )
        .expect("direct .symtab scan must succeed")
        .expect("sum_ab in .symtab");
        let expected_rows =
            orig_dynsym.data.len() / ELF64_SYM_SIZE + orig_symtab.data.len() / ELF64_SYM_SIZE;
        assert_eq!(direct_budget.cumulative_sym_rows(), expected_rows);
        assert!(direct_budget.cumulative_sym_rows() <= direct_budget.max_sym_rows());

        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("normal distinct .dynsym + .symtab must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only normal distinct .dynsym + .symtab must succeed")
                .bytes,
            code
        );

        // Checked-addition overflow negative control on `SymtabScanBudget::charge`.
        let mut overflow_budget = SymtabScanBudget::new(4096);
        overflow_budget
            .charge(1, 0, ELF64_SYM_SIZE, ".symtab")
            .expect("single row fits");
        assert_eq!(
            overflow_budget
                .charge(usize::MAX, 0, ELF64_SYM_SIZE, ".symtab")
                .expect_err("checked_add overflow must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // Helper: appends a single large zeroed `payload_rows * 24` symbol-table payload (all
        // valid STN_UNDEF-like zero rows so no IFUNC/duplicate errors occur, and sharing the tiny
        // existing `.strtab` so `StrtabIndexCache` stays far below its byte budget), then appends
        // `alias_count` section headers of `sh_type` pointing into that payload (either exact
        // aliases when `step_rows == 0`, or distinct shifted windows when `step_rows > 0`).
        let build_aliased_dyn = |sh_type: u32, payload_rows: usize, alias_count: usize, step_rows: usize| {
            let mut elf = base.clone();
            let payload_off = align_up(elf.len(), 8).unwrap();
            elf.resize(payload_off, 0);
            let payload_bytes = payload_rows * ELF64_SYM_SIZE;
            elf.resize(payload_off + payload_bytes, 0);

            let new_shoff = align_up(elf.len(), 8).unwrap();
            elf.resize(new_shoff, 0);
            elf.extend_from_slice(&orig_shdrs);
            for k in 0..alias_count {
                let shift_rows = k * step_rows;
                assert!(shift_rows < payload_rows);
                let off = payload_off + shift_rows * ELF64_SYM_SIZE;
                let sz = (payload_rows - shift_rows) * ELF64_SYM_SIZE;
                write_shdr(
                    &mut elf,
                    &ShdrOwned {
                        sh_name: 0,
                        sh_type,
                        sh_flags: 0,
                        sh_addr: 0,
                        sh_offset: off as u64,
                        sh_size: sz as u64,
                        sh_link: orig_strtab_idx,
                        sh_info: 1,
                        sh_addralign: 8,
                        sh_entsize: ELF64_SYM_SIZE as u64,
                    },
                    ELF64_SHDR_MIN_SIZE,
                );
            }
            let total_shnum = (orig_shnum + alias_count) as u16;
            elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
            elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());
            elf
        };

        // ---------------------------------------------------------------------
        // (b) Negative control 1: exact-aliased `SHT_SYMTAB` headers exceeding
        //     physical capacity (`file_len / 24`) fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let exact_aliased_symtab = build_aliased_dyn(SHT_SYMTAB, 200, 10, 0);
        assert!(
            200 * 10 > exact_aliased_symtab.len() / ELF64_SYM_SIZE,
            "10x exact-aliased 200-row SHT_SYMTAB must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&exact_aliased_symtab, "sum_ab")
                .expect_err("exact-aliased SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exact_aliased_symtab,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only exact-aliased SHT_SYMTAB must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (c) Negative control 2: shifted/overlapping `SHT_SYMTAB` headers
        //     (every header has a distinct `(sh_offset, sh_size)`) exceeding
        //     physical capacity MUST ALSO fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let shifted_aliased_symtab = build_aliased_dyn(SHT_SYMTAB, 200, 10, 1);
        let shifted_rows: usize = (0..10).map(|k| 200 - k).sum();
        assert!(
            shifted_rows > shifted_aliased_symtab.len() / ELF64_SYM_SIZE,
            "10x shifted-overlapping SHT_SYMTAB must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&shifted_aliased_symtab, "sum_ab")
                .expect_err("shifted-overlapping SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &shifted_aliased_symtab,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only shifted-overlapping SHT_SYMTAB must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (d) Negative control 3: aliased auxiliary `SHT_DYNSYM` headers scanned
        //     via `scan_symbol_table_for_ifunc` MUST fail closed with
        //     `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let aliased_aux_dynsym = build_aliased_dyn(SHT_DYNSYM, 200, 10, 1);
        assert_eq!(
            extract_elf_symbol_text(&aliased_aux_dynsym, "sum_ab")
                .expect_err("aliased auxiliary SHT_DYNSYM exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &aliased_aux_dynsym,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only aliased auxiliary SHT_DYNSYM must fail closed")
            .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (e) Negative control 4: `ET_REL` relocatable object with aliased
        //     auxiliary `SHT_SYMTAB` headers MUST fail closed in
        //     `extract_relocatable_symbol_text` with `E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("normal ET_REL must succeed")
                .bytes,
            code
        );
        let parsed_rel = parse_elf64_full(&rel_base).expect("parse base ET_REL");
        let rel_shnum = parsed_rel.sections.len();
        let rel_shoff = u64::from_le_bytes(rel_base[40..48].try_into().unwrap()) as usize;
        let rel_shdrs = rel_base[rel_shoff..rel_shoff + rel_shnum * ELF64_SHDR_MIN_SIZE].to_vec();
        let rel_strtab_idx = parsed_rel
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("ET_REL has .symtab")
            .sh_link;

        let mut rel_aliased = rel_base;
        let rel_payload_off = align_up(rel_aliased.len(), 8).unwrap();
        let rel_payload_rows = 120usize;
        rel_aliased.resize(rel_payload_off + rel_payload_rows * ELF64_SYM_SIZE, 0);
        let rel_new_shoff = align_up(rel_aliased.len(), 8).unwrap();
        rel_aliased.resize(rel_new_shoff, 0);
        rel_aliased.extend_from_slice(&rel_shdrs);
        let rel_aliases = 8usize;
        for k in 0..rel_aliases {
            let off = rel_payload_off + k * ELF64_SYM_SIZE;
            let sz = (rel_payload_rows - k) * ELF64_SYM_SIZE;
            write_shdr(
                &mut rel_aliased,
                &ShdrOwned {
                    sh_name: 0,
                    sh_type: SHT_SYMTAB,
                    sh_flags: 0,
                    sh_addr: 0,
                    sh_offset: off as u64,
                    sh_size: sz as u64,
                    sh_link: rel_strtab_idx,
                    sh_info: 1,
                    sh_addralign: 8,
                    sh_entsize: ELF64_SYM_SIZE as u64,
                },
                ELF64_SHDR_MIN_SIZE,
            );
        }
        rel_aliased[40..48].copy_from_slice(&(rel_new_shoff as u64).to_le_bytes());
        rel_aliased[60..62].copy_from_slice(&((rel_shnum + rel_aliases) as u16).to_le_bytes());
        let rel_rows_sum: usize = (0..rel_aliases).map(|k| rel_payload_rows - k).sum();
        assert!(
            rel_rows_sum > rel_aliased.len() / ELF64_SYM_SIZE,
            "ET_REL aliased SHT_SYMTAB rows must exceed physical ELF capacity"
        );
        assert_eq!(
            extract_elf_symbol_text(&rel_aliased, "sum_ab")
                .expect_err("ET_REL aliased SHT_SYMTAB exceeding capacity must fail closed")
                .code,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED"
        );
    }

    #[test]
    fn r36_p2_3_bounds_cumulative_relocation_scan_across_aliased_reloc_sections() {
        let code = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3];

        // ---------------------------------------------------------------------
        // (a) Positive control: normal `ET_DYN` with `DT_RELA` + matching
        //     `.rela.dyn` (`SHT_RELA`) section scans the physical relocation
        //     table twice (well within `2 * file_len`) and passes cleanly.
        // ---------------------------------------------------------------------
        let base = build_synthetic_elf64_dyn(
            "sum_ab",
            &code,
            &SyntheticDynOpts {
                rela_dyn_entries: vec![
                    (SYNTHETIC_GOT_VADDR, u64::from(R_X86_64_RELATIVE)),
                    (SYNTHETIC_GOT_VADDR + 8, u64::from(R_X86_64_NONE)),
                ],
                publish_dt_rela: true,
                ..Default::default()
            },
        );
        let parsed_base = parse_elf64_full(&base).expect("parse base ET_DYN with DT_RELA");
        let orig_rela = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_RELA)
            .expect("base ET_DYN has .rela.dyn");
        let orig_dynsym = parsed_base
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_DYNSYM)
            .expect("base ET_DYN has .dynsym");
        let orig_shnum = parsed_base.sections.len();
        let orig_shoff = u64::from_le_bytes(base[40..48].try_into().unwrap()) as usize;
        let orig_shentsize = u16::from_le_bytes(base[58..60].try_into().unwrap()) as usize;
        assert_eq!(orig_shentsize, ELF64_SHDR_MIN_SIZE);
        let orig_shdrs = base[orig_shoff..orig_shoff + orig_shnum * orig_shentsize].to_vec();

        // Direct `RelocScanBudget` check across both DT_RELA and `.rela.dyn` views.
        let mut direct_budget = RelocScanBudget::new(parsed_base.file_len);
        assert_eq!(
            direct_budget.max_reloc_bytes(),
            parsed_base.file_len.saturating_mul(2)
        );
        let dest_policy = DynamicRelocDestPolicy::new(
            vec![VaddrInterval::new(SYNTHETIC_GOT_VADDR, SYNTHETIC_GOT_VADDR + 0x100).unwrap()],
            Vec::new(),
        );
        scan_reloc_table(
            orig_rela.data,
            ELF64_RELA_SIZE,
            ELF64_RELA_SIZE,
            RelocTableScanCtx {
                symtab: Some(orig_dynsym),
                fn_overlap: None,
                policy: RelocTablePolicy::DynamicSelfContained(&dest_policy),
                relative_prefix: None,
            },
            &mut direct_budget,
            "DT_RELA",
        )
        .expect("DT_RELA scan within budget must succeed");
        scan_reloc_table(
            orig_rela.data,
            ELF64_RELA_SIZE,
            ELF64_RELA_SIZE,
            RelocTableScanCtx {
                symtab: Some(orig_dynsym),
                fn_overlap: None,
                policy: RelocTablePolicy::DynamicSelfContained(&dest_policy),
                relative_prefix: None,
            },
            &mut direct_budget,
            ".rela.dyn",
        )
        .expect("matching .rela.dyn scan within budget must succeed");
        assert_eq!(direct_budget.cumulative_reloc_bytes(), orig_rela.data.len() * 2);
        assert!(direct_budget.cumulative_reloc_bytes() <= direct_budget.max_reloc_bytes());

        assert_eq!(
            extract_elf_symbol_text(&base, "sum_ab")
                .expect("normal DT_RELA + matching .rela.dyn must succeed")
                .bytes,
            code
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(&base, "sum_ab", MAX_PCC_TEXT_BYTES)
                .expect("loader-view-only normal DT_RELA + matching .rela.dyn must succeed")
                .bytes,
            code
        );

        // ---------------------------------------------------------------------
        // (b) Checked-mul and checked-add overflow negative controls on
        //     `RelocScanBudget::charge` fail closed with
        //     `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let mut mul_overflow_budget = RelocScanBudget::new(4096);
        assert_eq!(
            mul_overflow_budget
                .charge(usize::MAX, ELF64_RELA_SIZE, ".rela.dyn")
                .expect_err("checked_mul overflow must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        let mut add_overflow_budget = RelocScanBudget::new(4096);
        add_overflow_budget
            .charge(1, ELF64_RELA_SIZE, ".rela.dyn")
            .expect("single relocation entry fits");
        assert_eq!(
            add_overflow_budget
                .charge(usize::MAX, 1, ".rela.dyn")
                .expect_err("checked_add overflow must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        // Helper: appends a zeroed `payload_entries * entry_size` relocation payload (all valid
        // `R_X86_64_NONE` entries with `r_sym == 0`, so no reloc-policy or symbol errors trigger)
        // and `alias_count` non-ALLOC relocation section headers pointing into that payload
        // (exact aliases when `step_entries == 0`, shifted overlapping windows when `step_entries > 0`).
        let build_aliased_dyn_reloc =
            |sh_type: u32, entry_size: usize, payload_entries: usize, alias_count: usize, step_entries: usize| {
                let mut elf = base.clone();
                let payload_off = align_up(elf.len(), 8).unwrap();
                elf.resize(payload_off + payload_entries * entry_size, 0);

                let new_shoff = align_up(elf.len(), 8).unwrap();
                elf.resize(new_shoff, 0);
                elf.extend_from_slice(&orig_shdrs);
                for k in 0..alias_count {
                    let shift = k * step_entries;
                    assert!(shift < payload_entries);
                    let off = payload_off + shift * entry_size;
                    let sz = (payload_entries - shift) * entry_size;
                    write_shdr(
                        &mut elf,
                        &ShdrOwned {
                            sh_name: 0,
                            sh_type,
                            sh_flags: 0,
                            sh_addr: 0,
                            sh_offset: off as u64,
                            sh_size: sz as u64,
                            sh_link: orig_dynsym.index as u32,
                            sh_info: 0,
                            sh_addralign: 8,
                            sh_entsize: entry_size as u64,
                        },
                        ELF64_SHDR_MIN_SIZE,
                    );
                }
                let total_shnum = (orig_shnum + alias_count) as u16;
                elf[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
                elf[60..62].copy_from_slice(&total_shnum.to_le_bytes());
                elf
            };

        // ---------------------------------------------------------------------
        // (c) Negative control: aliased/duplicate `SHT_RELA` (both exact and
        //     shifted-overlapping) and `SHT_REL` headers on `ET_DYN` exceeding
        //     `2 * file_len` fail closed with `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let exact_aliased_rela = build_aliased_dyn_reloc(SHT_RELA, ELF64_RELA_SIZE, 500, 10, 0);
        assert!(
            500 * ELF64_RELA_SIZE * 10 > exact_aliased_rela.len() * 2,
            "10x exact-aliased 500-entry SHT_RELA must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_symbol_text(&exact_aliased_rela, "sum_ab")
                .expect_err("exact-aliased SHT_RELA exceeding budget must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &exact_aliased_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only exact-aliased SHT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        let shifted_aliased_rela = build_aliased_dyn_reloc(SHT_RELA, ELF64_RELA_SIZE, 500, 10, 1);
        let shifted_rela_bytes: usize = (0..10).map(|k| (500 - k) * ELF64_RELA_SIZE).sum();
        assert!(
            shifted_rela_bytes > shifted_aliased_rela.len() * 2,
            "10x shifted-overlapping SHT_RELA must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_symbol_text(&shifted_aliased_rela, "sum_ab")
                .expect_err("shifted-overlapping SHT_RELA exceeding budget must fail closed")
                .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &shifted_aliased_rela,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only shifted-overlapping SHT_RELA must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        let aliased_dyn_rel = build_aliased_dyn_reloc(SHT_REL, ELF64_REL_SIZE, 800, 10, 1);
        let shifted_dyn_rel_bytes: usize = (0..10).map(|k| (800 - k) * ELF64_REL_SIZE).sum();
        assert!(
            shifted_dyn_rel_bytes > aliased_dyn_rel.len() * 2,
            "10x shifted-overlapping SHT_REL on ET_DYN must exceed 2 * file_len budget"
        );
        assert_eq!(
            extract_elf_dynamic_symbol_text_loader_view_only(
                &aliased_dyn_rel,
                "sum_ab",
                MAX_PCC_TEXT_BYTES
            )
            .expect_err("loader-view-only aliased SHT_REL must fail closed")
            .code,
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
        );

        // ---------------------------------------------------------------------
        // (d) Negative control: aliased/duplicate `SHT_RELA` and `SHT_REL`
        //     headers on `ET_REL` exceeding `2 * file_len` fail closed in
        //     `extract_relocatable_symbol_text` with
        //     `E_PCC_ELF_RELOC_BUDGET_EXCEEDED`.
        // ---------------------------------------------------------------------
        let rel_base = build_synthetic_elf64_obj("sum_ab", &code);
        assert_eq!(
            extract_elf_symbol_text(&rel_base, "sum_ab")
                .expect("normal ET_REL must succeed")
                .bytes,
            code
        );
        let parsed_rel = parse_elf64_full(&rel_base).expect("parse base ET_REL");
        let rel_shnum = parsed_rel.sections.len();
        let rel_shoff = u64::from_le_bytes(rel_base[40..48].try_into().unwrap()) as usize;
        let rel_shdrs = rel_base[rel_shoff..rel_shoff + rel_shnum * ELF64_SHDR_MIN_SIZE].to_vec();
        let rel_symtab_idx = parsed_rel
            .sections
            .iter()
            .find(|s| s.sh_type == SHT_SYMTAB)
            .expect("ET_REL has .symtab")
            .index as u32;

        for &(sh_type, entry_size, label) in &[
            (SHT_RELA, ELF64_RELA_SIZE, "SHT_RELA"),
            (SHT_REL, ELF64_REL_SIZE, "SHT_REL"),
        ] {
            let mut rel_aliased = rel_base.clone();
            let payload_off = align_up(rel_aliased.len(), 8).unwrap();
            let payload_entries = 200usize;
            rel_aliased.resize(payload_off + payload_entries * entry_size, 0);
            let new_shoff = align_up(rel_aliased.len(), 8).unwrap();
            rel_aliased.resize(new_shoff, 0);
            rel_aliased.extend_from_slice(&rel_shdrs);
            let alias_count = 10usize;
            for k in 0..alias_count {
                let off = payload_off + k * entry_size;
                let sz = (payload_entries - k) * entry_size;
                write_shdr(
                    &mut rel_aliased,
                    &ShdrOwned {
                        sh_name: 0,
                        sh_type,
                        sh_flags: 0,
                        sh_addr: 0,
                        sh_offset: off as u64,
                        sh_size: sz as u64,
                        sh_link: rel_symtab_idx,
                        sh_info: 0,
                        sh_addralign: 8,
                        sh_entsize: entry_size as u64,
                    },
                    ELF64_SHDR_MIN_SIZE,
                );
            }
            rel_aliased[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
            rel_aliased[60..62].copy_from_slice(&((rel_shnum + alias_count) as u16).to_le_bytes());
            let total_bytes: usize = (0..alias_count)
                .map(|k| (payload_entries - k) * entry_size)
                .sum();
            assert!(
                total_bytes > rel_aliased.len() * 2,
                "ET_REL aliased {label} bytes ({total_bytes}) must exceed 2 * file_len ({})",
                rel_aliased.len() * 2
            );
            assert_eq!(
                extract_elf_symbol_text(&rel_aliased, "sum_ab")
                    .expect_err("ET_REL aliased relocation section exceeding budget must fail closed")
                    .code,
                "E_PCC_ELF_RELOC_BUDGET_EXCEEDED"
            );
        }
    }
}
