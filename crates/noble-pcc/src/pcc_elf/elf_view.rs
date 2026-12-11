//! Pure Deterministic FCIS ELF64 Parser & Zero-Trust Loader-View Extractor (`#![forbid(unsafe_code)]`).
//!
//! Zero filesystem I/O, zero subprocesses, zero ambient environment reads. Delegates ELF64
//! header parsing, `PT_LOAD` geometry/order/W^X/page-disjointness, containment lookup, LE
//! readers, and SysV/GNU hashes directly to Verus + 100% Zero-Z3 Vermilion-verified
//! `noble_pcc_elf_core::elf64_loader`.

use std::collections::BTreeMap;

pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use noble_pcc_elf_core::elf64_loader::{
    elf_gnu_hash as core_elf_gnu_hash, elf_sysv_hash as core_elf_sysv_hash,
    find_containing_pt_load as core_find_containing_pt_load,
    parse_elf64_header as core_parse_elf64_header,
    validate_pt_load_geometry as core_validate_pt_load_geometry, ElfCoreError, PtLoadEntry,
    ELF64_PHENTSIZE, PAGE_SIZE as ELF_PAGE_SIZE,
};
pub(super) use noble_pcc_elf_core::elf64_loader::{
    EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PF_R, PF_W, PF_X, PN_XNUM,
};

use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, PccElfError};

/// Strict DoS bounds enforced fail-closed by both producer and zero-trust consumer.
pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
/// Maximum executable `.text` image size allowed for linked compositional PCC binaries (256 KiB).
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;

pub(super) const ET_REL: u16 = 1;
pub(super) const ELF64_PHDR_MIN_SIZE: usize = ELF64_PHENTSIZE as usize;
pub const ELF64_SHDR_MIN_SIZE: usize = 64;
pub(super) const ELF64_SYM_SIZE: usize = 24;
pub(super) const ELF64_RELA_SIZE: usize = 24;
pub(super) const ELF64_REL_SIZE: usize = 16;
pub(super) const ELF64_DYN_SIZE: usize = 16;
const ELF_PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;

pub(super) const PT_NULL: u32 = 0;
pub(super) const PT_LOAD: u32 = 1;
pub(super) const PT_DYNAMIC: u32 = 2;
pub(super) const PT_INTERP: u32 = 3;
pub(super) const PT_NOTE: u32 = 4;
pub(super) const PT_PHDR: u32 = 6;
pub(super) const PT_TLS: u32 = 7;
pub(super) const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
pub(super) const PT_GNU_STACK: u32 = 0x6474_e551;
pub(super) const PT_GNU_RELRO: u32 = 0x6474_e552;
pub(super) const PT_GNU_PROPERTY: u32 = 0x6474_e553;

pub(super) const SHT_SYMTAB: u32 = 2;
pub(super) const SHT_STRTAB: u32 = 3;
pub(super) const SHT_RELA: u32 = 4;
pub(super) const SHT_DYNAMIC: u32 = 6;
pub const SHT_NOTE: u32 = 7;
const SHT_NOBITS: u32 = 8;
pub(super) const SHT_REL: u32 = 9;
pub(super) const SHT_DYNSYM: u32 = 11;
pub(super) const SHT_INIT_ARRAY: u32 = 14;
pub(super) const SHT_FINI_ARRAY: u32 = 15;
pub(super) const SHT_PREINIT_ARRAY: u32 = 16;
pub(super) const SHT_SYMTAB_SHNDX: u32 = 18;
pub(super) const SHT_RELR: u32 = 19;
pub(super) const SHT_GNU_VERDEF: u32 = 0x6fff_fffd;
pub(super) const SHT_GNU_VERNEED: u32 = 0x6fff_fffe;
pub(super) const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
pub(super) const SHF_ALLOC: u64 = 0x2;
pub(super) const SHF_EXECINSTR: u64 = 0x4;
pub(super) const SHN_UNDEF: u16 = 0;
pub const SHN_LORESERVE: u16 = 0xff00;
pub const SHN_XINDEX: u16 = 0xffff;

pub(super) const STB_GLOBAL: u8 = 1;
pub(super) const STB_WEAK: u8 = 2;
pub(super) const STT_FUNC: u8 = 2;
pub(super) const STT_GNU_IFUNC: u8 = 10;
pub(super) const STV_DEFAULT: u8 = 0;
pub(super) const STV_PROTECTED: u8 = 3;

pub(super) const DT_NULL: i64 = 0;
pub(super) const DT_NEEDED: i64 = 1;
pub(super) const DT_PLTRELSZ: i64 = 2;
pub(super) const DT_PLTGOT: i64 = 3;
pub(super) const DT_HASH: i64 = 4;
pub(super) const DT_STRTAB: i64 = 5;
pub(super) const DT_SYMTAB: i64 = 6;
pub(super) const DT_RELA: i64 = 7;
pub(super) const DT_RELASZ: i64 = 8;
pub(super) const DT_RELAENT: i64 = 9;
pub(super) const DT_STRSZ: i64 = 10;
pub(super) const DT_SYMENT: i64 = 11;
pub(super) const DT_INIT: i64 = 12;
pub(super) const DT_FINI: i64 = 13;
pub(super) const DT_REL: i64 = 17;
pub(super) const DT_RELSZ: i64 = 18;
pub(super) const DT_RELENT: i64 = 19;
pub(super) const DT_PLTREL: i64 = 20;
pub(super) const DT_TEXTREL: i64 = 22;
pub(super) const DT_JMPREL: i64 = 23;
pub(super) const DT_BIND_NOW: i64 = 24;
pub(super) const DT_INIT_ARRAY: i64 = 25;
pub(super) const DT_FINI_ARRAY: i64 = 26;
pub(super) const DT_INIT_ARRAYSZ: i64 = 27;
pub(super) const DT_FINI_ARRAYSZ: i64 = 28;
pub(super) const DT_FLAGS: i64 = 30;
pub(super) const DT_PREINIT_ARRAY: i64 = 32;
pub(super) const DT_PREINIT_ARRAYSZ: i64 = 33;
pub(super) const DT_RELRSZ: i64 = 35;
pub(super) const DT_RELR: i64 = 36;
pub(super) const DT_RELRENT: i64 = 37;
pub(super) const DT_GNU_HASH: i64 = 0x6fff_fef5;
pub(super) const DT_DEPAUDIT: i64 = 0x6fff_fefb;
pub(super) const DT_AUDIT: i64 = 0x6fff_fefc;
pub(super) const DT_VERSYM: i64 = 0x6fff_fff0;
pub(super) const DT_RELACOUNT: i64 = 0x6fff_fff9;
pub(super) const DT_RELCOUNT: i64 = 0x6fff_fffa;
pub(super) const DT_FLAGS_1: i64 = 0x6fff_fffb;
pub(super) const DT_VERDEF: i64 = 0x6fff_fffc;
pub(super) const DT_VERDEFNUM: i64 = 0x6fff_fffd;
pub(super) const DT_VERNEED: i64 = 0x6fff_fffe;
pub(super) const DT_VERNEEDNUM: i64 = 0x6fff_ffff;
pub(super) const DT_AUXILIARY: i64 = 0x7fff_fffd;
pub(super) const DT_FILTER: i64 = 0x7fff_ffff;
pub(super) const DF_TEXTREL: u64 = 0x4;

pub(super) const R_X86_64_NONE: u32 = 0;
pub(super) const R_X86_64_64: u32 = 1;
pub(super) const R_X86_64_PC32: u32 = 2;
pub(super) const R_X86_64_GOT32: u32 = 3;
pub(super) const R_X86_64_PLT32: u32 = 4;
pub(super) const R_X86_64_GLOB_DAT: u32 = 6;
pub(super) const R_X86_64_JUMP_SLOT: u32 = 7;
pub(super) const R_X86_64_RELATIVE: u32 = 8;
pub(super) const R_X86_64_GOTPCREL: u32 = 9;
pub(super) const R_X86_64_32: u32 = 10;
pub(super) const R_X86_64_32S: u32 = 11;
pub(super) const R_X86_64_PC64: u32 = 24;
pub(super) const R_X86_64_IRELATIVE: u32 = 37;
const R_X86_64_GOTPCRELX: u32 = 41;
const R_X86_64_REX_GOTPCRELX: u32 = 42;

fn checked_word_off(base: usize, idx: usize, stride: usize, code: &str, msg: &str) -> Result<usize, PccElfError> {
    idx.checked_mul(stride)
        .and_then(|d| base.checked_add(d))
        .ok_or_else(|| elf_err(code, msg))
}

#[derive(Clone, Copy, Debug)]
struct RawElf64Sym {
    st_name: usize,
    pub(super) st_info: u8,
    pub(super) st_other: u8,
    pub(super) st_shndx_raw: u16,
    pub(super) st_value: u64,
    pub(super) st_size: u64,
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
pub(super) struct ResolvedSymbol {
    pub(super) sym_idx: usize,
    pub(super) sec_idx: usize,
    pub(super) st_shndx_raw: u16,
    pub(super) st_info: u8,
    pub(super) st_other: u8,
    pub(super) st_value: u64,
    pub(super) st_size: u64,
    pub(super) st_bind: u8,
    pub(super) st_type: u8,
    pub(super) st_vis: u8,
}

#[derive(Clone, Debug, Default)]
pub(super) struct DynamicInfo {
    pub(super) dt_hash: Option<u64>,
    pub(super) dt_gnu_hash: Option<u64>,
    pub(super) dt_symtab: Option<u64>,
    pub(super) dt_strtab: Option<u64>,
    pub(super) dt_strsz: Option<u64>,
    pub(super) dt_syment: Option<u64>,
    pub(super) dt_rela: Option<u64>,
    pub(super) dt_relasz: Option<u64>,
    pub(super) dt_relaent: Option<u64>,
    pub(super) dt_relacount: Option<u64>,
    pub(super) dt_rel: Option<u64>,
    pub(super) dt_relsz: Option<u64>,
    pub(super) dt_relent: Option<u64>,
    pub(super) dt_relcount: Option<u64>,
}

pub(super) fn read_i64_le(bytes: &[u8], off: usize) -> Option<i64> {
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
pub(super) struct IndexedStrtab<'a> {
    byte_len: usize,
    /// Validated NUL-terminated UTF-8 suffix slices `(valid_suffix_start_offset, slice)`.
    segments: Vec<(usize, &'a str)>,
    /// Maps each byte offset `i` in `0..byte_len` to its index in `segments`, or `usize::MAX`
    /// if `i` does not start a valid NUL-terminated UTF-8 C-string within `raw`.
    slot_segment: Vec<usize>,
}

impl<'a> IndexedStrtab<'a> {
    pub(super) fn new(raw: &'a [u8]) -> Self {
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
    pub(super) fn get_cstr_opt(&self, off: usize) -> Option<&'a str> {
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
    pub(super) fn get_cstr(&self, st_name: usize, sym_idx: usize, table_label: &str) -> Result<&'a str, PccElfError> {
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
pub(super) struct StrtabPhysicalSpan { file_offset: usize, byte_len: usize }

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
pub(super) struct StrtabIndexCache<'a> {
    by_physical_span: BTreeMap<StrtabPhysicalSpan, IndexedStrtab<'a>>,
    cumulative_indexed_bytes: usize,
    max_indexed_bytes: usize,
    #[cfg(test)]
    build_count: usize,
}

impl<'a> StrtabIndexCache<'a> {
    pub(super) fn new(max_indexed_bytes: usize) -> Self {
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

    pub(super) fn insert_preindexed(&mut self, strtab: &Elf64ShdrFull<'a>, indexed: IndexedStrtab<'a>) -> Result<(), PccElfError> {
        use std::collections::btree_map::Entry;
        let span = StrtabPhysicalSpan::for_section(strtab);
        if let Entry::Vacant(vac) = self.by_physical_span.entry(span) {
            Self::charge_span(&mut self.cumulative_indexed_bytes, self.max_indexed_bytes, indexed.byte_len, span, strtab.name, "seeding")?;
            vac.insert(indexed);
        }
        Ok(())
    }

    pub(super) fn get_or_build_required(&mut self, elf: &Elf64Parsed<'a>, strtab_idx: usize, table_label: &str) -> Result<&IndexedStrtab<'a>, PccElfError> {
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

    pub(super) fn get_or_build_optional(&mut self, elf: &Elf64Parsed<'a>, strtab_idx: usize) -> Option<&IndexedStrtab<'a>> {
        self.get_or_build_required(elf, strtab_idx, "").ok()
    }

    #[cfg(test)]
    pub(super) fn build_count(&self) -> usize { self.build_count }
    #[cfg(test)]
    pub(super) fn cached_strtab_count(&self) -> usize { self.by_physical_span.len() }
    #[cfg(test)]
    pub(super) fn cumulative_indexed_bytes(&self) -> usize { self.cumulative_indexed_bytes }
}

/// Cumulative logical symbol-row scan budget (`max_sym_rows = file_len / ELF64_SYM_SIZE`).
#[derive(Debug)]
pub(super) struct SymtabScanBudget { cumulative_sym_rows: usize, max_sym_rows: usize }

impl SymtabScanBudget {
    pub(super) fn new(file_len: usize) -> Self { Self { cumulative_sym_rows: 0, max_sym_rows: file_len / ELF64_SYM_SIZE } }

    pub(super) fn charge(&mut self, row_count: usize, sh_offset: u64, byte_len: usize, table_label: &str) -> Result<(), PccElfError> {
        let next = self.cumulative_sym_rows.checked_add(row_count).ok_or_else(|| {
            elf_err("E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", format!("cumulative scanned symbol rows overflowed while charging `{table_label}` ({row_count} rows, budget={} rows)", self.max_sym_rows))
        })?;
        ensure_elf!(next <= self.max_sym_rows, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "cumulative scanned symbol rows ({next}) exceeds physical ELF capacity ({} rows) while scanning `{table_label}` [0x{sh_offset:x}, +0x{byte_len:x})", self.max_sym_rows);
        self.cumulative_sym_rows = next;
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn cumulative_sym_rows(&self) -> usize { self.cumulative_sym_rows }
    #[cfg(test)]
    pub(super) fn max_sym_rows(&self) -> usize { self.max_sym_rows }
}

/// Cumulative relocation-byte scan budget (`max_reloc_bytes = file_len.saturating_mul(2)`).
#[derive(Debug)]
pub(super) struct RelocScanBudget { cumulative_reloc_bytes: usize, max_reloc_bytes: usize }

impl RelocScanBudget {
    pub(super) fn new(file_len: usize) -> Self { Self { cumulative_reloc_bytes: 0, max_reloc_bytes: file_len.saturating_mul(2) } }

    pub(super) fn charge(&mut self, entry_count: usize, entry_size: usize, table_label: &str) -> Result<(), PccElfError> {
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
    pub(super) fn cumulative_reloc_bytes(&self) -> usize { self.cumulative_reloc_bytes }
    #[cfg(test)]
    pub(super) fn max_reloc_bytes(&self) -> usize { self.max_reloc_bytes }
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

pub(super) fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<DynamicInfo, PccElfError> {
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

pub(super) enum SymbolTableStrtab<'b, 'a> {
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    CachedSectionStrtab(&'b mut StrtabIndexCache<'a>),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum ResolvedTableStrtab<'b, 'a> {
    StrictMappedDynstr(&'b IndexedStrtab<'a>),
    SectionStrtab(&'b IndexedStrtab<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SymbolAddressMode { LoadedVirtualAddress, RelocatableSectionOffset }

/// Shared glibc 2.42 `check_match` candidate predicate (`elf/dl-lookup.c:68-90`).
pub(super) fn is_glibc_exportable_dynamic_symbol(st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64) -> bool {
    let (st_bind, st_vis) = (st_info >> 4, st_other & 0x03);
    st_shndx_raw != SHN_UNDEF
        && st_value != 0
        && matches!(st_bind, STB_GLOBAL | STB_WEAK)
        && matches!(st_vis, STV_DEFAULT | STV_PROTECTED)
}

pub(super) fn validate_exported_func_symbol(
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

pub(super) fn find_symbol_in_table<'a>(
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
pub(super) struct ValidatedSysvHash<'a> {
    pub(super) vaddr: u64, pub(super) byte_len: u64, pub(super) nbucket: u32, pub(super) nchain: u32, pub(super) chains_base: usize, pub(super) table: &'a [u8],
}

impl<'a> ValidatedSysvHash<'a> {
    pub(super) fn lookup_symbol_index(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str) -> Result<Option<usize>, PccElfError> {
        let bucket_rem = core_elf_sysv_hash(fn_name.as_bytes()).checked_rem(self.nbucket).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH nbucket is zero"))?;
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
pub(super) struct ValidatedGnuHash<'a> {
    pub(super) vaddr: u64, pub(super) byte_len: u64, pub(super) nbuckets: u32, pub(super) symoffset: u32, pub(super) bloom_size: u32, pub(super) bloom_shift: u32,
    pub(super) buckets_rel: usize, pub(super) chains_rel: usize, pub(super) dynsym_count: u64, pub(super) table: &'a [u8],
}

impl<'a> ValidatedGnuHash<'a> {
    pub(super) fn lookup_symbol_index(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str) -> Result<Option<usize>, PccElfError> {
        let h = core_elf_gnu_hash(fn_name.as_bytes());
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
pub(super) struct ValidatedDynsymHashTables<'a> {
    pub(super) sysv: Option<ValidatedSysvHash<'a>>,
    pub(super) gnu: Option<ValidatedGnuHash<'a>>,
}

impl<'a> ValidatedDynsymHashTables<'a> {
    pub(super) fn verify_lookup_agreement(&self, dynsym: &Elf64ShdrFull<'_>, validated_dynstr: &IndexedStrtab<'_>, fn_name: &str, expected_sym_idx: usize) -> Result<(), PccElfError> {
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

pub(super) fn validate_dynsym_hash_tables<'a>(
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

pub(super) fn scan_symbol_table_for_ifunc<'a>(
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
pub(super) struct VaddrInterval { pub(super) start: u64, pub(super) end: u64 }

impl VaddrInterval {
    pub(super) fn new(start: u64, end: u64) -> Option<Self> { (start < end).then_some(Self { start, end }) }
    pub(super) fn from_len(start: u64, len: u64, label: &str) -> Result<Option<Self>, PccElfError> {
        if len == 0 { return Ok(None); }
        let end = start.checked_add(len).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("{label} virtual address range overflow (start=0x{start:x}, len={len})")))?;
        Ok(Some(Self { start, end }))
    }
    pub(super) fn contains(self, inner: Self) -> bool { inner.start >= self.start && inner.end <= self.end }
    pub(super) fn overlaps(self, other: Self) -> bool { self.start < other.end && self.end > other.start }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LoaderMetadataRange { pub(super) label: &'static str, pub(super) span: VaddrInterval }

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
pub(super) struct DynamicRelocDestPolicy {
    pub(super) writable_nonexec_loads: Vec<VaddrInterval>,
    pub(super) protected_metadata: Vec<LoaderMetadataRange>,
}

impl DynamicRelocDestPolicy {
    pub(super) fn new(mut writable_nonexec_loads: Vec<VaddrInterval>, protected_metadata: Vec<LoaderMetadataRange>) -> Self {
        writable_nonexec_loads.sort_unstable_by_key(|iv| (iv.start, iv.end));
        debug_assert!(writable_nonexec_loads.windows(2).all(|w| w[0].end <= w[1].start));
        Self { writable_nonexec_loads, protected_metadata: sort_and_merge_loader_metadata(protected_metadata) }
    }

    pub(super) fn check_write_interval(&self, write_span: VaddrInterval, r_type: u32, reloc_table_label: &str) -> Result<(), PccElfError> {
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
pub(super) struct RelativePrefixCheck { pub(super) count: u64, pub(super) error_code: &'static str, pub(super) tag_name: &'static str }

#[derive(Clone, Copy, Debug)]
pub(super) enum RelocTablePolicy<'a> {
    DynamicSelfContained(&'a DynamicRelocDestPolicy),
    Relocatable,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RelocTableScanCtx<'a> {
    pub(super) symtab: Option<&'a Elf64ShdrFull<'a>>,
    pub(super) fn_overlap: Option<(u64, u64)>,
    pub(super) policy: RelocTablePolicy<'a>,
    pub(super) relative_prefix: Option<RelativePrefixCheck>,
}

pub(super) fn scan_reloc_table(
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

    // Delegate authoritative PT_LOAD geometry/order/overlap checks to Verus + Zero-Z3 Vermilion-verified `noble_pcc_elf_core`.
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

pub(super) fn extract_loader_view_symbol_text(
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

pub(super) fn extract_relocatable_symbol_text(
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
