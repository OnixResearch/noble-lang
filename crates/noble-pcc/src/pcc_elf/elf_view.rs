//! Pure Deterministic FCIS ELF64 Parser & Zero-Trust Loader-View Extractor (`#![forbid(unsafe_code)]`).
//! Delegates ELF64 header, `PT_LOAD` geometry/W^X, containment, LE readers, and SysV/GNU hashes to Verus `noble_pcc_elf_core::elf64_loader`.

use std::collections::{btree_map::Entry, BTreeMap};

pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use noble_pcc_elf_core::elf64_loader::{
    elf_gnu_hash as core_elf_gnu_hash, elf_sysv_hash as core_elf_sysv_hash,
    find_containing_pt_load as core_find_containing_pt_load,
    parse_elf64_header as core_parse_elf64_header,
    validate_pt_load_geometry as core_validate_pt_load_geometry, ElfCoreError, PtLoadEntry,
    ELF64_PHENTSIZE, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PAGE_SIZE as ELF_PAGE_SIZE, PF_R,
    PF_W, PF_X, PN_XNUM, PT_DYNAMIC, PT_INTERP, PT_LOAD, PT_TLS, PT_GNU_STACK, SHT_DYNAMIC,
    SHT_REL, SHT_RELA, SHT_RELR,
};

use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, PccElfError};

pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const ELF64_SHDR_MIN_SIZE: usize = 64;
pub const SHT_NOTE: u32 = 7;
pub const SHN_LORESERVE: u16 = 0xff00;
pub const SHN_XINDEX: u16 = 0xffff;

const ET_REL: u16 = 1;
const ELF64_PHDR_MIN_SIZE: usize = ELF64_PHENTSIZE as usize;
const ELF64_SYM_SIZE: usize = 24;
const ELF64_RELA_SIZE: usize = 24;
const ELF64_REL_SIZE: usize = 16;
const ELF64_DYN_SIZE: usize = 16;
const ELF_PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;

const PT_NULL: u32 = 0;
const SHT_SYMTAB: u32 = 2; const SHT_STRTAB: u32 = 3; const SHT_NOBITS: u32 = 8; const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14; const SHT_FINI_ARRAY: u32 = 15; const SHT_PREINIT_ARRAY: u32 = 16; const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_GNU_VERDEF: u32 = 0x6fff_fffd; const SHT_GNU_VERNEED: u32 = 0x6fff_fffe; const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
const SHF_ALLOC: u64 = 0x2; const SHF_EXECINSTR: u64 = 0x4; const SHN_UNDEF: u16 = 0;
const STB_GLOBAL: u8 = 1; const STB_WEAK: u8 = 2; const STT_FUNC: u8 = 2; const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0; const STV_PROTECTED: u8 = 3;

const DT_NULL: i64 = 0; const DT_NEEDED: i64 = 1; const DT_PLTRELSZ: i64 = 2; const DT_PLTGOT: i64 = 3;
const DT_HASH: i64 = 4; const DT_STRTAB: i64 = 5; const DT_SYMTAB: i64 = 6; const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8; const DT_RELAENT: i64 = 9; const DT_STRSZ: i64 = 10; const DT_SYMENT: i64 = 11;
const DT_INIT: i64 = 12; const DT_FINI: i64 = 13; const DT_REL: i64 = 17; const DT_RELSZ: i64 = 18;
const DT_RELENT: i64 = 19; const DT_PLTREL: i64 = 20; const DT_TEXTREL: i64 = 22; const DT_JMPREL: i64 = 23;
const DT_BIND_NOW: i64 = 24; const DT_INIT_ARRAY: i64 = 25; const DT_FINI_ARRAY: i64 = 26;
const DT_INIT_ARRAYSZ: i64 = 27; const DT_FINI_ARRAYSZ: i64 = 28; const DT_FLAGS: i64 = 30;
const DT_PREINIT_ARRAY: i64 = 32; const DT_PREINIT_ARRAYSZ: i64 = 33; const DT_RELRSZ: i64 = 35;
const DT_RELR: i64 = 36; const DT_RELRENT: i64 = 37; const DT_GNU_HASH: i64 = 0x6fff_fef5;
const DT_DEPAUDIT: i64 = 0x6fff_fefb; const DT_AUDIT: i64 = 0x6fff_fefc; const DT_VERSYM: i64 = 0x6fff_fff0;
const DT_RELACOUNT: i64 = 0x6fff_fff9; const DT_RELCOUNT: i64 = 0x6fff_fffa; const DT_FLAGS_1: i64 = 0x6fff_fffb;
const DT_VERDEF: i64 = 0x6fff_fffc; const DT_VERDEFNUM: i64 = 0x6fff_fffd; const DT_VERNEED: i64 = 0x6fff_fffe;
const DT_VERNEEDNUM: i64 = 0x6fff_ffff; const DT_AUXILIARY: i64 = 0x7fff_fffd; const DT_FILTER: i64 = 0x7fff_ffff;
const DF_TEXTREL: u64 = 0x4;

const R_X86_64_NONE: u32 = 0; const R_X86_64_64: u32 = 1; const R_X86_64_PC32: u32 = 2; const R_X86_64_GOT32: u32 = 3;
const R_X86_64_PLT32: u32 = 4; const R_X86_64_GLOB_DAT: u32 = 6; const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8; const R_X86_64_GOTPCREL: u32 = 9; const R_X86_64_32: u32 = 10;
const R_X86_64_32S: u32 = 11; const R_X86_64_PC64: u32 = 24; const R_X86_64_IRELATIVE: u32 = 37;
const R_X86_64_GOTPCRELX: u32 = 41; const R_X86_64_REX_GOTPCRELX: u32 = 42;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedSymbolText {
    pub fn_name: String, pub section_name: String, pub section_index: usize,
    pub file_offset: u64, pub vaddr: u64, pub bytes: Vec<u8>, pub hex: String, pub blake3: String,
}

#[derive(Clone, Debug)]
pub struct Elf64Phdr {
    pub p_type: u32, pub p_flags: u32, pub p_offset: u64, pub p_vaddr: u64,
    pub p_paddr: u64, pub p_filesz: u64, pub p_memsz: u64, pub p_align: u64,
}

#[derive(Clone, Debug)]
pub struct Elf64ShdrFull<'a> {
    pub index: usize, pub name: &'a str, pub sh_name: u32, pub sh_type: u32, pub sh_flags: u64,
    pub sh_addr: u64, pub sh_offset: u64, pub sh_size: u64, pub sh_link: u32, pub sh_info: u32,
    pub sh_addralign: u64, pub sh_entsize: u64, pub data: &'a [u8],
}

#[derive(Clone, Debug)]
pub struct Elf64Parsed<'a> {
    pub file_len: usize, pub e_type: u16, pub e_machine: u16, pub e_phoff: u64,
    pub phdr_table_bytes: u64, pub e_shentsize: usize, pub e_shstrndx: usize,
    pub phdrs: Vec<Elf64Phdr>, pub sections: Vec<Elf64ShdrFull<'a>>,
    pub symtab_shndx_by_symtab: BTreeMap<usize, usize>,
}

#[derive(Clone, Copy, Debug)]
struct RawSym { st_name: usize, st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64, st_size: u64 }

#[derive(Clone, Debug, PartialEq, Eq)]
struct ResolvedSymbol {
    sym_idx: usize, sec_idx: usize, st_shndx_raw: u16, st_info: u8, st_other: u8,
    st_value: u64, st_size: u64, st_bind: u8, st_type: u8, st_vis: u8,
}

#[derive(Clone, Debug, Default)]
struct DynamicInfo {
    dt_hash: Option<u64>, dt_gnu_hash: Option<u64>, dt_symtab: Option<u64>, dt_strtab: Option<u64>,
    dt_strsz: Option<u64>, dt_syment: Option<u64>, dt_rela: Option<u64>, dt_relasz: Option<u64>,
    dt_relaent: Option<u64>, dt_relacount: Option<u64>, dt_rel: Option<u64>, dt_relsz: Option<u64>,
    dt_relent: Option<u64>, dt_relcount: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VaddrInterval { start: u64, end: u64 }
impl VaddrInterval {
    fn new(start: u64, end: u64) -> Option<Self> { (start < end).then_some(Self { start, end }) }
    fn from_len(start: u64, len: u64, label: &str) -> Result<Option<Self>, PccElfError> {
        if len == 0 { return Ok(None); }
        let end = start.checked_add(len).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("{label} vaddr overflow (start=0x{start:x}, len={len})")))?;
        Ok(Some(Self { start, end }))
    }
    fn contains(self, inner: Self) -> bool { inner.start >= self.start && inner.end <= self.end }
    fn overlaps(self, other: Self) -> bool { self.start < other.end && self.end > other.start }
}

pub fn align_up(n: usize, align: usize) -> Option<usize> {
    debug_assert!(align.is_power_of_two());
    n.checked_add(align.saturating_sub(1)).map(|v| v & !align.saturating_sub(1))
}

fn checked_word_off(base: usize, idx: usize, stride: usize, code: &str, msg: &str) -> Result<usize, PccElfError> {
    idx.checked_mul(stride).and_then(|d| base.checked_add(d)).ok_or_else(|| elf_err(code, msg))
}

fn u64_to_usize(v: u64, code: &str, msg: &str) -> Result<usize, PccElfError> {
    usize::try_from(v).map_err(|_| elf_err(code, msg))
}

fn checked_u64_slice<'a>(bytes: &'a [u8], off: u64, len: u64, code: &str, ctx: &str) -> Result<&'a [u8], PccElfError> {
    let start = u64_to_usize(off, code, &format!("{ctx} offset overflow"))?;
    let sz = u64_to_usize(len, code, &format!("{ctx} size overflow"))?;
    let end = start.checked_add(sz).ok_or_else(|| elf_err(code, format!("{ctx} range overflow")))?;
    bytes.get(start..end).ok_or_else(|| elf_err(code, format!("{ctx} exceeds bounds ({end} > {})", bytes.len())))
}

fn read_u32_word(data: &[u8], base: usize, idx: usize, code: &str, msg: &str) -> Result<u32, PccElfError> {
    let off = checked_word_off(base, idx, 4, code, msg)?;
    read_u32_le(data, off).ok_or_else(|| elf_err(code, msg))
}

fn read_elf64_sym(data: &[u8], base: usize, ctx: &str) -> Result<RawSym, PccElfError> {
    let e = |f: &str| elf_err("E_PCC_SYMTAB_INVALID", format!("truncated Elf64_Sym.{f}{ctx}"));
    Ok(RawSym {
        st_name: read_u32_le(data, base).ok_or_else(|| e("st_name"))? as usize,
        st_info: *data.get(base.saturating_add(4)).ok_or_else(|| e("st_info"))?,
        st_other: *data.get(base.saturating_add(5)).ok_or_else(|| e("st_other"))?,
        st_shndx_raw: read_u16_le(data, base.saturating_add(6)).ok_or_else(|| e("st_shndx"))?,
        st_value: read_u64_le(data, base.saturating_add(8)).ok_or_else(|| e("st_value"))?,
        st_size: read_u64_le(data, base.saturating_add(16)).ok_or_else(|| e("st_size"))?,
    })
}

/// Pre-indexed ELF string table providing strict `O(1)` NUL-terminated UTF-8 C-string lookup.
struct IndexedStrtab<'a> { byte_len: usize, segments: Vec<(usize, &'a str)>, slot_segment: Vec<usize> }

impl<'a> IndexedStrtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let byte_len = raw.len();
        let (mut segments, mut slot_segment, mut seg_start) = (Vec::with_capacity(byte_len.min(64)), vec![usize::MAX; byte_len], 0usize);
        while let Some(rel_nul) = raw[seg_start..].iter().position(|&b| b == 0) {
            let nul_pos = seg_start.saturating_add(rel_nul);
            let mut cursor = seg_start;
            let valid_slice = loop {
                match std::str::from_utf8(&raw[cursor..nul_pos]) {
                    Ok(s) => break s,
                    Err(err) => {
                        let p = cursor.saturating_add(err.valid_up_to());
                        cursor = p.saturating_add(err.error_len().unwrap_or(nul_pos.saturating_sub(p)));
                    }
                }
            };
            let seg_id = segments.len();
            segments.push((cursor, valid_slice));
            for (rel, slot) in slot_segment[cursor..=nul_pos].iter_mut().enumerate() {
                let off = cursor.saturating_add(rel);
                if off == nul_pos || (raw[off] & 0xc0) != 0x80 { *slot = seg_id; }
            }
            seg_start = nul_pos.saturating_add(1);
        }
        Self { byte_len, segments, slot_segment }
    }

    fn get_cstr_opt(&self, off: usize) -> Option<&'a str> {
        let &seg_id = self.slot_segment.get(off)?;
        if seg_id == usize::MAX { return None; }
        let (seg_start, seg_str) = self.segments[seg_id];
        seg_str.get(off.saturating_sub(seg_start)..)
    }

    fn get_cstr(&self, st_name: usize, sym_idx: usize, label: &str) -> Result<&'a str, PccElfError> {
        self.get_cstr_opt(st_name).ok_or_else(|| elf_err(
            "E_PCC_ELF_INVALID_DYNSTR_NAME",
            format!("{label} symbol[{sym_idx}] st_name=0x{st_name:x} invalid/unterminated in DT_STRTAB ({} bytes)", self.byte_len),
        ))
    }
}

struct ScanBudget { used: usize, max: usize, code: &'static str, unit: &'static str }
impl ScanBudget {
    fn new(max: usize, code: &'static str, unit: &'static str) -> Self { Self { used: 0, max, code, unit } }
    fn charge(&mut self, amount: usize, label: &str) -> Result<(), PccElfError> {
        let next = self.used.checked_add(amount)
            .ok_or_else(|| elf_err(self.code, format!("cumulative {} overflow while charging `{label}`", self.unit)))?;
        ensure_elf!(next <= self.max, self.code, "cumulative {} ({next}) exceeds budget ({}) while scanning `{label}`", self.unit, self.max);
        self.used = next;
        Ok(())
    }
    fn charge_mul(&mut self, count: usize, stride: usize, label: &str) -> Result<(), PccElfError> {
        let bytes = count.checked_mul(stride)
            .ok_or_else(|| elf_err(self.code, format!("{} multiply overflow while charging `{label}`", self.unit)))?;
        self.charge(bytes, label)
    }
}

struct StrtabIndexCache<'a> { by_span: BTreeMap<(usize, usize), IndexedStrtab<'a>>, budget: ScanBudget }
impl<'a> StrtabIndexCache<'a> {
    fn new(max_bytes: usize) -> Self {
        Self { by_span: BTreeMap::new(), budget: ScanBudget::new(max_bytes, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED", "indexed SHT_STRTAB bytes") }
    }
    fn span_of(sh: &Elf64ShdrFull<'_>) -> (usize, usize) { if sh.data.is_empty() { (0, 0) } else { (sh.sh_offset as usize, sh.data.len()) } }
    fn insert_preindexed(&mut self, strtab: &Elf64ShdrFull<'a>, indexed: IndexedStrtab<'a>) -> Result<(), PccElfError> {
        if let Entry::Vacant(vac) = self.by_span.entry(Self::span_of(strtab)) {
            self.budget.charge(indexed.byte_len, strtab.name)?;
            vac.insert(indexed);
        }
        Ok(())
    }
    fn get_or_build(&mut self, elf: &Elf64Parsed<'a>, idx: usize, label: &str) -> Result<&IndexedStrtab<'a>, PccElfError> {
        let strtab = elf.sections.get(idx).ok_or_else(|| elf_err("E_PCC_STRTAB_MISSING", format!("{label} sh_link ({idx}) out of bounds")))?;
        ensure_elf!(strtab.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", "{label} linked `{}` has sh_type {} (expected SHT_STRTAB)", strtab.name, strtab.sh_type);
        let span = Self::span_of(strtab);
        Ok(match self.by_span.entry(span) {
            Entry::Occupied(occ) => occ.into_mut(),
            Entry::Vacant(vac) => { self.budget.charge(span.1, strtab.name)?; vac.insert(IndexedStrtab::new(strtab.data)) }
        })
    }
}

pub fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    let not_elf = |msg: &str| elf_err("E_PCC_NOT_ELF64", msg);
    ensure_elf!(bytes.len() >= ELF64_EHDR_SIZE, "E_PCC_NOT_ELF64", "file too small for ELF64 header ({} < {ELF64_EHDR_SIZE})", bytes.len());
    ensure_elf!(bytes[0..4] == ELF_MAGIC && bytes[4] == ELFCLASS64 && bytes[5] == ELFDATA2LSB, "E_PCC_NOT_ELF64", "invalid ELF64 little-endian magic/class/endian");
    let e_version = read_u32_le(bytes, 20).ok_or_else(|| not_elf("truncated e_version"))?;
    ensure_elf!(bytes[6] == EV_CURRENT && e_version == u32::from(EV_CURRENT), "E_PCC_ELF_BAD_VERSION", "unsupported ELF header version (expected EV_CURRENT={EV_CURRENT})");

    let e_type = read_u16_le(bytes, 16).ok_or_else(|| not_elf("truncated e_type"))?;
    let e_machine = read_u16_le(bytes, 18).ok_or_else(|| not_elf("truncated e_machine"))?;
    let phoff_u64 = read_u64_le(bytes, 32).ok_or_else(|| not_elf("truncated e_phoff"))?;
    let shoff_u64 = read_u64_le(bytes, 40).ok_or_else(|| not_elf("truncated e_shoff"))?;
    let phentsize = read_u16_le(bytes, 54).ok_or_else(|| not_elf("truncated e_phentsize"))? as usize;
    let phnum_raw = read_u16_le(bytes, 56).ok_or_else(|| not_elf("truncated e_phnum"))?;
    if matches!(e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(phnum_raw != PN_XNUM, "E_PCC_ELF_PN_XNUM_FORBIDDEN", "extended e_phnum == PN_XNUM forbidden in loader-view mode");
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_elf64_header(bytes).map_err(|err| match err {
                ElfCoreError::BadVersion => elf_err("E_PCC_ELF_BAD_VERSION", "unsupported ELF header version"),
                ElfCoreError::BadMachine => elf_err("E_PCC_UNSUPPORTED_ARCH", format!("unsupported ELF machine {e_machine}")),
                ElfCoreError::ExtendedPhnum => elf_err("E_PCC_ELF_PN_XNUM_FORBIDDEN", "e_phnum == PN_XNUM forbidden"),
                other => elf_err("E_PCC_NOT_ELF64", format!("ELF64 header validation failed: {other:?}")),
            })?;
        }
    }
    let shentsize = read_u16_le(bytes, 58).ok_or_else(|| not_elf("truncated e_shentsize"))? as usize;
    let shnum_raw = read_u16_le(bytes, 60).ok_or_else(|| not_elf("truncated e_shnum"))?;
    let shstrndx_raw = read_u16_le(bytes, 62).ok_or_else(|| not_elf("truncated e_shstrndx"))?;
    ensure_elf!(shoff_u64 != 0 && shentsize >= ELF64_SHDR_MIN_SIZE, "E_PCC_NOT_ELF64", "missing or invalid ELF64 section header table");
    let shoff = u64_to_usize(shoff_u64, "E_PCC_NOT_ELF64", "e_shoff overflow")?;
    let shnum = if shnum_raw == 0 {
        u64_to_usize(read_u64_le(bytes, shoff.saturating_add(32)).ok_or_else(|| not_elf("truncated shdr 0"))?, "E_PCC_NOT_ELF64", "extended shnum overflow")?
    } else { usize::from(shnum_raw) };
    ensure_elf!(shnum != 0, "E_PCC_NOT_ELF64", "ELF64 section header table is empty");
    let shstrndx = if shstrndx_raw == SHN_XINDEX {
        read_u32_le(bytes, shoff.saturating_add(40)).ok_or_else(|| not_elf("truncated shdr 0"))? as usize
    } else { usize::from(shstrndx_raw) };
    let table_end = checked_word_off(shoff, shnum, shentsize, "E_PCC_NOT_ELF64", "section table overflow")?;
    ensure_elf!(table_end <= bytes.len() && shstrndx < shnum, "E_PCC_NOT_ELF64", "section header table or shstrndx out of bounds");

    let phnum = if phnum_raw == PN_XNUM {
        read_u32_le(bytes, shoff.saturating_add(44)).ok_or_else(|| not_elf("truncated shdr 0"))? as usize
    } else { usize::from(phnum_raw) };
    let (phdrs, phdr_table_bytes) = if phnum == 0 { (Vec::new(), 0u64) } else {
        ensure_elf!(phoff_u64 != 0 && phentsize == ELF64_PHDR_MIN_SIZE, "E_PCC_NOT_ELF64", "invalid e_phoff or e_phentsize");
        let phoff = u64_to_usize(phoff_u64, "E_PCC_NOT_ELF64", "e_phoff overflow")?;
        let ph_bytes = phnum.checked_mul(ELF64_PHDR_MIN_SIZE).ok_or_else(|| not_elf("phdr table overflow"))?;
        let ph_end = phoff.checked_add(ph_bytes).ok_or_else(|| not_elf("phdr end overflow"))?;
        ensure_elf!(ph_end <= bytes.len(), "E_PCC_NOT_ELF64", "program header table exceeds file bounds");
        let mut phdrs = Vec::with_capacity(phnum);
        for i in 0..phnum {
            let b = phoff.saturating_add(i.saturating_mul(ELF64_PHDR_MIN_SIZE));
            let ph = Elf64Phdr {
                p_type: read_u32_le(bytes, b).ok_or_else(|| not_elf("truncated phdr"))?,
                p_flags: read_u32_le(bytes, b.saturating_add(4)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_offset: read_u64_le(bytes, b.saturating_add(8)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_vaddr: read_u64_le(bytes, b.saturating_add(16)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_paddr: read_u64_le(bytes, b.saturating_add(24)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_filesz: read_u64_le(bytes, b.saturating_add(32)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_memsz: read_u64_le(bytes, b.saturating_add(40)).ok_or_else(|| not_elf("truncated phdr"))?,
                p_align: read_u64_le(bytes, b.saturating_add(48)).ok_or_else(|| not_elf("truncated phdr"))?,
            };
            if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 {
                let _ = checked_u64_slice(bytes, ph.p_offset, ph.p_filesz, "E_PCC_NOT_ELF64", "program header")?;
            }
            phdrs.push(ph);
        }
        (phdrs, ph_bytes as u64)
    };

    let shstr_hdr = shoff.saturating_add(shstrndx.saturating_mul(shentsize));
    let shstr_off = read_u64_le(bytes, shstr_hdr.saturating_add(24)).ok_or_else(|| not_elf("invalid .shstrtab"))?;
    let shstr_sz = read_u64_le(bytes, shstr_hdr.saturating_add(32)).ok_or_else(|| not_elf("invalid .shstrtab"))?;
    let shstrtab = IndexedStrtab::new(checked_u64_slice(bytes, shstr_off, shstr_sz, "E_PCC_NOT_ELF64", ".shstrtab")?);

    let (mut sections, mut symtab_shndx_by_symtab) = (Vec::with_capacity(shnum), BTreeMap::new());
    for index in 0..shnum {
        let b = shoff.saturating_add(index.saturating_mul(shentsize));
        let sh_name = read_u32_le(bytes, b).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_type = read_u32_le(bytes, b.saturating_add(4)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_flags = read_u64_le(bytes, b.saturating_add(8)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_addr = read_u64_le(bytes, b.saturating_add(16)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_offset = read_u64_le(bytes, b.saturating_add(24)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_size = read_u64_le(bytes, b.saturating_add(32)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_link = read_u32_le(bytes, b.saturating_add(40)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_info = read_u32_le(bytes, b.saturating_add(44)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_addralign = read_u64_le(bytes, b.saturating_add(48)).ok_or_else(|| not_elf("truncated shdr"))?;
        let sh_entsize = read_u64_le(bytes, b.saturating_add(56)).ok_or_else(|| not_elf("truncated shdr"))?;
        let name = shstrtab.get_cstr_opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 { &bytes[0..0] }
            else { checked_u64_slice(bytes, sh_offset, sh_size, "E_PCC_NOT_ELF64", name)? };
        if sh_type == SHT_SYMTAB_SHNDX && symtab_shndx_by_symtab.insert(sh_link as usize, index).is_some() {
            bail_elf!("E_PCC_SYMTAB_INVALID", "duplicate SHT_SYMTAB_SHNDX linked to section {sh_link}");
        }
        sections.push(Elf64ShdrFull { index, name, sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize, data });
    }
    Ok(Elf64Parsed { file_len: bytes.len(), e_type, e_machine, e_phoff: phoff_u64, phdr_table_bytes, e_shentsize: shentsize, e_shstrndx: shstrndx, phdrs, sections, symtab_shndx_by_symtab })
}

fn set_unique_dyn(slot: &mut Option<u64>, val: u64, code: &str, name: &str) -> Result<(), PccElfError> {
    ensure_elf!(slot.replace(val).is_none(), code, "duplicate {name} dynamic tag (val=0x{val:x})");
    Ok(())
}

fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<DynamicInfo, PccElfError> {
    ensure_elf!(dyn_bytes.len() >= ELF64_DYN_SIZE && dyn_bytes.len().is_multiple_of(ELF64_DYN_SIZE), "E_PCC_LOADER_VIEW_MISMATCH", "invalid PT_DYNAMIC size {}", dyn_bytes.len());
    let (mut info, count, mut saw_null) = (DynamicInfo::default(), dyn_bytes.len() / ELF64_DYN_SIZE, false);
    let dup = "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG";
    for i in 0..count {
        let base = i.saturating_mul(ELF64_DYN_SIZE);
        let d_tag = read_u64_le(dyn_bytes, base).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated d_tag"))? as i64;
        let d_val = read_u64_le(dyn_bytes, base.saturating_add(8)).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated d_val"))?;
        if d_tag == DT_NULL { saw_null = true; break; }
        match d_tag {
            DT_NEEDED => bail_elf!("E_PCC_DT_NEEDED_FORBIDDEN", "forbidden DT_NEEDED (0x{d_val:x})"),
            DT_FILTER | DT_AUXILIARY | DT_AUDIT | DT_DEPAUDIT => bail_elf!("E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP", "forbidden dynamic dep/audit tag 0x{d_tag:x}"),
            DT_TEXTREL => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "forbidden DT_TEXTREL"),
            DT_FLAGS if (d_val & DF_TEXTREL) != 0 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "forbidden DF_TEXTREL in DT_FLAGS"),
            DT_FLAGS | DT_FLAGS_1 => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "unsupported flag tag 0x{d_tag:x}"),
            DT_INIT | DT_INIT_ARRAY | DT_INIT_ARRAYSZ | DT_PREINIT_ARRAY | DT_PREINIT_ARRAYSZ => bail_elf!("E_PCC_UNVERIFIED_INIT_ARRAY", "forbidden initializer tag {d_tag}"),
            DT_FINI | DT_FINI_ARRAY | DT_FINI_ARRAYSZ => bail_elf!("E_PCC_UNVERIFIED_FINI_ARRAY", "forbidden finalizer tag {d_tag}"),
            DT_RELR | DT_RELRSZ | DT_RELRENT => bail_elf!("E_PCC_RELR_FORBIDDEN", "forbidden RELR tag {d_tag}"),
            DT_PLTGOT | DT_JMPREL | DT_PLTRELSZ | DT_PLTREL | DT_BIND_NOW => bail_elf!("E_PCC_ELF_FORBIDDEN_PLT_GOT", "forbidden PLT/GOT tag {d_tag}"),
            DT_VERSYM | DT_VERDEF | DT_VERDEFNUM | DT_VERNEED | DT_VERNEEDNUM => bail_elf!("E_PCC_ELF_UNSUPPORTED_VERSION_META", "forbidden GNU version tag 0x{d_tag:x}"),
            DT_HASH => set_unique_dyn(&mut info.dt_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH")?,
            DT_GNU_HASH => set_unique_dyn(&mut info.dt_gnu_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH")?,
            DT_SYMTAB => set_unique_dyn(&mut info.dt_symtab, d_val, dup, "DT_SYMTAB")?,
            DT_STRTAB => set_unique_dyn(&mut info.dt_strtab, d_val, dup, "DT_STRTAB")?,
            DT_STRSZ => set_unique_dyn(&mut info.dt_strsz, d_val, dup, "DT_STRSZ")?,
            DT_SYMENT => { ensure_elf!(d_val == ELF64_SYM_SIZE as u64, "E_PCC_ELF_BAD_SYM_STRIDE", "bad DT_SYMENT={d_val}"); set_unique_dyn(&mut info.dt_syment, d_val, dup, "DT_SYMENT")?; }
            DT_RELA => set_unique_dyn(&mut info.dt_rela, d_val, dup, "DT_RELA")?,
            DT_RELASZ => set_unique_dyn(&mut info.dt_relasz, d_val, dup, "DT_RELASZ")?,
            DT_RELAENT => { ensure_elf!(d_val == ELF64_RELA_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad DT_RELAENT={d_val}"); set_unique_dyn(&mut info.dt_relaent, d_val, dup, "DT_RELAENT")?; }
            DT_REL => set_unique_dyn(&mut info.dt_rel, d_val, dup, "DT_REL")?,
            DT_RELSZ => set_unique_dyn(&mut info.dt_relsz, d_val, dup, "DT_RELSZ")?,
            DT_RELENT => { ensure_elf!(d_val == ELF64_REL_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad DT_RELENT={d_val}"); set_unique_dyn(&mut info.dt_relent, d_val, dup, "DT_RELENT")?; }
            DT_RELACOUNT => set_unique_dyn(&mut info.dt_relacount, d_val, "E_PCC_ELF_BAD_RELACOUNT", "DT_RELACOUNT")?,
            DT_RELCOUNT => set_unique_dyn(&mut info.dt_relcount, d_val, "E_PCC_ELF_BAD_RELCOUNT", "DT_RELCOUNT")?,
            other => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "unsupported dynamic tag 0x{other:x}"),
        }
    }
    ensure_elf!(saw_null, "E_PCC_ELF_DYNAMIC_UNTERMINATED", "PT_DYNAMIC missing DT_NULL terminator");
    if info.dt_symtab.is_some() {
        ensure_elf!(info.dt_syment.is_some(), "E_PCC_ELF_MISSING_DT_SYMENT", "DT_SYMTAB missing DT_SYMENT");
        ensure_elf!(info.dt_hash.is_some() || info.dt_gnu_hash.is_some(), "E_PCC_ELF_MISSING_DYNSYM_HASH", "DT_SYMTAB missing DT_HASH/DT_GNU_HASH");
        ensure_elf!(info.dt_strtab.is_some(), "E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB missing DT_STRTAB");
        ensure_elf!(info.dt_strsz.is_some_and(|sz| sz > 0), "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "DT_SYMTAB missing positive DT_STRSZ");
    }
    for (addr, sz, ent, count, abi_sz, base, cnt_err) in [
        (info.dt_rela, info.dt_relasz, info.dt_relaent, info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "E_PCC_ELF_BAD_RELACOUNT"),
        (info.dt_rel, info.dt_relsz, info.dt_relent, info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "E_PCC_ELF_BAD_RELCOUNT"),
    ] {
        if let Some(cnt) = count {
            let (Some(_), Some(relsz)) = (addr, sz) else { bail_elf!(cnt_err, "{base}COUNT={cnt} missing {base}/{base}SZ"); };
            let prefix = cnt.checked_mul(abi_sz as u64).ok_or_else(|| elf_err(cnt_err, "{base}COUNT overflow"))?;
            ensure_elf!(prefix <= relsz, cnt_err, "{base}COUNT ({prefix}B) exceeds {base}SZ ({relsz}B)");
        }
        if addr.is_some() || sz.is_some() || ent.is_some() || count.is_some() {
            let (Some(_), Some(_), Some(e)) = (addr, sz, ent) else { bail_elf!("E_PCC_ELF_INCOMPLETE_RELOC_GROUP", "incomplete {base} tag group"); };
            ensure_elf!(e == abi_sz as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad {base}ENT={e}");
        }
    }
    Ok(info)
}

fn validate_symtab_stride(symtab: &Elf64ShdrFull<'_>, label: &str) -> Result<usize, PccElfError> {
    let ent = u64_to_usize(symtab.sh_entsize, "E_PCC_ELF_BAD_SYM_STRIDE", label)?;
    ensure_elf!(ent == ELF64_SYM_SIZE && symtab.data.len().is_multiple_of(ELF64_SYM_SIZE), "E_PCC_ELF_BAD_SYM_STRIDE", "bad {label} stride/size");
    Ok(ELF64_SYM_SIZE)
}

fn is_glibc_exportable_dynamic_symbol(st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64) -> bool {
    st_shndx_raw != SHN_UNDEF && st_value != 0 && matches!(st_info >> 4, STB_GLOBAL | STB_WEAK) && matches!(st_other & 0x03, STV_DEFAULT | STV_PROTECTED)
}

fn validate_exported_func_symbol(sym: &ResolvedSymbol, fn_name: &str, label: &str, loaded: bool) -> Result<(), PccElfError> {
    if loaded && !is_glibc_exportable_dynamic_symbol(sym.st_info, sym.st_other, sym.st_shndx_raw, sym.st_value) {
        if sym.st_value == 0 && sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT && sym.st_shndx_raw != SHN_UNDEF {
            bail_elf!("E_PCC_ELF_SYMBOL_ZERO_VADDR", "symbol `{fn_name}` in {label} has st_value == 0");
        }
        bail_elf!("E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC", "symbol `{fn_name}` in {label} fails glibc exportable predicate");
    }
    ensure_elf!(sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT, "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC", "symbol `{fn_name}` in {label} is not STB_GLOBAL/STT_FUNC/STV_DEFAULT");
    Ok(())
}

enum TableStrtab<'b, 'a> { StrictDynstr(&'b IndexedStrtab<'a>), CachedSection(&'b mut StrtabIndexCache<'a>) }

fn find_symbol_in_table<'a>(
    elf: &Elf64Parsed<'a>, symtab: &Elf64ShdrFull<'a>, fn_name: &str, label: &str,
    strtab_mode: TableStrtab<'_, 'a>, sym_budget: &mut ScanBudget,
) -> Result<Option<ResolvedSymbol>, PccElfError> {
    let ent = validate_symtab_stride(symtab, label)?;
    let count = symtab.data.len() / ent;
    sym_budget.charge(count, label)?;
    let (strict, strtab) = match strtab_mode {
        TableStrtab::StrictDynstr(d) => (true, d),
        TableStrtab::CachedSection(cache) => (false, cache.get_or_build(elf, symtab.sh_link as usize, label)?),
    };
    let shndx_tbl = elf.symtab_shndx_by_symtab.get(&symtab.index).and_then(|&i| elf.sections.get(i));
    let (mut hits, mut matched) = (0usize, None);
    for sym_idx in 0..count {
        let raw = read_elf64_sym(symtab.data, sym_idx.saturating_mul(ent), "")?;
        let (st_bind, st_type, st_vis) = (raw.st_info >> 4, raw.st_info & 0x0f, raw.st_other & 0x03);
        let sym_name = if strict { Some(strtab.get_cstr(raw.st_name, sym_idx, label)?) } else { strtab.get_cstr_opt(raw.st_name) };
        if st_type == STT_GNU_IFUNC {
            let code = if sym_name == Some(fn_name) { "E_PCC_IFUNC_FORBIDDEN" } else { "E_PCC_ELF_IFUNC_FORBIDDEN" };
            bail_elf!(code, "symbol[{sym_idx}] in {label} uses forbidden STT_GNU_IFUNC");
        }
        if sym_name != Some(fn_name) { continue; }
        hits = hits.saturating_add(1);
        ensure_elf!(hits <= 1, "E_PCC_DUPLICATE_SYMBOL", "duplicate symbol `{fn_name}` in {label}");
        ensure_elf!(st_bind != STB_WEAK, "E_PCC_WEAK_SYMBOL_FORBIDDEN", "weak symbol `{fn_name}` forbidden in {label}");
        if raw.st_shndx_raw == SHN_UNDEF { continue; }
        let sec_idx = if raw.st_shndx_raw == SHN_XINDEX {
            shndx_tbl.and_then(|t| sym_idx.checked_mul(4).and_then(|o| read_u32_le(t.data, o)))
                .ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", format!("`{fn_name}` SHN_XINDEX missing SHT_SYMTAB_SHNDX")))? as usize
        } else if raw.st_shndx_raw >= SHN_LORESERVE {
            bail_elf!("E_PCC_SYMBOL_INVALID_SECTION", "symbol `{fn_name}` in reserved section 0x{:04x}", raw.st_shndx_raw);
        } else { usize::from(raw.st_shndx_raw) };
        matched = Some(ResolvedSymbol { sym_idx, sec_idx, st_shndx_raw: raw.st_shndx_raw, st_info: raw.st_info, st_other: raw.st_other, st_value: raw.st_value, st_size: raw.st_size, st_bind, st_type, st_vis });
    }
    Ok(matched)
}

fn collect_pt_load_entries(phdrs: &[Elf64Phdr]) -> Vec<PtLoadEntry> {
    phdrs.iter().filter(|p| p.p_type == PT_LOAD)
        .map(|p| PtLoadEntry { p_flags: p.p_flags, p_offset: p.p_offset, p_vaddr: p.p_vaddr, p_paddr: p.p_paddr, p_filesz: p.p_filesz, p_memsz: p.p_memsz })
        .collect()
}

fn readable_mapped_slice<'a>(
    elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, size: u64, label: &str, unmapped_code: &str,
) -> Result<&'a [u8], PccElfError> {
    let slice_from = |seg: &PtLoadEntry| -> Option<&'a [u8]> {
        let end_vaddr = vaddr.checked_add(size)?;
        let seg_file_end = seg.p_vaddr.checked_add(seg.p_filesz)?;
        if vaddr < seg.p_vaddr || end_vaddr > seg_file_end { return None; }
        let off = usize::try_from(seg.p_offset.checked_add(vaddr.saturating_sub(seg.p_vaddr))?).ok()?;
        let end = off.checked_add(usize::try_from(size).ok()?)?;
        elf_bytes.get(off..end)
    };
    if size > 0 && core_validate_pt_load_geometry(pt_loads, elf_bytes.len() as u64).is_ok() {
        return match core_find_containing_pt_load(pt_loads, vaddr, size, PF_R, 0) {
            Ok(i) => slice_from(&pt_loads[i]).ok_or_else(|| elf_err(unmapped_code, format!("{label} [0x{vaddr:x}, +0x{size:x}) exceeds PT_LOAD file extent"))),
            Err(ElfCoreError::SegmentFlagsMismatch) => match core_find_containing_pt_load(pt_loads, vaddr, size, 0, 0) {
                Ok(i) if slice_from(&pt_loads[i]).is_some() => bail_elf!("E_PCC_ELF_METADATA_NOT_READABLE", "{label} in non-readable PT_LOAD (missing PF_R)"),
                Ok(_) | Err(_) => Err(elf_err(unmapped_code, format!("{label} [0x{vaddr:x}, +0x{size:x}) not mapped by PT_LOAD"))),
            },
            Err(_) => Err(elf_err(unmapped_code, format!("{label} [0x{vaddr:x}, +0x{size:x}) not mapped by PT_LOAD"))),
        };
    }
    for seg in pt_loads {
        if let Some(s) = slice_from(seg) {
            ensure_elf!((seg.p_flags & PF_R) != 0, "E_PCC_ELF_METADATA_NOT_READABLE", "{label} in non-readable PT_LOAD (missing PF_R)");
            return Ok(s);
        }
    }
    Err(elf_err(unmapped_code, format!("{label} [0x{vaddr:x}, +0x{size:x}) not mapped by PT_LOAD")))
}

fn check_hash_sym_match(dynsym: &Elf64ShdrFull<'_>, dynstr: &IndexedStrtab<'_>, cur: usize, fn_name: &str, kind: &str) -> Result<bool, PccElfError> {
    let base = cur.checked_mul(ELF64_SYM_SIZE).ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", format!("{kind} offset overflow")))?;
    let raw = read_elf64_sym(dynsym.data, base, &format!(" during {kind} lookup"))?;
    let sym_name = dynstr.get_cstr(raw.st_name, cur, ".dynsym")?;
    Ok(is_glibc_exportable_dynamic_symbol(raw.st_info, raw.st_other, raw.st_shndx_raw, raw.st_value) && sym_name == fn_name)
}

#[derive(Clone, Copy)]
struct ValidatedSysvHash<'a> { vaddr: u64, byte_len: u64, nbucket: u32, nchain: u32, chains_base: usize, table: &'a [u8] }

#[derive(Clone, Copy)]
struct ValidatedGnuHash<'a> {
    vaddr: u64, byte_len: u64, nbuckets: u32, symoffset: u32, bloom_size: u32,
    bloom_shift: u32, buckets_rel: usize, chains_rel: usize, dynsym_count: u64, table: &'a [u8],
}

fn validate_dt_hash<'a>(elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, dt_symtab: u64, dynsym_count: u64) -> Result<ValidatedSysvHash<'a>, PccElfError> {
    let bad = "E_PCC_ELF_BAD_DYNSYM_HASH";
    let hdr = readable_mapped_slice(elf_bytes, pt_loads, vaddr, 8, "DT_HASH", bad)?;
    let (nbucket, nchain) = (read_u32_le(hdr, 0).ok_or_else(|| elf_err(bad, "truncated nbucket"))?, read_u32_le(hdr, 4).ok_or_else(|| elf_err(bad, "truncated nchain"))?);
    ensure_elf!(nbucket != 0, bad, "DT_HASH nbucket == 0");
    let table_bytes = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|w| w.checked_mul(4)).and_then(|b| b.checked_add(8))
        .ok_or_else(|| elf_err(bad, "DT_HASH size overflow"))?;
    let table = readable_mapped_slice(elf_bytes, pt_loads, vaddr, table_bytes, "DT_HASH", bad)?;
    let (nb_u, nc_u) = (nbucket as usize, nchain as usize);
    let chains_base = checked_word_off(8, nb_u, 4, bad, "DT_HASH chains base overflow")?;
    for b in 0..nb_u {
        let idx = read_u32_word(table, 8, b, bad, "bad DT_HASH bucket")?;
        ensure_elf!((nchain == 0 && idx == 0) || (nchain > 0 && idx < nchain), bad, "DT_HASH bucket[{b}] OOB");
    }
    for c in 0..nc_u {
        ensure_elf!(read_u32_word(table, chains_base, c, bad, "bad DT_HASH chain")? < nchain, bad, "DT_HASH chain[{c}] OOB");
    }
    let mut visited = vec![false; nc_u];
    for b in 0..nb_u {
        let (mut cur, mut steps) = (read_u32_word(table, 8, b, bad, "bad DT_HASH bucket")? as usize, 0usize);
        while cur != 0 {
            ensure_elf!(!visited[cur] && steps < nc_u, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH cycle at sym {cur}");
            visited[cur] = true; steps = steps.saturating_add(1);
            cur = read_u32_word(table, chains_base, cur, bad, "bad DT_HASH chain")? as usize;
        }
    }
    ensure_elf!(u64::from(nchain) == dynsym_count, "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_HASH nchain != .dynsym count");
    let sym_bytes = u64::from(nchain).checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| elf_err("E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH", "DT_SYMTAB overflow"))?;
    let _ = readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, sym_bytes, "DT_SYMTAB", "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH")?;
    Ok(ValidatedSysvHash { vaddr, byte_len: table_bytes, nbucket, nchain, chains_base, table })
}

fn validate_dt_gnu_hash<'a>(elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, dt_symtab: u64, dynsym_count: u64) -> Result<ValidatedGnuHash<'a>, PccElfError> {
    let (bad, ext) = ("E_PCC_ELF_BAD_DYNSYM_HASH", "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH");
    let hdr = readable_mapped_slice(elf_bytes, pt_loads, vaddr, 16, "DT_GNU_HASH", bad)?;
    let (nbuckets, symoffset, bloom_size, bloom_shift) = (
        read_u32_le(hdr, 0).ok_or_else(|| elf_err(bad, "truncated nbuckets"))?,
        read_u32_le(hdr, 4).ok_or_else(|| elf_err(bad, "truncated symoffset"))?,
        read_u32_le(hdr, 8).ok_or_else(|| elf_err(bad, "truncated bloom_size"))?,
        read_u32_le(hdr, 12).ok_or_else(|| elf_err(bad, "truncated bloom_shift"))?,
    );
    ensure_elf!(bloom_size != 0 && bloom_size.is_power_of_two() && bloom_shift < 32 && nbuckets != 0, bad, "invalid DT_GNU_HASH header");
    let buckets_rel_u64 = u64::from(bloom_size).checked_mul(8).and_then(|b| b.checked_add(16)).ok_or_else(|| elf_err(bad, "buckets overflow"))?;
    let chains_rel_u64 = u64::from(nbuckets).checked_mul(4).and_then(|b| buckets_rel_u64.checked_add(b)).ok_or_else(|| elf_err(bad, "chains overflow"))?;
    let prefix = readable_mapped_slice(elf_bytes, pt_loads, vaddr, chains_rel_u64, "DT_GNU_HASH", bad)?;
    ensure_elf!(u64::from(symoffset) <= dynsym_count, ext, "DT_GNU_HASH symoffset > .dynsym count");
    let hashed = dynsym_count.saturating_sub(u64::from(symoffset));
    let full_bytes = hashed.checked_mul(4).and_then(|c| chains_rel_u64.checked_add(c)).ok_or_else(|| elf_err(bad, "DT_GNU_HASH size overflow"))?;
    let table = readable_mapped_slice(elf_bytes, pt_loads, vaddr, full_bytes, "DT_GNU_HASH", ext)?;
    let sym_bytes = dynsym_count.checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| elf_err(ext, "DT_SYMTAB overflow"))?;
    let _ = readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, sym_bytes, "DT_SYMTAB", ext)?;

    let (buckets_rel, chains_rel) = (u64_to_usize(buckets_rel_u64, bad, "buckets_rel")?, u64_to_usize(chains_rel_u64, bad, "chains_rel")?);
    let mut visited = vec![false; u64_to_usize(hashed, bad, "hashed count")?];
    for b in 0..(nbuckets as usize) {
        let sym_idx = read_u32_word(prefix, buckets_rel, b, bad, "bad DT_GNU_HASH bucket")?;
        if sym_idx == 0 { continue; }
        ensure_elf!(sym_idx >= symoffset, bad, "DT_GNU_HASH bucket[{b}] < symoffset");
        ensure_elf!(u64::from(sym_idx) < dynsym_count, ext, "DT_GNU_HASH bucket[{b}] >= dynsym_count");
        let mut chain_idx = u64::from(sym_idx).saturating_sub(u64::from(symoffset));
        loop {
            let cur_sym = u64::from(symoffset).checked_add(chain_idx).ok_or_else(|| elf_err(ext, "chain overflow"))?;
            ensure_elf!(cur_sym < dynsym_count, ext, "DT_GNU_HASH chain missing stop bit");
            let ci = u64_to_usize(chain_idx, ext, "chain idx")?;
            ensure_elf!(!visited[ci], bad, "DT_GNU_HASH overlapping chain at sym {cur_sym}");
            visited[ci] = true;
            if (read_u32_word(table, chains_rel, ci, ext, "truncated DT_GNU_HASH chain")? & 1) != 0 { break; }
            chain_idx = chain_idx.checked_add(1).ok_or_else(|| elf_err(ext, "chain overflow"))?;
        }
    }
    Ok(ValidatedGnuHash { vaddr, byte_len: full_bytes, nbuckets, symoffset, bloom_size, bloom_shift, buckets_rel, chains_rel, dynsym_count, table })
}

fn verify_hash_lookup_agreement(
    sysv: Option<ValidatedSysvHash<'_>>, gnu: Option<ValidatedGnuHash<'_>>,
    dynsym: &Elf64ShdrFull<'_>, dynstr: &IndexedStrtab<'_>, fn_name: &str, expected: usize,
) -> Result<(), PccElfError> {
    if let Some(s) = sysv {
        let bucket = (core_elf_sysv_hash(fn_name.as_bytes()) % s.nbucket) as usize;
        let (mut cur, mut steps, mut found) = (read_u32_word(s.table, 8, bucket, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH bucket")? as usize, 0usize, None);
        while cur != 0 {
            ensure_elf!(steps < s.nchain as usize && cur < s.nchain as usize, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH cycle");
            steps = steps.saturating_add(1);
            if check_hash_sym_match(dynsym, dynstr, cur, fn_name, "DT_HASH")? { found = Some(cur); break; }
            cur = read_u32_word(s.table, s.chains_base, cur, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain")? as usize;
        }
        ensure_elf!(found == Some(expected), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_HASH resolved `{fn_name}` to {found:?} != {expected}");
    }
    if let Some(g) = gnu {
        let h = core_elf_gnu_hash(fn_name.as_bytes());
        let bloom_idx = ((h / 64) as usize) & (g.bloom_size as usize).saturating_sub(1);
        let bloom_off = checked_word_off(16, bloom_idx, 8, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "bloom off")?;
        let bloom_word = read_u64_le(g.table, bloom_off).ok_or_else(|| elf_err("E_PCC_ELF_BAD_DYNSYM_HASH", "truncated bloom"))?;
        let bloom_mask = (1u64 << (h % 64)) | (1u64 << ((h >> g.bloom_shift) % 64));
        let mut found = None;
        if (bloom_word & bloom_mask) == bloom_mask {
            let bucket = (h % g.nbuckets) as usize;
            let mut sym_idx = read_u32_word(g.table, g.buckets_rel, bucket, "E_PCC_ELF_BAD_DYNSYM_HASH", "gnu bucket")?;
            if sym_idx != 0 && sym_idx >= g.symoffset {
                while u64::from(sym_idx) < g.dynsym_count {
                    let ci = sym_idx.saturating_sub(g.symoffset) as usize;
                    let cv = read_u32_word(g.table, g.chains_rel, ci, "E_PCC_ELF_BAD_DYNSYM_HASH", "gnu chain")?;
                    if (cv & !1u32) == (h & !1u32) && check_hash_sym_match(dynsym, dynstr, sym_idx as usize, fn_name, "DT_GNU_HASH")? {
                        found = Some(sym_idx as usize); break;
                    }
                    if (cv & 1u32) != 0 { break; }
                    let Some(next) = sym_idx.checked_add(1) else { break; };
                    sym_idx = next;
                }
            }
        }
        ensure_elf!(found == Some(expected), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH resolved `{fn_name}` to {found:?} != {expected}");
    }
    Ok(())
}

fn reloc_write_width(r_type: u32, r_offset: u64, label: &str) -> Result<u64, PccElfError> {
    ensure_elf!(r_type != R_X86_64_IRELATIVE, "E_PCC_ELF_RESOLVER_RELOCATION", "forbidden R_X86_64_IRELATIVE in `{label}` at 0x{r_offset:x}");
    match r_type {
        R_X86_64_NONE => Ok(0),
        R_X86_64_64 | R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT | R_X86_64_RELATIVE | R_X86_64_PC64 => Ok(8),
        R_X86_64_PC32 | R_X86_64_GOT32 | R_X86_64_PLT32 | R_X86_64_GOTPCREL | R_X86_64_32 | R_X86_64_32S | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => Ok(4),
        _ => bail_elf!("E_PCC_ELF_UNSUPPORTED_RELOCATION", "unsupported relocation type {r_type} in `{label}`"),
    }
}

fn scan_symbol_table_for_ifunc<'a>(elf: &Elf64Parsed<'a>, symtab: &Elf64ShdrFull<'a>, cache: &mut StrtabIndexCache<'a>, budget: &mut ScanBudget) -> Result<(), PccElfError> {
    let ent = validate_symtab_stride(symtab, symtab.name)?;
    let count = symtab.data.len() / ent;
    budget.charge(count, symtab.name)?;
    for i in 0..count {
        let raw = read_elf64_sym(symtab.data, i.saturating_mul(ent), "")?;
        if (raw.st_info & 0x0f) == STT_GNU_IFUNC {
            let name = cache.get_or_build(elf, symtab.sh_link as usize, "").ok().and_then(|s| s.get_cstr_opt(raw.st_name)).unwrap_or("<unnamed>");
            bail_elf!("E_PCC_ELF_IFUNC_FORBIDDEN", "symbol[{i}] (`{name}`) in `{}` uses forbidden STT_GNU_IFUNC", symtab.name);
        }
    }
    Ok(())
}

struct DynamicRelocDestPolicy { writable_nonexec: Vec<VaddrInterval>, protected_meta: Vec<(&'static str, VaddrInterval)> }
impl DynamicRelocDestPolicy {
    fn new(mut writable_nonexec: Vec<VaddrInterval>, mut meta: Vec<(&'static str, VaddrInterval)>) -> Self {
        writable_nonexec.sort_unstable_by_key(|iv| (iv.start, iv.end));
        meta.sort_unstable_by_key(|r| (r.1.start, r.1.end));
        let mut protected_meta: Vec<(&'static str, VaddrInterval)> = Vec::with_capacity(meta.len());
        for r in meta {
            if let Some(last) = protected_meta.last_mut().filter(|l| r.1.start <= l.1.end) {
                last.1.end = last.1.end.max(r.1.end);
            } else { protected_meta.push(r); }
        }
        Self { writable_nonexec, protected_meta }
    }
    fn check_write(&self, span: VaddrInterval, r_type: u32, label: &str) -> Result<(), PccElfError> {
        let li = self.writable_nonexec.partition_point(|s| s.start <= span.start);
        ensure_elf!(li > 0 && self.writable_nonexec[li.saturating_sub(1)].contains(span), "E_PCC_ELF_RELOC_NONWRITABLE_DEST", "reloc in `{label}` (r_type={r_type}) targets non-writable/exec segment");
        let mi = self.protected_meta.partition_point(|m| m.1.end <= span.start);
        if let Some((mlabel, mspan)) = self.protected_meta.get(mi) {
            ensure_elf!(!mspan.overlaps(span), "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA", "reloc in `{label}` overlaps protected `{mlabel}`");
        }
        Ok(())
    }
}

fn scan_reloc_table(
    table: &[u8], entsize: usize, expected_ent: usize, symtab: Option<&Elf64ShdrFull<'_>>,
    fn_overlap: Option<(u64, u64)>, dest_policy: Option<&DynamicRelocDestPolicy>,
    rel_prefix: Option<(u64, &'static str, &'static str)>, budget: &mut ScanBudget, label: &str,
) -> Result<(), PccElfError> {
    ensure_elf!(entsize == expected_ent && table.len().is_multiple_of(expected_ent), "E_PCC_ELF_BAD_RELOC_STRIDE", "bad reloc stride for `{label}`");
    let count = table.len() / expected_ent;
    let prefix = match rel_prefix {
        Some((cnt, code, tag)) if cnt > 0 => {
            let p = u64_to_usize(cnt, code, tag)?;
            ensure_elf!(p <= count, code, "{tag} ({p}) exceeds `{label}` count ({count})");
            Some((p, code, tag))
        }
        Some(_) | None => None,
    };
    budget.charge_mul(count, expected_ent, label)?;
    for i in 0..count {
        let base = i.saturating_mul(expected_ent);
        let r_offset = read_u64_le(table, base).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated r_offset"))?;
        let r_info = read_u64_le(table, base.saturating_add(8)).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "truncated r_info"))?;
        let (r_type, r_sym) = (r_info as u32, (r_info >> 32) as u32);
        if let Some((plen, code, tag)) = prefix {
            ensure_elf!(i >= plen || r_type == R_X86_64_RELATIVE, code, "{tag} prefix entry {i} is not R_X86_64_RELATIVE");
        }
        let width = reloc_write_width(r_type, r_offset, label)?;
        if dest_policy.is_none() && !matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE) {
            let st = symtab.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", format!("reloc in `{label}` missing symtab")))?;
            let st_ent = validate_symtab_stride(st, st.name)?;
            let sym_idx = r_sym as usize;
            ensure_elf!(sym_idx < st.data.len() / st_ent, "E_PCC_ELF_BAD_RELOC_SYMBOL", "reloc r_sym={r_sym} OOB");
            let st_info = *st.data.get(sym_idx.saturating_mul(st_ent).saturating_add(4)).ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", "truncated sym"))?;
            ensure_elf!((st_info & 0x0f) != STT_GNU_IFUNC, "E_PCC_ELF_RESOLVER_RELOCATION", "reloc references forbidden STT_GNU_IFUNC");
        }
        let r_end = r_offset.checked_add(width).ok_or_else(|| elf_err("E_PCC_ELF_RELOC_OVERFLOW", format!("reloc overflow in `{label}`")))?;
        if let Some((fs, fe)) = fn_overlap {
            ensure_elf!(!(width > 0 && r_offset < fe && r_end > fs), "E_PCC_RELOC_IN_FUNC", "reloc in `{label}` overlaps certified function");
        }
        if let Some(policy) = dest_policy {
            ensure_elf!(matches!(r_type, R_X86_64_NONE | R_X86_64_RELATIVE) && r_sym == 0, "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN", "forbidden dynamic reloc in `{label}`");
            if let Some(span) = VaddrInterval::new(r_offset, r_end) { policy.check_write(span, r_type, label)?; }
        }
    }
    Ok(())
}

fn scan_section_reloc(
    elf: &Elf64Parsed<'_>, rsec: &Elf64ShdrFull<'_>, fn_overlap: Option<(u64, u64)>,
    dest_policy: Option<&DynamicRelocDestPolicy>, budget: &mut ScanBudget,
) -> Result<(), PccElfError> {
    let expected = match rsec.sh_type { SHT_RELA => ELF64_RELA_SIZE, SHT_REL => ELF64_REL_SIZE, _ => return Ok(()) };
    let ent = u64_to_usize(rsec.sh_entsize, "E_PCC_ELF_BAD_RELOC_STRIDE", rsec.name)?;
    let symtab = elf.sections.get(rsec.sh_link as usize).filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB));
    scan_reloc_table(rsec.data, ent, expected, symtab, fn_overlap, dest_policy, None, budget, rsec.name)
}

pub fn extract_elf_symbol_text(elf_bytes: &[u8], fn_name: &str) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_with_max_bytes(elf_bytes, fn_name, MAX_PCC_TEXT_BYTES)
}

pub fn extract_elf_symbol_text_with_max_bytes(elf_bytes: &[u8], fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(elf_bytes, fn_name, max_text_bytes, false)
}

pub fn extract_elf_dynamic_symbol_text_loader_view_only(elf_bytes: &[u8], fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_symbol_text_impl(elf_bytes, fn_name, max_text_bytes, true)
}

fn build_extracted(fn_name: &str, sec: &Elf64ShdrFull<'_>, file_offset: u64, vaddr: u64, raw: &[u8]) -> ExtractedSymbolText {
    let bytes = raw.to_vec();
    let (hex, blake3) = (bytes_to_hex(&bytes), hash_pcc_text_bytes(&bytes));
    ExtractedSymbolText { fn_name: fn_name.to_string(), section_name: sec.name.to_string(), section_index: sec.index, file_offset, vaddr, bytes, hex, blake3 }
}

fn validate_text_sec_and_size(sec: &Elf64ShdrFull<'_>, fn_name: &str, st_size: u64, max_text_bytes: usize) -> Result<(), PccElfError> {
    ensure_elf!(st_size != 0, "E_PCC_SYMBOL_EMPTY", "symbol `{fn_name}` has st_size == 0");
    ensure_elf!(st_size <= max_text_bytes as u64, "E_PCC_TEXT_TOO_LARGE", "symbol `{fn_name}` size {st_size} > {max_text_bytes}");
    ensure_elf!(sec.sh_type != SHT_NOBITS && (sec.sh_flags & SHF_EXECINSTR) != 0 && (sec.name == ".text" || sec.name.starts_with(".text.")), "E_PCC_SYMBOL_NOT_TEXT", "symbol `{fn_name}` not in executable .text");
    Ok(())
}

fn extract_elf_symbol_text_impl(elf_bytes: &[u8], fn_name: &str, max_text_bytes: usize, loader_view_only: bool) -> Result<ExtractedSymbolText, PccElfError> {
    ensure_elf!(!fn_name.trim().is_empty(), "E_PCC_INVALID_FN", "symbol name must be non-empty");
    let elf = parse_elf64_full(elf_bytes)?;
    ensure_elf!(elf.e_machine == EM_X86_64, "E_PCC_UNSUPPORTED_ARCH", "unsupported ELF machine {}", elf.e_machine);
    ensure_elf!(matches!(elf.e_type, ET_REL | ET_EXEC | ET_DYN), "E_PCC_UNSUPPORTED_ELF_TYPE", "unsupported e_type {}", elf.e_type);
    ensure_elf!(!(loader_view_only && elf.e_type == ET_REL), "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW", "ET_REL forbidden in loader-view mode");

    let (mut load_ranges, mut exec_loads, mut gnu_stacks, mut has_pt_dyn) = (Vec::with_capacity(elf.phdrs.len()), 0usize, 0usize, false);
    for (idx, ph) in elf.phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                ensure_elf!((ph.p_flags & (PF_W | PF_X)) != (PF_W | PF_X), "E_PCC_WX_SEGMENT", "PT_LOAD {idx} is W+X");
                ensure_elf!(ph.p_filesz <= ph.p_memsz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD {idx} filesz > memsz");
                ensure_elf!(ph.p_memsz != 0, "E_PCC_ELF_EMPTY_PT_LOAD", "PT_LOAD {idx} empty memsz");
                let seg_end = ph.p_vaddr.checked_add(ph.p_memsz).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD vaddr+memsz overflow"))?;
                ensure_elf!((ph.p_offset & ELF_PAGE_MASK) == (ph.p_vaddr & ELF_PAGE_MASK), "E_PCC_ELF_PAGE_CONGRUENCE", "PT_LOAD {idx} page congruence violation");
                if ph.p_align > 1 {
                    ensure_elf!(ph.p_align.is_power_of_two() && ph.p_offset % ph.p_align == ph.p_vaddr % ph.p_align, "E_PCC_ELF_PAGE_CONGRUENCE", "PT_LOAD {idx} p_align congruence violation");
                }
                let page_end = seg_end.checked_add(ELF_PAGE_MASK).map(|v| v & !ELF_PAGE_MASK).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD page_end overflow"))?;
                load_ranges.push((ph.p_vaddr, seg_end, ph.p_vaddr & !ELF_PAGE_MASK, page_end));
                if (ph.p_flags & PF_X) != 0 { exec_loads = exec_loads.saturating_add(1); }
            }
            PT_NULL => {}
            PT_DYNAMIC => { has_pt_dyn = true; }
            PT_GNU_STACK if (ph.p_flags & PF_X) == 0 => { gnu_stacks = gnu_stacks.saturating_add(1); }
            PT_GNU_STACK => bail_elf!("E_PCC_EXEC_STACK_FORBIDDEN", "executable PT_GNU_STACK forbidden"),
            PT_TLS => bail_elf!("E_PCC_TLS_FORBIDDEN", "PT_TLS forbidden"),
            PT_INTERP => bail_elf!("E_PCC_ELF_INTERP_FORBIDDEN", "PT_INTERP forbidden"),
            other => bail_elf!("E_PCC_ELF_UNSUPPORTED_PHDR", "unsupported program header p_type=0x{other:x}"),
        }
    }
    if elf.e_type == ET_DYN || has_pt_dyn { ensure_elf!(gnu_stacks != 0, "E_PCC_MISSING_NONEXEC_STACK", "missing non-executable PT_GNU_STACK"); }
    ensure_elf!(gnu_stacks <= 1, "E_PCC_DUPLICATE_GNU_STACK", "multiple PT_GNU_STACK headers");

    let pt_loads = collect_pt_load_entries(&elf.phdrs);
    if let Err(core_err) = core_validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64) {
        return Err(match core_err {
            ElfCoreError::SegmentWxViolation => elf_err("E_PCC_WX_SEGMENT", "PT_LOAD W+X violation"),
            ElfCoreError::SegmentFileOutOfBounds => elf_err("E_PCC_NOT_ELF64", "PT_LOAD exceeds file bounds"),
            ElfCoreError::SegmentUnsortedOrPageOverlap => {
                for w in load_ranges.windows(2) { ensure_elf!(w[1].0 >= w[0].0, "E_PCC_ELF_PT_LOAD_UNORDERED", "PT_LOAD segments unordered"); }
                for w in load_ranges.windows(2) { ensure_elf!(w[0].1 <= w[1].0, "E_PCC_OVERLAPPING_PT_LOAD", "PT_LOAD segments overlap"); }
                for w in load_ranges.windows(2) { ensure_elf!(w[0].3 <= w[1].2, "E_PCC_ELF_PAGE_OVERLAP", "PT_LOAD segments overlap at 4 KiB page granularity"); }
                elf_err("E_PCC_OVERLAPPING_PT_LOAD", "PT_LOAD unsorted or overlapping")
            }
            other => elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD geometry failed: {other:?}")),
        });
    }
    ensure_elf!(exec_loads <= 1, "E_PCC_MULTIPLE_EXEC_SEGMENTS", "multiple executable PT_LOAD segments");
    if matches!(elf.e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(exec_loads == 1, "E_PCC_LOADER_VIEW_MISMATCH", "ET_DYN/ET_EXEC requires exactly one executable PT_LOAD");
        return extract_loader_view_symbol_text(elf_bytes, &elf, &pt_loads, fn_name, max_text_bytes);
    }
    extract_relocatable_symbol_text(&elf, fn_name, max_text_bytes)
}

fn extract_loader_view_symbol_text(
    elf_bytes: &[u8], elf: &Elf64Parsed<'_>, pt_loads: &[PtLoadEntry], fn_name: &str, max_text_bytes: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    let lvm = |m: &str| elf_err("E_PCC_LOADER_VIEW_MISMATCH", m);
    ensure_elf!(!elf.phdrs.is_empty(), "E_PCC_LOADER_VIEW_MISMATCH", "missing program headers");
    for sec in &elf.sections {
        if sec.sh_size > 0 {
            ensure_elf!(!(matches!(sec.name, ".init_array" | ".preinit_array" | ".init") || matches!(sec.sh_type, SHT_INIT_ARRAY | SHT_PREINIT_ARRAY)), "E_PCC_UNVERIFIED_INIT_ARRAY", "forbidden init section `{}`", sec.name);
            ensure_elf!(!(matches!(sec.name, ".fini_array" | ".fini") || sec.sh_type == SHT_FINI_ARRAY), "E_PCC_UNVERIFIED_FINI_ARRAY", "forbidden fini section `{}`", sec.name);
        }
        ensure_elf!(sec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "forbidden SHT_RELR `{}`", sec.name);
        ensure_elf!(!matches!(sec.sh_type, SHT_GNU_VERSYM | SHT_GNU_VERDEF | SHT_GNU_VERNEED), "E_PCC_ELF_UNSUPPORTED_VERSION_META", "forbidden GNU version section `{}`", sec.name);
    }

    let mut dyn_ph_opt = None;
    for ph in elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC) {
        ensure_elf!(dyn_ph_opt.replace(ph).is_none(), "E_PCC_ELF_MULTIPLE_PT_DYNAMIC", "multiple PT_DYNAMIC headers");
    }
    let dyn_ph = dyn_ph_opt.ok_or_else(|| lvm("missing required PT_DYNAMIC"))?;
    ensure_elf!(dyn_ph.p_memsz == dyn_ph.p_filesz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC p_memsz != p_filesz");
    let dyn_slice = checked_u64_slice(elf_bytes, dyn_ph.p_offset, dyn_ph.p_filesz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC")?;
    let mapped_dyn = readable_mapped_slice(elf_bytes, pt_loads, dyn_ph.p_vaddr, dyn_ph.p_filesz, "PT_DYNAMIC", "E_PCC_LOADER_VIEW_MISMATCH")?;
    ensure_elf!(mapped_dyn == dyn_slice, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD mapped bytes disagree with PT_DYNAMIC");
    let dyn_info = scan_dynamic_entries(dyn_slice)?;
    for sec in elf.sections.iter().filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty()) { let _ = scan_dynamic_entries(sec.data)?; }

    let dynsym = elf.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", "missing .dynsym"))?;
    let dt_symtab = dyn_info.dt_symtab.ok_or_else(|| lvm("missing DT_SYMTAB"))?;
    let dt_strtab = dyn_info.dt_strtab.ok_or_else(|| lvm("missing DT_STRTAB"))?;
    let dt_strsz = dyn_info.dt_strsz.filter(|&s| s > 0).ok_or_else(|| elf_err("E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "missing positive DT_STRSZ"))?;
    ensure_elf!(dynsym.sh_addr == dt_symtab, "E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB != .dynsym sh_addr");
    let dynstr = elf.sections.get(dynsym.sh_link as usize).ok_or_else(|| lvm(".dynsym sh_link OOB"))?;
    ensure_elf!(dynstr.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", ".dynsym linked section not SHT_STRTAB");
    ensure_elf!(dynstr.sh_addr == dt_strtab, "E_PCC_LOADER_VIEW_MISMATCH", "DT_STRTAB != .dynstr sh_addr");
    ensure_elf!(dynstr.sh_size == dt_strsz, "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "DT_STRSZ != .dynstr sh_size");
    for sec in elf.sections.iter().filter(|s| s.name == ".dynstr") {
        ensure_elf!(sec.sh_addr == dt_strtab && sec.sh_size == dt_strsz, "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", ".dynstr disagrees with DT_STRTAB/DT_STRSZ");
    }

    let dynsym_count = (dynsym.data.len() / validate_symtab_stride(dynsym, ".dynsym")?) as u64;
    ensure_elf!(readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, dynsym.sh_size, "DT_SYMTAB", "E_PCC_LOADER_VIEW_MISMATCH")? == dynsym.data, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD DT_SYMTAB != .dynsym");
    let mapped_dynstr = readable_mapped_slice(elf_bytes, pt_loads, dt_strtab, dt_strsz, "DT_STRTAB", "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH")?;
    ensure_elf!(mapped_dynstr == dynstr.data, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD DT_STRTAB != .dynstr");

    ensure_elf!(dyn_info.dt_hash.is_some() || dyn_info.dt_gnu_hash.is_some(), "E_PCC_ELF_MISSING_DYNSYM_HASH", "missing DT_HASH/DT_GNU_HASH");
    let sysv_hash = dyn_info.dt_hash.map(|v| validate_dt_hash(elf_bytes, pt_loads, v, dt_symtab, dynsym_count)).transpose()?;
    let gnu_hash = dyn_info.dt_gnu_hash.map(|v| validate_dt_gnu_hash(elf_bytes, pt_loads, v, dt_symtab, dynsym_count)).transpose()?;
    let validated_dynstr = IndexedStrtab::new(mapped_dynstr);
    let mut sym_budget = ScanBudget::new(elf.file_len / ELF64_SYM_SIZE, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "scanned symbol rows");

    let dyn_sym = find_symbol_in_table(elf, dynsym, fn_name, ".dynsym", TableStrtab::StrictDynstr(&validated_dynstr), &mut sym_budget)?
        .ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", format!("symbol `{fn_name}` not in .dynsym")))?;
    validate_exported_func_symbol(&dyn_sym, fn_name, ".dynsym", true)?;
    verify_hash_lookup_agreement(sysv_hash, gnu_hash, dynsym, &validated_dynstr, fn_name, dyn_sym.sym_idx)?;
    let sec = elf.sections.get(dyn_sym.sec_idx).ok_or_else(|| lvm("symbol section OOB"))?;
    validate_text_sec_and_size(sec, fn_name, dyn_sym.st_size, max_text_bytes)?;

    let fn_start = dyn_sym.st_value;
    let fn_end = fn_start.checked_add(dyn_sym.st_size).ok_or_else(|| lvm("symbol vaddr+size overflow"))?;
    let exec_seg = match core_find_containing_pt_load(pt_loads, fn_start, dyn_sym.st_size, PF_X, PF_W) {
        Ok(i) => {
            let s = pt_loads[i];
            let seg_end = s.p_vaddr.checked_add(s.p_filesz).ok_or_else(|| lvm("PT_LOAD vaddr+filesz overflow"))?;
            ensure_elf!(fn_start >= s.p_vaddr && fn_end <= seg_end, "E_PCC_LOADER_VIEW_MISMATCH", "symbol exceeds executable PT_LOAD filesz");
            s
        }
        Err(ElfCoreError::VaddrRangeOverflow) => return Err(lvm("symbol vaddr overflow")),
        Err(ElfCoreError::SegmentFlagsMismatch) => bail_elf!("E_PCC_LOADER_VIEW_MISMATCH", "symbol in non-executable/W+X PT_LOAD"),
        Err(_) => bail_elf!("E_PCC_LOADER_VIEW_MISMATCH", "symbol not mapped by executable PT_LOAD"),
    };
    let loader_file_off = exec_seg.p_offset.checked_add(fn_start.saturating_sub(exec_seg.p_vaddr)).ok_or_else(|| lvm("file offset overflow"))?;
    let loader_bytes = checked_u64_slice(elf_bytes, loader_file_off, dyn_sym.st_size, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD symbol")?;

    let mut strtab_cache = StrtabIndexCache::new(elf.file_len);
    strtab_cache.insert_preindexed(dynstr, validated_dynstr)?;
    for sym_sec in &elf.sections {
        match sym_sec.sh_type {
            SHT_SYMTAB => if let Some(s) = find_symbol_in_table(elf, sym_sec, fn_name, sym_sec.name, TableStrtab::CachedSection(&mut strtab_cache), &mut sym_budget)? {
                validate_exported_func_symbol(&s, fn_name, sym_sec.name, true)?;
                ensure_elf!(s.st_value == dyn_sym.st_value && s.st_size == dyn_sym.st_size && s.sec_idx == dyn_sym.sec_idx, "E_PCC_LOADER_VIEW_MISMATCH", ".symtab disagrees with .dynsym");
            },
            SHT_DYNSYM if sym_sec.index != dynsym.index => scan_symbol_table_for_ifunc(elf, sym_sec, &mut strtab_cache, &mut sym_budget)?,
            _ => {}
        }
    }

    let sec_rel = fn_start.checked_sub(sec.sh_addr).ok_or_else(|| lvm("symbol vaddr < .text sh_addr"))?;
    let sec_file_off = sec.sh_offset.checked_add(sec_rel).ok_or_else(|| lvm("section file offset overflow"))?;
    let sec_bytes = checked_u64_slice(sec.data, sec_rel, dyn_sym.st_size, "E_PCC_LOADER_VIEW_MISMATCH", sec.name)?;
    ensure_elf!(sec_file_off == loader_file_off && sec_bytes == loader_bytes, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD disagrees with .text");
    for o in elf.sections.iter().filter(|o| o.index != sec.index && o.sh_type != SHT_NOBITS && o.sh_size > 0 && (o.sh_flags & SHF_EXECINSTR) != 0) {
        ensure_elf!(!(fn_start < o.sh_addr.saturating_add(o.sh_size) && fn_end > o.sh_addr), "E_PCC_LOADER_VIEW_MISMATCH", "overlapping exec section `{}`", o.name);
    }

    let pt_dyn_span = VaddrInterval::from_len(dyn_ph.p_vaddr, dyn_ph.p_memsz, "PT_DYNAMIC")?.ok_or_else(|| lvm("empty PT_DYNAMIC"))?;
    let containing = pt_loads.iter().find(|p| p.p_vaddr.checked_add(p.p_memsz).and_then(|e| VaddrInterval::new(p.p_vaddr, e)).is_some_and(|s| s.contains(pt_dyn_span)))
        .ok_or_else(|| lvm("PT_DYNAMIC not contained in PT_LOAD"))?;
    ensure_elf!((dyn_ph.p_flags & PF_X) == 0 && (containing.p_flags & PF_X) == 0 && (dyn_ph.p_flags & PF_R) != 0 && (containing.p_flags & PF_R) != 0 && (dyn_ph.p_flags & PF_W) == (containing.p_flags & PF_W), "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH", "PT_DYNAMIC perms disagree with containing PT_LOAD");

    let mut writable_nonexec = Vec::with_capacity(pt_loads.len());
    for p in pt_loads.iter().filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0) {
        if let Some(s) = VaddrInterval::from_len(p.p_vaddr, p.p_memsz, "PT_LOAD")? { writable_nonexec.push(s); }
    }
    let mut meta: Vec<(&'static str, VaddrInterval)> = Vec::with_capacity(elf.sections.len().saturating_add(16));
    let mut push_meta = |lbl: &'static str, addr: u64, len: u64| -> Result<(), PccElfError> {
        if let Some(span) = VaddrInterval::from_len(addr, len, lbl)? { meta.push((lbl, span)); }
        Ok(())
    };
    if let (Some(a), Some(s)) = (dyn_info.dt_rela, dyn_info.dt_relasz) { push_meta("DT_RELA", a, s)?; }
    if let (Some(a), Some(s)) = (dyn_info.dt_rel, dyn_info.dt_relsz) { push_meta("DT_REL", a, s)?; }
    push_meta("DT_SYMTAB", dt_symtab, dynsym_count.checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| lvm("DT_SYMTAB overflow"))?)?;
    push_meta("DT_STRTAB", dt_strtab, dt_strsz)?;
    if let Some(s) = sysv_hash { push_meta("DT_HASH", s.vaddr, s.byte_len)?; }
    if let Some(g) = gnu_hash { push_meta("DT_GNU_HASH", g.vaddr, g.byte_len)?; }
    for r in elf.sections.iter().filter(|r| matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & SHF_ALLOC) != 0 && r.sh_size > 0) {
        push_meta(if r.sh_type == SHT_RELA { "SHT_RELA" } else { "SHT_REL" }, r.sh_addr, r.sh_size)?;
    }
    for (fstart, fend, lbl, check_read) in [
        (0u64, ELF64_EHDR_SIZE as u64, "Elf64_Ehdr", false),
        (elf.e_phoff, elf.e_phoff.checked_add(elf.phdr_table_bytes).ok_or_else(|| lvm("phdr end overflow"))?, "Elf64_Phdr", true),
    ] {
        if fstart < fend {
            for p in pt_loads {
                let seg_fend = p.p_offset.checked_add(p.p_filesz).ok_or_else(|| lvm("PT_LOAD filesz overflow"))?;
                let (mapoff, mapstart) = (p.p_offset & !ELF_PAGE_MASK, p.p_vaddr & !ELF_PAGE_MASK);
                if check_read && mapoff <= fstart && fend <= seg_fend {
                    ensure_elf!((p.p_flags & PF_R) != 0, "E_PCC_ELF_METADATA_NOT_READABLE", "Elf64_Phdr mapped in non-readable PT_LOAD");
                }
                let (os, oe) = (fstart.max(mapoff), fend.min(seg_fend));
                if os < oe {
                    let vs = mapstart.checked_add(os.saturating_sub(mapoff)).ok_or_else(|| lvm("mapped vaddr overflow"))?;
                    let ve = mapstart.checked_add(oe.saturating_sub(mapoff)).ok_or_else(|| lvm("mapped vaddr overflow"))?;
                    if let Some(sp) = VaddrInterval::new(vs, ve) { meta.push((lbl, sp)); }
                }
            }
        }
    }
    if let Some(fn_span) = VaddrInterval::new(fn_start, fn_end) {
        ensure_elf!(!pt_dyn_span.overlaps(fn_span), "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA", "PT_DYNAMIC overlaps certified function");
    }
    for (mlbl, mspan) in &meta {
        ensure_elf!(!pt_dyn_span.overlaps(*mspan), "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA", "PT_DYNAMIC overlaps `{mlbl}`");
    }
    meta.push(("PT_DYNAMIC", pt_dyn_span));

    let dest_policy = DynamicRelocDestPolicy::new(writable_nonexec, meta);
    let mut reloc_budget = ScanBudget::new(elf.file_len.saturating_mul(2), "E_PCC_ELF_RELOC_BUDGET_EXCEEDED", "scanned relocation bytes");
    let fn_overlap = Some((fn_start, fn_end));
    for (addr, sz, ent_opt, cnt_opt, abi_sz, lbl, cnt_tag, cnt_err) in [
        (dyn_info.dt_rela, dyn_info.dt_relasz, dyn_info.dt_relaent, dyn_info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "DT_RELACOUNT", "E_PCC_ELF_BAD_RELACOUNT"),
        (dyn_info.dt_rel, dyn_info.dt_relsz, dyn_info.dt_relent, dyn_info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "DT_RELCOUNT", "E_PCC_ELF_BAD_RELCOUNT"),
    ] {
        if let (Some(a), Some(s)) = (addr, sz) {
            if s > 0 {
                let ent = u64_to_usize(ent_opt.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", lbl))?, "E_PCC_ELF_BAD_RELOC_STRIDE", lbl)?;
                let slice = readable_mapped_slice(elf_bytes, pt_loads, a, s, lbl, "E_PCC_LOADER_VIEW_MISMATCH")?;
                scan_reloc_table(slice, ent, abi_sz, Some(dynsym), fn_overlap, Some(&dest_policy), cnt_opt.map(|c| (c, cnt_err, cnt_tag)), &mut reloc_budget, lbl)?;
            }
        }
    }
    for rsec in &elf.sections { scan_section_reloc(elf, rsec, fn_overlap, Some(&dest_policy), &mut reloc_budget)?; }
    Ok(build_extracted(fn_name, sec, loader_file_off, dyn_sym.st_value, loader_bytes))
}

fn extract_relocatable_symbol_text(elf: &Elf64Parsed<'_>, fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    let symtab = elf.sections.iter().find(|s| s.sh_type == SHT_SYMTAB).ok_or_else(|| elf_err("E_PCC_SYMTAB_MISSING", "ET_REL missing .symtab"))?;
    let (mut cache, mut sym_budget) = (StrtabIndexCache::new(elf.file_len), ScanBudget::new(elf.file_len / ELF64_SYM_SIZE, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "scanned symbol rows"));
    let sym = find_symbol_in_table(elf, symtab, fn_name, ".symtab", TableStrtab::CachedSection(&mut cache), &mut sym_budget)?
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_MISSING", format!("symbol `{fn_name}` not in .symtab")))?;
    validate_exported_func_symbol(&sym, fn_name, ".symtab", false)?;
    for s in elf.sections.iter().filter(|s| matches!(s.sh_type, SHT_SYMTAB | SHT_DYNSYM) && s.index != symtab.index) {
        scan_symbol_table_for_ifunc(elf, s, &mut cache, &mut sym_budget)?;
    }
    let sec = elf.sections.get(sym.sec_idx).ok_or_else(|| elf_err("E_PCC_SYMBOL_INVALID_SECTION", "symbol section OOB"))?;
    validate_text_sec_and_size(sec, fn_name, sym.st_size, max_text_bytes)?;
    let slice = checked_u64_slice(sec.data, sym.st_value, sym.st_size, "E_PCC_SYMBOL_OOB", fn_name)?;
    let (fn_start, fn_end) = (sym.st_value, sym.st_value.saturating_add(sym.st_size));
    let mut reloc_budget = ScanBudget::new(elf.file_len.saturating_mul(2), "E_PCC_ELF_RELOC_BUDGET_EXCEEDED", "scanned relocation bytes");
    for rsec in &elf.sections {
        ensure_elf!(rsec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "forbidden SHT_RELR `{}`", rsec.name);
        scan_section_reloc(elf, rsec, (rsec.sh_info as usize == sym.sec_idx).then_some((fn_start, fn_end)), None, &mut reloc_budget)?;
    }
    let file_off = sec.sh_offset.checked_add(sym.st_value).ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", "symbol file_offset overflow"))?;
    Ok(build_extracted(fn_name, sec, file_off, sym.st_value, slice))
}
