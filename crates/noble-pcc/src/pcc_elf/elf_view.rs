//! Pure Deterministic FCIS ELF64 Parser & Zero-Trust Loader-View Extractor (`#![forbid(unsafe_code)]`).
//! Delegates ELF64 header, `PT_LOAD` geometry/W^X, containment, LE readers, and SysV/GNU hashes to Verus `noble_pcc_elf_core::elf64_loader`.

use std::collections::{btree_map::Entry, BTreeMap};
pub use noble_pcc_elf_core::elf64_loader::{read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC};
use noble_pcc_elf_core::elf64_loader::{
    elf_gnu_hash as core_elf_gnu_hash, elf_sysv_hash as core_elf_sysv_hash, find_containing_pt_load as core_find_containing_pt_load,
    parse_elf64_header as core_parse_elf64_header, validate_pt_load_geometry as core_validate_pt_load_geometry,
    ElfCoreError, PtLoadEntry, ELF64_PHENTSIZE, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PAGE_SIZE as ELF_PAGE_SIZE,
    PF_R, PF_W, PF_X, PN_XNUM, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS, SHT_DYNAMIC, SHT_REL, SHT_RELA, SHT_RELR,
};
use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, PccElfError};

pub const MAX_PCC_NOTE_BYTES: usize = 65_536; pub const MAX_PCC_TEXT_BYTES: usize = 4_096; pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const ELF64_SHDR_MIN_SIZE: usize = 64; pub const SHT_NOTE: u32 = 7; pub const SHN_LORESERVE: u16 = 0xff00; pub const SHN_XINDEX: u16 = 0xffff;
const ET_REL: u16 = 1; const ELF64_PHDR_MIN_SIZE: usize = ELF64_PHENTSIZE as usize; const ELF64_SYM_SIZE: usize = 24;
const ELF64_RELA_SIZE: usize = 24; const ELF64_REL_SIZE: usize = 16; const ELF64_DYN_SIZE: usize = 16; const ELF_PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;
const PT_NULL: u32 = 0; const SHT_SYMTAB: u32 = 2; const SHT_STRTAB: u32 = 3; const SHT_NOBITS: u32 = 8; const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14; const SHT_FINI_ARRAY: u32 = 15; const SHT_PREINIT_ARRAY: u32 = 16; const SHT_SYMTAB_SHNDX: u32 = 18;
const SHT_GNU_VERDEF: u32 = 0x6fff_fffd; const SHT_GNU_VERNEED: u32 = 0x6fff_fffe; const SHT_GNU_VERSYM: u32 = 0x6fff_ffff;
const SHF_ALLOC: u64 = 0x2; const SHF_EXECINSTR: u64 = 0x4; const SHN_UNDEF: u16 = 0;
const STB_GLOBAL: u8 = 1; const STB_WEAK: u8 = 2; const STT_FUNC: u8 = 2; const STT_GNU_IFUNC: u8 = 10; const STV_DEFAULT: u8 = 0; const STV_PROTECTED: u8 = 3;
const DF_TEXTREL: u64 = 0x4;

macro_rules! rd {
    (u16, $b:expr, $o:expr, $c:expr, $m:expr) => { read_u16_le($b, $o).ok_or_else(|| elf_err($c, $m))? };
    (u32, $b:expr, $o:expr, $c:expr, $m:expr) => { read_u32_le($b, $o).ok_or_else(|| elf_err($c, $m))? };
    (u64, $b:expr, $o:expr, $c:expr, $m:expr) => { read_u64_le($b, $o).ok_or_else(|| elf_err($c, $m))? };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedSymbolText { pub fn_name: String, pub section_name: String, pub section_index: usize, pub file_offset: u64, pub vaddr: u64, pub bytes: Vec<u8>, pub hex: String, pub blake3: String }
#[derive(Clone, Debug)]
pub struct Elf64Phdr { pub p_type: u32, pub p_flags: u32, pub p_offset: u64, pub p_vaddr: u64, pub p_paddr: u64, pub p_filesz: u64, pub p_memsz: u64, pub p_align: u64 }
#[derive(Clone, Debug)]
pub struct Elf64ShdrFull<'a> { pub index: usize, pub name: &'a str, pub sh_name: u32, pub sh_type: u32, pub sh_flags: u64, pub sh_addr: u64, pub sh_offset: u64, pub sh_size: u64, pub sh_link: u32, pub sh_info: u32, pub sh_addralign: u64, pub sh_entsize: u64, pub data: &'a [u8] }
#[derive(Clone, Debug)]
pub struct Elf64Parsed<'a> { pub file_len: usize, pub e_type: u16, pub e_machine: u16, pub e_phoff: u64, pub phdr_table_bytes: u64, pub e_shentsize: usize, pub e_shstrndx: usize, pub phdrs: Vec<Elf64Phdr>, pub sections: Vec<Elf64ShdrFull<'a>>, pub symtab_shndx_by_symtab: BTreeMap<usize, usize> }

#[derive(Clone, Copy, Debug)] struct RawSym { st_name: usize, st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64, st_size: u64 }
#[derive(Clone, Debug, PartialEq, Eq)] struct ResolvedSymbol { sym_idx: usize, sec_idx: usize, st_shndx_raw: u16, st_info: u8, st_other: u8, st_value: u64, st_size: u64, st_bind: u8, st_type: u8, st_vis: u8 }
#[derive(Clone, Debug, Default)] struct DynamicInfo { dt_hash: Option<u64>, dt_gnu_hash: Option<u64>, dt_symtab: Option<u64>, dt_strtab: Option<u64>, dt_strsz: Option<u64>, dt_syment: Option<u64>, dt_rela: Option<u64>, dt_relasz: Option<u64>, dt_relaent: Option<u64>, dt_relacount: Option<u64>, dt_rel: Option<u64>, dt_relsz: Option<u64>, dt_relent: Option<u64>, dt_relcount: Option<u64> }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] struct VaddrInterval { start: u64, end: u64 }
impl VaddrInterval {
    fn new(start: u64, end: u64) -> Option<Self> { (start < end).then_some(Self { start, end }) }
    fn from_len(start: u64, len: u64, label: &str) -> Result<Option<Self>, PccElfError> { if len == 0 { Ok(None) } else { Ok(Some(Self { start, end: start.checked_add(len).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("{label} overflow")))? })) } }
    fn contains(self, inner: Self) -> bool { inner.start >= self.start && inner.end <= self.end }
    fn overlaps(self, other: Self) -> bool { self.start < other.end && self.end > other.start }
}

pub fn align_up(n: usize, align: usize) -> Option<usize> { debug_assert!(align.is_power_of_two()); n.checked_add(align.saturating_sub(1)).map(|v| v & !align.saturating_sub(1)) }
fn checked_word_off(base: usize, idx: usize, stride: usize, code: &str, msg: &str) -> Result<usize, PccElfError> { idx.checked_mul(stride).and_then(|d| base.checked_add(d)).ok_or_else(|| elf_err(code, msg)) }
fn u64_to_usize(v: u64, code: &str, msg: &str) -> Result<usize, PccElfError> { usize::try_from(v).map_err(|_| elf_err(code, msg)) }
fn read_u32_word(data: &[u8], base: usize, idx: usize, code: &str, msg: &str) -> Result<u32, PccElfError> { Ok(rd!(u32, data, checked_word_off(base, idx, 4, code, msg)?, code, msg)) }
fn checked_u64_slice<'a>(bytes: &'a [u8], off: u64, len: u64, code: &str, ctx: &str) -> Result<&'a [u8], PccElfError> {
    let (s, sz) = (u64_to_usize(off, code, ctx)?, u64_to_usize(len, code, ctx)?);
    let end = s.checked_add(sz).ok_or_else(|| elf_err(code, format!("{ctx} range overflow")))?;
    bytes.get(s..end).ok_or_else(|| elf_err(code, format!("{ctx} exceeds bounds ({end} > {})", bytes.len())))
}
fn read_elf64_sym(data: &[u8], b: usize) -> Result<RawSym, PccElfError> {
    let c = "E_PCC_SYMTAB_INVALID";
    Ok(RawSym { st_name: rd!(u32, data, b, c, "st_name") as usize, st_info: *data.get(b.saturating_add(4)).ok_or_else(|| elf_err(c, "st_info"))?, st_other: *data.get(b.saturating_add(5)).ok_or_else(|| elf_err(c, "st_other"))?, st_shndx_raw: rd!(u16, data, b.saturating_add(6), c, "st_shndx"), st_value: rd!(u64, data, b.saturating_add(8), c, "st_value"), st_size: rd!(u64, data, b.saturating_add(16), c, "st_size") })
}

struct IndexedStrtab<'a> { byte_len: usize, segments: Vec<(usize, &'a str)>, slot_segment: Vec<usize> }
impl<'a> IndexedStrtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let (byte_len, mut segments, mut slot_segment, mut seg_start) = (raw.len(), Vec::with_capacity(raw.len().min(64)), vec![usize::MAX; raw.len()], 0usize);
        while let Some(rel_nul) = raw[seg_start..].iter().position(|&b| b == 0) {
            let (nul_pos, mut cursor) = (seg_start.saturating_add(rel_nul), seg_start);
            while let Err(err) = std::str::from_utf8(&raw[cursor..nul_pos]) { let p = cursor.saturating_add(err.valid_up_to()); cursor = p.saturating_add(err.error_len().unwrap_or(nul_pos.saturating_sub(p))); }
            let seg_id = segments.len(); segments.push((cursor, std::str::from_utf8(&raw[cursor..nul_pos]).unwrap_or("")));
            for (rel, slot) in slot_segment[cursor..=nul_pos].iter_mut().enumerate() { let off = cursor.saturating_add(rel); if off == nul_pos || (raw[off] & 0xc0) != 0x80 { *slot = seg_id; } }
            seg_start = nul_pos.saturating_add(1);
        }
        Self { byte_len, segments, slot_segment }
    }
    fn get_cstr_opt(&self, off: usize) -> Option<&'a str> { self.slot_segment.get(off).copied().filter(|&id| id != usize::MAX).and_then(|id| { let (s, st) = self.segments[id]; st.get(off.saturating_sub(s)..) }) }
    fn get_cstr(&self, st_name: usize, sym_idx: usize, label: &str) -> Result<&'a str, PccElfError> { self.get_cstr_opt(st_name).ok_or_else(|| elf_err("E_PCC_ELF_INVALID_DYNSTR_NAME", format!("{label}[{sym_idx}] st_name=0x{st_name:x} invalid ({} B)", self.byte_len))) }
}

struct ScanBudget { used: usize, max: usize, code: &'static str, unit: &'static str }
impl ScanBudget {
    fn new(max: usize, code: &'static str, unit: &'static str) -> Self { Self { used: 0, max, code, unit } }
    fn charge(&mut self, amount: usize, label: &str) -> Result<(), PccElfError> {
        let next = self.used.checked_add(amount).ok_or_else(|| elf_err(self.code, format!("{} overflow in `{label}`", self.unit)))?;
        ensure_elf!(next <= self.max, self.code, "{} ({next}) exceeds budget ({}) in `{label}`", self.unit, self.max);
        self.used = next; Ok(())
    }
    fn charge_mul(&mut self, count: usize, stride: usize, label: &str) -> Result<(), PccElfError> { self.charge(count.checked_mul(stride).ok_or_else(|| elf_err(self.code, format!("{} mul overflow in `{label}`", self.unit)))?, label) }
}

struct StrtabIndexCache<'a> { by_span: BTreeMap<(usize, usize), IndexedStrtab<'a>>, budget: ScanBudget }
impl<'a> StrtabIndexCache<'a> {
    fn new(max_bytes: usize) -> Self { Self { by_span: BTreeMap::new(), budget: ScanBudget::new(max_bytes, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED", "indexed SHT_STRTAB bytes") } }
    fn span_of(sh: &Elf64ShdrFull<'_>) -> (usize, usize) { if sh.data.is_empty() { (0, 0) } else { (sh.sh_offset as usize, sh.data.len()) } }
    fn insert_preindexed(&mut self, strtab: &Elf64ShdrFull<'a>, indexed: IndexedStrtab<'a>) -> Result<(), PccElfError> { if let Entry::Vacant(vac) = self.by_span.entry(Self::span_of(strtab)) { self.budget.charge(indexed.byte_len, strtab.name)?; vac.insert(indexed); } Ok(()) }
    fn get_or_build(&mut self, elf: &Elf64Parsed<'a>, idx: usize, label: &str) -> Result<&IndexedStrtab<'a>, PccElfError> {
        let st = elf.sections.get(idx).ok_or_else(|| elf_err("E_PCC_STRTAB_MISSING", format!("{label} sh_link ({idx}) OOB")))?;
        ensure_elf!(st.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", "{label} linked `{}` not SHT_STRTAB", st.name);
        let span = Self::span_of(st);
        Ok(match self.by_span.entry(span) { Entry::Occupied(o) => o.into_mut(), Entry::Vacant(v) => { self.budget.charge(span.1, st.name)?; v.insert(IndexedStrtab::new(st.data)) } })
    }
}

pub fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    let ne = "E_PCC_NOT_ELF64";
    ensure_elf!(bytes.len() >= ELF64_EHDR_SIZE && bytes[0..4] == ELF_MAGIC && bytes[4] == ELFCLASS64 && bytes[5] == ELFDATA2LSB, ne, "invalid ELF64 header");
    ensure_elf!(bytes[6] == EV_CURRENT && rd!(u32, bytes, 20, ne, "e_version") == u32::from(EV_CURRENT), "E_PCC_ELF_BAD_VERSION", "unsupported ELF version");
    let (e_type, e_machine, phoff_u64, shoff_u64) = (rd!(u16, bytes, 16, ne, "e_type"), rd!(u16, bytes, 18, ne, "e_machine"), rd!(u64, bytes, 32, ne, "e_phoff"), rd!(u64, bytes, 40, ne, "e_shoff"));
    let (phentsize, phnum_raw, shentsize, shnum_raw, shstrndx_raw) = (rd!(u16, bytes, 54, ne, "phent") as usize, rd!(u16, bytes, 56, ne, "phnum"), rd!(u16, bytes, 58, ne, "shent") as usize, rd!(u16, bytes, 60, ne, "shnum"), rd!(u16, bytes, 62, ne, "shstrndx"));
    if matches!(e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(phnum_raw != PN_XNUM, "E_PCC_ELF_PN_XNUM_FORBIDDEN", "extended e_phnum == PN_XNUM forbidden");
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_elf64_header(bytes).map_err(|err| match err {
                ElfCoreError::BadVersion => elf_err("E_PCC_ELF_BAD_VERSION", "unsupported ELF version"), ElfCoreError::BadMachine => elf_err("E_PCC_UNSUPPORTED_ARCH", format!("unsupported ELF machine {e_machine}")),
                ElfCoreError::ExtendedPhnum => elf_err("E_PCC_ELF_PN_XNUM_FORBIDDEN", "e_phnum == PN_XNUM forbidden"), other => elf_err(ne, format!("ELF64 header invalid: {other:?}")),
            })?;
        }
    }
    ensure_elf!(shoff_u64 != 0 && shentsize >= ELF64_SHDR_MIN_SIZE, ne, "missing or invalid shdr table");
    let shoff = u64_to_usize(shoff_u64, ne, "e_shoff overflow")?;
    let shnum = if shnum_raw == 0 { u64_to_usize(rd!(u64, bytes, shoff.saturating_add(32), ne, "shdr 0"), ne, "extended shnum")? } else { usize::from(shnum_raw) };
    ensure_elf!(shnum != 0, ne, "shdr table empty");
    let ext_u32 = |raw: u16, sentinel: u16, off: usize| -> Result<usize, PccElfError> { if raw == sentinel { Ok(rd!(u32, bytes, shoff.saturating_add(off), ne, "shdr 0") as usize) } else { Ok(usize::from(raw)) } };
    let (shstrndx, phnum) = (ext_u32(shstrndx_raw, SHN_XINDEX, 40)?, ext_u32(phnum_raw, PN_XNUM, 44)?);
    ensure_elf!(checked_word_off(shoff, shnum, shentsize, ne, "shdr overflow")? <= bytes.len() && shstrndx < shnum, ne, "shdr table or shstrndx OOB");
    let (phdrs, phdr_table_bytes) = if phnum == 0 { (Vec::new(), 0u64) } else {
        ensure_elf!(phoff_u64 != 0 && phentsize == ELF64_PHDR_MIN_SIZE, ne, "invalid e_phoff or e_phentsize");
        let (phoff, ph_bytes) = (u64_to_usize(phoff_u64, ne, "e_phoff")?, phnum.checked_mul(ELF64_PHDR_MIN_SIZE).ok_or_else(|| elf_err(ne, "phdr overflow"))?);
        ensure_elf!(phoff.checked_add(ph_bytes).is_some_and(|e| e <= bytes.len()), ne, "phdr table OOB");
        let mut phdrs = Vec::with_capacity(phnum);
        for i in 0..phnum {
            let b = phoff.saturating_add(i.saturating_mul(ELF64_PHDR_MIN_SIZE));
            let ph = Elf64Phdr { p_type: rd!(u32, bytes, b, ne, "ph"), p_flags: rd!(u32, bytes, b.saturating_add(4), ne, "ph"), p_offset: rd!(u64, bytes, b.saturating_add(8), ne, "ph"), p_vaddr: rd!(u64, bytes, b.saturating_add(16), ne, "ph"), p_paddr: rd!(u64, bytes, b.saturating_add(24), ne, "ph"), p_filesz: rd!(u64, bytes, b.saturating_add(32), ne, "ph"), p_memsz: rd!(u64, bytes, b.saturating_add(40), ne, "ph"), p_align: rd!(u64, bytes, b.saturating_add(48), ne, "ph") };
            if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 { let _ = checked_u64_slice(bytes, ph.p_offset, ph.p_filesz, ne, "phdr")?; }
            phdrs.push(ph);
        }
        (phdrs, ph_bytes as u64)
    };
    let shstr_hdr = shoff.saturating_add(shstrndx.saturating_mul(shentsize));
    let shstrtab = IndexedStrtab::new(checked_u64_slice(bytes, rd!(u64, bytes, shstr_hdr.saturating_add(24), ne, ".shstrtab"), rd!(u64, bytes, shstr_hdr.saturating_add(32), ne, ".shstrtab"), ne, ".shstrtab")?);
    let (mut sections, mut symtab_shndx_by_symtab) = (Vec::with_capacity(shnum), BTreeMap::new());
    for index in 0..shnum {
        let b = shoff.saturating_add(index.saturating_mul(shentsize));
        let (sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize) = (rd!(u32, bytes, b, ne, "sh"), rd!(u32, bytes, b.saturating_add(4), ne, "sh"), rd!(u64, bytes, b.saturating_add(8), ne, "sh"), rd!(u64, bytes, b.saturating_add(16), ne, "sh"), rd!(u64, bytes, b.saturating_add(24), ne, "sh"), rd!(u64, bytes, b.saturating_add(32), ne, "sh"), rd!(u32, bytes, b.saturating_add(40), ne, "sh"), rd!(u32, bytes, b.saturating_add(44), ne, "sh"), rd!(u64, bytes, b.saturating_add(48), ne, "sh"), rd!(u64, bytes, b.saturating_add(56), ne, "sh"));
        let name = shstrtab.get_cstr_opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 { &bytes[0..0] } else { checked_u64_slice(bytes, sh_offset, sh_size, ne, name)? };
        if sh_type == SHT_SYMTAB_SHNDX && symtab_shndx_by_symtab.insert(sh_link as usize, index).is_some() { bail_elf!("E_PCC_SYMTAB_INVALID", "duplicate SHT_SYMTAB_SHNDX"); }
        sections.push(Elf64ShdrFull { index, name, sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize, data });
    }
    Ok(Elf64Parsed { file_len: bytes.len(), e_type, e_machine, e_phoff: phoff_u64, phdr_table_bytes, e_shentsize: shentsize, e_shstrndx: shstrndx, phdrs, sections, symtab_shndx_by_symtab })
}

fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<DynamicInfo, PccElfError> {
    ensure_elf!(dyn_bytes.len() >= ELF64_DYN_SIZE && dyn_bytes.len().is_multiple_of(ELF64_DYN_SIZE), "E_PCC_LOADER_VIEW_MISMATCH", "invalid PT_DYNAMIC size");
    let (mut info, mut saw_null, dup) = (DynamicInfo::default(), false, "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG");
    let set = |slot: &mut Option<u64>, val: u64, code: &str, name: &str| -> Result<(), PccElfError> { ensure_elf!(slot.replace(val).is_none(), code, "duplicate {name}"); Ok(()) };
    for i in 0..(dyn_bytes.len() / ELF64_DYN_SIZE) {
        let base = i.saturating_mul(ELF64_DYN_SIZE);
        let (d_tag, d_val) = (rd!(u64, dyn_bytes, base, "E_PCC_LOADER_VIEW_MISMATCH", "d_tag") as i64, rd!(u64, dyn_bytes, base.saturating_add(8), "E_PCC_LOADER_VIEW_MISMATCH", "d_val"));
        if d_tag == 0 { saw_null = true; break; }
        match d_tag {
            1 => bail_elf!("E_PCC_DT_NEEDED_FORBIDDEN", "forbidden DT_NEEDED"),
            0x7fff_ffff | 0x7fff_fffd | 0x6fff_fefc | 0x6fff_fefb => bail_elf!("E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP", "forbidden dynamic dep 0x{d_tag:x}"),
            22 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "forbidden DT_TEXTREL"),
            30 if (d_val & DF_TEXTREL) != 0 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "forbidden DF_TEXTREL"),
            12 | 25 | 27 | 32 | 33 => bail_elf!("E_PCC_UNVERIFIED_INIT_ARRAY", "forbidden init tag {d_tag}"),
            13 | 26 | 28 => bail_elf!("E_PCC_UNVERIFIED_FINI_ARRAY", "forbidden fini tag {d_tag}"),
            35 | 36 | 37 => bail_elf!("E_PCC_RELR_FORBIDDEN", "forbidden RELR tag {d_tag}"),
            2 | 3 | 20 | 23 | 24 => bail_elf!("E_PCC_ELF_FORBIDDEN_PLT_GOT", "forbidden PLT/GOT tag {d_tag}"),
            0x6fff_fff0 | 0x6fff_fffc | 0x6fff_fffd | 0x6fff_fffe | 0x6fff_ffff => bail_elf!("E_PCC_ELF_UNSUPPORTED_VERSION_META", "forbidden GNU version tag 0x{d_tag:x}"),
            4 => set(&mut info.dt_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH")?, 0x6fff_fef5 => set(&mut info.dt_gnu_hash, d_val, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_GNU_HASH")?,
            6 => set(&mut info.dt_symtab, d_val, dup, "DT_SYMTAB")?, 5 => set(&mut info.dt_strtab, d_val, dup, "DT_STRTAB")?, 10 => set(&mut info.dt_strsz, d_val, dup, "DT_STRSZ")?,
            11 => { ensure_elf!(d_val == ELF64_SYM_SIZE as u64, "E_PCC_ELF_BAD_SYM_STRIDE", "bad DT_SYMENT"); set(&mut info.dt_syment, d_val, dup, "DT_SYMENT")?; }
            7 => set(&mut info.dt_rela, d_val, dup, "DT_RELA")?, 8 => set(&mut info.dt_relasz, d_val, dup, "DT_RELASZ")?,
            9 => { ensure_elf!(d_val == ELF64_RELA_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad DT_RELAENT"); set(&mut info.dt_relaent, d_val, dup, "DT_RELAENT")?; }
            17 => set(&mut info.dt_rel, d_val, dup, "DT_REL")?, 18 => set(&mut info.dt_relsz, d_val, dup, "DT_RELSZ")?,
            19 => { ensure_elf!(d_val == ELF64_REL_SIZE as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad DT_RELENT"); set(&mut info.dt_relent, d_val, dup, "DT_RELENT")?; }
            0x6fff_fff9 => set(&mut info.dt_relacount, d_val, "E_PCC_ELF_BAD_RELACOUNT", "DT_RELACOUNT")?, 0x6fff_fffa => set(&mut info.dt_relcount, d_val, "E_PCC_ELF_BAD_RELCOUNT", "DT_RELCOUNT")?,
            other => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "unsupported dynamic tag 0x{other:x}"),
        }
    }
    ensure_elf!(saw_null, "E_PCC_ELF_DYNAMIC_UNTERMINATED", "PT_DYNAMIC missing DT_NULL");
    if info.dt_symtab.is_some() {
        ensure_elf!(info.dt_syment.is_some(), "E_PCC_ELF_MISSING_DT_SYMENT", "missing DT_SYMENT");
        ensure_elf!(info.dt_hash.is_some() || info.dt_gnu_hash.is_some(), "E_PCC_ELF_MISSING_DYNSYM_HASH", "missing hash table");
        ensure_elf!(info.dt_strtab.is_some(), "E_PCC_LOADER_VIEW_MISMATCH", "missing DT_STRTAB");
        ensure_elf!(info.dt_strsz.is_some_and(|sz| sz > 0), "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "missing positive DT_STRSZ");
    }
    for (addr, sz, ent, count, abi_sz, base, cnt_err) in [(info.dt_rela, info.dt_relasz, info.dt_relaent, info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "E_PCC_ELF_BAD_RELACOUNT"), (info.dt_rel, info.dt_relsz, info.dt_relent, info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "E_PCC_ELF_BAD_RELCOUNT")] {
        if let Some(cnt) = count { ensure_elf!(addr.is_some() && sz.is_some_and(|r| cnt.checked_mul(abi_sz as u64).is_some_and(|p| p <= r)), cnt_err, "bad {base}COUNT"); }
        if addr.is_some() || sz.is_some() || ent.is_some() || count.is_some() {
            let (Some(_), Some(_), Some(e)) = (addr, sz, ent) else { bail_elf!("E_PCC_ELF_INCOMPLETE_RELOC_GROUP", "incomplete {base}"); };
            ensure_elf!(e == abi_sz as u64, "E_PCC_ELF_BAD_RELOC_STRIDE", "bad {base}ENT={e}");
        }
    }
    Ok(info)
}

fn validate_symtab_stride(symtab: &Elf64ShdrFull<'_>, label: &str) -> Result<usize, PccElfError> {
    ensure_elf!(u64_to_usize(symtab.sh_entsize, "E_PCC_ELF_BAD_SYM_STRIDE", label)? == ELF64_SYM_SIZE && symtab.data.len().is_multiple_of(ELF64_SYM_SIZE), "E_PCC_ELF_BAD_SYM_STRIDE", "bad {label} stride/size");
    Ok(ELF64_SYM_SIZE)
}
fn is_glibc_exportable(st_info: u8, st_other: u8, st_shndx_raw: u16, st_value: u64) -> bool {
    st_shndx_raw != SHN_UNDEF && st_value != 0 && matches!(st_info >> 4, STB_GLOBAL | STB_WEAK) && matches!(st_other & 0x03, STV_DEFAULT | STV_PROTECTED)
}
fn validate_exported_func_symbol(sym: &ResolvedSymbol, fn_name: &str, label: &str, loaded: bool) -> Result<(), PccElfError> {
    if loaded && !is_glibc_exportable(sym.st_info, sym.st_other, sym.st_shndx_raw, sym.st_value) {
        ensure_elf!(!(sym.st_value == 0 && sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT && sym.st_shndx_raw != SHN_UNDEF), "E_PCC_ELF_SYMBOL_ZERO_VADDR", "`{fn_name}` st_value == 0");
        bail_elf!("E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC", "`{fn_name}` in {label} not glibc exportable");
    }
    ensure_elf!(sym.st_bind == STB_GLOBAL && sym.st_type == STT_FUNC && sym.st_vis == STV_DEFAULT, "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC", "`{fn_name}` in {label} not global func");
    Ok(())
}

enum TableStrtab<'b, 'a> { StrictDynstr(&'b IndexedStrtab<'a>), CachedSection(&'b mut StrtabIndexCache<'a>) }

fn find_symbol_in_table<'a>(elf: &Elf64Parsed<'a>, symtab: &Elf64ShdrFull<'a>, fn_name: &str, label: &str, strtab_mode: TableStrtab<'_, 'a>, sym_budget: &mut ScanBudget) -> Result<Option<ResolvedSymbol>, PccElfError> {
    let (ent, shndx_tbl) = (validate_symtab_stride(symtab, label)?, elf.symtab_shndx_by_symtab.get(&symtab.index).and_then(|&i| elf.sections.get(i)));
    let count = symtab.data.len() / ent; sym_budget.charge(count, label)?;
    let (strict, strtab) = match strtab_mode { TableStrtab::StrictDynstr(d) => (true, d), TableStrtab::CachedSection(cache) => (false, cache.get_or_build(elf, symtab.sh_link as usize, label)?) };
    let (mut hits, mut matched) = (0usize, None);
    for sym_idx in 0..count {
        let raw = read_elf64_sym(symtab.data, sym_idx.saturating_mul(ent))?;
        let (st_bind, st_type, st_vis) = (raw.st_info >> 4, raw.st_info & 0x0f, raw.st_other & 0x03);
        let sym_name = if strict { Some(strtab.get_cstr(raw.st_name, sym_idx, label)?) } else { strtab.get_cstr_opt(raw.st_name) };
        if st_type == STT_GNU_IFUNC { bail_elf!(if sym_name == Some(fn_name) { "E_PCC_IFUNC_FORBIDDEN" } else { "E_PCC_ELF_IFUNC_FORBIDDEN" }, "symbol[{sym_idx}] in {label} uses STT_GNU_IFUNC"); }
        if sym_name != Some(fn_name) { continue; }
        hits = hits.saturating_add(1);
        ensure_elf!(hits <= 1, "E_PCC_DUPLICATE_SYMBOL", "duplicate `{fn_name}` in {label}");
        ensure_elf!(st_bind != STB_WEAK, "E_PCC_WEAK_SYMBOL_FORBIDDEN", "weak `{fn_name}` forbidden");
        if raw.st_shndx_raw == SHN_UNDEF { continue; }
        let sec_idx = if raw.st_shndx_raw == SHN_XINDEX {
            shndx_tbl.and_then(|t| sym_idx.checked_mul(4).and_then(|o| read_u32_le(t.data, o))).ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", "missing SHT_SYMTAB_SHNDX"))? as usize
        } else if raw.st_shndx_raw >= SHN_LORESERVE { bail_elf!("E_PCC_SYMBOL_INVALID_SECTION", "`{fn_name}` in reserved section"); } else { usize::from(raw.st_shndx_raw) };
        matched = Some(ResolvedSymbol { sym_idx, sec_idx, st_shndx_raw: raw.st_shndx_raw, st_info: raw.st_info, st_other: raw.st_other, st_value: raw.st_value, st_size: raw.st_size, st_bind, st_type, st_vis });
    }
    Ok(matched)
}

fn readable_mapped_slice<'a>(elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, size: u64, label: &str, unmapped_code: &str) -> Result<&'a [u8], PccElfError> {
    let slice_from = |seg: &PtLoadEntry| -> Option<&'a [u8]> {
        if vaddr < seg.p_vaddr || vaddr.checked_add(size)? > seg.p_vaddr.checked_add(seg.p_filesz)? { return None; }
        let off = usize::try_from(seg.p_offset.checked_add(vaddr.saturating_sub(seg.p_vaddr))?).ok()?;
        elf_bytes.get(off..off.checked_add(usize::try_from(size).ok()?)?)
    };
    if size > 0 && core_validate_pt_load_geometry(pt_loads, elf_bytes.len() as u64).is_ok() {
        return match core_find_containing_pt_load(pt_loads, vaddr, size, PF_R, 0) {
            Ok(i) => slice_from(&pt_loads[i]).ok_or_else(|| elf_err(unmapped_code, format!("{label} exceeds filesz"))),
            Err(ElfCoreError::SegmentFlagsMismatch) if core_find_containing_pt_load(pt_loads, vaddr, size, 0, 0).ok().and_then(|i| slice_from(&pt_loads[i])).is_some() => bail_elf!("E_PCC_ELF_METADATA_NOT_READABLE", "{label} missing PF_R"),
            Err(_) => Err(elf_err(unmapped_code, format!("{label} unmapped"))),
        };
    }
    for seg in pt_loads { if let Some(s) = slice_from(seg) { ensure_elf!((seg.p_flags & PF_R) != 0, "E_PCC_ELF_METADATA_NOT_READABLE", "{label} missing PF_R"); return Ok(s); } }
    Err(elf_err(unmapped_code, format!("{label} unmapped")))
}

fn check_hash_sym_match(dynsym: &Elf64ShdrFull<'_>, dynstr: &IndexedStrtab<'_>, cur: usize, fn_name: &str, kind: &str) -> Result<bool, PccElfError> {
    let raw = read_elf64_sym(dynsym.data, cur.checked_mul(ELF64_SYM_SIZE).ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", kind))?)?;
    Ok(is_glibc_exportable(raw.st_info, raw.st_other, raw.st_shndx_raw, raw.st_value) && dynstr.get_cstr(raw.st_name, cur, ".dynsym")? == fn_name)
}

#[derive(Clone, Copy)] struct ValidatedSysvHash<'a> { vaddr: u64, byte_len: u64, nbucket: u32, nchain: u32, chains_base: usize, table: &'a [u8] }
#[derive(Clone, Copy)] struct ValidatedGnuHash<'a> { vaddr: u64, byte_len: u64, nbuckets: u32, symoffset: u32, bloom_size: u32, bloom_shift: u32, buckets_rel: usize, chains_rel: usize, dynsym_count: u64, table: &'a [u8] }

fn validate_dt_hash<'a>(elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, dt_symtab: u64, dynsym_count: u64) -> Result<ValidatedSysvHash<'a>, PccElfError> {
    let (bad, ext) = ("E_PCC_ELF_BAD_DYNSYM_HASH", "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH");
    let hdr = readable_mapped_slice(elf_bytes, pt_loads, vaddr, 8, "DT_HASH", bad)?;
    let (nbucket, nchain) = (rd!(u32, hdr, 0, bad, "nbucket"), rd!(u32, hdr, 4, bad, "nchain"));
    ensure_elf!(nbucket != 0, bad, "DT_HASH nbucket == 0");
    let table_bytes = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|w| w.checked_mul(4)).and_then(|b| b.checked_add(8)).ok_or_else(|| elf_err(bad, "DT_HASH overflow"))?;
    let table = readable_mapped_slice(elf_bytes, pt_loads, vaddr, table_bytes, "DT_HASH", bad)?;
    let (nb_u, nc_u, chains_base) = (nbucket as usize, nchain as usize, checked_word_off(8, nbucket as usize, 4, bad, "chains")?);
    for b in 0..nb_u { let idx = read_u32_word(table, 8, b, bad, "bucket")?; ensure_elf!((nchain == 0 && idx == 0) || idx < nchain, bad, "bucket OOB"); }
    for c in 0..nc_u { ensure_elf!(read_u32_word(table, chains_base, c, bad, "chain")? < nchain, bad, "chain OOB"); }
    let mut visited = vec![false; nc_u];
    for b in 0..nb_u {
        let (mut cur, mut steps) = (read_u32_word(table, 8, b, bad, "bucket")? as usize, 0usize);
        while cur != 0 { ensure_elf!(!visited[cur] && steps < nc_u, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH cycle"); visited[cur] = true; steps = steps.saturating_add(1); cur = read_u32_word(table, chains_base, cur, bad, "chain")? as usize; }
    }
    ensure_elf!(u64::from(nchain) == dynsym_count, ext, "DT_HASH nchain != .dynsym");
    let _ = readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, u64::from(nchain).checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| elf_err(ext, "DT_SYMTAB"))?, "DT_SYMTAB", ext)?;
    Ok(ValidatedSysvHash { vaddr, byte_len: table_bytes, nbucket, nchain, chains_base, table })
}

fn validate_dt_gnu_hash<'a>(elf_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, dt_symtab: u64, dynsym_count: u64) -> Result<ValidatedGnuHash<'a>, PccElfError> {
    let (bad, ext) = ("E_PCC_ELF_BAD_DYNSYM_HASH", "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH");
    let hdr = readable_mapped_slice(elf_bytes, pt_loads, vaddr, 16, "DT_GNU_HASH", bad)?;
    let (nbuckets, symoffset, bloom_size, bloom_shift) = (rd!(u32, hdr, 0, bad, "nb"), rd!(u32, hdr, 4, bad, "so"), rd!(u32, hdr, 8, bad, "bs"), rd!(u32, hdr, 12, bad, "bsh"));
    ensure_elf!(bloom_size != 0 && bloom_size.is_power_of_two() && bloom_shift < 32 && nbuckets != 0, bad, "invalid DT_GNU_HASH header");
    let buckets_rel_u64 = u64::from(bloom_size).checked_mul(8).and_then(|b| b.checked_add(16)).ok_or_else(|| elf_err(bad, "buckets"))?;
    let chains_rel_u64 = u64::from(nbuckets).checked_mul(4).and_then(|b| buckets_rel_u64.checked_add(b)).ok_or_else(|| elf_err(bad, "chains"))?;
    let prefix = readable_mapped_slice(elf_bytes, pt_loads, vaddr, chains_rel_u64, "DT_GNU_HASH", bad)?;
    ensure_elf!(u64::from(symoffset) <= dynsym_count, ext, "DT_GNU_HASH symoffset > .dynsym");
    let hashed = dynsym_count.saturating_sub(u64::from(symoffset));
    let full_bytes = hashed.checked_mul(4).and_then(|c| chains_rel_u64.checked_add(c)).ok_or_else(|| elf_err(bad, "DT_GNU_HASH size"))?;
    let table = readable_mapped_slice(elf_bytes, pt_loads, vaddr, full_bytes, "DT_GNU_HASH", ext)?;
    let _ = readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, dynsym_count.checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| elf_err(ext, "DT_SYMTAB"))?, "DT_SYMTAB", ext)?;
    let (buckets_rel, chains_rel, mut visited) = (u64_to_usize(buckets_rel_u64, bad, "buckets")?, u64_to_usize(chains_rel_u64, bad, "chains")?, vec![false; u64_to_usize(hashed, bad, "hashed")?]);
    for b in 0..(nbuckets as usize) {
        let sym_idx = read_u32_word(prefix, buckets_rel, b, bad, "gnu bucket")?;
        if sym_idx == 0 { continue; }
        ensure_elf!(sym_idx >= symoffset, bad, "gnu bucket < symoffset");
        ensure_elf!(u64::from(sym_idx) < dynsym_count, ext, "gnu bucket >= dynsym_count");
        let mut ci = u64::from(sym_idx).saturating_sub(u64::from(symoffset));
        loop {
            ensure_elf!(u64::from(symoffset).checked_add(ci).is_some_and(|c| c < dynsym_count), ext, "gnu chain missing stop bit");
            let idx = u64_to_usize(ci, ext, "chain idx")?; ensure_elf!(!visited[idx], bad, "gnu overlapping chain"); visited[idx] = true;
            if (read_u32_word(table, chains_rel, idx, ext, "gnu chain")? & 1) != 0 { break; }
            ci = ci.checked_add(1).ok_or_else(|| elf_err(ext, "chain overflow"))?;
        }
    }
    Ok(ValidatedGnuHash { vaddr, byte_len: full_bytes, nbuckets, symoffset, bloom_size, bloom_shift, buckets_rel, chains_rel, dynsym_count, table })
}

fn verify_hash_lookup_agreement(sysv: Option<ValidatedSysvHash<'_>>, gnu: Option<ValidatedGnuHash<'_>>, dynsym: &Elf64ShdrFull<'_>, dynstr: &IndexedStrtab<'_>, fn_name: &str, expected: usize) -> Result<(), PccElfError> {
    if let Some(s) = sysv {
        let (mut cur, mut steps, mut found) = (read_u32_word(s.table, 8, (core_elf_sysv_hash(fn_name.as_bytes()) % s.nbucket) as usize, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH")? as usize, 0usize, None);
        while cur != 0 {
            ensure_elf!(steps < s.nchain as usize && cur < s.nchain as usize, "E_PCC_ELF_SYSV_HASH_CYCLE", "DT_HASH cycle");
            steps = steps.saturating_add(1);
            if check_hash_sym_match(dynsym, dynstr, cur, fn_name, "DT_HASH")? { found = Some(cur); break; }
            cur = read_u32_word(s.table, s.chains_base, cur, "E_PCC_ELF_BAD_DYNSYM_HASH", "DT_HASH chain")? as usize;
        }
        ensure_elf!(found == Some(expected), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_HASH lookup mismatch");
    }
    if let Some(g) = gnu {
        let h = core_elf_gnu_hash(fn_name.as_bytes());
        let bloom_off = checked_word_off(16, ((h / 64) as usize) & (g.bloom_size as usize).saturating_sub(1), 8, "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "bloom")?;
        let bloom_mask = (1u64 << (h % 64)) | (1u64 << ((h >> g.bloom_shift) % 64));
        let mut found = None;
        if (rd!(u64, g.table, bloom_off, "E_PCC_ELF_BAD_DYNSYM_HASH", "bloom") & bloom_mask) == bloom_mask {
            let mut sym_idx = read_u32_word(g.table, g.buckets_rel, (h % g.nbuckets) as usize, "E_PCC_ELF_BAD_DYNSYM_HASH", "gnu bucket")?;
            while sym_idx != 0 && sym_idx >= g.symoffset && u64::from(sym_idx) < g.dynsym_count {
                let cv = read_u32_word(g.table, g.chains_rel, sym_idx.saturating_sub(g.symoffset) as usize, "E_PCC_ELF_BAD_DYNSYM_HASH", "gnu chain")?;
                if (cv & !1u32) == (h & !1u32) && check_hash_sym_match(dynsym, dynstr, sym_idx as usize, fn_name, "DT_GNU_HASH")? { found = Some(sym_idx as usize); break; }
                if (cv & 1u32) != 0 { break; }
                let Some(next) = sym_idx.checked_add(1) else { break; }; sym_idx = next;
            }
        }
        ensure_elf!(found == Some(expected), "E_PCC_ELF_HASH_LOOKUP_MISMATCH", "DT_GNU_HASH lookup mismatch");
    }
    Ok(())
}

fn scan_other_symtabs_for_ifunc<'a>(elf: &Elf64Parsed<'a>, skip_idx: usize, include_symtab: bool, cache: &mut StrtabIndexCache<'a>, budget: &mut ScanBudget) -> Result<(), PccElfError> {
    for symtab in elf.sections.iter().filter(|s| s.index != skip_idx && (s.sh_type == SHT_DYNSYM || (include_symtab && s.sh_type == SHT_SYMTAB))) {
        let ent = validate_symtab_stride(symtab, symtab.name)?; let count = symtab.data.len() / ent; budget.charge(count, symtab.name)?;
        for i in 0..count {
            let raw = read_elf64_sym(symtab.data, i.saturating_mul(ent))?;
            if (raw.st_info & 0x0f) == STT_GNU_IFUNC {
                let name = cache.get_or_build(elf, symtab.sh_link as usize, "").ok().and_then(|s| s.get_cstr_opt(raw.st_name)).unwrap_or("<unnamed>");
                bail_elf!("E_PCC_ELF_IFUNC_FORBIDDEN", "symbol[{i}] (`{name}`) in `{}` uses STT_GNU_IFUNC", symtab.name);
            }
        }
    }
    Ok(())
}

struct DynamicRelocDestPolicy { writable_nonexec: Vec<VaddrInterval>, protected_meta: Vec<(&'static str, VaddrInterval)> }
impl DynamicRelocDestPolicy {
    fn new(mut writable_nonexec: Vec<VaddrInterval>, mut meta: Vec<(&'static str, VaddrInterval)>) -> Self {
        writable_nonexec.sort_unstable_by_key(|iv| (iv.start, iv.end)); meta.sort_unstable_by_key(|r| (r.1.start, r.1.end));
        let mut protected_meta: Vec<(&'static str, VaddrInterval)> = Vec::with_capacity(meta.len());
        for r in meta { if let Some(last) = protected_meta.last_mut().filter(|l| r.1.start <= l.1.end) { last.1.end = last.1.end.max(r.1.end); } else { protected_meta.push(r); } }
        Self { writable_nonexec, protected_meta }
    }
    fn check_write(&self, span: VaddrInterval, r_type: u32, label: &str) -> Result<(), PccElfError> {
        let li = self.writable_nonexec.partition_point(|s| s.start <= span.start);
        ensure_elf!(li > 0 && self.writable_nonexec[li.saturating_sub(1)].contains(span), "E_PCC_ELF_RELOC_NONWRITABLE_DEST", "reloc `{label}` ({r_type}) non-writable/exec");
        if let Some((mlabel, mspan)) = self.protected_meta.get(self.protected_meta.partition_point(|m| m.1.end <= span.start)) { ensure_elf!(!mspan.overlaps(span), "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA", "reloc `{label}` overlaps `{mlabel}`"); }
        Ok(())
    }
}

fn scan_reloc_table(table: &[u8], entsize: usize, expected_ent: usize, symtab: Option<&Elf64ShdrFull<'_>>, fn_overlap: Option<(u64, u64)>, dest_policy: Option<&DynamicRelocDestPolicy>, rel_prefix: Option<(u64, &'static str, &'static str)>, budget: &mut ScanBudget, label: &str) -> Result<(), PccElfError> {
    ensure_elf!(entsize == expected_ent && table.len().is_multiple_of(expected_ent), "E_PCC_ELF_BAD_RELOC_STRIDE", "bad reloc stride `{label}`");
    let count = table.len() / expected_ent;
    let prefix = match rel_prefix { Some((cnt, code, tag)) if cnt > 0 => { let p = u64_to_usize(cnt, code, tag)?; ensure_elf!(p <= count, code, "{tag} > count"); Some((p, code, tag)) } _ => None };
    budget.charge_mul(count, expected_ent, label)?;
    for i in 0..count {
        let base = i.saturating_mul(expected_ent);
        let (r_offset, r_info) = (rd!(u64, table, base, "E_PCC_LOADER_VIEW_MISMATCH", "r_offset"), rd!(u64, table, base.saturating_add(8), "E_PCC_LOADER_VIEW_MISMATCH", "r_info"));
        let (r_type, r_sym) = (r_info as u32, (r_info >> 32) as u32);
        if let Some((plen, code, tag)) = prefix { ensure_elf!(i >= plen || r_type == 8, code, "{tag} non-RELATIVE"); }
        let width: u64 = match r_type { 37 => bail_elf!("E_PCC_ELF_RESOLVER_RELOCATION", "IRELATIVE in `{label}`"), 0 => 0, 1 | 6 | 7 | 8 | 24 => 8, 2 | 3 | 4 | 9 | 10 | 11 | 41 | 42 => 4, _ => bail_elf!("E_PCC_ELF_UNSUPPORTED_RELOCATION", "unsupported reloc {r_type}") };
        if dest_policy.is_none() && !matches!(r_type, 0 | 8) {
            let st = symtab.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", "reloc missing symtab"))?;
            let st_ent = validate_symtab_stride(st, st.name)?;
            ensure_elf!((r_sym as usize) < st.data.len() / st_ent, "E_PCC_ELF_BAD_RELOC_SYMBOL", "r_sym OOB");
            ensure_elf!((*st.data.get((r_sym as usize).saturating_mul(st_ent).saturating_add(4)).ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", "sym"))? & 0x0f) != STT_GNU_IFUNC, "E_PCC_ELF_RESOLVER_RELOCATION", "reloc IFUNC");
        }
        let r_end = r_offset.checked_add(width).ok_or_else(|| elf_err("E_PCC_ELF_RELOC_OVERFLOW", label))?;
        if let Some((fs, fe)) = fn_overlap { ensure_elf!(!(width > 0 && r_offset < fe && r_end > fs), "E_PCC_RELOC_IN_FUNC", "reloc overlaps fn"); }
        if let Some(policy) = dest_policy {
            ensure_elf!(matches!(r_type, 0 | 8) && r_sym == 0, "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN", "forbidden dyn reloc `{label}`");
            if let Some(span) = VaddrInterval::new(r_offset, r_end) { policy.check_write(span, r_type, label)?; }
        }
    }
    Ok(())
}

fn scan_section_reloc(elf: &Elf64Parsed<'_>, rsec: &Elf64ShdrFull<'_>, fn_overlap: Option<(u64, u64)>, dest_policy: Option<&DynamicRelocDestPolicy>, budget: &mut ScanBudget) -> Result<(), PccElfError> {
    let expected = match rsec.sh_type { SHT_RELA => ELF64_RELA_SIZE, SHT_REL => ELF64_REL_SIZE, _ => return Ok(()) };
    scan_reloc_table(rsec.data, u64_to_usize(rsec.sh_entsize, "E_PCC_ELF_BAD_RELOC_STRIDE", rsec.name)?, expected, elf.sections.get(rsec.sh_link as usize).filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB)), fn_overlap, dest_policy, None, budget, rsec.name)
}

pub fn extract_elf_symbol_text(elf_bytes: &[u8], fn_name: &str) -> Result<ExtractedSymbolText, PccElfError> { extract_elf_symbol_text_with_max_bytes(elf_bytes, fn_name, MAX_PCC_TEXT_BYTES) }
pub fn extract_elf_symbol_text_with_max_bytes(elf_bytes: &[u8], fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    let (elf, pt_loads) = parse_and_audit_elf_phdrs(elf_bytes, fn_name, false)?;
    if matches!(elf.e_type, ET_DYN | ET_EXEC) { extract_loader_view_symbol_text(elf_bytes, &elf, &pt_loads, fn_name, max_text_bytes) } else { extract_relocatable_symbol_text(&elf, fn_name, max_text_bytes) }
}
pub fn extract_elf_dynamic_symbol_text_loader_view_only(elf_bytes: &[u8], fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    let (elf, pt_loads) = parse_and_audit_elf_phdrs(elf_bytes, fn_name, true)?;
    extract_loader_view_symbol_text(elf_bytes, &elf, &pt_loads, fn_name, max_text_bytes)
}

fn finish_extracted(fn_name: &str, sec: &Elf64ShdrFull<'_>, st_size: u64, max_text_bytes: usize, file_offset: u64, vaddr: u64, raw: &[u8]) -> Result<ExtractedSymbolText, PccElfError> {
    ensure_elf!(st_size != 0, "E_PCC_SYMBOL_EMPTY", "symbol `{fn_name}` empty");
    ensure_elf!(st_size <= max_text_bytes as u64, "E_PCC_TEXT_TOO_LARGE", "symbol `{fn_name}` too large");
    ensure_elf!(sec.sh_type != SHT_NOBITS && (sec.sh_flags & SHF_EXECINSTR) != 0 && (sec.name == ".text" || sec.name.starts_with(".text.")), "E_PCC_SYMBOL_NOT_TEXT", "symbol `{fn_name}` not in .text");
    let bytes = raw.to_vec(); let (hex, blake3) = (bytes_to_hex(&bytes), hash_pcc_text_bytes(&bytes));
    Ok(ExtractedSymbolText { fn_name: fn_name.into(), section_name: sec.name.into(), section_index: sec.index, file_offset, vaddr, bytes, hex, blake3 })
}

fn parse_and_audit_elf_phdrs<'a>(elf_bytes: &'a [u8], fn_name: &str, loader_view_only: bool) -> Result<(Elf64Parsed<'a>, Vec<PtLoadEntry>), PccElfError> {
    ensure_elf!(!fn_name.trim().is_empty(), "E_PCC_INVALID_FN", "symbol name empty");
    let elf = parse_elf64_full(elf_bytes)?;
    ensure_elf!(elf.e_machine == EM_X86_64, "E_PCC_UNSUPPORTED_ARCH", "unsupported arch {}", elf.e_machine);
    ensure_elf!(matches!(elf.e_type, ET_REL | ET_EXEC | ET_DYN), "E_PCC_UNSUPPORTED_ELF_TYPE", "unsupported e_type {}", elf.e_type);
    ensure_elf!(!(loader_view_only && elf.e_type == ET_REL), "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW", "ET_REL forbidden");
    let (mut load_ranges, mut exec_loads, mut gnu_stacks, mut has_pt_dyn) = (Vec::with_capacity(elf.phdrs.len()), 0usize, 0usize, false);
    for (idx, ph) in elf.phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                ensure_elf!((ph.p_flags & (PF_W | PF_X)) != (PF_W | PF_X), "E_PCC_WX_SEGMENT", "PT_LOAD {idx} W+X");
                ensure_elf!(ph.p_filesz <= ph.p_memsz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD {idx} filesz > memsz");
                ensure_elf!(ph.p_memsz != 0, "E_PCC_ELF_EMPTY_PT_LOAD", "PT_LOAD {idx} empty");
                let seg_end = ph.p_vaddr.checked_add(ph.p_memsz).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD overflow"))?;
                ensure_elf!((ph.p_offset & ELF_PAGE_MASK) == (ph.p_vaddr & ELF_PAGE_MASK), "E_PCC_ELF_PAGE_CONGRUENCE", "page congruence");
                if ph.p_align > 1 { ensure_elf!(ph.p_align.is_power_of_two() && ph.p_offset % ph.p_align == ph.p_vaddr % ph.p_align, "E_PCC_ELF_PAGE_CONGRUENCE", "p_align"); }
                let page_end = seg_end.checked_add(ELF_PAGE_MASK).map(|v| v & !ELF_PAGE_MASK).ok_or_else(|| elf_err("E_PCC_LOADER_VIEW_MISMATCH", "page_end"))?;
                load_ranges.push((ph.p_vaddr, seg_end, ph.p_vaddr & !ELF_PAGE_MASK, page_end));
                exec_loads = exec_loads.saturating_add(usize::from((ph.p_flags & PF_X) != 0));
            }
            PT_NULL => {} PT_DYNAMIC => has_pt_dyn = true,
            PT_GNU_STACK if (ph.p_flags & PF_X) == 0 => gnu_stacks = gnu_stacks.saturating_add(1),
            PT_GNU_STACK => bail_elf!("E_PCC_EXEC_STACK_FORBIDDEN", "exec PT_GNU_STACK"),
            PT_TLS => bail_elf!("E_PCC_TLS_FORBIDDEN", "PT_TLS forbidden"), PT_INTERP => bail_elf!("E_PCC_ELF_INTERP_FORBIDDEN", "PT_INTERP forbidden"),
            other => bail_elf!("E_PCC_ELF_UNSUPPORTED_PHDR", "unsupported phdr 0x{other:x}"),
        }
    }
    if elf.e_type == ET_DYN || has_pt_dyn { ensure_elf!(gnu_stacks != 0, "E_PCC_MISSING_NONEXEC_STACK", "missing non-exec PT_GNU_STACK"); }
    ensure_elf!(gnu_stacks <= 1, "E_PCC_DUPLICATE_GNU_STACK", "multiple PT_GNU_STACK");
    let pt_loads: Vec<PtLoadEntry> = elf.phdrs.iter().filter(|p| p.p_type == PT_LOAD).map(|p| PtLoadEntry { p_flags: p.p_flags, p_offset: p.p_offset, p_vaddr: p.p_vaddr, p_paddr: p.p_paddr, p_filesz: p.p_filesz, p_memsz: p.p_memsz }).collect();
    if let Err(core_err) = core_validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64) {
        return Err(match core_err {
            ElfCoreError::SegmentWxViolation => elf_err("E_PCC_WX_SEGMENT", "PT_LOAD W+X"), ElfCoreError::SegmentFileOutOfBounds => elf_err("E_PCC_NOT_ELF64", "PT_LOAD OOB"),
            ElfCoreError::SegmentUnsortedOrPageOverlap => if load_ranges.windows(2).any(|w| w[1].0 < w[0].0) { elf_err("E_PCC_ELF_PT_LOAD_UNORDERED", "PT_LOAD unordered") } else if load_ranges.windows(2).any(|w| w[0].1 > w[1].0) { elf_err("E_PCC_OVERLAPPING_PT_LOAD", "PT_LOAD overlap") } else { elf_err("E_PCC_ELF_PAGE_OVERLAP", "PT_LOAD page overlap") },
            other => elf_err("E_PCC_LOADER_VIEW_MISMATCH", format!("PT_LOAD geometry: {other:?}")),
        });
    }
    ensure_elf!(exec_loads <= 1, "E_PCC_MULTIPLE_EXEC_SEGMENTS", "multiple exec PT_LOAD");
    if matches!(elf.e_type, ET_DYN | ET_EXEC) { ensure_elf!(exec_loads == 1, "E_PCC_LOADER_VIEW_MISMATCH", "need 1 exec PT_LOAD"); }
    Ok((elf, pt_loads))
}

fn extract_loader_view_symbol_text(elf_bytes: &[u8], elf: &Elf64Parsed<'_>, pt_loads: &[PtLoadEntry], fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    let lvm = |m: &str| elf_err("E_PCC_LOADER_VIEW_MISMATCH", m);
    ensure_elf!(!elf.phdrs.is_empty(), "E_PCC_LOADER_VIEW_MISMATCH", "missing phdrs");
    for sec in &elf.sections {
        if sec.sh_size > 0 {
            ensure_elf!(!(matches!(sec.name, ".init_array" | ".preinit_array" | ".init") || matches!(sec.sh_type, SHT_INIT_ARRAY | SHT_PREINIT_ARRAY)), "E_PCC_UNVERIFIED_INIT_ARRAY", "forbidden init");
            ensure_elf!(!(matches!(sec.name, ".fini_array" | ".fini") || sec.sh_type == SHT_FINI_ARRAY), "E_PCC_UNVERIFIED_FINI_ARRAY", "forbidden fini");
        }
        ensure_elf!(sec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "forbidden SHT_RELR");
        ensure_elf!(!matches!(sec.sh_type, SHT_GNU_VERSYM | SHT_GNU_VERDEF | SHT_GNU_VERNEED), "E_PCC_ELF_UNSUPPORTED_VERSION_META", "forbidden GNU version");
    }
    let mut dyn_ph_opt = None;
    for ph in elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC) { ensure_elf!(dyn_ph_opt.replace(ph).is_none(), "E_PCC_ELF_MULTIPLE_PT_DYNAMIC", "multiple PT_DYNAMIC"); }
    let dyn_ph = dyn_ph_opt.ok_or_else(|| lvm("missing PT_DYNAMIC"))?;
    ensure_elf!(dyn_ph.p_memsz == dyn_ph.p_filesz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC memsz != filesz");
    let dyn_slice = checked_u64_slice(elf_bytes, dyn_ph.p_offset, dyn_ph.p_filesz, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC")?;
    ensure_elf!(readable_mapped_slice(elf_bytes, pt_loads, dyn_ph.p_vaddr, dyn_ph.p_filesz, "PT_DYNAMIC", "E_PCC_LOADER_VIEW_MISMATCH")? == dyn_slice, "E_PCC_LOADER_VIEW_MISMATCH", "PT_DYNAMIC split-view");
    let dyn_info = scan_dynamic_entries(dyn_slice)?;
    for sec in elf.sections.iter().filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty()) { let _ = scan_dynamic_entries(sec.data)?; }
    let dynsym = elf.sections.iter().find(|s| s.sh_type == SHT_DYNSYM).ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", "missing .dynsym"))?;
    let (dt_symtab, dt_strtab, dt_strsz) = (dyn_info.dt_symtab.ok_or_else(|| lvm("missing DT_SYMTAB"))?, dyn_info.dt_strtab.ok_or_else(|| lvm("missing DT_STRTAB"))?, dyn_info.dt_strsz.filter(|&s| s > 0).ok_or_else(|| elf_err("E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "missing DT_STRSZ"))?);
    let dynstr = elf.sections.get(dynsym.sh_link as usize).ok_or_else(|| lvm(".dynsym sh_link OOB"))?;
    ensure_elf!(dynstr.sh_type == SHT_STRTAB, "E_PCC_STRTAB_MISSING", ".dynsym link not SHT_STRTAB");
    ensure_elf!(dynsym.sh_addr == dt_symtab && dynstr.sh_addr == dt_strtab, "E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB/DT_STRTAB mismatch");
    ensure_elf!(dynstr.sh_size == dt_strsz && elf.sections.iter().filter(|s| s.name == ".dynstr").all(|s| s.sh_addr == dt_strtab && s.sh_size == dt_strsz), "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "DT_STRSZ mismatch");
    let dynsym_count = (dynsym.data.len() / validate_symtab_stride(dynsym, ".dynsym")?) as u64;
    let mapped_dynstr = readable_mapped_slice(elf_bytes, pt_loads, dt_strtab, dt_strsz, "DT_STRTAB", "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH")?;
    ensure_elf!(readable_mapped_slice(elf_bytes, pt_loads, dt_symtab, dynsym.sh_size, "DT_SYMTAB", "E_PCC_LOADER_VIEW_MISMATCH")? == dynsym.data && mapped_dynstr == dynstr.data, "E_PCC_LOADER_VIEW_MISMATCH", "DT_SYMTAB/DT_STRTAB != section");
    ensure_elf!(dyn_info.dt_hash.is_some() || dyn_info.dt_gnu_hash.is_some(), "E_PCC_ELF_MISSING_DYNSYM_HASH", "missing hash table");
    let (sysv_hash, gnu_hash) = (dyn_info.dt_hash.map(|v| validate_dt_hash(elf_bytes, pt_loads, v, dt_symtab, dynsym_count)).transpose()?, dyn_info.dt_gnu_hash.map(|v| validate_dt_gnu_hash(elf_bytes, pt_loads, v, dt_symtab, dynsym_count)).transpose()?);
    let (validated_dynstr, mut sym_budget) = (IndexedStrtab::new(mapped_dynstr), ScanBudget::new(elf.file_len / ELF64_SYM_SIZE, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "symbol rows"));
    let dyn_sym = find_symbol_in_table(elf, dynsym, fn_name, ".dynsym", TableStrtab::StrictDynstr(&validated_dynstr), &mut sym_budget)?.ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", format!("`{fn_name}` not in .dynsym")))?;
    validate_exported_func_symbol(&dyn_sym, fn_name, ".dynsym", true)?;
    verify_hash_lookup_agreement(sysv_hash, gnu_hash, dynsym, &validated_dynstr, fn_name, dyn_sym.sym_idx)?;
    let sec = elf.sections.get(dyn_sym.sec_idx).ok_or_else(|| lvm("symbol section OOB"))?;
    let (fn_start, fn_end) = (dyn_sym.st_value, dyn_sym.st_value.checked_add(dyn_sym.st_size).ok_or_else(|| lvm("symbol overflow"))?);
    let exec_seg = core_find_containing_pt_load(pt_loads, fn_start, dyn_sym.st_size, PF_X, PF_W).ok().map(|i| pt_loads[i]).filter(|s| s.p_vaddr.checked_add(s.p_filesz).is_some_and(|e| fn_start >= s.p_vaddr && fn_end <= e)).ok_or_else(|| lvm("symbol not mapped by W^X-clean exec PT_LOAD"))?;
    let loader_file_off = exec_seg.p_offset.checked_add(fn_start.saturating_sub(exec_seg.p_vaddr)).ok_or_else(|| lvm("file offset"))?;
    let loader_bytes = checked_u64_slice(elf_bytes, loader_file_off, dyn_sym.st_size, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD symbol")?;
    let result = finish_extracted(fn_name, sec, dyn_sym.st_size, max_text_bytes, loader_file_off, dyn_sym.st_value, loader_bytes)?;
    let mut strtab_cache = StrtabIndexCache::new(elf.file_len); strtab_cache.insert_preindexed(dynstr, validated_dynstr)?;
    for sym_sec in elf.sections.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
        if let Some(s) = find_symbol_in_table(elf, sym_sec, fn_name, sym_sec.name, TableStrtab::CachedSection(&mut strtab_cache), &mut sym_budget)? {
            validate_exported_func_symbol(&s, fn_name, sym_sec.name, true)?;
            ensure_elf!(s.st_value == dyn_sym.st_value && s.st_size == dyn_sym.st_size && s.sec_idx == dyn_sym.sec_idx, "E_PCC_LOADER_VIEW_MISMATCH", ".symtab != .dynsym");
        }
    }
    scan_other_symtabs_for_ifunc(elf, dynsym.index, false, &mut strtab_cache, &mut sym_budget)?;
    let sec_rel = fn_start.checked_sub(sec.sh_addr).ok_or_else(|| lvm("symbol < .text"))?;
    ensure_elf!(sec.sh_offset.checked_add(sec_rel) == Some(loader_file_off) && checked_u64_slice(sec.data, sec_rel, dyn_sym.st_size, "E_PCC_LOADER_VIEW_MISMATCH", sec.name)? == loader_bytes, "E_PCC_LOADER_VIEW_MISMATCH", "PT_LOAD != .text");
    ensure_elf!(elf.sections.iter().filter(|o| o.index != sec.index && o.sh_type != SHT_NOBITS && o.sh_size > 0 && (o.sh_flags & SHF_EXECINSTR) != 0).all(|o| !(fn_start < o.sh_addr.saturating_add(o.sh_size) && fn_end > o.sh_addr)), "E_PCC_LOADER_VIEW_MISMATCH", "overlapping exec section");
    let pt_dyn_span = VaddrInterval::from_len(dyn_ph.p_vaddr, dyn_ph.p_memsz, "PT_DYNAMIC")?.ok_or_else(|| lvm("empty PT_DYNAMIC"))?;
    let containing = pt_loads.iter().find(|p| p.p_vaddr.checked_add(p.p_memsz).and_then(|e| VaddrInterval::new(p.p_vaddr, e)).is_some_and(|s| s.contains(pt_dyn_span))).ok_or_else(|| lvm("PT_DYNAMIC unmapped"))?;
    ensure_elf!((dyn_ph.p_flags & PF_X) == 0 && (containing.p_flags & PF_X) == 0 && (dyn_ph.p_flags & PF_R) != 0 && (containing.p_flags & PF_R) != 0 && (dyn_ph.p_flags & PF_W) == (containing.p_flags & PF_W), "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH", "PT_DYNAMIC perms mismatch");
    let writable_nonexec: Vec<VaddrInterval> = pt_loads.iter().filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0).filter_map(|p| VaddrInterval::from_len(p.p_vaddr, p.p_memsz, "PT_LOAD").transpose()).collect::<Result<_, _>>()?;
    let mut meta: Vec<(&'static str, VaddrInterval)> = Vec::with_capacity(elf.sections.len().saturating_add(16));
    let symtab_len = dynsym_count.checked_mul(ELF64_SYM_SIZE as u64).ok_or_else(|| lvm("DT_SYMTAB overflow"))?;
    for (lbl, pair) in [("DT_RELA", dyn_info.dt_rela.zip(dyn_info.dt_relasz)), ("DT_REL", dyn_info.dt_rel.zip(dyn_info.dt_relsz)), ("DT_SYMTAB", Some((dt_symtab, symtab_len))), ("DT_STRTAB", Some((dt_strtab, dt_strsz))), ("DT_HASH", sysv_hash.map(|s| (s.vaddr, s.byte_len))), ("DT_GNU_HASH", gnu_hash.map(|g| (g.vaddr, g.byte_len)))] {
        if let Some((a, l)) = pair { if let Some(sp) = VaddrInterval::from_len(a, l, lbl)? { meta.push((lbl, sp)); } }
    }
    for r in elf.sections.iter().filter(|r| matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & SHF_ALLOC) != 0 && r.sh_size > 0) {
        let lbl = if r.sh_type == SHT_RELA { "SHT_RELA" } else { "SHT_REL" };
        if let Some(sp) = VaddrInterval::from_len(r.sh_addr, r.sh_size, lbl)? { meta.push((lbl, sp)); }
    }
    let phdr_end = elf.e_phoff.checked_add(elf.phdr_table_bytes).ok_or_else(|| lvm("phdr end"))?;
    for (fstart, fend, lbl, check_read) in [(0u64, ELF64_EHDR_SIZE as u64, "Elf64_Ehdr", false), (elf.e_phoff, phdr_end, "Elf64_Phdr", true)] {
        for p in pt_loads.iter().filter(|_| fstart < fend) {
            let (seg_fend, mapoff, mapstart) = (p.p_offset.checked_add(p.p_filesz).ok_or_else(|| lvm("PT_LOAD filesz"))?, p.p_offset & !ELF_PAGE_MASK, p.p_vaddr & !ELF_PAGE_MASK);
            if check_read && mapoff <= fstart && fend <= seg_fend { ensure_elf!((p.p_flags & PF_R) != 0, "E_PCC_ELF_METADATA_NOT_READABLE", "Elf64_Phdr non-readable"); }
            let (os, oe) = (fstart.max(mapoff), fend.min(seg_fend));
            if os < oe { if let Some(sp) = VaddrInterval::new(mapstart.checked_add(os.saturating_sub(mapoff)).ok_or_else(|| lvm("vaddr"))?, mapstart.checked_add(oe.saturating_sub(mapoff)).ok_or_else(|| lvm("vaddr"))?) { meta.push((lbl, sp)); } }
        }
    }
    ensure_elf!(VaddrInterval::new(fn_start, fn_end).is_none_or(|fs| !pt_dyn_span.overlaps(fs)) && meta.iter().all(|(_, sp)| !pt_dyn_span.overlaps(*sp)), "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA", "PT_DYNAMIC overlaps metadata");
    meta.push(("PT_DYNAMIC", pt_dyn_span));
    let (dest_policy, mut reloc_budget, fn_overlap) = (DynamicRelocDestPolicy::new(writable_nonexec, meta), ScanBudget::new(elf.file_len.saturating_mul(2), "E_PCC_ELF_RELOC_BUDGET_EXCEEDED", "reloc bytes"), Some((fn_start, fn_end)));
    for (addr, sz, ent_opt, cnt_opt, abi_sz, lbl, cnt_tag, cnt_err) in [(dyn_info.dt_rela, dyn_info.dt_relasz, dyn_info.dt_relaent, dyn_info.dt_relacount, ELF64_RELA_SIZE, "DT_RELA", "DT_RELACOUNT", "E_PCC_ELF_BAD_RELACOUNT"), (dyn_info.dt_rel, dyn_info.dt_relsz, dyn_info.dt_relent, dyn_info.dt_relcount, ELF64_REL_SIZE, "DT_REL", "DT_RELCOUNT", "E_PCC_ELF_BAD_RELCOUNT")] {
        if let (Some(a), Some(s)) = (addr, sz.filter(|&s| s > 0)) {
            let ent = u64_to_usize(ent_opt.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", lbl))?, "E_PCC_ELF_BAD_RELOC_STRIDE", lbl)?;
            scan_reloc_table(readable_mapped_slice(elf_bytes, pt_loads, a, s, lbl, "E_PCC_LOADER_VIEW_MISMATCH")?, ent, abi_sz, Some(dynsym), fn_overlap, Some(&dest_policy), cnt_opt.map(|c| (c, cnt_err, cnt_tag)), &mut reloc_budget, lbl)?;
        }
    }
    for rsec in &elf.sections { scan_section_reloc(elf, rsec, fn_overlap, Some(&dest_policy), &mut reloc_budget)?; }
    Ok(result)
}

fn extract_relocatable_symbol_text(elf: &Elf64Parsed<'_>, fn_name: &str, max_text_bytes: usize) -> Result<ExtractedSymbolText, PccElfError> {
    let symtab = elf.sections.iter().find(|s| s.sh_type == SHT_SYMTAB).ok_or_else(|| elf_err("E_PCC_SYMTAB_MISSING", "ET_REL missing .symtab"))?;
    let (mut cache, mut sym_budget, mut reloc_budget) = (StrtabIndexCache::new(elf.file_len), ScanBudget::new(elf.file_len / ELF64_SYM_SIZE, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED", "symbol rows"), ScanBudget::new(elf.file_len.saturating_mul(2), "E_PCC_ELF_RELOC_BUDGET_EXCEEDED", "reloc bytes"));
    let sym = find_symbol_in_table(elf, symtab, fn_name, ".symtab", TableStrtab::CachedSection(&mut cache), &mut sym_budget)?.ok_or_else(|| elf_err("E_PCC_SYMBOL_MISSING", format!("`{fn_name}` not in .symtab")))?;
    validate_exported_func_symbol(&sym, fn_name, ".symtab", false)?; scan_other_symtabs_for_ifunc(elf, symtab.index, true, &mut cache, &mut sym_budget)?;
    let sec = elf.sections.get(sym.sec_idx).ok_or_else(|| elf_err("E_PCC_SYMBOL_INVALID_SECTION", "symbol section OOB"))?;
    let slice = checked_u64_slice(sec.data, sym.st_value, sym.st_size, "E_PCC_SYMBOL_OOB", fn_name)?;
    for rsec in &elf.sections {
        ensure_elf!(rsec.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "forbidden SHT_RELR");
        scan_section_reloc(elf, rsec, (rsec.sh_info as usize == sym.sec_idx).then_some((sym.st_value, sym.st_value.saturating_add(sym.st_size))), None, &mut reloc_budget)?;
    }
    finish_extracted(fn_name, sec, sym.st_size, max_text_bytes, sec.sh_offset.checked_add(sym.st_value).ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", "file_offset"))?, sym.st_value, slice)
}
