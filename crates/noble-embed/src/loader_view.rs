//! Loader-view check of a native `.npkg` ELF payload's dynamic exports.
//!
//! A dynamic loader never reads section headers. It finds exported symbols through `PT_DYNAMIC`:
//! `DT_SYMTAB` and `DT_STRTAB` locate the symbol and string tables, and the SysV `DT_HASH` table
//! both bounds the symbol table (`nchain`) and indexes it by name. The release packer writes
//! payloads whose only section headers are `.text` and `.shstrtab`, so this is the only symbol
//! view they have.
//!
//! [`verify_dynamic_exports`] reads those structures the way the loader does, as
//! `noble-witness-check verify-npkg` does, and requires the exported functions to be exactly the
//! slice's `.npkg` symbols, at the same addresses and with the same sizes. Inputs it does not model
//! are refused: other program header types, other dynamic tags (`DT_GNU_HASH` included), and
//! `IFUNC`, weak, hidden or undefined symbols.

use std::collections::{BTreeMap, BTreeSet};

use crate::{read_i64_le, read_u16_le, read_u32_le, read_u64_le, EmbedError};

const PT_NULL: u32 = 0;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PF_X: u32 = 0x1;
const ELF64_PHDR_SIZE: usize = 56;
const ELF64_SHDR_SIZE: usize = 64;
const ELF64_SYM_SIZE: usize = 24;
const SHT_DYNSYM: u32 = 11;
const DT_NULL: i64 = 0;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_SONAME: i64 = 14;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;
const PAGE_SIZE: u64 = 4096;
/// Same symbol-table cap as `noble-witness-check`; also caps the `DT_HASH` bucket count.
const MAX_DYNSYM_ENTRIES: u32 = 65_536;

/// One `.npkg` slice symbol as the dynamic loader must resolve it.
pub(crate) struct ExpectedExport<'a> {
    pub(crate) name: &'a str,
    pub(crate) vaddr: u64,
    pub(crate) size: u64,
}

#[derive(Clone, Copy)]
struct LoadSegment {
    vaddr: u64,
    memsz: u64,
    file_off: u64,
    filesz: u64,
    executable: bool,
}

struct DynamicTables {
    hash: u64,
    strtab: u64,
    strsz: u64,
    symtab: u64,
    soname: Option<u64>,
}

struct SysvHash<'a> {
    table: &'a [u8],
    nbucket: u32,
    nchain: u32,
}

fn err(code: &'static str, message: impl Into<String>) -> EmbedError {
    EmbedError::new(code, message)
}

fn to_usize(value: u64, what: &str) -> Result<usize, EmbedError> {
    usize::try_from(value).map_err(|_| err("E_EMBED_ELF_DYNSYM", format!("{what} overflows usize")))
}

/// Whether the ELF's section header table lists a `SHT_DYNSYM` section.
pub(crate) fn has_dynsym_section(elf: &[u8]) -> Result<bool, EmbedError> {
    let shoff = read_u64_le(elf, 40)?;
    let shentsize = usize::from(read_u16_le(elf, 58)?);
    let shnum = usize::from(read_u16_le(elf, 60)?);
    if shoff == 0 {
        if shnum != 0 {
            return Err(err("E_EMBED_ELF_SECTIONS", "e_shnum is set but e_shoff is 0"));
        }
        return Ok(false);
    }
    if shnum == 0 {
        return Err(err(
            "E_EMBED_ELF_SECTIONS",
            "extended section numbering (e_shnum == 0 with e_shoff set) is not supported",
        ));
    }
    if shentsize != ELF64_SHDR_SIZE {
        return Err(err(
            "E_EMBED_ELF_SECTIONS",
            format!("e_shentsize {shentsize} != {ELF64_SHDR_SIZE}"),
        ));
    }
    let start = usize::try_from(shoff)
        .map_err(|_| err("E_EMBED_ELF_SECTIONS", "e_shoff overflows usize"))?;
    let table_len = shnum.saturating_mul(ELF64_SHDR_SIZE);
    start
        .checked_add(table_len)
        .filter(|&end| end <= elf.len())
        .ok_or_else(|| err("E_EMBED_ELF_SECTIONS", "section header table is outside the file"))?;
    for idx in 0..shnum {
        let entry = start.saturating_add(idx.saturating_mul(ELF64_SHDR_SIZE));
        let sh_type = read_u32_le(elf, entry.saturating_add(4))?;
        if sh_type == SHT_DYNSYM {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Program headers of a dynamic payload: a closed allowlist (`PT_NULL`, `PT_LOAD`, one
/// `PT_DYNAMIC`, one non-executable `PT_GNU_STACK`), with `PT_LOAD`s ascending and page-disjoint
/// so every virtual address has one meaning.
fn read_program_headers(elf: &[u8]) -> Result<(Vec<LoadSegment>, (u64, u64)), EmbedError> {
    let phoff = usize::try_from(read_u64_le(elf, 32)?)
        .map_err(|_| err("E_EMBED_ELF_PHDR", "e_phoff overflows usize"))?;
    let phentsize = usize::from(read_u16_le(elf, 54)?);
    let phnum = usize::from(read_u16_le(elf, 56)?);
    if phentsize != ELF64_PHDR_SIZE || phnum == 0 {
        return Err(err("E_EMBED_ELF_PHDR", "invalid ELF64 program header table"));
    }
    let mut loads = Vec::with_capacity(phnum);
    let mut dynamic: Option<(u64, u64)> = None;
    let mut gnu_stacks = 0usize;
    for idx in 0..phnum {
        let ph = phoff
            .checked_add(idx.saturating_mul(ELF64_PHDR_SIZE))
            .ok_or_else(|| err("E_EMBED_ELF_PHDR", "program header offset overflow"))?;
        let p_type = read_u32_le(elf, ph)?;
        let p_flags = read_u32_le(elf, ph.saturating_add(4))?;
        let p_offset = read_u64_le(elf, ph.saturating_add(8))?;
        let p_vaddr = read_u64_le(elf, ph.saturating_add(16))?;
        let p_filesz = read_u64_le(elf, ph.saturating_add(32))?;
        let p_memsz = read_u64_le(elf, ph.saturating_add(40))?;
        match p_type {
            PT_NULL => {}
            PT_LOAD => loads.push(LoadSegment {
                vaddr: p_vaddr,
                memsz: p_memsz,
                file_off: p_offset,
                filesz: p_filesz,
                executable: (p_flags & PF_X) != 0,
            }),
            PT_DYNAMIC => {
                if dynamic.replace((p_offset, p_filesz)).is_some() {
                    return Err(err("E_EMBED_ELF_DYNAMIC", "multiple PT_DYNAMIC segments are forbidden"));
                }
            }
            PT_GNU_STACK => {
                if (p_flags & PF_X) != 0 {
                    return Err(err("E_EMBED_ELF_EXEC_STACK", "PT_GNU_STACK asks for an executable stack"));
                }
                gnu_stacks = gnu_stacks.saturating_add(1);
            }
            other => {
                return Err(err(
                    "E_EMBED_ELF_PHDR",
                    format!("program header type 0x{other:x} is not allowed in a dynamic .npkg payload"),
                ));
            }
        }
    }
    if gnu_stacks != 1 {
        return Err(err(
            "E_EMBED_ELF_EXEC_STACK",
            format!("expected exactly 1 non-executable PT_GNU_STACK, found {gnu_stacks}"),
        ));
    }
    let dynamic = dynamic.ok_or_else(|| err("E_EMBED_ELF_DYNAMIC", "missing PT_DYNAMIC"))?;
    for pair in loads.windows(2) {
        let (prev, next) = (pair[0], pair[1]);
        let prev_page_end = prev
            .vaddr
            .checked_add(prev.memsz)
            .and_then(|end| end.checked_next_multiple_of(PAGE_SIZE))
            .ok_or_else(|| err("E_EMBED_ELF_PHDR", "PT_LOAD end overflows"))?;
        if prev_page_end > next.vaddr & !(PAGE_SIZE - 1) {
            return Err(err("E_EMBED_ELF_PHDR", "PT_LOAD segments overlap or are out of order"));
        }
    }
    Ok((loads, dynamic))
}

/// The dynamic tags the symbol lookup needs; any other tag is refused.
fn read_dynamic_tables(elf: &[u8], dynamic: (u64, u64)) -> Result<DynamicTables, EmbedError> {
    let (file_off, filesz) = dynamic;
    let start = to_usize(file_off, "PT_DYNAMIC offset")?;
    let end = start
        .checked_add(to_usize(filesz, "PT_DYNAMIC size")?)
        .filter(|&end| end <= elf.len())
        .ok_or_else(|| err("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC is outside the file"))?;
    let (mut hash, mut strtab, mut strsz, mut symtab, mut syment, mut soname) =
        (None, None, None, None, None, None);
    let mut pos = start;
    let mut saw_null = false;
    while pos.saturating_add(16) <= end {
        let tag = read_i64_le(elf, pos)?;
        let value = read_u64_le(elf, pos.saturating_add(8))?;
        pos = pos.saturating_add(16);
        let slot: &mut Option<u64> = match tag {
            DT_NULL => {
                saw_null = true;
                break;
            }
            DT_HASH => &mut hash,
            DT_STRTAB => &mut strtab,
            DT_STRSZ => &mut strsz,
            DT_SYMTAB => &mut symtab,
            DT_SYMENT => &mut syment,
            DT_SONAME => &mut soname,
            other => {
                return Err(err(
                    "E_EMBED_DYNAMIC_FORBIDDEN_TAG",
                    format!("dynamic tag 0x{other:x} is not allowed when exports are read through PT_DYNAMIC"),
                ));
            }
        };
        if slot.replace(value).is_some() {
            return Err(err("E_EMBED_ELF_DYNAMIC", format!("dynamic tag 0x{tag:x} appears twice")));
        }
    }
    if !saw_null {
        return Err(err("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC missing DT_NULL terminator"));
    }
    if syment != Some(24) {
        return Err(err("E_EMBED_ELF_DYNSYM", "DT_SYMENT must be present and equal to 24"));
    }
    let (Some(hash), Some(strtab), Some(strsz), Some(symtab)) = (hash, strtab, strsz, symtab) else {
        return Err(err(
            "E_EMBED_ELF_DYNSYM",
            "PT_DYNAMIC lacks DT_HASH, DT_STRTAB, DT_STRSZ or DT_SYMTAB",
        ));
    };
    if strsz == 0 {
        return Err(err("E_EMBED_ELF_DYNSYM", "DT_STRSZ must be positive"));
    }
    Ok(DynamicTables {
        hash,
        strtab,
        strsz,
        symtab,
        soname,
    })
}

/// The loaded bytes at `[vaddr, vaddr + len)`: file-backed by one non-executable `PT_LOAD`.
fn mapped<'a>(
    elf: &'a [u8],
    loads: &[LoadSegment],
    vaddr: u64,
    len: u64,
    what: &str,
) -> Result<&'a [u8], EmbedError> {
    let end = vaddr
        .checked_add(len)
        .ok_or_else(|| err("E_EMBED_ELF_DYNSYM", format!("{what} range overflows")))?;
    let seg = loads
        .iter()
        .find(|seg| {
            seg.vaddr <= vaddr && seg.vaddr.checked_add(seg.filesz).is_some_and(|seg_end| end <= seg_end)
        })
        .ok_or_else(|| {
            err(
                "E_EMBED_ELF_DYNSYM",
                format!("{what} [0x{vaddr:x}, 0x{end:x}) is not file-backed by a PT_LOAD"),
            )
        })?;
    if seg.executable {
        return Err(err("E_EMBED_ELF_DYNSYM", format!("{what} lies inside the executable PT_LOAD")));
    }
    let file_start = seg
        .file_off
        .checked_add(vaddr.saturating_sub(seg.vaddr))
        .ok_or_else(|| err("E_EMBED_ELF_DYNSYM", format!("{what} file offset overflows")))?;
    let start = to_usize(file_start, what)?;
    start
        .checked_add(to_usize(len, what)?)
        .and_then(|stop| elf.get(start..stop))
        .ok_or_else(|| err("E_EMBED_ELF_DYNSYM", format!("{what} is outside the file")))
}

fn dynstr_name(dynstr: &[u8], offset: u32) -> Result<&str, EmbedError> {
    let tail = usize::try_from(offset)
        .ok()
        .and_then(|start| dynstr.get(start..))
        .ok_or_else(|| {
            err("E_EMBED_ELF_DYNSYM", format!("string offset 0x{offset:x} is outside DT_STRTAB"))
        })?;
    let len = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| err("E_EMBED_ELF_DYNSYM", "unterminated string in DT_STRTAB"))?;
    std::str::from_utf8(&tail[..len]).map_err(|_| err("E_EMBED_ELF_DYNSYM", "symbol name is not UTF-8"))
}

/// The SysV ELF hash used by `DT_HASH`.
fn sysv_hash(name: &[u8]) -> u32 {
    name.iter().fold(0u32, |acc, &byte| {
        let h = (acc << 4).wrapping_add(u32::from(byte));
        let high = h & 0xf000_0000;
        (h ^ (high >> 24)) & !high
    })
}

impl SysvHash<'_> {
    fn word(&self, index: u64) -> Result<u32, EmbedError> {
        let off = index
            .checked_add(2)
            .and_then(|words| words.checked_mul(4))
            .ok_or_else(|| err("E_EMBED_ELF_DYNSYM_HASH", "DT_HASH index overflows"))?;
        read_u32_le(self.table, to_usize(off, "DT_HASH offset")?)
    }

    /// The symbol index a loader's `DT_HASH` lookup of `name` returns.
    fn lookup(&self, dynsym: &[u8], dynstr: &[u8], name: &str) -> Result<Option<u32>, EmbedError> {
        let mut idx = self.word(u64::from(sysv_hash(name.as_bytes()) % self.nbucket))?;
        let mut steps = 0u32;
        while idx != 0 {
            if steps >= self.nchain {
                return Err(err("E_EMBED_ELF_DYNSYM_HASH", "DT_HASH chain does not terminate"));
            }
            steps = steps.saturating_add(1);
            let base = to_usize(u64::from(idx), "symbol index")?.saturating_mul(ELF64_SYM_SIZE);
            if dynstr_name(dynstr, read_u32_le(dynsym, base)?)? == name {
                return Ok(Some(idx));
            }
            idx = self.word(u64::from(self.nbucket).saturating_add(u64::from(idx)))?;
        }
        Ok(None)
    }
}

/// The executable `PT_LOAD`'s address range and file bytes.
struct ExecSegment<'a> {
    start: u64,
    end: u64,
    bytes: &'a [u8],
}

fn exec_segment<'a>(elf: &'a [u8], loads: &[LoadSegment]) -> Result<ExecSegment<'a>, EmbedError> {
    let mut exec_segments = loads.iter().filter(|seg| seg.executable);
    let (Some(exec), None) = (exec_segments.next(), exec_segments.next()) else {
        return Err(err("E_EMBED_NPKG_UNVERIFIED_EXEC_BYTES", "expected exactly 1 PF_X PT_LOAD segment"));
    };
    let end = exec
        .vaddr
        .checked_add(exec.filesz)
        .ok_or_else(|| err("E_EMBED_ELF_PHDR", "PF_X PT_LOAD end overflows"))?;
    let start = to_usize(exec.file_off, "PF_X offset")?;
    let bytes = start
        .checked_add(to_usize(exec.filesz, "PF_X size")?)
        .and_then(|stop| elf.get(start..stop))
        .ok_or_else(|| err("E_EMBED_ELF_PHDR", "PF_X PT_LOAD is outside the file"))?;
    Ok(ExecSegment {
        start: exec.vaddr,
        end,
        bytes,
    })
}

/// Require the functions the ELF exports through `PT_DYNAMIC` to be exactly `expected`.
pub(crate) fn verify_dynamic_exports(
    elf: &[u8],
    expected: &[ExpectedExport<'_>],
    max_symbol_bytes: usize,
) -> Result<(), EmbedError> {
    let mut exports = read_dynamic_exports(elf, max_symbol_bytes)?;
    for want in expected {
        match exports.remove(want.name) {
            Some((vaddr, size)) if vaddr == want.vaddr && size == want.size => {}
            Some((vaddr, size)) => {
                return Err(err(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!(
                        "symbol `{}` is at 0x{:x} (+{}) per the .npkg but 0x{vaddr:x} (+{size}) per the ELF's dynamic symbol table",
                        want.name, want.vaddr, want.size
                    ),
                ));
            }
            None => {
                return Err(err(
                    "E_EMBED_NPKG_SYMBOL_FORGED",
                    format!("symbol `{}` is not exported by the ELF's dynamic symbol table", want.name),
                ));
            }
        }
    }
    if let Some(extra) = exports.keys().next() {
        return Err(err(
            "E_EMBED_NPKG_SYMBOL_FORGED",
            format!("the ELF exports `{extra}`, which the .npkg symbol table does not list"),
        ));
    }
    Ok(())
}

/// For a single-function boundary `.so`: `fn_name` must be the ELF's only exported function.
/// Returns its address and its bytes in the executable segment.
pub(crate) fn sole_export_text(
    elf: &[u8],
    fn_name: &str,
    max_symbol_bytes: usize,
) -> Result<(u64, Vec<u8>), EmbedError> {
    let exports = read_dynamic_exports(elf, max_symbol_bytes)?;
    let mut names = exports.keys();
    let (Some(only), None) = (names.next(), names.next()) else {
        return Err(err(
            "E_EMBED_SYMBOL_EXTRACT",
            format!("boundary .so must export exactly one function, found {}", exports.len()),
        ));
    };
    if only != fn_name {
        return Err(err(
            "E_EMBED_SYMBOL_EXTRACT",
            format!("boundary .so exports `{only}`, not `{fn_name}`"),
        ));
    }
    let &(vaddr, size) = exports
        .get(fn_name)
        .ok_or_else(|| err("E_EMBED_SYMBOL_EXTRACT", format!("`{fn_name}` is not exported")))?;
    let (loads, _) = read_program_headers(elf)?;
    let exec = exec_segment(elf, &loads)?;
    let start = to_usize(vaddr.saturating_sub(exec.start), "symbol offset")?;
    let bytes = start
        .checked_add(to_usize(size, "symbol size")?)
        .and_then(|stop| exec.bytes.get(start..stop))
        .ok_or_else(|| {
            err("E_EMBED_SYMBOL_EXTRACT", format!("`{fn_name}` is outside the executable segment"))
        })?;
    Ok((vaddr, bytes.to_vec()))
}

/// The functions the ELF exports through `PT_DYNAMIC`, as `name -> (address, size)`, after
/// checking the loader tables and every dynamic symbol.
fn read_dynamic_exports(
    elf: &[u8],
    max_symbol_bytes: usize,
) -> Result<BTreeMap<String, (u64, u64)>, EmbedError> {
    let max_symbol_bytes = u64::try_from(max_symbol_bytes).unwrap_or(u64::MAX);
    let (loads, dynamic) = read_program_headers(elf)?;
    let ExecSegment {
        start: exec_start,
        end: exec_end,
        bytes: _,
    } = exec_segment(elf, &loads)?;

    let DynamicTables {
        hash,
        strtab,
        strsz,
        symtab,
        soname,
    } = read_dynamic_tables(elf, dynamic)?;
    let dynstr = mapped(elf, &loads, strtab, strsz, "DT_STRTAB")?;
    if dynstr.first() != Some(&0) {
        return Err(err("E_EMBED_ELF_DYNSYM", "DT_STRTAB must start with NUL"));
    }
    if let Some(offset) = soname {
        let offset = u32::try_from(offset)
            .map_err(|_| err("E_EMBED_ELF_DYNSYM", "DT_SONAME is out of range"))?;
        dynstr_name(dynstr, offset)?;
    }

    let header = mapped(elf, &loads, hash, 8, "DT_HASH")?;
    let nbucket = read_u32_le(header, 0)?;
    let nchain = read_u32_le(header, 4)?;
    if !(1..=MAX_DYNSYM_ENTRIES).contains(&nbucket) || !(2..=MAX_DYNSYM_ENTRIES).contains(&nchain) {
        return Err(err(
            "E_EMBED_ELF_DYNSYM_HASH",
            format!("invalid DT_HASH nbucket={nbucket} nchain={nchain}"),
        ));
    }
    let words = u64::from(nbucket).saturating_add(u64::from(nchain));
    let table = mapped(elf, &loads, hash, words.saturating_add(2).saturating_mul(4), "DT_HASH")?;
    let hash_table = SysvHash { table, nbucket, nchain };
    for index in 0..words {
        let entry = hash_table.word(index)?;
        if entry >= nchain {
            return Err(err(
                "E_EMBED_ELF_DYNSYM_HASH",
                format!("DT_HASH entry {index} names symbol {entry}, past nchain={nchain}"),
            ));
        }
    }
    let dynsym_len = u64::from(nchain).saturating_mul(24);
    let dynsym = mapped(elf, &loads, symtab, dynsym_len, "DT_SYMTAB")?;
    if dynsym.iter().take(ELF64_SYM_SIZE).any(|&b| b != 0) {
        return Err(err("E_EMBED_ELF_DYNSYM", "symbol 0 (STN_UNDEF) must be all zero"));
    }

    let mut names: BTreeSet<&str> = BTreeSet::new();
    let mut exports: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for idx in 1..nchain {
        let base = to_usize(u64::from(idx), "symbol index")?.saturating_mul(ELF64_SYM_SIZE);
        let st_name = read_u32_le(dynsym, base)?;
        let st_info = read_u16_le(dynsym, base.saturating_add(4))?.to_le_bytes();
        let (bind, kind, visibility) = (st_info[0] >> 4, st_info[0] & 0xf, st_info[1] & 0x3);
        let st_shndx = read_u16_le(dynsym, base.saturating_add(6))?;
        let st_value = read_u64_le(dynsym, base.saturating_add(8))?;
        let st_size = read_u64_le(dynsym, base.saturating_add(16))?;
        let name = dynstr_name(dynstr, st_name)?;
        if kind == STT_GNU_IFUNC {
            return Err(err("E_EMBED_ELF_DYNSYM", format!("`{name}` is an STT_GNU_IFUNC symbol")));
        }
        if st_shndx == SHN_UNDEF || st_shndx >= SHN_LORESERVE {
            return Err(err(
                "E_EMBED_ELF_DYNSYM",
                format!("`{name}` is undefined or not section-relative (st_shndx=0x{st_shndx:x})"),
            ));
        }
        if !name.is_empty() && !names.insert(name) {
            return Err(err("E_EMBED_ELF_DYNSYM", format!("symbol name `{name}` appears twice")));
        }
        if kind != STT_FUNC {
            if (exec_start..exec_end).contains(&st_value) {
                return Err(err(
                    "E_EMBED_ELF_DYNSYM",
                    format!("non-function symbol `{name}` points into the executable segment"),
                ));
            }
            continue;
        }
        if bind != STB_GLOBAL || visibility != STV_DEFAULT || name.is_empty() {
            return Err(err(
                "E_EMBED_ELF_DYNSYM",
                format!("function `{name}` must be a named, global, default-visibility export"),
            ));
        }
        let in_bounds = st_value
            .checked_add(st_size)
            .is_some_and(|end| st_value >= exec_start && end <= exec_end);
        if st_size == 0 || st_size > max_symbol_bytes || !in_bounds {
            return Err(err(
                "E_EMBED_ELF_DYNSYM",
                format!("function `{name}` [0x{st_value:x}, +{st_size}) is empty, too large, or outside the executable segment"),
            ));
        }
        if hash_table.lookup(dynsym, dynstr, name)? != Some(idx) {
            return Err(err(
                "E_EMBED_ELF_DYNSYM_HASH",
                format!("a DT_HASH lookup of `{name}` does not reach its symbol table entry"),
            ));
        }
        exports.insert(name.to_string(), (st_value, st_size));
    }

    Ok(exports)
}
