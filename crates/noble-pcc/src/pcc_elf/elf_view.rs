use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, ElfRes, PccElfError};
use noble_pcc_elf_core::elf64_loader::{
    elf_gnu_hash, elf_sysv_hash, find_containing_pt_load, parse_elf64_header as core_parse_ehdr,
    validate_pt_load_geometry, ElfCoreError, PtLoadEntry, ELF64_PHENTSIZE, EM_X86_64, ET_DYN,
    ET_EXEC, EV_CURRENT, PAGE_SIZE as ELF_PAGE_SIZE, PF_R, PF_W, PF_X, PN_XNUM, PT_DYNAMIC,
    PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS, SHT_DYNAMIC, SHT_REL, SHT_RELA, SHT_RELR,
};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use std::collections::{btree_map::Entry, BTreeMap};
pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const ELF64_SHDR_MIN_SIZE: usize = 64;
pub const SHT_NOTE: u32 = 7;
pub const SHN_LORESERVE: u16 = 0xff00;
pub const SHN_XINDEX: u16 = 0xffff;
const PHENT: usize = ELF64_PHENTSIZE as usize;
const SYM_SZ: usize = 24;
const RELA_SZ: usize = 24;
const REL_SZ: usize = 16;
const DYN_SZ: usize = 16;
const PAGE_MASK: u64 = ELF_PAGE_SIZE - 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;
const SHT_SYMTAB_SHNDX: u32 = 18;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;
const STV_PROTECTED: u8 = 3;
const LVM: &str = "E_PCC_LOADER_VIEW_MISMATCH";
const E_NOT_ELF: &str = "E_PCC_NOT_ELF64";
const E_SYM_INV: &str = "E_PCC_SYMTAB_INVALID";
const E_BAD_HASH: &str = "E_PCC_ELF_BAD_DYNSYM_HASH";
const E_HASH_EXT: &str = "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH";
const E_HASH_MIS: &str = "E_PCC_ELF_HASH_LOOKUP_MISMATCH";
const E_REL_STR: &str = "E_PCC_ELF_BAD_RELOC_STRIDE";
const E_SYM_STR: &str = "E_PCC_ELF_BAD_SYM_STRIDE";
const E_DYNSTR_EXT: &str = "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH";
const E_META_RD: &str = "E_PCC_ELF_METADATA_NOT_READABLE";
const E_IFUNC: &str = "E_PCC_ELF_IFUNC_FORBIDDEN";
const E_SYSV_CYC: &str = "E_PCC_ELF_SYSV_HASH_CYCLE";
const E_STRTAB: &str = "E_PCC_STRTAB_MISSING";
const E_DYNSYM: &str = "E_PCC_DYNSYM_MISSING";
const E_RELR: &str = "E_PCC_RELR_FORBIDDEN";
const E_DUP_TAG: &str = "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG";
const E_BAD_RELAC: &str = "E_PCC_ELF_BAD_RELACOUNT";
const E_BAD_RELC: &str = "E_PCC_ELF_BAD_RELCOUNT";
macro_rules! rd {
    (u16, $b:expr, $o:expr, $c:expr, $m:expr) => {
        read_u16_le($b, $o).ok_or_else(|| elf_err($c, $m))?
    };
    (u32, $b:expr, $o:expr, $c:expr, $m:expr) => {
        read_u32_le($b, $o).ok_or_else(|| elf_err($c, $m))?
    };
    (u64, $b:expr, $o:expr, $c:expr, $m:expr) => {
        read_u64_le($b, $o).ok_or_else(|| elf_err($c, $m))?
    };
}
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
    pub symtab_shndx_by_symtab: BTreeMap<usize, usize>,
}
#[derive(Clone, Copy)]
struct RawSym {
    nm: usize,
    info: u8,
    other: u8,
    shndx: u16,
    val: u64,
    sz: u64,
}
#[derive(Clone, Copy)]
struct ResolvedSym {
    idx: usize,
    sec: usize,
    r: RawSym,
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Span(u64, u64);
impl Span {
    fn new(s: u64, e: u64) -> Option<Self> {
        (s < e).then_some(Self(s, e))
    }
    fn from_len(s: u64, l: u64) -> ElfRes<Option<Self>> {
        (l > 0)
            .then(|| Ok(Self(s, ovf(s.checked_add(l), LVM)?)))
            .transpose()
    }
    fn contains(self, o: Self) -> bool {
        o.0 >= self.0 && o.1 <= self.1
    }
    fn overlaps(self, o: Self) -> bool {
        self.0 < o.1 && self.1 > o.0
    }
}
fn ovf(v: Option<u64>, c: &str) -> ElfRes<u64> {
    v.ok_or_else(|| elf_err(c, "ovf"))
}
fn woff(base: usize, idx: usize, stride: usize, c: &str, m: &str) -> ElfRes<usize> {
    idx.checked_mul(stride)
        .and_then(|d| base.checked_add(d))
        .ok_or_else(|| elf_err(c, m))
}
fn to_usize(v: u64, c: &str, m: &str) -> ElfRes<usize> {
    usize::try_from(v).map_err(|_| elf_err(c, m))
}
fn rd32_at(d: &[u8], b: usize, i: usize, c: &str, m: &str) -> ElfRes<u32> {
    Ok(rd!(u32, d, woff(b, i, 4, c, m)?, c, m))
}
fn u64_slice<'a>(b: &'a [u8], off: u64, len: u64, c: &str, ctx: &str) -> ElfRes<&'a [u8]> {
    let (s, sz) = (to_usize(off, c, ctx)?, to_usize(len, c, ctx)?);
    b.get(
        s..s.checked_add(sz)
            .ok_or_else(|| elf_err(c, format!("{ctx} ovf")))?,
    )
    .ok_or_else(|| elf_err(c, format!("{ctx} OOB")))
}
fn read_sym(d: &[u8], b: usize) -> ElfRes<RawSym> {
    Ok(RawSym {
        nm: rd!(u32, d, b, E_SYM_INV, "st_name") as usize,
        info: *d.get(b + 4).ok_or_else(|| elf_err(E_SYM_INV, "st_info"))?,
        other: *d.get(b + 5).ok_or_else(|| elf_err(E_SYM_INV, "st_other"))?,
        shndx: rd!(u16, d, b + 6, E_SYM_INV, "st_shndx"),
        val: rd!(u64, d, b + 8, E_SYM_INV, "st_value"),
        sz: rd!(u64, d, b + 16, E_SYM_INV, "st_size"),
    })
}
struct Strtab<'a> {
    len: usize,
    segs: Vec<(usize, &'a str)>,
    slots: Vec<usize>,
}
impl<'a> Strtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let (mut segs, mut slots, mut start) = (
            Vec::with_capacity(raw.len().min(64)),
            vec![usize::MAX; raw.len()],
            0usize,
        );
        while let Some(rel) = raw[start..].iter().position(|&b| b == 0) {
            let (nul, mut cur) = (start + rel, start);
            while let Err(e) = std::str::from_utf8(&raw[cur..nul]) {
                cur += e.valid_up_to() + e.error_len().unwrap_or(nul - cur - e.valid_up_to());
            }
            let id = segs.len();
            segs.push((cur, std::str::from_utf8(&raw[cur..nul]).unwrap_or("")));
            for (r, sl) in slots[cur..=nul].iter_mut().enumerate() {
                if cur + r == nul || (raw[cur + r] & 0xc0) != 0x80 {
                    *sl = id;
                }
            }
            start = nul + 1;
        }
        Self {
            len: raw.len(),
            segs,
            slots,
        }
    }
    fn opt(&self, off: usize) -> Option<&'a str> {
        self.slots
            .get(off)
            .copied()
            .filter(|&id| id != usize::MAX)
            .and_then(|id| self.segs[id].1.get(off - self.segs[id].0..))
    }
    fn req(&self, off: usize, i: usize, lbl: &str) -> ElfRes<&'a str> {
        self.opt(off).ok_or_else(|| {
            elf_err(
                "E_PCC_ELF_INVALID_DYNSTR_NAME",
                format!("{lbl}[{i}] st_name=0x{off:x} invalid ({} B)", self.len),
            )
        })
    }
}
struct Budget {
    used: usize,
    max: usize,
    code: &'static str,
    unit: &'static str,
}
impl Budget {
    fn new(max: usize, code: &'static str, unit: &'static str) -> Self {
        Self {
            used: 0,
            max,
            code,
            unit,
        }
    }
    fn symtab(file_len: usize) -> Self {
        Self::new(
            file_len / SYM_SZ,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
            "symbols",
        )
    }
    fn reloc(file_len: usize) -> Self {
        Self::new(
            file_len.saturating_mul(2),
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
            "relocs",
        )
    }
    fn charge(&mut self, n: usize, lbl: &str) -> ElfRes<()> {
        self.used = self
            .used
            .checked_add(n)
            .filter(|&v| v <= self.max)
            .ok_or_else(|| {
                elf_err(
                    self.code,
                    format!("{} > {} in `{lbl}`", self.unit, self.max),
                )
            })?;
        Ok(())
    }
}
struct StrtabCache<'a> {
    map: BTreeMap<(usize, usize), Strtab<'a>>,
    budget: Budget,
}
impl<'a> StrtabCache<'a> {
    fn new(max: usize) -> Self {
        Self {
            map: BTreeMap::new(),
            budget: Budget::new(max, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED", "strtab"),
        }
    }
    fn span(sh: &Elf64ShdrFull<'_>) -> (usize, usize) {
        if sh.data.is_empty() {
            (0, 0)
        } else {
            (sh.sh_offset as usize, sh.data.len())
        }
    }
    fn insert(&mut self, sh: &Elf64ShdrFull<'a>, st: Strtab<'a>) -> ElfRes<()> {
        if let Entry::Vacant(v) = self.map.entry(Self::span(sh)) {
            self.budget.charge(st.len, sh.name)?;
            v.insert(st);
        }
        Ok(())
    }
    fn get(&mut self, elf: &Elf64Parsed<'a>, idx: usize, lbl: &str) -> ElfRes<&Strtab<'a>> {
        let st = elf
            .sections
            .get(idx)
            .filter(|s| s.sh_type == SHT_STRTAB)
            .ok_or_else(|| elf_err(E_STRTAB, format!("{lbl} bad sh_link {idx}")))?;
        let sp = Self::span(st);
        Ok(match self.map.entry(sp) {
            Entry::Occupied(o) => o.into_mut(),
            Entry::Vacant(v) => {
                self.budget.charge(sp.1, st.name)?;
                v.insert(Strtab::new(st.data))
            }
        })
    }
}
fn map_hdr_core_err(e: ElfCoreError) -> PccElfError {
    let code = match e {
        ElfCoreError::BadVersion => "E_PCC_ELF_BAD_VERSION",
        ElfCoreError::BadMachine => "E_PCC_UNSUPPORTED_ARCH",
        ElfCoreError::ExtendedPhnum => "E_PCC_ELF_PN_XNUM_FORBIDDEN",
        _ => E_NOT_ELF,
    };
    elf_err(code, format!("ELF64: {e:?}"))
}
fn ext_sh0_u32(bytes: &[u8], shoff: usize, raw: u16, sent: u16, off: usize) -> ElfRes<usize> {
    if raw == sent {
        Ok(rd!(u32, bytes, shoff + off, E_NOT_ELF, "sh0") as usize)
    } else {
        Ok(usize::from(raw))
    }
}
fn parse_phdrs(
    bytes: &[u8],
    phoff_u64: u64,
    phent: usize,
    phnum: usize,
) -> ElfRes<(Vec<Elf64Phdr>, u64)> {
    if phnum == 0 {
        return Ok((Vec::new(), 0));
    }
    ensure_elf!(phoff_u64 != 0 && phent == PHENT, E_NOT_ELF, "bad phdr");
    let phoff = to_usize(phoff_u64, E_NOT_ELF, "phoff")?;
    let ph_bytes = phnum
        .checked_mul(PHENT)
        .ok_or_else(|| elf_err(E_NOT_ELF, "phdr ovf"))?;
    ensure_elf!(
        phoff
            .checked_add(ph_bytes)
            .is_some_and(|e| e <= bytes.len()),
        E_NOT_ELF,
        "phdr OOB"
    );
    let r32 = |o| read_u32_le(bytes, o).ok_or_else(|| elf_err(E_NOT_ELF, "ph"));
    let r64 = |o| read_u64_le(bytes, o).ok_or_else(|| elf_err(E_NOT_ELF, "ph"));
    let phdrs = (0..phnum)
        .map(|i| {
            let b = phoff + i * PHENT;
            let ph = Elf64Phdr {
                p_type: r32(b)?,
                p_flags: r32(b + 4)?,
                p_offset: r64(b + 8)?,
                p_vaddr: r64(b + 16)?,
                p_paddr: r64(b + 24)?,
                p_filesz: r64(b + 32)?,
                p_memsz: r64(b + 40)?,
                p_align: r64(b + 48)?,
            };
            if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 {
                let _ = u64_slice(bytes, ph.p_offset, ph.p_filesz, E_NOT_ELF, "phdr")?;
            }
            Ok(ph)
        })
        .collect::<ElfRes<Vec<_>>>()?;
    Ok((phdrs, ph_bytes as u64))
}
pub fn parse_elf64_full(bytes: &[u8]) -> ElfRes<Elf64Parsed<'_>> {
    ensure_elf!(
        bytes.len() >= ELF64_EHDR_SIZE
            && bytes[0..4] == ELF_MAGIC
            && bytes[4] == ELFCLASS64
            && bytes[5] == ELFDATA2LSB,
        E_NOT_ELF,
        "invalid ELF64"
    );
    let r16 = |o| read_u16_le(bytes, o).ok_or_else(|| elf_err(E_NOT_ELF, "eh"));
    let r32 = |o| read_u32_le(bytes, o).ok_or_else(|| elf_err(E_NOT_ELF, "eh"));
    let r64 = |o| read_u64_le(bytes, o).ok_or_else(|| elf_err(E_NOT_ELF, "eh"));
    ensure_elf!(
        bytes[6] == EV_CURRENT && r32(20)? == u32::from(EV_CURRENT),
        "E_PCC_ELF_BAD_VERSION",
        "bad ELF version"
    );
    let (e_type, e_machine, phoff_u64, shoff_u64, phent, phnum_raw, shent, shnum_raw, shstr_raw) = (
        r16(16)?,
        r16(18)?,
        r64(32)?,
        r64(40)?,
        r16(54)? as usize,
        r16(56)?,
        r16(58)? as usize,
        r16(60)?,
        r16(62)?,
    );
    if matches!(e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(
            phnum_raw != PN_XNUM,
            "E_PCC_ELF_PN_XNUM_FORBIDDEN",
            "PN_XNUM"
        );
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_ehdr(bytes).map_err(map_hdr_core_err)?;
        }
    }
    ensure_elf!(
        shoff_u64 != 0 && shent >= ELF64_SHDR_MIN_SIZE,
        E_NOT_ELF,
        "bad shdr"
    );
    let shoff = to_usize(shoff_u64, E_NOT_ELF, "shoff")?;
    let (shnum, shstrndx, phnum) = (
        if shnum_raw == 0 {
            to_usize(r64(shoff + 32)?, E_NOT_ELF, "ext shnum")?
        } else {
            usize::from(shnum_raw)
        },
        ext_sh0_u32(bytes, shoff, shstr_raw, SHN_XINDEX, 40)?,
        ext_sh0_u32(bytes, shoff, phnum_raw, PN_XNUM, 44)?,
    );
    ensure_elf!(
        shnum != 0
            && woff(shoff, shnum, shent, E_NOT_ELF, "shdr")? <= bytes.len()
            && shstrndx < shnum,
        E_NOT_ELF,
        "shdr OOB"
    );
    let (phdrs, phdr_table_bytes) = parse_phdrs(bytes, phoff_u64, phent, phnum)?;
    let shstr_hdr = shoff + shstrndx * shent;
    let shstrtab = Strtab::new(u64_slice(
        bytes,
        r64(shstr_hdr + 24)?,
        r64(shstr_hdr + 32)?,
        E_NOT_ELF,
        ".shstrtab",
    )?);
    let (mut sections, mut symtab_shndx_by_symtab) = (Vec::with_capacity(shnum), BTreeMap::new());
    for index in 0..shnum {
        let b = shoff + index * shent;
        let (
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
        ) = (
            r32(b)?,
            r32(b + 4)?,
            r64(b + 8)?,
            r64(b + 16)?,
            r64(b + 24)?,
            r64(b + 32)?,
            r32(b + 40)?,
            r32(b + 44)?,
            r64(b + 48)?,
            r64(b + 56)?,
        );
        let name = shstrtab.opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            u64_slice(bytes, sh_offset, sh_size, E_NOT_ELF, name)?
        };
        ensure_elf!(
            sh_type != SHT_SYMTAB_SHNDX
                || symtab_shndx_by_symtab
                    .insert(sh_link as usize, index)
                    .is_none(),
            E_SYM_INV,
            "dup SHT_SYMTAB_SHNDX"
        );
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
        file_len: bytes.len(),
        e_type,
        e_machine,
        e_phoff: phoff_u64,
        phdr_table_bytes,
        e_shentsize: shent,
        e_shstrndx: shstrndx,
        phdrs,
        sections,
        symtab_shndx_by_symtab,
    })
}
fn scan_dynamic_entries(dyn_bytes: &[u8]) -> ElfRes<[Option<u64>; 14]> {
    ensure_elf!(
        dyn_bytes.len() >= DYN_SZ && dyn_bytes.len().is_multiple_of(DYN_SZ),
        LVM,
        "bad PT_DYNAMIC size"
    );
    let (mut t, mut saw_null) = ([None::<u64>; 14], false);
    for ch in dyn_bytes.chunks_exact(DYN_SZ) {
        let (tag, val) = (
            rd!(u64, ch, 0, LVM, "d_tag") as i64,
            rd!(u64, ch, 8, LVM, "d_val"),
        );
        if tag == 0 {
            saw_null = true;
            break;
        }
        let slot = match tag {
            1 => bail_elf!("E_PCC_DT_NEEDED_FORBIDDEN", "DT_NEEDED"),
            0x7fff_ffff | 0x7fff_fffd | 0x6fff_fefc | 0x6fff_fefb => {
                bail_elf!("E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP", "dep 0x{tag:x}")
            }
            22 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "DT_TEXTREL"),
            30 if (val & 4) != 0 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "DF_TEXTREL"),
            12 | 25 | 27 | 32 | 33 => bail_elf!("E_PCC_UNVERIFIED_INIT_ARRAY", "init {tag}"),
            13 | 26 | 28 => bail_elf!("E_PCC_UNVERIFIED_FINI_ARRAY", "fini {tag}"),
            35..=37 => bail_elf!(E_RELR, "RELR {tag}"),
            2 | 3 | 20 | 23 | 24 => bail_elf!("E_PCC_ELF_FORBIDDEN_PLT_GOT", "PLT/GOT {tag}"),
            0x6fff_fff0 | 0x6fff_fffc..=0x6fff_ffff => {
                bail_elf!("E_PCC_ELF_UNSUPPORTED_VERSION_META", "ver 0x{tag:x}")
            }
            4 => 0,
            0x6fff_fef5 => 1,
            6 => 2,
            5 => 3,
            10 => 4,
            11 => {
                ensure_elf!(val == SYM_SZ as u64, E_SYM_STR, "DT_SYMENT");
                5
            }
            7 => 6,
            8 => 7,
            9 => {
                ensure_elf!(val == RELA_SZ as u64, E_REL_STR, "DT_RELAENT");
                8
            }
            0x6fff_fff9 => 9,
            17 => 10,
            18 => 11,
            19 => {
                ensure_elf!(val == REL_SZ as u64, E_REL_STR, "DT_RELENT");
                12
            }
            0x6fff_fffa => 13,
            o => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "tag 0x{o:x}"),
        };
        let dc = match slot {
            0 | 1 => E_BAD_HASH,
            9 => E_BAD_RELAC,
            13 => E_BAD_RELC,
            _ => E_DUP_TAG,
        };
        ensure_elf!(t[slot].replace(val).is_none(), dc, "dup tag 0x{tag:x}");
    }
    ensure_elf!(
        saw_null,
        "E_PCC_ELF_DYNAMIC_UNTERMINATED",
        "missing DT_NULL"
    );
    if t[2].is_some() {
        ensure_elf!(t[5].is_some(), "E_PCC_ELF_MISSING_DT_SYMENT", "DT_SYMENT");
        ensure_elf!(
            t[0].is_some() || t[1].is_some(),
            "E_PCC_ELF_MISSING_DYNSYM_HASH",
            "hash"
        );
        ensure_elf!(t[3].is_some(), LVM, "DT_STRTAB");
        ensure_elf!(t[4].is_some_and(|s| s > 0), E_DYNSTR_EXT, "DT_STRSZ");
    }
    for (i, abi, ce) in [
        (6usize, RELA_SZ as u64, E_BAD_RELAC),
        (10, REL_SZ as u64, E_BAD_RELC),
    ] {
        let (a, s, e, c) = (t[i], t[i + 1], t[i + 2], t[i + 3]);
        if let Some(n) = c {
            ensure_elf!(
                a.is_some() && s.is_some_and(|r| n.checked_mul(abi).is_some_and(|p| p <= r)),
                ce,
                "bad reloc count"
            );
        }
        if a.is_some() || s.is_some() || e.is_some() || c.is_some() {
            ensure_elf!(
                a.is_some() && s.is_some() && e.is_some(),
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
                "incomplete reloc group"
            );
            ensure_elf!(e == Some(abi), E_REL_STR, "bad reloc stride");
        }
    }
    Ok(t)
}
fn symtab_count(sh: &Elf64ShdrFull<'_>, lbl: &str) -> ElfRes<usize> {
    ensure_elf!(
        to_usize(sh.sh_entsize, E_SYM_STR, lbl)? == SYM_SZ && sh.data.len().is_multiple_of(SYM_SZ),
        E_SYM_STR,
        "bad {lbl} stride"
    );
    Ok(sh.data.len() / SYM_SZ)
}
fn is_glibc_exportable(r: RawSym) -> bool {
    r.shndx != 0
        && r.val != 0
        && matches!(r.info >> 4, STB_GLOBAL | STB_WEAK)
        && matches!(r.other & 3, STV_DEFAULT | STV_PROTECTED)
}
fn check_exported_func(sym: ResolvedSym, fn_name: &str, lbl: &str, loaded: bool) -> ElfRes<()> {
    let (r, bind, ty, vis) = (sym.r, sym.r.info >> 4, sym.r.info & 0xf, sym.r.other & 3);
    if loaded && !is_glibc_exportable(r) {
        ensure_elf!(
            !(r.val == 0
                && bind == STB_GLOBAL
                && ty == STT_FUNC
                && vis == STV_DEFAULT
                && r.shndx != 0),
            "E_PCC_ELF_SYMBOL_ZERO_VADDR",
            "`{fn_name}` zero vaddr"
        );
        bail_elf!(
            "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
            "`{fn_name}` in {lbl} not exportable"
        );
    }
    ensure_elf!(
        bind == STB_GLOBAL && ty == STT_FUNC && vis == STV_DEFAULT,
        "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
        "`{fn_name}` in {lbl} not global func"
    );
    Ok(())
}
enum StrtabMode<'b, 'a> {
    Strict(&'b Strtab<'a>),
    Cached(&'b mut StrtabCache<'a>),
}
fn find_sym<'a>(
    elf: &Elf64Parsed<'a>,
    st: &Elf64ShdrFull<'a>,
    fn_name: &str,
    lbl: &str,
    mode: StrtabMode<'_, 'a>,
    budget: &mut Budget,
) -> ElfRes<Option<ResolvedSym>> {
    let (count, shndx_tbl) = (
        symtab_count(st, lbl)?,
        elf.symtab_shndx_by_symtab
            .get(&st.index)
            .and_then(|&i| elf.sections.get(i)),
    );
    budget.charge(count, lbl)?;
    let (strict, stab) = match mode {
        StrtabMode::Strict(d) => (true, d),
        StrtabMode::Cached(c) => (false, c.get(elf, st.sh_link as usize, lbl)?),
    };
    let (mut hits, mut out) = (0usize, None);
    for idx in 0..count {
        let r = read_sym(st.data, idx * SYM_SZ)?;
        let nm = if strict {
            Some(stab.req(r.nm, idx, lbl)?)
        } else {
            stab.opt(r.nm)
        };
        ensure_elf!(
            (r.info & 0xf) != STT_GNU_IFUNC,
            if nm == Some(fn_name) {
                "E_PCC_IFUNC_FORBIDDEN"
            } else {
                E_IFUNC
            },
            "IFUNC in {lbl}[{idx}]"
        );
        if nm != Some(fn_name) {
            continue;
        }
        hits += 1;
        ensure_elf!(hits <= 1, "E_PCC_DUPLICATE_SYMBOL", "dup `{fn_name}`");
        ensure_elf!(
            (r.info >> 4) != STB_WEAK,
            "E_PCC_WEAK_SYMBOL_FORBIDDEN",
            "weak `{fn_name}`"
        );
        if r.shndx == 0 {
            continue;
        }
        let sec = if r.shndx == SHN_XINDEX {
            shndx_tbl
                .and_then(|t| idx.checked_mul(4).and_then(|o| read_u32_le(t.data, o)))
                .ok_or_else(|| elf_err(E_SYM_INV, "missing SHNDX"))? as usize
        } else if r.shndx >= SHN_LORESERVE {
            bail_elf!("E_PCC_SYMBOL_INVALID_SECTION", "reserved section");
        } else {
            usize::from(r.shndx)
        };
        out = Some(ResolvedSym { idx, sec, r });
    }
    Ok(out)
}
fn scan_other_ifuncs<'a>(
    elf: &Elf64Parsed<'a>,
    skip: usize,
    inc_symtab: bool,
    budget: &mut Budget,
) -> ElfRes<()> {
    for st in elf.sections.iter().filter(|s| {
        s.index != skip && (s.sh_type == SHT_DYNSYM || (inc_symtab && s.sh_type == SHT_SYMTAB))
    }) {
        let c = symtab_count(st, st.name)?;
        budget.charge(c, st.name)?;
        for i in 0..c {
            ensure_elf!(
                (read_sym(st.data, i * SYM_SZ)?.info & 0xf) != STT_GNU_IFUNC,
                E_IFUNC,
                "IFUNC in `{}`[{i}]",
                st.name
            );
        }
    }
    Ok(())
}
#[derive(Clone, Copy)]
struct MappedView<'a> {
    elf: &'a [u8],
    loads: &'a [PtLoadEntry],
}
impl<'a> MappedView<'a> {
    fn slice(self, va: u64, sz: u64, lbl: &str, unm: &str) -> ElfRes<&'a [u8]> {
        let from = |s: &PtLoadEntry| -> Option<&'a [u8]> {
            (va >= s.p_vaddr && va.checked_add(sz)? <= s.p_vaddr.checked_add(s.p_filesz)?)
                .then(|| {
                    usize::try_from(s.p_offset.checked_add(va - s.p_vaddr)?)
                        .ok()
                        .and_then(|o| self.elf.get(o..o.checked_add(usize::try_from(sz).ok()?)?))
                })
                .flatten()
        };
        if sz == 0 {
            for s in self.loads {
                if let Some(sl) = from(s) {
                    ensure_elf!((s.p_flags & PF_R) != 0, E_META_RD, "{lbl} !PF_R");
                    return Ok(sl);
                }
            }
            return Err(elf_err(unm, format!("{lbl} unmapped")));
        }
        match find_containing_pt_load(self.loads, va, sz, PF_R, 0) {
            Ok(i) => from(&self.loads[i]).ok_or_else(|| elf_err(unm, format!("{lbl} > filesz"))),
            Err(ElfCoreError::SegmentFlagsMismatch)
                if find_containing_pt_load(self.loads, va, sz, 0, 0)
                    .ok()
                    .and_then(|i| from(&self.loads[i]))
                    .is_some() =>
            {
                bail_elf!(E_META_RD, "{lbl} !PF_R")
            }
            Err(_) => Err(elf_err(unm, format!("{lbl} unmapped"))),
        }
    }
}
fn hash_sym_eq(
    dynsym: &Elf64ShdrFull<'_>,
    dynstr: &Strtab<'_>,
    cur: usize,
    fn_name: &str,
) -> ElfRes<bool> {
    let r = read_sym(
        dynsym.data,
        cur.checked_mul(SYM_SZ)
            .ok_or_else(|| elf_err(E_SYM_INV, "sym idx"))?,
    )?;
    Ok(is_glibc_exportable(r) && dynstr.req(r.nm, cur, ".dynsym")? == fn_name)
}
#[derive(Clone, Copy)]
struct SysvHash<'a> {
    vaddr: u64,
    len: u64,
    nb: u32,
    nc: u32,
    chains: usize,
    tbl: &'a [u8],
}
#[derive(Clone, Copy)]
struct GnuHash<'a> {
    vaddr: u64,
    len: u64,
    nb: u32,
    so: u32,
    bs: u32,
    bsh: u32,
    b_rel: usize,
    c_rel: usize,
    nsyms: u64,
    tbl: &'a [u8],
}
fn check_sysv_hash<'a>(
    mv: MappedView<'a>,
    va: u64,
    dt_sym: u64,
    nsyms: u64,
) -> ElfRes<SysvHash<'a>> {
    let hdr = mv.slice(va, 8, "DT_HASH", E_BAD_HASH)?;
    let (nb, nc) = (
        rd!(u32, hdr, 0, E_BAD_HASH, "nb"),
        rd!(u32, hdr, 4, E_BAD_HASH, "nc"),
    );
    ensure_elf!(nb != 0, E_BAD_HASH, "nb==0");
    let len = ovf(
        (u64::from(nb) + u64::from(nc))
            .checked_mul(4)
            .and_then(|v| v.checked_add(8)),
        E_BAD_HASH,
    )?;
    let (tbl, chains, mut vis) = (
        mv.slice(va, len, "DT_HASH", E_BAD_HASH)?,
        woff(8, nb as usize, 4, E_BAD_HASH, "chains")?,
        vec![false; nc as usize],
    );
    for b in 0..nb as usize {
        let i = rd32_at(tbl, 8, b, E_BAD_HASH, "b")?;
        ensure_elf!((nc == 0 && i == 0) || i < nc, E_BAD_HASH, "b OOB");
    }
    for c in 0..nc as usize {
        ensure_elf!(
            rd32_at(tbl, chains, c, E_BAD_HASH, "c")? < nc,
            E_BAD_HASH,
            "c OOB"
        );
    }
    for b in 0..nb as usize {
        let (mut cur, mut steps) = (rd32_at(tbl, 8, b, E_BAD_HASH, "b")? as usize, 0usize);
        while cur != 0 {
            ensure_elf!(!vis[cur] && steps < nc as usize, E_SYSV_CYC, "cycle");
            vis[cur] = true;
            steps += 1;
            cur = rd32_at(tbl, chains, cur, E_BAD_HASH, "c")? as usize;
        }
    }
    ensure_elf!(u64::from(nc) == nsyms, E_HASH_EXT, "nchain != dynsym");
    let _ = mv.slice(
        dt_sym,
        ovf(u64::from(nc).checked_mul(SYM_SZ as u64), E_HASH_EXT)?,
        "DT_SYMTAB",
        E_HASH_EXT,
    )?;
    Ok(SysvHash {
        vaddr: va,
        len,
        nb,
        nc,
        chains,
        tbl,
    })
}
fn check_gnu_hash<'a>(mv: MappedView<'a>, va: u64, dt_sym: u64, nsyms: u64) -> ElfRes<GnuHash<'a>> {
    let hdr = mv.slice(va, 16, "DT_GNU_HASH", E_BAD_HASH)?;
    let (nb, so, bs, bsh) = (
        rd!(u32, hdr, 0, E_BAD_HASH, "nb"),
        rd!(u32, hdr, 4, E_BAD_HASH, "so"),
        rd!(u32, hdr, 8, E_BAD_HASH, "bs"),
        rd!(u32, hdr, 12, E_BAD_HASH, "bsh"),
    );
    ensure_elf!(
        bs != 0 && bs.is_power_of_two() && bsh < 32 && nb != 0,
        E_BAD_HASH,
        "gnu hdr"
    );
    let b_u64 = ovf(
        u64::from(bs).checked_mul(8).and_then(|v| v.checked_add(16)),
        E_BAD_HASH,
    )?;
    let c_u64 = ovf(
        u64::from(nb)
            .checked_mul(4)
            .and_then(|v| b_u64.checked_add(v)),
        E_BAD_HASH,
    )?;
    let pfx = mv.slice(va, c_u64, "DT_GNU_HASH", E_BAD_HASH)?;
    ensure_elf!(u64::from(so) <= nsyms, E_HASH_EXT, "so > nsyms");
    let hashed = nsyms - u64::from(so);
    let len = ovf(
        hashed.checked_mul(4).and_then(|v| c_u64.checked_add(v)),
        E_BAD_HASH,
    )?;
    let (tbl, _, b_rel, c_rel, mut vis) = (
        mv.slice(va, len, "DT_GNU_HASH", E_HASH_EXT)?,
        mv.slice(
            dt_sym,
            ovf(nsyms.checked_mul(SYM_SZ as u64), E_HASH_EXT)?,
            "DT_SYMTAB",
            E_HASH_EXT,
        )?,
        to_usize(b_u64, E_BAD_HASH, "b")?,
        to_usize(c_u64, E_BAD_HASH, "c")?,
        vec![false; to_usize(hashed, E_BAD_HASH, "h")?],
    );
    for b in 0..nb as usize {
        let si = rd32_at(pfx, b_rel, b, E_BAD_HASH, "gb")?;
        if si == 0 {
            continue;
        }
        ensure_elf!(si >= so, E_BAD_HASH, "gb < so");
        ensure_elf!(u64::from(si) < nsyms, E_HASH_EXT, "gb >= nsyms");
        for ci in u64::from(si - so).. {
            ensure_elf!(
                u64::from(so).checked_add(ci).is_some_and(|c| c < nsyms),
                E_HASH_EXT,
                "no stop bit"
            );
            let i = to_usize(ci, E_HASH_EXT, "ci")?;
            ensure_elf!(!vis[i], E_BAD_HASH, "overlap");
            vis[i] = true;
            if (rd32_at(tbl, c_rel, i, E_HASH_EXT, "gc")? & 1) != 0 {
                break;
            }
        }
    }
    Ok(GnuHash {
        vaddr: va,
        len,
        nb,
        so,
        bs,
        bsh,
        b_rel,
        c_rel,
        nsyms,
        tbl,
    })
}
fn check_hash_lookup(
    sysv: Option<SysvHash<'_>>,
    gnu: Option<GnuHash<'_>>,
    dynsym: &Elf64ShdrFull<'_>,
    dynstr: &Strtab<'_>,
    fn_name: &str,
    exp: usize,
) -> ElfRes<()> {
    if let Some(s) = sysv {
        let mut cur = rd32_at(
            s.tbl,
            8,
            (elf_sysv_hash(fn_name.as_bytes()) % s.nb) as usize,
            E_BAD_HASH,
            "h",
        )? as usize;
        let (mut steps, mut found) = (0usize, None);
        while cur != 0 {
            ensure_elf!(
                steps < s.nc as usize && cur < s.nc as usize,
                E_SYSV_CYC,
                "cycle"
            );
            steps += 1;
            if hash_sym_eq(dynsym, dynstr, cur, fn_name)? {
                found = Some(cur);
                break;
            }
            cur = rd32_at(s.tbl, s.chains, cur, E_BAD_HASH, "c")? as usize;
        }
        ensure_elf!(found == Some(exp), E_HASH_MIS, "DT_HASH mismatch");
    }
    if let Some(g) = gnu {
        let (h, mut found) = (elf_gnu_hash(fn_name.as_bytes()), None);
        let mask = (1u64 << (h % 64)) | (1u64 << ((h >> g.bsh) % 64));
        let bloom_off = woff(
            16,
            ((h / 64) as usize) & (g.bs as usize - 1),
            8,
            E_HASH_MIS,
            "bloom",
        )?;
        if (rd!(u64, g.tbl, bloom_off, E_BAD_HASH, "bloom") & mask) == mask {
            let mut si = rd32_at(g.tbl, g.b_rel, (h % g.nb) as usize, E_BAD_HASH, "gb")?;
            while si != 0 && si >= g.so && u64::from(si) < g.nsyms {
                let cv = rd32_at(g.tbl, g.c_rel, (si - g.so) as usize, E_BAD_HASH, "gc")?;
                if (cv & !1) == (h & !1) && hash_sym_eq(dynsym, dynstr, si as usize, fn_name)? {
                    found = Some(si as usize);
                    break;
                }
                if (cv & 1) != 0 {
                    break;
                }
                let Some(next) = si.checked_add(1) else { break };
                si = next;
            }
        }
        ensure_elf!(found == Some(exp), E_HASH_MIS, "DT_GNU_HASH mismatch");
    }
    Ok(())
}
struct RelocDestPolicy {
    writable: Vec<Span>,
    protected: Vec<Span>,
}
impl RelocDestPolicy {
    fn new(mut writable: Vec<Span>, mut meta: Vec<Span>) -> Self {
        writable.sort_unstable_by_key(|s| (s.0, s.1));
        meta.sort_unstable_by_key(|s| (s.0, s.1));
        let mut protected: Vec<Span> = Vec::with_capacity(meta.len());
        for s in meta {
            if let Some(l) = protected.last_mut().filter(|l| s.0 <= l.1) {
                l.1 = l.1.max(s.1);
            } else {
                protected.push(s);
            }
        }
        Self {
            writable,
            protected,
        }
    }
    fn check(&self, sp: Span) -> ElfRes<()> {
        let i = self.writable.partition_point(|s| s.0 <= sp.0);
        ensure_elf!(
            i > 0 && self.writable[i - 1].contains(sp),
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
            "reloc !writable"
        );
        if let Some(m) = self
            .protected
            .get(self.protected.partition_point(|m| m.1 <= sp.0))
        {
            ensure_elf!(
                !m.overlaps(sp),
                "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA",
                "reloc overwrites metadata"
            );
        }
        Ok(())
    }
}
fn scan_reloc_table(
    tbl: &[u8],
    ent: usize,
    abi: usize,
    symtab: Option<&Elf64ShdrFull<'_>>,
    fn_ov: Option<(u64, u64)>,
    pol: Option<&RelocDestPolicy>,
    pfx: Option<(u64, &'static str)>,
    budget: &mut Budget,
    lbl: &str,
) -> ElfRes<()> {
    ensure_elf!(
        ent == abi && tbl.len().is_multiple_of(abi),
        E_REL_STR,
        "bad reloc stride `{lbl}`"
    );
    let pref = match pfx {
        Some((c, code)) if c > 0 => {
            let p = to_usize(c, code, lbl)?;
            ensure_elf!(p <= tbl.len() / abi, code, "count > entries");
            Some((p, code))
        }
        _ => None,
    };
    budget.charge(tbl.len(), lbl)?;
    for (i, ch) in tbl.chunks_exact(abi).enumerate() {
        let (off, info) = (
            rd!(u64, ch, 0, LVM, "r_off"),
            rd!(u64, ch, 8, LVM, "r_info"),
        );
        let (r_ty, r_sym) = (info as u32, (info >> 32) as u32);
        if let Some((p, code)) = pref {
            ensure_elf!(i >= p || r_ty == 8, code, "non-RELATIVE in prefix");
        }
        let w: u64 = match r_ty {
            37 => bail_elf!("E_PCC_ELF_RESOLVER_RELOCATION", "IRELATIVE"),
            0 => 0,
            1 | 6 | 7 | 8 | 24 => 8,
            2 | 3 | 4 | 9 | 10 | 11 | 41 | 42 => 4,
            _ => bail_elf!("E_PCC_ELF_UNSUPPORTED_RELOCATION", "reloc {r_ty}"),
        };
        if pol.is_none() && !matches!(r_ty, 0 | 8) {
            let st =
                symtab.ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_SYMBOL", "missing symtab"))?;
            ensure_elf!(
                (r_sym as usize) < symtab_count(st, st.name)?,
                "E_PCC_ELF_BAD_RELOC_SYMBOL",
                "r_sym OOB"
            );
            ensure_elf!(
                (read_sym(st.data, r_sym as usize * SYM_SZ)?.info & 0xf) != STT_GNU_IFUNC,
                "E_PCC_ELF_RESOLVER_RELOCATION",
                "IFUNC reloc"
            );
        }
        let end = ovf(off.checked_add(w), "E_PCC_ELF_RELOC_OVERFLOW")?;
        if let Some((fs, fe)) = fn_ov {
            ensure_elf!(
                !(w > 0 && off < fe && end > fs),
                "E_PCC_RELOC_IN_FUNC",
                "reloc in fn"
            );
        }
        if let Some(p) = pol {
            ensure_elf!(
                matches!(r_ty, 0 | 8) && r_sym == 0,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
                "ext dyn reloc"
            );
            if let Some(sp) = Span::new(off, end) {
                p.check(sp)?;
            }
        }
    }
    Ok(())
}
fn scan_sec_reloc(
    elf: &Elf64Parsed<'_>,
    r: &Elf64ShdrFull<'_>,
    fn_ov: Option<(u64, u64)>,
    pol: Option<&RelocDestPolicy>,
    budget: &mut Budget,
) -> ElfRes<()> {
    let abi = match r.sh_type {
        SHT_RELA => RELA_SZ,
        SHT_REL => REL_SZ,
        _ => return Ok(()),
    };
    scan_reloc_table(
        r.data,
        to_usize(r.sh_entsize, E_REL_STR, r.name)?,
        abi,
        elf.sections
            .get(r.sh_link as usize)
            .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB)),
        fn_ov,
        pol,
        None,
        budget,
        r.name,
    )
}
type SymText = ExtractedSymbolText;
pub fn extract_elf_symbol_text(elf: &[u8], fn_name: &str) -> ElfRes<SymText> {
    extract_elf_symbol_text_with_max_bytes(elf, fn_name, MAX_PCC_TEXT_BYTES)
}
pub fn extract_elf_symbol_text_with_max_bytes(elf: &[u8], f: &str, m: usize) -> ElfRes<SymText> {
    let (p, loads) = parse_and_audit_phdrs(elf, f, false)?;
    if matches!(p.e_type, ET_DYN | ET_EXEC) {
        extract_loader_view(elf, &p, &loads, f, m)
    } else {
        extract_relocatable(&p, f, m)
    }
}
fn finish_extracted(
    fn_name: &str,
    sec: &Elf64ShdrFull<'_>,
    sz: u64,
    max: usize,
    file_offset: u64,
    vaddr: u64,
    raw: &[u8],
) -> ElfRes<SymText> {
    ensure_elf!(sz != 0, "E_PCC_SYMBOL_EMPTY", "empty `{fn_name}`");
    ensure_elf!(
        sz <= max as u64,
        "E_PCC_TEXT_TOO_LARGE",
        "too large `{fn_name}`"
    );
    ensure_elf!(
        sec.sh_type != SHT_NOBITS
            && (sec.sh_flags & 4) != 0
            && (sec.name == ".text" || sec.name.starts_with(".text.")),
        "E_PCC_SYMBOL_NOT_TEXT",
        "`{fn_name}` not in .text"
    );
    let bytes = raw.to_vec();
    Ok(ExtractedSymbolText {
        fn_name: fn_name.into(),
        section_name: sec.name.into(),
        section_index: sec.index,
        file_offset,
        vaddr,
        hex: bytes_to_hex(&bytes),
        blake3: hash_pcc_text_bytes(&bytes),
        bytes,
    })
}
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: usize,
) -> ElfRes<SymText> {
    let (p, loads) = parse_and_audit_phdrs(elf, f, true)?;
    extract_loader_view(elf, &p, &loads, f, m)
}
fn overlap_code(loads: &[PtLoadEntry]) -> &'static str {
    if loads.windows(2).any(|w| w[1].p_vaddr < w[0].p_vaddr) {
        return "E_PCC_ELF_PT_LOAD_UNORDERED";
    }
    if loads
        .windows(2)
        .any(|w| w[0].p_vaddr.saturating_add(w[0].p_memsz) > w[1].p_vaddr)
    {
        return "E_PCC_OVERLAPPING_PT_LOAD";
    }
    "E_PCC_ELF_PAGE_OVERLAP"
}
fn parse_and_audit_phdrs<'a>(
    elf_bytes: &'a [u8],
    fn_name: &str,
    loader_only: bool,
) -> ElfRes<(Elf64Parsed<'a>, Vec<PtLoadEntry>)> {
    ensure_elf!(
        !fn_name.trim().is_empty(),
        "E_PCC_INVALID_FN",
        "empty symbol"
    );
    let elf = parse_elf64_full(elf_bytes)?;
    ensure_elf!(
        elf.e_machine == EM_X86_64,
        "E_PCC_UNSUPPORTED_ARCH",
        "arch {}",
        elf.e_machine
    );
    ensure_elf!(
        matches!(elf.e_type, 1 | ET_EXEC | ET_DYN),
        "E_PCC_UNSUPPORTED_ELF_TYPE",
        "e_type {}",
        elf.e_type
    );
    ensure_elf!(
        !(loader_only && elf.e_type == 1),
        "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW",
        "ET_REL forbidden"
    );
    let (mut loads, mut execs, mut stacks, mut has_dyn) =
        (Vec::with_capacity(elf.phdrs.len()), 0usize, 0usize, false);
    for ph in &elf.phdrs {
        match ph.p_type {
            PT_LOAD => {
                ensure_elf!(ph.p_memsz != 0, "E_PCC_ELF_EMPTY_PT_LOAD", "empty PT_LOAD");
                ensure_elf!(
                    ph.p_align <= 1
                        || (ph.p_align.is_power_of_two()
                            && ph.p_offset % ph.p_align == ph.p_vaddr % ph.p_align),
                    "E_PCC_ELF_PAGE_CONGRUENCE",
                    "align congruence"
                );
                execs += usize::from((ph.p_flags & PF_X) != 0);
                loads.push(PtLoadEntry {
                    p_flags: ph.p_flags,
                    p_offset: ph.p_offset,
                    p_vaddr: ph.p_vaddr,
                    p_paddr: ph.p_paddr,
                    p_filesz: ph.p_filesz,
                    p_memsz: ph.p_memsz,
                });
            }
            0 => {}
            PT_DYNAMIC => has_dyn = true,
            PT_GNU_STACK if (ph.p_flags & PF_X) == 0 => stacks += 1,
            PT_GNU_STACK => bail_elf!("E_PCC_EXEC_STACK_FORBIDDEN", "exec stack"),
            PT_TLS => bail_elf!("E_PCC_TLS_FORBIDDEN", "PT_TLS"),
            PT_INTERP => bail_elf!("E_PCC_ELF_INTERP_FORBIDDEN", "PT_INTERP"),
            o => bail_elf!("E_PCC_ELF_UNSUPPORTED_PHDR", "phdr 0x{o:x}"),
        }
    }
    ensure_elf!(
        !(elf.e_type == ET_DYN || has_dyn) || stacks != 0,
        "E_PCC_MISSING_NONEXEC_STACK",
        "missing PT_GNU_STACK"
    );
    ensure_elf!(stacks <= 1, "E_PCC_DUPLICATE_GNU_STACK", "dup PT_GNU_STACK");
    validate_pt_load_geometry(&loads, elf_bytes.len() as u64).map_err(|e| match e {
        ElfCoreError::SegmentWxViolation => elf_err("E_PCC_WX_SEGMENT", "W+X"),
        ElfCoreError::SegmentFileOutOfBounds => elf_err(E_NOT_ELF, "PT_LOAD OOB"),
        ElfCoreError::SegmentPageCongruenceViolation => {
            elf_err("E_PCC_ELF_PAGE_CONGRUENCE", "page congruence")
        }
        ElfCoreError::SegmentUnsortedOrPageOverlap => {
            elf_err(overlap_code(&loads), "PT_LOAD layout")
        }
        other => elf_err(LVM, format!("PT_LOAD: {other:?}")),
    })?;
    ensure_elf!(
        execs <= 1 && (!matches!(elf.e_type, ET_DYN | ET_EXEC) || execs == 1),
        if execs > 1 {
            "E_PCC_MULTIPLE_EXEC_SEGMENTS"
        } else {
            LVM
        },
        "exec PT_LOAD {execs}"
    );
    Ok((elf, loads))
}
fn extract_loader_view(
    elf_bytes: &[u8],
    elf: &Elf64Parsed<'_>,
    loads: &[PtLoadEntry],
    fn_name: &str,
    max: usize,
) -> ElfRes<ExtractedSymbolText> {
    let (mv, lvm, secs) = (
        MappedView {
            elf: elf_bytes,
            loads,
        },
        |m: &str| elf_err(LVM, m),
        &elf.sections,
    );
    ensure_elf!(!elf.phdrs.is_empty(), LVM, "missing phdrs");
    for s in secs {
        if s.sh_size > 0 {
            ensure_elf!(
                !(matches!(s.name, ".init_array" | ".preinit_array" | ".init")
                    || matches!(s.sh_type, 14 | 16)),
                "E_PCC_UNVERIFIED_INIT_ARRAY",
                "init"
            );
            ensure_elf!(
                !(matches!(s.name, ".fini_array" | ".fini") || s.sh_type == 15),
                "E_PCC_UNVERIFIED_FINI_ARRAY",
                "fini"
            );
        }
        ensure_elf!(s.sh_type != SHT_RELR, E_RELR, "SHT_RELR");
        ensure_elf!(
            !matches!(s.sh_type, 0x6fff_fffd..=0x6fff_ffff),
            "E_PCC_ELF_UNSUPPORTED_VERSION_META",
            "GNU ver"
        );
    }
    let dphs: Vec<_> = elf
        .phdrs
        .iter()
        .filter(|p| p.p_type == PT_DYNAMIC)
        .collect();
    ensure_elf!(
        dphs.len() <= 1,
        "E_PCC_ELF_MULTIPLE_PT_DYNAMIC",
        "dup PT_DYNAMIC"
    );
    let dph = *dphs.first().ok_or_else(|| lvm("missing PT_DYNAMIC"))?;
    ensure_elf!(dph.p_memsz == dph.p_filesz, LVM, "PT_DYNAMIC memsz!=filesz");
    let dsl = u64_slice(elf_bytes, dph.p_offset, dph.p_filesz, LVM, "PT_DYNAMIC")?;
    ensure_elf!(
        mv.slice(dph.p_vaddr, dph.p_filesz, "PT_DYNAMIC", LVM)? == dsl,
        LVM,
        "PT_DYNAMIC split-view"
    );
    let di = scan_dynamic_entries(dsl)?;
    for s in secs
        .iter()
        .filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty())
    {
        let _ = scan_dynamic_entries(s.data)?;
    }
    let dynsym = secs
        .iter()
        .find(|s| s.sh_type == SHT_DYNSYM)
        .ok_or_else(|| elf_err(E_DYNSYM, "missing .dynsym"))?;
    let (dt_sym, dt_str, dt_strsz, dynstr) = (
        di[2].ok_or_else(|| lvm("DT_SYMTAB"))?,
        di[3].ok_or_else(|| lvm("DT_STRTAB"))?,
        di[4]
            .filter(|&s| s > 0)
            .ok_or_else(|| elf_err(E_DYNSTR_EXT, "DT_STRSZ"))?,
        secs.get(dynsym.sh_link as usize)
            .ok_or_else(|| lvm("sh_link OOB"))?,
    );
    ensure_elf!(dynstr.sh_type == SHT_STRTAB, E_STRTAB, "not STRTAB");
    ensure_elf!(
        dynsym.sh_addr == dt_sym && dynstr.sh_addr == dt_str,
        LVM,
        "DT_SYMTAB/STRTAB"
    );
    ensure_elf!(
        dynstr.sh_size == dt_strsz
            && secs
                .iter()
                .filter(|s| s.name == ".dynstr")
                .all(|s| s.sh_addr == dt_str && s.sh_size == dt_strsz),
        E_DYNSTR_EXT,
        "DT_STRSZ"
    );
    let (nsyms, m_dynstr) = (
        symtab_count(dynsym, ".dynsym")? as u64,
        mv.slice(dt_str, dt_strsz, "DT_STRTAB", E_DYNSTR_EXT)?,
    );
    ensure_elf!(
        mv.slice(dt_sym, dynsym.sh_size, "DT_SYMTAB", LVM)? == dynsym.data
            && m_dynstr == dynstr.data,
        LVM,
        "section != mapped"
    );
    ensure_elf!(
        di[0].is_some() || di[1].is_some(),
        "E_PCC_ELF_MISSING_DYNSYM_HASH",
        "hash"
    );
    let (sysv, gnu, v_dynstr, mut sym_b) = (
        di[0]
            .map(|v| check_sysv_hash(mv, v, dt_sym, nsyms))
            .transpose()?,
        di[1]
            .map(|v| check_gnu_hash(mv, v, dt_sym, nsyms))
            .transpose()?,
        Strtab::new(m_dynstr),
        Budget::symtab(elf.file_len),
    );
    let dsym = find_sym(
        elf,
        dynsym,
        fn_name,
        ".dynsym",
        StrtabMode::Strict(&v_dynstr),
        &mut sym_b,
    )?
    .ok_or_else(|| elf_err(E_DYNSYM, format!("`{fn_name}` missing")))?;
    check_exported_func(dsym, fn_name, ".dynsym", true)?;
    check_hash_lookup(sysv, gnu, dynsym, &v_dynstr, fn_name, dsym.idx)?;
    let (sec, fs, fsz) = (
        secs.get(dsym.sec).ok_or_else(|| lvm("sec OOB"))?,
        dsym.r.val,
        dsym.r.sz,
    );
    let fe = ovf(fs.checked_add(fsz), LVM)?;
    let eseg = find_containing_pt_load(loads, fs, fsz, PF_X, PF_W)
        .ok()
        .map(|i| loads[i])
        .filter(|s| {
            s.p_vaddr
                .checked_add(s.p_filesz)
                .is_some_and(|e| fs >= s.p_vaddr && fe <= e)
        })
        .ok_or_else(|| lvm("not in W^X exec PT_LOAD"))?;
    let foff = ovf(eseg.p_offset.checked_add(fs - eseg.p_vaddr), LVM)?;
    let (lbytes, mut cache) = (
        u64_slice(elf_bytes, foff, fsz, LVM, "PT_LOAD symbol")?,
        StrtabCache::new(elf.file_len),
    );
    let result = finish_extracted(fn_name, sec, fsz, max, foff, fs, lbytes)?;
    cache.insert(dynstr, v_dynstr)?;
    for ssec in secs.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
        if let Some(s) = find_sym(
            elf,
            ssec,
            fn_name,
            ssec.name,
            StrtabMode::Cached(&mut cache),
            &mut sym_b,
        )? {
            check_exported_func(s, fn_name, ssec.name, true)?;
            ensure_elf!(
                s.r.val == fs && s.r.sz == fsz && s.sec == dsym.sec,
                LVM,
                ".symtab != .dynsym"
            );
        }
    }
    scan_other_ifuncs(elf, dynsym.index, false, &mut sym_b)?;
    let srel = fs
        .checked_sub(sec.sh_addr)
        .ok_or_else(|| lvm("sym < .text"))?;
    ensure_elf!(
        sec.sh_offset.checked_add(srel) == Some(foff)
            && u64_slice(sec.data, srel, fsz, LVM, sec.name)? == lbytes
            && secs
                .iter()
                .filter(|o| o.index != sec.index
                    && o.sh_type != SHT_NOBITS
                    && o.sh_size > 0
                    && (o.sh_flags & 4) != 0)
                .all(|o| !(fs < o.sh_addr.saturating_add(o.sh_size) && fe > o.sh_addr)),
        LVM,
        "PT_LOAD != .text or overlap"
    );
    let dyn_sp =
        Span::from_len(dph.p_vaddr, dph.p_memsz)?.ok_or_else(|| lvm("empty PT_DYNAMIC"))?;
    let cont = loads
        .iter()
        .find(|p| {
            p.p_vaddr
                .checked_add(p.p_memsz)
                .and_then(|e| Span::new(p.p_vaddr, e))
                .is_some_and(|s| s.contains(dyn_sp))
        })
        .ok_or_else(|| lvm("PT_DYNAMIC unmapped"))?;
    ensure_elf!(
        (dph.p_flags & PF_X) == 0
            && (cont.p_flags & PF_X) == 0
            && (dph.p_flags & PF_R) != 0
            && (cont.p_flags & PF_R) != 0
            && (dph.p_flags & PF_W) == (cont.p_flags & PF_W),
        "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
        "PT_DYNAMIC perms"
    );
    let writable: Vec<Span> = loads
        .iter()
        .filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0)
        .filter_map(|p| Span::from_len(p.p_vaddr, p.p_memsz).transpose())
        .collect::<ElfRes<_>>()?;
    let (mut meta, sym_len, ph_end) = (
        Vec::with_capacity(secs.len() + 16),
        ovf(nsyms.checked_mul(SYM_SZ as u64), LVM)?,
        ovf(elf.e_phoff.checked_add(elf.phdr_table_bytes), LVM)?,
    );
    for (a, l) in [
        di[6].zip(di[7]),
        di[10].zip(di[11]),
        Some((dt_sym, sym_len)),
        Some((dt_str, dt_strsz)),
        sysv.map(|s| (s.vaddr, s.len)),
        gnu.map(|g| (g.vaddr, g.len)),
    ]
    .into_iter()
    .flatten()
    .chain(
        secs.iter()
            .filter(|r| {
                matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & 2) != 0 && r.sh_size > 0
            })
            .map(|r| (r.sh_addr, r.sh_size)),
    ) {
        if let Some(sp) = Span::from_len(a, l)? {
            meta.push(sp);
        }
    }
    for (f0, f1, chk_r) in [
        (0u64, ELF64_EHDR_SIZE as u64, false),
        (elf.e_phoff, ph_end, true),
    ] {
        for p in loads.iter().filter(|_| f0 < f1) {
            let (sf1, mo, ms) = (
                ovf(p.p_offset.checked_add(p.p_filesz), LVM)?,
                p.p_offset & !PAGE_MASK,
                p.p_vaddr & !PAGE_MASK,
            );
            if chk_r && mo <= f0 && f1 <= sf1 {
                ensure_elf!((p.p_flags & PF_R) != 0, E_META_RD, "Phdr !PF_R");
            }
            let (os, oe) = (f0.max(mo), f1.min(sf1));
            if os < oe {
                meta.extend(Span::new(
                    ovf(ms.checked_add(os - mo), LVM)?,
                    ovf(ms.checked_add(oe - mo), LVM)?,
                ));
            }
        }
    }
    ensure_elf!(
        Span::new(fs, fe).is_none_or(|f| !dyn_sp.overlaps(f))
            && meta.iter().all(|sp| !dyn_sp.overlaps(*sp)),
        "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
        "PT_DYNAMIC overlaps metadata"
    );
    meta.push(dyn_sp);
    let (pol, mut r_b, fn_ov) = (
        RelocDestPolicy::new(writable, meta),
        Budget::reloc(elf.file_len),
        Some((fs, fe)),
    );
    for (i, abi, lbl, ce) in [
        (6usize, RELA_SZ, "DT_RELA", E_BAD_RELAC),
        (10, REL_SZ, "DT_REL", E_BAD_RELC),
    ] {
        if let (Some(a), Some(s)) = (di[i], di[i + 1].filter(|&s| s > 0)) {
            scan_reloc_table(
                mv.slice(a, s, lbl, LVM)?,
                to_usize(
                    di[i + 2].ok_or_else(|| elf_err(E_REL_STR, lbl))?,
                    E_REL_STR,
                    lbl,
                )?,
                abi,
                Some(dynsym),
                fn_ov,
                Some(&pol),
                di[i + 3].map(|c| (c, ce)),
                &mut r_b,
                lbl,
            )?;
        }
    }
    for rsec in secs {
        scan_sec_reloc(elf, rsec, fn_ov, Some(&pol), &mut r_b)?;
    }
    Ok(result)
}
fn extract_relocatable(
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max: usize,
) -> ElfRes<ExtractedSymbolText> {
    let symtab = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB)
        .ok_or_else(|| elf_err("E_PCC_SYMTAB_MISSING", "ET_REL missing .symtab"))?;
    let (mut cache, mut sym_b, mut rel_b) = (
        StrtabCache::new(elf.file_len),
        Budget::symtab(elf.file_len),
        Budget::reloc(elf.file_len),
    );
    let sym = find_sym(
        elf,
        symtab,
        fn_name,
        ".symtab",
        StrtabMode::Cached(&mut cache),
        &mut sym_b,
    )?
    .ok_or_else(|| elf_err("E_PCC_SYMBOL_MISSING", format!("`{fn_name}` missing")))?;
    check_exported_func(sym, fn_name, ".symtab", false)?;
    scan_other_ifuncs(elf, symtab.index, true, &mut sym_b)?;
    let sec = elf
        .sections
        .get(sym.sec)
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_INVALID_SECTION", "sec OOB"))?;
    let slice = u64_slice(sec.data, sym.r.val, sym.r.sz, "E_PCC_SYMBOL_OOB", fn_name)?;
    for r in &elf.sections {
        ensure_elf!(r.sh_type != SHT_RELR, E_RELR, "SHT_RELR");
        scan_sec_reloc(
            elf,
            r,
            (r.sh_info as usize == sym.sec)
                .then_some((sym.r.val, sym.r.val.saturating_add(sym.r.sz))),
            None,
            &mut rel_b,
        )?;
    }
    finish_extracted(
        fn_name,
        sec,
        sym.r.sz,
        max,
        ovf(sec.sh_offset.checked_add(sym.r.val), "E_PCC_SYMBOL_OOB")?,
        sym.r.val,
        slice,
    )
}
