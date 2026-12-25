use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, PccElfError};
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
    st_name: usize,
    st_info: u8,
    st_other: u8,
    st_shndx_raw: u16,
    st_value: u64,
    st_size: u64,
}
#[derive(Clone, Copy)]
struct ResolvedSym {
    sym_idx: usize,
    sec_idx: usize,
    raw: RawSym,
}
#[derive(Clone, Copy, PartialEq, Eq)]
struct Span(u64, u64);
impl Span {
    fn new(s: u64, e: u64) -> Option<Self> {
        (s < e).then_some(Self(s, e))
    }
    fn from_len(s: u64, l: u64, lbl: &str) -> Result<Option<Self>, PccElfError> {
        (l > 0)
            .then(|| {
                s.checked_add(l)
                    .map(|e| Self(s, e))
                    .ok_or_else(|| elf_err(LVM, format!("{lbl} ovf")))
            })
            .transpose()
    }
    fn contains(self, o: Self) -> bool {
        o.0 >= self.0 && o.1 <= self.1
    }
    fn overlaps(self, o: Self) -> bool {
        self.0 < o.1 && self.1 > o.0
    }
}
fn woff(base: usize, idx: usize, stride: usize, c: &str, m: &str) -> Result<usize, PccElfError> {
    idx.checked_mul(stride)
        .and_then(|d| base.checked_add(d))
        .ok_or_else(|| elf_err(c, m))
}
fn to_usize(v: u64, c: &str, m: &str) -> Result<usize, PccElfError> {
    usize::try_from(v).map_err(|_| elf_err(c, m))
}
fn rd32_at(d: &[u8], b: usize, i: usize, c: &str, m: &str) -> Result<u32, PccElfError> {
    Ok(rd!(u32, d, woff(b, i, 4, c, m)?, c, m))
}
fn u64_slice<'a>(
    b: &'a [u8],
    off: u64,
    len: u64,
    c: &str,
    ctx: &str,
) -> Result<&'a [u8], PccElfError> {
    let (s, sz) = (to_usize(off, c, ctx)?, to_usize(len, c, ctx)?);
    b.get(
        s..s.checked_add(sz)
            .ok_or_else(|| elf_err(c, format!("{ctx} ovf")))?,
    )
    .ok_or_else(|| elf_err(c, format!("{ctx} OOB")))
}
fn read_sym(d: &[u8], b: usize) -> Result<RawSym, PccElfError> {
    let c = "E_PCC_SYMTAB_INVALID";
    Ok(RawSym {
        st_name: rd!(u32, d, b, c, "st_name") as usize,
        st_info: *d.get(b + 4).ok_or_else(|| elf_err(c, "st_info"))?,
        st_other: *d.get(b + 5).ok_or_else(|| elf_err(c, "st_other"))?,
        st_shndx_raw: rd!(u16, d, b + 6, c, "st_shndx"),
        st_value: rd!(u64, d, b + 8, c, "st_value"),
        st_size: rd!(u64, d, b + 16, c, "st_size"),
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
    fn req(&self, off: usize, i: usize, lbl: &str) -> Result<&'a str, PccElfError> {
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
    fn charge(&mut self, n: usize, lbl: &str) -> Result<(), PccElfError> {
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
    fn insert(&mut self, sh: &Elf64ShdrFull<'a>, st: Strtab<'a>) -> Result<(), PccElfError> {
        if let Entry::Vacant(v) = self.map.entry(Self::span(sh)) {
            self.budget.charge(st.len, sh.name)?;
            v.insert(st);
        }
        Ok(())
    }
    fn get(
        &mut self,
        elf: &Elf64Parsed<'a>,
        idx: usize,
        lbl: &str,
    ) -> Result<&Strtab<'a>, PccElfError> {
        let st = elf
            .sections
            .get(idx)
            .filter(|s| s.sh_type == SHT_STRTAB)
            .ok_or_else(|| elf_err("E_PCC_STRTAB_MISSING", format!("{lbl} bad sh_link {idx}")))?;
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
pub fn parse_elf64_full(bytes: &[u8]) -> Result<Elf64Parsed<'_>, PccElfError> {
    let ne = "E_PCC_NOT_ELF64";
    ensure_elf!(
        bytes.len() >= ELF64_EHDR_SIZE
            && bytes[0..4] == ELF_MAGIC
            && bytes[4] == ELFCLASS64
            && bytes[5] == ELFDATA2LSB,
        ne,
        "invalid ELF64 header"
    );
    ensure_elf!(
        bytes[6] == EV_CURRENT && rd!(u32, bytes, 20, ne, "e_version") == u32::from(EV_CURRENT),
        "E_PCC_ELF_BAD_VERSION",
        "bad ELF version"
    );
    let (e_type, e_machine, phoff_u64, shoff_u64, phent, phnum_raw, shent, shnum_raw, shstr_raw) = (
        rd!(u16, bytes, 16, ne, "e_type"),
        rd!(u16, bytes, 18, ne, "e_machine"),
        rd!(u64, bytes, 32, ne, "e_phoff"),
        rd!(u64, bytes, 40, ne, "e_shoff"),
        rd!(u16, bytes, 54, ne, "phent") as usize,
        rd!(u16, bytes, 56, ne, "phnum"),
        rd!(u16, bytes, 58, ne, "shent") as usize,
        rd!(u16, bytes, 60, ne, "shnum"),
        rd!(u16, bytes, 62, ne, "shstrndx"),
    );
    if matches!(e_type, ET_DYN | ET_EXEC) {
        ensure_elf!(
            phnum_raw != PN_XNUM,
            "E_PCC_ELF_PN_XNUM_FORBIDDEN",
            "PN_XNUM"
        );
        if e_machine == EM_X86_64 && phnum_raw > 0 {
            core_parse_ehdr(bytes).map_err(|e| {
                elf_err(
                    match e {
                        ElfCoreError::BadVersion => "E_PCC_ELF_BAD_VERSION",
                        ElfCoreError::BadMachine => "E_PCC_UNSUPPORTED_ARCH",
                        ElfCoreError::ExtendedPhnum => "E_PCC_ELF_PN_XNUM_FORBIDDEN",
                        _ => ne,
                    },
                    format!("ELF64: {e:?}"),
                )
            })?;
        }
    }
    ensure_elf!(
        shoff_u64 != 0 && shent >= ELF64_SHDR_MIN_SIZE,
        ne,
        "bad shdr table"
    );
    let shoff = to_usize(shoff_u64, ne, "e_shoff")?;
    let ext = |raw: u16, sent: u16, off: usize| -> Result<usize, PccElfError> {
        Ok(if raw == sent {
            rd!(u32, bytes, shoff + off, ne, "sh0") as usize
        } else {
            usize::from(raw)
        })
    };
    let (shnum, shstrndx, phnum) = (
        if shnum_raw == 0 {
            to_usize(rd!(u64, bytes, shoff + 32, ne, "sh0"), ne, "ext shnum")?
        } else {
            usize::from(shnum_raw)
        },
        ext(shstr_raw, SHN_XINDEX, 40)?,
        ext(phnum_raw, PN_XNUM, 44)?,
    );
    ensure_elf!(
        shnum != 0 && woff(shoff, shnum, shent, ne, "shdr")? <= bytes.len() && shstrndx < shnum,
        ne,
        "shdr OOB"
    );
    let (phdrs, phdr_table_bytes) = if phnum == 0 {
        (Vec::new(), 0)
    } else {
        ensure_elf!(phoff_u64 != 0 && phent == PHENT, ne, "bad phdr table");
        let (phoff, ph_bytes) = (
            to_usize(phoff_u64, ne, "e_phoff")?,
            phnum
                .checked_mul(PHENT)
                .ok_or_else(|| elf_err(ne, "phdr ovf"))?,
        );
        ensure_elf!(
            phoff
                .checked_add(ph_bytes)
                .is_some_and(|e| e <= bytes.len()),
            ne,
            "phdr OOB"
        );
        (
            (0..phnum)
                .map(|i| {
                    let b = phoff + i * PHENT;
                    let ph = Elf64Phdr {
                        p_type: rd!(u32, bytes, b, ne, "ph"),
                        p_flags: rd!(u32, bytes, b + 4, ne, "ph"),
                        p_offset: rd!(u64, bytes, b + 8, ne, "ph"),
                        p_vaddr: rd!(u64, bytes, b + 16, ne, "ph"),
                        p_paddr: rd!(u64, bytes, b + 24, ne, "ph"),
                        p_filesz: rd!(u64, bytes, b + 32, ne, "ph"),
                        p_memsz: rd!(u64, bytes, b + 40, ne, "ph"),
                        p_align: rd!(u64, bytes, b + 48, ne, "ph"),
                    };
                    if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 {
                        let _ = u64_slice(bytes, ph.p_offset, ph.p_filesz, ne, "phdr")?;
                    }
                    Ok(ph)
                })
                .collect::<Result<Vec<_>, PccElfError>>()?,
            ph_bytes as u64,
        )
    };
    let shstr_hdr = shoff + shstrndx * shent;
    let (shstrtab, mut sections, mut symtab_shndx_by_symtab) = (
        Strtab::new(u64_slice(
            bytes,
            rd!(u64, bytes, shstr_hdr + 24, ne, ".shstrtab"),
            rd!(u64, bytes, shstr_hdr + 32, ne, ".shstrtab"),
            ne,
            ".shstrtab",
        )?),
        Vec::with_capacity(shnum),
        BTreeMap::new(),
    );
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
            rd!(u32, bytes, b, ne, "sh"),
            rd!(u32, bytes, b + 4, ne, "sh"),
            rd!(u64, bytes, b + 8, ne, "sh"),
            rd!(u64, bytes, b + 16, ne, "sh"),
            rd!(u64, bytes, b + 24, ne, "sh"),
            rd!(u64, bytes, b + 32, ne, "sh"),
            rd!(u32, bytes, b + 40, ne, "sh"),
            rd!(u32, bytes, b + 44, ne, "sh"),
            rd!(u64, bytes, b + 48, ne, "sh"),
            rd!(u64, bytes, b + 56, ne, "sh"),
        );
        let name = shstrtab.opt(sh_name as usize).unwrap_or("");
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            u64_slice(bytes, sh_offset, sh_size, ne, name)?
        };
        ensure_elf!(
            sh_type != SHT_SYMTAB_SHNDX
                || symtab_shndx_by_symtab
                    .insert(sh_link as usize, index)
                    .is_none(),
            "E_PCC_SYMTAB_INVALID",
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
fn scan_dynamic_entries(dyn_bytes: &[u8]) -> Result<[Option<u64>; 14], PccElfError> {
    ensure_elf!(
        dyn_bytes.len() >= DYN_SZ && dyn_bytes.len().is_multiple_of(DYN_SZ),
        LVM,
        "bad PT_DYNAMIC size"
    );
    let (mut t, mut saw_null, dup) = ([None::<u64>; 14], false, "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG");
    for ch in dyn_bytes.chunks_exact(DYN_SZ) {
        let (tag, val) = (
            rd!(u64, ch, 0, LVM, "d_tag") as i64,
            rd!(u64, ch, 8, LVM, "d_val"),
        );
        if tag == 0 {
            saw_null = true;
            break;
        }
        let (slot, dc) = match tag {
            1 => bail_elf!("E_PCC_DT_NEEDED_FORBIDDEN", "DT_NEEDED"),
            0x7fff_ffff | 0x7fff_fffd | 0x6fff_fefc | 0x6fff_fefb => {
                bail_elf!("E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP", "dep 0x{tag:x}")
            }
            22 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "DT_TEXTREL"),
            30 if (val & 4) != 0 => bail_elf!("E_PCC_TEXTREL_FORBIDDEN", "DF_TEXTREL"),
            12 | 25 | 27 | 32 | 33 => bail_elf!("E_PCC_UNVERIFIED_INIT_ARRAY", "init {tag}"),
            13 | 26 | 28 => bail_elf!("E_PCC_UNVERIFIED_FINI_ARRAY", "fini {tag}"),
            35..=37 => bail_elf!("E_PCC_RELR_FORBIDDEN", "RELR {tag}"),
            2 | 3 | 20 | 23 | 24 => bail_elf!("E_PCC_ELF_FORBIDDEN_PLT_GOT", "PLT/GOT {tag}"),
            0x6fff_fff0 | 0x6fff_fffc..=0x6fff_ffff => {
                bail_elf!("E_PCC_ELF_UNSUPPORTED_VERSION_META", "ver 0x{tag:x}")
            }
            4 => (0, "E_PCC_ELF_BAD_DYNSYM_HASH"),
            0x6fff_fef5 => (1, "E_PCC_ELF_BAD_DYNSYM_HASH"),
            6 => (2, dup),
            5 => (3, dup),
            10 => (4, dup),
            11 => {
                ensure_elf!(
                    val == SYM_SZ as u64,
                    "E_PCC_ELF_BAD_SYM_STRIDE",
                    "DT_SYMENT"
                );
                (5, dup)
            }
            7 => (6, dup),
            8 => (7, dup),
            9 => {
                ensure_elf!(
                    val == RELA_SZ as u64,
                    "E_PCC_ELF_BAD_RELOC_STRIDE",
                    "DT_RELAENT"
                );
                (8, dup)
            }
            0x6fff_fff9 => (9, "E_PCC_ELF_BAD_RELACOUNT"),
            17 => (10, dup),
            18 => (11, dup),
            19 => {
                ensure_elf!(
                    val == REL_SZ as u64,
                    "E_PCC_ELF_BAD_RELOC_STRIDE",
                    "DT_RELENT"
                );
                (12, dup)
            }
            0x6fff_fffa => (13, "E_PCC_ELF_BAD_RELCOUNT"),
            o => bail_elf!("E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG", "tag 0x{o:x}"),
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
        ensure_elf!(
            t[4].is_some_and(|s| s > 0),
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
            "DT_STRSZ"
        );
    }
    for (i, abi, ce) in [
        (6usize, RELA_SZ as u64, "E_PCC_ELF_BAD_RELACOUNT"),
        (10, REL_SZ as u64, "E_PCC_ELF_BAD_RELCOUNT"),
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
            ensure_elf!(
                e == Some(abi),
                "E_PCC_ELF_BAD_RELOC_STRIDE",
                "bad reloc stride"
            );
        }
    }
    Ok(t)
}
fn symtab_count(sh: &Elf64ShdrFull<'_>, lbl: &str) -> Result<usize, PccElfError> {
    ensure_elf!(
        to_usize(sh.sh_entsize, "E_PCC_ELF_BAD_SYM_STRIDE", lbl)? == SYM_SZ
            && sh.data.len().is_multiple_of(SYM_SZ),
        "E_PCC_ELF_BAD_SYM_STRIDE",
        "bad {lbl} stride"
    );
    Ok(sh.data.len() / SYM_SZ)
}
fn is_glibc_exportable(r: RawSym) -> bool {
    r.st_shndx_raw != 0
        && r.st_value != 0
        && matches!(r.st_info >> 4, STB_GLOBAL | STB_WEAK)
        && matches!(r.st_other & 3, STV_DEFAULT | STV_PROTECTED)
}
fn check_exported_func(
    sym: ResolvedSym,
    fn_name: &str,
    lbl: &str,
    loaded: bool,
) -> Result<(), PccElfError> {
    let (r, bind, ty, vis) = (
        sym.raw,
        sym.raw.st_info >> 4,
        sym.raw.st_info & 0xf,
        sym.raw.st_other & 3,
    );
    if loaded && !is_glibc_exportable(r) {
        ensure_elf!(
            !(r.st_value == 0
                && bind == STB_GLOBAL
                && ty == STT_FUNC
                && vis == STV_DEFAULT
                && r.st_shndx_raw != 0),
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
) -> Result<Option<ResolvedSym>, PccElfError> {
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
        let raw = read_sym(st.data, idx * SYM_SZ)?;
        let nm = if strict {
            Some(stab.req(raw.st_name, idx, lbl)?)
        } else {
            stab.opt(raw.st_name)
        };
        ensure_elf!(
            (raw.st_info & 0xf) != STT_GNU_IFUNC,
            if nm == Some(fn_name) {
                "E_PCC_IFUNC_FORBIDDEN"
            } else {
                "E_PCC_ELF_IFUNC_FORBIDDEN"
            },
            "IFUNC in {lbl}[{idx}]"
        );
        if nm != Some(fn_name) {
            continue;
        }
        hits += 1;
        ensure_elf!(hits <= 1, "E_PCC_DUPLICATE_SYMBOL", "dup `{fn_name}`");
        ensure_elf!(
            (raw.st_info >> 4) != STB_WEAK,
            "E_PCC_WEAK_SYMBOL_FORBIDDEN",
            "weak `{fn_name}`"
        );
        if raw.st_shndx_raw == 0 {
            continue;
        }
        let sec_idx = if raw.st_shndx_raw == SHN_XINDEX {
            shndx_tbl
                .and_then(|t| idx.checked_mul(4).and_then(|o| read_u32_le(t.data, o)))
                .ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", "missing SHNDX"))?
                as usize
        } else if raw.st_shndx_raw >= SHN_LORESERVE {
            bail_elf!("E_PCC_SYMBOL_INVALID_SECTION", "reserved section");
        } else {
            usize::from(raw.st_shndx_raw)
        };
        out = Some(ResolvedSym {
            sym_idx: idx,
            sec_idx,
            raw,
        });
    }
    Ok(out)
}
fn scan_other_ifuncs<'a>(
    elf: &Elf64Parsed<'a>,
    skip: usize,
    inc_symtab: bool,
    budget: &mut Budget,
) -> Result<(), PccElfError> {
    for st in elf.sections.iter().filter(|s| {
        s.index != skip && (s.sh_type == SHT_DYNSYM || (inc_symtab && s.sh_type == SHT_SYMTAB))
    }) {
        let c = symtab_count(st, st.name)?;
        budget.charge(c, st.name)?;
        for i in 0..c {
            ensure_elf!(
                (read_sym(st.data, i * SYM_SZ)?.st_info & 0xf) != STT_GNU_IFUNC,
                "E_PCC_ELF_IFUNC_FORBIDDEN",
                "IFUNC in `{}`[{i}]",
                st.name
            );
        }
    }
    Ok(())
}
fn mapped_slice<'a>(
    elf: &'a [u8],
    loads: &[PtLoadEntry],
    va: u64,
    sz: u64,
    lbl: &str,
    unm: &str,
) -> Result<&'a [u8], PccElfError> {
    let from = |s: &PtLoadEntry| -> Option<&'a [u8]> {
        (va >= s.p_vaddr && va.checked_add(sz)? <= s.p_vaddr.checked_add(s.p_filesz)?)
            .then(|| {
                usize::try_from(s.p_offset.checked_add(va - s.p_vaddr)?)
                    .ok()
                    .and_then(|o| elf.get(o..o.checked_add(usize::try_from(sz).ok()?)?))
            })
            .flatten()
    };
    if sz == 0 {
        for s in loads {
            if let Some(sl) = from(s) {
                ensure_elf!(
                    (s.p_flags & PF_R) != 0,
                    "E_PCC_ELF_METADATA_NOT_READABLE",
                    "{lbl} !PF_R"
                );
                return Ok(sl);
            }
        }
        return Err(elf_err(unm, format!("{lbl} unmapped")));
    }
    match find_containing_pt_load(loads, va, sz, PF_R, 0) {
        Ok(i) => from(&loads[i]).ok_or_else(|| elf_err(unm, format!("{lbl} > filesz"))),
        Err(ElfCoreError::SegmentFlagsMismatch)
            if find_containing_pt_load(loads, va, sz, 0, 0)
                .ok()
                .and_then(|i| from(&loads[i]))
                .is_some() =>
        {
            bail_elf!("E_PCC_ELF_METADATA_NOT_READABLE", "{lbl} !PF_R")
        }
        Err(_) => Err(elf_err(unm, format!("{lbl} unmapped"))),
    }
}
fn hash_sym_eq(
    dynsym: &Elf64ShdrFull<'_>,
    dynstr: &Strtab<'_>,
    cur: usize,
    fn_name: &str,
) -> Result<bool, PccElfError> {
    let r = read_sym(
        dynsym.data,
        cur.checked_mul(SYM_SZ)
            .ok_or_else(|| elf_err("E_PCC_SYMTAB_INVALID", "sym idx"))?,
    )?;
    Ok(is_glibc_exportable(r) && dynstr.req(r.st_name, cur, ".dynsym")? == fn_name)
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
    elf: &'a [u8],
    loads: &[PtLoadEntry],
    va: u64,
    dt_sym: u64,
    nsyms: u64,
) -> Result<SysvHash<'a>, PccElfError> {
    let ((bad, ext), hdr) = (
        (
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
        ),
        mapped_slice(elf, loads, va, 8, "DT_HASH", "E_PCC_ELF_BAD_DYNSYM_HASH")?,
    );
    let (nb, nc) = (rd!(u32, hdr, 0, bad, "nb"), rd!(u32, hdr, 4, bad, "nc"));
    ensure_elf!(nb != 0, bad, "nb==0");
    let len = u64::from(nb)
        .checked_add(u64::from(nc))
        .and_then(|w| w.checked_mul(4))
        .and_then(|b| b.checked_add(8))
        .ok_or_else(|| elf_err(bad, "ovf"))?;
    let (tbl, chains, mut vis) = (
        mapped_slice(elf, loads, va, len, "DT_HASH", bad)?,
        woff(8, nb as usize, 4, bad, "chains")?,
        vec![false; nc as usize],
    );
    for b in 0..nb as usize {
        let i = rd32_at(tbl, 8, b, bad, "b")?;
        ensure_elf!((nc == 0 && i == 0) || i < nc, bad, "b OOB");
    }
    for c in 0..nc as usize {
        ensure_elf!(rd32_at(tbl, chains, c, bad, "c")? < nc, bad, "c OOB");
    }
    for b in 0..nb as usize {
        let (mut cur, mut steps) = (rd32_at(tbl, 8, b, bad, "b")? as usize, 0usize);
        while cur != 0 {
            ensure_elf!(
                !vis[cur] && steps < nc as usize,
                "E_PCC_ELF_SYSV_HASH_CYCLE",
                "cycle"
            );
            vis[cur] = true;
            steps += 1;
            cur = rd32_at(tbl, chains, cur, bad, "c")? as usize;
        }
    }
    ensure_elf!(u64::from(nc) == nsyms, ext, "nchain != dynsym");
    let _ = mapped_slice(
        elf,
        loads,
        dt_sym,
        u64::from(nc)
            .checked_mul(SYM_SZ as u64)
            .ok_or_else(|| elf_err(ext, "sym"))?,
        "DT_SYMTAB",
        ext,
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
fn check_gnu_hash<'a>(
    elf: &'a [u8],
    loads: &[PtLoadEntry],
    va: u64,
    dt_sym: u64,
    nsyms: u64,
) -> Result<GnuHash<'a>, PccElfError> {
    let ((bad, ext), hdr) = (
        (
            "E_PCC_ELF_BAD_DYNSYM_HASH",
            "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH",
        ),
        mapped_slice(
            elf,
            loads,
            va,
            16,
            "DT_GNU_HASH",
            "E_PCC_ELF_BAD_DYNSYM_HASH",
        )?,
    );
    let (nb, so, bs, bsh) = (
        rd!(u32, hdr, 0, bad, "nb"),
        rd!(u32, hdr, 4, bad, "so"),
        rd!(u32, hdr, 8, bad, "bs"),
        rd!(u32, hdr, 12, bad, "bsh"),
    );
    ensure_elf!(
        bs != 0 && bs.is_power_of_two() && bsh < 32 && nb != 0,
        bad,
        "gnu hdr"
    );
    let b_u64 = u64::from(bs)
        .checked_mul(8)
        .and_then(|b| b.checked_add(16))
        .ok_or_else(|| elf_err(bad, "b"))?;
    let c_u64 = u64::from(nb)
        .checked_mul(4)
        .and_then(|b| b_u64.checked_add(b))
        .ok_or_else(|| elf_err(bad, "c"))?;
    let pfx = mapped_slice(elf, loads, va, c_u64, "DT_GNU_HASH", bad)?;
    ensure_elf!(u64::from(so) <= nsyms, ext, "so > nsyms");
    let hashed = nsyms - u64::from(so);
    let len = hashed
        .checked_mul(4)
        .and_then(|c| c_u64.checked_add(c))
        .ok_or_else(|| elf_err(bad, "len"))?;
    let (tbl, _, b_rel, c_rel, mut vis) = (
        mapped_slice(elf, loads, va, len, "DT_GNU_HASH", ext)?,
        mapped_slice(
            elf,
            loads,
            dt_sym,
            nsyms
                .checked_mul(SYM_SZ as u64)
                .ok_or_else(|| elf_err(ext, "sym"))?,
            "DT_SYMTAB",
            ext,
        )?,
        to_usize(b_u64, bad, "b")?,
        to_usize(c_u64, bad, "c")?,
        vec![false; to_usize(hashed, bad, "h")?],
    );
    for b in 0..nb as usize {
        let si = rd32_at(pfx, b_rel, b, bad, "gb")?;
        if si == 0 {
            continue;
        }
        ensure_elf!(si >= so, bad, "gb < so");
        ensure_elf!(u64::from(si) < nsyms, ext, "gb >= nsyms");
        for ci in u64::from(si - so).. {
            ensure_elf!(
                u64::from(so).checked_add(ci).is_some_and(|c| c < nsyms),
                ext,
                "no stop bit"
            );
            let i = to_usize(ci, ext, "ci")?;
            ensure_elf!(!vis[i], bad, "overlap");
            vis[i] = true;
            if (rd32_at(tbl, c_rel, i, ext, "gc")? & 1) != 0 {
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
) -> Result<(), PccElfError> {
    let bad = "E_PCC_ELF_BAD_DYNSYM_HASH";
    if let Some(s) = sysv {
        let (mut cur, mut steps, mut found) = (
            rd32_at(
                s.tbl,
                8,
                (elf_sysv_hash(fn_name.as_bytes()) % s.nb) as usize,
                bad,
                "h",
            )? as usize,
            0usize,
            None,
        );
        while cur != 0 {
            ensure_elf!(
                steps < s.nc as usize && cur < s.nc as usize,
                "E_PCC_ELF_SYSV_HASH_CYCLE",
                "cycle"
            );
            steps += 1;
            if hash_sym_eq(dynsym, dynstr, cur, fn_name)? {
                found = Some(cur);
                break;
            }
            cur = rd32_at(s.tbl, s.chains, cur, bad, "c")? as usize;
        }
        ensure_elf!(
            found == Some(exp),
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
            "DT_HASH mismatch"
        );
    }
    if let Some(g) = gnu {
        let (h, mut found) = (elf_gnu_hash(fn_name.as_bytes()), None);
        let mask = (1u64 << (h % 64)) | (1u64 << ((h >> g.bsh) % 64));
        if (rd!(
            u64,
            g.tbl,
            woff(
                16,
                ((h / 64) as usize) & (g.bs as usize - 1),
                8,
                "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
                "bloom"
            )?,
            bad,
            "bloom"
        ) & mask)
            == mask
        {
            let mut si = rd32_at(g.tbl, g.b_rel, (h % g.nb) as usize, bad, "gb")?;
            while si != 0 && si >= g.so && u64::from(si) < g.nsyms {
                let cv = rd32_at(g.tbl, g.c_rel, (si - g.so) as usize, bad, "gc")?;
                if (cv & !1) == (h & !1) && hash_sym_eq(dynsym, dynstr, si as usize, fn_name)? {
                    found = Some(si as usize);
                    break;
                }
                if (cv & 1) != 0 {
                    break;
                }
                let Some(next) = si.checked_add(1) else {
                    break;
                };
                si = next;
            }
        }
        ensure_elf!(
            found == Some(exp),
            "E_PCC_ELF_HASH_LOOKUP_MISMATCH",
            "DT_GNU_HASH mismatch"
        );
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
    fn check(&self, sp: Span) -> Result<(), PccElfError> {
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
) -> Result<(), PccElfError> {
    ensure_elf!(
        ent == abi && tbl.len().is_multiple_of(abi),
        "E_PCC_ELF_BAD_RELOC_STRIDE",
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
                (read_sym(st.data, r_sym as usize * SYM_SZ)?.st_info & 0xf) != STT_GNU_IFUNC,
                "E_PCC_ELF_RESOLVER_RELOCATION",
                "IFUNC reloc"
            );
        }
        let end = off
            .checked_add(w)
            .ok_or_else(|| elf_err("E_PCC_ELF_RELOC_OVERFLOW", lbl))?;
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
) -> Result<(), PccElfError> {
    let abi = match r.sh_type {
        SHT_RELA => RELA_SZ,
        SHT_REL => REL_SZ,
        _ => return Ok(()),
    };
    scan_reloc_table(
        r.data,
        to_usize(r.sh_entsize, "E_PCC_ELF_BAD_RELOC_STRIDE", r.name)?,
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
fn extract_elf_inner(
    elf: &[u8],
    fn_name: &str,
    max: usize,
    loader_only: bool,
) -> Result<ExtractedSymbolText, PccElfError> {
    let (p, loads) = parse_and_audit_phdrs(elf, fn_name, loader_only)?;
    if matches!(p.e_type, ET_DYN | ET_EXEC) {
        extract_loader_view(elf, &p, &loads, fn_name, max)
    } else {
        extract_relocatable(&p, fn_name, max)
    }
}
pub fn extract_elf_symbol_text(
    elf: &[u8],
    fn_name: &str,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_inner(elf, fn_name, MAX_PCC_TEXT_BYTES, false)
}
pub fn extract_elf_symbol_text_with_max_bytes(
    elf: &[u8],
    fn_name: &str,
    max: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_inner(elf, fn_name, max, false)
}
fn finish_extracted(
    fn_name: &str,
    sec: &Elf64ShdrFull<'_>,
    sz: u64,
    max: usize,
    file_offset: u64,
    vaddr: u64,
    raw: &[u8],
) -> Result<ExtractedSymbolText, PccElfError> {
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
    fn_name: &str,
    max: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    extract_elf_inner(elf, fn_name, max, true)
}
fn parse_and_audit_phdrs<'a>(
    elf_bytes: &'a [u8],
    fn_name: &str,
    loader_only: bool,
) -> Result<(Elf64Parsed<'a>, Vec<PtLoadEntry>), PccElfError> {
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
        ElfCoreError::SegmentFileOutOfBounds => elf_err("E_PCC_NOT_ELF64", "PT_LOAD OOB"),
        ElfCoreError::SegmentPageCongruenceViolation => {
            elf_err("E_PCC_ELF_PAGE_CONGRUENCE", "page congruence")
        }
        ElfCoreError::SegmentUnsortedOrPageOverlap => elf_err(
            if loads.windows(2).any(|w| w[1].p_vaddr < w[0].p_vaddr) {
                "E_PCC_ELF_PT_LOAD_UNORDERED"
            } else if loads
                .windows(2)
                .any(|w| w[0].p_vaddr.saturating_add(w[0].p_memsz) > w[1].p_vaddr)
            {
                "E_PCC_OVERLAPPING_PT_LOAD"
            } else {
                "E_PCC_ELF_PAGE_OVERLAP"
            },
            "PT_LOAD layout",
        ),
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
) -> Result<ExtractedSymbolText, PccElfError> {
    let lvm = |m: &str| elf_err(LVM, m);
    ensure_elf!(!elf.phdrs.is_empty(), LVM, "missing phdrs");
    for s in &elf.sections {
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
        ensure_elf!(s.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "SHT_RELR");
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
        mapped_slice(
            elf_bytes,
            loads,
            dph.p_vaddr,
            dph.p_filesz,
            "PT_DYNAMIC",
            LVM
        )? == dsl,
        LVM,
        "PT_DYNAMIC split-view"
    );
    let di = scan_dynamic_entries(dsl)?;
    for s in elf
        .sections
        .iter()
        .filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty())
    {
        let _ = scan_dynamic_entries(s.data)?;
    }
    let dynsym = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_DYNSYM)
        .ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", "missing .dynsym"))?;
    let (dt_sym, dt_str, dt_strsz, dynstr) = (
        di[2].ok_or_else(|| lvm("DT_SYMTAB"))?,
        di[3].ok_or_else(|| lvm("DT_STRTAB"))?,
        di[4]
            .filter(|&s| s > 0)
            .ok_or_else(|| elf_err("E_PCC_ELF_DYNSTR_EXTENT_MISMATCH", "DT_STRSZ"))?,
        elf.sections
            .get(dynsym.sh_link as usize)
            .ok_or_else(|| lvm("sh_link OOB"))?,
    );
    ensure_elf!(
        dynstr.sh_type == SHT_STRTAB,
        "E_PCC_STRTAB_MISSING",
        "not STRTAB"
    );
    ensure_elf!(
        dynsym.sh_addr == dt_sym && dynstr.sh_addr == dt_str,
        LVM,
        "DT_SYMTAB/STRTAB"
    );
    ensure_elf!(
        dynstr.sh_size == dt_strsz
            && elf
                .sections
                .iter()
                .filter(|s| s.name == ".dynstr")
                .all(|s| s.sh_addr == dt_str && s.sh_size == dt_strsz),
        "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
        "DT_STRSZ"
    );
    let (nsyms, m_dynstr) = (
        symtab_count(dynsym, ".dynsym")? as u64,
        mapped_slice(
            elf_bytes,
            loads,
            dt_str,
            dt_strsz,
            "DT_STRTAB",
            "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH",
        )?,
    );
    ensure_elf!(
        mapped_slice(elf_bytes, loads, dt_sym, dynsym.sh_size, "DT_SYMTAB", LVM)? == dynsym.data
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
            .map(|v| check_sysv_hash(elf_bytes, loads, v, dt_sym, nsyms))
            .transpose()?,
        di[1]
            .map(|v| check_gnu_hash(elf_bytes, loads, v, dt_sym, nsyms))
            .transpose()?,
        Strtab::new(m_dynstr),
        Budget::new(
            elf.file_len / SYM_SZ,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
            "symbols",
        ),
    );
    let dsym = find_sym(
        elf,
        dynsym,
        fn_name,
        ".dynsym",
        StrtabMode::Strict(&v_dynstr),
        &mut sym_b,
    )?
    .ok_or_else(|| elf_err("E_PCC_DYNSYM_MISSING", format!("`{fn_name}` missing")))?;
    check_exported_func(dsym, fn_name, ".dynsym", true)?;
    check_hash_lookup(sysv, gnu, dynsym, &v_dynstr, fn_name, dsym.sym_idx)?;
    let (sec, fs, fsz) = (
        elf.sections
            .get(dsym.sec_idx)
            .ok_or_else(|| lvm("sec OOB"))?,
        dsym.raw.st_value,
        dsym.raw.st_size,
    );
    let fe = fs.checked_add(fsz).ok_or_else(|| lvm("sym ovf"))?;
    let eseg = find_containing_pt_load(loads, fs, fsz, PF_X, PF_W)
        .ok()
        .map(|i| loads[i])
        .filter(|s| {
            s.p_vaddr
                .checked_add(s.p_filesz)
                .is_some_and(|e| fs >= s.p_vaddr && fe <= e)
        })
        .ok_or_else(|| lvm("not in W^X exec PT_LOAD"))?;
    let foff = eseg
        .p_offset
        .checked_add(fs - eseg.p_vaddr)
        .ok_or_else(|| lvm("foff"))?;
    let (lbytes, mut cache) = (
        u64_slice(elf_bytes, foff, fsz, LVM, "PT_LOAD symbol")?,
        StrtabCache::new(elf.file_len),
    );
    let result = finish_extracted(fn_name, sec, fsz, max, foff, fs, lbytes)?;
    cache.insert(dynstr, v_dynstr)?;
    for ssec in elf.sections.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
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
                s.raw.st_value == fs && s.raw.st_size == fsz && s.sec_idx == dsym.sec_idx,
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
            && elf
                .sections
                .iter()
                .filter(|o| o.index != sec.index
                    && o.sh_type != SHT_NOBITS
                    && o.sh_size > 0
                    && (o.sh_flags & 4) != 0)
                .all(|o| !(fs < o.sh_addr.saturating_add(o.sh_size) && fe > o.sh_addr)),
        LVM,
        "PT_LOAD != .text or overlap"
    );
    let dyn_sp = Span::from_len(dph.p_vaddr, dph.p_memsz, "PT_DYNAMIC")?
        .ok_or_else(|| lvm("empty PT_DYNAMIC"))?;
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
        .filter_map(|p| Span::from_len(p.p_vaddr, p.p_memsz, "PT_LOAD").transpose())
        .collect::<Result<_, _>>()?;
    let (mut meta, sym_len, ph_end) = (
        Vec::with_capacity(elf.sections.len() + 16),
        nsyms
            .checked_mul(SYM_SZ as u64)
            .ok_or_else(|| lvm("DT_SYMTAB ovf"))?,
        elf.e_phoff
            .checked_add(elf.phdr_table_bytes)
            .ok_or_else(|| lvm("phdr end"))?,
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
        elf.sections
            .iter()
            .filter(|r| {
                matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & 2) != 0 && r.sh_size > 0
            })
            .map(|r| (r.sh_addr, r.sh_size)),
    ) {
        if let Some(sp) = Span::from_len(a, l, "meta")? {
            meta.push(sp);
        }
    }
    for (f0, f1, chk_r) in [
        (0u64, ELF64_EHDR_SIZE as u64, false),
        (elf.e_phoff, ph_end, true),
    ] {
        for p in loads.iter().filter(|_| f0 < f1) {
            let (sf1, mo, ms) = (
                p.p_offset
                    .checked_add(p.p_filesz)
                    .ok_or_else(|| lvm("filesz"))?,
                p.p_offset & !PAGE_MASK,
                p.p_vaddr & !PAGE_MASK,
            );
            if chk_r && mo <= f0 && f1 <= sf1 {
                ensure_elf!(
                    (p.p_flags & PF_R) != 0,
                    "E_PCC_ELF_METADATA_NOT_READABLE",
                    "Phdr !PF_R"
                );
            }
            let (os, oe) = (f0.max(mo), f1.min(sf1));
            if os < oe {
                meta.extend(Span::new(
                    ms.checked_add(os - mo).ok_or_else(|| lvm("va"))?,
                    ms.checked_add(oe - mo).ok_or_else(|| lvm("va"))?,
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
        Budget::new(
            elf.file_len.saturating_mul(2),
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
            "relocs",
        ),
        Some((fs, fe)),
    );
    for (i, abi, lbl, ce) in [
        (6usize, RELA_SZ, "DT_RELA", "E_PCC_ELF_BAD_RELACOUNT"),
        (10, REL_SZ, "DT_REL", "E_PCC_ELF_BAD_RELCOUNT"),
    ] {
        if let (Some(a), Some(s)) = (di[i], di[i + 1].filter(|&s| s > 0)) {
            scan_reloc_table(
                mapped_slice(elf_bytes, loads, a, s, lbl, LVM)?,
                to_usize(
                    di[i + 2].ok_or_else(|| elf_err("E_PCC_ELF_BAD_RELOC_STRIDE", lbl))?,
                    "E_PCC_ELF_BAD_RELOC_STRIDE",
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
    for rsec in &elf.sections {
        scan_sec_reloc(elf, rsec, fn_ov, Some(&pol), &mut r_b)?;
    }
    Ok(result)
}
fn extract_relocatable(
    elf: &Elf64Parsed<'_>,
    fn_name: &str,
    max: usize,
) -> Result<ExtractedSymbolText, PccElfError> {
    let symtab = elf
        .sections
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB)
        .ok_or_else(|| elf_err("E_PCC_SYMTAB_MISSING", "ET_REL missing .symtab"))?;
    let (mut cache, mut sym_b, mut rel_b) = (
        StrtabCache::new(elf.file_len),
        Budget::new(
            elf.file_len / SYM_SZ,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
            "symbols",
        ),
        Budget::new(
            elf.file_len.saturating_mul(2),
            "E_PCC_ELF_RELOC_BUDGET_EXCEEDED",
            "relocs",
        ),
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
        .get(sym.sec_idx)
        .ok_or_else(|| elf_err("E_PCC_SYMBOL_INVALID_SECTION", "sec OOB"))?;
    let slice = u64_slice(
        sec.data,
        sym.raw.st_value,
        sym.raw.st_size,
        "E_PCC_SYMBOL_OOB",
        fn_name,
    )?;
    for r in &elf.sections {
        ensure_elf!(r.sh_type != SHT_RELR, "E_PCC_RELR_FORBIDDEN", "SHT_RELR");
        scan_sec_reloc(
            elf,
            r,
            (r.sh_info as usize == sym.sec_idx).then_some((
                sym.raw.st_value,
                sym.raw.st_value.saturating_add(sym.raw.st_size),
            )),
            None,
            &mut rel_b,
        )?;
    }
    finish_extracted(
        fn_name,
        sec,
        sym.raw.st_size,
        max,
        sec.sh_offset
            .checked_add(sym.raw.st_value)
            .ok_or_else(|| elf_err("E_PCC_SYMBOL_OOB", "foff"))?,
        sym.raw.st_value,
        slice,
    )
}
