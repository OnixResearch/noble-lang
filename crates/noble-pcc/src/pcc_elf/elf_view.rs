use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, ElfRes, PccElfError};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use noble_pcc_elf_core::{
    elf64_loader::{
        elf_gnu_hash, elf_sysv_hash, find_containing_pt_load, parse_elf64_header as core_ehdr,
        validate_pt_load_geometry, ElfCoreError, PtLoadEntry as Ld, ELF64_PHENTSIZE, EM_X86_64,
        ET_DYN, ET_EXEC, EV_CURRENT, PAGE_SIZE as ELF_PAGE_SIZE, PF_R, PF_W, PF_X, PN_XNUM,
        PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS, SHT_DYNAMIC, SHT_REL, SHT_RELA,
        SHT_RELR,
    },
    interval_math::{merge_sorted_intervals_in_place, HalfOpenInterval as Iv},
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
const PMASK: u64 = ELF_PAGE_SIZE - 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;
const SHT_SYMTAB_SHNDX: u32 = 18;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_FUNC: u8 = 2;
const STT_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;
const STV_PROT: u8 = 3;
const DYN_TAGS: [i64; 14] = [
    4,
    0x6fff_fef5,
    6,
    5,
    10,
    11,
    7,
    8,
    9,
    0x6fff_fff9,
    17,
    18,
    19,
    0x6fff_fffa,
];
const LVM: &str = "E_PCC_LOADER_VIEW_MISMATCH";
const EN: &str = "E_PCC_NOT_ELF64";
const ES: &str = "E_PCC_SYMTAB_INVALID";
const EH: &str = "E_PCC_ELF_BAD_DYNSYM_HASH";
const EX: &str = "E_PCC_ELF_DYNSYM_HASH_EXTENT_MISMATCH";
const HM: &str = "E_PCC_ELF_HASH_LOOKUP_MISMATCH";
const RS: &str = "E_PCC_ELF_BAD_RELOC_STRIDE";
const SS: &str = "E_PCC_ELF_BAD_SYM_STRIDE";
const DX: &str = "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH";
const MR: &str = "E_PCC_ELF_METADATA_NOT_READABLE";
const IF: &str = "E_PCC_ELF_IFUNC_FORBIDDEN";
const SC: &str = "E_PCC_ELF_SYSV_HASH_CYCLE";
const ST: &str = "E_PCC_STRTAB_MISSING";
const DS: &str = "E_PCC_DYNSYM_MISSING";
const RR: &str = "E_PCC_RELR_FORBIDDEN";
const DT: &str = "E_PCC_ELF_DUPLICATE_DYNAMIC_TAG";
const RA: &str = "E_PCC_ELF_BAD_RELACOUNT";
const RC: &str = "E_PCC_ELF_BAD_RELCOUNT";
const EV: &str = "E_PCC_ELF_BAD_VERSION";
const EA: &str = "E_PCC_UNSUPPORTED_ARCH";
const XN: &str = "E_PCC_ELF_PN_XNUM_FORBIDDEN";
const PG: &str = "E_PCC_ELF_PAGE_CONGRUENCE";
const VM: &str = "E_PCC_ELF_UNSUPPORTED_VERSION_META";
const IN: &str = "E_PCC_UNVERIFIED_INIT_ARRAY";
const FN: &str = "E_PCC_UNVERIFIED_FINI_ARRAY";
const TX: &str = "E_PCC_TEXTREL_FORBIDDEN";
const RV: &str = "E_PCC_ELF_RESOLVER_RELOCATION";
const BS: &str = "E_PCC_ELF_BAD_RELOC_SYMBOL";
const IS: &str = "E_PCC_SYMBOL_INVALID_SECTION";
const SO: &str = "E_PCC_SYMBOL_OOB";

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

type Sh<'a> = Elf64ShdrFull<'a>;
type Elf<'a> = Elf64Parsed<'a>;
type SymText = ExtractedSymbolText;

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
struct ResSym {
    idx: usize,
    sec: usize,
    r: RawSym,
}

fn e(c: &'static str) -> PccElfError {
    elf_err(c, c)
}

fn req<T>(v: Option<T>, c: &'static str) -> ElfRes<T> {
    v.ok_or_else(|| e(c))
}

fn chk(ok: bool, c: &'static str) -> ElfRes<()> {
    req(ok.then_some(()), c)
}

fn add(a: u64, b: u64, c: &'static str) -> ElfRes<u64> {
    req(a.checked_add(b), c)
}

fn usz(v: u64, c: &'static str) -> ElfRes<usize> {
    usize::try_from(v).map_err(|_| e(c))
}

fn woff(b: usize, i: usize, st: usize, c: &'static str) -> ElfRes<usize> {
    req(i.checked_mul(st).and_then(|d| b.checked_add(d)), c)
}

fn sl<'a>(b: &'a [u8], off: u64, len: u64, c: &'static str) -> ElfRes<&'a [u8]> {
    let (s, n) = (usz(off, c)?, usz(len, c)?);
    req(b.get(s..req(s.checked_add(n), c)?), c)
}

fn iv_len(lo: u64, len: u64) -> ElfRes<Option<Iv>> {
    (len > 0)
        .then(|| {
            Ok(Iv {
                lo,
                hi: add(lo, len, LVM)?,
            })
        })
        .transpose()
}

fn iv_ov(a: Iv, b: Iv) -> bool {
    a.lo < b.hi && a.hi > b.lo
}

#[derive(Clone, Copy)]
struct Bin<'a>(&'a [u8], &'static str);

impl<'a> Bin<'a> {
    fn u16(self, o: usize) -> ElfRes<u16> {
        req(read_u16_le(self.0, o), self.1)
    }

    fn u32(self, o: usize) -> ElfRes<u32> {
        req(read_u32_le(self.0, o), self.1)
    }

    fn u64(self, o: usize) -> ElfRes<u64> {
        req(read_u64_le(self.0, o), self.1)
    }

    fn at32(self, b: usize, i: usize) -> ElfRes<u32> {
        self.u32(woff(b, i, 4, self.1)?)
    }
}

fn read_sym(d: &[u8], b: usize) -> ElfRes<RawSym> {
    let r = Bin(d, ES);
    Ok(RawSym {
        nm: r.u32(b)? as usize,
        info: *req(d.get(b + 4), ES)?,
        other: *req(d.get(b + 5), ES)?,
        shndx: r.u16(b + 6)?,
        val: r.u64(b + 8)?,
        sz: r.u64(b + 16)?,
    })
}

struct Strtab<'a>(Vec<(usize, &'a str)>, Vec<usize>);

impl<'a> Strtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let (mut segs, mut slots, mut start) = (Vec::new(), vec![usize::MAX; raw.len()], 0usize);
        while let Some(rel) = raw[start..].iter().position(|&b| b == 0) {
            let (nul, mut cur) = (start + rel, start);
            while let Err(err) = std::str::from_utf8(&raw[cur..nul]) {
                cur += err.valid_up_to() + err.error_len().unwrap_or(nul - cur - err.valid_up_to());
            }
            let id = segs.len();
            segs.push((cur, std::str::from_utf8(&raw[cur..nul]).unwrap_or("")));
            slots[cur..=nul].fill(id);
            start = nul + 1;
        }
        Self(segs, slots)
    }

    fn opt(&self, off: usize) -> Option<&'a str> {
        self.1
            .get(off)
            .copied()
            .filter(|&id| id != usize::MAX)
            .and_then(|id| self.0[id].1.get(off - self.0[id].0..))
    }

    fn req(&self, off: usize) -> ElfRes<&'a str> {
        req(self.opt(off), "E_PCC_ELF_INVALID_DYNSTR_NAME")
    }
}

struct Budget(usize, usize, &'static str);

impl Budget {
    fn sym(len: usize) -> Self {
        Self(0, len / SYM_SZ, "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED")
    }

    fn rel(len: usize) -> Self {
        Self(0, len.saturating_mul(2), "E_PCC_ELF_RELOC_BUDGET_EXCEEDED")
    }

    fn charge(&mut self, n: usize) -> ElfRes<()> {
        self.0 = req(self.0.checked_add(n).filter(|&v| v <= self.1), self.2)?;
        Ok(())
    }
}

struct StrtabCache<'a>(BTreeMap<(usize, usize), Strtab<'a>>, Budget);

impl<'a> StrtabCache<'a> {
    fn new(max: usize) -> Self {
        Self(
            BTreeMap::new(),
            Budget(0, max, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"),
        )
    }

    fn span(sh: &Sh<'_>) -> (usize, usize) {
        (
            if sh.data.is_empty() {
                0
            } else {
                sh.sh_offset as usize
            },
            sh.data.len(),
        )
    }

    fn insert(&mut self, sh: &Sh<'a>, st: Strtab<'a>) -> ElfRes<()> {
        if let Entry::Vacant(v) = self.0.entry(Self::span(sh)) {
            self.1.charge(st.1.len())?;
            v.insert(st);
        }
        Ok(())
    }

    fn get(&mut self, elf: &Elf<'a>, idx: usize) -> ElfRes<&Strtab<'a>> {
        let st = req(
            elf.sections.get(idx).filter(|s| s.sh_type == SHT_STRTAB),
            ST,
        )?;
        let sp = Self::span(st);
        Ok(match self.0.entry(sp) {
            Entry::Occupied(o) => o.into_mut(),
            Entry::Vacant(v) => {
                self.1.charge(sp.1)?;
                v.insert(Strtab::new(st.data))
            }
        })
    }
}

fn map_hdr_err(err: ElfCoreError) -> PccElfError {
    e(match err {
        ElfCoreError::BadVersion => EV,
        ElfCoreError::BadMachine => EA,
        ElfCoreError::ExtendedPhnum => XN,
        _ => EN,
    })
}

fn ext_sh0(r: Bin<'_>, shoff: usize, raw: u16, sent: u16, off: usize) -> ElfRes<usize> {
    if raw == sent {
        Ok(r.u32(shoff + off)? as usize)
    } else {
        Ok(usize::from(raw))
    }
}

pub fn parse_elf64_full(bytes: &[u8]) -> ElfRes<Elf<'_>> {
    chk(
        bytes.len() >= ELF64_EHDR_SIZE
            && bytes[0..4] == ELF_MAGIC
            && bytes[4] == ELFCLASS64
            && bytes[5] == ELFDATA2LSB,
        EN,
    )?;
    let r = Bin(bytes, EN);
    chk(
        bytes[6] == EV_CURRENT && r.u32(20)? == u32::from(EV_CURRENT),
        EV,
    )?;
    let (et, em, e_phoff, shoff_u, phent, phnum_r, shent, shnum_r, shstr_r) = (
        r.u16(16)?,
        r.u16(18)?,
        r.u64(32)?,
        r.u64(40)?,
        r.u16(54)? as usize,
        r.u16(56)?,
        r.u16(58)? as usize,
        r.u16(60)?,
        r.u16(62)?,
    );
    if matches!(et, ET_DYN | ET_EXEC) {
        chk(phnum_r != PN_XNUM, XN)?;
        if em == EM_X86_64 && phnum_r > 0 {
            core_ehdr(bytes).map_err(map_hdr_err)?;
        }
    }
    chk(shoff_u != 0 && shent >= ELF64_SHDR_MIN_SIZE, EN)?;
    let shoff = usz(shoff_u, EN)?;
    let (shnum, shstr, phnum) = (
        if shnum_r == 0 {
            usz(r.u64(shoff + 32)?, EN)?
        } else {
            usize::from(shnum_r)
        },
        ext_sh0(r, shoff, shstr_r, SHN_XINDEX, 40)?,
        ext_sh0(r, shoff, phnum_r, PN_XNUM, 44)?,
    );
    chk(
        shnum != 0 && woff(shoff, shnum, shent, EN)? <= bytes.len() && shstr < shnum,
        EN,
    )?;
    let (mut phdrs, mut ph_bytes) = (Vec::new(), 0u64);
    if phnum > 0 {
        chk(e_phoff != 0 && phent == PHENT, EN)?;
        let phoff = usz(e_phoff, EN)?;
        let end = woff(phoff, phnum, PHENT, EN)?;
        chk(end <= bytes.len(), EN)?;
        ph_bytes = (end - phoff) as u64;
        for i in 0..phnum {
            let b = phoff + i * PHENT;
            let ph = Elf64Phdr {
                p_type: r.u32(b)?,
                p_flags: r.u32(b + 4)?,
                p_offset: r.u64(b + 8)?,
                p_vaddr: r.u64(b + 16)?,
                p_paddr: r.u64(b + 24)?,
                p_filesz: r.u64(b + 32)?,
                p_memsz: r.u64(b + 40)?,
                p_align: r.u64(b + 48)?,
            };
            if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 {
                let _ = sl(bytes, ph.p_offset, ph.p_filesz, EN)?;
            }
            phdrs.push(ph);
        }
    }
    let sb = shoff + shstr * shent;
    let shstrtab = Strtab::new(sl(bytes, r.u64(sb + 24)?, r.u64(sb + 32)?, EN)?);
    let (mut sections, mut shndx_map) = (Vec::new(), BTreeMap::new());
    for index in 0..shnum {
        let b = shoff + index * shent;
        let (sh_name, sh_type, sh_offset, sh_size, sh_link) = (
            r.u32(b)?,
            r.u32(b + 4)?,
            r.u64(b + 24)?,
            r.u64(b + 32)?,
            r.u32(b + 40)?,
        );
        let data = if sh_type == SHT_NOBITS || sh_size == 0 {
            &bytes[0..0]
        } else {
            sl(bytes, sh_offset, sh_size, EN)?
        };
        chk(
            sh_type != SHT_SYMTAB_SHNDX || shndx_map.insert(sh_link as usize, index).is_none(),
            ES,
        )?;
        sections.push(Sh {
            index,
            name: shstrtab.opt(sh_name as usize).unwrap_or(""),
            sh_name,
            sh_type,
            sh_flags: r.u64(b + 8)?,
            sh_addr: r.u64(b + 16)?,
            sh_offset,
            sh_size,
            sh_link,
            sh_info: r.u32(b + 44)?,
            sh_addralign: r.u64(b + 48)?,
            sh_entsize: r.u64(b + 56)?,
            data,
        });
    }
    Ok(Elf {
        file_len: bytes.len(),
        e_type: et,
        e_machine: em,
        e_phoff,
        phdr_table_bytes: ph_bytes,
        e_shentsize: shent,
        e_shstrndx: shstr,
        phdrs,
        sections,
        symtab_shndx_by_symtab: shndx_map,
    })
}

fn dyn_bad_tag(tag: i64, val: u64) -> &'static str {
    match tag {
        1 => "E_PCC_DT_NEEDED_FORBIDDEN",
        0x7fff_ffff | 0x7fff_fffd | 0x6fff_fefc | 0x6fff_fefb => "E_PCC_ELF_FORBIDDEN_DYNAMIC_DEP",
        22 => TX,
        30 if (val & 4) != 0 => TX,
        12 | 25 | 27 | 32 | 33 => IN,
        13 | 26 | 28 => FN,
        35..=37 => RR,
        2 | 3 | 20 | 23 | 24 => "E_PCC_ELF_FORBIDDEN_PLT_GOT",
        0x6fff_fff0 | 0x6fff_fffc..=0x6fff_ffff => VM,
        _ => "E_PCC_ELF_UNSUPPORTED_DYNAMIC_TAG",
    }
}

fn scan_dyn(dyn_bytes: &[u8]) -> ElfRes<[Option<u64>; 14]> {
    chk(
        dyn_bytes.len() >= DYN_SZ && dyn_bytes.len().is_multiple_of(DYN_SZ),
        LVM,
    )?;
    let (mut t, mut saw_null) = ([None::<u64>; 14], false);
    for ch in dyn_bytes.chunks_exact(DYN_SZ) {
        let r = Bin(ch, LVM);
        let (tag, val) = (r.u64(0)? as i64, r.u64(8)?);
        if tag == 0 {
            saw_null = true;
            break;
        }
        let Some(slot) = DYN_TAGS.iter().position(|&k| k == tag) else {
            return Err(e(dyn_bad_tag(tag, val)));
        };
        if let Some((sz, ec)) = match slot {
            5 => Some((SYM_SZ as u64, SS)),
            8 => Some((RELA_SZ as u64, RS)),
            12 => Some((REL_SZ as u64, RS)),
            _ => None,
        } {
            chk(val == sz, ec)?;
        }
        chk(
            t[slot].replace(val).is_none(),
            match slot {
                0 | 1 => EH,
                9 => RA,
                13 => RC,
                _ => DT,
            },
        )?;
    }
    chk(saw_null, "E_PCC_ELF_DYNAMIC_UNTERMINATED")?;
    if t[2].is_some() {
        chk(t[5].is_some(), "E_PCC_ELF_MISSING_DT_SYMENT")?;
        chk(
            t[0].is_some() || t[1].is_some(),
            "E_PCC_ELF_MISSING_DYNSYM_HASH",
        )?;
        chk(t[3].is_some(), LVM)?;
        chk(t[4].is_some_and(|s| s > 0), DX)?;
    }
    for (i, abi, ce) in [(6usize, RELA_SZ as u64, RA), (10, REL_SZ as u64, RC)] {
        let (a, s, ent, c) = (t[i], t[i + 1], t[i + 2], t[i + 3]);
        if let Some(n) = c {
            chk(
                a.is_some() && s.is_some_and(|r| n.checked_mul(abi).is_some_and(|p| p <= r)),
                ce,
            )?;
        }
        if a.is_some() || s.is_some() || ent.is_some() || c.is_some() {
            chk(
                a.is_some() && s.is_some() && ent.is_some(),
                "E_PCC_ELF_INCOMPLETE_RELOC_GROUP",
            )?;
            chk(ent == Some(abi), RS)?;
        }
    }
    Ok(t)
}

fn sym_cnt(sh: &Sh<'_>) -> ElfRes<usize> {
    chk(
        usz(sh.sh_entsize, SS)? == SYM_SZ && sh.data.len().is_multiple_of(SYM_SZ),
        SS,
    )?;
    Ok(sh.data.len() / SYM_SZ)
}

fn is_exp(r: RawSym) -> bool {
    r.shndx != 0
        && r.val != 0
        && matches!(r.info >> 4, STB_GLOBAL | STB_WEAK)
        && matches!(r.other & 3, STV_DEFAULT | STV_PROT)
}

fn chk_fn(sym: ResSym, loaded: bool) -> ElfRes<()> {
    let r = sym.r;
    let ok =
        (r.info >> 4) == STB_GLOBAL && (r.info & 0xf) == STT_FUNC && (r.other & 3) == STV_DEFAULT;
    chk(
        !(loaded && ok && r.val == 0 && r.shndx != 0),
        "E_PCC_ELF_SYMBOL_ZERO_VADDR",
    )?;
    chk(
        ok && (!loaded || is_exp(r)),
        "E_PCC_ELF_SYMBOL_NOT_EXPORTED_FUNC",
    )
}

enum StMode<'b, 'a> {
    Strict(&'b Strtab<'a>),
    Cached(&'b mut StrtabCache<'a>),
}

fn find_sym<'a>(
    elf: &Elf<'a>,
    st: &Sh<'a>,
    fn_name: &str,
    mode: StMode<'_, 'a>,
    budget: &mut Budget,
) -> ElfRes<Option<ResSym>> {
    let (count, shndx_tbl) = (
        sym_cnt(st)?,
        elf.symtab_shndx_by_symtab
            .get(&st.index)
            .and_then(|&i| elf.sections.get(i)),
    );
    budget.charge(count)?;
    let (strict, stab) = match mode {
        StMode::Strict(d) => (true, d),
        StMode::Cached(c) => (false, c.get(elf, st.sh_link as usize)?),
    };
    let (mut hits, mut out) = (0usize, None);
    for idx in 0..count {
        let r = read_sym(st.data, idx * SYM_SZ)?;
        let nm = if strict {
            Some(stab.req(r.nm)?)
        } else {
            stab.opt(r.nm)
        };
        chk(
            (r.info & 0xf) != STT_IFUNC,
            if nm == Some(fn_name) {
                "E_PCC_IFUNC_FORBIDDEN"
            } else {
                IF
            },
        )?;
        if nm != Some(fn_name) {
            continue;
        }
        hits += 1;
        chk(hits <= 1, "E_PCC_DUPLICATE_SYMBOL")?;
        chk((r.info >> 4) != STB_WEAK, "E_PCC_WEAK_SYMBOL_FORBIDDEN")?;
        if r.shndx == 0 {
            continue;
        }
        let sec = if r.shndx == SHN_XINDEX {
            req(
                shndx_tbl.and_then(|t| idx.checked_mul(4).and_then(|o| read_u32_le(t.data, o))),
                ES,
            )? as usize
        } else if r.shndx >= SHN_LORESERVE {
            return Err(e(IS));
        } else {
            usize::from(r.shndx)
        };
        out = Some(ResSym { idx, sec, r });
    }
    Ok(out)
}

fn scan_ifuncs(elf: &Elf<'_>, skip: usize, inc_symtab: bool, budget: &mut Budget) -> ElfRes<()> {
    for st in elf.sections.iter().filter(|s| {
        s.index != skip && (s.sh_type == SHT_DYNSYM || (inc_symtab && s.sh_type == SHT_SYMTAB))
    }) {
        let c = sym_cnt(st)?;
        budget.charge(c)?;
        for i in 0..c {
            chk((read_sym(st.data, i * SYM_SZ)?.info & 0xf) != STT_IFUNC, IF)?;
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Mapped<'a>(&'a [u8], &'a [Ld]);

impl<'a> Mapped<'a> {
    fn slice(self, va: u64, sz: u64, unm: &'static str) -> ElfRes<&'a [u8]> {
        let from = |s: &Ld| -> Option<&'a [u8]> {
            (va >= s.p_vaddr && va.checked_add(sz)? <= s.p_vaddr.checked_add(s.p_filesz)?)
                .then(|| {
                    let o = usize::try_from(s.p_offset.checked_add(va - s.p_vaddr)?).ok()?;
                    self.0.get(o..o.checked_add(usize::try_from(sz).ok()?)?)
                })
                .flatten()
        };
        if sz == 0 {
            for s in self.1 {
                if let Some(res) = from(s) {
                    chk((s.p_flags & PF_R) != 0, MR)?;
                    return Ok(res);
                }
            }
            return Err(e(unm));
        }
        match find_containing_pt_load(self.1, va, sz, PF_R, 0) {
            Ok(i) => req(from(&self.1[i]), unm),
            Err(ElfCoreError::SegmentFlagsMismatch)
                if find_containing_pt_load(self.1, va, sz, 0, 0)
                    .ok()
                    .and_then(|i| from(&self.1[i]))
                    .is_some() =>
            {
                Err(e(MR))
            }
            Err(_) => Err(e(unm)),
        }
    }
}

#[derive(Clone, Copy)]
struct Sysv<'a>(u64, u64, u32, u32, usize, &'a [u8]);

#[derive(Clone, Copy)]
struct Gnu<'a>(u64, u64, u32, u32, u32, u32, usize, usize, u64, &'a [u8]);

fn chk_sysv<'a>(mv: Mapped<'a>, va: u64, nsyms: u64) -> ElfRes<Sysv<'a>> {
    let h = Bin(mv.slice(va, 8, EH)?, EH);
    let (nb, nc) = (h.u32(0)?, h.u32(4)?);
    chk(nb != 0, EH)?;
    let len = add(
        req((u64::from(nb) + u64::from(nc)).checked_mul(4), EH)?,
        8,
        EH,
    )?;
    let (nbu, ncu) = (nb as usize, nc as usize);
    let (tbl, chains, mut vis) = (
        mv.slice(va, len, EH)?,
        woff(8, nbu, 4, EH)?,
        vec![false; ncu],
    );
    let t = Bin(tbl, EH);
    for k in 0..nbu + ncu {
        let i = t.at32(8, k)?;
        chk((nc == 0 && i == 0) || i < nc, EH)?;
    }
    for b in 0..nbu {
        let (mut cur, mut steps) = (t.at32(8, b)? as usize, 0usize);
        while cur != 0 {
            chk(!vis[cur] && steps < ncu, SC)?;
            vis[cur] = true;
            steps += 1;
            cur = t.at32(chains, cur)? as usize;
        }
    }
    chk(u64::from(nc) == nsyms, EX)?;
    Ok(Sysv(va, len, nb, nc, chains, tbl))
}

fn chk_gnu<'a>(mv: Mapped<'a>, va: u64, nsyms: u64) -> ElfRes<Gnu<'a>> {
    let h = Bin(mv.slice(va, 16, EH)?, EH);
    let (nb, so, bs, bsh) = (h.u32(0)?, h.u32(4)?, h.u32(8)?, h.u32(12)?);
    chk(bs != 0 && bs.is_power_of_two() && bsh < 32 && nb != 0, EH)?;
    let b_u64 = add(req(u64::from(bs).checked_mul(8), EH)?, 16, EH)?;
    let c_u64 = add(b_u64, req(u64::from(nb).checked_mul(4), EH)?, EH)?;
    let pfx = Bin(mv.slice(va, c_u64, EH)?, EH);
    chk(u64::from(so) <= nsyms, EX)?;
    let hashed = nsyms - u64::from(so);
    let len = add(c_u64, req(hashed.checked_mul(4), EH)?, EH)?;
    let tbl = mv.slice(va, len, EX)?;
    let (b_rel, c_rel, mut vis) = (
        usz(b_u64, EH)?,
        usz(c_u64, EH)?,
        vec![false; usz(hashed, EH)?],
    );
    let tb = Bin(tbl, EX);
    for b in 0..nb as usize {
        let si = pfx.at32(b_rel, b)?;
        if si == 0 {
            continue;
        }
        chk(si >= so, EH)?;
        chk(u64::from(si) < nsyms, EX)?;
        for i in (si - so) as usize.. {
            chk(i < vis.len(), EX)?;
            chk(!vis[i], EH)?;
            vis[i] = true;
            if (tb.at32(c_rel, i)? & 1) != 0 {
                break;
            }
        }
    }
    Ok(Gnu(va, len, nb, so, bs, bsh, b_rel, c_rel, nsyms, tbl))
}

fn chk_hash_lookup(
    sysv: Option<Sysv<'_>>,
    gnu: Option<Gnu<'_>>,
    dynsym: &Sh<'_>,
    dynstr: &Strtab<'_>,
    fn_name: &str,
    exp: usize,
) -> ElfRes<()> {
    let eq = |cur: usize| -> ElfRes<bool> {
        let r = read_sym(dynsym.data, req(cur.checked_mul(SYM_SZ), ES)?)?;
        Ok(is_exp(r) && dynstr.req(r.nm)? == fn_name)
    };
    if let Some(Sysv(_, _, nb, nc, chains, tbl)) = sysv {
        let t = Bin(tbl, EH);
        let (mut cur, mut steps, mut found) = (
            t.at32(8, (elf_sysv_hash(fn_name.as_bytes()) % nb) as usize)? as usize,
            0usize,
            None,
        );
        while cur != 0 {
            chk(steps < nc as usize && cur < nc as usize, SC)?;
            steps += 1;
            if eq(cur)? {
                found = Some(cur);
                break;
            }
            cur = t.at32(chains, cur)? as usize;
        }
        chk(found == Some(exp), HM)?;
    }
    if let Some(Gnu(_, _, nb, so, bs, bsh, b_rel, c_rel, nsyms, tbl)) = gnu {
        let (h, mut found, t) = (elf_gnu_hash(fn_name.as_bytes()), None, Bin(tbl, EH));
        let mask = (1u64 << (h % 64)) | (1u64 << ((h >> bsh) % 64));
        let bo = woff(16, ((h / 64) as usize) & (bs as usize - 1), 8, HM)?;
        if (t.u64(bo)? & mask) == mask {
            let mut si = t.at32(b_rel, (h % nb) as usize)?;
            while si != 0 && si >= so && u64::from(si) < nsyms {
                let cv = t.at32(c_rel, (si - so) as usize)?;
                if (cv & !1) == (h & !1) && eq(si as usize)? {
                    found = Some(si as usize);
                    break;
                }
                if (cv & 1) != 0 {
                    break;
                }
                let Some(nx) = si.checked_add(1) else { break };
                si = nx;
            }
        }
        chk(found == Some(exp), HM)?;
    }
    Ok(())
}

struct RelPol(Vec<Iv>, Vec<Iv>);

impl RelPol {
    fn new(mut wr: Vec<Iv>, mut meta: Vec<Iv>) -> ElfRes<Self> {
        wr.sort_unstable_by_key(|s| (s.lo, s.hi));
        meta.sort_unstable_by_key(|s| (s.lo, s.hi));
        let n = merge_sorted_intervals_in_place(&mut meta).map_err(|_| e(LVM))?;
        meta.truncate(n);
        Ok(Self(wr, meta))
    }

    fn check(&self, sp: Iv) -> ElfRes<()> {
        let i = self.0.partition_point(|s| s.lo <= sp.lo);
        chk(
            i > 0 && sp.lo >= self.0[i - 1].lo && sp.hi <= self.0[i - 1].hi,
            "E_PCC_ELF_RELOC_NONWRITABLE_DEST",
        )?;
        if let Some(&m) = self.1.get(self.1.partition_point(|m| m.hi <= sp.lo)) {
            chk(!iv_ov(m, sp), "E_PCC_ELF_RELOC_OVERWRITES_LOADER_METADATA")?;
        }
        Ok(())
    }
}

fn scan_reloc(
    tbl: &[u8],
    ent: usize,
    abi: usize,
    symtab: Option<&Sh<'_>>,
    fn_ov: Option<Iv>,
    pol: Option<&RelPol>,
    pfx: Option<(u64, &'static str)>,
    budget: &mut Budget,
) -> ElfRes<()> {
    chk(ent == abi && tbl.len().is_multiple_of(abi), RS)?;
    let pref = match pfx {
        Some((c, code)) if c > 0 => {
            let p = usz(c, code)?;
            chk(p <= tbl.len() / abi, code)?;
            Some((p, code))
        }
        _ => None,
    };
    budget.charge(tbl.len())?;
    for (i, ch) in tbl.chunks_exact(abi).enumerate() {
        let r = Bin(ch, LVM);
        let (off, info) = (r.u64(0)?, r.u64(8)?);
        let (r_ty, r_sym) = (info as u32, (info >> 32) as u32);
        if let Some((p, code)) = pref {
            chk(i >= p || r_ty == 8, code)?;
        }
        let w: u64 = match r_ty {
            37 => return Err(e(RV)),
            0 => 0,
            1 | 6 | 7 | 8 | 24 => 8,
            2 | 3 | 4 | 9 | 10 | 11 | 41 | 42 => 4,
            _ => return Err(e("E_PCC_ELF_UNSUPPORTED_RELOCATION")),
        };
        if pol.is_none() && !matches!(r_ty, 0 | 8) {
            let st = req(symtab, BS)?;
            chk((r_sym as usize) < sym_cnt(st)?, BS)?;
            chk(
                (read_sym(st.data, r_sym as usize * SYM_SZ)?.info & 0xf) != STT_IFUNC,
                RV,
            )?;
        }
        let sp = Iv {
            lo: off,
            hi: add(off, w, "E_PCC_ELF_RELOC_OVERFLOW")?,
        };
        if let Some(f) = fn_ov {
            chk(!(w > 0 && iv_ov(sp, f)), "E_PCC_RELOC_IN_FUNC")?;
        }
        if let Some(p) = pol {
            chk(
                matches!(r_ty, 0 | 8) && r_sym == 0,
                "E_PCC_ELF_EXTERNAL_RELOC_FORBIDDEN",
            )?;
            if w > 0 {
                p.check(sp)?;
            }
        }
    }
    Ok(())
}

fn scan_sec_reloc(
    elf: &Elf<'_>,
    r: &Sh<'_>,
    fn_ov: Option<Iv>,
    pol: Option<&RelPol>,
    budget: &mut Budget,
) -> ElfRes<()> {
    let abi = match r.sh_type {
        SHT_RELA => RELA_SZ,
        SHT_REL => REL_SZ,
        _ => return Ok(()),
    };
    scan_reloc(
        r.data,
        usz(r.sh_entsize, RS)?,
        abi,
        elf.sections
            .get(r.sh_link as usize)
            .filter(|s| matches!(s.sh_type, SHT_DYNSYM | SHT_SYMTAB)),
        fn_ov,
        pol,
        None,
        budget,
    )
}

pub fn extract_elf_symbol_text(elf: &[u8], fn_name: &str) -> ElfRes<SymText> {
    extract_elf_symbol_text_with_max_bytes(elf, fn_name, MAX_PCC_TEXT_BYTES)
}

pub fn extract_elf_symbol_text_with_max_bytes(elf: &[u8], f: &str, m: usize) -> ElfRes<SymText> {
    match audit_phdrs(elf, f, false)? {
        (p, l) if matches!(p.e_type, ET_DYN | ET_EXEC) => extract_loaded(elf, &p, &l, f, m),
        (p, _) => extract_rel(&p, f, m),
    }
}

pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: usize,
) -> ElfRes<SymText> {
    let (p, l) = audit_phdrs(elf, f, true)?;
    extract_loaded(elf, &p, &l, f, m)
}

fn finish(
    f: &str,
    sec: &Sh<'_>,
    sz: u64,
    max: usize,
    foff: u64,
    va: u64,
    raw: &[u8],
) -> ElfRes<SymText> {
    chk(sz != 0, "E_PCC_SYMBOL_EMPTY")?;
    chk(sz <= max as u64, "E_PCC_TEXT_TOO_LARGE")?;
    chk(
        sec.sh_type != SHT_NOBITS
            && (sec.sh_flags & 4) != 0
            && (sec.name == ".text" || sec.name.starts_with(".text.")),
        "E_PCC_SYMBOL_NOT_TEXT",
    )?;
    let bytes = raw.to_vec();
    Ok(SymText {
        fn_name: f.into(),
        section_name: sec.name.into(),
        section_index: sec.index,
        file_offset: foff,
        vaddr: va,
        hex: bytes_to_hex(&bytes),
        blake3: hash_pcc_text_bytes(&bytes),
        bytes,
    })
}

fn map_pt_err(err: ElfCoreError, loads: &[Ld]) -> PccElfError {
    e(match err {
        ElfCoreError::SegmentWxViolation => "E_PCC_WX_SEGMENT",
        ElfCoreError::SegmentFileOutOfBounds => EN,
        ElfCoreError::SegmentPageCongruenceViolation => PG,
        ElfCoreError::SegmentUnsortedOrPageOverlap
            if loads.windows(2).any(|w| w[1].p_vaddr < w[0].p_vaddr) =>
        {
            "E_PCC_ELF_PT_LOAD_UNORDERED"
        }
        ElfCoreError::SegmentUnsortedOrPageOverlap
            if loads
                .windows(2)
                .any(|w| w[0].p_vaddr.saturating_add(w[0].p_memsz) > w[1].p_vaddr) =>
        {
            "E_PCC_OVERLAPPING_PT_LOAD"
        }
        ElfCoreError::SegmentUnsortedOrPageOverlap => "E_PCC_ELF_PAGE_OVERLAP",
        _ => LVM,
    })
}

fn audit_phdrs<'a>(
    elf_bytes: &'a [u8],
    fn_name: &str,
    loader_only: bool,
) -> ElfRes<(Elf<'a>, Vec<Ld>)> {
    chk(!fn_name.trim().is_empty(), "E_PCC_INVALID_FN")?;
    let elf = parse_elf64_full(elf_bytes)?;
    chk(elf.e_machine == EM_X86_64, EA)?;
    chk(
        matches!(elf.e_type, 1 | ET_EXEC | ET_DYN),
        "E_PCC_UNSUPPORTED_ELF_TYPE",
    )?;
    chk(
        !(loader_only && elf.e_type == 1),
        "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW",
    )?;
    let (mut loads, mut execs, mut stacks, mut has_dyn) = (Vec::new(), 0usize, 0usize, false);
    for ph in &elf.phdrs {
        match ph.p_type {
            PT_LOAD => {
                chk(ph.p_memsz != 0, "E_PCC_ELF_EMPTY_PT_LOAD")?;
                chk(
                    ph.p_align <= 1
                        || (ph.p_align.is_power_of_two()
                            && ph.p_offset % ph.p_align == ph.p_vaddr % ph.p_align),
                    PG,
                )?;
                execs += usize::from((ph.p_flags & PF_X) != 0);
                loads.push(Ld {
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
            PT_GNU_STACK => return Err(e("E_PCC_EXEC_STACK_FORBIDDEN")),
            PT_TLS => return Err(e("E_PCC_TLS_FORBIDDEN")),
            PT_INTERP => return Err(e("E_PCC_ELF_INTERP_FORBIDDEN")),
            _ => return Err(e("E_PCC_ELF_UNSUPPORTED_PHDR")),
        }
    }
    chk(
        !(elf.e_type == ET_DYN || has_dyn) || stacks != 0,
        "E_PCC_MISSING_NONEXEC_STACK",
    )?;
    chk(stacks <= 1, "E_PCC_DUPLICATE_GNU_STACK")?;
    validate_pt_load_geometry(&loads, elf_bytes.len() as u64)
        .map_err(|err| map_pt_err(err, &loads))?;
    chk(
        execs <= 1 && (!matches!(elf.e_type, ET_DYN | ET_EXEC) || execs == 1),
        if execs > 1 {
            "E_PCC_MULTIPLE_EXEC_SEGMENTS"
        } else {
            LVM
        },
    )?;
    Ok((elf, loads))
}

fn extract_loaded(
    elf_bytes: &[u8],
    elf: &Elf<'_>,
    loads: &[Ld],
    fn_name: &str,
    max: usize,
) -> ElfRes<SymText> {
    let (mv, secs) = (Mapped(elf_bytes, loads), &elf.sections);
    chk(!elf.phdrs.is_empty(), LVM)?;
    for s in secs {
        if s.sh_size > 0 {
            chk(
                !(matches!(s.name, ".init_array" | ".preinit_array" | ".init")
                    || matches!(s.sh_type, 14 | 16)),
                IN,
            )?;
            chk(
                !(matches!(s.name, ".fini_array" | ".fini") || s.sh_type == 15),
                FN,
            )?;
        }
        chk(s.sh_type != SHT_RELR, RR)?;
        chk(!matches!(s.sh_type, 0x6fff_fffd..=0x6fff_ffff), VM)?;
    }
    let mut dphs = elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC);
    let dph = req(dphs.next(), LVM)?;
    chk(dphs.next().is_none(), "E_PCC_ELF_MULTIPLE_PT_DYNAMIC")?;
    chk(dph.p_memsz == dph.p_filesz, LVM)?;
    let dsl = sl(elf_bytes, dph.p_offset, dph.p_filesz, LVM)?;
    chk(mv.slice(dph.p_vaddr, dph.p_filesz, LVM)? == dsl, LVM)?;
    let di = scan_dyn(dsl)?;
    for s in secs
        .iter()
        .filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty())
    {
        let _ = scan_dyn(s.data)?;
    }
    let dynsym = req(secs.iter().find(|s| s.sh_type == SHT_DYNSYM), DS)?;
    let (dt_sym, dt_str, dt_strsz, dynstr) = (
        req(di[2], LVM)?,
        req(di[3], LVM)?,
        req(di[4].filter(|&s| s > 0), DX)?,
        req(secs.get(dynsym.sh_link as usize), LVM)?,
    );
    chk(dynstr.sh_type == SHT_STRTAB, ST)?;
    chk(dynsym.sh_addr == dt_sym && dynstr.sh_addr == dt_str, LVM)?;
    chk(
        dynstr.sh_size == dt_strsz
            && secs
                .iter()
                .filter(|s| s.name == ".dynstr")
                .all(|s| s.sh_addr == dt_str && s.sh_size == dt_strsz),
        DX,
    )?;
    let (nsyms, m_dynstr) = (sym_cnt(dynsym)? as u64, mv.slice(dt_str, dt_strsz, DX)?);
    chk(
        mv.slice(dt_sym, dynsym.sh_size, LVM)? == dynsym.data && m_dynstr == dynstr.data,
        LVM,
    )?;
    let (sysv, gnu, v_dynstr, mut sym_b) = (
        di[0].map(|v| chk_sysv(mv, v, nsyms)).transpose()?,
        di[1].map(|v| chk_gnu(mv, v, nsyms)).transpose()?,
        Strtab::new(m_dynstr),
        Budget::sym(elf.file_len),
    );
    let dsym = req(
        find_sym(elf, dynsym, fn_name, StMode::Strict(&v_dynstr), &mut sym_b)?,
        DS,
    )?;
    chk_fn(dsym, true)?;
    chk_hash_lookup(sysv, gnu, dynsym, &v_dynstr, fn_name, dsym.idx)?;
    let (sec, fs, fsz) = (req(secs.get(dsym.sec), LVM)?, dsym.r.val, dsym.r.sz);
    let fe = add(fs, fsz, LVM)?;
    let eseg = loads[req(
        find_containing_pt_load(loads, fs, fsz, PF_X, PF_W).ok(),
        LVM,
    )?];
    chk(
        eseg.p_vaddr
            .checked_add(eseg.p_filesz)
            .is_some_and(|x| fe <= x),
        LVM,
    )?;
    let foff = add(eseg.p_offset, fs - eseg.p_vaddr, LVM)?;
    let (lbytes, mut cache) = (
        sl(elf_bytes, foff, fsz, LVM)?,
        StrtabCache::new(elf.file_len),
    );
    let result = finish(fn_name, sec, fsz, max, foff, fs, lbytes)?;
    cache.insert(dynstr, v_dynstr)?;
    for ssec in secs.iter().filter(|s| s.sh_type == SHT_SYMTAB) {
        if let Some(s) = find_sym(elf, ssec, fn_name, StMode::Cached(&mut cache), &mut sym_b)? {
            chk_fn(s, true)?;
            chk(s.r.val == fs && s.r.sz == fsz && s.sec == dsym.sec, LVM)?;
        }
    }
    scan_ifuncs(elf, dynsym.index, false, &mut sym_b)?;
    let (srel, fn_iv) = (
        req(fs.checked_sub(sec.sh_addr), LVM)?,
        Iv { lo: fs, hi: fe },
    );
    chk(
        sec.sh_offset.checked_add(srel) == Some(foff)
            && sl(sec.data, srel, fsz, LVM)? == lbytes
            && secs
                .iter()
                .filter(|o| {
                    o.index != sec.index
                        && o.sh_type != SHT_NOBITS
                        && o.sh_size > 0
                        && (o.sh_flags & 4) != 0
                })
                .all(|o| {
                    !iv_ov(
                        fn_iv,
                        Iv {
                            lo: o.sh_addr,
                            hi: o.sh_addr.saturating_add(o.sh_size),
                        },
                    )
                }),
        LVM,
    )?;
    let dyn_sp = req(iv_len(dph.p_vaddr, dph.p_memsz)?, LVM)?;
    let cont = loads[req(
        find_containing_pt_load(loads, dph.p_vaddr, dph.p_memsz, 0, 0).ok(),
        LVM,
    )?];
    chk(
        (dph.p_flags & (PF_R | PF_X)) == PF_R && (dph.p_flags & 7) == (cont.p_flags & 7),
        "E_PCC_ELF_DYNAMIC_PERMS_MISMATCH",
    )?;
    let writable: Vec<Iv> = loads
        .iter()
        .filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0)
        .filter_map(|p| iv_len(p.p_vaddr, p.p_memsz).transpose())
        .collect::<ElfRes<_>>()?;
    let (mut meta, sym_len, ph_end) = (
        Vec::new(),
        req(nsyms.checked_mul(SYM_SZ as u64), LVM)?,
        add(elf.e_phoff, elf.phdr_table_bytes, LVM)?,
    );
    for (a, l) in [
        di[6].zip(di[7]),
        di[10].zip(di[11]),
        Some((dt_sym, sym_len)),
        Some((dt_str, dt_strsz)),
        sysv.map(|s| (s.0, s.1)),
        gnu.map(|g| (g.0, g.1)),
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
        meta.extend(iv_len(a, l)?);
    }
    for (f0, f1, chk_r) in [
        (0u64, ELF64_EHDR_SIZE as u64, false),
        (elf.e_phoff, ph_end, true),
    ] {
        for p in loads.iter().filter(|_| f0 < f1) {
            let (sf1, mo, ms) = (
                add(p.p_offset, p.p_filesz, LVM)?,
                p.p_offset & !PMASK,
                p.p_vaddr & !PMASK,
            );
            if chk_r && mo <= f0 && f1 <= sf1 {
                chk((p.p_flags & PF_R) != 0, MR)?;
            }
            let (os, oe) = (f0.max(mo), f1.min(sf1));
            if os < oe {
                meta.push(Iv {
                    lo: add(ms, os - mo, LVM)?,
                    hi: add(ms, oe - mo, LVM)?,
                });
            }
        }
    }
    chk(
        !(fs < fe && iv_ov(dyn_sp, fn_iv)) && meta.iter().all(|&sp| !iv_ov(dyn_sp, sp)),
        "E_PCC_ELF_DYNAMIC_OVERLAPS_METADATA",
    )?;
    meta.push(dyn_sp);
    let (pol, mut r_b) = (RelPol::new(writable, meta)?, Budget::rel(elf.file_len));
    for (i, abi, ce) in [(6usize, RELA_SZ, RA), (10, REL_SZ, RC)] {
        if let (Some(a), Some(s)) = (di[i], di[i + 1].filter(|&s| s > 0)) {
            scan_reloc(
                mv.slice(a, s, LVM)?,
                usz(req(di[i + 2], RS)?, RS)?,
                abi,
                Some(dynsym),
                Some(fn_iv),
                Some(&pol),
                di[i + 3].map(|c| (c, ce)),
                &mut r_b,
            )?;
        }
    }
    for rsec in secs {
        scan_sec_reloc(elf, rsec, Some(fn_iv), Some(&pol), &mut r_b)?;
    }
    Ok(result)
}

fn extract_rel(elf: &Elf<'_>, fn_name: &str, max: usize) -> ElfRes<SymText> {
    let symtab = req(
        elf.sections.iter().find(|s| s.sh_type == SHT_SYMTAB),
        "E_PCC_SYMTAB_MISSING",
    )?;
    let (mut cache, mut sym_b, mut rel_b) = (
        StrtabCache::new(elf.file_len),
        Budget::sym(elf.file_len),
        Budget::rel(elf.file_len),
    );
    let sym = req(
        find_sym(elf, symtab, fn_name, StMode::Cached(&mut cache), &mut sym_b)?,
        "E_PCC_SYMBOL_MISSING",
    )?;
    chk_fn(sym, false)?;
    scan_ifuncs(elf, symtab.index, true, &mut sym_b)?;
    let sec = req(elf.sections.get(sym.sec), IS)?;
    let slice = sl(sec.data, sym.r.val, sym.r.sz, SO)?;
    for r in &elf.sections {
        chk(r.sh_type != SHT_RELR, RR)?;
        scan_sec_reloc(
            elf,
            r,
            (r.sh_info as usize == sym.sec).then_some(Iv {
                lo: sym.r.val,
                hi: sym.r.val.saturating_add(sym.r.sz),
            }),
            None,
            &mut rel_b,
        )?;
    }
    finish(
        fn_name,
        sec,
        sym.r.sz,
        max,
        add(sec.sh_offset, sym.r.val, SO)?,
        sym.r.val,
        slice,
    )
}
