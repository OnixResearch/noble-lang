use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, ElfRes, PccElfError};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use noble_pcc_elf_core::{
    elf64_loader::{
        elf_gnu_hash, elf_sysv_hash, find_containing_pt_load, parse_elf64_header as core_ehdr,
        validate_pt_load_geometry, ElfCoreError as Ec, PtLoadEntry as Ld, *,
    },
    interval_math::{merge_sorted_intervals_in_place, HalfOpenInterval as Iv},
};
use std::collections::{btree_map::Entry, BTreeMap};
use std::str::from_utf8;
pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const ELF64_SHDR_MIN_SIZE: usize = 64;
pub const SHT_NOTE: u32 = 7;
pub const SHN_LORESERVE: u16 = 0xff00;
pub const SHN_XINDEX: u16 = 0xffff;
const PHENT: usize = ELF64_PHENTSIZE as usize;
macro_rules! pe {
    ($s:literal) => {
        concat!("E_PCC_", $s)
    };
}
macro_rules! ef {
    ($s:literal) => {
        concat!("E_PCC_ELF_", $s)
    };
}
macro_rules! ec {
    ($($n:ident = $v:expr),+ $(,)?) => { $(const $n: &str = $v;)+ };
}
ec!(
    LVM = pe!("LOADER_VIEW_MISMATCH"),
    EN = pe!("NOT_ELF64"),
    ES = pe!("SYMTAB_INVALID"),
    EH = ef!("BAD_DYNSYM_HASH"),
    EX = ef!("DYNSYM_HASH_EXTENT_MISMATCH"),
    HM = ef!("HASH_LOOKUP_MISMATCH"),
    RS = ef!("BAD_RELOC_STRIDE"),
    SS = ef!("BAD_SYM_STRIDE"),
    DX = ef!("DYNSTR_EXTENT_MISMATCH"),
    MR = ef!("METADATA_NOT_READABLE"),
    IF = ef!("IFUNC_FORBIDDEN"),
    SC = ef!("SYSV_HASH_CYCLE"),
    ST = pe!("STRTAB_MISSING"),
    DS = pe!("DYNSYM_MISSING"),
    RR = pe!("RELR_FORBIDDEN"),
    RA = ef!("BAD_RELACOUNT"),
    RC = ef!("BAD_RELCOUNT"),
    EV = ef!("BAD_VERSION"),
    EA = pe!("UNSUPPORTED_ARCH"),
    XN = ef!("PN_XNUM_FORBIDDEN"),
    PG = ef!("PAGE_CONGRUENCE"),
    VM = ef!("UNSUPPORTED_VERSION_META"),
    IN = pe!("UNVERIFIED_INIT_ARRAY"),
    FN = pe!("UNVERIFIED_FINI_ARRAY"),
    RV = ef!("RESOLVER_RELOCATION"),
    BS = ef!("BAD_RELOC_SYMBOL"),
    IS = pe!("SYMBOL_INVALID_SECTION"),
    SO = pe!("SYMBOL_OOB"),
);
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
type R<T = ()> = ElfRes<T>;
type Sh<'a> = Elf64ShdrFull<'a>;
type Elf<'a> = Elf64Parsed<'a>;
type SymText = ExtractedSymbolText;
#[derive(Clone, Copy)]
struct RawSym(usize, u8, u8, u16, u64, u64);
#[derive(Clone, Copy)]
struct ResSym(usize, usize, RawSym);
fn e(c: &'static str) -> PccElfError {
    elf_err(c, c)
}
fn req<T>(v: Option<T>, c: &'static str) -> R<T> {
    v.ok_or_else(|| e(c))
}
fn chk(ok: bool, c: &'static str) -> R {
    req(ok.then_some(()), c)
}
fn add(a: u64, b: u64, c: &'static str) -> R<u64> {
    req(a.checked_add(b), c)
}
fn usz(v: u64, c: &'static str) -> R<usize> {
    usize::try_from(v).map_err(|_| e(c))
}
fn woff(b: usize, i: usize, st: usize, c: &'static str) -> R<usize> {
    req(i.checked_mul(st).and_then(|d| b.checked_add(d)), c)
}
fn sl<'a>(b: &'a [u8], off: u64, len: u64, c: &'static str) -> R<&'a [u8]> {
    let (s, n) = (usz(off, c)?, usz(len, c)?);
    req(b.get(s..req(s.checked_add(n), c)?), c)
}
fn iv(lo: u64, hi: u64) -> Iv {
    Iv { lo, hi }
}
fn iv_len(lo: u64, len: u64) -> R<Option<Iv>> {
    (len > 0)
        .then(|| Ok(iv(lo, add(lo, len, LVM)?)))
        .transpose()
}
fn iv_ov(a: Iv, b: Iv) -> bool {
    a.lo < b.hi && a.hi > b.lo
}
#[derive(Clone, Copy)]
struct Bin<'a>(&'a [u8], &'static str);
impl<'a> Bin<'a> {
    fn u16(self, o: usize) -> R<u16> {
        req(read_u16_le(self.0, o), self.1)
    }
    fn u32(self, o: usize) -> R<u32> {
        req(read_u32_le(self.0, o), self.1)
    }
    fn u64(self, o: usize) -> R<u64> {
        req(read_u64_le(self.0, o), self.1)
    }
    fn at32(self, b: usize, i: usize) -> R<u32> {
        self.u32(woff(b, i, 4, self.1)?)
    }
    fn sl(self, o: u64, n: u64) -> R<&'a [u8]> {
        sl(self.0, o, n, self.1)
    }
}
fn read_sym(d: &[u8], b: usize) -> R<RawSym> {
    let r = Bin(d, ES);
    Ok(RawSym(
        r.u32(b)? as usize,
        *req(d.get(b + 4), ES)?,
        *req(d.get(b + 5), ES)?,
        r.u16(b + 6)?,
        r.u64(b + 8)?,
        r.u64(b + 16)?,
    ))
}
struct Strtab<'a>(Vec<(usize, &'a str)>, Vec<usize>);
impl<'a> Strtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let (mut g, mut t, mut s) = (vec![], vec![usize::MAX; raw.len()], 0);
        while let Some(r) = raw[s..].iter().position(|&b| b == 0) {
            let (z, mut c) = (s + r, s);
            while let Err(e) = from_utf8(&raw[c..z]) {
                let p = e.valid_up_to();
                c += p + e.error_len().unwrap_or(z - c - p);
            }
            t[c..=z].fill(g.len());
            g.push((c, from_utf8(&raw[c..z]).unwrap_or("")));
            s = z + 1;
        }
        Self(g, t)
    }
    fn opt(&self, o: usize) -> Option<&'a str> {
        let i = *self.1.get(o).filter(|&&i| i != usize::MAX)?;
        self.0[i].1.get(o - self.0[i].0..)
    }
    fn req(&self, o: usize) -> R<&'a str> {
        req(self.opt(o), ef!("INVALID_DYNSTR_NAME"))
    }
}
struct Budget(usize, usize, &'static str);
impl Budget {
    fn sym(n: usize) -> Self {
        Self(0, n / 24, ef!("SYMTAB_BUDGET_EXCEEDED"))
    }
    fn rel(n: usize) -> Self {
        Self(0, n.saturating_mul(2), ef!("RELOC_BUDGET_EXCEEDED"))
    }
    fn charge(&mut self, n: usize) -> R {
        self.0 = req(self.0.checked_add(n).filter(|&v| v <= self.1), self.2)?;
        Ok(())
    }
}
struct StrtabCache<'a>(BTreeMap<(usize, usize), Strtab<'a>>, Budget);
impl<'a> StrtabCache<'a> {
    fn new(max: usize) -> Self {
        Self(
            BTreeMap::new(),
            Budget(0, max, ef!("STRTAB_BUDGET_EXCEEDED")),
        )
    }
    fn span(sh: &Sh<'_>) -> (usize, usize) {
        if sh.data.is_empty() {
            (0, 0)
        } else {
            (sh.sh_offset as usize, sh.data.len())
        }
    }
    fn get(&mut self, elf: &Elf<'a>, idx: usize) -> R<&Strtab<'a>> {
        let st = req(elf.sections.get(idx).filter(|s| s.sh_type == 3), ST)?;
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
pub fn parse_elf64_full(b: &[u8]) -> R<Elf<'_>> {
    let r = Bin(b, EN);
    chk(
        b.len() >= ELF64_EHDR_SIZE
            && b[..4] == ELF_MAGIC
            && b[4] == ELFCLASS64
            && b[5] == ELFDATA2LSB,
        EN,
    )?;
    chk(b[6] == EV_CURRENT && r.u32(20)? == EV_CURRENT as u32, EV)?;
    let (et, em, pho, sho_u, pe, pnr, se, snr, ssr) = (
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
        chk(pnr != PN_XNUM, XN)?;
        if em == EM_X86_64 && pnr > 0 {
            core_ehdr(b).map_err(|x| {
                e(match x {
                    Ec::BadVersion => EV,
                    Ec::BadMachine => EA,
                    Ec::ExtendedPhnum => XN,
                    _ => EN,
                })
            })?;
        }
    }
    chk(sho_u != 0 && se >= ELF64_SHDR_MIN_SIZE, EN)?;
    let sho = usz(sho_u, EN)?;
    let ext = |w, s, o| -> R<usize> {
        Ok(if w == s {
            r.u32(sho + o)? as usize
        } else {
            w as usize
        })
    };
    let (sn, ss, pn) = (
        if snr == 0 {
            usz(r.u64(sho + 32)?, EN)?
        } else {
            snr as usize
        },
        ext(ssr, SHN_XINDEX, 40)?,
        ext(pnr, PN_XNUM, 44)?,
    );
    chk(sn != 0 && woff(sho, sn, se, EN)? <= b.len() && ss < sn, EN)?;
    let (mut phdrs, mut pb) = (vec![], 0);
    if pn > 0 {
        let po = usz(pho, EN)?;
        let end = woff(po, pn, PHENT, EN)?;
        chk(pho != 0 && pe == PHENT && end <= b.len(), EN)?;
        pb = (end - po) as u64;
        for i in 0..pn {
            let k = po + i * PHENT;
            let ph = Elf64Phdr {
                p_type: r.u32(k)?,
                p_flags: r.u32(k + 4)?,
                p_offset: r.u64(k + 8)?,
                p_vaddr: r.u64(k + 16)?,
                p_paddr: r.u64(k + 24)?,
                p_filesz: r.u64(k + 32)?,
                p_memsz: r.u64(k + 40)?,
                p_align: r.u64(k + 48)?,
            };
            if matches!(ph.p_type, PT_LOAD | PT_DYNAMIC) && ph.p_filesz > 0 {
                r.sl(ph.p_offset, ph.p_filesz)?;
            }
            phdrs.push(ph);
        }
    }
    let sb = sho + ss * se;
    let st = Strtab::new(r.sl(r.u64(sb + 24)?, r.u64(sb + 32)?)?);
    let (mut sections, mut xm) = (vec![], BTreeMap::new());
    for index in 0..sn {
        let k = sho + index * se;
        let (sh_name, sh_type, sh_offset, sh_size, sh_link) = (
            r.u32(k)?,
            r.u32(k + 4)?,
            r.u64(k + 24)?,
            r.u64(k + 32)?,
            r.u32(k + 40)?,
        );
        let data = if sh_type == 8 || sh_size == 0 {
            &b[0..0]
        } else {
            r.sl(sh_offset, sh_size)?
        };
        chk(
            sh_type != 18 || xm.insert(sh_link as usize, index).is_none(),
            ES,
        )?;
        sections.push(Sh {
            index,
            name: st.opt(sh_name as usize).unwrap_or(""),
            sh_name,
            sh_type,
            sh_flags: r.u64(k + 8)?,
            sh_addr: r.u64(k + 16)?,
            sh_offset,
            sh_size,
            sh_link,
            sh_info: r.u32(k + 44)?,
            sh_addralign: r.u64(k + 48)?,
            sh_entsize: r.u64(k + 56)?,
            data,
        });
    }
    Ok(Elf {
        file_len: b.len(),
        e_type: et,
        e_machine: em,
        e_phoff: pho,
        phdr_table_bytes: pb,
        e_shentsize: se,
        e_shstrndx: ss,
        phdrs,
        sections,
        symtab_shndx_by_symtab: xm,
    })
}
fn scan_dyn(d: &[u8]) -> R<[Option<u64>; 14]> {
    const TAGS: [i64; 14] = [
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
    chk(d.len() >= 16 && d.len().is_multiple_of(16), LVM)?;
    let (mut t, mut nul) = ([None::<u64>; 14], false);
    for ch in d.chunks_exact(16) {
        let r = Bin(ch, LVM);
        let (tag, val) = (r.u64(0)? as i64, r.u64(8)?);
        if tag == 0 {
            nul = true;
            break;
        }
        let Some(s) = TAGS.iter().position(|&k| k == tag) else {
            return Err(e(match tag {
                1 => pe!("DT_NEEDED_FORBIDDEN"),
                0x7fff_ffff | 0x7fff_fffd | 0x6fff_fefc | 0x6fff_fefb => {
                    ef!("FORBIDDEN_DYNAMIC_DEP")
                }
                22 | 30 if tag == 22 || (val & 4) != 0 => pe!("TEXTREL_FORBIDDEN"),
                12 | 25 | 27 | 32 | 33 => IN,
                13 | 26 | 28 => FN,
                35..=37 => RR,
                2 | 3 | 20 | 23 | 24 => ef!("FORBIDDEN_PLT_GOT"),
                0x6fff_fff0 | 0x6fff_fffc..=0x6fff_ffff => VM,
                _ => ef!("UNSUPPORTED_DYNAMIC_TAG"),
            }));
        };
        match s {
            5 => chk(val == 24, SS)?,
            8 => chk(val == 24, RS)?,
            12 => chk(val == 16, RS)?,
            _ => {}
        }
        chk(
            t[s].replace(val).is_none(),
            match s {
                0 | 1 => EH,
                9 => RA,
                13 => RC,
                _ => ef!("DUPLICATE_DYNAMIC_TAG"),
            },
        )?;
    }
    chk(nul, ef!("DYNAMIC_UNTERMINATED"))?;
    if t[2].is_some() {
        chk(t[5].is_some(), ef!("MISSING_DT_SYMENT"))?;
        chk(t[0].or(t[1]).is_some(), ef!("MISSING_DYNSYM_HASH"))?;
        chk(t[3].is_some(), LVM)?;
        chk(t[4].is_some_and(|s| s > 0), DX)?;
    }
    for (i, abi, ce) in [(6, 24u64, RA), (10, 16, RC)] {
        let [a, s, en, c] = [t[i], t[i + 1], t[i + 2], t[i + 3]];
        if let Some(n) = c {
            chk(
                a.is_some() && s.is_some_and(|r| n.checked_mul(abi).is_some_and(|p| p <= r)),
                ce,
            )?;
        }
        if a.or(s).or(en).or(c).is_some() {
            chk(a.and(s).and(en).is_some(), ef!("INCOMPLETE_RELOC_GROUP"))?;
            chk(en == Some(abi), RS)?;
        }
    }
    Ok(t)
}
fn sym_cnt(sh: &Sh<'_>) -> R<usize> {
    chk(
        usz(sh.sh_entsize, SS)? == 24 && sh.data.len().is_multiple_of(24),
        SS,
    )?;
    Ok(sh.data.len() / 24)
}
fn is_exp(r: RawSym) -> bool {
    r.3 != 0 && r.4 != 0 && matches!(r.1 >> 4, 1 | 2) && matches!(r.2 & 3, 0 | 3)
}
fn chk_fn(ResSym(_, _, r): ResSym, ld: bool) -> R {
    let ok = (r.1 >> 4) == 1 && (r.1 & 0xf) == 2 && (r.2 & 3) == 0;
    chk(
        !(ld && ok && r.4 == 0 && r.3 != 0),
        ef!("SYMBOL_ZERO_VADDR"),
    )?;
    chk(ok && (!ld || is_exp(r)), ef!("SYMBOL_NOT_EXPORTED_FUNC"))
}
fn find_sym<'a>(
    elf: &Elf<'a>,
    st: &Sh<'a>,
    f: &str,
    strict: Option<&Strtab<'a>>,
    ca: Option<&mut StrtabCache<'a>>,
    bg: &mut Budget,
) -> R<Option<ResSym>> {
    let (n, x) = (
        sym_cnt(st)?,
        elf.symtab_shndx_by_symtab
            .get(&st.index)
            .and_then(|&i| elf.sections.get(i)),
    );
    bg.charge(n)?;
    let tab = match (strict, ca) {
        (Some(d), _) => d,
        (None, Some(c)) => c.get(elf, st.sh_link as usize)?,
        _ => return Err(e(ST)),
    };
    let (mut h, mut out) = (0usize, None);
    for i in 0..n {
        let r = read_sym(st.data, i * 24)?;
        let nm = if strict.is_some() {
            Some(tab.req(r.0)?)
        } else {
            tab.opt(r.0)
        };
        chk(
            (r.1 & 0xf) != 10,
            if nm == Some(f) {
                pe!("IFUNC_FORBIDDEN")
            } else {
                IF
            },
        )?;
        if nm != Some(f) {
            continue;
        }
        h += 1;
        chk(h <= 1, pe!("DUPLICATE_SYMBOL"))?;
        chk((r.1 >> 4) != 2, pe!("WEAK_SYMBOL_FORBIDDEN"))?;
        if r.3 == 0 {
            continue;
        }
        let sec = if r.3 == SHN_XINDEX {
            req(
                x.and_then(|t| i.checked_mul(4).and_then(|o| read_u32_le(t.data, o))),
                ES,
            )? as usize
        } else {
            chk(r.3 < SHN_LORESERVE, IS)?;
            r.3 as usize
        };
        out = Some(ResSym(i, sec, r));
    }
    Ok(out)
}
fn scan_ifuncs(elf: &Elf<'_>, skip: usize, inc: bool, bg: &mut Budget) -> R {
    for st in elf
        .sections
        .iter()
        .filter(|s| s.index != skip && (s.sh_type == 11 || (inc && s.sh_type == 2)))
    {
        let c = sym_cnt(st)?;
        bg.charge(c)?;
        for i in 0..c {
            chk((read_sym(st.data, i * 24)?.1 & 0xf) != 10, IF)?;
        }
    }
    Ok(())
}
#[derive(Clone, Copy)]
struct Mapped<'a>(&'a [u8], &'a [Ld]);
impl<'a> Mapped<'a> {
    fn slice(self, va: u64, sz: u64, unm: &'static str) -> R<&'a [u8]> {
        let from = |s: &Ld| -> Option<&'a [u8]> {
            (va >= s.p_vaddr && va.checked_add(sz)? <= s.p_vaddr.checked_add(s.p_filesz)?)
                .then(|| sl(self.0, s.p_offset.checked_add(va - s.p_vaddr)?, sz, unm).ok())
                .flatten()
        };
        if sz == 0 {
            let s = req(self.1.iter().find(|s| from(s).is_some()), unm)?;
            chk((s.p_flags & PF_R) != 0, MR)?;
            return req(from(s), unm);
        }
        match find_containing_pt_load(self.1, va, sz, PF_R, 0) {
            Ok(i) => req(from(&self.1[i]), unm),
            Err(Ec::SegmentFlagsMismatch)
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
struct Sysv<'a>(u64, u32, &'a [u8]);
#[derive(Clone, Copy)]
struct Gnu<'a>(u64, u32, u32, u32, u32, &'a [u8]);
fn chk_sysv<'a>(mv: Mapped<'a>, va: u64, ns: u64) -> R<Sysv<'a>> {
    let h = Bin(mv.slice(va, 8, EH)?, EH);
    let (nb, nc) = (h.u32(0)?, h.u32(4)?);
    chk(nb != 0, EH)?;
    let (bu, cu) = (nb as usize, nc as usize);
    let len = (nb as u64 + nc as u64) * 4 + 8;
    let (tbl, ch, mut vis) = (mv.slice(va, len, EH)?, 8 + bu * 4, vec![false; cu]);
    let t = Bin(tbl, EH);
    for k in 0..bu + cu {
        let i = t.at32(8, k)?;
        chk((nc == 0 && i == 0) || i < nc, EH)?;
    }
    for b in 0..bu {
        let (mut c, mut s) = (t.at32(8, b)? as usize, 0);
        while c != 0 {
            chk(!vis[c] && s < cu, SC)?;
            vis[c] = true;
            s += 1;
            c = t.at32(ch, c)? as usize;
        }
    }
    chk(nc as u64 == ns, EX)?;
    Ok(Sysv(va, nb, tbl))
}
fn chk_gnu<'a>(mv: Mapped<'a>, va: u64, ns: u64) -> R<Gnu<'a>> {
    let h = Bin(mv.slice(va, 16, EH)?, EH);
    let (nb, so, bs, bsh) = (h.u32(0)?, h.u32(4)?, h.u32(8)?, h.u32(12)?);
    chk(bs != 0 && bs.is_power_of_two() && bsh < 32 && nb != 0, EH)?;
    let b_u = 16 + bs as u64 * 8;
    let c_u = b_u + nb as u64 * 4;
    let pfx = Bin(mv.slice(va, c_u, EH)?, EH);
    chk(so as u64 <= ns, EX)?;
    let hs = ns - so as u64;
    let tbl = mv.slice(va, add(c_u, req(hs.checked_mul(4), EH)?, EH)?, EX)?;
    let (br, cr, mut vis, tb) = (
        usz(b_u, EH)?,
        usz(c_u, EH)?,
        vec![false; usz(hs, EH)?],
        Bin(tbl, EX),
    );
    for b in 0..nb as usize {
        let si = pfx.at32(br, b)?;
        if si != 0 {
            chk(si >= so, EH)?;
            chk((si as u64) < ns, EX)?;
            for i in (si - so) as usize.. {
                chk(i < vis.len(), EX)?;
                chk(!vis[i], EH)?;
                vis[i] = true;
                if (tb.at32(cr, i)? & 1) != 0 {
                    break;
                }
            }
        }
    }
    Ok(Gnu(va, nb, so, bs, bsh, tbl))
}
fn chk_hash_lookup(
    sv: Option<Sysv<'_>>,
    gn: Option<Gnu<'_>>,
    ns: u64,
    ds: &Sh<'_>,
    dr: &Strtab<'_>,
    f: &str,
    exp: usize,
) -> R {
    let eq = |c: usize| -> R<bool> {
        let r = read_sym(ds.data, req(c.checked_mul(24), ES)?)?;
        Ok(is_exp(r) && dr.req(r.0)? == f)
    };
    if let Some(Sysv(_, nb, tbl)) = sv {
        let (t, ch, nu, mut s, mut fd) = (Bin(tbl, EH), 8 + nb as usize * 4, ns as usize, 0, None);
        let mut c = t.at32(8, (elf_sysv_hash(f.as_bytes()) % nb) as usize)? as usize;
        while c != 0 {
            chk(s < nu && c < nu, SC)?;
            s += 1;
            if eq(c)? {
                fd = Some(c);
                break;
            }
            c = t.at32(ch, c)? as usize;
        }
        chk(fd == Some(exp), HM)?;
    }
    if let Some(Gnu(_, nb, so, bs, bsh, tbl)) = gn {
        let (h, mut fd, t, br) = (
            elf_gnu_hash(f.as_bytes()),
            None,
            Bin(tbl, EH),
            16 + bs as usize * 8,
        );
        let (cr, m) = (
            br + nb as usize * 4,
            (1u64 << (h % 64)) | (1u64 << ((h >> bsh) % 64)),
        );
        if (t.u64(woff(16, (h / 64) as usize & (bs as usize - 1), 8, HM)?)? & m) == m {
            let mut si = t.at32(br, (h % nb) as usize)?;
            while si != 0 && si >= so && (si as u64) < ns {
                let cv = t.at32(cr, (si - so) as usize)?;
                if (cv & !1) == (h & !1) && eq(si as usize)? {
                    fd = Some(si as usize);
                    break;
                }
                if (cv & 1) != 0 {
                    break;
                }
                let Some(nx) = si.checked_add(1) else { break };
                si = nx;
            }
        }
        chk(fd == Some(exp), HM)?;
    }
    Ok(())
}
struct RelPol(Vec<Iv>, Vec<Iv>);
impl RelPol {
    fn new(mut wr: Vec<Iv>, mut mt: Vec<Iv>) -> R<Self> {
        for v in [&mut wr, &mut mt] {
            v.sort_unstable_by_key(|s| (s.lo, s.hi));
        }
        let n = merge_sorted_intervals_in_place(&mut mt).map_err(|_| e(LVM))?;
        mt.truncate(n);
        Ok(Self(wr, mt))
    }
    fn check(&self, sp: Iv) -> R {
        let i = self.0.partition_point(|s| s.lo <= sp.lo);
        chk(
            i > 0 && sp.lo >= self.0[i - 1].lo && sp.hi <= self.0[i - 1].hi,
            ef!("RELOC_NONWRITABLE_DEST"),
        )?;
        if let Some(&m) = self.1.get(self.1.partition_point(|m| m.hi <= sp.lo)) {
            chk(!iv_ov(m, sp), ef!("RELOC_OVERWRITES_LOADER_METADATA"))?;
        }
        Ok(())
    }
}
fn scan_reloc(
    tbl: &[u8],
    ent: usize,
    abi: usize,
    st: Option<&Sh<'_>>,
    fov: Option<Iv>,
    pol: Option<&RelPol>,
    pfx: Option<(u64, &'static str)>,
    bg: &mut Budget,
) -> R {
    chk(ent == abi && tbl.len().is_multiple_of(abi), RS)?;
    let pr = match pfx {
        Some((c, cd)) if c > 0 => {
            let p = usz(c, cd)?;
            chk(p <= tbl.len() / abi, cd)?;
            Some((p, cd))
        }
        _ => None,
    };
    bg.charge(tbl.len())?;
    for (i, ch) in tbl.chunks_exact(abi).enumerate() {
        let r = Bin(ch, LVM);
        let (off, info) = (r.u64(0)?, r.u64(8)?);
        let (ty, sym) = (info as u32, (info >> 32) as u32);
        if let Some((p, cd)) = pr {
            chk(i >= p || ty == 8, cd)?;
        }
        let w = match ty {
            37 => return Err(e(RV)),
            0 => 0,
            1 | 6 | 7 | 8 | 24 => 8,
            2 | 3 | 4 | 9 | 10 | 11 | 41 | 42 => 4,
            _ => return Err(e(ef!("UNSUPPORTED_RELOCATION"))),
        };
        if pol.is_none() && !matches!(ty, 0 | 8) {
            let s = req(st, BS)?;
            chk((sym as usize) < sym_cnt(s)?, BS)?;
            chk((read_sym(s.data, sym as usize * 24)?.1 & 0xf) != 10, RV)?;
        }
        let sp = iv(off, add(off, w, ef!("RELOC_OVERFLOW"))?);
        if let Some(f) = fov {
            chk(!(w > 0 && iv_ov(sp, f)), pe!("RELOC_IN_FUNC"))?;
        }
        if let Some(p) = pol {
            chk(
                matches!(ty, 0 | 8) && sym == 0,
                ef!("EXTERNAL_RELOC_FORBIDDEN"),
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
    fov: Option<Iv>,
    pol: Option<&RelPol>,
    b: &mut Budget,
) -> R {
    let abi = match r.sh_type {
        SHT_RELA => 24,
        SHT_REL => 16,
        _ => return Ok(()),
    };
    scan_reloc(
        r.data,
        usz(r.sh_entsize, RS)?,
        abi,
        elf.sections
            .get(r.sh_link as usize)
            .filter(|s| matches!(s.sh_type, 2 | 11)),
        fov,
        pol,
        None,
        b,
    )
}
pub fn extract_elf_symbol_text(elf: &[u8], f: &str) -> R<SymText> {
    extract_elf_symbol_text_with_max_bytes(elf, f, MAX_PCC_TEXT_BYTES)
}
pub fn extract_elf_symbol_text_with_max_bytes(elf: &[u8], f: &str, m: usize) -> R<SymText> {
    match audit_phdrs(elf, f, false)? {
        (p, l) if matches!(p.e_type, ET_DYN | ET_EXEC) => extract_loaded(elf, &p, &l, f, m),
        (p, _) => extract_rel(&p, f, m),
    }
}
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: usize,
) -> R<SymText> {
    let (p, l) = audit_phdrs(elf, f, true)?;
    extract_loaded(elf, &p, &l, f, m)
}
fn finish(f: &str, s: &Sh<'_>, sz: u64, max: usize, fo: u64, va: u64, raw: &[u8]) -> R<SymText> {
    chk(sz != 0, pe!("SYMBOL_EMPTY"))?;
    chk(sz <= max as u64, pe!("TEXT_TOO_LARGE"))?;
    chk(
        s.sh_type != 8
            && (s.sh_flags & 4) != 0
            && (s.name == ".text" || s.name.starts_with(".text.")),
        pe!("SYMBOL_NOT_TEXT"),
    )?;
    let bytes = raw.to_vec();
    Ok(SymText {
        fn_name: f.into(),
        section_name: s.name.into(),
        section_index: s.index,
        file_offset: fo,
        vaddr: va,
        hex: bytes_to_hex(&bytes),
        blake3: hash_pcc_text_bytes(&bytes),
        bytes,
    })
}
fn audit_phdrs<'a>(b: &'a [u8], f: &str, lo: bool) -> R<(Elf<'a>, Vec<Ld>)> {
    chk(!f.trim().is_empty(), pe!("INVALID_FN"))?;
    let elf = parse_elf64_full(b)?;
    chk(elf.e_machine == EM_X86_64, EA)?;
    chk(
        matches!(elf.e_type, 1 | ET_EXEC | ET_DYN),
        pe!("UNSUPPORTED_ELF_TYPE"),
    )?;
    chk(
        !(lo && elf.e_type == 1),
        ef!("ET_REL_FORBIDDEN_FOR_LOADER_VIEW"),
    )?;
    let (mut ls, mut ex, mut sk, mut hd) = (vec![], 0u8, 0u8, false);
    for &Elf64Phdr {
        p_type,
        p_flags,
        p_offset,
        p_vaddr,
        p_paddr,
        p_filesz,
        p_memsz,
        p_align,
    } in &elf.phdrs
    {
        match p_type {
            PT_LOAD => {
                chk(p_memsz != 0, ef!("EMPTY_PT_LOAD"))?;
                chk(
                    p_align <= 1
                        || (p_align.is_power_of_two() && p_offset % p_align == p_vaddr % p_align),
                    PG,
                )?;
                ex += ((p_flags & PF_X) != 0) as u8;
                ls.push(Ld {
                    p_flags,
                    p_offset,
                    p_vaddr,
                    p_paddr,
                    p_filesz,
                    p_memsz,
                });
            }
            0 => {}
            PT_DYNAMIC => hd = true,
            PT_GNU_STACK if (p_flags & PF_X) == 0 => sk += 1,
            PT_GNU_STACK => return Err(e(pe!("EXEC_STACK_FORBIDDEN"))),
            PT_TLS => return Err(e(pe!("TLS_FORBIDDEN"))),
            PT_INTERP => return Err(e(ef!("INTERP_FORBIDDEN"))),
            _ => return Err(e(ef!("UNSUPPORTED_PHDR"))),
        }
    }
    chk(
        !(elf.e_type == ET_DYN || hd) || sk != 0,
        pe!("MISSING_NONEXEC_STACK"),
    )?;
    chk(sk <= 1, pe!("DUPLICATE_GNU_STACK"))?;
    validate_pt_load_geometry(&ls, b.len() as u64).map_err(|x| {
        let w = |g: fn(&Ld, &Ld) -> bool| ls.windows(2).any(|s| g(&s[0], &s[1]));
        e(match x {
            Ec::SegmentWxViolation => pe!("WX_SEGMENT"),
            Ec::SegmentFileOutOfBounds => EN,
            Ec::SegmentPageCongruenceViolation => PG,
            Ec::SegmentUnsortedOrPageOverlap => {
                if w(|a, b| b.p_vaddr < a.p_vaddr) {
                    ef!("PT_LOAD_UNORDERED")
                } else if w(|a, b| a.p_vaddr.saturating_add(a.p_memsz) > b.p_vaddr) {
                    pe!("OVERLAPPING_PT_LOAD")
                } else {
                    ef!("PAGE_OVERLAP")
                }
            }
            _ => LVM,
        })
    })?;
    chk(
        ex <= 1 && (!matches!(elf.e_type, ET_DYN | ET_EXEC) || ex == 1),
        if ex > 1 {
            pe!("MULTIPLE_EXEC_SEGMENTS")
        } else {
            LVM
        },
    )?;
    Ok((elf, ls))
}
fn extract_loaded(b: &[u8], elf: &Elf<'_>, ls: &[Ld], f: &str, max: usize) -> R<SymText> {
    fn q<T>(o: Option<T>) -> R<T> {
        req(o, LVM)
    }
    let (mv, ss, c, ad) = (
        Mapped(b, ls),
        &elf.sections,
        |x| chk(x, LVM),
        |a, y| add(a, y, LVM),
    );
    c(!elf.phdrs.is_empty())?;
    let mut ds = None;
    for s in ss {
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
        if s.sh_type == 11 && ds.is_none() {
            ds = Some(s);
        }
    }
    let mut dps = elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC);
    let dp = q(dps.next())?;
    chk(dps.next().is_none(), ef!("MULTIPLE_PT_DYNAMIC"))?;
    let (df, doff, dva, dfs, dms) = (dp.p_flags, dp.p_offset, dp.p_vaddr, dp.p_filesz, dp.p_memsz);
    let dsl = sl(b, doff, dfs, LVM)?;
    c(dms == dfs && mv.slice(dva, dfs, LVM)? == dsl)?;
    let di = scan_dyn(dsl)?;
    for s in ss
        .iter()
        .filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty())
    {
        scan_dyn(s.data)?;
    }
    let ds = req(ds, DS)?;
    let (dsy, dst, dsz, dr) = (
        q(di[2])?,
        q(di[3])?,
        req(di[4].filter(|&s| s > 0), DX)?,
        q(ss.get(ds.sh_link as usize))?,
    );
    chk(dr.sh_type == 3, ST)?;
    c(ds.sh_addr == dsy && dr.sh_addr == dst)?;
    chk(
        dr.sh_size == dsz
            && ss
                .iter()
                .filter(|s| s.name == ".dynstr")
                .all(|s| s.sh_addr == dst && s.sh_size == dsz),
        DX,
    )?;
    let (ns, md) = (sym_cnt(ds)? as u64, mv.slice(dst, dsz, DX)?);
    c(mv.slice(dsy, ds.sh_size, LVM)? == ds.data && md == dr.data)?;
    let (sv, gn, vd, mut sb) = (
        di[0].map(|v| chk_sysv(mv, v, ns)).transpose()?,
        di[1].map(|v| chk_gnu(mv, v, ns)).transpose()?,
        Strtab::new(md),
        Budget::sym(elf.file_len),
    );
    let dsym = req(find_sym(elf, ds, f, Some(&vd), None, &mut sb)?, DS)?;
    chk_fn(dsym, true)?;
    chk_hash_lookup(sv, gn, ns, ds, &vd, f, dsym.0)?;
    let (sec, fs, fsz) = (q(ss.get(dsym.1))?, dsym.2 .4, dsym.2 .5);
    let fe = ad(fs, fsz)?;
    let es = ls[q(find_containing_pt_load(ls, fs, fsz, PF_X, PF_W).ok())?];
    c(es.p_vaddr.checked_add(es.p_filesz).is_some_and(|x| fe <= x))?;
    let fo = ad(es.p_offset, fs - es.p_vaddr)?;
    let (lb, mut ca) = (sl(b, fo, fsz, LVM)?, StrtabCache::new(elf.file_len));
    let res = finish(f, sec, fsz, max, fo, fs, lb)?;
    if let Entry::Vacant(v) = ca.0.entry(StrtabCache::span(dr)) {
        ca.1.charge(vd.1.len())?;
        v.insert(vd);
    }
    for s in ss.iter().filter(|s| s.sh_type == 2) {
        if let Some(x) = find_sym(elf, s, f, None, Some(&mut ca), &mut sb)? {
            chk_fn(x, true)?;
            c(x.2 .4 == fs && x.2 .5 == fsz && x.1 == dsym.1)?;
        }
    }
    scan_ifuncs(elf, ds.index, false, &mut sb)?;
    let (sr, fi) = (q(fs.checked_sub(sec.sh_addr))?, iv(fs, fe));
    c(sec.sh_offset.checked_add(sr) == Some(fo)
        && sl(sec.data, sr, fsz, LVM)? == lb
        && ss
            .iter()
            .filter(|o| {
                o.index != sec.index && o.sh_type != 8 && o.sh_size > 0 && (o.sh_flags & 4) != 0
            })
            .all(|o| !iv_ov(fi, iv(o.sh_addr, o.sh_addr.saturating_add(o.sh_size)))))?;
    let dsp = q(iv_len(dva, dms)?)?;
    let ct = ls[q(find_containing_pt_load(ls, dva, dms, 0, 0).ok())?];
    chk(
        (df & (PF_R | PF_X)) == PF_R && (df & 7) == (ct.p_flags & 7),
        ef!("DYNAMIC_PERMS_MISMATCH"),
    )?;
    let wr: Vec<Iv> = ls
        .iter()
        .filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0)
        .filter_map(|p| iv_len(p.p_vaddr, p.p_memsz).transpose())
        .collect::<R<_>>()?;
    let (mut mt, pe) = (vec![], ad(elf.e_phoff, elf.phdr_table_bytes)?);
    for (a, l) in [
        di[6].zip(di[7]),
        di[10].zip(di[11]),
        Some((dsy, ds.sh_size)),
        Some((dst, dsz)),
        sv.map(|s| (s.0, s.2.len() as u64)),
        gn.map(|g| (g.0, g.5.len() as u64)),
    ]
    .into_iter()
    .flatten()
    .chain(
        ss.iter()
            .filter(|r| {
                matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & 2) != 0 && r.sh_size > 0
            })
            .map(|r| (r.sh_addr, r.sh_size)),
    ) {
        mt.extend(iv_len(a, l)?);
    }
    let pm = PAGE_SIZE - 1;
    for (f0, f1, cr) in [(0, ELF64_EHDR_SIZE as u64, false), (elf.e_phoff, pe, true)] {
        for p in ls.iter().filter(|_| f0 < f1) {
            let (s1, mo, ms) = (
                ad(p.p_offset, p.p_filesz)?,
                p.p_offset & !pm,
                p.p_vaddr & !pm,
            );
            if cr && mo <= f0 && f1 <= s1 {
                chk((p.p_flags & PF_R) != 0, MR)?;
            }
            let (os, oe) = (f0.max(mo), f1.min(s1));
            if os < oe {
                mt.push(iv(ad(ms, os - mo)?, ad(ms, oe - mo)?));
            }
        }
    }
    chk(
        !(fs < fe && iv_ov(dsp, fi)) && mt.iter().all(|&sp| !iv_ov(dsp, sp)),
        ef!("DYNAMIC_OVERLAPS_METADATA"),
    )?;
    mt.push(dsp);
    let (pol, mut rb) = (RelPol::new(wr, mt)?, Budget::rel(elf.file_len));
    for (i, abi, ce) in [(6, 24, RA), (10, 16, RC)] {
        if let (Some(a), Some(s)) = (di[i], di[i + 1].filter(|&s| s > 0)) {
            scan_reloc(
                mv.slice(a, s, LVM)?,
                usz(req(di[i + 2], RS)?, RS)?,
                abi,
                Some(ds),
                Some(fi),
                Some(&pol),
                di[i + 3].map(|x| (x, ce)),
                &mut rb,
            )?;
        }
    }
    for s in ss {
        scan_sec_reloc(elf, s, Some(fi), Some(&pol), &mut rb)?;
    }
    Ok(res)
}
fn extract_rel(elf: &Elf<'_>, f: &str, max: usize) -> R<SymText> {
    let st = req(
        elf.sections.iter().find(|s| s.sh_type == 2),
        pe!("SYMTAB_MISSING"),
    )?;
    let (mut ca, mut sb, mut rb) = (
        StrtabCache::new(elf.file_len),
        Budget::sym(elf.file_len),
        Budget::rel(elf.file_len),
    );
    let sym = req(
        find_sym(elf, st, f, None, Some(&mut ca), &mut sb)?,
        pe!("SYMBOL_MISSING"),
    )?;
    chk_fn(sym, false)?;
    scan_ifuncs(elf, st.index, true, &mut sb)?;
    let sec = req(elf.sections.get(sym.1), IS)?;
    let raw = sl(sec.data, sym.2 .4, sym.2 .5, SO)?;
    for r in &elf.sections {
        chk(r.sh_type != SHT_RELR, RR)?;
        scan_sec_reloc(
            elf,
            r,
            (r.sh_info as usize == sym.1)
                .then_some(iv(sym.2 .4, sym.2 .4.saturating_add(sym.2 .5))),
            None,
            &mut rb,
        )?;
    }
    finish(
        f,
        sec,
        sym.2 .5,
        max,
        add(sec.sh_offset, sym.2 .4, SO)?,
        sym.2 .4,
        raw,
    )
}
