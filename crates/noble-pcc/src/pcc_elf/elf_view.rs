use super::{bytes_to_hex, elf_err, hash_pcc_text_bytes, ElfRes, PccElfError};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
pub use noble_pcc_elf_core::tcb_parsers::elf_view_core::{
    ELF64_SHDR_MIN_SIZE, SHN_LORESERVE, SHN_XINDEX,
};
use noble_pcc_elf_core::{
    elf64_loader::{
        find_containing_pt_load, validate_pt_load_geometry, PtLoadEntry as Ld, ELF64_PHENTSIZE,
        ET_DYN, ET_EXEC, PF_W, PF_X, PT_DYNAMIC, PT_LOAD, SHT_DYNAMIC, SHT_REL, SHT_RELA, SHT_RELR,
    },
    interval_math::{merge_sorted_intervals_in_place, HalfOpenInterval as Iv},
    tcb_parsers::elf_view_core as evc,
};
use std::{
    collections::{btree_map::Entry, BTreeMap},
    str::from_utf8,
};

pub const MAX_PCC_NOTE_BYTES: usize = 65_536;
pub const MAX_PCC_TEXT_BYTES: usize = 4_096;
pub const MAX_PCC_LINKED_TEXT_BYTES: usize = 262_144;
pub const SHT_NOTE: u32 = 7;

type U = usize;
type S = String;
type SS = &'static str;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type R<T = ()> = ElfRes<T>;
type Sh<'a> = Elf64ShdrFull<'a>;
type Elf<'a> = Elf64Parsed<'a>;

const LVM: SS = "E_PCC_LOADER_VIEW_MISMATCH";
const EN: SS = "E_PCC_NOT_ELF64";
const ES: SS = "E_PCC_SYMTAB_INVALID";
const ST: SS = "E_PCC_STRTAB_MISSING";
const DS: SS = "E_PCC_DYNSYM_MISSING";
const SO: SS = "E_PCC_SYMBOL_OOB";
const DX: SS = "E_PCC_ELF_DYNSTR_EXTENT_MISMATCH";

macro_rules! pstruct {
    ($(#[$m:meta])* $n:ident $(<$l:lifetime>)? { $($($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* pub struct $n $(<$l>)? { $($(pub $f: $t,)+)+ }
    };
}
pstruct!(#[derive(Clone, Debug, PartialEq, Eq)] ExtractedSymbolText {
    fn_name, section_name, hex, blake3: S;
    section_index: U;
    file_offset, vaddr: u64;
    bytes: V<u8>;
});
pstruct!(#[derive(Clone, Debug)] Elf64Phdr {
    p_type, p_flags: u32;
    p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align: u64;
});
pstruct!(#[derive(Clone, Debug)] Elf64ShdrFull<'a> {
    index: U;
    name: &'a str;
    sh_name, sh_type, sh_link, sh_info: u32;
    sh_flags, sh_addr, sh_offset, sh_size, sh_addralign, sh_entsize: u64;
    data: &'a [u8];
});
pstruct!(#[derive(Clone, Debug)] Elf64Parsed<'a> {
    file_len, e_shentsize, e_shstrndx: U;
    e_type, e_machine: u16;
    e_phoff, phdr_table_bytes: u64;
    phdrs: V<Elf64Phdr>;
    sections: V<Elf64ShdrFull<'a>>;
    symtab_shndx_by_symtab: BTreeMap<U, U>;
});

#[derive(Clone, Copy)]
struct ResSym(U, U, evc::Elf64SymFields);

fn e(c: SS) -> PccElfError {
    elf_err(c, c)
}
fn map_evc(err: evc::ElfViewCoreError) -> PccElfError {
    e(err.error_code())
}
fn req<T>(v: O<T>, c: SS) -> R<T> {
    v.ok_or_else(|| e(c))
}
fn add(a: u64, b: u64, c: SS) -> R<u64> {
    req(a.checked_add(b), c)
}
fn sl<'a>(b: &'a [u8], off: u64, len: u64, c: SS) -> R<&'a [u8]> {
    let s = U::try_from(off).map_err(|_| e(c))?;
    let n = U::try_from(len).map_err(|_| e(c))?;
    req(b.get(s..req(s.checked_add(n), c)?), c)
}
fn iv(lo: u64, hi: u64) -> Iv {
    Iv { lo, hi }
}
fn iv_len(lo: u64, len: u64) -> R<O<Iv>> {
    (len > 0)
        .then(|| Ok(iv(lo, add(lo, len, LVM)?)))
        .transpose()
}
fn mapped<'a>(b: &'a [u8], ls: &[Ld], va: u64, sz: u64, unm: evc::ElfViewCoreError) -> R<&'a [u8]> {
    let (off, len) = evc::resolve_mapped_slice(b, ls, va, sz, unm).map_err(map_evc)?;
    Ok(&b[off..off + len])
}

struct Strtab<'a>(V<(U, &'a str)>, V<U>);
impl<'a> Strtab<'a> {
    fn new(raw: &'a [u8]) -> Self {
        let (mut g, mut t, mut s) = (vec![], vec![U::MAX; raw.len()], 0);
        while let Some(r) = raw[s..].iter().position(|&b| b == 0) {
            let (z, mut c) = (s + r, s);
            let txt = loop {
                match from_utf8(&raw[c..z]) {
                    Ok(v) => break v,
                    Err(er) => {
                        c += er.valid_up_to() + er.error_len().unwrap_or(z - c - er.valid_up_to())
                    }
                }
            };
            t[c..=z].fill(g.len());
            g.push((c, txt));
            s = z + 1;
        }
        Self(g, t)
    }
    fn opt(&self, o: U) -> O<&'a str> {
        let i = *self.1.get(o).filter(|&&i| i != U::MAX)?;
        self.0[i].1.get(o - self.0[i].0..)
    }
    fn req(&self, o: U) -> R<&'a str> {
        req(
            self.opt(o),
            evc::ElfViewCoreError::InvalidDynstrName.error_code(),
        )
    }
}

struct Bdg(U, U, SS);
impl Bdg {
    fn sym(n: U) -> Self {
        Self(
            0,
            n / evc::ELF64_SYM_SIZE,
            "E_PCC_ELF_SYMTAB_BUDGET_EXCEEDED",
        )
    }
    fn chg(&mut self, n: U) -> R {
        self.0 = req(self.0.checked_add(n).filter(|&v| v <= self.1), self.2)?;
        Ok(())
    }
}

struct StCache<'a>(BTreeMap<(U, U), Strtab<'a>>, Bdg);
impl<'a> StCache<'a> {
    fn new(m: U) -> Self {
        Self(
            BTreeMap::new(),
            Bdg(0, m, "E_PCC_ELF_STRTAB_BUDGET_EXCEEDED"),
        )
    }
    fn sp(sh: &Sh<'_>) -> (U, U) {
        if sh.data.is_empty() {
            (0, 0)
        } else {
            (sh.sh_offset as U, sh.data.len())
        }
    }
    fn get(&mut self, elf: &Elf<'a>, i: U) -> R<&Strtab<'a>> {
        let st = req(
            elf.sections.get(i).filter(|s| s.sh_type == evc::SHT_STRTAB),
            ST,
        )?;
        let sp = Self::sp(st);
        Ok(match self.0.entry(sp) {
            Entry::Occupied(o) => o.into_mut(),
            Entry::Vacant(v) => {
                self.1.chg(sp.1)?;
                v.insert(Strtab::new(st.data))
            }
        })
    }
}

pub fn parse_elf64_full(b: &[u8]) -> R<Elf<'_>> {
    let w = evc::verify_elf64_shdr_table_bounds(b).map_err(map_evc)?;
    let phent = ELF64_PHENTSIZE as U;
    let mut phdrs = Vec::with_capacity(w.phnum());
    if w.phnum() > 0 {
        let po = w.e_phoff() as U;
        for i in 0..w.phnum() {
            let p = evc::parse_elf64_phdr_entry(b, po + i * phent).map_err(map_evc)?;
            phdrs.push(Elf64Phdr {
                p_type: p.p_type,
                p_flags: p.p_flags,
                p_offset: p.p_offset,
                p_vaddr: p.p_vaddr,
                p_paddr: p.p_paddr,
                p_filesz: p.p_filesz,
                p_memsz: p.p_memsz,
                p_align: p.p_align,
            });
        }
    }
    let st = Strtab::new(&b[w.shstr_off()..w.shstr_off() + w.shstr_len()]);
    let (mut sections, mut xm) = (Vec::with_capacity(w.shnum()), BTreeMap::new());
    for index in 0..w.shnum() {
        let s =
            evc::parse_elf64_shdr_entry(b, w.shoff() + index * w.shentsize()).map_err(map_evc)?;
        let data = if s.sh_type == evc::SHT_NOBITS || s.sh_size == 0 {
            &[][..]
        } else {
            sl(b, s.sh_offset, s.sh_size, EN)?
        };
        if s.sh_type == 18 && xm.insert(s.sh_link as U, index).is_some() {
            return Err(e(ES));
        }
        sections.push(Sh {
            index,
            name: st.opt(s.sh_name as U).unwrap_or(""),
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
            data,
        });
    }
    Ok(Elf {
        file_len: b.len(),
        e_type: w.e_type(),
        e_machine: w.e_machine(),
        e_phoff: w.e_phoff(),
        phdr_table_bytes: w.phdr_table_bytes(),
        e_shentsize: w.shentsize(),
        e_shstrndx: w.shstrndx(),
        phdrs,
        sections,
        symtab_shndx_by_symtab: xm,
    })
}

fn find_sym<'a>(
    elf: &Elf<'a>,
    st: &Sh<'a>,
    f: &str,
    strict: O<&Strtab<'a>>,
    ca: O<&mut StCache<'a>>,
    bg: &mut Bdg,
) -> R<O<ResSym>> {
    let n = evc::validate_symtab_count(st.sh_entsize, st.data.len()).map_err(map_evc)?;
    let x = elf
        .symtab_shndx_by_symtab
        .get(&st.index)
        .and_then(|&i| elf.sections.get(i))
        .map(|s| s.data);
    bg.chg(n)?;
    let tab = match (strict, ca) {
        (Some(d), _) => d,
        (None, Some(c)) => c.get(elf, st.sh_link as U)?,
        _ => return Err(e(ST)),
    };
    let (mut h, mut out) = (0usize, None);
    for i in 0..n {
        let r = evc::parse_elf64_sym(st.data, i * evc::ELF64_SYM_SIZE).map_err(map_evc)?;
        let nm = if strict.is_some() {
            Some(tab.req(r.st_name as U)?)
        } else {
            tab.opt(r.st_name as U)
        };
        if (r.st_info & 0xf) == evc::STT_GNU_IFUNC {
            return Err(e(if nm == Some(f) {
                "E_PCC_IFUNC_FORBIDDEN"
            } else {
                evc::ElfViewCoreError::IfuncForbidden.error_code()
            }));
        }
        if nm != Some(f) {
            continue;
        }
        h += 1;
        if h > 1 {
            return Err(e("E_PCC_DUPLICATE_SYMBOL"));
        }
        if (r.st_info >> 4) == evc::STB_WEAK {
            return Err(e("E_PCC_WEAK_SYMBOL_FORBIDDEN"));
        }
        if r.st_shndx == 0 {
            continue;
        }
        let sec = if r.st_shndx == SHN_XINDEX {
            let o = req(i.checked_mul(4), ES)?;
            req(x.and_then(|t| read_u32_le(t, o)), ES)? as U
        } else {
            evc::resolve_sym_section_index(r.st_shndx, i, x).map_err(map_evc)?
        };
        out = Some(ResSym(i, sec, r));
    }
    Ok(out)
}

fn scan_ifuncs(elf: &Elf<'_>, skip: U, inc: bool, bg: &mut Bdg) -> R {
    for st in elf.sections.iter().filter(|s| {
        s.index != skip && (s.sh_type == evc::SHT_DYNSYM || (inc && s.sh_type == evc::SHT_SYMTAB))
    }) {
        let c = evc::validate_symtab_count(st.sh_entsize, st.data.len()).map_err(map_evc)?;
        bg.chg(c)?;
        evc::scan_symtab_no_ifunc(st.data, st.sh_entsize).map_err(map_evc)?;
    }
    Ok(())
}

fn scan_sec_reloc(
    elf: &Elf<'_>,
    r: &Sh<'_>,
    fov: O<Iv>,
    dyn_pol: O<(&[Iv], &[Iv])>,
    used: &mut U,
    lim: U,
) -> R {
    let is_rela = match r.sh_type {
        SHT_RELA => true,
        SHT_REL => false,
        _ => return Ok(()),
    };
    let st = elf
        .sections
        .get(r.sh_link as U)
        .filter(|s| matches!(s.sh_type, evc::SHT_SYMTAB | evc::SHT_DYNSYM));
    let (enforce, wr, mt) = match dyn_pol {
        Some((w, m)) => (true, w, m),
        None => (false, &[][..], &[][..]),
    };
    *used = evc::scan_reloc_table(
        r.data,
        r.sh_entsize,
        is_rela,
        st.map(|s| s.data),
        st.map_or(0, |s| s.sh_entsize),
        fov,
        enforce,
        wr,
        mt,
        None,
        *used,
        lim,
    )
    .map_err(map_evc)?;
    Ok(())
}

pub fn extract_elf_symbol_text(elf: &[u8], f: &str) -> R<ExtractedSymbolText> {
    extract_elf_symbol_text_with_max_bytes(elf, f, MAX_PCC_TEXT_BYTES)
}
pub fn extract_elf_symbol_text_with_max_bytes(elf: &[u8], f: &str, m: U) -> R<ExtractedSymbolText> {
    match audit_phdrs(elf, f, false)? {
        (p, l) if matches!(p.e_type, ET_DYN | ET_EXEC) => extract_loaded(elf, &p, &l, f, m),
        (p, _) => extract_rel(&p, f, m),
    }
}
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: U,
) -> R<ExtractedSymbolText> {
    let (p, l) = audit_phdrs(elf, f, true)?;
    extract_loaded(elf, &p, &l, f, m)
}

fn finish(
    f: &str,
    s: &Sh<'_>,
    sz: u64,
    max: U,
    fo: u64,
    va: u64,
    raw: &[u8],
) -> R<ExtractedSymbolText> {
    evc::validate_extracted_text_section(s.sh_type, s.sh_flags, s.name.as_bytes(), sz, max)
        .map_err(map_evc)?;
    let bytes = raw.to_vec();
    Ok(ExtractedSymbolText {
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

fn audit_phdrs<'a>(b: &'a [u8], f: &str, lo: bool) -> R<(Elf<'a>, V<Ld>)> {
    if f.trim().is_empty() {
        return Err(e("E_PCC_INVALID_FN"));
    }
    let elf = parse_elf64_full(b)?;
    evc::audit_phdr_table_policy(
        b,
        elf.e_type,
        elf.e_machine,
        elf.e_phoff as U,
        elf.phdrs.len(),
        lo,
    )
    .map_err(map_evc)?;
    let ls: V<Ld> = elf
        .phdrs
        .iter()
        .filter(|p| p.p_type == PT_LOAD)
        .map(|p| Ld {
            p_flags: p.p_flags,
            p_offset: p.p_offset,
            p_vaddr: p.p_vaddr,
            p_paddr: p.p_paddr,
            p_filesz: p.p_filesz,
            p_memsz: p.p_memsz,
        })
        .collect();
    validate_pt_load_geometry(&ls, b.len() as u64)
        .map_err(|x| map_evc(evc::map_pt_load_geometry_err(x, &ls)))?;
    Ok((elf, ls))
}

fn extract_loaded(b: &[u8], elf: &Elf<'_>, ls: &[Ld], f: &str, max: U) -> R<ExtractedSymbolText> {
    let ss = &elf.sections;
    if elf.phdrs.is_empty() {
        return Err(e(LVM));
    }
    let mut ds = None;
    for s in ss {
        evc::audit_loaded_section_policy(s.sh_type, s.sh_size, s.name.as_bytes())
            .map_err(map_evc)?;
        if s.sh_type == evc::SHT_DYNSYM && ds.is_none() {
            ds = Some(s);
        }
    }
    let mut dps = elf.phdrs.iter().filter(|p| p.p_type == PT_DYNAMIC);
    let dp = req(dps.next(), LVM)?;
    if dps.next().is_some() {
        return Err(e("E_PCC_ELF_MULTIPLE_PT_DYNAMIC"));
    }
    let dyn_w =
        evc::verify_pt_dynamic_table(b, ls, dp.p_offset, dp.p_vaddr, dp.p_filesz, dp.p_memsz)
            .map_err(map_evc)?;
    let di = dyn_w.tags();
    for s in ss
        .iter()
        .filter(|s| s.sh_type == SHT_DYNAMIC && !s.data.is_empty())
    {
        evc::scan_dynamic_table(s.data).map_err(map_evc)?;
    }
    let ds = req(ds, DS)?;
    let (dsy, dst, dsz, dr) = (
        req(di.dt_symtab, LVM)?,
        req(di.dt_strtab, LVM)?,
        req(di.dt_strsz.filter(|&s| s > 0), DX)?,
        req(ss.get(ds.sh_link as U), LVM)?,
    );
    if dr.sh_type != evc::SHT_STRTAB {
        return Err(e(ST));
    }
    if ds.sh_addr != dsy || dr.sh_addr != dst {
        return Err(e(LVM));
    }
    if dr.sh_size != dsz
        || !ss
            .iter()
            .filter(|s| s.name == ".dynstr")
            .all(|s| s.sh_addr == dst && s.sh_size == dsz)
    {
        return Err(e(DX));
    }
    let ns = evc::validate_symtab_count(ds.sh_entsize, ds.data.len()).map_err(map_evc)? as u64;
    let md = mapped(b, ls, dst, dsz, evc::ElfViewCoreError::DynstrExtentMismatch)?;
    if mapped(
        b,
        ls,
        dsy,
        ds.sh_size,
        evc::ElfViewCoreError::LoaderViewMismatch,
    )? != ds.data
        || md != dr.data
    {
        return Err(e(LVM));
    }
    let sv = match di.dt_hash {
        Some(va) => {
            let m = evc::parse_sysv_hash_meta(b, ls, va).map_err(map_evc)?;
            let tbl = &b[m.table_off..m.table_off + m.table_len];
            let mut vis = vec![false; m.nchains as U];
            evc::validate_sysv_hash_acyclic(tbl, &m, ns, &mut vis).map_err(map_evc)?;
            Some((m, tbl))
        }
        None => None,
    };
    let gn = match di.dt_gnu_hash {
        Some(va) => {
            let m = evc::parse_gnu_hash_meta(b, ls, va, ns).map_err(map_evc)?;
            let tbl = &b[m.table_off..m.table_off + m.table_len];
            let mut vis = vec![false; m.hash_syms];
            evc::validate_gnu_hash_chains(tbl, &m, ns, &mut vis).map_err(map_evc)?;
            Some((m, tbl))
        }
        None => None,
    };
    let (vd, mut sb) = (Strtab::new(md), Bdg::sym(elf.file_len));
    let dsym = req(find_sym(elf, ds, f, Some(&vd), None, &mut sb)?, DS)?;
    evc::validate_target_fn_sym(&dsym.2, true).map_err(map_evc)?;
    if let Some((m, tbl)) = sv {
        evc::verify_sysv_hash_lookup(tbl, &m, ds.data, md, f.as_bytes(), dsym.0)
            .map_err(map_evc)?;
    }
    if let Some((m, tbl)) = gn {
        evc::verify_gnu_hash_lookup(tbl, &m, ns, ds.data, md, f.as_bytes(), dsym.0)
            .map_err(map_evc)?;
    }
    let (sec, fs, fsz) = (req(ss.get(dsym.1), LVM)?, dsym.2.st_value, dsym.2.st_size);
    let (fe, fo, fo_u, len_u) =
        evc::resolve_verified_exec_symbol_span(b, ls, fs, fsz).map_err(map_evc)?;
    let lb = &b[fo_u..fo_u + len_u];
    let res = finish(f, sec, fsz, max, fo, fs, lb)?;
    let mut ca = StCache::new(elf.file_len);
    if let Entry::Vacant(v) = ca.0.entry(StCache::sp(dr)) {
        ca.1.chg(vd.1.len())?;
        v.insert(vd);
    }
    for s in ss.iter().filter(|s| s.sh_type == evc::SHT_SYMTAB) {
        if let Some(x) = find_sym(elf, s, f, None, Some(&mut ca), &mut sb)? {
            evc::validate_target_fn_sym(&x.2, true).map_err(map_evc)?;
            if x.2.st_value != fs || x.2.st_size != fsz || x.1 != dsym.1 {
                return Err(e(LVM));
            }
        }
    }
    scan_ifuncs(elf, ds.index, false, &mut sb)?;
    let (sr, fi) = (req(fs.checked_sub(sec.sh_addr), LVM)?, iv(fs, fe));
    let no_ov = ss
        .iter()
        .filter(|o| {
            o.index != sec.index
                && o.sh_type != evc::SHT_NOBITS
                && o.sh_size > 0
                && (o.sh_flags & evc::SHF_EXECINSTR) != 0
        })
        .all(|o| !(fi.lo < o.sh_addr.saturating_add(o.sh_size) && fi.hi > o.sh_addr));
    if sec.sh_offset.checked_add(sr) != Some(fo) || sl(sec.data, sr, fsz, LVM)? != lb || !no_ov {
        return Err(e(LVM));
    }
    let (dva, dms) = (dyn_w.dyn_vaddr(), dyn_w.dyn_memsz());
    let dsp = req(iv_len(dva, dms)?, LVM)?;
    let ct = ls[req(find_containing_pt_load(ls, dva, dms, 0, 0).ok(), LVM)?];
    evc::verify_pt_dynamic_perms(dp.p_flags, ct.p_flags).map_err(map_evc)?;
    let mut wr: V<Iv> = ls
        .iter()
        .filter(|p| (p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) == 0)
        .filter_map(|p| iv_len(p.p_vaddr, p.p_memsz).transpose())
        .collect::<R<_>>()?;
    let (mut mt, pe) = (vec![], add(elf.e_phoff, elf.phdr_table_bytes, LVM)?);
    let rsecs = ss
        .iter()
        .filter(|r| {
            matches!(r.sh_type, SHT_RELA | SHT_REL) && (r.sh_flags & 2) != 0 && r.sh_size > 0
        })
        .map(|r| (r.sh_addr, r.sh_size));
    for (a, l) in [
        di.dt_rela.zip(di.dt_relasz),
        di.dt_rel.zip(di.dt_relsz),
        Some((dsy, ds.sh_size)),
        Some((dst, dsz)),
        sv.map(|(m, tbl)| (m.vaddr, tbl.len() as u64)),
        gn.map(|(m, tbl)| (m.vaddr, tbl.len() as u64)),
    ]
    .into_iter()
    .flatten()
    .chain(rsecs)
    {
        mt.extend(iv_len(a, l)?);
    }
    for (f0, f1, cr) in [(0, ELF64_EHDR_SIZE as u64, false), (elf.e_phoff, pe, true)] {
        for p in ls {
            if let Some(ov) =
                evc::verify_file_range_mapped_metadata_overlap(p, f0, f1, cr).map_err(map_evc)?
            {
                mt.push(ov);
            }
        }
    }
    evc::verify_pt_dynamic_disjoint_from_metadata(dsp, fi, &mt).map_err(map_evc)?;
    mt.push(dsp);
    wr.sort_unstable_by_key(|s| (s.lo, s.hi));
    mt.sort_unstable_by_key(|s| (s.lo, s.hi));
    let n = merge_sorted_intervals_in_place(&mut mt).map_err(|_| e(LVM))?;
    mt.truncate(n);
    let (mut rb_used, rb_lim) = (0usize, elf.file_len.saturating_mul(2));
    for (is_rela, addr, sz, ent, cnt) in [
        (
            true,
            di.dt_rela,
            di.dt_relasz,
            di.dt_relaent,
            di.dt_relacount,
        ),
        (false, di.dt_rel, di.dt_relsz, di.dt_relent, di.dt_relcount),
    ] {
        if let (Some(a), Some(s)) = (addr, sz.filter(|&s| s > 0)) {
            let tbl = mapped(b, ls, a, s, evc::ElfViewCoreError::LoaderViewMismatch)?;
            let ev = req(ent, evc::ElfViewCoreError::BadRelocStride.error_code())?;
            rb_used = evc::scan_reloc_table(
                tbl,
                ev,
                is_rela,
                Some(ds.data),
                ds.sh_entsize,
                Some(fi),
                true,
                &wr,
                &mt,
                cnt,
                rb_used,
                rb_lim,
            )
            .map_err(map_evc)?;
        }
    }
    for s in ss {
        scan_sec_reloc(elf, s, Some(fi), Some((&wr, &mt)), &mut rb_used, rb_lim)?;
    }
    Ok(res)
}

fn extract_rel(elf: &Elf<'_>, f: &str, max: U) -> R<ExtractedSymbolText> {
    let st = req(
        elf.sections.iter().find(|s| s.sh_type == evc::SHT_SYMTAB),
        "E_PCC_SYMTAB_MISSING",
    )?;
    let (mut ca, mut sb) = (StCache::new(elf.file_len), Bdg::sym(elf.file_len));
    let sym = req(
        find_sym(elf, st, f, None, Some(&mut ca), &mut sb)?,
        "E_PCC_SYMBOL_MISSING",
    )?;
    evc::validate_target_fn_sym(&sym.2, false).map_err(map_evc)?;
    scan_ifuncs(elf, st.index, true, &mut sb)?;
    let sec = req(
        elf.sections.get(sym.1),
        evc::ElfViewCoreError::SymbolInvalidSection.error_code(),
    )?;
    let raw = sl(sec.data, sym.2.st_value, sym.2.st_size, SO)?;
    let (mut rb_used, rb_lim) = (0usize, elf.file_len.saturating_mul(2));
    for r in &elf.sections {
        if r.sh_type == SHT_RELR {
            return Err(e(evc::ElfViewCoreError::RelrForbidden.error_code()));
        }
        let fov = (r.sh_info as U == sym.1).then_some(iv(
            sym.2.st_value,
            sym.2.st_value.saturating_add(sym.2.st_size),
        ));
        scan_sec_reloc(elf, r, fov, None, &mut rb_used, rb_lim)?;
    }
    finish(
        f,
        sec,
        sym.2.st_size,
        max,
        add(sec.sh_offset, sym.2.st_value, SO)?,
        sym.2.st_value,
        raw,
    )
}
