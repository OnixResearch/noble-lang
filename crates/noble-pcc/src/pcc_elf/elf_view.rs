use super::{bytes_to_hex, elf_err, ElfRes, PccElfError};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
pub use noble_pcc_elf_core::tcb_parsers::elf_view_core::{
    ELF64_SHDR_MIN_SIZE, SHN_LORESERVE, SHN_XINDEX,
};
pub use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::elf_api::*;
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::elf_internal::*;
use std::collections::BTreeMap;

ta!(U = usize, S = String, SS = &'static str);
type V<T> = Vec<T>;
type R<T = ()> = ElfRes<T>;
type Sh<'a> = Elf64ShdrFull<'a>;
type Elf<'a> = Elf64Parsed<'a>;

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

fn ec(c: SS) -> PccElfError {
    elf_err(c, c)
}
fn me(e: Pe) -> PccElfError {
    ec(e.error_code())
}
fn mv(e: Evce) -> PccElfError {
    ec(e.error_code())
}
fn idx_st(raw: &[u8]) -> V<U> {
    let mut ix = vec![0; raw.len()];
    idx_st_core(raw, &mut ix);
    ix
}
fn prep<'a>(elf: &Elf<'a>) -> (V<Sm>, V<&'a [u8]>, V<U>) {
    let ss = &elf.sections;
    let ms = ss
        .iter()
        .map(|s| Sm {
            index: s.index,
            sh_type: s.sh_type,
            sh_flags: s.sh_flags,
            sh_addr: s.sh_addr,
            sh_offset: s.sh_offset,
            sh_size: s.sh_size,
            sh_link: s.sh_link,
            sh_info: s.sh_info,
            sh_entsize: s.sh_entsize,
            is_dynstr_name: s.name == ".dynstr",
        })
        .collect();
    let ns = ss.iter().map(|s| s.name.as_bytes()).collect();
    let mut xm = vec![U::MAX; ss.len()];
    elf.symtab_shndx_by_symtab
        .iter()
        .filter(|&(&k, _)| k < ss.len())
        .for_each(|(&k, &v)| xm[k] = v);
    (ms, ns, xm)
}
fn mk_text(f: &str, s: &Sh<'_>, fo: u64, va: u64, raw: &[u8], w: &Sow) -> ExtractedSymbolText {
    let bytes = raw.to_vec();
    ExtractedSymbolText {
        fn_name: f.into(),
        section_name: s.name.into(),
        section_index: s.index,
        file_offset: fo,
        vaddr: va,
        hex: bytes_to_hex(&bytes),
        blake3: bytes_to_hex(&w.export_blake3()),
        bytes,
    }
}

pub fn parse_elf64_full(b: &[u8]) -> R<Elf<'_>> {
    let w = v_shdr_tbl(b).map_err(mv)?;
    let (po, pe) = (w.e_phoff() as U, PHENT as U);
    let phdrs = (0..w.phnum())
        .map(|i| {
            let p = p_phdr(b, po + i * pe).map_err(mv)?;
            Ok(Elf64Phdr {
                p_type: p.p_type,
                p_flags: p.p_flags,
                p_offset: p.p_offset,
                p_vaddr: p.p_vaddr,
                p_paddr: p.p_paddr,
                p_filesz: p.p_filesz,
                p_memsz: p.p_memsz,
                p_align: p.p_align,
            })
        })
        .collect::<R<_>>()?;
    let sr = &b[w.shstr_off()..w.shstr_off() + w.shstr_len()];
    let (six, mut sections, mut xm) = (idx_st(sr), V::with_capacity(w.shnum()), BTreeMap::new());
    for index in 0..w.shnum() {
        let s = p_shdr(b, w.shoff() + index * w.shentsize()).map_err(mv)?;
        let (ds, de) = shdr_span(b.len(), s.sh_type, s.sh_offset, s.sh_size).map_err(me)?;
        if shndx_ins(s.sh_type, xm.contains_key(&(s.sh_link as U))).map_err(me)? {
            xm.insert(s.sh_link as U, index);
        }
        let name = st_span(&six, s.sh_name as U)
            .and_then(|(a, z)| std::str::from_utf8(&sr[a..z]).ok())
            .unwrap_or("");
        sections.push(Sh {
            index,
            name,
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
            data: &b[ds..de],
        });
    }
    let e_type = read_u16_le(b, 16).ok_or_else(|| me(Pe::LoaderViewMismatch))?;
    Ok(Elf {
        file_len: b.len(),
        e_type,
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

pub fn extract_elf_symbol_text(elf: &[u8], f: &str) -> R<ExtractedSymbolText> {
    extract_elf_symbol_text_with_max_bytes(elf, f, MAX_PCC_TEXT_BYTES)
}
pub fn extract_elf_symbol_text_with_max_bytes(elf: &[u8], f: &str, m: U) -> R<ExtractedSymbolText> {
    let (p, l, dc) = audit_phdrs(elf, f, false)?;
    if is_loaded(p.e_type) {
        extract_loaded(elf, &p, &l, dc, f, m)
    } else {
        extract_rel(elf, &p, f, m)
    }
}
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: U,
) -> R<ExtractedSymbolText> {
    let (p, l, dc) = audit_phdrs(elf, f, true)?;
    extract_loaded(elf, &p, &l, dc, f, m)
}

fn audit_phdrs<'a>(b: &'a [u8], f: &str, lo: bool) -> R<(Elf<'a>, V<Ld>, U)> {
    fn_ne(f.as_bytes()).map_err(me)?;
    let elf = parse_elf64_full(b)?;
    let mut ls = vec![Z_LD; elf.phdrs.len()];
    let (lc, dc) = audit_ph(
        b,
        elf.e_type,
        elf.e_machine,
        elf.e_phoff as U,
        elf.phdrs.len(),
        lo,
        &mut ls,
    )
    .map_err(me)?;
    ls.truncate(lc);
    Ok((elf, ls, dc))
}

fn extract_loaded(
    b: &[u8],
    e: &Elf<'_>,
    ls: &[Ld],
    dc: U,
    f: &str,
    mx: U,
) -> R<ExtractedSymbolText> {
    let ss = &e.sections;
    one_dyn(dc).map_err(me)?;
    let dp = e
        .phdrs
        .iter()
        .find(|p| p.p_type == PT_DYN)
        .ok_or_else(|| me(Pe::LoaderViewMismatch))?;
    let (ms, ns, xm) = prep(e);
    let dp4 = [dp.p_offset, dp.p_vaddr, dp.p_filesz, dp.p_memsz];
    let dm = v_dyn_hash(b, ls, &ms, &ns, dp4).map_err(me)?;
    if let Some(m) = dm.sv_meta {
        let mut vis = vec![false; m.nchains as U];
        v_sysv(
            &b[m.table_off..m.table_off + m.table_len],
            &m,
            dm.dv.dynsym_count,
            &mut vis,
        )
        .map_err(mv)?;
    }
    if let Some(m) = dm.gn_meta {
        let s = &b[m.table_off..m.table_off + m.table_len];
        v_gnu(s, &m, dm.dv.dynsym_count, &mut vec![false; m.hash_syms]).map_err(mv)?;
    }
    let vix = idx_st(&b[dm.md_off..dm.md_off + dm.md_len]);
    let o = v_dynsym(b, ls, &ms, &ns, &xm, &dm, f.as_bytes(), mx, &vix).map_err(me)?;
    let (mut sc, mut sn) = (vec![0; b.len()], vec![(0, 0); ss.len()]);
    v_symtabs(b, &ms, &xm, &dm, &vix, f.as_bytes(), &o, &mut sc, &mut sn).map_err(me)?;
    let z = Iv { lo: 0, hi: 0 };
    let (mut wr, mut mt) = (vec![z; ls.len()], vec![z; ss.len() + ls.len() * 2 + 16]);
    let hdr = [e.e_phoff, e.phdr_table_bytes, dp.p_flags as u64];
    v_meta_rel(b, ls, &ms, hdr, &o, &mut wr, &mut mt).map_err(me)?;
    let slice = &b[o.fn_off_u..o.fn_off_u + o.fn_len_u];
    Ok(mk_text(
        f,
        &ss[o.target_sec_idx],
        o.fn_file_off,
        o.fn_vaddr,
        slice,
        &o.text_witness,
    ))
}

fn extract_rel(b: &[u8], elf: &Elf<'_>, f: &str, max: U) -> R<ExtractedSymbolText> {
    let (ms, ns, xm) = prep(elf);
    let mut sc = vec![0; b.len()];
    let (si, va, o) = v_rel_full(b, &ms, &ns, &xm, f.as_bytes(), max, &mut sc).map_err(me)?;
    let sl = &b[o.slice_start..o.slice_end];
    Ok(mk_text(
        f,
        &elf.sections[si],
        o.file_offset,
        va,
        sl,
        &o.text_witness,
    ))
}
