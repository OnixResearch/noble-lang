use super::{bytes_to_hex, elf_err, ElfRes, PccElfError};
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec, vec::Vec};
pub use noble_pcc_elf_core::elf64_loader::{
    read_u16_le, read_u32_le, read_u64_le, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
pub use noble_pcc_elf_core::tcb_parsers::elf_view_core::{
    ELF64_SHDR_MIN_SIZE, SHN_LORESERVE, SHN_XINDEX,
};
pub use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::elf_api::*;
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::elf_internal::*;
use noble_verify_core::option_b_dag::decode_utf8_string;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type R<T = ()> = ElfRes<T>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedSymbolText {
    pub fn_name: String,
    pub section_name: String,
    pub hex: String,
    pub blake3: String,
    pub section_index: usize,
    pub file_offset: u64,
    pub vaddr: u64,
    pub bytes: Vec<u8>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct Elf64ShdrFull<'a> {
    pub index: usize,
    pub name: String,
    pub sh_name: u32,
    pub sh_type: u32,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_addralign: u64,
    pub sh_entsize: u64,
    pub data: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct Elf64Parsed<'a> {
    pub file_len: usize,
    pub e_shentsize: usize,
    pub e_shstrndx: usize,
    pub e_type: u16,
    pub e_machine: u16,
    pub e_phoff: u64,
    pub phdr_table_bytes: u64,
    pub phdrs: Vec<Elf64Phdr>,
    pub sections: Vec<Elf64ShdrFull<'a>>,
    pub symtab_shndx_by_symtab: BTreeMap<usize, usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ec(c: &'static str) -> PccElfError {
    elf_err(c, c.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn me(e: Pe) -> PccElfError {
    ec(e.error_code())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mv(e: Evce) -> PccElfError {
    ec(e.error_code())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn idx_st(raw: &[u8]) -> Vec<usize> {
    if raw.len() == usize::MAX {
        return Vec::new();
    }
    let mut ix = vec![0usize; raw.len()];
    idx_st_core(raw, ix.as_mut_slice());
    ix
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn prep<'a>(elf: &'a Elf64Parsed<'a>) -> (Vec<Sm>, Vec<&'a [u8]>, Vec<usize>) {
    let ss = elf.sections.as_slice();
    let mut ms: Vec<Sm> = Vec::new();
    let mut ns: Vec<&'a [u8]> = Vec::new();
    let mut xm = vec![usize::MAX; ss.len()];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ss@.len(),
            xm@.len() == ss@.len(),
        decreases ss@.len() - i,
    ))]
    while i < ss.len() {
        let s = &ss[i];
        ms.push(Sm {
            index: s.index,
            sh_type: s.sh_type,
            sh_flags: s.sh_flags,
            sh_addr: s.sh_addr,
            sh_offset: s.sh_offset,
            sh_size: s.sh_size,
            sh_link: s.sh_link,
            sh_info: s.sh_info,
            sh_entsize: s.sh_entsize,
            is_dynstr_name: s.name.as_str() == ".dynstr",
        });
        ns.push(s.name.as_str().as_bytes());
        if let Some(v_ref) = elf.symtab_shndx_by_symtab.get(&i) {
            xm[i] = *v_ref;
        }
        i = i + 1;
    }
    (ms, ns, xm)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mk_text(
    f: &str,
    s: &Elf64ShdrFull<'_>,
    fo: u64,
    va: u64,
    raw: &[u8],
    w: &Sow,
) -> ExtractedSymbolText {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(raw);
    let eb = w.export_blake3();
    ExtractedSymbolText {
        fn_name: f.to_owned(),
        section_name: s.name.clone(),
        section_index: s.index,
        file_offset: fo,
        vaddr: va,
        hex: bytes_to_hex(bytes.as_slice()),
        blake3: bytes_to_hex(&eb),
        bytes,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_elf64_full(b: &[u8]) -> R<Elf64Parsed<'_>> {
    let w = match v_shdr_tbl(b) {
        Ok(v) => v,
        Err(e) => return Err(mv(e)),
    };
    let po = w.e_phoff() as usize;
    let pe = PHENT as usize;
    let phnum = w.phnum();
    let mut phdrs: Vec<Elf64Phdr> = Vec::new();
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant pi <= phnum, decreases phnum - pi))]
    while pi < phnum {
        let off = match pi.checked_mul(pe).and_then(|d| po.checked_add(d)) {
            Some(v) => v,
            None => return Err(me(Pe::LoaderViewMismatch)),
        };
        let p = match p_phdr(b, off) {
            Ok(v) => v,
            Err(e) => return Err(mv(e)),
        };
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
        pi = pi + 1;
    }
    let sr_end = match w.shstr_off().checked_add(w.shstr_len()) {
        Some(v) if v <= b.len() && w.shstr_off() <= v => v,
        _ => return Err(me(Pe::LoaderViewMismatch)),
    };
    let sr = &b[w.shstr_off()..sr_end];
    let six = idx_st(sr);
    let shnum = w.shnum();
    let shoff = w.shoff();
    let shentsize = w.shentsize();
    let mut sections: Vec<Elf64ShdrFull<'_>> = Vec::new();
    let mut xm: BTreeMap<usize, usize> = BTreeMap::new();
    let mut index: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant index <= shnum, decreases shnum - index))]
    while index < shnum {
        let off = match index
            .checked_mul(shentsize)
            .and_then(|d| shoff.checked_add(d))
        {
            Some(v) => v,
            None => return Err(me(Pe::LoaderViewMismatch)),
        };
        let s = match p_shdr(b, off) {
            Ok(v) => v,
            Err(e) => return Err(mv(e)),
        };
        let (ds, de) = match shdr_span(b.len(), s.sh_type, s.sh_offset, s.sh_size) {
            Ok(v) => v,
            Err(e) => return Err(me(e)),
        };
        if ds > de || de > b.len() {
            return Err(me(Pe::LoaderViewMismatch));
        }
        let link = s.sh_link as usize;
        let ins = match shndx_ins(s.sh_type, xm.contains_key(&link)) {
            Ok(v) => v,
            Err(e) => return Err(me(e)),
        };
        if ins {
            let _old = xm.insert(link, index);
        }
        let name: String = match st_span(six.as_slice(), s.sh_name as usize) {
            Some((a, z)) if a <= z && z <= sr.len() => match decode_utf8_string(&sr[a..z]) {
                Some(n) => n,
                None => String::new(),
            },
            _ => String::new(),
        };
        sections.push(Elf64ShdrFull {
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
        index = index + 1;
    }
    let e_type = match read_u16_le(b, 16) {
        Some(v) => v,
        None => return Err(me(Pe::LoaderViewMismatch)),
    };
    Ok(Elf64Parsed {
        file_len: b.len(),
        e_type,
        e_machine: w.e_machine(),
        e_phoff: w.e_phoff(),
        phdr_table_bytes: w.phdr_table_bytes(),
        e_shentsize: shentsize,
        e_shstrndx: w.shstrndx(),
        phdrs,
        sections,
        symtab_shndx_by_symtab: xm,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn extract_elf_symbol_text(elf: &[u8], f: &str) -> R<ExtractedSymbolText> {
    extract_elf_symbol_text_with_max_bytes(elf, f, MAX_PCC_TEXT_BYTES)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn extract_elf_symbol_text_with_max_bytes(
    elf: &[u8],
    f: &str,
    m: usize,
) -> R<ExtractedSymbolText> {
    let (p, l, dc) = audit_phdrs(elf, f, false)?;
    if is_loaded(p.e_type) {
        extract_loaded(elf, &p, l.as_slice(), dc, f, m)
    } else {
        extract_rel(elf, &p, f, m)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn extract_elf_dynamic_symbol_text_loader_view_only(
    elf: &[u8],
    f: &str,
    m: usize,
) -> R<ExtractedSymbolText> {
    let (p, l, dc) = audit_phdrs(elf, f, true)?;
    extract_loaded(elf, &p, l.as_slice(), dc, f, m)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn audit_phdrs<'a>(b: &'a [u8], f: &str, lo: bool) -> R<(Elf64Parsed<'a>, Vec<Ld>, usize)> {
    match fn_ne(f.as_bytes()) {
        Ok(()) => {}
        Err(e) => return Err(me(e)),
    }
    let elf = parse_elf64_full(b)?;
    let mut ls = vec![Z_LD; elf.phdrs.len()];
    let (lc, dc) = match audit_ph(
        b,
        elf.e_type,
        elf.e_machine,
        elf.e_phoff as usize,
        elf.phdrs.len(),
        lo,
        ls.as_mut_slice(),
    ) {
        Ok(v) => v,
        Err(e) => return Err(me(e)),
    };
    ls.truncate(lc);
    Ok((elf, ls, dc))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn find_pt_dyn<'a>(phdrs: &'a [Elf64Phdr]) -> Option<&'a Elf64Phdr> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= phdrs@.len(), decreases phdrs@.len() - i))]
    while i < phdrs.len() {
        if phdrs[i].p_type == PT_DYN {
            return Some(&phdrs[i]);
        }
        i = i + 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn extract_loaded(
    b: &[u8],
    e: &Elf64Parsed<'_>,
    ls: &[Ld],
    dc: usize,
    f: &str,
    mx: usize,
) -> R<ExtractedSymbolText> {
    let ss = e.sections.as_slice();
    match one_dyn(dc) {
        Ok(()) => {}
        Err(err) => return Err(me(err)),
    }
    let dp = match find_pt_dyn(e.phdrs.as_slice()) {
        Some(v) => v,
        None => return Err(me(Pe::LoaderViewMismatch)),
    };
    let (ms, ns, xm) = prep(e);
    let dp4 = [dp.p_offset, dp.p_vaddr, dp.p_filesz, dp.p_memsz];
    let dm = match v_dyn_hash(b, ls, ms.as_slice(), ns.as_slice(), dp4) {
        Ok(v) => v,
        Err(err) => return Err(me(err)),
    };
    if let Some(m) = dm.sv_meta {
        let end = match m.table_off.checked_add(m.table_len) {
            Some(v) if m.table_off <= v && v <= b.len() => v,
            _ => return Err(me(Pe::LoaderViewMismatch)),
        };
        let nb_u = m.nbuckets as usize;
        let nc_u = m.nchains as usize;
        if nb_u > 0x0FFF_FFFFusize || nc_u > 0x0FFF_FFFFusize {
            return Err(me(Pe::LoaderViewMismatch));
        }
        let exp_ch = 8usize + nb_u * 4usize;
        let exp_len = 8usize + (nb_u + nc_u) * 4usize;
        let tbl = &b[m.table_off..end];
        if m.nbuckets == 0 || m.chains_off != exp_ch || tbl.len() != exp_len {
            return Err(me(Pe::LoaderViewMismatch));
        }
        let mut vis = vec![false; nc_u];
        if vis.len() != nc_u {
            return Err(me(Pe::LoaderViewMismatch));
        }
        match v_sysv(tbl, &m, dm.dv.dynsym_count, vis.as_mut_slice()) {
            Ok(()) => {}
            Err(err) => return Err(mv(err)),
        }
    }
    if let Some(m) = dm.gn_meta {
        let end = match m.table_off.checked_add(m.table_len) {
            Some(v) if m.table_off <= v && v <= b.len() => v,
            _ => return Err(me(Pe::LoaderViewMismatch)),
        };
        let nsyms = dm.dv.dynsym_count;
        let bl_u = m.bloom_size as usize;
        let nb_u = m.nbuckets as usize;
        if bl_u > 0x00FF_FFFFusize || nb_u > 0x00FF_FFFFusize || m.hash_syms > 0x00FF_FFFFusize {
            return Err(me(Pe::LoaderViewMismatch));
        }
        let exp_bo = 16usize + bl_u * 8usize;
        let exp_co = exp_bo + nb_u * 4usize;
        let exp_len = exp_co + m.hash_syms * 4usize;
        let tbl = &b[m.table_off..end];
        if m.nbuckets == 0
            || (m.symoffset as u64) > nsyms
            || (m.hash_syms as u64) != nsyms - (m.symoffset as u64)
            || m.buckets_off != exp_bo
            || m.chains_off != exp_co
            || tbl.len() != exp_len
        {
            return Err(me(Pe::LoaderViewMismatch));
        }
        let mut vis = vec![false; m.hash_syms];
        if vis.len() != m.hash_syms {
            return Err(me(Pe::LoaderViewMismatch));
        }
        match v_gnu(tbl, &m, nsyms, vis.as_mut_slice()) {
            Ok(()) => {}
            Err(err) => return Err(mv(err)),
        }
    }
    let md_end = match dm.md_off.checked_add(dm.md_len) {
        Some(v) if dm.md_off <= v && v <= b.len() => v,
        _ => return Err(me(Pe::LoaderViewMismatch)),
    };
    let vix = idx_st(&b[dm.md_off..md_end]);
    let o = match v_dynsym(
        b,
        ls,
        ms.as_slice(),
        ns.as_slice(),
        xm.as_slice(),
        &dm,
        f.as_bytes(),
        mx,
        vix.as_slice(),
    ) {
        Ok(v) => v,
        Err(err) => return Err(me(err)),
    };
    let mut sc = vec![0usize; b.len()];
    let mut sn = vec![(0usize, 0usize); ss.len()];
    match v_symtabs(
        b,
        ms.as_slice(),
        xm.as_slice(),
        &dm,
        vix.as_slice(),
        f.as_bytes(),
        &o,
        sc.as_mut_slice(),
        sn.as_mut_slice(),
    ) {
        Ok(()) => {}
        Err(err) => return Err(me(err)),
    }
    let z = Iv { lo: 0, hi: 0 };
    let mt_cap = ss
        .len()
        .saturating_add(ls.len())
        .saturating_add(ls.len())
        .saturating_add(16);
    let mut wr = vec![z; ls.len()];
    let mut mt = vec![z; mt_cap];
    let hdr = [e.e_phoff, e.phdr_table_bytes, dp.p_flags as u64];
    match v_meta_rel(
        b,
        ls,
        ms.as_slice(),
        hdr,
        &o,
        wr.as_mut_slice(),
        mt.as_mut_slice(),
    ) {
        Ok(()) => {}
        Err(err) => return Err(me(err)),
    }
    let fn_end = match o.fn_off_u.checked_add(o.fn_len_u) {
        Some(v) if o.fn_off_u <= v && v <= b.len() => v,
        _ => return Err(me(Pe::LoaderViewMismatch)),
    };
    if o.target_sec_idx >= ss.len() {
        return Err(me(Pe::LoaderViewMismatch));
    }
    let slice = &b[o.fn_off_u..fn_end];
    Ok(mk_text(
        f,
        &ss[o.target_sec_idx],
        o.fn_file_off,
        o.fn_vaddr,
        slice,
        &o.text_witness,
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn extract_rel(b: &[u8], elf: &Elf64Parsed<'_>, f: &str, max: usize) -> R<ExtractedSymbolText> {
    let (ms, ns, xm) = prep(elf);
    let mut sc = vec![0usize; b.len()];
    let (si, va, o) = match v_rel_full(
        b,
        ms.as_slice(),
        ns.as_slice(),
        xm.as_slice(),
        f.as_bytes(),
        max,
        sc.as_mut_slice(),
    ) {
        Ok(v) => v,
        Err(err) => return Err(me(err)),
    };
    if o.slice_start > o.slice_end || o.slice_end > b.len() || si >= elf.sections.len() {
        return Err(me(Pe::LoaderViewMismatch));
    }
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
