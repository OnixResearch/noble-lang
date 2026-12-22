#![forbid(unsafe_code)]
//! Independent ELF64 loader-view executable hasher backed by Verus-verified
//! `noble-pcc-elf-core::elf64_loader`.
//!
//! Never trusts compiler-reported text hashes or ELF section headers alone:
//! 1. Validates ELF64 header (`parse_elf64_header`).
//! 2. Extracts all `PT_LOAD` segments and validates W^X, non-overlap, file bounds,
//!    and 4 KiB page-disjointness (`validate_pt_load_geometry`).
//! 3. Hashes every loader-visible executable `PT_LOAD` (`PF_X`) segment directly
//!    from its file-backed bytes (`loader_exec_blake3`, `loader_exec_len`).
//! 4. Resolves the exported dynamic symbol strictly through `PT_DYNAMIC`
//!    (`DT_HASH`, `DT_SYMTAB`, `DT_STRTAB`, `DT_STRSZ`, `DT_SYMENT`) mapped through
//!    `PT_LOAD`, checks containment in an executable non-writable `PT_LOAD` segment
//!    via `find_containing_pt_load`, and hashes the exact symbol code slice
//!    (`symbol_exec_blake3`, `symbol_exec_domain_blake3`, `symbol_exec_len`).

use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u16_le, read_u32_le, read_u64_le,
    validate_pt_load_geometry, PtLoadEntry, ELF64_PHENTSIZE, ET_DYN, ET_EXEC, PF_R, PF_W, PF_X,
};
use noble_ssa_ast::pcc_types::hash_pcc_text_bytes;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;

const DT_NULL: i64 = 0;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;

const ELF64_DYN_SIZE: usize = 16;
const ELF64_SYM_SIZE: usize = 24;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;

/// Independently extracted loader-view executable measurements for an emitted ELF64 image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderExecDigest {
    pub elf_blake3: String,
    pub elf_len: usize,
    pub exec_segment_count: usize,
    pub loader_exec_blake3: String,
    pub loader_exec_len: usize,
    pub symbol_name: Option<String>,
    pub symbol_exec_blake3: Option<String>,
    pub symbol_exec_domain_blake3: Option<String>,
    pub symbol_exec_len: Option<usize>,
}

/// Independently parse `elf_bytes` and compute loader-visible executable digests.
///
/// If `expected_symbol` is `Some(sym)`, strictly resolves `sym` through `PT_DYNAMIC`
/// and verifies it maps into a non-writable `PF_X` `PT_LOAD` segment.
pub fn inspect_loader_exec(
    elf_bytes: &[u8],
    expected_symbol: Option<&str>,
) -> Result<LoaderExecDigest, String> {
    let hdr = parse_elf64_header(elf_bytes)
        .map_err(|e| format!("E_ELF_HEADER: ELF64 header validation failed: {e:?}"))?;
    if hdr.e_type != ET_DYN && hdr.e_type != ET_EXEC {
        return Err(format!(
            "E_ELF_TYPE: unsupported e_type={} (expected ET_DYN or ET_EXEC)",
            hdr.e_type
        ));
    }

    let mut pt_loads = Vec::new();
    let mut pt_dynamic: Option<(u64, u64, u64, u64)> = None;

    for idx in 0..usize::from(hdr.e_phnum) {
        let ph_off = (hdr.e_phoff as usize)
            .checked_add(idx.saturating_mul(usize::from(ELF64_PHENTSIZE)))
            .ok_or_else(|| "E_ELF_PHDR: phdr offset overflow".to_string())?;
        let p_type = read_u32_le(elf_bytes, ph_off)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_type".to_string())?;
        let p_flags = read_u32_le(elf_bytes, ph_off + 4)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_flags".to_string())?;
        let p_offset = read_u64_le(elf_bytes, ph_off + 8)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_offset".to_string())?;
        let p_vaddr = read_u64_le(elf_bytes, ph_off + 16)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_vaddr".to_string())?;
        let p_paddr = read_u64_le(elf_bytes, ph_off + 24)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_paddr".to_string())?;
        let p_filesz = read_u64_le(elf_bytes, ph_off + 32)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_filesz".to_string())?;
        let p_memsz = read_u64_le(elf_bytes, ph_off + 40)
            .ok_or_else(|| "E_ELF_PHDR: truncated p_memsz".to_string())?;

        if p_type == PT_LOAD {
            pt_loads.push(PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        } else if p_type == PT_DYNAMIC {
            if pt_dynamic.is_some() {
                return Err("E_ELF_DYNAMIC: duplicate PT_DYNAMIC segment".to_string());
            }
            pt_dynamic = Some((p_offset, p_vaddr, p_filesz, p_memsz));
        }
    }

    if pt_loads.is_empty() {
        return Err("E_ELF_PT_LOAD: zero PT_LOAD segments".to_string());
    }
    validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64)
        .map_err(|e| format!("E_ELF_PT_LOAD_GEOMETRY: {e:?}"))?;

    let mut exec_hasher = blake3::Hasher::new();
    let mut exec_segment_count: usize = 0;
    let mut loader_exec_len: usize = 0;

    for seg in &pt_loads {
        if (seg.p_flags & PF_X) != 0 {
            if seg.p_filesz != seg.p_memsz {
                return Err(format!(
                    "E_ELF_EXEC_BSS: executable PT_LOAD at vaddr=0x{:x} has filesz={} != memsz={}",
                    seg.p_vaddr, seg.p_filesz, seg.p_memsz
                ));
            }
            let start = usize::try_from(seg.p_offset)
                .map_err(|_| "E_ELF_OFFSET: p_offset exceeds usize".to_string())?;
            let len = usize::try_from(seg.p_filesz)
                .map_err(|_| "E_ELF_SIZE: p_filesz exceeds usize".to_string())?;
            let end = start
                .checked_add(len)
                .ok_or_else(|| "E_ELF_BOUNDS: segment file end overflow".to_string())?;
            let slice = elf_bytes
                .get(start..end)
                .ok_or_else(|| "E_ELF_BOUNDS: executable PT_LOAD outside file".to_string())?;
            exec_hasher.update(&(slice.len() as u64).to_le_bytes());
            exec_hasher.update(slice);
            exec_segment_count += 1;
            loader_exec_len = loader_exec_len
                .checked_add(len)
                .ok_or_else(|| "E_ELF_SIZE: total executable length overflow".to_string())?;
        }
    }

    if exec_segment_count == 0 || loader_exec_len == 0 {
        return Err("E_ELF_NO_EXEC: image has no non-empty executable PT_LOAD segment".to_string());
    }

    let (symbol_name, symbol_exec_blake3, symbol_exec_domain_blake3, symbol_exec_len) =
        match expected_symbol {
            Some(sym) => {
                let slice = extract_dynamic_symbol_exec_bytes(elf_bytes, &pt_loads, pt_dynamic, sym)?;
                (
                    Some(sym.to_string()),
                    Some(blake3::hash(slice).to_hex().to_string()),
                    Some(hash_pcc_text_bytes(slice)),
                    Some(slice.len()),
                )
            }
            None => (None, None, None, None),
        };

    Ok(LoaderExecDigest {
        elf_blake3: blake3::hash(elf_bytes).to_hex().to_string(),
        elf_len: elf_bytes.len(),
        exec_segment_count,
        loader_exec_blake3: exec_hasher.finalize().to_hex().to_string(),
        loader_exec_len,
        symbol_name,
        symbol_exec_blake3,
        symbol_exec_domain_blake3,
        symbol_exec_len,
    })
}

fn map_vaddr_slice<'a>(
    elf_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    len: u64,
    req_flags: u32,
    forbid_flags: u32,
) -> Result<&'a [u8], String> {
    let seg_idx = find_containing_pt_load(pt_loads, vaddr, len, req_flags, forbid_flags)
        .map_err(|e| format!("E_ELF_VADDR_MAP: vaddr=0x{vaddr:x} len={len}: {e:?}"))?;
    let seg = &pt_loads[seg_idx];
    let rel = vaddr
        .checked_sub(seg.p_vaddr)
        .ok_or_else(|| "E_ELF_VADDR_MAP: vaddr underflow".to_string())?;
    let rel_end = rel
        .checked_add(len)
        .ok_or_else(|| "E_ELF_VADDR_MAP: vaddr end overflow".to_string())?;
    if rel_end > seg.p_filesz {
        return Err(format!(
            "E_ELF_NON_FILE_BACKED: vaddr=0x{vaddr:x} len={len} extends past p_filesz"
        ));
    }
    let file_start = usize::try_from(
        seg.p_offset
            .checked_add(rel)
            .ok_or_else(|| "E_ELF_VADDR_MAP: file offset overflow".to_string())?,
    )
    .map_err(|_| "E_ELF_VADDR_MAP: file offset exceeds usize".to_string())?;
    let len_usize = usize::try_from(len)
        .map_err(|_| "E_ELF_VADDR_MAP: length exceeds usize".to_string())?;
    let file_end = file_start
        .checked_add(len_usize)
        .ok_or_else(|| "E_ELF_VADDR_MAP: file end overflow".to_string())?;
    elf_bytes
        .get(file_start..file_end)
        .ok_or_else(|| "E_ELF_VADDR_MAP: mapped slice out of file bounds".to_string())
}

fn extract_dynamic_symbol_exec_bytes<'a>(
    elf_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    pt_dynamic: Option<(u64, u64, u64, u64)>,
    symbol_name: &str,
) -> Result<&'a [u8], String> {
    let (dyn_off, dyn_vaddr, dyn_filesz, dyn_memsz) =
        pt_dynamic.ok_or_else(|| "E_ELF_DYNAMIC: missing PT_DYNAMIC segment".to_string())?;
    if dyn_filesz != dyn_memsz || dyn_filesz == 0 || dyn_filesz % (ELF64_DYN_SIZE as u64) != 0 {
        return Err("E_ELF_DYNAMIC: invalid PT_DYNAMIC size".to_string());
    }
    let dyn_file_start = usize::try_from(dyn_off)
        .map_err(|_| "E_ELF_DYNAMIC: p_offset exceeds usize".to_string())?;
    let dyn_len = usize::try_from(dyn_filesz)
        .map_err(|_| "E_ELF_DYNAMIC: p_filesz exceeds usize".to_string())?;
    let dyn_file_end = dyn_file_start
        .checked_add(dyn_len)
        .ok_or_else(|| "E_ELF_DYNAMIC: file end overflow".to_string())?;
    let dyn_file_slice = elf_bytes
        .get(dyn_file_start..dyn_file_end)
        .ok_or_else(|| "E_ELF_DYNAMIC: PT_DYNAMIC out of file bounds".to_string())?;
    let dyn_mapped_slice = map_vaddr_slice(elf_bytes, pt_loads, dyn_vaddr, dyn_filesz, PF_R, PF_X)?;
    if dyn_file_slice != dyn_mapped_slice {
        return Err("E_ELF_DYNAMIC: PT_DYNAMIC file bytes differ from PT_LOAD mapped bytes".to_string());
    }

    let mut dt_hash: Option<u64> = None;
    let mut dt_symtab: Option<u64> = None;
    let mut dt_strtab: Option<u64> = None;
    let mut dt_strsz: Option<u64> = None;
    let mut dt_syment: Option<u64> = None;

    let mut pos = 0usize;
    while pos + ELF64_DYN_SIZE <= dyn_mapped_slice.len() {
        let tag = read_u64_le(dyn_mapped_slice, pos)
            .ok_or_else(|| "E_ELF_DYNAMIC: truncated d_tag".to_string())? as i64;
        let val = read_u64_le(dyn_mapped_slice, pos + 8)
            .ok_or_else(|| "E_ELF_DYNAMIC: truncated d_val".to_string())?;
        pos += ELF64_DYN_SIZE;
        match tag {
            DT_NULL => break,
            DT_HASH => dt_hash = Some(val),
            DT_SYMTAB => dt_symtab = Some(val),
            DT_STRTAB => dt_strtab = Some(val),
            DT_STRSZ => dt_strsz = Some(val),
            DT_SYMENT => dt_syment = Some(val),
            _ => {}
        }
    }

    let hash_vaddr = dt_hash.ok_or_else(|| "E_ELF_DYNAMIC: missing DT_HASH".to_string())?;
    let symtab_vaddr = dt_symtab.ok_or_else(|| "E_ELF_DYNAMIC: missing DT_SYMTAB".to_string())?;
    let strtab_vaddr = dt_strtab.ok_or_else(|| "E_ELF_DYNAMIC: missing DT_STRTAB".to_string())?;
    let strsz = dt_strsz.ok_or_else(|| "E_ELF_DYNAMIC: missing DT_STRSZ".to_string())?;
    let syment = dt_syment.ok_or_else(|| "E_ELF_DYNAMIC: missing DT_SYMENT".to_string())?;
    if syment != ELF64_SYM_SIZE as u64 {
        return Err(format!("E_ELF_DYNAMIC: unexpected DT_SYMENT={syment}"));
    }

    let hash_hdr = map_vaddr_slice(elf_bytes, pt_loads, hash_vaddr, 8, PF_R, PF_X)?;
    let nchain = read_u32_le(hash_hdr, 4)
        .ok_or_else(|| "E_ELF_HASH: truncated DT_HASH nchain".to_string())?;
    if nchain == 0 {
        return Err("E_ELF_HASH: empty DT_HASH nchain".to_string());
    }
    let symtab_bytes_len = u64::from(nchain)
        .checked_mul(ELF64_SYM_SIZE as u64)
        .ok_or_else(|| "E_ELF_SYMTAB: size overflow".to_string())?;
    let symtab = map_vaddr_slice(elf_bytes, pt_loads, symtab_vaddr, symtab_bytes_len, PF_R, PF_X)?;
    let strtab = map_vaddr_slice(elf_bytes, pt_loads, strtab_vaddr, strsz, PF_R, PF_X)?;

    let mut matched: Option<(u64, u64)> = None;
    for sym_idx in 0..usize::try_from(nchain).map_err(|_| "E_ELF_SYMTAB: nchain overflow".to_string())? {
        let base = sym_idx * ELF64_SYM_SIZE;
        let st_name = read_u32_le(symtab, base)
            .ok_or_else(|| "E_ELF_SYMTAB: truncated st_name".to_string())? as usize;
        let st_info = *symtab
            .get(base + 4)
            .ok_or_else(|| "E_ELF_SYMTAB: truncated st_info".to_string())?;
        let st_shndx = read_u16_le(symtab, base + 6)
            .ok_or_else(|| "E_ELF_SYMTAB: truncated st_shndx".to_string())?;
        let st_value = read_u64_le(symtab, base + 8)
            .ok_or_else(|| "E_ELF_SYMTAB: truncated st_value".to_string())?;
        let st_size = read_u64_le(symtab, base + 16)
            .ok_or_else(|| "E_ELF_SYMTAB: truncated st_size".to_string())?;

        if st_shndx == 0 || st_name >= strtab.len() {
            continue;
        }
        let name_end = strtab[st_name..]
            .iter()
            .position(|&b| b == 0)
            .ok_or_else(|| "E_ELF_STRTAB: unterminated symbol name".to_string())?;
        let name = std::str::from_utf8(&strtab[st_name..st_name + name_end])
            .map_err(|_| "E_ELF_STRTAB: non-UTF-8 symbol name".to_string())?;
        let bind = st_info >> 4;
        let ty = st_info & 0x0f;
        if name == symbol_name && bind == STB_GLOBAL && ty == STT_FUNC {
            if matched.is_some() {
                return Err(format!(
                    "E_ELF_SYMBOL_DUP: duplicate global FUNC symbol `{symbol_name}`"
                ));
            }
            if st_size == 0 {
                return Err(format!(
                    "E_ELF_SYMBOL_EMPTY: symbol `{symbol_name}` has st_size == 0"
                ));
            }
            matched = Some((st_value, st_size));
        }
    }

    let (st_value, st_size) = matched
        .ok_or_else(|| format!("E_ELF_SYMBOL_MISSING: dynamic FUNC symbol `{symbol_name}` not found"))?;
    map_vaddr_slice(elf_bytes, pt_loads, st_value, st_size, PF_R | PF_X, PF_W)
}

