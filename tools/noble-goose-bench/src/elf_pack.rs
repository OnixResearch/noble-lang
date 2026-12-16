//! Pure safe ELF64 `ET_DYN` shared-object packer and `.dynsym` / `PT_DYNAMIC` symbol size
//! extractor for `noble-goose-bench` (strictly outside Noble's TCB).
//!
//! Emits a minimal freestanding, zero-`DT_NEEDED`, zero-`PT_INTERP`, W^X-clean,
//! `PT_DYNAMIC`-mapped-byte-equal ELF64 shared object with contiguous `PF_R|PF_X` `.text`
//! (zero inter-symbol padding and zero trailing padding).

use std::collections::BTreeMap;

const PAGE_SIZE: usize = 4096;
const EHDR_SIZE: usize = 64;
const PHENT_SIZE: usize = 56;
const PHNUM: usize = 4;
const SHENT_SIZE: usize = 64;
const SHNUM: usize = 3;

#[derive(Debug, Clone)]
pub struct SymbolBlob {
    pub name: String,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct PackedSharedObject {
    pub elf_bytes: Vec<u8>,
    pub text_len_bytes: usize,
    pub symbol_offsets: BTreeMap<String, (u64, u64)>,
}

fn checked_align_up(val: usize, align: usize) -> Result<usize, String> {
    if align == 0 || !align.is_power_of_two() {
        return Err(format!("invalid non-power-of-two alignment {align}"));
    }
    let mask = align - 1;
    let bumped = val
        .checked_add(mask)
        .ok_or_else(|| format!("align_up overflow for val={val} align={align}"))?;
    Ok(bumped & !mask)
}

fn elf_sysv_hash(name: &str) -> u32 {
    let mut h: u32 = 0;
    for b in name.bytes() {
        h = (h << 4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

fn write_u16_le(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

fn write_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_i64_le(buf: &mut [u8], off: usize, val: i64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| format!("ELF64 truncated reading u16 at offset {off}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, String> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| format!("ELF64 truncated reading u32 at offset {off}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, String> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| format!("ELF64 truncated reading u64 at offset {off}"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_cstr(bytes: &[u8], start: usize) -> Result<String, String> {
    if start >= bytes.len() {
        return Err(format!("ELF64 string offset {start} out of bounds"));
    }
    let tail = &bytes[start..];
    let nul_pos = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("ELF64 unterminated string at offset {start}"))?;
    String::from_utf8(tail[..nul_pos].to_vec())
        .map_err(|e| format!("ELF64 invalid UTF-8 symbol name at offset {start}: {e}"))
}

/// Packs compiled x86-64 machine-code blobs into a single freestanding W^X-clean ELF64 `ET_DYN`
/// shared library loadable by `dlopen`/`dlsym`.
pub fn build_elf64_shared_object(blobs: &[SymbolBlob]) -> Result<PackedSharedObject, String> {
    if blobs.is_empty() {
        return Err("cannot build ELF64 shared object with zero symbols".to_owned());
    }

    let mut text_bytes: Vec<u8> = Vec::new();
    let mut symbol_offsets: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    let mut dynstr: Vec<u8> = vec![0u8];
    let mut sym_name_offs: Vec<u32> = Vec::with_capacity(blobs.len());
    let mut sym_vaddrs: Vec<u64> = Vec::with_capacity(blobs.len());

    for blob in blobs {
        if blob.name.is_empty() || blob.name.contains('\0') {
            return Err(format!("invalid symbol name '{}'", blob.name));
        }
        if blob.bytes.is_empty() {
            return Err(format!("symbol '{}' has 0 code bytes", blob.name));
        }
        let vaddr = u64::try_from(PAGE_SIZE + text_bytes.len())
            .map_err(|_| "symbol vaddr overflow".to_owned())?;
        let size = u64::try_from(blob.bytes.len())
            .map_err(|_| "symbol size overflow".to_owned())?;
        if symbol_offsets.insert(blob.name.clone(), (vaddr, size)).is_some() {
            return Err(format!("duplicate symbol name '{}'", blob.name));
        }
        let name_off = u32::try_from(dynstr.len())
            .map_err(|_| "dynstr offset overflow".to_owned())?;
        dynstr.extend_from_slice(blob.name.as_bytes());
        dynstr.push(0u8);
        sym_name_offs.push(name_off);
        sym_vaddrs.push(vaddr);
        text_bytes.extend_from_slice(&blob.bytes);
    }

    let nsym = blobs.len() + 1;
    let nbucket = (blobs.len() * 2).max(1);
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nsym];
    for (i, blob) in blobs.iter().enumerate() {
        let sym_idx = u32::try_from(i + 1).map_err(|_| "symbol index overflow".to_owned())?;
        let b_idx = usize::try_from(elf_sysv_hash(&blob.name)).unwrap_or(0) % nbucket;
        chains[i + 1] = buckets[b_idx];
        buckets[b_idx] = sym_idx;
    }

    let mut hash_buf = vec![0u8; (2 + nbucket + nsym) * 4];
    write_u32_le(
        &mut hash_buf,
        0,
        u32::try_from(nbucket).map_err(|_| "nbucket overflow".to_owned())?,
    );
    write_u32_le(
        &mut hash_buf,
        4,
        u32::try_from(nsym).map_err(|_| "nsym overflow".to_owned())?,
    );
    for (i, &b) in buckets.iter().enumerate() {
        write_u32_le(&mut hash_buf, 8 + i * 4, b);
    }
    for (i, &c) in chains.iter().enumerate() {
        write_u32_le(&mut hash_buf, 8 + (nbucket + i) * 4, c);
    }

    let mut dynsym = vec![0u8; nsym * 24];
    for (i, blob) in blobs.iter().enumerate() {
        let base = (i + 1) * 24;
        write_u32_le(&mut dynsym, base, sym_name_offs[i]);
        dynsym[base + 4] = (1u8 << 4) | 2u8; // STB_GLOBAL | STT_FUNC
        dynsym[base + 5] = 0u8; // STV_DEFAULT
        write_u16_le(&mut dynsym, base + 6, 1u16); // st_shndx = 1 (.text)
        write_u64_le(&mut dynsym, base + 8, sym_vaddrs[i]);
        write_u64_le(
            &mut dynsym,
            base + 16,
            u64::try_from(blob.bytes.len()).map_err(|_| "st_size overflow".to_owned())?,
        );
    }

    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";

    let phdr_off = EHDR_SIZE;
    let hash_off = checked_align_up(phdr_off + PHNUM * PHENT_SIZE, 8)?;
    let dynsym_off = checked_align_up(hash_off + hash_buf.len(), 8)?;
    let dynstr_off = checked_align_up(dynsym_off + dynsym.len(), 8)?;
    let dynamic_off = checked_align_up(dynstr_off + dynstr.len(), 8)?;

    let dyn_entries: [(i64, u64); 6] = [
        (4, u64::try_from(hash_off).map_err(|_| "DT_HASH overflow".to_owned())?),
        (5, u64::try_from(dynstr_off).map_err(|_| "DT_STRTAB overflow".to_owned())?),
        (6, u64::try_from(dynsym_off).map_err(|_| "DT_SYMTAB overflow".to_owned())?),
        (10, u64::try_from(dynstr.len()).map_err(|_| "DT_STRSZ overflow".to_owned())?),
        (11, 24u64),
        (0, 0u64),
    ];
    let dynamic_size = dyn_entries.len() * 16;
    let shstrtab_off = checked_align_up(dynamic_off + dynamic_size, 8)?;
    let shdr_off = checked_align_up(shstrtab_off + shstrtab.len(), 8)?;
    let ro_size = shdr_off + SHNUM * SHENT_SIZE;
    if ro_size > PAGE_SIZE {
        return Err(format!(
            "ELF64 RO metadata ({ro_size} B) exceeded {PAGE_SIZE} B page"
        ));
    }

    let mut elf = vec![0u8; PAGE_SIZE + text_bytes.len()];
    elf[0..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    write_u16_le(&mut elf, 16, 3); // ET_DYN
    write_u16_le(&mut elf, 18, 62); // EM_X86_64
    write_u32_le(&mut elf, 20, 1); // EV_CURRENT
    write_u64_le(&mut elf, 24, 0); // e_entry
    write_u64_le(&mut elf, 32, u64::try_from(phdr_off).unwrap_or(0));
    write_u64_le(&mut elf, 40, u64::try_from(shdr_off).unwrap_or(0));
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, u16::try_from(EHDR_SIZE).unwrap_or(64));
    write_u16_le(&mut elf, 54, u16::try_from(PHENT_SIZE).unwrap_or(56));
    write_u16_le(&mut elf, 56, u16::try_from(PHNUM).unwrap_or(4));
    write_u16_le(&mut elf, 58, u16::try_from(SHENT_SIZE).unwrap_or(64));
    write_u16_le(&mut elf, 60, u16::try_from(SHNUM).unwrap_or(3));
    write_u16_le(&mut elf, 62, 2); // .shstrtab

    let write_phdr = |buf: &mut [u8],
                      idx: usize,
                      p_type: u32,
                      p_flags: u32,
                      p_off: u64,
                      p_vaddr: u64,
                      p_sz: u64,
                      p_align: u64| {
        let b = phdr_off + idx * PHENT_SIZE;
        write_u32_le(buf, b, p_type);
        write_u32_le(buf, b + 4, p_flags);
        write_u64_le(buf, b + 8, p_off);
        write_u64_le(buf, b + 16, p_vaddr);
        write_u64_le(buf, b + 24, p_vaddr);
        write_u64_le(buf, b + 32, p_sz);
        write_u64_le(buf, b + 40, p_sz);
        write_u64_le(buf, b + 48, p_align);
    };

    let page_u64 = u64::try_from(PAGE_SIZE).unwrap_or(4096);
    let ro_u64 = u64::try_from(ro_size).map_err(|_| "ro_size overflow".to_owned())?;
    let text_u64 = u64::try_from(text_bytes.len()).map_err(|_| "text_len overflow".to_owned())?;
    let dyn_off_u64 = u64::try_from(dynamic_off).map_err(|_| "dyn_off overflow".to_owned())?;
    let dyn_sz_u64 = u64::try_from(dynamic_size).map_err(|_| "dyn_sz overflow".to_owned())?;

    write_phdr(&mut elf, 0, 1, 0x4, 0, 0, ro_u64, page_u64); // PT_LOAD PF_R
    write_phdr(&mut elf, 1, 1, 0x5, page_u64, page_u64, text_u64, page_u64); // PT_LOAD PF_R|PF_X
    write_phdr(&mut elf, 2, 2, 0x4, dyn_off_u64, dyn_off_u64, dyn_sz_u64, 8); // PT_DYNAMIC
    write_phdr(&mut elf, 3, 0x6474_e551, 0x6, 0, 0, 0, 16); // PT_GNU_STACK (NX)

    let write_shdr = |buf: &mut [u8],
                      idx: usize,
                      sh_name: u32,
                      sh_type: u32,
                      sh_flags: u64,
                      sh_addr: u64,
                      sh_off: u64,
                      sh_size: u64,
                      sh_align: u64| {
        let b = shdr_off + idx * SHENT_SIZE;
        write_u32_le(buf, b, sh_name);
        write_u32_le(buf, b + 4, sh_type);
        write_u64_le(buf, b + 8, sh_flags);
        write_u64_le(buf, b + 16, sh_addr);
        write_u64_le(buf, b + 24, sh_off);
        write_u64_le(buf, b + 32, sh_size);
        write_u32_le(buf, b + 40, 0);
        write_u32_le(buf, b + 44, 0);
        write_u64_le(buf, b + 48, sh_align);
        write_u64_le(buf, b + 56, 0);
    };

    write_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0);
    write_shdr(&mut elf, 1, 1, 1, 0x6, page_u64, page_u64, text_u64, 16);
    write_shdr(
        &mut elf,
        2,
        7,
        3,
        0,
        0,
        u64::try_from(shstrtab_off).unwrap_or(0),
        u64::try_from(shstrtab.len()).unwrap_or(0),
        1,
    );

    elf[hash_off..hash_off + hash_buf.len()].copy_from_slice(&hash_buf);
    elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    for (i, &(tag, val)) in dyn_entries.iter().enumerate() {
        let b = dynamic_off + i * 16;
        write_i64_le(&mut elf, b, tag);
        write_u64_le(&mut elf, b + 8, val);
    }
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    elf[PAGE_SIZE..PAGE_SIZE + text_bytes.len()].copy_from_slice(&text_bytes);

    Ok(PackedSharedObject {
        elf_bytes: elf,
        text_len_bytes: text_bytes.len(),
        symbol_offsets,
    })
}

/// Pure safe ELF64 `.dynsym` (SHT_DYNSYM = 11) and `PT_DYNAMIC` function symbol size extractor.
pub fn extract_elf64_dynsym_sizes(bytes: &[u8]) -> Result<BTreeMap<String, u64>, String> {
    if bytes.len() < 64 {
        return Err("ELF64 image shorter than 64-byte header".to_owned());
    }
    if bytes.get(0..4) != Some(&[0x7f, b'E', b'L', b'F']) {
        return Err("invalid ELF magic".to_owned());
    }
    if bytes.get(4) != Some(&2) || bytes.get(5) != Some(&1) {
        return Err("only ELF64 little-endian objects are supported".to_owned());
    }

    let mut symbols = BTreeMap::new();

    let e_shoff = usize::try_from(read_u64_le(bytes, 40)?)
        .map_err(|_| "ELF64 e_shoff overflows usize".to_owned())?;
    let e_shentsize = usize::from(read_u16_le(bytes, 58)?);
    let e_shnum = usize::from(read_u16_le(bytes, 60)?);

    if e_shoff != 0 && e_shentsize >= 64 && e_shnum > 0 {
        for idx in 0..e_shnum {
            let sh_base = e_shoff
                .checked_add(idx.saturating_mul(e_shentsize))
                .ok_or_else(|| "ELF64 section header offset overflow".to_owned())?;
            let sh_type = read_u32_le(bytes, sh_base + 4)?;
            if sh_type != 11 && sh_type != 2 {
                continue;
            }
            let sh_offset = usize::try_from(read_u64_le(bytes, sh_base + 24)?)
                .map_err(|_| "ELF64 sh_offset overflow".to_owned())?;
            let sh_size = usize::try_from(read_u64_le(bytes, sh_base + 32)?)
                .map_err(|_| "ELF64 sh_size overflow".to_owned())?;
            let sh_link = usize::try_from(read_u32_le(bytes, sh_base + 40)?)
                .map_err(|_| "ELF64 sh_link overflow".to_owned())?;
            let sh_entsize = usize::try_from(read_u64_le(bytes, sh_base + 56)?)
                .map_err(|_| "ELF64 sh_entsize overflow".to_owned())?;
            if sh_entsize < 24 || sh_link >= e_shnum {
                continue;
            }
            let str_sh_base = e_shoff + sh_link * e_shentsize;
            let str_off = usize::try_from(read_u64_le(bytes, str_sh_base + 24)?)
                .map_err(|_| "ELF64 strtab sh_offset overflow".to_owned())?;
            let str_size = usize::try_from(read_u64_le(bytes, str_sh_base + 32)?)
                .map_err(|_| "ELF64 strtab sh_size overflow".to_owned())?;
            let strtab = bytes
                .get(str_off..str_off.saturating_add(str_size))
                .ok_or_else(|| "ELF64 strtab section out of bounds".to_owned())?;

            let count = sh_size / sh_entsize;
            for sym_i in 0..count {
                let sym_off = sh_offset + sym_i * sh_entsize;
                let st_name = usize::try_from(read_u32_le(bytes, sym_off)?)
                    .map_err(|_| "st_name overflow".to_owned())?;
                let st_info = *bytes
                    .get(sym_off + 4)
                    .ok_or_else(|| "st_info out of bounds".to_owned())?;
                let st_size = read_u64_le(bytes, sym_off + 16)?;
                let st_type = st_info & 0x0f;
                if st_name != 0 && st_type == 2 && st_size > 0 {
                    let name = read_cstr(strtab, st_name)?;
                    symbols.entry(name).or_insert(st_size);
                }
            }
        }
    }

    if symbols.is_empty() {
        let e_phoff = usize::try_from(read_u64_le(bytes, 32)?)
            .map_err(|_| "ELF64 e_phoff overflow".to_owned())?;
        let e_phentsize = usize::from(read_u16_le(bytes, 54)?);
        let e_phnum = usize::from(read_u16_le(bytes, 56)?);

        let mut dyn_off: Option<usize> = None;
        let mut dyn_sz: usize = 0;
        let mut loads: Vec<(u64, u64, u64)> = Vec::new();

        for i in 0..e_phnum {
            let ph = e_phoff + i * e_phentsize;
            let p_type = read_u32_le(bytes, ph)?;
            let p_offset = read_u64_le(bytes, ph + 8)?;
            let p_vaddr = read_u64_le(bytes, ph + 16)?;
            let p_filesz = read_u64_le(bytes, ph + 32)?;
            if p_type == 1 {
                loads.push((p_vaddr, p_filesz, p_offset));
            } else if p_type == 2 {
                dyn_off = Some(
                    usize::try_from(p_offset).map_err(|_| "PT_DYNAMIC offset overflow".to_owned())?,
                );
                dyn_sz =
                    usize::try_from(p_filesz).map_err(|_| "PT_DYNAMIC size overflow".to_owned())?;
            }
        }

        let vaddr_to_off = |va: u64| -> Result<usize, String> {
            for &(seg_va, seg_sz, seg_off) in &loads {
                if va >= seg_va && va < seg_va.saturating_add(seg_sz) {
                    let delta = va - seg_va;
                    return usize::try_from(seg_off.saturating_add(delta))
                        .map_err(|_| "vaddr mapping overflow".to_owned());
                }
            }
            Err(format!("vaddr 0x{va:x} not mapped in PT_LOAD"))
        };

        if let Some(d_off) = dyn_off {
            let mut dt_hash: Option<u64> = None;
            let mut dt_strtab: Option<u64> = None;
            let mut dt_symtab: Option<u64> = None;
            let mut dt_strsz: Option<usize> = None;
            let mut dt_syment: usize = 24;

            let entries = dyn_sz / 16;
            for i in 0..entries {
                let tag = read_u64_le(bytes, d_off + i * 16)?;
                let val = read_u64_le(bytes, d_off + i * 16 + 8)?;
                match tag {
                    0 => break,
                    4 => dt_hash = Some(val),
                    5 => dt_strtab = Some(val),
                    6 => dt_symtab = Some(val),
                    10 => {
                        dt_strsz = Some(
                            usize::try_from(val).map_err(|_| "DT_STRSZ overflow".to_owned())?,
                        );
                    }
                    11 => {
                        dt_syment =
                            usize::try_from(val).map_err(|_| "DT_SYMENT overflow".to_owned())?;
                    }
                    _ => {}
                }
            }

            if let (Some(h_va), Some(str_va), Some(sym_va), Some(str_sz)) =
                (dt_hash, dt_strtab, dt_symtab, dt_strsz)
            {
                let h_off = vaddr_to_off(h_va)?;
                let nchain = usize::try_from(read_u32_le(bytes, h_off + 4)?)
                    .map_err(|_| "DT_HASH nchain overflow".to_owned())?;
                let str_off = vaddr_to_off(str_va)?;
                let sym_off_base = vaddr_to_off(sym_va)?;
                let strtab = bytes
                    .get(str_off..str_off.saturating_add(str_sz))
                    .ok_or_else(|| "DT_STRTAB out of bounds".to_owned())?;

                for sym_i in 0..nchain {
                    let sym_off = sym_off_base + sym_i * dt_syment;
                    let st_name = usize::try_from(read_u32_le(bytes, sym_off)?)
                        .map_err(|_| "st_name overflow".to_owned())?;
                    let st_info = *bytes
                        .get(sym_off + 4)
                        .ok_or_else(|| "st_info out of bounds".to_owned())?;
                    let st_size = read_u64_le(bytes, sym_off + 16)?;
                    let st_type = st_info & 0x0f;
                    if st_name != 0 && st_type == 2 && st_size > 0 {
                        let name = read_cstr(strtab, st_name)?;
                        symbols.entry(name).or_insert(st_size);
                    }
                }
            }
        }
    }

    Ok(symbols)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_pack_and_extract_dynsym_sizes() {
        let blobs = vec![
            SymbolBlob {
                name: "noble_alpha".to_owned(),
                bytes: vec![0x90, 0x90, 0xc3],
            },
            SymbolBlob {
                name: "noble_beta".to_owned(),
                bytes: vec![0x31, 0xc0, 0xc3, 0x90, 0x90],
            },
        ];
        let packed = build_elf64_shared_object(&blobs).expect("pack ELF64");
        assert_eq!(packed.text_len_bytes, 8);
        let syms = extract_elf64_dynsym_sizes(&packed.elf_bytes).expect("extract dynsym");
        assert_eq!(syms.get("noble_alpha"), Some(&3));
        assert_eq!(syms.get("noble_beta"), Some(&5));
    }

    #[test]
    fn reject_empty_or_duplicate_symbols() {
        assert!(build_elf64_shared_object(&[]).is_err());
        let dup = vec![
            SymbolBlob {
                name: "dup".to_owned(),
                bytes: vec![0xc3],
            },
            SymbolBlob {
                name: "dup".to_owned(),
                bytes: vec![0xc3],
            },
        ];
        assert!(build_elf64_shared_object(&dup).is_err());
    }

    #[test]
    fn checked_align_up_rejects_zero_non_pow2_and_overflow() {
        assert_eq!(checked_align_up(0, 8), Ok(0));
        assert_eq!(checked_align_up(1, 8), Ok(8));
        assert_eq!(checked_align_up(8, 8), Ok(8));
        assert!(checked_align_up(16, 0).is_err());
        assert!(checked_align_up(16, 3).is_err());
        assert!(checked_align_up(usize::MAX, 8).is_err());
    }
}
