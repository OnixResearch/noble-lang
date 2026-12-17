#![forbid(unsafe_code)]
//! Pure safe Rust hosted policy & Verus-backed ELF64 `PF_X` binding layer for `noble-verify-abi`.
//!
//! Zero `serde`, zero POSIX, zero `unsafe`, zero duplicated `.npkg` container parsers:
//! - Binary `.npkg` / `NFAT` parsing & BLAKE3 checks are delegated 100% to `noble-verify-core`.
//! - ELF64 header, `PT_LOAD` geometry, `O(log n)` segment containment, and SysV `.dynsym` hashing
//!   are delegated directly to Verus-verified `noble_pcc_elf_core::elf64_loader`.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc_elf_core::elf64_loader::{
    elf_sysv_hash, find_containing_pt_load, parse_elf64_header, read_u16_le, read_u32_le,
    read_u64_le, validate_dynamic_carrier_header_and_pt_loads, validate_pt_load_geometry,
    ElfCoreError, PtLoadEntry, ELF64_PHENTSIZE, ELF_MAGIC, ET_DYN, PF_R, PF_W, PF_X, PT_DYNAMIC,
    PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_verify_core::{
    ct_root_eq, decode_hex32_strict, NpkgCoreIsaProfile, NpkgFatSliceRecord, NpkgFlatSymbolEntry,
    NpkgStructuralView, NPKG_FLAG_ELF_DYN, NPKG_MAX_SYMBOLS,
};

use crate::AbiStatus;

const SCHEMA_PINNED_SPEC_MANIFEST_V1: &str = "noble-pinned-spec-manifest/v1";
const SCHEMA_PINNED_SPEC_MANIFEST_V2: &str = "noble-pinned-spec-manifest/v2";
const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1";
const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";

const MAX_JSON_DEPTH: usize = 64;
const MAX_NPKG_TEXT_BYTES: usize = 262_144;
const MAX_NPKG_EXEC_PADDING_BYTES: usize = 63;
const MAX_NPKG_DYNSYM_ENTRIES: u32 = 65_536;
const ELF64_SYM_SIZE: u64 = 24;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const SHN_LORESERVE: u16 = 0xff00;

const DT_NULL: i64 = 0;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_SONAME: i64 = 14;
const DT_FLAGS: i64 = 30;
const DF_TEXTREL: u64 = 0x4;

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

struct StrictJsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    dup_err: AbiStatus,
    invalid_err: AbiStatus,
}

impl<'a> StrictJsonParser<'a> {
    fn new(raw: &'a str, dup_err: AbiStatus, invalid_err: AbiStatus) -> Self {
        Self {
            bytes: raw.as_bytes(),
            pos: 0,
            dup_err,
            invalid_err,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Result<u8, AbiStatus> {
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(self.invalid_err);
        };
        self.pos = self.pos.saturating_add(1);
        Ok(b)
    }

    fn parse_root_object(mut self) -> Result<BTreeMap<String, JsonVal>, AbiStatus> {
        self.skip_ws();
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(self.invalid_err);
        }
        match val {
            JsonVal::Obj(map) => Ok(map),
            _ => Err(self.invalid_err),
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, AbiStatus> {
        if depth > MAX_JSON_DEPTH {
            return Err(self.invalid_err);
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_literal(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_literal(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_literal(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            _ => Err(self.invalid_err),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, AbiStatus> {
        let Some(end) = self.pos.checked_add(lit.len()) else {
            return Err(self.invalid_err);
        };
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(self.invalid_err);
        };
        if slice != lit {
            return Err(self.invalid_err);
        }
        self.pos = end;
        Ok(val)
    }

    fn parse_number(&mut self) -> Result<JsonVal, AbiStatus> {
        let start = self.pos;
        let is_neg = self.peek() == Some(b'-');
        if is_neg {
            self.pos = self.pos.saturating_add(1);
        }
        let digit_start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }
        if self.pos == digit_start {
            return Err(self.invalid_err);
        }
        // Reject leading zero like 01.
        if self.pos - digit_start > 1 && self.bytes[digit_start] == b'0' {
            return Err(self.invalid_err);
        }
        // Reject floats/exponents in integer fields cleanly by checking next byte.
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(self.invalid_err);
        }
        let raw = core::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.invalid_err)?;
        if is_neg {
            raw.parse::<i64>()
                .map(JsonVal::Int)
                .map_err(|_| self.invalid_err)
        } else {
            raw.parse::<u64>()
                .map(JsonVal::Uint)
                .map_err(|_| self.invalid_err)
        }
    }

    fn parse_string(&mut self) -> Result<String, AbiStatus> {
        if self.next_byte()? != b'"' {
            return Err(self.invalid_err);
        }
        let mut out = String::new();
        loop {
            let b = self.next_byte()?;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self.next_byte()?;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let mut code: u32 = 0;
                            for _ in 0..4 {
                                let hb = self.next_byte()?;
                                let nib = match hb {
                                    b'0'..=b'9' => (hb - b'0') as u32,
                                    b'a'..=b'f' => (hb - b'a' + 10) as u32,
                                    b'A'..=b'F' => (hb - b'A' + 10) as u32,
                                    _ => return Err(self.invalid_err),
                                };
                                code = (code << 4) | nib;
                            }
                            let Some(ch) = char::from_u32(code) else {
                                return Err(self.invalid_err);
                            };
                            out.push(ch);
                        }
                        _ => return Err(self.invalid_err),
                    }
                }
                c if c < 0x20 => return Err(self.invalid_err),
                c if c < 0x80 => out.push(char::from(c)),
                _ => {
                    // Valid UTF-8 multi-byte sequence from validated &str.
                    let mut end = self.pos;
                    while end < self.bytes.len() && (self.bytes[end] & 0xC0) == 0x80 {
                        end += 1;
                    }
                    let slice = &self.bytes[self.pos - 1..end];
                    let s = core::str::from_utf8(slice).map_err(|_| self.invalid_err)?;
                    out.push_str(s);
                    self.pos = end;
                }
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, AbiStatus> {
        if self.next_byte()? != b'[' {
            return Err(self.invalid_err);
        }
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos = self.pos.saturating_add(1);
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b']' => break,
                _ => return Err(self.invalid_err),
            }
        }
        Ok(JsonVal::Arr(items))
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, AbiStatus> {
        if self.next_byte()? != b'{' {
            return Err(self.invalid_err);
        }
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos = self.pos.saturating_add(1);
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next_byte()? != b':' {
                return Err(self.invalid_err);
            }
            let val = self.parse_value(depth)?;
            if map.insert(key, val).is_some() {
                return Err(self.dup_err);
            }
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b'}' => break,
                _ => return Err(self.invalid_err),
            }
        }
        Ok(JsonVal::Obj(map))
    }
}

fn decode_lower_hex32(val: Option<&JsonVal>, err: AbiStatus) -> Result<[u8; 32], AbiStatus> {
    let Some(JsonVal::Str(s)) = val else {
        return Err(err);
    };
    decode_hex32_strict(s).map_err(|_| err)
}

fn map_vaddr_in_pt_loads<'a>(
    elf_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    len: u64,
) -> Result<&'a [u8], AbiStatus> {
    let seg_idx = find_containing_pt_load(pt_loads, vaddr, len, PF_R, 0)
        .map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let seg = &pt_loads[seg_idx];
    let delta = vaddr.checked_sub(seg.p_vaddr).ok_or(AbiStatus::NpkgElfInvalid)?;
    let delta_end = delta.checked_add(len).ok_or(AbiStatus::NpkgElfInvalid)?;
    if delta_end > seg.p_filesz {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let file_start = seg
        .p_offset
        .checked_add(delta)
        .and_then(|v| usize::try_from(v).ok())
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let file_len = usize::try_from(len).map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let file_end = file_start
        .checked_add(file_len)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    elf_bytes
        .get(file_start..file_end)
        .ok_or(AbiStatus::NpkgElfInvalid)
}

fn read_cstr(dynstr: &[u8], off: u32) -> Result<&str, AbiStatus> {
    let start = off as usize;
    if start >= dynstr.len() {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let nul_rel = dynstr[start..]
        .iter()
        .position(|&b| b == 0)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    core::str::from_utf8(&dynstr[start..start + nul_rel]).map_err(|_| AbiStatus::NpkgElfInvalid)
}

fn lookup_sysv_hash(
    hash_tbl: &[u8],
    nbucket: u32,
    nchain: u32,
    dynsym: &[u8],
    dynstr: &[u8],
    name: &str,
) -> Option<u32> {
    let h = elf_sysv_hash(name.as_bytes());
    let bucket_idx = (h % nbucket) as usize;
    let mut cur = read_u32_le(hash_tbl, 8 + bucket_idx * 4)?;
    let mut steps: u32 = 0;
    while cur != 0 && steps < nchain {
        if cur >= nchain {
            return None;
        }
        let sym_off = (cur as usize).checked_mul(ELF64_SYM_SIZE as usize)?;
        let st_name = read_u32_le(dynsym, sym_off)?;
        if let Ok(sym_name) = read_cstr(dynstr, st_name) {
            if sym_name == name {
                return Some(cur);
            }
        }
        cur = read_u32_le(hash_tbl, 8 + (nbucket as usize + cur as usize) * 4)?;
        steps = steps.saturating_add(1);
    }
    None
}

struct ElfExportedSymbol {
    code_blake3: [u8; 32],
    size_bytes: u64,
    vaddr: u64,
}

/// Audits an ELF64 `ET_DYN` shared-library image using Verus-verified `noble_pcc_elf_core::elf64_loader`.
fn audit_elf64_et_dyn(
    so_bytes: &[u8],
) -> Result<(&[u8], u64, BTreeMap<String, ElfExportedSymbol>), AbiStatus> {
    let hdr = parse_elf64_header(so_bytes).map_err(|e| match e {
        ElfCoreError::TruncatedHeader
        | ElfCoreError::BadMagic
        | ElfCoreError::BadClass
        | ElfCoreError::BadEndian
        | ElfCoreError::BadVersion
        | ElfCoreError::BadMachine
        | ElfCoreError::BadEhsize
        | ElfCoreError::BadPhentsize
        | ElfCoreError::ExtendedPhnum
        | ElfCoreError::PhdrTableOutOfBounds
        | ElfCoreError::BadElfType => AbiStatus::NpkgElfHeader,
        _ => AbiStatus::NpkgElfInvalid,
    })?;
    if hdr.e_type != ET_DYN {
        return Err(AbiStatus::NpkgElfHeader);
    }

    let phoff = usize::try_from(hdr.e_phoff).map_err(|_| AbiStatus::NpkgElfHeader)?;
    let phent = ELF64_PHENTSIZE as usize;

    let mut pt_loads: Vec<PtLoadEntry> = Vec::new();
    let mut pt_dynamic: Option<(u64, u64, u64, u64)> = None;
    let mut gnu_stack_count: usize = 0;

    for idx in 0..(hdr.e_phnum as usize) {
        let base = phoff
            .checked_add(idx.checked_mul(phent).ok_or(AbiStatus::NpkgElfInvalid)?)
            .ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_type = read_u32_le(so_bytes, base).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_flags = read_u32_le(so_bytes, base + 4).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_offset = read_u64_le(so_bytes, base + 8).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_vaddr = read_u64_le(so_bytes, base + 16).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_paddr = read_u64_le(so_bytes, base + 24).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_filesz = read_u64_le(so_bytes, base + 32).ok_or(AbiStatus::NpkgElfInvalid)?;
        let p_memsz = read_u64_le(so_bytes, base + 40).ok_or(AbiStatus::NpkgElfInvalid)?;

        match p_type {
            PT_LOAD => {
                pt_loads.push(PtLoadEntry {
                    p_flags,
                    p_offset,
                    p_vaddr,
                    p_paddr,
                    p_filesz,
                    p_memsz,
                });
            }
            PT_DYNAMIC => {
                if pt_dynamic.is_some() {
                    return Err(AbiStatus::NpkgElfInvalid);
                }
                pt_dynamic = Some((p_offset, p_vaddr, p_filesz, p_memsz));
            }
            PT_GNU_STACK => {
                if (p_flags & PF_X) != 0 {
                    return Err(AbiStatus::NpkgElfInvalid);
                }
                gnu_stack_count = gnu_stack_count.saturating_add(1);
            }
            PT_INTERP | PT_TLS => return Err(AbiStatus::NpkgElfInvalid),
            _ => {}
        }
    }

    pt_loads.sort_by_key(|s| s.p_vaddr);
    validate_pt_load_geometry(&pt_loads, so_bytes.len() as u64)
        .map_err(|_| AbiStatus::NpkgElfInvalid)?;
    validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads)
        .map_err(|_| AbiStatus::NpkgElfInvalid)?;

    if gnu_stack_count != 1 {
        return Err(AbiStatus::NpkgElfInvalid);
    }

    let mut exec_seg: Option<&PtLoadEntry> = None;
    for seg in &pt_loads {
        if (seg.p_flags & PF_X) != 0 {
            if exec_seg.is_some() {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            exec_seg = Some(seg);
        }
    }
    let ex = exec_seg.ok_or(AbiStatus::NpkgElfInvalid)?;
    if (ex.p_flags & PF_W) != 0 || ex.p_memsz != ex.p_filesz || ex.p_filesz == 0 {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let ex_off = usize::try_from(ex.p_offset).map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let ex_len = usize::try_from(ex.p_filesz).map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let ex_end_off = ex_off
        .checked_add(ex_len)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let exec_slice = so_bytes
        .get(ex_off..ex_end_off)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let exec_end_vaddr = ex
        .p_vaddr
        .checked_add(ex.p_filesz)
        .ok_or(AbiStatus::NpkgElfInvalid)?;

    let (dyn_off, dyn_vaddr, dyn_filesz, dyn_memsz) =
        pt_dynamic.ok_or(AbiStatus::NpkgElfInvalid)?;
    if dyn_memsz != dyn_filesz || dyn_filesz < 16 || (dyn_filesz % 16) != 0 {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let dyn_start = usize::try_from(dyn_off).map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let dyn_len = usize::try_from(dyn_filesz).map_err(|_| AbiStatus::NpkgElfInvalid)?;
    let dyn_end = dyn_start
        .checked_add(dyn_len)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let raw_dyn = so_bytes
        .get(dyn_start..dyn_end)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let mapped_dyn = map_vaddr_in_pt_loads(so_bytes, &pt_loads, dyn_vaddr, dyn_filesz)?;
    if mapped_dyn != raw_dyn {
        return Err(AbiStatus::NpkgElfInvalid);
    }

    let mut dt_vals: BTreeMap<i64, u64> = BTreeMap::new();
    let mut saw_dt_null = false;
    let mut cur = 0usize;
    while cur + 16 <= raw_dyn.len() {
        let tag = read_u64_le(raw_dyn, cur).ok_or(AbiStatus::NpkgElfInvalid)? as i64;
        let d_val = read_u64_le(raw_dyn, cur + 8).ok_or(AbiStatus::NpkgElfInvalid)?;
        cur += 16;
        if tag == DT_NULL {
            saw_dt_null = true;
            break;
        }
        match tag {
            DT_HASH | DT_STRTAB | DT_SYMTAB | DT_STRSZ | DT_SYMENT | DT_SONAME => {
                if dt_vals.insert(tag, d_val).is_some() {
                    return Err(AbiStatus::NpkgElfInvalid);
                }
            }
            DT_FLAGS if (d_val & DF_TEXTREL) == 0 => {
                if dt_vals.insert(tag, d_val).is_some() {
                    return Err(AbiStatus::NpkgElfInvalid);
                }
            }
            _ => return Err(AbiStatus::NpkgElfInvalid),
        }
    }
    if !saw_dt_null || dt_vals.get(&DT_SYMENT).copied() != Some(ELF64_SYM_SIZE) {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let dt_hash = *dt_vals.get(&DT_HASH).ok_or(AbiStatus::NpkgElfInvalid)?;
    let dt_strtab = *dt_vals.get(&DT_STRTAB).ok_or(AbiStatus::NpkgElfInvalid)?;
    let dt_symtab = *dt_vals.get(&DT_SYMTAB).ok_or(AbiStatus::NpkgElfInvalid)?;
    let dt_strsz = *dt_vals.get(&DT_STRSZ).ok_or(AbiStatus::NpkgElfInvalid)?;
    if dt_strsz == 0 {
        return Err(AbiStatus::NpkgElfInvalid);
    }

    let dynstr = map_vaddr_in_pt_loads(so_bytes, &pt_loads, dt_strtab, dt_strsz)?;
    if dynstr.first().copied() != Some(0) {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let hash_hdr = map_vaddr_in_pt_loads(so_bytes, &pt_loads, dt_hash, 8)?;
    let nbucket = read_u32_le(hash_hdr, 0).ok_or(AbiStatus::NpkgElfInvalid)?;
    let nchain = read_u32_le(hash_hdr, 4).ok_or(AbiStatus::NpkgElfInvalid)?;
    if nbucket == 0 || !(2..=MAX_NPKG_DYNSYM_ENTRIES).contains(&nchain) {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    let hash_words = (nbucket as u64)
        .checked_add(nchain as u64)
        .and_then(|v| v.checked_add(2))
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let hash_bytes_len = hash_words.checked_mul(4).ok_or(AbiStatus::NpkgElfInvalid)?;
    let hash_tbl = map_vaddr_in_pt_loads(so_bytes, &pt_loads, dt_hash, hash_bytes_len)?;
    for i in 0..((nbucket as usize) + (nchain as usize)) {
        let val = read_u32_le(hash_tbl, 8 + i * 4).ok_or(AbiStatus::NpkgElfInvalid)?;
        if val >= nchain {
            return Err(AbiStatus::NpkgElfInvalid);
        }
    }

    let dynsym_len = (nchain as u64)
        .checked_mul(ELF64_SYM_SIZE)
        .ok_or(AbiStatus::NpkgElfInvalid)?;
    let dynsym = map_vaddr_in_pt_loads(so_bytes, &pt_loads, dt_symtab, dynsym_len)?;
    if dynsym[..24].iter().any(|&b| b != 0) {
        return Err(AbiStatus::NpkgElfInvalid);
    }

    let mut func_ranges: Vec<(usize, usize)> = Vec::new();
    let mut exported: BTreeMap<String, ElfExportedSymbol> = BTreeMap::new();

    for idx in 1..nchain {
        let base = (idx as usize) * (ELF64_SYM_SIZE as usize);
        let st_name = read_u32_le(dynsym, base).ok_or(AbiStatus::NpkgElfInvalid)?;
        let st_info = dynsym[base + 4];
        let st_shndx = read_u16_le(dynsym, base + 6).ok_or(AbiStatus::NpkgElfInvalid)?;
        let st_value = read_u64_le(dynsym, base + 8).ok_or(AbiStatus::NpkgElfInvalid)?;
        let st_size = read_u64_le(dynsym, base + 16).ok_or(AbiStatus::NpkgElfInvalid)?;
        let st_bind = st_info >> 4;
        let st_type = st_info & 0x0f;

        if st_type == STT_GNU_IFUNC {
            return Err(AbiStatus::NpkgElfInvalid);
        }
        let sym_name = read_cstr(dynstr, st_name)?;
        if st_shndx == 0 || st_shndx >= SHN_LORESERVE {
            return Err(AbiStatus::NpkgElfInvalid);
        }
        if st_type == STT_FUNC {
            if st_bind != STB_GLOBAL || sym_name.is_empty() {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            if st_size == 0 || st_size > MAX_NPKG_TEXT_BYTES as u64 {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            let sym_end = st_value
                .checked_add(st_size)
                .ok_or(AbiStatus::NpkgElfInvalid)?;
            if st_value < ex.p_vaddr || sym_end > exec_end_vaddr {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            if exported.contains_key(sym_name) {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            if lookup_sysv_hash(hash_tbl, nbucket, nchain, dynsym, dynstr, sym_name) != Some(idx) {
                return Err(AbiStatus::NpkgElfInvalid);
            }
            let rel_s = usize::try_from(st_value - ex.p_vaddr).map_err(|_| AbiStatus::NpkgElfInvalid)?;
            let rel_e = usize::try_from(sym_end - ex.p_vaddr).map_err(|_| AbiStatus::NpkgElfInvalid)?;
            let code_b3 = *blake3::hash(&exec_slice[rel_s..rel_e]).as_bytes();
            func_ranges.push((rel_s, rel_e));
            exported.insert(
                sym_name.to_string(),
                ElfExportedSymbol {
                    code_blake3: code_b3,
                    size_bytes: st_size,
                    vaddr: st_value,
                },
            );
        } else if st_value >= ex.p_vaddr && st_value < exec_end_vaddr {
            return Err(AbiStatus::NpkgElfInvalid);
        }
    }

    if func_ranges.is_empty() {
        return Err(AbiStatus::NpkgElfInvalid);
    }
    func_ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::new();
    for (s, e) in func_ranges {
        if let Some(last) = merged.last_mut() {
            if s <= last.1 {
                if e > last.1 {
                    last.1 = e;
                }
                continue;
            }
        }
        merged.push((s, e));
    }
    let mut cursor = 0usize;
    for (s, e) in merged {
        let gap = s - cursor;
        if gap > MAX_NPKG_EXEC_PADDING_BYTES
            || exec_slice[cursor..s].iter().any(|&b| b != 0xCC && b != 0x90)
        {
            return Err(AbiStatus::NpkgElfInvalid);
        }
        cursor = e;
    }
    let trailing = exec_slice.len() - cursor;
    if trailing > MAX_NPKG_EXEC_PADDING_BYTES
        || exec_slice[cursor..].iter().any(|&b| b != 0xCC && b != 0x90)
    {
        return Err(AbiStatus::NpkgElfInvalid);
    }

    Ok((exec_slice, ex.p_vaddr, exported))
}

fn validate_npkg_metadata_json(view: &NpkgStructuralView<'_>) -> Result<Option<u64>, AbiStatus> {
    let meta_str =
        core::str::from_utf8(view.metadata_slice()).map_err(|_| AbiStatus::NpkgInvalidMetadata)?;
    let meta_obj = StrictJsonParser::new(
        meta_str,
        AbiStatus::NpkgMetadataDuplicateKey,
        AbiStatus::NpkgInvalidMetadata,
    )
    .parse_root_object()?;

    for (field, expected) in [
        ("spec_id", view.spec_id()),
        ("contract_id", view.contract_id()),
        ("abi_id", view.abi_id()),
    ] {
        let val = meta_obj.get(field).ok_or(AbiStatus::NpkgInvalidMetadata)?;
        let parsed = decode_lower_hex32(Some(val), AbiStatus::NpkgMetadataIdMismatch)?;
        if !ct_root_eq(&parsed, expected) {
            return Err(AbiStatus::NpkgMetadataIdMismatch);
        }
    }

    let text_vaddr = match meta_obj.get("text_vaddr") {
        None | Some(JsonVal::Null) => None,
        Some(JsonVal::Uint(v)) => Some(*v),
        Some(JsonVal::Int(v)) if *v >= 0 => Some(*v as u64),
        _ => return Err(AbiStatus::NpkgInvalidMetadata),
    };
    Ok(text_vaddr)
}

fn verify_fat_slice_exec_binding(
    view: &NpkgStructuralView<'_>,
    selected_slice: &NpkgFatSliceRecord<'_>,
    selected_symbols: &[&NpkgFlatSymbolEntry],
) -> Result<(), AbiStatus> {
    if selected_symbols.is_empty() {
        return Err(AbiStatus::NpkgIsaSliceNotFound);
    }
    let slice_payload = selected_slice.payload_slice();
    if slice_payload.starts_with(&ELF_MAGIC) {
        let (_pf_x, _vaddr, elf_exported) = audit_elf64_et_dyn(slice_payload)?;
        let mut seen = BTreeSet::new();
        for sym in selected_symbols {
            let elf_sym = elf_exported
                .get(sym.name())
                .ok_or(AbiStatus::NpkgSymtabMismatch)?;
            let start = sym.exec_offset() as usize;
            let end = start
                .checked_add(sym.size_bytes() as usize)
                .ok_or(AbiStatus::NpkgExecTextMismatch)?;
            let code_slice = view
                .exec_text_slice()
                .get(start..end)
                .ok_or(AbiStatus::NpkgExecTextMismatch)?;
            let code_b3 = *blake3::hash(code_slice).as_bytes();
            if (sym.size_bytes() as u64) != elf_sym.size_bytes
                || !ct_root_eq(&code_b3, &elf_sym.code_blake3)
            {
                return Err(AbiStatus::NpkgExecTextMismatch);
            }
            seen.insert(sym.name());
        }
        if seen.len() != elf_exported.len() {
            return Err(AbiStatus::NpkgSymtabMismatch);
        }
    } else {
        let mut spans: Vec<(usize, usize)> = Vec::with_capacity(selected_symbols.len());
        for sym in selected_symbols {
            let start = sym.exec_offset() as usize;
            let end = start
                .checked_add(sym.size_bytes() as usize)
                .ok_or(AbiStatus::NpkgExecTextMismatch)?;
            spans.push((start, end));
        }
        spans.sort_unstable();
        let base_off = spans[0].0;
        let max_end = spans.iter().map(|&(_, e)| e).max().unwrap_or(base_off);
        let raw_exec = view
            .exec_text_slice()
            .get(base_off..max_end)
            .ok_or(AbiStatus::NpkgExecTextMismatch)?;
        if raw_exec != slice_payload {
            return Err(AbiStatus::NpkgExecTextMismatch);
        }
        let mut cursor = base_off;
        for (s, e) in spans {
            if s > cursor {
                return Err(AbiStatus::NpkgExecTextMismatch);
            }
            if e > cursor {
                cursor = e;
            }
        }
        if cursor != max_end {
            return Err(AbiStatus::NpkgExecTextMismatch);
        }
    }
    Ok(())
}

fn verify_single_isa_elf_binding(
    view: &NpkgStructuralView<'_>,
    metadata_text_vaddr: Option<u64>,
) -> Result<(), AbiStatus> {
    if (view.flags() & NPKG_FLAG_ELF_DYN) == 0 {
        return Err(AbiStatus::NpkgUnsupportedElfKind);
    }
    let (pf_x_bytes, pf_x_vaddr, elf_exported) = audit_elf64_et_dyn(view.payload_slice())?;
    if view.exec_text_slice() != pf_x_bytes {
        return Err(AbiStatus::NpkgExecTextMismatch);
    }
    if let Some(meta_va) = metadata_text_vaddr {
        if meta_va != pf_x_vaddr {
            return Err(AbiStatus::NpkgMetadataIdMismatch);
        }
    }
    if view.symbols().is_empty() || view.symbols().len() != elf_exported.len() {
        return Err(AbiStatus::NpkgSymtabMismatch);
    }
    for sym in view.symbols() {
        let elf_sym = elf_exported
            .get(sym.name())
            .ok_or(AbiStatus::NpkgSymtabMismatch)?;
        let expected_off = elf_sym
            .vaddr
            .checked_sub(pf_x_vaddr)
            .ok_or(AbiStatus::NpkgSymtabMismatch)?;
        if (sym.exec_offset() as u64) != expected_off
            || (sym.size_bytes() as u64) != elf_sym.size_bytes
        {
            return Err(AbiStatus::NpkgSymtabMismatch);
        }
        let start = sym.exec_offset() as usize;
        let end = start
            .checked_add(sym.size_bytes() as usize)
            .ok_or(AbiStatus::NpkgExecTextMismatch)?;
        let code_slice = view
            .exec_text_slice()
            .get(start..end)
            .ok_or(AbiStatus::NpkgExecTextMismatch)?;
        let code_b3 = *blake3::hash(code_slice).as_bytes();
        if !ct_root_eq(&code_b3, &elf_sym.code_blake3) {
            return Err(AbiStatus::NpkgExecTextMismatch);
        }
    }
    Ok(())
}

struct BundleEntry<'a> {
    symbol_name: &'a str,
    spec_id_str: &'a str,
    abi_id_str: &'a str,
    artifact_blake3_str: &'a str,
    stmt_blake3_str: &'a str,
    claim_id_str: &'a str,
    release_receipt_blake3_str: &'a str,
    lms_receipt_signature_hex: &'a str,
    independent_kernel_verified: bool,
}

fn compute_symbol_receipt_bundle_blake3(
    schema: &str,
    spec_id: &str,
    contract_id: &str,
    abi_id: &str,
    so_blake3: &str,
    entries: &[BundleEntry<'_>],
) -> [u8; 32] {
    let mut sorted: Vec<&BundleEntry<'_>> = entries.iter().collect();
    sorted.sort_by(|a, b| a.symbol_name.as_bytes().cmp(b.symbol_name.as_bytes()));

    let mut hasher = blake3::Hasher::new();
    hasher.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    for field in [schema, spec_id, contract_id, abi_id, so_blake3] {
        let fb = field.as_bytes();
        hasher.update(&(fb.len() as u64).to_le_bytes());
        hasher.update(fb);
        hasher.update(&[0u8]);
    }
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for item in sorted {
        let BundleEntry {
            symbol_name,
            spec_id_str,
            abi_id_str,
            artifact_blake3_str,
            stmt_blake3_str,
            claim_id_str,
            release_receipt_blake3_str,
            lms_receipt_signature_hex,
            independent_kernel_verified,
        } = *item;
        for field in [
            symbol_name,
            spec_id_str,
            abi_id_str,
            artifact_blake3_str,
            stmt_blake3_str,
            claim_id_str,
            release_receipt_blake3_str,
            lms_receipt_signature_hex,
        ] {
            let fb = field.as_bytes();
            hasher.update(&(fb.len() as u64).to_le_bytes());
            hasher.update(fb);
            hasher.update(&[0u8]);
        }
        hasher.update(&[if independent_kernel_verified { 1u8 } else { 0u8 }]);
    }
    *hasher.finalize().as_bytes()
}

fn verify_symbol_receipt_bundle_witness(
    view: &NpkgStructuralView<'_>,
    expected_so_b3: &[u8; 32],
    expected_bundle_b3: Option<&[u8; 32]>,
    selected_by_name: &BTreeMap<&str, &NpkgFlatSymbolEntry>,
    pinned_spec_ids: &BTreeMap<String, [u8; 32]>,
    pinned_stmt_ids: &BTreeMap<String, [u8; 32]>,
) -> Result<(), AbiStatus> {
    let witness_str =
        core::str::from_utf8(view.witness_slice()).map_err(|_| AbiStatus::NpkgWitnessInvalid)?;
    let bundle = StrictJsonParser::new(
        witness_str,
        AbiStatus::NpkgWitnessDuplicateKey,
        AbiStatus::NpkgWitnessInvalid,
    )
    .parse_root_object()?;

    const ALLOWED_BUNDLE_FIELDS: [&str; 9] = [
        "schema",
        "spec_id",
        "contract_id",
        "abi_id",
        "so_blake3",
        "bundle_blake3",
        "signature_kind",
        "lms_signature_hex",
        "symbols",
    ];
    for key in bundle.keys() {
        if !ALLOWED_BUNDLE_FIELDS.contains(&key.as_str()) {
            return Err(AbiStatus::NpkgWitnessInvalid);
        }
    }

    let schema_str = match bundle.get("schema") {
        Some(JsonVal::Str(s)) if s == SYMBOL_RECEIPT_BUNDLE_SCHEMA => s.as_str(),
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };
    if !matches!(bundle.get("signature_kind"), Some(JsonVal::Str(_)))
        || !matches!(bundle.get("lms_signature_hex"), Some(JsonVal::Str(_)))
    {
        return Err(AbiStatus::NpkgWitnessInvalid);
    }

    let b_spec = decode_lower_hex32(bundle.get("spec_id"), AbiStatus::NpkgWitnessInvalid)?;
    let b_contract = decode_lower_hex32(bundle.get("contract_id"), AbiStatus::NpkgWitnessInvalid)?;
    let b_abi = decode_lower_hex32(bundle.get("abi_id"), AbiStatus::NpkgWitnessInvalid)?;
    let b_so = decode_lower_hex32(bundle.get("so_blake3"), AbiStatus::NpkgWitnessInvalid)?;
    let declared_bundle_b3 =
        decode_lower_hex32(bundle.get("bundle_blake3"), AbiStatus::NpkgWitnessInvalid)?;

    if !ct_root_eq(&b_spec, view.spec_id())
        || !ct_root_eq(&b_contract, view.contract_id())
        || !ct_root_eq(&b_abi, view.abi_id())
        || !ct_root_eq(&b_so, expected_so_b3)
    {
        return Err(AbiStatus::NpkgWitnessInvalid);
    }

    let spec_str = match bundle.get("spec_id") {
        Some(JsonVal::Str(s)) => s.as_str(),
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };
    let contract_str = match bundle.get("contract_id") {
        Some(JsonVal::Str(s)) => s.as_str(),
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };
    let abi_str = match bundle.get("abi_id") {
        Some(JsonVal::Str(s)) => s.as_str(),
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };
    let so_str = match bundle.get("so_blake3") {
        Some(JsonVal::Str(s)) => s.as_str(),
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };

    let raw_symbols = match bundle.get("symbols") {
        Some(JsonVal::Arr(arr))
            if !arr.is_empty() && arr.len() <= (NPKG_MAX_SYMBOLS as usize) =>
        {
            arr
        }
        _ => return Err(AbiStatus::NpkgWitnessInvalid),
    };

    const ALLOWED_ENTRY_FIELDS: [&str; 12] = [
        "symbol_name",
        "spec_id",
        "abi_id",
        "artifact_blake3",
        "stmt_blake3",
        "claim_id",
        "independent_kernel_verified",
        "release_receipt_blake3",
        "release_receipt",
        "lms_receipt_signature_hex",
        "option_b_export_path",
        "option_b_export",
    ];

    let mut entries_by_name: BTreeMap<&str, ([u8; 32], [u8; 32], [u8; 32])> = BTreeMap::new();
    let mut parsed_entries: Vec<BundleEntry<'_>> = Vec::with_capacity(raw_symbols.len());

    for item in raw_symbols {
        let JsonVal::Obj(obj) = item else {
            return Err(AbiStatus::NpkgWitnessInvalid);
        };
        for key in obj.keys() {
            if !ALLOWED_ENTRY_FIELDS.contains(&key.as_str()) {
                return Err(AbiStatus::NpkgWitnessInvalid);
            }
        }
        let sym_name = match obj.get("symbol_name") {
            Some(JsonVal::Str(s)) if !s.trim().is_empty() && s == s.trim() => s.as_str(),
            _ => return Err(AbiStatus::NpkgWitnessInvalid),
        };
        if entries_by_name.contains_key(sym_name) {
            return Err(AbiStatus::NpkgWitnessInvalid);
        }
        let entry_spec = decode_lower_hex32(obj.get("spec_id"), AbiStatus::NpkgWitnessInvalid)?;
        let entry_abi = decode_lower_hex32(obj.get("abi_id"), AbiStatus::NpkgWitnessInvalid)?;
        let entry_art =
            decode_lower_hex32(obj.get("artifact_blake3"), AbiStatus::NpkgWitnessInvalid)?;
        let entry_stmt = decode_lower_hex32(obj.get("stmt_blake3"), AbiStatus::NpkgWitnessInvalid)?;
        let _ = decode_lower_hex32(obj.get("claim_id"), AbiStatus::NpkgWitnessInvalid)?;
        let _ = decode_lower_hex32(
            obj.get("release_receipt_blake3"),
            AbiStatus::NpkgWitnessInvalid,
        )?;
        let ikv = match obj.get("independent_kernel_verified") {
            Some(JsonVal::Bool(b)) => *b,
            _ => return Err(AbiStatus::NpkgWitnessInvalid),
        };
        let sig_hex = match obj.get("lms_receipt_signature_hex") {
            None | Some(JsonVal::Null) => "",
            Some(JsonVal::Str(s)) => s.as_str(),
            _ => return Err(AbiStatus::NpkgWitnessInvalid),
        };
        if !ct_root_eq(&entry_abi, view.abi_id()) || !ikv {
            return Err(AbiStatus::NpkgWitnessInvalid);
        }

        let str_field = |k: &str| match obj.get(k) {
            Some(JsonVal::Str(s)) => Ok(s.as_str()),
            _ => Err(AbiStatus::NpkgWitnessInvalid),
        };
        entries_by_name.insert(sym_name, (entry_spec, entry_art, entry_stmt));
        parsed_entries.push(BundleEntry {
            symbol_name: sym_name,
            spec_id_str: str_field("spec_id")?,
            abi_id_str: str_field("abi_id")?,
            artifact_blake3_str: str_field("artifact_blake3")?,
            stmt_blake3_str: str_field("stmt_blake3")?,
            claim_id_str: str_field("claim_id")?,
            release_receipt_blake3_str: str_field("release_receipt_blake3")?,
            lms_receipt_signature_hex: sig_hex,
            independent_kernel_verified: ikv,
        });
    }

    let recomputed_b3 = compute_symbol_receipt_bundle_blake3(
        schema_str,
        spec_str,
        contract_str,
        abi_str,
        so_str,
        &parsed_entries,
    );
    if !ct_root_eq(&recomputed_b3, &declared_bundle_b3) {
        return Err(AbiStatus::NpkgWitnessHashMismatch);
    }
    if let Some(exp_b3) = expected_bundle_b3 {
        if !ct_root_eq(&recomputed_b3, exp_b3) {
            return Err(AbiStatus::NpkgWitnessHashMismatch);
        }
    }

    if entries_by_name.len() != selected_by_name.len() {
        return Err(AbiStatus::NpkgWitnessInvalid);
    }
    for (&sym_name, sym) in selected_by_name {
        let Some(&(entry_spec, entry_art, entry_stmt)) = entries_by_name.get(sym_name) else {
            return Err(AbiStatus::NpkgWitnessInvalid);
        };
        let start = sym.exec_offset() as usize;
        let end = start
            .checked_add(sym.size_bytes() as usize)
            .ok_or(AbiStatus::NpkgPinMismatch)?;
        let code_slice = view
            .exec_text_slice()
            .get(start..end)
            .ok_or(AbiStatus::NpkgPinMismatch)?;
        let code_b3 = *blake3::hash(code_slice).as_bytes();
        if !ct_root_eq(&entry_art, &code_b3) {
            return Err(AbiStatus::NpkgPinMismatch);
        }
        let Some(pinned_spec) = pinned_spec_ids.get(sym_name) else {
            return Err(AbiStatus::NpkgPinMismatch);
        };
        if !ct_root_eq(&entry_spec, pinned_spec) {
            return Err(AbiStatus::NpkgPinMismatch);
        }
        if let Some(pinned_stmt) = pinned_stmt_ids.get(sym_name) {
            if !ct_root_eq(&entry_stmt, pinned_stmt) {
                return Err(AbiStatus::NpkgPinnedStmtMismatch);
            }
        }
    }

    Ok(())
}

/// Verifies `noble-pinned-spec-manifest/v2`, metadata JSON identity parity, witness bundle
/// digest, Verus-backed ELF64 `PF_X`/`.dynsym` binding, and exact per-symbol bijection/offset/hash pins.
pub fn verify_hosted_manifest_and_elf(
    view: &NpkgStructuralView<'_>,
    manifest_bytes: &[u8],
    target_isa: Option<NpkgCoreIsaProfile>,
    lookup_symbol: Option<&str>,
) -> Result<u32, AbiStatus> {
    let metadata_text_vaddr = validate_npkg_metadata_json(view)?;

    let manifest_str =
        core::str::from_utf8(manifest_bytes).map_err(|_| AbiStatus::NpkgPinnedSpecInvalid)?;
    let doc = StrictJsonParser::new(
        manifest_str,
        AbiStatus::NpkgManifestDuplicateKey,
        AbiStatus::NpkgPinnedSpecInvalid,
    )
    .parse_root_object()?;

    match doc.get("schema") {
        Some(JsonVal::Str(s)) if s == SCHEMA_PINNED_SPEC_MANIFEST_V1 => {
            return Err(AbiStatus::NpkgPinnedSpecV1Rejected);
        }
        Some(JsonVal::Str(s)) if s == SCHEMA_PINNED_SPEC_MANIFEST_V2 => {}
        _ => return Err(AbiStatus::NpkgPinnedSpecInvalid),
    }

    const ALLOWED_TOP: [&str; 6] = [
        "schema",
        "witness",
        "symbol_receipts_blake3",
        "abi_id",
        "contract_id",
        "symbols",
    ];
    for key in doc.keys() {
        if !ALLOWED_TOP.contains(&key.as_str()) {
            return Err(AbiStatus::NpkgPinnedSpecInvalid);
        }
    }

    if let Some(val) = doc.get("abi_id") {
        if !matches!(val, JsonVal::Null) {
            let expected_abi = decode_lower_hex32(Some(val), AbiStatus::NpkgPinnedSpecInvalid)?;
            if !ct_root_eq(&expected_abi, view.abi_id()) {
                return Err(AbiStatus::NpkgPinMismatch);
            }
        }
    }
    if let Some(val) = doc.get("contract_id") {
        if !matches!(val, JsonVal::Null) {
            let expected_contract =
                decode_lower_hex32(Some(val), AbiStatus::NpkgPinnedSpecInvalid)?;
            if !ct_root_eq(&expected_contract, view.contract_id()) {
                return Err(AbiStatus::NpkgPinMismatch);
            }
        }
    }

    let witness_mode = match doc.get("witness") {
        None | Some(JsonVal::Null) => None,
        Some(JsonVal::Str(s)) if s == "none" => Some("none"),
        Some(JsonVal::Str(s)) if s == "symbol_receipts" => Some("symbol_receipts"),
        _ => return Err(AbiStatus::NpkgPinnedSpecInvalid),
    };
    let requires_spec_id = witness_mode != Some("none");
    let mut expected_bundle_b3: Option<[u8; 32]> = None;

    match witness_mode {
        Some("symbol_receipts") => {
            let b3 = decode_lower_hex32(
                doc.get("symbol_receipts_blake3"),
                AbiStatus::NpkgPinnedSpecInvalid,
            )?;
            if view.witness_slice().is_empty() {
                return Err(AbiStatus::NpkgWitnessMissing);
            }
            expected_bundle_b3 = Some(b3);
        }
        None => {
            if matches!(doc.get("symbol_receipts_blake3"), Some(v) if !matches!(v, JsonVal::Null)) {
                return Err(AbiStatus::NpkgPinnedSpecInvalid);
            }
            if view.witness_slice().is_empty() {
                return Err(AbiStatus::NpkgWitnessMissing);
            }
        }
        Some("none") => {
            if matches!(doc.get("symbol_receipts_blake3"), Some(v) if !matches!(v, JsonVal::Null)) {
                return Err(AbiStatus::NpkgPinnedSpecInvalid);
            }
            if !view.witness_slice().is_empty() {
                return Err(AbiStatus::NpkgUnexpectedWitness);
            }
        }
        _ => return Err(AbiStatus::NpkgPinnedSpecInvalid),
    }

    let symbols_obj = match doc.get("symbols") {
        Some(JsonVal::Obj(m)) if !m.is_empty() => m,
        _ => return Err(AbiStatus::NpkgPinnedSpecMissing),
    };

    let mut expected_so_b3 = *view.artifact_blake3();
    let selected_isa_wire_id: u32;
    let selected_symbols: Vec<&NpkgFlatSymbolEntry> = view
        .symbols()
        .iter()
        .filter(|s| match target_isa {
            None => true,
            Some(profile) => s.isa() == profile.as_str(),
        })
        .collect();

    if view.is_fat_multi_isa() {
        let Some(profile) = target_isa else {
            return Err(AbiStatus::NpkgTargetIsaRequired);
        };
        let Some(selected_slice) = view
            .fat_slices()
            .iter()
            .find(|sl| sl.isa_profile() == profile)
        else {
            return Err(AbiStatus::NpkgIsaSliceNotFound);
        };
        verify_fat_slice_exec_binding(view, selected_slice, &selected_symbols)?;
        expected_so_b3 = *selected_slice.artifact_blake3();
        selected_isa_wire_id = profile.wire_id();
    } else {
        if let Some(profile) = target_isa {
            if selected_symbols.is_empty() {
                return Err(AbiStatus::NpkgIsaSliceNotFound);
            }
            selected_isa_wire_id = profile.wire_id();
        } else {
            selected_isa_wire_id = 0;
        }
        verify_single_isa_elf_binding(view, metadata_text_vaddr)?;
    }

    let mut selected_by_name: BTreeMap<&str, &NpkgFlatSymbolEntry> = BTreeMap::new();
    for &sym in &selected_symbols {
        if selected_by_name.insert(sym.name(), sym).is_some() {
            return Err(AbiStatus::NpkgDuplicateSymbol);
        }
    }

    if selected_by_name.len() != symbols_obj.len() {
        return Err(AbiStatus::NpkgPinnedSpecMissing);
    }

    let mut pinned_spec_ids: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut pinned_stmt_ids: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    for (sym_name, pin_val) in symbols_obj {
        let Some(&sym) = selected_by_name.get(sym_name.as_str()) else {
            return Err(AbiStatus::NpkgPinnedSpecMissing);
        };
        let JsonVal::Obj(pin_obj) = pin_val else {
            return Err(AbiStatus::NpkgPinnedSpecInvalid);
        };
        for key in pin_obj.keys() {
            if !matches!(
                key.as_str(),
                "spec_id" | "stmt_blake3" | "artifact_blake3" | "exec_offset"
            ) {
                return Err(AbiStatus::NpkgPinnedSpecInvalid);
            }
        }
        let expected_art = decode_lower_hex32(
            pin_obj.get("artifact_blake3"),
            AbiStatus::NpkgPinnedSpecInvalid,
        )?;
        let expected_off = match pin_obj.get("exec_offset") {
            Some(JsonVal::Uint(v)) => {
                u32::try_from(*v).map_err(|_| AbiStatus::NpkgPinnedSpecInvalid)?
            }
            Some(JsonVal::Int(v)) if *v >= 0 => {
                u32::try_from(*v).map_err(|_| AbiStatus::NpkgPinnedSpecInvalid)?
            }
            _ => return Err(AbiStatus::NpkgPinnedSpecInvalid),
        };
        if sym.exec_offset() != expected_off {
            return Err(AbiStatus::NpkgPinOffsetMismatch);
        }
        let start = sym.exec_offset() as usize;
        let end = start
            .checked_add(sym.size_bytes() as usize)
            .ok_or(AbiStatus::NpkgPinMismatch)?;
        let code_slice = view
            .exec_text_slice()
            .get(start..end)
            .ok_or(AbiStatus::NpkgPinMismatch)?;
        let actual_art = *blake3::hash(code_slice).as_bytes();
        if !ct_root_eq(&actual_art, &expected_art) {
            return Err(AbiStatus::NpkgPinMismatch);
        }

        if let Some(spec_val) = pin_obj.get("spec_id") {
            if !matches!(spec_val, JsonVal::Null) {
                let expected_spec =
                    decode_lower_hex32(Some(spec_val), AbiStatus::NpkgPinnedSpecInvalid)?;
                if !ct_root_eq(&expected_spec, view.spec_id()) {
                    return Err(AbiStatus::NpkgPinMismatch);
                }
                pinned_spec_ids.insert(sym_name.clone(), expected_spec);
            } else if requires_spec_id {
                return Err(AbiStatus::NpkgPinnedSpecInvalid);
            }
        } else if requires_spec_id {
            return Err(AbiStatus::NpkgPinnedSpecInvalid);
        }
        if let Some(stmt_val) = pin_obj.get("stmt_blake3") {
            if !matches!(stmt_val, JsonVal::Null) {
                if !requires_spec_id {
                    return Err(AbiStatus::NpkgPinnedSpecInvalid);
                }
                let expected_stmt =
                    decode_lower_hex32(Some(stmt_val), AbiStatus::NpkgPinnedSpecInvalid)?;
                pinned_stmt_ids.insert(sym_name.clone(), expected_stmt);
            }
        }
    }

    if witness_mode != Some("none") {
        verify_symbol_receipt_bundle_witness(
            view,
            &expected_so_b3,
            expected_bundle_b3.as_ref(),
            &selected_by_name,
            &pinned_spec_ids,
            &pinned_stmt_ids,
        )?;
    }

    if let Some(sym_name) = lookup_symbol {
        if !selected_by_name.contains_key(sym_name) {
            return Err(AbiStatus::NpkgUnpinnedSymbol);
        }
    }

    Ok(selected_isa_wire_id)
}
