#![forbid(unsafe_code)]
//! Trusted zero-`unsafe` `.npkg` container integrity, ELF64 `PF_X` / `.dynsym` equivalence,
//! SP 800-208 LMS approval, and live triple-kernel Option B replay verifier.
//!
//! Enforces strict single-read bounded buffering (`<= 256 MiB`), exhaustive zero-wildcard
//! header/alignment/zero-padding/BLAKE3 checks, cryptographic byte-for-byte equivalence
//! between `.npkg` `exec_text` and ELF64 `LoaderImage` `PF_X`, exact 1-to-1 bijection
//! between the `.npkg` flat symtab and ELF64 `.dynsym` exported `STT_FUNC`s, and delegates
//! proof admission directly into `verify_package_so_base` + `verify_package_so_with_live_replay`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;
use noble_pcc::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc_core::elf64_loader::{
    parse_elf64_header, read_u32_le, read_u64_le, ET_DYN, PF_W, PF_X,
};
use serde::Serialize;

use crate::live_replay_so::PackageSoLiveReplayConfig;
use crate::multisym_so::{verify_package_so_with_live_replay, VerifiedSymbolReceiptsSummary};
use crate::package_so::{verify_package_so_base, BOUNDARY_PACKAGE_SCHEMA};
use crate::{decode_strict_hex_32, parse_lms_pubkey_hex, parse_strict_json, werr, WitnessCheckError};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00";
pub const NPKG_VERSION: u32 = 1;
pub const NPKG_HEADER_SIZE: usize = 512;
pub const NPKG_HEADER_HASH_COVERED: usize = 480;
pub const NPKG_PAGE_SIZE: u64 = 4096;
pub const NPKG_SECTION_ALIGN: u64 = 8;
pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128;
pub const NPKG_SYM_NAME_MAX: usize = 64;
pub const NPKG_SYM_ISA_MAX: usize = 48;
pub const NPKG_MAX_SYMBOLS: u32 = 4096;
pub const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
pub const NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;

pub const FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const FLAG_ELF_EXEC: u32 = 1 << 3;
pub const FLAG_ELF_DYN: u32 = 1 << 4;
pub const KNOWN_FLAGS_MASK: u32 =
    FLAG_HAS_EXEC_TEXT | FLAG_HAS_WITNESS | FLAG_HAS_APPROVAL | FLAG_ELF_EXEC | FLAG_ELF_DYN;

pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1";
pub const NPKG_STATIC_UNREPLAYED_STATUS: &str = "verified_static_unreplayed";
pub const NPKG_LIVE_REPLAYED_STATUS: &str = "verified_live_replayed";

const MAX_PUBKEY_JSON_BYTES: u64 = 64 * 1024;

/// Replay policy for `.npkg` verification (closed enum — zero raw `bool` parameters).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgReplayPolicy<'a> {
    StaticUnreplayed,
    RequireLiveReplay(&'a PackageSoLiveReplayConfig),
}

/// Request inputs for [`verify_npkg_bytes`].
#[derive(Clone, Debug)]
pub struct NpkgVerifyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub pubkey: &'a LmsPublicKey,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}

/// Sealed verified `.npkg` flat symbol table entry bound 1-to-1 to ELF64 `.dynsym`
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbol {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
    vaddr: u64,
    slice_blake3: String,
}

impl VerifiedNpkgSymbol {
    pub fn name(&self) -> &str { &self.name }
    pub const fn offset(&self) -> u32 { self.offset }
    pub const fn size(&self) -> u32 { self.size }
    pub const fn stack_bound(&self) -> u32 { self.stack_bound }
    pub fn isa(&self) -> &str { &self.isa }
    pub const fn vaddr(&self) -> u64 { self.vaddr }
    pub fn slice_blake3(&self) -> &str { &self.slice_blake3 }
}

/// Sealed `.npkg` verification verdict minted SOLELY by [`verify_npkg_bytes`]
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgWitness {
    schema: &'static str,
    status: &'static str,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    so_blake3: String,
    exec_text_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exported_symbol_count: usize,
    verified_symbol_count: usize,
    symbols: Vec<VerifiedNpkgSymbol>,
    symbol_receipts: Option<VerifiedSymbolReceiptsSummary>,
}

impl VerifiedNpkgWitness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn unverified_text_bytes(&self) -> u64 { self.unverified_text_bytes }
    pub const fn wx_clean(&self) -> bool { self.wx_clean }
    pub fn npkg_blake3(&self) -> &str { &self.npkg_blake3 }
    pub fn header_blake3(&self) -> &str { &self.header_blake3 }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn so_blake3(&self) -> &str { &self.so_blake3 }
    pub fn exec_text_blake3(&self) -> &str { &self.exec_text_blake3 }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    pub const fn verified_symbol_count(&self) -> usize { self.verified_symbol_count }
    pub fn symbols(&self) -> &[VerifiedNpkgSymbol] { &self.symbols }
    pub fn symbol_receipts(&self) -> Option<&VerifiedSymbolReceiptsSummary> {
        self.symbol_receipts.as_ref()
    }
}

struct ParsedNpkgHeader {
    magic: [u8; 8],
    version: u32,
    flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    symtab_off: u64,
    symtab_count: u32,
    symtab_entry_size: u32,
    metadata_off: u64,
    metadata_len: u64,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    witness_off: u64,
    witness_len: u64,
    approval_off: u64,
    approval_len: u64,
    total_file_len: u64,
    reserved_zero: u64,
    symtab_blake3: [u8; 32],
    metadata_blake3: [u8; 32],
    payload_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32],
    approval_blake3: [u8; 32],
    padding_zero: [u8; 32],
    header_blake3: [u8; 32],
}

struct ParsedFlatSymbol {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
}

struct VerifiedNpkgContainer<'a> {
    flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: [u8; 32],
    header_blake3: [u8; 32],
    metadata_text_vaddr: Option<u64>,
    symbols: Vec<ParsedFlatSymbol>,
    exec_text: &'a [u8],
    payload: &'a [u8],
    witness: &'a [u8],
    approval: &'a [u8],
}

fn read_arr_8(bytes: &[u8], off: usize) -> Result<[u8; 8], WitnessCheckError> {
    let end = off.checked_add(8).ok_or_else(|| werr("E_NPKG_TOO_SHORT", "header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| werr("E_NPKG_TOO_SHORT", format!("input {} B < {NPKG_HEADER_SIZE} B", bytes.len())))?;
    let mut out = [0u8; 8];
    out.copy_from_slice(slice);
    Ok(out)
}

fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], WitnessCheckError> {
    let end = off.checked_add(32).ok_or_else(|| werr("E_NPKG_TOO_SHORT", "header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| werr("E_NPKG_TOO_SHORT", format!("input {} B < {NPKG_HEADER_SIZE} B", bytes.len())))?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Ok(out)
}

fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, WitnessCheckError> {
    read_u32_le(bytes, off)
        .ok_or_else(|| werr("E_NPKG_TOO_SHORT", format!("input {} B < {NPKG_HEADER_SIZE} B", bytes.len())))
}

fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, WitnessCheckError> {
    read_u64_le(bytes, off)
        .ok_or_else(|| werr("E_NPKG_TOO_SHORT", format!("input {} B < {NPKG_HEADER_SIZE} B", bytes.len())))
}

fn decode_header(bytes: &[u8]) -> Result<ParsedNpkgHeader, WitnessCheckError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(werr(
            "E_NPKG_TOO_SHORT",
            format!("input {} B < {NPKG_HEADER_SIZE}-byte .npkg header", bytes.len()),
        ));
    }
    Ok(ParsedNpkgHeader {
        magic: read_arr_8(bytes, 0)?,
        version: hdr_u32(bytes, 8)?,
        flags: hdr_u32(bytes, 12)?,
        spec_id: read_arr_32(bytes, 16)?,
        contract_id: read_arr_32(bytes, 48)?,
        abi_id: read_arr_32(bytes, 80)?,
        artifact_blake3: read_arr_32(bytes, 112)?,
        symtab_off: hdr_u64(bytes, 144)?,
        symtab_count: hdr_u32(bytes, 152)?,
        symtab_entry_size: hdr_u32(bytes, 156)?,
        metadata_off: hdr_u64(bytes, 160)?,
        metadata_len: hdr_u64(bytes, 168)?,
        payload_off: hdr_u64(bytes, 176)?,
        payload_len: hdr_u64(bytes, 184)?,
        exec_text_off: hdr_u64(bytes, 192)?,
        exec_text_len: hdr_u64(bytes, 200)?,
        witness_off: hdr_u64(bytes, 208)?,
        witness_len: hdr_u64(bytes, 216)?,
        approval_off: hdr_u64(bytes, 224)?,
        approval_len: hdr_u64(bytes, 232)?,
        total_file_len: hdr_u64(bytes, 240)?,
        reserved_zero: hdr_u64(bytes, 248)?,
        symtab_blake3: read_arr_32(bytes, 256)?,
        metadata_blake3: read_arr_32(bytes, 288)?,
        payload_blake3: read_arr_32(bytes, 320)?,
        exec_text_blake3: read_arr_32(bytes, 352)?,
        witness_blake3: read_arr_32(bytes, 384)?,
        approval_blake3: read_arr_32(bytes, 416)?,
        padding_zero: read_arr_32(bytes, 448)?,
        header_blake3: read_arr_32(bytes, 480)?,
    })
}

fn checked_section_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], WitnessCheckError> {
    if len == 0 {
        if off != 0 {
            return Err(werr(
                "E_NPKG_SECTION_OOB",
                format!("empty section `{name}` must have offset 0, got 0x{off:x}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off)
        .map_err(|_| werr("E_NPKG_SECTION_OOB", format!("section `{name}` offset overflow")))?;
    let sz = usize::try_from(len)
        .map_err(|_| werr("E_NPKG_SECTION_OOB", format!("section `{name}` length overflow")))?;
    let end = start
        .checked_add(sz)
        .ok_or_else(|| werr("E_NPKG_SECTION_OOB", format!("section `{name}` end overflow")))?;
    bytes
        .get(start..end)
        .ok_or_else(|| werr("E_NPKG_SECTION_OOB", format!("section `{name}` [{start}..{end}) exceeds file bounds")))
}

fn decode_nul_padded_utf8(
    slice: &[u8],
    index: usize,
    field: &'static str,
) -> Result<String, WitnessCheckError> {
    let first_nul = slice.iter().position(|&b| b == 0).ok_or_else(|| {
        werr("E_NPKG_BAD_SYMBOL", format!("symtab[{index}].{field} missing NUL terminator"))
    })?;
    if first_nul == 0 {
        return Err(werr("E_NPKG_BAD_SYMBOL", format!("symtab[{index}].{field} is empty")));
    }
    if slice[first_nul..].iter().any(|&b| b != 0) {
        return Err(werr(
            "E_NPKG_BAD_SYMBOL",
            format!("symtab[{index}].{field} contains non-zero byte after NUL terminator"),
        ));
    }
    std::str::from_utf8(&slice[..first_nul])
        .map(ToOwned::to_owned)
        .map_err(|e| werr("E_NPKG_BAD_SYMBOL", format!("symtab[{index}].{field} invalid UTF-8: {e}")))
}

fn decode_flat_symtab(
    symtab_slice: &[u8],
    symtab_count: u32,
    exec_text_len: u64,
) -> Result<Vec<ParsedFlatSymbol>, WitnessCheckError> {
    let count_usize = usize::try_from(symtab_count)
        .map_err(|_| werr("E_NPKG_TOO_MANY_SYMBOLS", format!("symtab_count {symtab_count} overflow")))?;
    let expected_bytes = count_usize
        .checked_mul(NPKG_SYMTAB_ENTRY_SIZE)
        .ok_or_else(|| werr("E_NPKG_TOO_MANY_SYMBOLS", "symtab byte length overflow"))?;
    if symtab_slice.len() != expected_bytes {
        return Err(werr(
            "E_NPKG_SECTION_OOB",
            format!("symtab len {} != expected {expected_bytes}", symtab_slice.len()),
        ));
    }
    let mut out = Vec::with_capacity(count_usize);
    let mut seen = BTreeSet::new();
    for idx in 0..count_usize {
        let base = idx
            .checked_mul(NPKG_SYMTAB_ENTRY_SIZE)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", "symtab index overflow"))?;
        let end = base
            .checked_add(NPKG_SYMTAB_ENTRY_SIZE)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", "symtab end overflow"))?;
        let entry = &symtab_slice[base..end];
        let name = decode_nul_padded_utf8(&entry[0..NPKG_SYM_NAME_MAX], idx, "name")?;
        if !seen.insert(name.clone()) {
            return Err(werr("E_NPKG_DUPLICATE_SYMBOL", format!("duplicate symtab symbol `{name}`")));
        }
        let offset = read_u32_le(entry, 64)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", format!("symtab[{idx}] offset truncated")))?;
        let size = read_u32_le(entry, 68)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", format!("symtab[{idx}] size truncated")))?;
        let stack_bound = read_u32_le(entry, 72)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", format!("symtab[{idx}] stack_bound truncated")))?;
        let reserved = read_u32_le(entry, 76)
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", format!("symtab[{idx}] reserved truncated")))?;
        if reserved != 0 {
            return Err(werr(
                "E_NPKG_BAD_SYMBOL",
                format!("symtab[{idx}] (`{name}`) reserved field non-zero (0x{reserved:08x})"),
            ));
        }
        if size == 0 {
            return Err(werr(
                "E_NPKG_BAD_SYMBOL",
                format!("symtab[{idx}] (`{name}`) size must be > 0"),
            ));
        }
        let span_end = u64::from(offset).checked_add(u64::from(size)).ok_or_else(|| {
            werr("E_NPKG_BAD_SYMBOL", format!("symtab[{idx}] (`{name}`) offset+size overflow"))
        })?;
        if span_end > exec_text_len {
            return Err(werr(
                "E_NPKG_BAD_SYMBOL",
                format!("symtab[{idx}] (`{name}`) span [{offset}..{span_end}) exceeds exec_text_len ({exec_text_len})"),
            ));
        }
        let isa = decode_nul_padded_utf8(&entry[80..80 + NPKG_SYM_ISA_MAX], idx, "isa")?;
        out.push(ParsedFlatSymbol { name, offset, size, stack_bound, isa });
    }
    Ok(out)
}

fn check_section_hash(
    slice: &[u8],
    expected: &[u8; 32],
    name: &'static str,
) -> Result<(), WitnessCheckError> {
    if *blake3::hash(slice).as_bytes() != *expected {
        return Err(werr("E_NPKG_SECTION_HASH_MISMATCH", format!("BLAKE3 mismatch in `{name}` section")));
    }
    Ok(())
}

fn verify_zero_padding_span(bytes: &[u8], start: usize, end: usize) -> Result<(), WitnessCheckError> {
    for (rel, &b) in bytes[start..end].iter().enumerate() {
        if b != 0 {
            let offset = start.saturating_add(rel);
            return Err(werr(
                "E_NPKG_NONZERO_PADDING",
                format!("non-zero padding byte 0x{b:02x} at offset {offset}"),
            ));
        }
    }
    Ok(())
}

fn verify_npkg_container(bytes: &[u8]) -> Result<VerifiedNpkgContainer<'_>, WitnessCheckError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(werr(
            "E_NPKG_TOO_SHORT",
            format!("input {} B < {NPKG_HEADER_SIZE}-byte .npkg header", bytes.len()),
        ));
    }
    let bytes_len_u64 = u64::try_from(bytes.len())
        .map_err(|_| werr("E_NPKG_TOO_LARGE", "file length exceeds u64"))?;
    if bytes_len_u64 > NPKG_MAX_FILE_BYTES {
        return Err(werr(
            "E_NPKG_TOO_LARGE",
            format!("input {bytes_len_u64} B > max {NPKG_MAX_FILE_BYTES} B"),
        ));
    }

    let ParsedNpkgHeader {
        magic,
        version,
        flags,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        symtab_off,
        symtab_count,
        symtab_entry_size,
        metadata_off,
        metadata_len,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        witness_off,
        witness_len,
        approval_off,
        approval_len,
        total_file_len,
        reserved_zero,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        padding_zero,
        header_blake3,
    } = decode_header(bytes)?;

    if magic != NPKG_MAGIC {
        return Err(werr("E_NPKG_BAD_MAGIC", "invalid .npkg magic (expected NPKG\\x01\\x00\\x00\\x00)"));
    }
    if version != NPKG_VERSION {
        return Err(werr("E_NPKG_BAD_VERSION", format!("unsupported .npkg version {version} (expected {NPKG_VERSION})")));
    }
    if (flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(werr("E_NPKG_UNKNOWN_FLAGS", format!("unknown .npkg flags 0x{flags:08x}")));
    }
    let has_elf_exec = (flags & FLAG_ELF_EXEC) != 0;
    let has_elf_dyn = (flags & FLAG_ELF_DYN) != 0;
    if has_elf_exec == has_elf_dyn {
        return Err(werr("E_NPKG_FLAG_MISMATCH", "exactly one of FLAG_ELF_EXEC or FLAG_ELF_DYN must be set"));
    }
    if reserved_zero != 0 || padding_zero != [0u8; 32] {
        return Err(werr("E_NPKG_NONZERO_RESERVED", "header reserved/padding bytes must be zero"));
    }
    if total_file_len != bytes_len_u64 {
        return Err(werr(
            "E_NPKG_LENGTH_MISMATCH",
            format!("header total_file_len ({total_file_len}) != actual file length ({bytes_len_u64})"),
        ));
    }
    let computed_header_b3 = *blake3::hash(&bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    if header_blake3 != computed_header_b3 {
        return Err(werr("E_NPKG_HEADER_HASH_MISMATCH", "header BLAKE3 mismatch over bytes[0..480]"));
    }

    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE) {
        return Err(werr(
            "E_NPKG_BAD_SYMTAB_ENTRY_SIZE",
            format!("symtab_entry_size ({symtab_entry_size}) != {NPKG_SYMTAB_ENTRY_SIZE}"),
        ));
    }
    if symtab_count > NPKG_MAX_SYMBOLS {
        return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("symtab_count ({symtab_count}) > {NPKG_MAX_SYMBOLS}")));
    }
    let symtab_len = u64::from(symtab_count)
        .checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| werr("E_NPKG_SECTION_OOB", "symtab length overflow"))?;
    let header_sz_u64 = u64::try_from(NPKG_HEADER_SIZE)
        .map_err(|_| werr("E_NPKG_SECTION_OOB", "header size overflow"))?;
    if symtab_len > 0 && symtab_off != header_sz_u64 {
        return Err(werr(
            "E_NPKG_UNALIGNED_SECTION",
            format!("non-empty symtab must start at offset {header_sz_u64}, got {symtab_off}"),
        ));
    }

    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(werr("E_NPKG_SECTION_OOB", format!("metadata_len ({metadata_len}) out of allowed range")));
    }
    if !metadata_off.is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("metadata_off 0x{metadata_off:x} not 8-byte aligned")));
    }

    if ((flags & FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0) {
        return Err(werr("E_NPKG_FLAG_MISMATCH", "FLAG_HAS_EXEC_TEXT disagrees with exec_text_len"));
    }
    if exec_text_len > 0 && !exec_text_off.is_multiple_of(NPKG_PAGE_SIZE) {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("exec_text_off 0x{exec_text_off:x} not 4096-byte aligned")));
    }

    if payload_len == 0 {
        return Err(werr("E_NPKG_SECTION_OOB", "payload_len must be > 0"));
    }
    if !payload_off.is_multiple_of(NPKG_PAGE_SIZE) {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("payload_off 0x{payload_off:x} not 4096-byte aligned")));
    }

    if ((flags & FLAG_HAS_WITNESS) != 0) != (witness_len > 0) {
        return Err(werr("E_NPKG_FLAG_MISMATCH", "FLAG_HAS_WITNESS disagrees with witness_len"));
    }
    if witness_len > 0 && !witness_off.is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("witness_off 0x{witness_off:x} not 8-byte aligned")));
    }

    if ((flags & FLAG_HAS_APPROVAL) != 0) != (approval_len > 0) {
        return Err(werr("E_NPKG_FLAG_MISMATCH", "FLAG_HAS_APPROVAL disagrees with approval_len"));
    }
    if approval_len > 0 && !approval_off.is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("approval_off 0x{approval_off:x} not 8-byte aligned")));
    }

    let symtab_slice = checked_section_slice(bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_section_slice(bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_section_slice(bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_section_slice(bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_section_slice(bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_section_slice(bytes, approval_off, approval_len, "approval")?;

    // Enforce strictly non-overlapping canonically ordered extents AND zero-only gap/trailing bytes.
    let ordered_sections: [(&'static str, u64, u64); 6] = [
        ("symtab", symtab_off, symtab_len),
        ("metadata", metadata_off, metadata_len),
        ("exec_text", exec_text_off, exec_text_len),
        ("payload", payload_off, payload_len),
        ("witness", witness_off, witness_len),
        ("approval", approval_off, approval_len),
    ];
    let mut cursor: usize = NPKG_HEADER_SIZE;
    let mut prev_name: &'static str = "header";
    for (name, off, len) in ordered_sections {
        if len == 0 {
            continue;
        }
        let start = usize::try_from(off)
            .map_err(|_| werr("E_NPKG_SECTION_OOB", format!("section `{name}` offset overflow")))?;
        let sz = usize::try_from(len)
            .map_err(|_| werr("E_NPKG_SECTION_OOB", format!("section `{name}` length overflow")))?;
        let end = start
            .checked_add(sz)
            .ok_or_else(|| werr("E_NPKG_SECTION_OOB", format!("section `{name}` end overflow")))?;
        if start < cursor {
            return Err(werr(
                "E_NPKG_OVERLAP",
                format!("section `{name}` at {start} overlaps or precedes `{prev_name}` ending at {cursor}"),
            ));
        }
        verify_zero_padding_span(bytes, cursor, start)?;
        cursor = end;
        prev_name = name;
    }
    verify_zero_padding_span(bytes, cursor, bytes.len())?;

    // Verify all 6 section BLAKE3 digests (including empty sections against BLAKE3(b"")).
    check_section_hash(symtab_slice, &symtab_blake3, "symtab")?;
    check_section_hash(metadata_slice, &metadata_blake3, "metadata")?;
    check_section_hash(exec_text_slice, &exec_text_blake3, "exec_text")?;
    check_section_hash(payload_slice, &payload_blake3, "payload")?;
    check_section_hash(witness_slice, &witness_blake3, "witness")?;
    check_section_hash(approval_slice, &approval_blake3, "approval")?;

    if artifact_blake3 != payload_blake3 {
        return Err(werr(
            "E_NPKG_ARTIFACT_HASH_MISMATCH",
            "header artifact_blake3 != header payload_blake3",
        ));
    }

    let symbols = decode_flat_symtab(symtab_slice, symtab_count, exec_text_len)?;

    let metadata_str = std::str::from_utf8(metadata_slice)
        .map_err(|e| werr("E_NPKG_INVALID_METADATA", format!("metadata section is not valid UTF-8: {e}")))?;
    let meta_val = parse_strict_json(
        metadata_str,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_INVALID_METADATA",
        "npkg metadata",
    )?;
    for (field, expected_b3) in [
        ("spec_id", &spec_id),
        ("contract_id", &contract_id),
        ("abi_id", &abi_id),
    ] {
        let field_hex = meta_val
            .get(field)
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| werr("E_NPKG_INVALID_METADATA", format!("metadata missing string `{field}`")))?;
        let parsed_b3 = decode_strict_hex_32(field_hex, field)
            .map_err(|e| werr("E_NPKG_METADATA_ID_MISMATCH", e.message))?;
        if parsed_b3 != *expected_b3 {
            return Err(werr(
                "E_NPKG_METADATA_ID_MISMATCH",
                format!("metadata `{field}` disagrees with .npkg header"),
            ));
        }
    }
    let metadata_text_vaddr = match meta_val.get("text_vaddr") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or_else(|| {
            werr("E_NPKG_INVALID_METADATA", "metadata `text_vaddr` must be an unsigned integer")
        })?),
    };

    Ok(VerifiedNpkgContainer {
        flags,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_off,
        exec_text_len,
        exec_text_blake3,
        header_blake3,
        metadata_text_vaddr,
        symbols,
        exec_text: exec_text_slice,
        payload: payload_slice,
        witness: witness_slice,
        approval: approval_slice,
    })
}

fn verify_exec_text_matches_elf_pf_x(
    payload: &[u8],
    exec_text: &[u8],
    flags: u32,
    metadata_text_vaddr: Option<u64>,
) -> Result<u64, WitnessCheckError> {
    if (flags & FLAG_ELF_DYN) == 0 {
        return Err(werr(
            "E_NPKG_UNSUPPORTED_ELF_KIND",
            "verify-npkg requires FLAG_ELF_DYN shared library payload",
        ));
    }
    if (flags & FLAG_HAS_EXEC_TEXT) == 0 || exec_text.is_empty() {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            "verify-npkg requires non-empty FLAG_HAS_EXEC_TEXT section matching ELF64 PF_X",
        ));
    }
    let ehdr = parse_elf64_header(payload)
        .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 payload header invalid: {e:?}")))?;
    if ehdr.e_type != ET_DYN {
        return Err(werr(
            "E_WITNESS_ELF_TYPE",
            format!("payload ELF64 e_type ({}) != ET_DYN ({ET_DYN})", ehdr.e_type),
        ));
    }
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(payload.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage<DynamicCarrier> rejected payload: {e}")))?;
    let exec_segs: Vec<_> = loader_img
        .pt_loads()
        .iter()
        .filter(|s| (s.p_flags & PF_X) != 0)
        .collect();
    if exec_segs.len() != 1 {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            format!("expected exactly 1 PF_X PT_LOAD in payload, found {}", exec_segs.len()),
        ));
    }
    let seg = exec_segs[0];
    if (seg.p_flags & PF_W) != 0 {
        return Err(werr("E_WITNESS_ELF_WX_VIOLATION", "payload PF_X PT_LOAD violates W^X"));
    }
    if seg.p_memsz != seg.p_filesz {
        return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "payload PF_X has non-file-backed bytes"));
    }
    let off = usize::try_from(seg.p_offset)
        .map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X p_offset overflow"))?;
    let sz = usize::try_from(seg.p_filesz)
        .map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X p_filesz overflow"))?;
    let end = off
        .checked_add(sz)
        .filter(|&e| e <= payload.len())
        .ok_or_else(|| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X slice exceeds payload bounds"))?;
    let loader_pf_x = &payload[off..end];
    if exec_text != loader_pf_x {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            format!(
                ".npkg exec_text ({} B, blake3 `{}`) diverges from ELF64 loader-view PF_X ({} B, blake3 `{}`)",
                exec_text.len(),
                encode_hex(blake3::hash(exec_text).as_bytes()),
                loader_pf_x.len(),
                encode_hex(blake3::hash(loader_pf_x).as_bytes()),
            ),
        ));
    }
    if let Some(meta_tv) = metadata_text_vaddr {
        if meta_tv != seg.p_vaddr {
            return Err(werr(
                "E_NPKG_METADATA_ID_MISMATCH",
                format!("metadata text_vaddr (0x{meta_tv:x}) != ELF64 PF_X p_vaddr (0x{:x})", seg.p_vaddr),
            ));
        }
    }
    Ok(seg.p_vaddr)
}

fn verify_symtab_matches_dynsym(
    flat_symbols: &[ParsedFlatSymbol],
    exec_text: &[u8],
    text_vaddr: u64,
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
) -> Result<Vec<VerifiedNpkgSymbol>, WitnessCheckError> {
    if flat_symbols.is_empty() || flat_symbols.len() != exported_symbols.len() {
        return Err(werr(
            "E_NPKG_SYMTAB_MISMATCH",
            format!(
                ".npkg symtab count ({}) != ELF64 .dynsym exported STT_FUNC count ({})",
                flat_symbols.len(),
                exported_symbols.len()
            ),
        ));
    }
    let mut verified_syms = Vec::with_capacity(flat_symbols.len());
    let mut seen_elf = BTreeSet::new();
    for sym in flat_symbols {
        let Some(&(elf_slice_b3, elf_size, elf_vaddr)) = exported_symbols.get(&sym.name) else {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!(".npkg symtab symbol `{}` not exported in ELF64 .dynsym", sym.name),
            ));
        };
        let expected_rel_u64 = elf_vaddr.checked_sub(text_vaddr).ok_or_else(|| {
            werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!("ELF64 symbol `{}` vaddr 0x{elf_vaddr:x} < text_vaddr 0x{text_vaddr:x}", sym.name),
            )
        })?;
        let sym_off_u64 = u64::from(sym.offset);
        let sym_size_usize = usize::try_from(sym.size)
            .map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", format!("symbol `{}` size overflow", sym.name)))?;
        if sym_off_u64 != expected_rel_u64 || sym_size_usize != elf_size {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!(
                    ".npkg symtab `{}` (offset={sym_off_u64}, size={sym_size_usize}) != ELF64 .dynsym (rel_offset={expected_rel_u64}, st_size={elf_size})",
                    sym.name
                ),
            ));
        }
        let rel_start = usize::try_from(sym.offset)
            .map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "symbol offset overflow"))?;
        let rel_end = rel_start
            .checked_add(sym_size_usize)
            .filter(|&e| e <= exec_text.len())
            .ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "symbol slice exceeds exec_text"))?;
        let actual_slice_b3 = *blake3::hash(&exec_text[rel_start..rel_end]).as_bytes();
        if actual_slice_b3 != elf_slice_b3 {
            return Err(werr(
                "E_NPKG_EXEC_TEXT_MISMATCH",
                format!(".npkg exec_text slice for `{}` disagrees with ELF64 PF_X slice", sym.name),
            ));
        }
        seen_elf.insert(sym.name.as_str());
        verified_syms.push(VerifiedNpkgSymbol {
            name: sym.name.clone(),
            offset: sym.offset,
            size: sym.size,
            stack_bound: sym.stack_bound,
            isa: sym.isa.clone(),
            vaddr: elf_vaddr,
            slice_blake3: encode_hex(&actual_slice_b3),
        });
    }
    for elf_name in exported_symbols.keys() {
        if !seen_elf.contains(elf_name.as_str()) {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!("ELF64 .dynsym exported symbol `{elf_name}` missing from .npkg symtab"),
            ));
        }
    }
    verified_syms.sort_by_key(|s| s.offset);
    Ok(verified_syms)
}

fn resolve_embedded_or_override_json<'a>(
    embedded_bytes: &'a [u8],
    override_json: Option<&'a str>,
    label: &'static str,
    mismatch_code: &'static str,
    invalid_code: &'static str,
) -> Result<Option<&'a str>, WitnessCheckError> {
    let embedded = if embedded_bytes.is_empty() {
        None
    } else {
        let s = std::str::from_utf8(embedded_bytes)
            .map_err(|e| werr(invalid_code, format!("embedded {label} is not valid UTF-8: {e}")))?;
        let v = parse_strict_json(s, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
        Some((s, v))
    };
    match (embedded, override_json) {
        (Some((_, emb_val)), Some(ov_str)) => {
            let ov_val = parse_strict_json(ov_str, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
            if emb_val != ov_val {
                return Err(werr(
                    mismatch_code,
                    format!("CLI override {label} disagrees with embedded .npkg {label} section"),
                ));
            }
            Ok(Some(ov_str))
        }
        (Some((emb_str, _)), None) => Ok(Some(emb_str)),
        (None, Some(ov_str)) => {
            let _ = parse_strict_json(ov_str, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
            Ok(Some(ov_str))
        }
        (None, None) => Ok(None),
    }
}

/// Parse a caller-pinned SP 800-208 `LMS_SHAKE_M32_H5` public key from strict JSON.
/// Accepts `"lms_pubkey_hex"` (preferred), `"pubkey_hex"`, or `"public_key_hex"`.
pub fn parse_lms_pubkey_json(raw_json: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    let val = parse_strict_json(
        raw_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_WITNESS_INVALID_PUBKEY_JSON",
        "pubkey",
    )?;
    let Some(obj) = val.as_object() else {
        return Err(werr("E_WITNESS_INVALID_PUBKEY_JSON", "pubkey JSON root must be an object"));
    };
    let mut found: Option<&str> = None;
    for key in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(field_val) = obj.get(key) {
            let hex = field_val.as_str().ok_or_else(|| {
                werr(
                    "E_WITNESS_INVALID_PUBKEY_JSON",
                    format!("pubkey JSON field `{key}` must be a string"),
                )
            })?;
            let trimmed = hex.trim();
            if let Some(prev) = found {
                if prev != trimmed {
                    return Err(werr(
                        "E_WITNESS_INVALID_PUBKEY_JSON",
                        format!("pubkey JSON aliases disagree on `{key}`"),
                    ));
                }
            } else {
                found = Some(trimmed);
            }
        }
    }
    let hex = found.ok_or_else(|| {
        werr(
            "E_WITNESS_INVALID_PUBKEY_JSON",
            "pubkey JSON missing required `lms_pubkey_hex` / `pubkey_hex` / `public_key_hex` field",
        )
    })?;
    parse_lms_pubkey_hex(hex)
}

/// Fail-closed trusted verification of a single-file `.npkg` container.
pub fn verify_npkg_bytes(
    request: &NpkgVerifyRequest<'_>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyRequest {
        npkg_bytes,
        pubkey,
        manifest_override_json,
        symbol_receipts_override_json,
        ref replay_policy,
    } = *request;

    let container = verify_npkg_container(npkg_bytes)?;
    let npkg_blake3 = encode_hex(blake3::hash(npkg_bytes).as_bytes());
    let text_vaddr = verify_exec_text_matches_elf_pf_x(
        container.payload,
        container.exec_text,
        container.flags,
        container.metadata_text_vaddr,
    )?;

    let manifest_json = resolve_embedded_or_override_json(
        container.approval,
        manifest_override_json,
        "approval manifest",
        "E_NPKG_APPROVAL_MISMATCH",
        "E_NPKG_APPROVAL_INVALID",
    )?
    .ok_or_else(|| {
        werr(
            "E_NPKG_MISSING_APPROVAL",
            "missing approval manifest (embed `approval` section in .npkg or pass --manifest)",
        )
    })?;

    let symbol_receipts_json = resolve_embedded_or_override_json(
        container.witness,
        symbol_receipts_override_json,
        "witness symbol receipts",
        "E_NPKG_WITNESS_MISMATCH",
        "E_NPKG_WITNESS_INVALID",
    )?;

    // Audit ELF64 payload + LMS approval + exported .dynsym table before any live replay subprocesses.
    let (manifest_schema, inputs, audited, _leaf_q, _pubkey_b3) =
        verify_package_so_base(container.payload, manifest_json, pubkey, None)?;

    if container.spec_id != inputs.spec_id
        || container.contract_id != inputs.contract_id
        || container.abi_id != inputs.abi_id
    {
        return Err(werr(
            "E_NPKG_IDENTITY_MISMATCH",
            ".npkg header spec_id/contract_id/abi_id disagrees with verified LMS approval manifest",
        ));
    }
    if container.artifact_blake3 != inputs.so_blake3 {
        return Err(werr(
            "E_NPKG_ARTIFACT_HASH_MISMATCH",
            ".npkg header artifact_blake3 disagrees with verified LMS approval so_blake3",
        ));
    }

    let verified_symbols = verify_symtab_matches_dynsym(
        &container.symbols,
        container.exec_text,
        text_vaddr,
        &audited.exported_symbols,
    )?;

    let live_cfg = match replay_policy {
        NpkgReplayPolicy::StaticUnreplayed => None,
        NpkgReplayPolicy::RequireLiveReplay(cfg) => Some(*cfg),
    };
    let pkg_witness = verify_package_so_with_live_replay(
        container.payload,
        manifest_json,
        pubkey,
        None,
        symbol_receipts_json,
        live_cfg,
    )?;

    if pkg_witness.unverified_text_bytes() != 0 {
        return Err(werr(
            "E_WITNESS_UNVERIFIED_EXEC_BYTES",
            format!("payload has {} unverified RX bytes", pkg_witness.unverified_text_bytes()),
        ));
    }

    let (status, live_replayed, independent_kernel_verified) = match replay_policy {
        NpkgReplayPolicy::StaticUnreplayed => (NPKG_STATIC_UNREPLAYED_STATUS, false, false),
        NpkgReplayPolicy::RequireLiveReplay(_) => {
            if !pkg_witness.live_replayed() || !pkg_witness.independent_kernel_verified() {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_REQUIRED",
                    "live triple-kernel replay did not complete for all exported symbols",
                ));
            }
            (NPKG_LIVE_REPLAYED_STATUS, true, true)
        }
    };

    let exported_symbol_count = verified_symbols.len();
    let symbol_receipts = pkg_witness.symbol_receipts().cloned();
    let verified_symbol_count = match symbol_receipts.as_ref() {
        Some(sr) => sr.verified_symbol_count(),
        None if manifest_schema == BOUNDARY_PACKAGE_SCHEMA => 1,
        None => 0,
    };

    Ok(VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA,
        status,
        admitted: true,
        verified: true,
        live_replayed,
        independent_kernel_verified,
        unverified_text_bytes: 0,
        wx_clean: true,
        npkg_blake3,
        header_blake3: encode_hex(&container.header_blake3),
        spec_id: encode_hex(&container.spec_id),
        contract_id: encode_hex(&container.contract_id),
        abi_id: encode_hex(&container.abi_id),
        artifact_blake3: encode_hex(&container.artifact_blake3),
        so_blake3: encode_hex(&inputs.so_blake3),
        exec_text_blake3: encode_hex(&container.exec_text_blake3),
        exec_text_off: container.exec_text_off,
        exec_text_len: container.exec_text_len,
        exported_symbol_count,
        verified_symbol_count,
        symbols: verified_symbols,
        symbol_receipts,
    })
}

fn read_bounded_bytes(
    path: &str,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {label} `{path}`: {e}")))?;
    let cap = max_bytes.saturating_add(1);
    let mut buf = Vec::new();
    file.take(cap)
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {label} `{path}`: {e}")))?;
    let actual_u64 = u64::try_from(buf.len()).map_err(|_| {
        werr(
            too_large_code,
            format!("{label} `{path}` byte length exceeds u64"),
        )
    })?;
    if actual_u64 > max_bytes {
        return Err(werr(
            too_large_code,
            format!("{label} `{path}` exceeds {max_bytes}-byte cap"),
        ));
    }
    Ok(buf)
}

fn read_bounded_utf8(
    path: &str,
    max_bytes: u64,
    label: &str,
    too_large_code: &'static str,
) -> Result<String, WitnessCheckError> {
    let raw = read_bounded_bytes(path, max_bytes, label, too_large_code)?;
    String::from_utf8(raw)
        .map_err(|e| werr("E_IO", format!("{label} `{path}` is not valid UTF-8: {e}")))
}

/// CLI argument parser + dispatcher for `noble-witness-check verify-npkg`.
pub fn run_verify_npkg_cli(rest: &[String]) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let value_flags = [
        "--npkg",
        "--pubkey-json",
        "--pubkey-hex",
        "--manifest",
        "--symbol-receipts",
        "--symbol-exports-dir",
        "--lean-bin",
        "--nanoda-bin",
        "--con-ron-bin",
        "--leanchecker-paranoid-bin",
        "--timeout-ms",
    ];
    let bool_flags = ["--require-replayed"];
    let mut seen_bool = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx.saturating_add(1) >= rest.len() {
                return Err(werr("E_USAGE", format!("verify-npkg: flag `{tok}` requires a value")));
            }
            idx = idx.saturating_add(2);
        } else if bool_flags.contains(&tok) {
            if !seen_bool.insert(tok) {
                return Err(werr("E_USAGE", format!("verify-npkg: duplicate flag `{tok}`")));
            }
            idx = idx.saturating_add(1);
        } else {
            return Err(werr("E_USAGE", format!("verify-npkg: unknown argument `{tok}`")));
        }
    }

    let opt = |flag: &str| cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message));
    let req = |flag: &str| {
        opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("verify-npkg requires {flag} <VALUE>")))
    };

    let npkg_path = req("--npkg")?;
    let pubkey_json_path = opt("--pubkey-json")?;
    let pubkey_hex_arg = opt("--pubkey-hex")?;
    let pubkey = match (pubkey_json_path, pubkey_hex_arg) {
        (Some(_), Some(_)) => {
            return Err(werr(
                "E_USAGE",
                "verify-npkg accepts exactly one of --pubkey-json or --pubkey-hex, not both",
            ));
        }
        (None, None) => {
            return Err(werr(
                "E_USAGE",
                "verify-npkg requires either --pubkey-json <PATH> or --pubkey-hex <HEX>",
            ));
        }
        (Some(p), None) => {
            let raw = read_bounded_utf8(&p, MAX_PUBKEY_JSON_BYTES, "pubkey-json", "E_WITNESS_INVALID_PUBKEY_JSON")?;
            parse_lms_pubkey_json(&raw)?
        }
        (None, Some(hex)) => parse_lms_pubkey_hex(&hex)?,
    };

    let manifest_path = opt("--manifest")?;
    let sym_rcpts_path = opt("--symbol-receipts")?;
    let exports_dir_arg = opt("--symbol-exports-dir")?;
    let require_replayed = cli_has_flag(rest, "--require-replayed");
    let lean_bin = opt("--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string());
    let nanoda_bin = opt("--nanoda-bin")?.map(PathBuf::from);
    let con_ron_bin = opt("--con-ron-bin")?.map(PathBuf::from);
    let paranoid_bin = opt("--leanchecker-paranoid-bin")?.map(PathBuf::from);
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);

    let npkg_bytes = read_bounded_bytes(&npkg_path, NPKG_MAX_FILE_BYTES, "npkg", "E_NPKG_TOO_LARGE")?;
    let manifest_override = match manifest_path {
        Some(ref p) => Some(read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "manifest", "E_IO")?),
        None => None,
    };
    let (sym_rcpts_override, rcpts_parent) = match sym_rcpts_path {
        Some(ref p) => {
            let text = read_bounded_utf8(p, NPKG_MAX_METADATA_BYTES, "symbol-receipts", "E_IO")?;
            let parent = Path::new(p)
                .parent()
                .filter(|d| !d.as_os_str().is_empty())
                .map(Path::to_path_buf);
            (Some(text), parent)
        }
        None => (None, None),
    };
    let npkg_parent = Path::new(&npkg_path)
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .map(Path::to_path_buf);

    let replay_cfg = if require_replayed {
        Some(PackageSoLiveReplayConfig {
            symbol_exports_dir: exports_dir_arg
                .map(PathBuf::from)
                .or(rcpts_parent)
                .or(npkg_parent),
            lean_bin: PathBuf::from(lean_bin),
            nanoda_bin,
            con_ron_bin,
            leanchecker_paranoid_bin: paranoid_bin,
            timeout_ms,
        })
    } else {
        None
    };

    let replay_policy = match replay_cfg.as_ref() {
        Some(cfg) => NpkgReplayPolicy::RequireLiveReplay(cfg),
        None => NpkgReplayPolicy::StaticUnreplayed,
    };

    verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pubkey,
        manifest_override_json: manifest_override.as_deref(),
        symbol_receipts_override_json: sym_rcpts_override.as_deref(),
        replay_policy,
    })
}
