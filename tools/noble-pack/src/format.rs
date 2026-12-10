use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::elf::{extract_elf64_exec, ElfError, ElfKind};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00";
pub const NPKG_VERSION: u32 = 1;
pub const NPKG_HEADER_SIZE: usize = 512;
pub const NPKG_HEADER_HASH_COVERED: usize = 480;
pub const NPKG_PAGE_SIZE: u64 = 4096;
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NpkgHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub symtab_off: u64,
    pub symtab_count: u32,
    pub symtab_entry_size: u32,
    pub metadata_off: u64,
    pub metadata_len: u64,
    pub payload_off: u64,
    pub payload_len: u64,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub witness_off: u64,
    pub witness_len: u64,
    pub approval_off: u64,
    pub approval_len: u64,
    pub total_file_len: u64,
    pub reserved_zero: u64,
    pub symtab_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub payload_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub padding_zero: [u8; 32],
    pub header_blake3: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NpkgSymbolEntry {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub stack_bound: u32,
    pub isa: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgMetadataSymbol {
    pub name: String,
    #[serde(default)]
    pub vaddr: Option<u64>,
    #[serde(default)]
    pub exec_offset: Option<u32>,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_required: String,
    #[serde(default)]
    pub artifact_blake3: Option<String>,
    #[serde(default)]
    pub nssa_source: Option<String>,
    #[serde(default)]
    pub lean_proof: Option<String>,
    #[serde(default)]
    pub lean_def: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgMetadata {
    pub schema: String,
    #[serde(alias = "library_name")]
    pub package_name: String,
    #[serde(default)]
    pub git_commit: Option<String>,
    #[serde(default = "default_verification_tier")]
    pub verification_tier: String,
    #[serde(default = "default_isa")]
    pub isa_required: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    #[serde(default)]
    pub text_vaddr: Option<u64>,
    #[serde(default)]
    pub max_stack_bound_bytes: Option<u32>,
    #[serde(default)]
    pub symbols: Vec<NpkgMetadataSymbol>,
}

fn default_verification_tier() -> String {
    "T1_NATIVE_BYTES".to_string()
}

fn default_isa() -> String {
    "x86_64".to_string()
}

/// Private-constructor proof of complete container BLAKE3 & structural integrity.
/// Intentionally does NOT derive `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedNpkg {
    header: NpkgHeader,
    symbols: Vec<NpkgSymbolEntry>,
    metadata: NpkgMetadata,
    metadata_bytes: Vec<u8>,
    exec_text: Vec<u8>,
    payload: Vec<u8>,
    witness: Vec<u8>,
    approval: Vec<u8>,
}

impl VerifiedNpkg {
    pub fn header(&self) -> &NpkgHeader {
        &self.header
    }

    pub fn symbols(&self) -> &[NpkgSymbolEntry] {
        &self.symbols
    }

    pub fn metadata(&self) -> &NpkgMetadata {
        &self.metadata
    }

    pub fn metadata_bytes(&self) -> &[u8] {
        &self.metadata_bytes
    }

    pub fn exec_text(&self) -> &[u8] {
        &self.exec_text
    }

    pub fn payload(&self) -> &[u8] {
        &self.payload
    }

    pub fn witness(&self) -> &[u8] {
        &self.witness
    }

    pub fn approval(&self) -> &[u8] {
        &self.approval
    }

    pub fn elf_kind(&self) -> ElfKind {
        if (self.header.flags & FLAG_ELF_DYN) != 0 {
            ElfKind::Dyn
        } else {
            ElfKind::Exec
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NpkgError {
    TooShort { len: usize },
    FileTooLarge { len: usize },
    BadMagic,
    UnsupportedVersion(u32),
    UnknownFlags(u32),
    InconsistentFlags(&'static str),
    NonZeroReserved,
    LengthMismatch { expected: u64, actual: usize },
    HeaderHashMismatch,
    BadSymtabEntrySize(u32),
    TooManySymbols(u32),
    UnalignedSection { name: &'static str, offset: u64 },
    SectionOutOfBounds { name: &'static str },
    OverlappingRegions { first: &'static str, second: &'static str },
    NonZeroPaddingByte { offset: usize, value: u8 },
    SectionHashMismatch(&'static str),
    ArtifactHashMismatch,
    BadSymbolEntry { index: usize, reason: String },
    DuplicateSymbol(String),
    InvalidMetadataJson(String),
    MetadataIdMismatch(&'static str),
    InvalidHexHash { field: &'static str, detail: String },
    ElfParse(ElfError),
    PackValidation(String),
}

impl fmt::Display for NpkgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooShort { len } => {
                write!(f, "E_NPKG_TOO_SHORT: {len} bytes < {NPKG_HEADER_SIZE}-byte header")
            }
            Self::FileTooLarge { len } => {
                write!(f, "E_NPKG_TOO_LARGE: {len} bytes > max {NPKG_MAX_FILE_BYTES}")
            }
            Self::BadMagic => write!(f, "E_NPKG_BAD_MAGIC: expected NPKG\\x01\\x00\\x00\\x00"),
            Self::UnsupportedVersion(v) => {
                write!(f, "E_NPKG_BAD_VERSION: expected {NPKG_VERSION}, got {v}")
            }
            Self::UnknownFlags(fl) => write!(f, "E_NPKG_UNKNOWN_FLAGS: 0x{fl:08x}"),
            Self::InconsistentFlags(msg) => write!(f, "E_NPKG_FLAG_MISMATCH: {msg}"),
            Self::NonZeroReserved => write!(f, "E_NPKG_NONZERO_RESERVED: header reserved bytes must be zero"),
            Self::LengthMismatch { expected, actual } => write!(
                f,
                "E_NPKG_LENGTH_MISMATCH: header total_file_len={expected}, actual={actual}"
            ),
            Self::HeaderHashMismatch => write!(f, "E_NPKG_HEADER_HASH_MISMATCH: header BLAKE3 failed"),
            Self::BadSymtabEntrySize(sz) => write!(
                f,
                "E_NPKG_BAD_SYMTAB_ENTRY_SIZE: expected {NPKG_SYMTAB_ENTRY_SIZE}, got {sz}"
            ),
            Self::TooManySymbols(n) => {
                write!(f, "E_NPKG_TOO_MANY_SYMBOLS: {n} > {NPKG_MAX_SYMBOLS}")
            }
            Self::UnalignedSection { name, offset } => write!(
                f,
                "E_NPKG_UNALIGNED_SECTION: {name} offset 0x{offset:x} is not 4096-byte aligned"
            ),
            Self::SectionOutOfBounds { name } => {
                write!(f, "E_NPKG_SECTION_OOB: section {name} exceeds file bounds")
            }
            Self::OverlappingRegions { first, second } => {
                write!(f, "E_NPKG_OVERLAP: regions {first} and {second} overlap")
            }
            Self::NonZeroPaddingByte { offset, value } => write!(
                f,
                "E_NPKG_PADDING_TAMPER: non-zero padding byte 0x{value:02x} at offset {offset}"
            ),
            Self::SectionHashMismatch(name) => {
                write!(f, "E_NPKG_SECTION_HASH_MISMATCH: BLAKE3 mismatch in {name}")
            }
            Self::ArtifactHashMismatch => {
                write!(f, "E_NPKG_ARTIFACT_HASH_MISMATCH: artifact_blake3 != payload_blake3")
            }
            Self::BadSymbolEntry { index, reason } => {
                write!(f, "E_NPKG_BAD_SYMBOL[{index}]: {reason}")
            }
            Self::DuplicateSymbol(name) => write!(f, "E_NPKG_DUPLICATE_SYMBOL: {name}"),
            Self::InvalidMetadataJson(msg) => write!(f, "E_NPKG_INVALID_METADATA: {msg}"),
            Self::MetadataIdMismatch(field) => {
                write!(f, "E_NPKG_METADATA_ID_MISMATCH: header vs metadata mismatch on {field}")
            }
            Self::InvalidHexHash { field, detail } => {
                write!(f, "E_NPKG_INVALID_HEX({field}): {detail}")
            }
            Self::ElfParse(e) => write!(f, "{e}"),
            Self::PackValidation(msg) => write!(f, "E_NPKG_PACK_INVALID: {msg}"),
        }
    }
}

impl std::error::Error for NpkgError {}

impl From<ElfError> for NpkgError {
    fn from(value: ElfError) -> Self {
        Self::ElfParse(value)
    }
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(char::from(LUT[usize::from(b >> 4)]));
        out.push(char::from(LUT[usize::from(b & 0x0f)]));
    }
    out
}

pub fn decode_hex_32(field: &'static str, s: &str) -> Result<[u8; 32], NpkgError> {
    if s.len() != 64 {
        return Err(NpkgError::InvalidHexHash {
            field,
            detail: format!("expected 64 hex chars, got {}", s.len()),
        });
    }
    let mut out = [0u8; 32];
    let raw = s.as_bytes();
    for i in 0..32 {
        let hi = hex_nibble(raw[i * 2]).ok_or_else(|| NpkgError::InvalidHexHash {
            field,
            detail: format!("invalid hex byte at index {}", i * 2),
        })?;
        let lo = hex_nibble(raw[i * 2 + 1]).ok_or_else(|| NpkgError::InvalidHexHash {
            field,
            detail: format!("invalid hex byte at index {}", i * 2 + 1),
        })?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn align_up(val: usize, align: usize) -> Result<usize, NpkgError> {
    let rem = val % align;
    if rem == 0 {
        Ok(val)
    } else {
        val.checked_add(align - rem)
            .ok_or_else(|| NpkgError::PackValidation("offset overflow during alignment".into()))
    }
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, NpkgError> {
    let s = bytes
        .get(off..off + 4)
        .ok_or(NpkgError::TooShort { len: bytes.len() })?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, NpkgError> {
    let s = bytes
        .get(off..off + 8)
        .ok_or(NpkgError::TooShort { len: bytes.len() })?;
    Ok(u64::from_le_bytes([
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
    ]))
}

fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], NpkgError> {
    let s = bytes
        .get(off..off + 32)
        .ok_or(NpkgError::TooShort { len: bytes.len() })?;
    let mut out = [0u8; 32];
    out.copy_from_slice(s);
    Ok(out)
}

fn read_arr_8(bytes: &[u8], off: usize) -> Result<[u8; 8], NpkgError> {
    let s = bytes
        .get(off..off + 8)
        .ok_or(NpkgError::TooShort { len: bytes.len() })?;
    let mut out = [0u8; 8];
    out.copy_from_slice(s);
    Ok(out)
}

fn encode_header(h: &NpkgHeader) -> [u8; NPKG_HEADER_SIZE] {
    let NpkgHeader {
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
    } = h;

    let mut buf = [0u8; NPKG_HEADER_SIZE];
    buf[0..8].copy_from_slice(magic);
    buf[8..12].copy_from_slice(&version.to_le_bytes());
    buf[12..16].copy_from_slice(&flags.to_le_bytes());
    buf[16..48].copy_from_slice(spec_id);
    buf[48..80].copy_from_slice(contract_id);
    buf[80..112].copy_from_slice(abi_id);
    buf[112..144].copy_from_slice(artifact_blake3);
    buf[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    buf[152..156].copy_from_slice(&symtab_count.to_le_bytes());
    buf[156..160].copy_from_slice(&symtab_entry_size.to_le_bytes());
    buf[160..168].copy_from_slice(&metadata_off.to_le_bytes());
    buf[168..176].copy_from_slice(&metadata_len.to_le_bytes());
    buf[176..184].copy_from_slice(&payload_off.to_le_bytes());
    buf[184..192].copy_from_slice(&payload_len.to_le_bytes());
    buf[192..200].copy_from_slice(&exec_text_off.to_le_bytes());
    buf[200..208].copy_from_slice(&exec_text_len.to_le_bytes());
    buf[208..216].copy_from_slice(&witness_off.to_le_bytes());
    buf[216..224].copy_from_slice(&witness_len.to_le_bytes());
    buf[224..232].copy_from_slice(&approval_off.to_le_bytes());
    buf[232..240].copy_from_slice(&approval_len.to_le_bytes());
    buf[240..248].copy_from_slice(&total_file_len.to_le_bytes());
    buf[248..256].copy_from_slice(&reserved_zero.to_le_bytes());
    buf[256..288].copy_from_slice(symtab_blake3);
    buf[288..320].copy_from_slice(metadata_blake3);
    buf[320..352].copy_from_slice(payload_blake3);
    buf[352..384].copy_from_slice(exec_text_blake3);
    buf[384..416].copy_from_slice(witness_blake3);
    buf[416..448].copy_from_slice(approval_blake3);
    buf[448..480].copy_from_slice(padding_zero);
    buf[480..512].copy_from_slice(header_blake3);
    buf
}

fn decode_header(bytes: &[u8]) -> Result<NpkgHeader, NpkgError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgError::TooShort { len: bytes.len() });
    }
    Ok(NpkgHeader {
        magic: read_arr_8(bytes, 0)?,
        version: read_u32_le(bytes, 8)?,
        flags: read_u32_le(bytes, 12)?,
        spec_id: read_arr_32(bytes, 16)?,
        contract_id: read_arr_32(bytes, 48)?,
        abi_id: read_arr_32(bytes, 80)?,
        artifact_blake3: read_arr_32(bytes, 112)?,
        symtab_off: read_u64_le(bytes, 144)?,
        symtab_count: read_u32_le(bytes, 152)?,
        symtab_entry_size: read_u32_le(bytes, 156)?,
        metadata_off: read_u64_le(bytes, 160)?,
        metadata_len: read_u64_le(bytes, 168)?,
        payload_off: read_u64_le(bytes, 176)?,
        payload_len: read_u64_le(bytes, 184)?,
        exec_text_off: read_u64_le(bytes, 192)?,
        exec_text_len: read_u64_le(bytes, 200)?,
        witness_off: read_u64_le(bytes, 208)?,
        witness_len: read_u64_le(bytes, 216)?,
        approval_off: read_u64_le(bytes, 224)?,
        approval_len: read_u64_le(bytes, 232)?,
        total_file_len: read_u64_le(bytes, 240)?,
        reserved_zero: read_u64_le(bytes, 248)?,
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

fn encode_symtab_entry(sym: &NpkgSymbolEntry) -> Result<[u8; NPKG_SYMTAB_ENTRY_SIZE], NpkgError> {
    let name_bytes = sym.name.as_bytes();
    if name_bytes.is_empty() || name_bytes.len() >= NPKG_SYM_NAME_MAX {
        return Err(NpkgError::PackValidation(format!(
            "symbol name `{}` length must be in 1..{}",
            sym.name, NPKG_SYM_NAME_MAX
        )));
    }
    if name_bytes.contains(&0) {
        return Err(NpkgError::PackValidation(format!(
            "symbol name `{}` contains NUL byte",
            sym.name
        )));
    }
    let isa_bytes = sym.isa.as_bytes();
    if isa_bytes.is_empty() || isa_bytes.len() >= NPKG_SYM_ISA_MAX {
        return Err(NpkgError::PackValidation(format!(
            "symbol `{}` isa `{}` length must be in 1..{}",
            sym.name, sym.isa, NPKG_SYM_ISA_MAX
        )));
    }
    if isa_bytes.contains(&0) {
        return Err(NpkgError::PackValidation(format!(
            "symbol `{}` isa contains NUL byte",
            sym.name
        )));
    }
    let mut entry = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
    entry[0..name_bytes.len()].copy_from_slice(name_bytes);
    entry[64..68].copy_from_slice(&sym.offset.to_le_bytes());
    entry[68..72].copy_from_slice(&sym.size.to_le_bytes());
    entry[72..76].copy_from_slice(&sym.stack_bound.to_le_bytes());
    // bytes [76..80] reserved_zero = 0
    entry[80..80 + isa_bytes.len()].copy_from_slice(isa_bytes);
    Ok(entry)
}

fn decode_nul_padded_str(slice: &[u8], field: &str) -> Result<String, String> {
    let first_nul = slice
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("{field} missing NUL terminator"))?;
    if first_nul == 0 {
        return Err(format!("{field} is empty"));
    }
    if slice[first_nul..].iter().any(|&b| b != 0) {
        return Err(format!("{field} has non-zero bytes after NUL terminator"));
    }
    std::str::from_utf8(&slice[0..first_nul])
        .map(ToOwned::to_owned)
        .map_err(|e| format!("{field} invalid UTF-8: {e}"))
}

fn decode_symtab(
    bytes: &[u8],
    count: u32,
    exec_text_len: u64,
) -> Result<Vec<NpkgSymbolEntry>, NpkgError> {
    let expected_len = usize::try_from(count)
        .ok()
        .and_then(|c| c.checked_mul(NPKG_SYMTAB_ENTRY_SIZE))
        .ok_or(NpkgError::TooManySymbols(count))?;
    if bytes.len() != expected_len {
        return Err(NpkgError::SectionOutOfBounds { name: "symtab" });
    }
    let mut out = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
    let mut seen = BTreeSet::new();
    for idx in 0..usize::try_from(count).unwrap_or(0) {
        let base = idx * NPKG_SYMTAB_ENTRY_SIZE;
        let entry = &bytes[base..base + NPKG_SYMTAB_ENTRY_SIZE];
        let name = decode_nul_padded_str(&entry[0..64], "name")
            .map_err(|reason| NpkgError::BadSymbolEntry { index: idx, reason })?;
        if !seen.insert(name.clone()) {
            return Err(NpkgError::DuplicateSymbol(name));
        }
        let offset = u32::from_le_bytes([entry[64], entry[65], entry[66], entry[67]]);
        let size = u32::from_le_bytes([entry[68], entry[69], entry[70], entry[71]]);
        let stack_bound = u32::from_le_bytes([entry[72], entry[73], entry[74], entry[75]]);
        let reserved = u32::from_le_bytes([entry[76], entry[77], entry[78], entry[79]]);
        if reserved != 0 {
            return Err(NpkgError::BadSymbolEntry {
                index: idx,
                reason: format!("reserved field non-zero (0x{reserved:08x})"),
            });
        }
        if size == 0 {
            return Err(NpkgError::BadSymbolEntry {
                index: idx,
                reason: "symbol size_bytes must be > 0".into(),
            });
        }
        let end = u64::from(offset)
            .checked_add(u64::from(size))
            .ok_or_else(|| NpkgError::BadSymbolEntry {
                index: idx,
                reason: "offset + size overflow".into(),
            })?;
        if end > exec_text_len {
            return Err(NpkgError::BadSymbolEntry {
                index: idx,
                reason: format!("span [{offset}..{end}) exceeds exec_text_len ({exec_text_len})"),
            });
        }
        let isa = decode_nul_padded_str(&entry[80..128], "isa")
            .map_err(|reason| NpkgError::BadSymbolEntry { index: idx, reason })?;
        out.push(NpkgSymbolEntry {
            name,
            offset,
            size,
            stack_bound,
            isa,
        });
    }
    Ok(out)
}

pub struct PackInputs<'a> {
    pub elf_bytes: &'a [u8],
    pub metadata: NpkgMetadata,
    pub witness_bytes: Option<&'a [u8]>,
    pub approval_bytes: Option<&'a [u8]>,
}

/// Packs an ELF64 shared library or static executable + metadata + optional witness/approval
/// into a canonical, 4096-byte page-aligned `.npkg` container and immediately self-verifies it.
pub fn pack_npkg(inputs: PackInputs<'_>) -> Result<(Vec<u8>, VerifiedNpkg), NpkgError> {
    let PackInputs {
        elf_bytes,
        mut metadata,
        witness_bytes,
        approval_bytes,
    } = inputs;

    let extracted = extract_elf64_exec(elf_bytes)?;
    let spec_id = decode_hex_32("spec_id", &metadata.spec_id)?;
    let contract_id = decode_hex_32("contract_id", &metadata.contract_id)?;
    let abi_id = decode_hex_32("abi_id", &metadata.abi_id)?;

    let text_vaddr = metadata.text_vaddr.unwrap_or(extracted.text_vaddr);
    if text_vaddr != extracted.text_vaddr {
        return Err(NpkgError::PackValidation(format!(
            "metadata text_vaddr (0x{text_vaddr:x}) != ELF PF_X p_vaddr (0x{:x})",
            extracted.text_vaddr
        )));
    }
    metadata.text_vaddr = Some(extracted.text_vaddr);

    let exec_text_len_u64 = u64::try_from(extracted.exec_text.len())
        .map_err(|_| NpkgError::PackValidation("exec_text too large".into()))?;

    let mut sym_entries = Vec::with_capacity(metadata.symbols.len());
    let mut seen_names = BTreeSet::new();
    let mut max_stack: u32 = 0;

    for sym in &mut metadata.symbols {
        if !seen_names.insert(sym.name.clone()) {
            return Err(NpkgError::DuplicateSymbol(sym.name.clone()));
        }
        let rel_offset: u32 = match (sym.exec_offset, sym.vaddr) {
            (Some(off), _) => off,
            (None, Some(va)) => {
                let delta = va.checked_sub(extracted.text_vaddr).ok_or_else(|| {
                    NpkgError::PackValidation(format!(
                        "symbol `{}` vaddr 0x{va:x} < text_vaddr 0x{:x}",
                        sym.name, extracted.text_vaddr
                    ))
                })?;
                u32::try_from(delta).map_err(|_| {
                    NpkgError::PackValidation(format!(
                        "symbol `{}` relative offset exceeds u32",
                        sym.name
                    ))
                })?
            }
            (None, None) => {
                return Err(NpkgError::PackValidation(format!(
                    "symbol `{}` must specify either `exec_offset` or `vaddr`",
                    sym.name
                )));
            }
        };
        sym.exec_offset = Some(rel_offset);
        let end = u64::from(rel_offset)
            .checked_add(u64::from(sym.size_bytes))
            .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
        if sym.size_bytes == 0 || end > exec_text_len_u64 {
            return Err(NpkgError::PackValidation(format!(
                "symbol `{}` span [{rel_offset}..{end}) outside exec_text ({exec_text_len_u64} B)",
                sym.name
            )));
        }
        if sym.stack_bound_bytes > max_stack {
            max_stack = sym.stack_bound_bytes;
        }
        sym_entries.push(NpkgSymbolEntry {
            name: sym.name.clone(),
            offset: rel_offset,
            size: sym.size_bytes,
            stack_bound: sym.stack_bound_bytes,
            isa: sym.isa_required.clone(),
        });
    }
    if metadata.max_stack_bound_bytes.is_none() {
        metadata.max_stack_bound_bytes = Some(max_stack);
    }

    let symtab_count = u32::try_from(sym_entries.len())
        .map_err(|_| NpkgError::TooManySymbols(u32::MAX))?;
    if symtab_count > NPKG_MAX_SYMBOLS {
        return Err(NpkgError::TooManySymbols(symtab_count));
    }

    let mut symtab_bytes = Vec::with_capacity(sym_entries.len() * NPKG_SYMTAB_ENTRY_SIZE);
    for entry in &sym_entries {
        symtab_bytes.extend_from_slice(&encode_symtab_entry(entry)?);
    }

    let metadata_bytes = serde_json::to_vec(&metadata)
        .map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))?;
    if u64::try_from(metadata_bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgError::PackValidation("metadata exceeds max limit".into()));
    }

    let witness_slice = witness_bytes.unwrap_or(&[]);
    let approval_slice = approval_bytes.unwrap_or(&[]);

    // Layout:
    // [0..512)                     : NpkgHeader
    // [512..512+symtab_len)        : flat binary symtab (fits inside page 0 for <=28 symbols!)
    // [meta_off..meta_off+meta_len): canonical UTF-8 JSON metadata (8-byte aligned)
    // [zero pad to 4096]
    // [exec_off..exec_off+exec_len): 4096-byte page-aligned verified PF_X exec_text
    // [zero pad to 4096]
    // [pay_off..pay_off+pay_len)   : 4096-byte page-aligned complete ELF64 payload
    // [wit_off..wit_off+wit_len)   : optional witness (8-byte aligned)
    // [app_off..app_off+app_len)   : optional approval (8-byte aligned)
    let mut out = vec![0u8; NPKG_HEADER_SIZE];

    let symtab_off = if symtab_bytes.is_empty() {
        0u64
    } else {
        let off = out.len();
        out.extend_from_slice(&symtab_bytes);
        u64::try_from(off).map_err(|_| NpkgError::PackValidation("symtab_off overflow".into()))?
    };

    let meta_off_usize = align_up(out.len(), 8)?;
    out.resize(meta_off_usize, 0);
    let metadata_off = u64::try_from(meta_off_usize)
        .map_err(|_| NpkgError::PackValidation("metadata_off overflow".into()))?;
    let metadata_len = u64::try_from(metadata_bytes.len())
        .map_err(|_| NpkgError::PackValidation("metadata_len overflow".into()))?;
    out.extend_from_slice(&metadata_bytes);

    let exec_off_usize = align_up(out.len(), usize::try_from(NPKG_PAGE_SIZE).unwrap_or(4096))?;
    out.resize(exec_off_usize, 0);
    let exec_text_off = u64::try_from(exec_off_usize)
        .map_err(|_| NpkgError::PackValidation("exec_text_off overflow".into()))?;
    let exec_text_len = exec_text_len_u64;
    out.extend_from_slice(&extracted.exec_text);

    let pay_off_usize = align_up(out.len(), usize::try_from(NPKG_PAGE_SIZE).unwrap_or(4096))?;
    out.resize(pay_off_usize, 0);
    let payload_off = u64::try_from(pay_off_usize)
        .map_err(|_| NpkgError::PackValidation("payload_off overflow".into()))?;
    let payload_len = u64::try_from(elf_bytes.len())
        .map_err(|_| NpkgError::PackValidation("payload_len overflow".into()))?;
    out.extend_from_slice(elf_bytes);

    let (witness_off, witness_len) = if witness_slice.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(witness_slice);
        (
            u64::try_from(off)
                .map_err(|_| NpkgError::PackValidation("witness_off overflow".into()))?,
            u64::try_from(witness_slice.len())
                .map_err(|_| NpkgError::PackValidation("witness_len overflow".into()))?,
        )
    };

    let (approval_off, approval_len) = if approval_slice.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(approval_slice);
        (
            u64::try_from(off)
                .map_err(|_| NpkgError::PackValidation("approval_off overflow".into()))?,
            u64::try_from(approval_slice.len())
                .map_err(|_| NpkgError::PackValidation("approval_len overflow".into()))?,
        )
    };

    let total_file_len = u64::try_from(out.len())
        .map_err(|_| NpkgError::PackValidation("total_file_len overflow".into()))?;

    let mut flags = FLAG_HAS_EXEC_TEXT;
    flags |= match extracted.kind {
        ElfKind::Exec => FLAG_ELF_EXEC,
        ElfKind::Dyn => FLAG_ELF_DYN,
    };
    if !witness_slice.is_empty() {
        flags |= FLAG_HAS_WITNESS;
    }
    if !approval_slice.is_empty() {
        flags |= FLAG_HAS_APPROVAL;
    }

    let symtab_blake3 = *blake3::hash(&symtab_bytes).as_bytes();
    let metadata_blake3 = *blake3::hash(&metadata_bytes).as_bytes();
    let payload_blake3 = *blake3::hash(elf_bytes).as_bytes();
    let exec_text_blake3 = *blake3::hash(&extracted.exec_text).as_bytes();
    let witness_blake3 = *blake3::hash(witness_slice).as_bytes();
    let approval_blake3 = *blake3::hash(approval_slice).as_bytes();

    let mut header = NpkgHeader {
        magic: NPKG_MAGIC,
        version: NPKG_VERSION,
        flags,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: payload_blake3,
        symtab_off,
        symtab_count,
        symtab_entry_size: u32::try_from(NPKG_SYMTAB_ENTRY_SIZE).unwrap_or(128),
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
        reserved_zero: 0,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        padding_zero: [0u8; 32],
        header_blake3: [0u8; 32],
    };

    let pre_hash_bytes = encode_header(&header);
    header.header_blake3 = *blake3::hash(&pre_hash_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    let final_header_bytes = encode_header(&header);
    out[0..NPKG_HEADER_SIZE].copy_from_slice(&final_header_bytes);

    let verified = parse_and_verify_npkg_integrity(&out)?;
    Ok((out, verified))
}

fn checked_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], NpkgError> {
    if len == 0 {
        if off != 0 {
            return Err(NpkgError::SectionOutOfBounds { name });
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| NpkgError::SectionOutOfBounds { name })?;
    let sz = usize::try_from(len).map_err(|_| NpkgError::SectionOutOfBounds { name })?;
    let end = start
        .checked_add(sz)
        .ok_or(NpkgError::SectionOutOfBounds { name })?;
    bytes
        .get(start..end)
        .ok_or(NpkgError::SectionOutOfBounds { name })
}

/// Strict fail-closed parser & BLAKE3 integrity verifier for `.npkg` containers.
/// Rejects bad magic, unknown flags, unaligned `payload`/`exec_text`, overlapping
/// regions, truncated or trailing bytes, non-zero padding bytes, or any 1-bit tamper
/// anywhere in header, symtab, metadata, exec_text, payload, witness, or approval.
pub fn parse_and_verify_npkg_integrity(bytes: &[u8]) -> Result<VerifiedNpkg, NpkgError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgError::TooShort { len: bytes.len() });
    }
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_FILE_BYTES {
        return Err(NpkgError::FileTooLarge { len: bytes.len() });
    }

    let header = decode_header(bytes)?;
    if header.magic != NPKG_MAGIC {
        return Err(NpkgError::BadMagic);
    }
    if header.version != NPKG_VERSION {
        return Err(NpkgError::UnsupportedVersion(header.version));
    }
    if (header.flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(NpkgError::UnknownFlags(header.flags));
    }
    if header.reserved_zero != 0 || header.padding_zero != [0u8; 32] {
        return Err(NpkgError::NonZeroReserved);
    }

    let has_exec_flag = (header.flags & FLAG_ELF_EXEC) != 0;
    let has_dyn_flag = (header.flags & FLAG_ELF_DYN) != 0;
    if has_exec_flag == has_dyn_flag {
        return Err(NpkgError::InconsistentFlags(
            "exactly one of FLAG_ELF_EXEC or FLAG_ELF_DYN must be set",
        ));
    }

    if header.total_file_len != u64::try_from(bytes.len()).unwrap_or(u64::MAX) {
        return Err(NpkgError::LengthMismatch {
            expected: header.total_file_len,
            actual: bytes.len(),
        });
    }

    let expected_header_hash = *blake3::hash(&bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    if header.header_blake3 != expected_header_hash {
        return Err(NpkgError::HeaderHashMismatch);
    }

    if usize::try_from(header.symtab_entry_size).unwrap_or(0) != NPKG_SYMTAB_ENTRY_SIZE {
        return Err(NpkgError::BadSymtabEntrySize(header.symtab_entry_size));
    }
    if header.symtab_count > NPKG_MAX_SYMBOLS {
        return Err(NpkgError::TooManySymbols(header.symtab_count));
    }
    if header.metadata_len == 0 || header.metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgError::SectionOutOfBounds { name: "metadata" });
    }
    if header.payload_len == 0 {
        return Err(NpkgError::SectionOutOfBounds { name: "payload" });
    }
    if header.payload_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgError::UnalignedSection {
            name: "payload",
            offset: header.payload_off,
        });
    }

    let flag_has_exec = (header.flags & FLAG_HAS_EXEC_TEXT) != 0;
    if flag_has_exec != (header.exec_text_len > 0) {
        return Err(NpkgError::InconsistentFlags(
            "FLAG_HAS_EXEC_TEXT disagrees with exec_text_len",
        ));
    }
    if header.exec_text_len > 0 && header.exec_text_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgError::UnalignedSection {
            name: "exec_text",
            offset: header.exec_text_off,
        });
    }

    let flag_has_witness = (header.flags & FLAG_HAS_WITNESS) != 0;
    if flag_has_witness != (header.witness_len > 0) {
        return Err(NpkgError::InconsistentFlags(
            "FLAG_HAS_WITNESS disagrees with witness_len",
        ));
    }
    let flag_has_approval = (header.flags & FLAG_HAS_APPROVAL) != 0;
    if flag_has_approval != (header.approval_len > 0) {
        return Err(NpkgError::InconsistentFlags(
            "FLAG_HAS_APPROVAL disagrees with approval_len",
        ));
    }

    let symtab_len = u64::from(header.symtab_count)
        .checked_mul(u64::from(header.symtab_entry_size))
        .ok_or(NpkgError::SectionOutOfBounds { name: "symtab" })?;

    let symtab_slice = checked_slice(bytes, header.symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(bytes, header.metadata_off, header.metadata_len, "metadata")?;
    let exec_text_slice =
        checked_slice(bytes, header.exec_text_off, header.exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(bytes, header.payload_off, header.payload_len, "payload")?;
    let witness_slice = checked_slice(bytes, header.witness_off, header.witness_len, "witness")?;
    let approval_slice = checked_slice(bytes, header.approval_off, header.approval_len, "approval")?;

    // Check pairwise non-overlap of all active regions and zero-only gap bytes.
    let mut regions: Vec<(usize, usize, &'static str)> = vec![(0, NPKG_HEADER_SIZE, "header")];
    let candidates = [
        (header.symtab_off, symtab_len, "symtab"),
        (header.metadata_off, header.metadata_len, "metadata"),
        (header.exec_text_off, header.exec_text_len, "exec_text"),
        (header.payload_off, header.payload_len, "payload"),
        (header.witness_off, header.witness_len, "witness"),
        (header.approval_off, header.approval_len, "approval"),
    ];
    for (off, len, name) in candidates {
        if len > 0 {
            let start = usize::try_from(off).map_err(|_| NpkgError::SectionOutOfBounds { name })?;
            let sz = usize::try_from(len).map_err(|_| NpkgError::SectionOutOfBounds { name })?;
            let end = start
                .checked_add(sz)
                .ok_or(NpkgError::SectionOutOfBounds { name })?;
            regions.push((start, end, name));
        }
    }
    regions.sort_by_key(|&(start, end, _)| (start, end));

    let mut cursor: usize = 0;
    let mut prev_name: &'static str = "start";
    for &(start, end, name) in &regions {
        if start < cursor {
            return Err(NpkgError::OverlappingRegions {
                first: prev_name,
                second: name,
            });
        }
        for (rel, &b) in bytes[cursor..start].iter().enumerate() {
            if b != 0 {
                return Err(NpkgError::NonZeroPaddingByte {
                    offset: cursor + rel,
                    value: b,
                });
            }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in bytes[cursor..].iter().enumerate() {
        if b != 0 {
            return Err(NpkgError::NonZeroPaddingByte {
                offset: cursor + rel,
                value: b,
            });
        }
    }

    // Verify all section BLAKE3 hashes.
    if *blake3::hash(symtab_slice).as_bytes() != header.symtab_blake3 {
        return Err(NpkgError::SectionHashMismatch("symtab"));
    }
    if *blake3::hash(metadata_slice).as_bytes() != header.metadata_blake3 {
        return Err(NpkgError::SectionHashMismatch("metadata"));
    }
    if *blake3::hash(exec_text_slice).as_bytes() != header.exec_text_blake3 {
        return Err(NpkgError::SectionHashMismatch("exec_text"));
    }
    let computed_payload_hash = *blake3::hash(payload_slice).as_bytes();
    if computed_payload_hash != header.payload_blake3 {
        return Err(NpkgError::SectionHashMismatch("payload"));
    }
    if header.artifact_blake3 != header.payload_blake3 {
        return Err(NpkgError::ArtifactHashMismatch);
    }
    if *blake3::hash(witness_slice).as_bytes() != header.witness_blake3 {
        return Err(NpkgError::SectionHashMismatch("witness"));
    }
    if *blake3::hash(approval_slice).as_bytes() != header.approval_blake3 {
        return Err(NpkgError::SectionHashMismatch("approval"));
    }

    let symbols = decode_symtab(symtab_slice, header.symtab_count, header.exec_text_len)?;

    let metadata: NpkgMetadata = serde_json::from_slice(metadata_slice)
        .map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))?;
    if decode_hex_32("metadata.spec_id", &metadata.spec_id)? != header.spec_id {
        return Err(NpkgError::MetadataIdMismatch("spec_id"));
    }
    if decode_hex_32("metadata.contract_id", &metadata.contract_id)? != header.contract_id {
        return Err(NpkgError::MetadataIdMismatch("contract_id"));
    }
    if decode_hex_32("metadata.abi_id", &metadata.abi_id)? != header.abi_id {
        return Err(NpkgError::MetadataIdMismatch("abi_id"));
    }

    Ok(VerifiedNpkg {
        header,
        symbols,
        metadata,
        metadata_bytes: metadata_slice.to_vec(),
        exec_text: exec_text_slice.to_vec(),
        payload: payload_slice.to_vec(),
        witness: witness_slice.to_vec(),
        approval: approval_slice.to_vec(),
    })
}
