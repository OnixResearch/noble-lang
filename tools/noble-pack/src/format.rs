use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use serde::{Deserialize, Serialize};

use crate::elf::{extract_elf64_exec, ElfError, ElfKind};
use crate::isa::{HostIsaCaps, IsaProfile, TargetArch, WASM_BINARY_MAGIC};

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
pub const NPKG_MAX_ISA_SLICES: usize = 16;

pub const NPKG_FAT_METADATA_SCHEMA: &str = "npkg-fat-metadata/v1";
pub const NOBLE_RECIPE_SCHEMA_V1: &str = "noble-recipe/v1";
pub const NOBLE_RECIPE_DIGEST_DOMAIN_V1: &str = "noble-recipe-digest/v1";
pub const NPKG_RECIPE_PROVENANCE_SCHEMA_V1: &str = "noble-npkg-recipe-provenance/v1";
pub const NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1: &str = "noble-npkg-recipe-provenance-digest/v1";
pub const NPKG_COMPACT_WITNESS_SCHEMA_V1: &str = "noble-npkg-compact-witness/v1";
pub const NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1: &str = "noble-npkg-compact-witness-digest/v1";
pub const NPKG_MAX_RECIPE_PROVENANCE_BYTES: usize = 1024 * 1024;
pub const NPKG_MAX_RECIPE_RULE_HASHES: usize = 128;
pub const NPKG_MAX_RECIPE_PARAMS_JSON_BYTES: usize = 16_384;
pub const NPKG_MAX_COMPACT_WITNESS_BYTES: usize = 65_536;
pub const NPKG_MAX_COMPACT_WITNESS_CHUNKS: u64 = 512;
pub const NPKG_MAX_COMPACT_REWRITE_RULES: usize = 128;
pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = *b"NFAT\x01\x00\x00\x00";
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16;
pub const NFAT_SLICE_RECORD_SIZE: usize = 64;
/// Explicit non-certificate distribution: the package carries bytes and identities, not a
/// theorem. This is the only evidence class the packer itself can honestly name.
pub const AUTHENTICATED_BYTES_TIER: &str = "AUTHENTICATED_BYTES";
/// Evidence a [`VerifiedNpkg`] actually carries: complete container integrity. The packer does
/// not authenticate against a key or a pin, so it cannot claim `AUTHENTICATED_BYTES` itself.
pub const CONTAINER_INTEGRITY_ONLY_EVIDENCE: &str = "CONTAINER_INTEGRITY_ONLY";
/// Verification-tier strings a producer may declare in metadata. They are declarations only;
/// the loader and verifier never promote them to evidence.
pub const DECLARABLE_VERIFICATION_TIERS: [&str; 5] = [
    AUTHENTICATED_BYTES_TIER,
    "T1_NATIVE_BYTES",
    "T1_RTL_HARDWARE",
    "T2_PORTABLE_BYTECODE",
    "T3_ACCEL_IR",
];

pub const FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const FLAG_ELF_EXEC: u32 = 1 << 3;
pub const FLAG_ELF_DYN: u32 = 1 << 4;
pub const FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
pub const KNOWN_FLAGS_MASK: u32 = FLAG_HAS_EXEC_TEXT
    | FLAG_HAS_WITNESS
    | FLAG_HAS_APPROVAL
    | FLAG_ELF_EXEC
    | FLAG_ELF_DYN
    | FLAG_FAT_MULTI_ISA;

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
    /// BLAKE3 recomputed from the actual `exec_text` bytes at `[offset..offset+size)`.
    pub text_blake3: String,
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
    /// Optional per-symbol tier declaration. Untrusted; never raises the evidence class.
    #[serde(default)]
    pub verification_tier: Option<String>,
    /// Optional producer-declared evidence scope string (untrusted).
    #[serde(default)]
    pub evidence_scope: Option<String>,
    /// Only `None`/`Some(false)` is accepted: this format carries no consumer proof, so a
    /// self-declared semantic admission cannot be substantiated.
    #[serde(default)]
    pub semantic_admission: Option<bool>,
}

/// Per-ISA verified slice descriptor inside a multi-ISA fat `.npkg` metadata block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NpkgIsaSlice {
    pub isa_profile: IsaProfile,
    pub target_arch: TargetArch,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_blake3: String,
    pub exec_offset: u64,
    pub size_bytes: u64,
    pub payload_offset: u64,
    pub payload_size_bytes: u64,
    pub stack_bound_bytes: u32,
    pub verification_tier: String,
    pub symbols: Vec<NpkgMetadataSymbol>,
}

/// Private-constructor verified ISA slice view minted solely by [`parse_and_verify_npkg_integrity`].
/// Intentionally does NOT derive `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifiedIsaSlice {
    isa_profile: IsaProfile,
    target_arch: TargetArch,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_blake3: [u8; 32],
    exec_offset: u64,
    size_bytes: u64,
    payload_offset: u64,
    payload_size_bytes: u64,
    stack_bound_bytes: u32,
    declared_verification_tier: String,
    span_coverage: Option<VerifiedNpkgSpanCoverage>,
    symbols: Vec<NpkgSymbolEntry>,
}

/// Recomputed native symbol-span byte coverage for one verified ISA slice.
/// `unverified_bytes` is always `0` in a successfully verified package; `padding_bytes` is
/// bounded alignment padding and is deliberately reported apart from symbol bytes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSpanCoverage {
    exec_text_bytes: u64,
    symbol_bytes: u64,
    padding_bytes: u64,
    unverified_bytes: u64,
}

impl VerifiedNpkgSpanCoverage {
    pub const fn exec_text_bytes(&self) -> u64 {
        self.exec_text_bytes
    }

    pub const fn symbol_bytes(&self) -> u64 {
        self.symbol_bytes
    }

    pub const fn padding_bytes(&self) -> u64 {
        self.padding_bytes
    }

    pub const fn unverified_bytes(&self) -> u64 {
        self.unverified_bytes
    }

    pub const fn complete(&self) -> bool {
        self.unverified_bytes == 0
    }
}

impl VerifiedIsaSlice {
    pub const fn isa_profile(&self) -> IsaProfile {
        self.isa_profile
    }

    pub const fn target_arch(&self) -> TargetArch {
        self.target_arch
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn exec_blake3(&self) -> &[u8; 32] {
        &self.exec_blake3
    }

    pub const fn exec_offset(&self) -> u64 {
        self.exec_offset
    }

    pub const fn size_bytes(&self) -> u64 {
        self.size_bytes
    }

    pub const fn payload_offset(&self) -> u64 {
        self.payload_offset
    }

    pub const fn payload_size_bytes(&self) -> u64 {
        self.payload_size_bytes
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    /// Producer-declared tier. Untrusted metadata; never raises the evidence class.
    pub fn declared_verification_tier(&self) -> &str {
        &self.declared_verification_tier
    }

    /// Recomputed symbol-span coverage for a native slice; `None` for wasm32.
    pub fn span_coverage(&self) -> Option<&VerifiedNpkgSpanCoverage> {
        self.span_coverage.as_ref()
    }

    pub fn symbols(&self) -> &[NpkgSymbolEntry] {
        &self.symbols
    }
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
    /// Optional producer-declared evidence scope string (untrusted).
    #[serde(default)]
    pub evidence_scope: Option<String>,
    /// Only `None`/`Some(false)` is accepted.
    #[serde(default)]
    pub semantic_admission: Option<bool>,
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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub isa_slices: Vec<NpkgIsaSlice>,
    /// Optional embedded `noble-npkg-recipe-provenance/v1` derivation provenance JSON.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub recipe_provenance: Option<serde_json::Value>,
}

fn default_verification_tier() -> String {
    AUTHENTICATED_BYTES_TIER.to_string()
}

fn default_isa() -> String {
    "x86_64".to_string()
}

/// Closed wire-magic discriminator shared internally by `.npkg` v1 and `.unpkg` v1 structural
/// container layout. Never exposed as a raw `[u8; 8]` parameter to external callers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ContainerWireMagic {
    NpkgV1,
    UnpkgV1,
}

impl ContainerWireMagic {
    pub(crate) const fn magic(self) -> [u8; 8] {
        match self {
            Self::NpkgV1 => NPKG_MAGIC,
            Self::UnpkgV1 => crate::unpkg::UNPKG_MAGIC,
        }
    }

    pub(crate) const fn version(self) -> u32 {
        match self {
            Self::NpkgV1 => NPKG_VERSION,
            Self::UnpkgV1 => crate::unpkg::UNPKG_VERSION,
        }
    }
}

/// Crate-private verified container parts shared internally between [`VerifiedNpkg`] and
/// [`crate::unpkg::VerifiedUnpkgIntegrity`]. Neither public type implements `From`/`Into` for
/// the other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ParsedContainerParts {
    pub(crate) header: NpkgHeader,
    pub(crate) symbols: Vec<NpkgSymbolEntry>,
    pub(crate) isa_slices: Vec<VerifiedIsaSlice>,
    pub(crate) metadata: NpkgMetadata,
    pub(crate) metadata_bytes: Vec<u8>,
    pub(crate) exec_text: Vec<u8>,
    pub(crate) payload: Vec<u8>,
    pub(crate) witness: Vec<u8>,
    pub(crate) approval: Vec<u8>,
}

/// Private-constructor proof of complete container BLAKE3 & structural integrity.
/// Intentionally does NOT derive `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedNpkg {
    header: NpkgHeader,
    symbols: Vec<NpkgSymbolEntry>,
    isa_slices: Vec<VerifiedIsaSlice>,
    metadata: NpkgMetadata,
    metadata_bytes: Vec<u8>,
    exec_text: Vec<u8>,
    payload: Vec<u8>,
    witness: Vec<u8>,
    approval: Vec<u8>,
}

impl VerifiedNpkg {
    fn from_parts(parts: ParsedContainerParts) -> Self {
        let ParsedContainerParts {
            header,
            symbols,
            isa_slices,
            metadata,
            metadata_bytes,
            exec_text,
            payload,
            witness,
            approval,
        } = parts;
        Self {
            header,
            symbols,
            isa_slices,
            metadata,
            metadata_bytes,
            exec_text,
            payload,
            witness,
            approval,
        }
    }
    /// Evidence this parsed container actually carries. The packer's parser checks structural
    /// and BLAKE3 integrity only; it does not authenticate a key or a consumer pin.
    pub const fn evidence_depth(&self) -> &'static str {
        CONTAINER_INTEGRITY_ONLY_EVIDENCE
    }

    /// Producer-declared metadata tier. Untrusted; never evidence.
    pub fn declared_verification_tier(&self) -> &str {
        &self.metadata.verification_tier
    }

    pub fn header(&self) -> &NpkgHeader {
        &self.header
    }

    pub fn symbols(&self) -> &[NpkgSymbolEntry] {
        &self.symbols
    }

    pub fn isa_slices(&self) -> &[VerifiedIsaSlice] {
        &self.isa_slices
    }

    pub const fn is_fat_multi_isa(&self) -> bool {
        (self.header.flags & FLAG_FAT_MULTI_ISA) != 0
    }

    /// Deterministically selects the highest-priority verified ISA slice compatible with
    /// `host_caps`, or fails closed with [`NpkgError::NoCompatibleIsa`] (`E_NPKG_NO_COMPATIBLE_ISA`).
    pub fn select_best_isa_slice(
        &self,
        host_caps: HostIsaCaps,
    ) -> Result<&VerifiedIsaSlice, NpkgError> {
        let mut best: Option<&VerifiedIsaSlice> = None;
        for slice in &self.isa_slices {
            if host_caps.supports(slice.isa_profile) {
                let replace = match best {
                    None => true,
                    Some(cur) => {
                        slice.isa_profile.priority_rank() > cur.isa_profile.priority_rank()
                    }
                };
                if replace {
                    best = Some(slice);
                }
            }
        }
        best.ok_or_else(|| NpkgError::NoCompatibleIsa {
            host_arch: host_caps.arch,
            available: self
                .isa_slices
                .iter()
                .map(|s| s.isa_profile.as_str().to_string())
                .collect(),
        })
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
    TooShort {
        len: usize,
    },
    FileTooLarge {
        len: usize,
    },
    BadMagic,
    UnpkgNotNpkg,
    UnsupportedVersion(u32),
    UnknownFlags(u32),
    InconsistentFlags(&'static str),
    NonZeroReserved,
    LengthMismatch {
        expected: u64,
        actual: usize,
    },
    HeaderHashMismatch,
    BadSymtabEntrySize(u32),
    TooManySymbols(u32),
    UnalignedSection {
        name: &'static str,
        offset: u64,
    },
    SectionOutOfBounds {
        name: &'static str,
    },
    OverlappingRegions {
        first: &'static str,
        second: &'static str,
    },
    NonZeroPaddingByte {
        offset: usize,
        value: u8,
    },
    SectionHashMismatch(&'static str),
    ArtifactHashMismatch,
    BadSymbolEntry {
        index: usize,
        reason: String,
    },
    DuplicateSymbol(String),
    InvalidMetadataJson(String),
    MetadataIdMismatch(&'static str),
    InvalidHexHash {
        field: &'static str,
        detail: String,
    },
    ElfParse(ElfError),
    PackValidation(String),
    DuplicateIsaProfile(IsaProfile),
    SliceSpecIdMismatch {
        isa: IsaProfile,
    },
    SliceContractIdMismatch {
        isa: IsaProfile,
    },
    SliceArchMismatch {
        isa: IsaProfile,
        detail: String,
    },
    SliceHashMismatch {
        isa: IsaProfile,
        section: &'static str,
    },
    InvalidFatPayload(String),
    UnknownIsaProfile(String),
    UnsupportedVerificationTier(String),
    UnverifiedExecBytes(String),
    NoCompatibleIsa {
        host_arch: TargetArch,
        available: Vec<String>,
    },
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
            Self::UnpkgNotNpkg => write!(
                f,
                "E_UNPKG_NOT_NPKG: input has unverified .unpkg magic UNPK\\x01\\x00\\x00\\x00; refusing to treat .unpkg as .npkg (use inspect-unpkg for .unpkg)"
            ),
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
            Self::DuplicateIsaProfile(isa) => {
                write!(f, "E_NPKG_DUPLICATE_ISA_PROFILE: duplicate ISA slice `{isa}`")
            }
            Self::SliceSpecIdMismatch { isa } => write!(
                f,
                "E_NPKG_SLICE_SPEC_ID_MISMATCH: ISA slice `{isa}` spec_id disagrees with canonical bundle spec_id"
            ),
            Self::SliceContractIdMismatch { isa } => write!(
                f,
                "E_NPKG_SLICE_CONTRACT_ID_MISMATCH: ISA slice `{isa}` contract_id disagrees with canonical bundle contract_id"
            ),
            Self::SliceArchMismatch { isa, detail } => {
                write!(f, "E_NPKG_SLICE_ARCH_MISMATCH({isa}): {detail}")
            }
            Self::SliceHashMismatch { isa, section } => {
                write!(f, "E_NPKG_SLICE_HASH_MISMATCH({isa}): BLAKE3 mismatch in {section}")
            }
            Self::InvalidFatPayload(msg) => write!(f, "E_NPKG_INVALID_FAT_PAYLOAD: {msg}"),
            Self::UnknownIsaProfile(raw) => {
                write!(f, "E_NPKG_UNKNOWN_ISA_PROFILE: unsupported ISA profile `{raw}`")
            }
            Self::UnsupportedVerificationTier(raw) => write!(
                f,
                "E_NPKG_UNSUPPORTED_VERIFICATION_TIER: `{raw}` is not a declarable tier (expected one of {DECLARABLE_VERIFICATION_TIERS:?})"
            ),
            Self::UnverifiedExecBytes(detail) => {
                write!(f, "E_NPKG_UNVERIFIED_EXEC_BYTES: {detail}")
            }
            Self::NoCompatibleIsa {
                host_arch,
                available,
            } => write!(
                f,
                "E_NPKG_NO_COMPATIBLE_ISA: no verified ISA slice compatible with host arch `{host_arch}` (available: [{}])",
                available.join(", ")
            ),
        }
    }
}

impl core::error::Error for NpkgError {}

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
    core::str::from_utf8(&slice[0..first_nul])
        .map(ToOwned::to_owned)
        .map_err(|e| format!("{field} invalid UTF-8: {e}"))
}

fn decode_symtab(
    bytes: &[u8],
    count: u32,
    exec_text_len: u64,
    is_fat_multi_isa: bool,
) -> Result<Vec<NpkgSymbolEntry>, NpkgError> {
    let expected_len = usize::try_from(count)
        .ok()
        .and_then(|c| c.checked_mul(NPKG_SYMTAB_ENTRY_SIZE))
        .ok_or(NpkgError::TooManySymbols(count))?;
    if bytes.len() != expected_len {
        return Err(NpkgError::SectionOutOfBounds { name: "symtab" });
    }
    let count_usize = usize::try_from(count).map_err(|_| NpkgError::TooManySymbols(count))?;
    let mut out = Vec::with_capacity(count_usize);
    let mut seen_v1 = BTreeSet::new();
    let mut seen_fat = BTreeSet::new();
    for idx in 0..count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &bytes[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded_str(&entry[0..64], "name")
            .map_err(|reason| NpkgError::BadSymbolEntry { index: idx, reason })?;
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
        if is_fat_multi_isa {
            if IsaProfile::parse_strict(&isa).is_none() {
                return Err(NpkgError::UnknownIsaProfile(isa));
            }
            if !seen_fat.insert((name.clone(), isa.clone())) {
                return Err(NpkgError::DuplicateSymbol(format!("{name}@{isa}")));
            }
        } else if !seen_v1.insert(name.clone()) {
            return Err(NpkgError::DuplicateSymbol(name));
        }
        out.push(NpkgSymbolEntry {
            name,
            offset,
            size,
            stack_bound,
            isa,
            text_blake3: String::new(),
        });
    }
    Ok(out)
}

fn validate_declarable_verification_tier(raw: &str) -> Result<(), NpkgError> {
    if DECLARABLE_VERIFICATION_TIERS.contains(&raw) {
        Ok(())
    } else {
        Err(NpkgError::UnsupportedVerificationTier(raw.to_string()))
    }
}

fn reject_self_declared_admission(field: &str, value: Option<bool>) -> Result<(), NpkgError> {
    if value == Some(true) {
        return Err(NpkgError::PackValidation(format!(
            "E_NPKG_SELF_DECLARED_ADMISSION: {field}=true is unsubstantiated; this format carries \
             authenticated bytes, not a consumer proof"
        )));
    }
    Ok(())
}

const MAX_EXEC_GAP_PADDING_BYTES: usize = 63;
const X86_64_INT3: u8 = 0xCC;
const X86_64_NOP: u8 = 0x90;
const ARM64_NOP_BYTES: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
const RV64_NOP_BYTES: [u8; 4] = [0x13, 0x00, 0x00, 0x00];

fn is_valid_alignment_padding(arch: TargetArch, gap: &[u8]) -> bool {
    if gap.is_empty() {
        return true;
    }
    if gap.len() > MAX_EXEC_GAP_PADDING_BYTES {
        return false;
    }
    match arch {
        TargetArch::X86_64 => gap.iter().all(|&b| b == X86_64_INT3 || b == X86_64_NOP),
        TargetArch::Aarch64 => {
            gap.len().is_multiple_of(4) && gap.chunks_exact(4).all(|c| c == ARM64_NOP_BYTES)
        }
        TargetArch::Riscv64 => {
            gap.len().is_multiple_of(4) && gap.chunks_exact(4).all(|c| c == RV64_NOP_BYTES)
        }
        TargetArch::Wasm32 => true,
    }
}

fn symbol_text_blake3(exec_text: &[u8], sym: &NpkgSymbolEntry) -> Result<String, NpkgError> {
    let start = usize::try_from(sym.offset).map_err(|_| NpkgError::BadSymbolEntry {
        index: 0,
        reason: "offset overflow".into(),
    })?;
    let len = usize::try_from(sym.size).map_err(|_| NpkgError::BadSymbolEntry {
        index: 0,
        reason: "size overflow".into(),
    })?;
    let end = start
        .checked_add(len)
        .ok_or_else(|| NpkgError::BadSymbolEntry {
            index: 0,
            reason: "span overflow".into(),
        })?;
    let body = exec_text
        .get(start..end)
        .ok_or_else(|| NpkgError::BadSymbolEntry {
            index: 0,
            reason: format!("symbol `{}` span is outside exec_text", sym.name),
        })?;
    Ok(hex_encode(blake3::hash(body).as_bytes()))
}

/// Recomputes the byte coverage of `exec_slice` by `syms` whose `offset` values are absolute
/// positions in the container's `exec_text` (`slice_exec_base` is where this slice starts).
///
/// Every non-symbol byte must be bounded architecture-specific alignment padding, so a package
/// can never carry executable bytes that no symbol span accounts for.
fn compute_native_span_coverage(
    arch: TargetArch,
    exec_slice: &[u8],
    slice_exec_base: u64,
    syms: &[NpkgSymbolEntry],
) -> Result<VerifiedNpkgSpanCoverage, NpkgError> {
    if syms.is_empty() {
        return Err(NpkgError::UnverifiedExecBytes(
            "native slice contains executable bytes with zero symbols".into(),
        ));
    }
    let mut spans: Vec<(usize, usize)> = Vec::with_capacity(syms.len());
    for sym in syms {
        let rel_u64 = u64::from(sym.offset)
            .checked_sub(slice_exec_base)
            .ok_or_else(|| NpkgError::BadSymbolEntry {
                index: 0,
                reason: format!("symbol `{}` offset < slice exec base", sym.name),
            })?;
        let rel = usize::try_from(rel_u64).map_err(|_| NpkgError::BadSymbolEntry {
            index: 0,
            reason: "symbol offset overflow".into(),
        })?;
        let len = usize::try_from(sym.size).map_err(|_| NpkgError::BadSymbolEntry {
            index: 0,
            reason: "symbol size overflow".into(),
        })?;
        let end = rel
            .checked_add(len)
            .filter(|&e| e <= exec_slice.len())
            .ok_or_else(|| NpkgError::BadSymbolEntry {
                index: 0,
                reason: format!("symbol `{}` span exceeds slice exec_text", sym.name),
            })?;
        spans.push((rel, end));
    }
    spans.sort_by_key(|&(s, e)| (s, e));
    let mut cursor: usize = 0;
    let mut symbol_bytes: u64 = 0;
    for &(start, end) in &spans {
        if start < cursor {
            return Err(NpkgError::BadSymbolEntry {
                index: 0,
                reason: "overlapping symbol spans inside exec_text".into(),
            });
        }
        if !is_valid_alignment_padding(arch, &exec_slice[cursor..start]) {
            return Err(NpkgError::UnverifiedExecBytes(format!(
                "unverified executable bytes in gap [{cursor}..{start}) (must be <= \
                 {MAX_EXEC_GAP_PADDING_BYTES} B alignment padding)"
            )));
        }
        symbol_bytes = symbol_bytes
            .saturating_add(u64::try_from(end.saturating_sub(start)).unwrap_or(u64::MAX));
        cursor = end;
    }
    if !is_valid_alignment_padding(arch, &exec_slice[cursor..]) {
        return Err(NpkgError::UnverifiedExecBytes(format!(
            "unverified trailing executable bytes [{cursor}..{}) (must be <= \
             {MAX_EXEC_GAP_PADDING_BYTES} B alignment padding)",
            exec_slice.len()
        )));
    }
    let exec_text_bytes = u64::try_from(exec_slice.len()).unwrap_or(u64::MAX);
    Ok(VerifiedNpkgSpanCoverage {
        exec_text_bytes,
        symbol_bytes,
        padding_bytes: exec_text_bytes.saturating_sub(symbol_bytes),
        unverified_bytes: 0,
    })
}

fn validate_declared_symbol_metadata(
    exec_text: &[u8],
    slice_exec_base: u64,
    text_vaddr: u64,
    declared: &NpkgMetadataSymbol,
    actual: &NpkgSymbolEntry,
) -> Result<(), NpkgError> {
    if let Some(declared_artifact) = &declared.artifact_blake3 {
        let expected = decode_hex_32("symbol.artifact_blake3", declared_artifact)?;
        let actual_digest = symbol_text_blake3(exec_text, actual)?;
        let actual_bytes = decode_hex_32("symbol.text_blake3", &actual_digest)?;
        if actual_bytes != expected {
            return Err(NpkgError::BadSymbolEntry {
                index: 0,
                reason: format!(
                    "symbol `{}` metadata artifact_blake3 disagrees with its actual executable bytes",
                    actual.name
                ),
            });
        }
    }
    if let Some(declared_vaddr) = declared.vaddr {
        let rel = u64::from(actual.offset)
            .checked_sub(slice_exec_base)
            .ok_or_else(|| NpkgError::BadSymbolEntry {
                index: 0,
                reason: format!("symbol `{}` offset < slice exec base", actual.name),
            })?;
        let expected_vaddr =
            text_vaddr
                .checked_add(rel)
                .ok_or_else(|| NpkgError::BadSymbolEntry {
                    index: 0,
                    reason: "symbol vaddr overflow".into(),
                })?;
        if declared_vaddr != expected_vaddr {
            return Err(NpkgError::BadSymbolEntry {
                index: 0,
                reason: format!(
                    "symbol `{}` metadata vaddr {declared_vaddr:#x} disagrees with its actual \
                     loaded address {expected_vaddr:#x}",
                    actual.name
                ),
            });
        }
    }
    Ok(())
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
    let (bytes, parts) = pack_container_raw(inputs, ContainerWireMagic::NpkgV1)?;
    Ok((bytes, VerifiedNpkg::from_parts(parts)))
}

pub(crate) fn pack_container_raw(
    inputs: PackInputs<'_>,
    wire_magic: ContainerWireMagic,
) -> Result<(Vec<u8>, ParsedContainerParts), NpkgError> {
    let PackInputs {
        elf_bytes,
        mut metadata,
        witness_bytes,
        approval_bytes,
    } = inputs;

    let extracted = extract_elf64_exec(elf_bytes)?;
    validate_declarable_verification_tier(&metadata.verification_tier)?;
    reject_self_declared_admission("metadata.semantic_admission", metadata.semantic_admission)?;
    if let Some(ref prov) = metadata.recipe_provenance {
        validate_recipe_provenance_value(prov, true)?;
    }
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
        if let Some(tier) = &sym.verification_tier {
            validate_declarable_verification_tier(tier)?;
        }
        reject_self_declared_admission(
            &format!("symbols.{}.semantic_admission", sym.name),
            sym.semantic_admission,
        )?;
        if !seen_names.insert(sym.name.clone()) {
            return Err(NpkgError::DuplicateSymbol(sym.name.clone()));
        }
        let rel_offset: u32 = match (sym.exec_offset, sym.vaddr) {
            (Some(off), Some(va)) => {
                let expected = extracted
                    .text_vaddr
                    .checked_add(u64::from(off))
                    .ok_or_else(|| NpkgError::PackValidation("symbol vaddr overflow".into()))?;
                if va != expected {
                    return Err(NpkgError::PackValidation(format!(
                        "symbol `{}` vaddr 0x{va:x} disagrees with exec_offset {off} \
                         (expected 0x{expected:x})",
                        sym.name
                    )));
                }
                off
            }
            (Some(off), None) => off,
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
        if let Some(declared_artifact) = &sym.artifact_blake3 {
            let expected = decode_hex_32("symbol.artifact_blake3", declared_artifact)?;
            let start = usize::try_from(rel_offset)
                .map_err(|_| NpkgError::PackValidation("symbol offset overflow".into()))?;
            let len = usize::try_from(sym.size_bytes)
                .map_err(|_| NpkgError::PackValidation("symbol size overflow".into()))?;
            let end = start
                .checked_add(len)
                .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
            let body = extracted.exec_text.get(start..end).ok_or_else(|| {
                NpkgError::PackValidation(format!(
                    "symbol `{}` span is outside exec_text",
                    sym.name
                ))
            })?;
            if *blake3::hash(body).as_bytes() != expected {
                return Err(NpkgError::PackValidation(format!(
                    "symbol `{}` artifact_blake3 disagrees with its actual executable bytes",
                    sym.name
                )));
            }
        }
        let body_start = usize::try_from(rel_offset)
            .map_err(|_| NpkgError::PackValidation("symbol offset overflow".into()))?;
        let body_end = body_start
            .checked_add(
                usize::try_from(sym.size_bytes)
                    .map_err(|_| NpkgError::PackValidation("symbol size overflow".into()))?,
            )
            .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
        let text_blake3 =
            hex_encode(blake3::hash(&extracted.exec_text[body_start..body_end]).as_bytes());
        sym_entries.push(NpkgSymbolEntry {
            name: sym.name.clone(),
            offset: rel_offset,
            size: sym.size_bytes,
            stack_bound: sym.stack_bound_bytes,
            isa: sym.isa_required.clone(),
            text_blake3,
        });
    }
    if metadata.max_stack_bound_bytes.is_none() {
        metadata.max_stack_bound_bytes = Some(max_stack);
    }
    let profile = IsaProfile::parse_v1_compatible(&metadata.isa_required)
        .ok_or_else(|| NpkgError::UnknownIsaProfile(metadata.isa_required.clone()))?;
    let _coverage =
        compute_native_span_coverage(profile.target_arch(), &extracted.exec_text, 0, &sym_entries)?;

    let symtab_count =
        u32::try_from(sym_entries.len()).map_err(|_| NpkgError::TooManySymbols(u32::MAX))?;
    if symtab_count > NPKG_MAX_SYMBOLS {
        return Err(NpkgError::TooManySymbols(symtab_count));
    }

    let mut symtab_bytes = Vec::with_capacity(sym_entries.len() * NPKG_SYMTAB_ENTRY_SIZE);
    for entry in &sym_entries {
        symtab_bytes.extend_from_slice(&encode_symtab_entry(entry)?);
    }

    let metadata_bytes =
        serde_json::to_vec(&metadata).map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))?;
    if u64::try_from(metadata_bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgError::PackValidation(
            "metadata exceeds max limit".into(),
        ));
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
        magic: wire_magic.magic(),
        version: wire_magic.version(),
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

    let verified = parse_and_verify_container_raw(&out, wire_magic)?;
    Ok((out, verified))
}

/// One ISA slice input for [`pack_fat_npkg`].
#[derive(Debug, Clone)]
pub struct FatSliceInput<'a> {
    pub isa_profile: IsaProfile,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_bytes: &'a [u8],
    pub stack_bound_bytes: u32,
    pub verification_tier: Option<String>,
    pub symbols: Vec<NpkgMetadataSymbol>,
}

/// Inputs for packing a multi-ISA fat `.npkg` container sharing ONE canonical `spec_id`
/// and `contract_id` across all ISA slices (`x86_64-avx512vl`, `x86_64-avx2`, `x86_64-baseline`,
/// `aarch64-neon`, `wasm32`).
pub struct FatPackInputs<'a> {
    pub package_name: String,
    pub git_commit: Option<String>,
    pub evidence_scope: Option<String>,
    pub semantic_admission: Option<bool>,
    pub spec_id: String,
    pub contract_id: String,
    pub slices: Vec<FatSliceInput<'a>>,
    pub recipe_provenance: Option<serde_json::Value>,
    pub witness_bytes: Option<&'a [u8]>,
    pub approval_bytes: Option<&'a [u8]>,
}

type ValidatedSliceArtifact = (Vec<u8>, Option<ElfKind>, Option<u64>);

fn validate_slice_artifact(
    isa_profile: IsaProfile,
    artifact_bytes: &[u8],
) -> Result<ValidatedSliceArtifact, NpkgError> {
    match isa_profile.target_arch() {
        TargetArch::X86_64 | TargetArch::Aarch64 | TargetArch::Riscv64 => {
            let extracted = extract_elf64_exec(artifact_bytes)?;
            let expected_machine = isa_profile
                .target_arch()
                .expected_elf_machine()
                .ok_or_else(|| NpkgError::SliceArchMismatch {
                    isa: isa_profile,
                    detail: "missing expected ELF e_machine".into(),
                })?;
            if extracted.e_machine != expected_machine {
                return Err(NpkgError::SliceArchMismatch {
                    isa: isa_profile,
                    detail: format!(
                        "ELF e_machine {} != expected {} for {}",
                        extracted.e_machine,
                        expected_machine,
                        isa_profile.target_arch()
                    ),
                });
            }
            Ok((
                extracted.exec_text,
                Some(extracted.kind),
                Some(extracted.text_vaddr),
            ))
        }
        TargetArch::Wasm32 => {
            if artifact_bytes.len() < WASM_BINARY_MAGIC.len()
                || artifact_bytes[0..8] != WASM_BINARY_MAGIC
            {
                return Err(NpkgError::SliceArchMismatch {
                    isa: isa_profile,
                    detail: "wasm32 slice must start with \\0asm\\x01\\x00\\x00\\x00 magic".into(),
                });
            }
            Ok((artifact_bytes.to_vec(), None, None))
        }
    }
}

/// Packs multiple ISA-specific artifacts (`x86_64-avx512vl`, `x86_64-avx2`, `x86_64-baseline`,
/// `aarch64-neon`, `wasm32`) sharing ONE canonical `spec_id` and `contract_id` into a
/// single page-aligned multi-ISA fat `.npkg` container and immediately self-verifies it.
pub fn pack_fat_npkg(inputs: FatPackInputs<'_>) -> Result<(Vec<u8>, VerifiedNpkg), NpkgError> {
    let (bytes, parts) = pack_fat_container_raw(inputs, ContainerWireMagic::NpkgV1)?;
    Ok((bytes, VerifiedNpkg::from_parts(parts)))
}

pub(crate) fn pack_fat_container_raw(
    inputs: FatPackInputs<'_>,
    wire_magic: ContainerWireMagic,
) -> Result<(Vec<u8>, ParsedContainerParts), NpkgError> {
    let FatPackInputs {
        package_name,
        git_commit,
        evidence_scope,
        semantic_admission,
        spec_id: bundle_spec_id_hex,
        contract_id: bundle_contract_id_hex,
        slices,
        recipe_provenance,
        witness_bytes,
        approval_bytes,
    } = inputs;

    reject_self_declared_admission("metadata.semantic_admission", semantic_admission)?;
    if let Some(ref prov) = recipe_provenance {
        validate_recipe_provenance_value(prov, true)?;
    }

    if slices.is_empty() {
        return Err(NpkgError::PackValidation(
            "fat .npkg requires at least 1 ISA slice".into(),
        ));
    }
    if slices.len() > NPKG_MAX_ISA_SLICES {
        return Err(NpkgError::PackValidation(format!(
            "fat .npkg slice count {} exceeds max {NPKG_MAX_ISA_SLICES}",
            slices.len()
        )));
    }

    let bundle_spec_id = decode_hex_32("spec_id", &bundle_spec_id_hex)?;
    let bundle_contract_id = decode_hex_32("contract_id", &bundle_contract_id_hex)?;
    let canonical_spec_hex = hex_encode(&bundle_spec_id);
    let canonical_contract_hex = hex_encode(&bundle_contract_id);

    let page_sz = usize::try_from(NPKG_PAGE_SIZE)
        .map_err(|_| NpkgError::PackValidation("page size overflow".into()))?;

    let mut seen_profiles: BTreeSet<IsaProfile> = BTreeSet::new();
    let mut native_elf_kind: Option<ElfKind> = None;
    let mut fat_exec_text: Vec<u8> = Vec::new();
    let mut sym_entries: Vec<NpkgSymbolEntry> = Vec::new();
    let mut flat_meta_symbols: Vec<NpkgMetadataSymbol> = Vec::new();
    let mut meta_slices: Vec<NpkgIsaSlice> = Vec::with_capacity(slices.len());
    let mut primary_abi_id: Option<[u8; 32]> = None;
    let mut primary_isa: Option<IsaProfile> = None;
    let mut max_stack: u32 = 0;

    // Prepare payload directory + payload blob layout (`NFAT\x01\x00\x00\x00`).
    let dir_bytes_len = NFAT_PAYLOAD_HEADER_SIZE
        .checked_add(
            slices
                .len()
                .checked_mul(NFAT_SLICE_RECORD_SIZE)
                .ok_or_else(|| {
                    NpkgError::PackValidation("fat payload directory overflow".into())
                })?,
        )
        .ok_or_else(|| NpkgError::PackValidation("fat payload header overflow".into()))?;
    let mut fat_payload = vec![0u8; dir_bytes_len];
    fat_payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    let slice_count_u32 = u32::try_from(slices.len())
        .map_err(|_| NpkgError::PackValidation("slice count overflow".into()))?;
    fat_payload[8..12].copy_from_slice(&slice_count_u32.to_le_bytes());
    // bytes [12..16] reserved_zero = 0

    for (slice_idx, slice_in) in slices.into_iter().enumerate() {
        let FatSliceInput {
            isa_profile,
            spec_id: slice_spec_hex,
            contract_id: slice_contract_hex,
            abi_id: slice_abi_hex,
            artifact_bytes,
            stack_bound_bytes,
            verification_tier,
            symbols: mut slice_meta_syms,
        } = slice_in;

        let declared_tier = verification_tier
            .unwrap_or_else(|| isa_profile.default_verification_tier().to_string());
        validate_declarable_verification_tier(&declared_tier)?;

        if !seen_profiles.insert(isa_profile) {
            return Err(NpkgError::DuplicateIsaProfile(isa_profile));
        }

        let slice_spec_id = decode_hex_32("slice.spec_id", &slice_spec_hex)?;
        if slice_spec_id != bundle_spec_id {
            return Err(NpkgError::SliceSpecIdMismatch { isa: isa_profile });
        }
        let slice_contract_id = decode_hex_32("slice.contract_id", &slice_contract_hex)?;
        if slice_contract_id != bundle_contract_id {
            return Err(NpkgError::SliceContractIdMismatch { isa: isa_profile });
        }
        let slice_abi_id = decode_hex_32("slice.abi_id", &slice_abi_hex)?;
        if primary_abi_id.is_none() {
            primary_abi_id = Some(slice_abi_id);
            primary_isa = Some(isa_profile);
        }

        let (slice_exec_bytes, maybe_kind, maybe_text_vaddr) =
            validate_slice_artifact(isa_profile, artifact_bytes)?;
        if let Some(k) = maybe_kind {
            if let Some(prev) = native_elf_kind {
                if prev != k {
                    return Err(NpkgError::PackValidation(
                        "mixed ET_EXEC and ET_DYN native slices in one fat .npkg are forbidden"
                            .into(),
                    ));
                }
            } else {
                native_elf_kind = Some(k);
            }
        }

        let slice_exec_off_usize = align_up(fat_exec_text.len(), page_sz)?;
        fat_exec_text.resize(slice_exec_off_usize, 0);
        let slice_exec_offset = u64::try_from(slice_exec_off_usize)
            .map_err(|_| NpkgError::PackValidation("slice exec_offset overflow".into()))?;
        let slice_exec_len = u64::try_from(slice_exec_bytes.len())
            .map_err(|_| NpkgError::PackValidation("slice size_bytes overflow".into()))?;
        let slice_exec_blake3 = *blake3::hash(&slice_exec_bytes).as_bytes();
        fat_exec_text.extend_from_slice(&slice_exec_bytes);

        let slice_pay_off_usize = align_up(fat_payload.len(), 8)?;
        fat_payload.resize(slice_pay_off_usize, 0);
        let slice_payload_offset = u64::try_from(slice_pay_off_usize)
            .map_err(|_| NpkgError::PackValidation("slice payload_offset overflow".into()))?;
        let slice_payload_len = u64::try_from(artifact_bytes.len())
            .map_err(|_| NpkgError::PackValidation("slice payload_size overflow".into()))?;
        let slice_artifact_blake3 = *blake3::hash(artifact_bytes).as_bytes();
        fat_payload.extend_from_slice(artifact_bytes);

        // Write 64-byte directory record in fat_payload header.
        let rec_off = NFAT_PAYLOAD_HEADER_SIZE
            .checked_add(slice_idx.saturating_mul(NFAT_SLICE_RECORD_SIZE))
            .ok_or_else(|| NpkgError::PackValidation("fat record offset overflow".into()))?;
        fat_payload[rec_off..rec_off + 4].copy_from_slice(&isa_profile.wire_id().to_le_bytes());
        // rec_off + 4..8 reserved zero
        fat_payload[rec_off + 8..rec_off + 16].copy_from_slice(&slice_payload_offset.to_le_bytes());
        fat_payload[rec_off + 16..rec_off + 24].copy_from_slice(&slice_payload_len.to_le_bytes());
        // rec_off + 24..32 reserved zero
        fat_payload[rec_off + 32..rec_off + 64].copy_from_slice(&slice_artifact_blake3);

        let mut slice_entries: Vec<NpkgSymbolEntry> = Vec::with_capacity(slice_meta_syms.len());
        let mut seen_slice_syms: BTreeSet<String> = BTreeSet::new();
        for sym in &mut slice_meta_syms {
            if let Some(tier) = &sym.verification_tier {
                validate_declarable_verification_tier(tier)?;
            }
            reject_self_declared_admission(
                &format!("symbols.{}.semantic_admission", sym.name),
                sym.semantic_admission,
            )?;
            if !seen_slice_syms.insert(sym.name.clone()) {
                return Err(NpkgError::DuplicateSymbol(format!(
                    "{}@{}",
                    sym.name, isa_profile
                )));
            }
            let rel_offset: u32 = match (sym.exec_offset, sym.vaddr) {
                (Some(off), Some(va)) => {
                    let base_va = maybe_text_vaddr.ok_or_else(|| {
                        NpkgError::PackValidation(format!(
                            "symbol `{}` in slice `{isa_profile}` declares vaddr but the slice has no ELF address space",
                            sym.name
                        ))
                    })?;
                    let expected = base_va
                        .checked_add(u64::from(off))
                        .ok_or_else(|| NpkgError::PackValidation("symbol vaddr overflow".into()))?;
                    if va != expected {
                        return Err(NpkgError::PackValidation(format!(
                            "symbol `{}` vaddr 0x{va:x} disagrees with exec_offset {off} \
                             (expected 0x{expected:x})",
                            sym.name
                        )));
                    }
                    off
                }
                (Some(off), None) => off,
                (None, Some(va)) => {
                    let base_va = maybe_text_vaddr.ok_or_else(|| {
                        NpkgError::PackValidation(format!(
                            "symbol `{}` in slice `{isa_profile}` must specify exec_offset (wasm32 has no vaddr)",
                            sym.name
                        ))
                    })?;
                    let delta = va.checked_sub(base_va).ok_or_else(|| {
                        NpkgError::PackValidation(format!(
                            "symbol `{}` vaddr 0x{va:x} < slice text_vaddr 0x{base_va:x}",
                            sym.name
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
                        "symbol `{}` in slice `{isa_profile}` must specify exec_offset (or vaddr for ELF)",
                        sym.name
                    )));
                }
            };
            let rel_end = u64::from(rel_offset)
                .checked_add(u64::from(sym.size_bytes))
                .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
            if sym.size_bytes == 0 || rel_end > slice_exec_len {
                return Err(NpkgError::PackValidation(format!(
                    "symbol `{}` span [{rel_offset}..{rel_end}) outside slice `{isa_profile}` ({slice_exec_len} B)",
                    sym.name
                )));
            }
            if sym.stack_bound_bytes > stack_bound_bytes {
                return Err(NpkgError::PackValidation(format!(
                    "symbol `{}` stack_bound_bytes ({}) exceeds slice `{isa_profile}` stack_bound_bytes ({stack_bound_bytes})",
                    sym.name, sym.stack_bound_bytes
                )));
            }
            let abs_exec_off = slice_exec_offset
                .checked_add(u64::from(rel_offset))
                .and_then(|v| u32::try_from(v).ok())
                .ok_or_else(|| {
                    NpkgError::PackValidation("absolute fat symbol exec_offset exceeds u32".into())
                })?;
            sym.exec_offset = Some(abs_exec_off);
            sym.isa_required = isa_profile.as_str().to_string();

            if let Some(declared_artifact) = &sym.artifact_blake3 {
                let expected = decode_hex_32("symbol.artifact_blake3", declared_artifact)?;
                let start = usize::try_from(rel_offset)
                    .map_err(|_| NpkgError::PackValidation("symbol offset overflow".into()))?;
                let len = usize::try_from(sym.size_bytes)
                    .map_err(|_| NpkgError::PackValidation("symbol size overflow".into()))?;
                let end = start
                    .checked_add(len)
                    .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
                let body = slice_exec_bytes.get(start..end).ok_or_else(|| {
                    NpkgError::PackValidation(format!(
                        "symbol `{}` span is outside slice `{isa_profile}`",
                        sym.name
                    ))
                })?;
                if *blake3::hash(body).as_bytes() != expected {
                    return Err(NpkgError::PackValidation(format!(
                        "symbol `{}` artifact_blake3 disagrees with its actual executable bytes",
                        sym.name
                    )));
                }
            }
            let start = usize::try_from(rel_offset)
                .map_err(|_| NpkgError::PackValidation("symbol offset overflow".into()))?;
            let end = start
                .checked_add(
                    usize::try_from(sym.size_bytes)
                        .map_err(|_| NpkgError::PackValidation("symbol size overflow".into()))?,
                )
                .ok_or_else(|| NpkgError::PackValidation("symbol span overflow".into()))?;
            let text_blake3 = hex_encode(
                blake3::hash(slice_exec_bytes.get(start..end).ok_or_else(|| {
                    NpkgError::PackValidation("symbol span outside slice".into())
                })?)
                .as_bytes(),
            );
            let entry = NpkgSymbolEntry {
                name: sym.name.clone(),
                offset: abs_exec_off,
                size: sym.size_bytes,
                stack_bound: sym.stack_bound_bytes,
                isa: isa_profile.as_str().to_string(),
                text_blake3,
            };
            slice_entries.push(entry.clone());
            sym_entries.push(entry);
            flat_meta_symbols.push(sym.clone());
        }

        if stack_bound_bytes > max_stack {
            max_stack = stack_bound_bytes;
        }
        if isa_profile.target_arch() != TargetArch::Wasm32 {
            compute_native_span_coverage(
                isa_profile.target_arch(),
                &slice_exec_bytes,
                slice_exec_offset,
                &slice_entries,
            )?;
        }

        meta_slices.push(NpkgIsaSlice {
            isa_profile,
            target_arch: isa_profile.target_arch(),
            spec_id: canonical_spec_hex.clone(),
            contract_id: canonical_contract_hex.clone(),
            abi_id: hex_encode(&slice_abi_id),
            artifact_blake3: hex_encode(&slice_artifact_blake3),
            exec_blake3: hex_encode(&slice_exec_blake3),
            exec_offset: slice_exec_offset,
            size_bytes: slice_exec_len,
            payload_offset: slice_payload_offset,
            payload_size_bytes: slice_payload_len,
            stack_bound_bytes,
            verification_tier: declared_tier,
            symbols: slice_meta_syms,
        });
    }

    let primary_abi = primary_abi_id
        .ok_or_else(|| NpkgError::PackValidation("missing primary slice abi_id".into()))?;
    let primary_isa_str = primary_isa
        .map(|p| p.as_str().to_string())
        .unwrap_or_else(|| "x86_64-baseline".to_string());

    let symtab_count =
        u32::try_from(sym_entries.len()).map_err(|_| NpkgError::TooManySymbols(u32::MAX))?;
    if symtab_count > NPKG_MAX_SYMBOLS {
        return Err(NpkgError::TooManySymbols(symtab_count));
    }

    let mut symtab_bytes =
        Vec::with_capacity(sym_entries.len().saturating_mul(NPKG_SYMTAB_ENTRY_SIZE));
    for entry in &sym_entries {
        symtab_bytes.extend_from_slice(&encode_symtab_entry(entry)?);
    }

    let metadata = NpkgMetadata {
        schema: NPKG_FAT_METADATA_SCHEMA.to_string(),
        package_name,
        git_commit,
        // A fat container is not itself a certificate: per-slice/per-symbol declarations are
        // authoritative, and the aggregate default is explicitly non-certificate.
        verification_tier: AUTHENTICATED_BYTES_TIER.to_string(),
        evidence_scope,
        semantic_admission,
        isa_required: primary_isa_str,
        spec_id: canonical_spec_hex,
        contract_id: canonical_contract_hex,
        abi_id: hex_encode(&primary_abi),
        text_vaddr: None,
        max_stack_bound_bytes: Some(max_stack),
        symbols: flat_meta_symbols,
        isa_slices: meta_slices,
        recipe_provenance,
    };

    let metadata_bytes =
        serde_json::to_vec(&metadata).map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))?;
    if u64::try_from(metadata_bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgError::PackValidation(
            "metadata exceeds max limit".into(),
        ));
    }

    let witness_slice = witness_bytes.unwrap_or(&[]);
    let approval_slice = approval_bytes.unwrap_or(&[]);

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

    let exec_off_usize = align_up(out.len(), page_sz)?;
    out.resize(exec_off_usize, 0);
    let exec_text_off = u64::try_from(exec_off_usize)
        .map_err(|_| NpkgError::PackValidation("exec_text_off overflow".into()))?;
    let exec_text_len = u64::try_from(fat_exec_text.len())
        .map_err(|_| NpkgError::PackValidation("exec_text_len overflow".into()))?;
    out.extend_from_slice(&fat_exec_text);

    let pay_off_usize = align_up(out.len(), page_sz)?;
    out.resize(pay_off_usize, 0);
    let payload_off = u64::try_from(pay_off_usize)
        .map_err(|_| NpkgError::PackValidation("payload_off overflow".into()))?;
    let payload_len = u64::try_from(fat_payload.len())
        .map_err(|_| NpkgError::PackValidation("payload_len overflow".into()))?;
    out.extend_from_slice(&fat_payload);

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

    let mut flags = FLAG_HAS_EXEC_TEXT | FLAG_FAT_MULTI_ISA;
    flags |= match native_elf_kind.unwrap_or(ElfKind::Dyn) {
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
    let payload_blake3 = *blake3::hash(&fat_payload).as_bytes();
    let exec_text_blake3 = *blake3::hash(&fat_exec_text).as_bytes();
    let witness_blake3 = *blake3::hash(witness_slice).as_bytes();
    let approval_blake3 = *blake3::hash(approval_slice).as_bytes();

    let mut header = NpkgHeader {
        magic: wire_magic.magic(),
        version: wire_magic.version(),
        flags,
        spec_id: bundle_spec_id,
        contract_id: bundle_contract_id,
        abi_id: primary_abi,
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

    let verified = parse_and_verify_container_raw(&out, wire_magic)?;
    Ok((out, verified))
}

fn verify_fat_slices(
    header: &NpkgHeader,
    metadata: &NpkgMetadata,
    symbols: &[NpkgSymbolEntry],
    exec_text: &[u8],
    payload: &[u8],
) -> Result<Vec<VerifiedIsaSlice>, NpkgError> {
    if metadata.schema != NPKG_FAT_METADATA_SCHEMA {
        return Err(NpkgError::InvalidMetadataJson(format!(
            "fat .npkg metadata schema `{}` != `{NPKG_FAT_METADATA_SCHEMA}`",
            metadata.schema
        )));
    }
    if metadata.isa_slices.is_empty() || metadata.isa_slices.len() > NPKG_MAX_ISA_SLICES {
        return Err(NpkgError::InvalidFatPayload(format!(
            "fat .npkg must contain 1..={NPKG_MAX_ISA_SLICES} isa_slices, found {}",
            metadata.isa_slices.len()
        )));
    }
    if payload.len() < NFAT_PAYLOAD_HEADER_SIZE || payload[0..8] != NFAT_PAYLOAD_MAGIC {
        return Err(NpkgError::InvalidFatPayload(
            "fat payload missing NFAT\\x01\\x00\\x00\\x00 magic".into(),
        ));
    }
    let dir_count = read_u32_le(payload, 8)?;
    let dir_reserved = read_u32_le(payload, 12)?;
    if dir_reserved != 0 {
        return Err(NpkgError::InvalidFatPayload(
            "fat payload header reserved field must be zero".into(),
        ));
    }
    if usize::try_from(dir_count).ok() != Some(metadata.isa_slices.len()) {
        return Err(NpkgError::InvalidFatPayload(format!(
            "fat payload slice_count ({dir_count}) != metadata isa_slices ({})",
            metadata.isa_slices.len()
        )));
    }
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE
        .checked_add(
            metadata
                .isa_slices
                .len()
                .checked_mul(NFAT_SLICE_RECORD_SIZE)
                .ok_or_else(|| NpkgError::InvalidFatPayload("directory size overflow".into()))?,
        )
        .ok_or_else(|| NpkgError::InvalidFatPayload("directory end overflow".into()))?;
    if dir_end > payload.len() {
        return Err(NpkgError::InvalidFatPayload(
            "fat payload truncated inside directory".into(),
        ));
    }

    let mut seen_profiles: BTreeSet<IsaProfile> = BTreeSet::new();
    let mut exec_regions: Vec<(usize, usize, &'static str)> =
        Vec::with_capacity(metadata.isa_slices.len());
    let mut pay_regions: Vec<(usize, usize, &'static str)> =
        Vec::with_capacity(metadata.isa_slices.len().saturating_add(1));
    pay_regions.push((0, dir_end, "fat_dir"));

    let mut symtab_by_key: BTreeMap<(String, String), &NpkgSymbolEntry> = BTreeMap::new();
    for s in symbols {
        symtab_by_key.insert((s.name.clone(), s.isa.clone()), s);
    }
    let mut matched_sym_count: usize = 0;
    let mut verified_slices: Vec<VerifiedIsaSlice> = Vec::with_capacity(metadata.isa_slices.len());

    for (idx, slice) in metadata.isa_slices.iter().enumerate() {
        let NpkgIsaSlice {
            isa_profile,
            target_arch,
            spec_id: slice_spec_hex,
            contract_id: slice_contract_hex,
            abi_id: slice_abi_hex,
            artifact_blake3: slice_artifact_hex,
            exec_blake3: slice_exec_hex,
            exec_offset,
            size_bytes,
            payload_offset,
            payload_size_bytes,
            stack_bound_bytes,
            verification_tier,
            symbols: slice_meta_syms,
        } = slice;

        if !seen_profiles.insert(*isa_profile) {
            return Err(NpkgError::DuplicateIsaProfile(*isa_profile));
        }
        if *target_arch != isa_profile.target_arch() {
            return Err(NpkgError::SliceArchMismatch {
                isa: *isa_profile,
                detail: format!(
                    "target_arch `{target_arch}` disagrees with profile `{isa_profile}`"
                ),
            });
        }
        let slice_spec_id = decode_hex_32("slice.spec_id", slice_spec_hex)?;
        if slice_spec_id != header.spec_id {
            return Err(NpkgError::SliceSpecIdMismatch { isa: *isa_profile });
        }
        let slice_contract_id = decode_hex_32("slice.contract_id", slice_contract_hex)?;
        if slice_contract_id != header.contract_id {
            return Err(NpkgError::SliceContractIdMismatch { isa: *isa_profile });
        }
        let slice_abi_id = decode_hex_32("slice.abi_id", slice_abi_hex)?;
        let expected_artifact_b3 = decode_hex_32("slice.artifact_blake3", slice_artifact_hex)?;
        let expected_exec_b3 = decode_hex_32("slice.exec_blake3", slice_exec_hex)?;

        // Check NFAT binary directory record matches metadata 1-to-1.
        let rec_off = NFAT_PAYLOAD_HEADER_SIZE
            .checked_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE))
            .ok_or_else(|| NpkgError::InvalidFatPayload("record offset overflow".into()))?;
        let rec_isa_id = read_u32_le(payload, rec_off)?;
        let rec_rsv0 = read_u32_le(payload, rec_off + 4)?;
        let rec_pay_off = read_u64_le(payload, rec_off + 8)?;
        let rec_pay_len = read_u64_le(payload, rec_off + 16)?;
        let rec_rsv1 = read_u64_le(payload, rec_off + 24)?;
        let rec_b3 = read_arr_32(payload, rec_off + 32)?;
        if rec_rsv0 != 0 || rec_rsv1 != 0 {
            return Err(NpkgError::InvalidFatPayload(
                "fat directory record reserved fields must be zero".into(),
            ));
        }
        let rec_isa = IsaProfile::from_wire_id(rec_isa_id).ok_or_else(|| {
            NpkgError::InvalidFatPayload(format!("unknown fat wire isa id {rec_isa_id}"))
        })?;
        if rec_isa != *isa_profile
            || rec_pay_off != *payload_offset
            || rec_pay_len != *payload_size_bytes
            || rec_b3 != expected_artifact_b3
        {
            return Err(NpkgError::InvalidFatPayload(format!(
                "fat directory record[{idx}] disagrees with metadata for `{isa_profile}`"
            )));
        }

        if *size_bytes == 0 || *exec_offset % NPKG_PAGE_SIZE != 0 {
            return Err(NpkgError::UnalignedSection {
                name: "fat_exec_slice",
                offset: *exec_offset,
            });
        }
        let slice_exec_bytes =
            checked_slice(exec_text, *exec_offset, *size_bytes, "fat_exec_slice")?;
        if *blake3::hash(slice_exec_bytes).as_bytes() != expected_exec_b3 {
            return Err(NpkgError::SliceHashMismatch {
                isa: *isa_profile,
                section: "exec_text",
            });
        }

        if *payload_size_bytes == 0 {
            return Err(NpkgError::SectionOutOfBounds {
                name: "fat_payload_slice",
            });
        }
        let slice_pay_bytes = checked_slice(
            payload,
            *payload_offset,
            *payload_size_bytes,
            "fat_payload_slice",
        )?;
        if *blake3::hash(slice_pay_bytes).as_bytes() != expected_artifact_b3 {
            return Err(NpkgError::SliceHashMismatch {
                isa: *isa_profile,
                section: "artifact",
            });
        }

        // Cross-verify raw artifact in payload equals slice_exec_bytes bit-for-bit and matches header ELF kind!
        let expected_elf_kind = if (header.flags & FLAG_ELF_EXEC) != 0 {
            ElfKind::Exec
        } else {
            ElfKind::Dyn
        };
        let (reextracted_exec, maybe_kind, maybe_text_vaddr) =
            validate_slice_artifact(*isa_profile, slice_pay_bytes)?;
        if let Some(actual_kind) = maybe_kind {
            if actual_kind != expected_elf_kind {
                return Err(NpkgError::InconsistentFlags(
                    "fat slice ELF e_type disagrees with header FLAG_ELF_EXEC/FLAG_ELF_DYN",
                ));
            }
        }
        if reextracted_exec.as_slice() != slice_exec_bytes {
            return Err(NpkgError::SliceHashMismatch {
                isa: *isa_profile,
                section: "payload_vs_exec",
            });
        }

        let ex_start =
            usize::try_from(*exec_offset).map_err(|_| NpkgError::SectionOutOfBounds {
                name: "fat_exec_slice",
            })?;
        let ex_len = usize::try_from(*size_bytes).map_err(|_| NpkgError::SectionOutOfBounds {
            name: "fat_exec_slice",
        })?;
        let ex_end = ex_start
            .checked_add(ex_len)
            .ok_or(NpkgError::SectionOutOfBounds {
                name: "fat_exec_slice",
            })?;
        exec_regions.push((ex_start, ex_end, isa_profile.as_str()));

        let pay_start =
            usize::try_from(*payload_offset).map_err(|_| NpkgError::SectionOutOfBounds {
                name: "fat_payload_slice",
            })?;
        let pay_len =
            usize::try_from(*payload_size_bytes).map_err(|_| NpkgError::SectionOutOfBounds {
                name: "fat_payload_slice",
            })?;
        let pay_end = pay_start
            .checked_add(pay_len)
            .ok_or(NpkgError::SectionOutOfBounds {
                name: "fat_payload_slice",
            })?;
        pay_regions.push((pay_start, pay_end, isa_profile.as_str()));

        let slice_exec_end =
            exec_offset
                .checked_add(*size_bytes)
                .ok_or(NpkgError::SectionOutOfBounds {
                    name: "fat_exec_slice",
                })?;
        let mut slice_syms: Vec<NpkgSymbolEntry> = Vec::with_capacity(slice_meta_syms.len());
        let mut seen_slice_meta_names: BTreeSet<&str> = BTreeSet::new();
        for ms in slice_meta_syms {
            if !seen_slice_meta_names.insert(ms.name.as_str()) {
                return Err(NpkgError::DuplicateSymbol(format!(
                    "{}@{isa_profile}",
                    ms.name
                )));
            }
            if ms.isa_required != isa_profile.as_str() {
                return Err(NpkgError::SliceArchMismatch {
                    isa: *isa_profile,
                    detail: format!(
                        "symbol `{}` isa_required `{}` != slice `{isa_profile}`",
                        ms.name, ms.isa_required
                    ),
                });
            }
            let Some(flat_sym) =
                symtab_by_key.get(&(ms.name.clone(), isa_profile.as_str().to_string()))
            else {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!(
                        "metadata symbol `{}@{isa_profile}` missing from binary symtab",
                        ms.name
                    ),
                });
            };
            let sym_start = u64::from(flat_sym.offset);
            let sym_end = sym_start
                .checked_add(u64::from(flat_sym.size))
                .ok_or(NpkgError::SectionOutOfBounds { name: "symtab" })?;
            if sym_start < *exec_offset || sym_end > slice_exec_end {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!(
                        "symbol `{}@{isa_profile}` span [{sym_start}..{sym_end}) outside slice [{exec_offset}..{slice_exec_end})",
                        ms.name
                    ),
                });
            }
            if flat_sym.size != ms.size_bytes
                || flat_sym.stack_bound != ms.stack_bound_bytes
                || flat_sym.stack_bound > *stack_bound_bytes
                || ms.exec_offset != Some(flat_sym.offset)
            {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!(
                        "symbol `{}@{isa_profile}` metadata disagrees with binary symtab",
                        ms.name
                    ),
                });
            }
            matched_sym_count = matched_sym_count.saturating_add(1);
            slice_syms.push((*flat_sym).clone());
        }
        for (declared, actual) in slice_meta_syms.iter().zip(slice_syms.iter()) {
            reject_self_declared_admission(
                &format!("symbols.{}.semantic_admission", declared.name),
                declared.semantic_admission,
            )?;
            match maybe_text_vaddr {
                Some(text_vaddr) => validate_declared_symbol_metadata(
                    exec_text,
                    *exec_offset,
                    text_vaddr,
                    declared,
                    actual,
                )?,
                None => {
                    if declared.vaddr.is_some() {
                        return Err(NpkgError::BadSymbolEntry {
                            index: idx,
                            reason: format!(
                                "symbol `{}@{isa_profile}` declares vaddr in a slice with no ELF address space",
                                declared.name
                            ),
                        });
                    }
                    if let Some(declared_artifact) = &declared.artifact_blake3 {
                        let expected = decode_hex_32("symbol.artifact_blake3", declared_artifact)?;
                        let actual_bytes =
                            decode_hex_32("symbol.text_blake3", &actual.text_blake3)?;
                        if actual_bytes != expected {
                            return Err(NpkgError::BadSymbolEntry {
                                index: idx,
                                reason: format!(
                                    "symbol `{}@{isa_profile}` artifact_blake3 disagrees with its actual bytes",
                                    declared.name
                                ),
                            });
                        }
                    }
                }
            }
        }
        let span_coverage = match *target_arch {
            TargetArch::Wasm32 => None,
            arch => Some(compute_native_span_coverage(
                arch,
                slice_exec_bytes,
                *exec_offset,
                &slice_syms,
            )?),
        };

        verified_slices.push(VerifiedIsaSlice {
            isa_profile: *isa_profile,
            target_arch: *target_arch,
            spec_id: slice_spec_id,
            contract_id: slice_contract_id,
            abi_id: slice_abi_id,
            artifact_blake3: expected_artifact_b3,
            exec_blake3: expected_exec_b3,
            exec_offset: *exec_offset,
            size_bytes: *size_bytes,
            payload_offset: *payload_offset,
            payload_size_bytes: *payload_size_bytes,
            stack_bound_bytes: *stack_bound_bytes,
            declared_verification_tier: verification_tier.clone(),
            span_coverage,
            symbols: slice_syms,
        });
    }

    if matched_sym_count != symbols.len() {
        return Err(NpkgError::InvalidFatPayload(format!(
            "binary symtab has {} symbols, but fat isa_slices cover {}",
            symbols.len(),
            matched_sym_count
        )));
    }
    if verified_slices
        .first()
        .is_none_or(|s| s.abi_id != header.abi_id)
    {
        return Err(NpkgError::MetadataIdMismatch("abi_id"));
    }

    // Verify pairwise non-overlap and zero-only inter-slice padding inside exec_text and payload.
    verify_non_overlapping_zero_gaps(exec_text, &mut exec_regions)?;
    verify_non_overlapping_zero_gaps(payload, &mut pay_regions)?;

    Ok(verified_slices)
}

fn verify_non_overlapping_zero_gaps(
    buf: &[u8],
    regions: &mut [(usize, usize, &'static str)],
) -> Result<(), NpkgError> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor: usize = 0;
    let mut prev_name: &'static str = "start";
    for &(start, end, name) in regions.iter() {
        if start < cursor {
            return Err(NpkgError::OverlappingRegions {
                first: prev_name,
                second: name,
            });
        }
        for (rel, &b) in buf[cursor..start].iter().enumerate() {
            if b != 0 {
                return Err(NpkgError::NonZeroPaddingByte {
                    offset: cursor.saturating_add(rel),
                    value: b,
                });
            }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() {
        if b != 0 {
            return Err(NpkgError::NonZeroPaddingByte {
                offset: cursor.saturating_add(rel),
                value: b,
            });
        }
    }
    Ok(())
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

struct StrictJsonSeed<'a> {
    dup_key: &'a mut Option<String>,
}

impl<'de> serde::de::DeserializeSeed<'de> for StrictJsonSeed<'_> {
    type Value = serde_json::Value;
    fn deserialize<D: serde::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for StrictJsonSeed<'_> {
    type Value = serde_json::Value;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("strict JSON value without duplicate object keys")
    }
    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Bool(v))
    }
    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }
    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }
    fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Self::Value, E> {
        serde_json::Number::from_f64(v)
            .map(serde_json::Value::Number)
            .ok_or_else(|| E::custom("non-finite float"))
    }
    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v.to_owned()))
    }
    fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v))
    }
    fn visit_none<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }
    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }
    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let mut items = Vec::new();
        while let Some(el) = seq.next_element_seed(StrictJsonSeed {
            dup_key: self.dup_key,
        })? {
            items.push(el);
        }
        Ok(serde_json::Value::Array(items))
    }
    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut obj = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if obj.contains_key(&key) {
                *self.dup_key = Some(key.clone());
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON key `{key}`"
                )));
            }
            let val = map.next_value_seed(StrictJsonSeed {
                dup_key: self.dup_key,
            })?;
            obj.insert(key, val);
        }
        Ok(serde_json::Value::Object(obj))
    }
}

fn parse_strict_metadata_json(metadata_slice: &[u8]) -> Result<NpkgMetadata, NpkgError> {
    let val = parse_strict_json_object(metadata_slice, NPKG_MAX_METADATA_BYTES, "metadata")?;
    serde_json::from_value(val).map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))
}

fn parse_strict_json_value(
    raw_bytes: &[u8],
    max_bytes: u64,
    label: &str,
) -> Result<serde_json::Value, NpkgError> {
    if raw_bytes.is_empty() {
        return Err(NpkgError::InvalidMetadataJson(format!(
            "{label} JSON payload must be non-empty"
        )));
    }
    if u64::try_from(raw_bytes.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(NpkgError::InvalidMetadataJson(format!(
            "{label} JSON size {} exceeds maximum {max_bytes} bytes",
            raw_bytes.len()
        )));
    }
    let raw = core::str::from_utf8(raw_bytes)
        .map_err(|e| NpkgError::InvalidMetadataJson(format!("{label} not valid UTF-8: {e}")))?;
    let mut dup_key = None;
    let mut de = serde_json::Deserializer::from_str(raw);
    let parsed = serde::de::DeserializeSeed::deserialize(
        StrictJsonSeed {
            dup_key: &mut dup_key,
        },
        &mut de,
    );
    if let Some(k) = dup_key {
        return Err(NpkgError::InvalidMetadataJson(format!(
            "duplicate JSON object key `{k}` in {label}"
        )));
    }
    let val = parsed.map_err(|e| NpkgError::InvalidMetadataJson(e.to_string()))?;
    de.end().map_err(|e| {
        NpkgError::InvalidMetadataJson(format!("trailing JSON tokens in {label}: {e}"))
    })?;
    Ok(val)
}

fn parse_strict_json_object(
    raw_bytes: &[u8],
    max_bytes: u64,
    label: &str,
) -> Result<serde_json::Value, NpkgError> {
    let val = parse_strict_json_value(raw_bytes, max_bytes, label)?;
    if !val.is_object() {
        return Err(NpkgError::InvalidMetadataJson(format!(
            "{label} root must be a JSON object"
        )));
    }
    Ok(val)
}

fn is_lowercase_hex_64(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn require_lowercase_hex_64_field<'a>(
    obj: &'a serde_json::Map<String, serde_json::Value>,
    field: &'static str,
) -> Result<&'a str, NpkgError> {
    let val = obj.get(field).and_then(serde_json::Value::as_str).ok_or_else(|| {
        NpkgError::PackValidation(format!(
            "missing or non-string required field `{field}`"
        ))
    })?;
    if !is_lowercase_hex_64(val) {
        return Err(NpkgError::InvalidHexHash {
            field,
            detail: format!("expected 64 lowercase hex chars, got `{val}`"),
        });
    }
    Ok(val)
}

fn reject_unknown_json_fields(
    obj: &serde_json::Map<String, serde_json::Value>,
    allowed: &[&str],
    context: &str,
) -> Result<(), NpkgError> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(NpkgError::PackValidation(format!(
                "unknown field `{key}` in {context}"
            )));
        }
    }
    Ok(())
}

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

fn escape_json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len().saturating_add(2));
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn validate_isa_profile_label_for_pack(raw: &str, idx: usize) -> Result<(), NpkgError> {
    if IsaProfile::parse_strict(raw).is_some() {
        return Ok(());
    }
    if raw.is_empty() || raw.len() > NPKG_SYM_ISA_MAX {
        return Err(NpkgError::PackValidation(format!(
            "recipe_provenance slice_recipes[{idx}] invalid `isa_profile` `{raw}`"
        )));
    }
    let bytes = raw.as_bytes();
    if !bytes[0].is_ascii_alphanumeric()
        || !bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || *b == b'-' || *b == b'_' || *b == b'.')
    {
        return Err(NpkgError::PackValidation(format!(
            "recipe_provenance slice_recipes[{idx}] invalid `isa_profile` `{raw}`"
        )));
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PackRecipeTransformKind {
    AstAlphaRefactor,
    AstContractRefactor,
    PeepholeRewriteTrace,
    LowerX86Regalloc,
    LowerAarch64Lap,
    SpecializePolicy,
    PackFatNpkgV2,
    GenerateWordTable,
}

impl PackRecipeTransformKind {
    const fn as_str(self) -> &'static str {
        match self {
            Self::AstAlphaRefactor => "ast_alpha_refactor",
            Self::AstContractRefactor => "ast_contract_refactor",
            Self::PeepholeRewriteTrace => "peephole_rewrite_trace",
            Self::LowerX86Regalloc => "lower_x86_regalloc",
            Self::LowerAarch64Lap => "lower_aarch64_lap",
            Self::SpecializePolicy => "specialize_policy",
            Self::PackFatNpkgV2 => "pack_fat_npkg_v2",
            Self::GenerateWordTable => "generate_word_table",
        }
    }

    fn parse_strict(raw: &str) -> Result<Self, NpkgError> {
        match raw {
            "ast_alpha_refactor" => Ok(Self::AstAlphaRefactor),
            "ast_contract_refactor" => Ok(Self::AstContractRefactor),
            "peephole_rewrite_trace" => Ok(Self::PeepholeRewriteTrace),
            "lower_x86_regalloc" => Ok(Self::LowerX86Regalloc),
            "lower_aarch64_lap" => Ok(Self::LowerAarch64Lap),
            "specialize_policy" => Ok(Self::SpecializePolicy),
            "pack_fat_npkg_v2" => Ok(Self::PackFatNpkgV2),
            "generate_word_table" => Ok(Self::GenerateWordTable),
            other => Err(NpkgError::PackValidation(format!(
                "unknown noble-recipe/v1 transform `{other}`"
            ))),
        }
    }
}

struct ParsedNobleRecipeV1<'a> {
    schema: &'a str,
    parent_blake3: &'a str,
    parent_canonical_ssa_blake3: &'a str,
    parent_contract_id: &'a str,
    parent_abi_id: &'a str,
    pinned_toolchain_blake3: &'a str,
    transform: PackRecipeTransformKind,
    rule_hashes: Vec<&'a str>,
    params_canonical_json: &'a str,
    expected_output_blake3: &'a str,
    expected_canonical_ssa_blake3: &'a str,
    expected_contract_id: &'a str,
    expected_abi_id: &'a str,
    recipe_blake3: &'a str,
}

impl<'a> ParsedNobleRecipeV1<'a> {
    fn from_json_value(val: &'a serde_json::Value, context: &str) -> Result<Self, NpkgError> {
        const ALLOWED_RECIPE_KEYS: &[&str] = &[
            "schema",
            "parent_blake3",
            "parent_canonical_ssa_blake3",
            "parent_contract_id",
            "parent_abi_id",
            "pinned_toolchain_blake3",
            "transform",
            "rule_hashes",
            "params_canonical_json",
            "expected_output_blake3",
            "expected_canonical_ssa_blake3",
            "expected_contract_id",
            "expected_abi_id",
            "recipe_blake3",
        ];

        let obj = val.as_object().ok_or_else(|| {
            NpkgError::PackValidation(format!("{context} must be a JSON object"))
        })?;
        reject_unknown_json_fields(obj, ALLOWED_RECIPE_KEYS, context)?;

        let schema = obj
            .get("schema")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!("{context} missing string `schema`"))
            })?;
        if schema != NOBLE_RECIPE_SCHEMA_V1 {
            return Err(NpkgError::PackValidation(format!(
                "{context} schema `{schema}` != `{NOBLE_RECIPE_SCHEMA_V1}`"
            )));
        }

        let parent_blake3 = require_lowercase_hex_64_field(obj, "parent_blake3")?;
        let parent_canonical_ssa_blake3 =
            require_lowercase_hex_64_field(obj, "parent_canonical_ssa_blake3")?;
        let parent_contract_id = require_lowercase_hex_64_field(obj, "parent_contract_id")?;
        let parent_abi_id = require_lowercase_hex_64_field(obj, "parent_abi_id")?;
        let pinned_toolchain_blake3 =
            require_lowercase_hex_64_field(obj, "pinned_toolchain_blake3")?;
        let transform_raw = obj
            .get("transform")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!("{context} missing string `transform`"))
            })?;
        let transform = PackRecipeTransformKind::parse_strict(transform_raw)?;

        let rules_arr = obj
            .get("rule_hashes")
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!("{context} missing array `rule_hashes`"))
            })?;
        if rules_arr.len() > NPKG_MAX_RECIPE_RULE_HASHES {
            return Err(NpkgError::PackValidation(format!(
                "{context} `rule_hashes` count {} exceeds max {NPKG_MAX_RECIPE_RULE_HASHES}",
                rules_arr.len()
            )));
        }
        let mut rule_hashes = Vec::with_capacity(rules_arr.len());
        for (idx, item) in rules_arr.iter().enumerate() {
            let Some(hex) = item.as_str() else {
                return Err(NpkgError::PackValidation(format!(
                    "{context} `rule_hashes[{idx}]` must be a string"
                )));
            };
            if !is_lowercase_hex_64(hex) {
                return Err(NpkgError::InvalidHexHash {
                    field: "rule_hashes",
                    detail: format!("{context} invalid 64-lowercase-hex rule hash `{hex}`"),
                });
            }
            rule_hashes.push(hex);
        }

        let params_canonical_json = obj
            .get("params_canonical_json")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!(
                    "{context} missing string `params_canonical_json`"
                ))
            })?;
        if params_canonical_json.len() > NPKG_MAX_RECIPE_PARAMS_JSON_BYTES {
            return Err(NpkgError::PackValidation(format!(
                "{context} `params_canonical_json` length {} exceeds max {NPKG_MAX_RECIPE_PARAMS_JSON_BYTES}",
                params_canonical_json.len()
            )));
        }
        let max_params_u64 =
            u64::try_from(NPKG_MAX_RECIPE_PARAMS_JSON_BYTES).unwrap_or(16_384);
        let _ = parse_strict_json_value(
            params_canonical_json.as_bytes(),
            max_params_u64,
            "params_canonical_json",
        )?;

        let expected_output_blake3 =
            require_lowercase_hex_64_field(obj, "expected_output_blake3")?;
        let expected_canonical_ssa_blake3 =
            require_lowercase_hex_64_field(obj, "expected_canonical_ssa_blake3")?;
        let expected_contract_id = require_lowercase_hex_64_field(obj, "expected_contract_id")?;
        let expected_abi_id = require_lowercase_hex_64_field(obj, "expected_abi_id")?;
        let recipe_blake3 = require_lowercase_hex_64_field(obj, "recipe_blake3")?;

        let parsed = Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3,
        };
        let computed = parsed.recompute_recipe_blake3();
        if computed != parsed.recipe_blake3 {
            return Err(NpkgError::PackValidation(format!(
                "E_NPKG_RECIPE_DIGEST_MISMATCH: {context}.recipe_blake3 mismatch: declared `{}`, recomputed `{computed}`",
                parsed.recipe_blake3
            )));
        }
        Ok(parsed)
    }

    fn recompute_recipe_blake3(&self) -> String {
        let Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NOBLE_RECIPE_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        hash_len_prefixed_str(&mut h, parent_blake3);
        hash_len_prefixed_str(&mut h, parent_canonical_ssa_blake3);
        hash_len_prefixed_str(&mut h, parent_contract_id);
        hash_len_prefixed_str(&mut h, parent_abi_id);
        hash_len_prefixed_str(&mut h, pinned_toolchain_blake3);
        hash_len_prefixed_str(&mut h, transform.as_str());

        let rules_len = u64::try_from(rule_hashes.len()).unwrap_or(u64::MAX);
        h.update(&rules_len.to_le_bytes());
        for rule in rule_hashes {
            hash_len_prefixed_str(&mut h, rule);
        }

        hash_len_prefixed_str(&mut h, params_canonical_json);
        hash_len_prefixed_str(&mut h, expected_output_blake3);
        hash_len_prefixed_str(&mut h, expected_canonical_ssa_blake3);
        hash_len_prefixed_str(&mut h, expected_contract_id);
        hash_len_prefixed_str(&mut h, expected_abi_id);

        hex_encode(h.finalize().as_bytes())
    }

    fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3,
        } = self;

        let mut rules_buf = String::from("[");
        for (idx, rule) in rule_hashes.iter().enumerate() {
            if idx > 0 {
                rules_buf.push(',');
            }
            rules_buf.push_str(&escape_json_string(rule));
        }
        rules_buf.push(']');

        format!(
            "{{\"schema\":{},\"parent_blake3\":{},\"parent_canonical_ssa_blake3\":{},\"parent_contract_id\":{},\"parent_abi_id\":{},\"pinned_toolchain_blake3\":{},\"transform\":{},\"rule_hashes\":{},\"params_canonical_json\":{},\"expected_output_blake3\":{},\"expected_canonical_ssa_blake3\":{},\"expected_contract_id\":{},\"expected_abi_id\":{},\"recipe_blake3\":{}}}",
            escape_json_string(schema),
            escape_json_string(parent_blake3),
            escape_json_string(parent_canonical_ssa_blake3),
            escape_json_string(parent_contract_id),
            escape_json_string(parent_abi_id),
            escape_json_string(pinned_toolchain_blake3),
            escape_json_string(transform.as_str()),
            rules_buf,
            escape_json_string(params_canonical_json),
            escape_json_string(expected_output_blake3),
            escape_json_string(expected_canonical_ssa_blake3),
            escape_json_string(expected_contract_id),
            escape_json_string(expected_abi_id),
            escape_json_string(recipe_blake3),
        )
    }
}

struct ParsedSliceRecipeEntry<'a> {
    isa_profile: &'a str,
    slice_exec_blake3: &'a str,
    slice_len_bytes: u64,
    recipe: ParsedNobleRecipeV1<'a>,
}

impl ParsedSliceRecipeEntry<'_> {
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = self;
        hash_len_prefixed_str(h, isa_profile);
        hash_len_prefixed_str(h, slice_exec_blake3);
        h.update(&slice_len_bytes.to_le_bytes());
        hash_len_prefixed_str(h, &recipe.to_canonical_json());
    }
}

struct ParsedRecipeProvenanceV1<'a> {
    schema: &'a str,
    package_recipe: ParsedNobleRecipeV1<'a>,
    slice_recipes: Vec<ParsedSliceRecipeEntry<'a>>,
    provenance_blake3: &'a str,
}

impl ParsedRecipeProvenanceV1<'_> {
    fn recompute_provenance_blake3(&self) -> String {
        let Self {
            schema,
            package_recipe,
            slice_recipes,
            provenance_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        hash_len_prefixed_str(&mut h, &package_recipe.to_canonical_json());
        let count = u64::try_from(slice_recipes.len()).unwrap_or(u64::MAX);
        h.update(&count.to_le_bytes());
        for entry in slice_recipes {
            entry.hash_into(&mut h);
        }
        hex_encode(h.finalize().as_bytes())
    }
}

enum ParsedCompactWitnessKind<'a> {
    ChunkedCastoreManifestRef {
        full_proof_blake3: &'a str,
        manifest_castore_root: &'a str,
        chunk_count: u32,
        total_logical_bytes: u64,
        shared_base_chunks: u32,
    },
    ProvedRewriteTraceWitness {
        base_slice_blake3: &'a str,
        optimized_slice_blake3: &'a str,
        base_receipt_blake3: &'a str,
        rule_hashes: Vec<&'a str>,
        rule_offsets: Vec<u32>,
        ct_checked_final_program: bool,
        step_bound_non_increasing: bool,
        byte_len_before: u32,
        byte_len_after: u32,
    },
}

impl ParsedCompactWitnessKind<'_> {
    fn hash_into(&self, h: &mut blake3::Hasher) {
        match self {
            Self::ChunkedCastoreManifestRef {
                full_proof_blake3,
                manifest_castore_root,
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            } => {
                hash_len_prefixed_str(h, "chunked_castore_manifest_ref");
                hash_len_prefixed_str(h, full_proof_blake3);
                hash_len_prefixed_str(h, manifest_castore_root);
                h.update(&chunk_count.to_le_bytes());
                h.update(&total_logical_bytes.to_le_bytes());
                h.update(&shared_base_chunks.to_le_bytes());
            }
            Self::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3,
                base_receipt_blake3,
                rule_hashes,
                rule_offsets,
                ct_checked_final_program,
                step_bound_non_increasing,
                byte_len_before,
                byte_len_after,
            } => {
                hash_len_prefixed_str(h, "proved_rewrite_trace_witness");
                hash_len_prefixed_str(h, base_slice_blake3);
                hash_len_prefixed_str(h, optimized_slice_blake3);
                hash_len_prefixed_str(h, base_receipt_blake3);
                let rules_len = u64::try_from(rule_hashes.len()).unwrap_or(u64::MAX);
                h.update(&rules_len.to_le_bytes());
                for rule in rule_hashes {
                    hash_len_prefixed_str(h, rule);
                }
                let offsets_len = u64::try_from(rule_offsets.len()).unwrap_or(u64::MAX);
                h.update(&offsets_len.to_le_bytes());
                for off in rule_offsets {
                    h.update(&off.to_le_bytes());
                }
                h.update(&[u8::from(*ct_checked_final_program)]);
                h.update(&[u8::from(*step_bound_non_increasing)]);
                h.update(&byte_len_before.to_le_bytes());
                h.update(&byte_len_after.to_le_bytes());
            }
        }
    }
}

struct ParsedCompactWitnessV1<'a> {
    schema: &'a str,
    witness_kind: ParsedCompactWitnessKind<'a>,
    witness_blake3: &'a str,
}

impl ParsedCompactWitnessV1<'_> {
    fn recompute_witness_blake3(&self) -> String {
        let Self {
            schema,
            witness_kind,
            witness_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        witness_kind.hash_into(&mut h);
        hex_encode(h.finalize().as_bytes())
    }
}

fn validate_recipe_provenance_value(
    val: &serde_json::Value,
    require_non_empty_slices: bool,
) -> Result<(), NpkgError> {
    const ALLOWED_TOP_KEYS: &[&str] = &[
        "schema",
        "package_recipe",
        "slice_recipes",
        "provenance_blake3",
    ];
    const ALLOWED_SLICE_KEYS: &[&str] = &[
        "isa_profile",
        "slice_exec_blake3",
        "slice_len_bytes",
        "recipe",
    ];

    let obj = val.as_object().ok_or_else(|| {
        NpkgError::PackValidation("recipe_provenance must be a JSON object".into())
    })?;
    reject_unknown_json_fields(obj, ALLOWED_TOP_KEYS, NPKG_RECIPE_PROVENANCE_SCHEMA_V1)?;

    let schema = obj
        .get("schema")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            NpkgError::PackValidation("recipe_provenance missing string `schema`".into())
        })?;
    if schema != NPKG_RECIPE_PROVENANCE_SCHEMA_V1 {
        return Err(NpkgError::PackValidation(format!(
            "recipe_provenance schema `{schema}` != `{NPKG_RECIPE_PROVENANCE_SCHEMA_V1}`"
        )));
    }

    let provenance_blake3 = require_lowercase_hex_64_field(obj, "provenance_blake3")?;

    let pkg_recipe_val = obj.get("package_recipe").ok_or_else(|| {
        NpkgError::PackValidation("recipe_provenance missing required `package_recipe`".into())
    })?;
    let package_recipe =
        ParsedNobleRecipeV1::from_json_value(pkg_recipe_val, "recipe_provenance.package_recipe")?;

    let slices = obj
        .get("slice_recipes")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| {
            NpkgError::PackValidation(
                "recipe_provenance missing required `slice_recipes` array".into(),
            )
        })?;
    if require_non_empty_slices && slices.is_empty() {
        return Err(NpkgError::PackValidation(
            "recipe_provenance `slice_recipes` array must be non-empty".into(),
        ));
    }
    if slices.len() > NPKG_MAX_ISA_SLICES {
        return Err(NpkgError::PackValidation(format!(
            "recipe_provenance `slice_recipes` count {} exceeds max {NPKG_MAX_ISA_SLICES}",
            slices.len()
        )));
    }

    let mut seen_isa: BTreeSet<&str> = BTreeSet::new();
    let mut slice_recipes: Vec<ParsedSliceRecipeEntry<'_>> = Vec::with_capacity(slices.len());
    for (idx, item) in slices.iter().enumerate() {
        let s_obj = item.as_object().ok_or_else(|| {
            NpkgError::PackValidation(format!(
                "recipe_provenance slice_recipes[{idx}] must be a JSON object"
            ))
        })?;
        reject_unknown_json_fields(
            s_obj,
            ALLOWED_SLICE_KEYS,
            "recipe_provenance.slice_recipes[]",
        )?;
        let isa = s_obj
            .get("isa_profile")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!(
                    "recipe_provenance slice_recipes[{idx}] missing string `isa_profile`"
                ))
            })?;
        validate_isa_profile_label_for_pack(isa, idx)?;
        if !seen_isa.insert(isa) {
            return Err(NpkgError::PackValidation(format!(
                "recipe_provenance duplicate `isa_profile` `{isa}`"
            )));
        }
        let slice_exec_blake3 = require_lowercase_hex_64_field(s_obj, "slice_exec_blake3")?;
        let slice_len = s_obj
            .get("slice_len_bytes")
            .and_then(serde_json::Value::as_u64)
            .ok_or_else(|| {
                NpkgError::PackValidation(format!(
                    "recipe_provenance slice_recipes[{idx}] missing positive u64 `slice_len_bytes`"
                ))
            })?;
        if slice_len == 0 || slice_len > NPKG_MAX_FILE_BYTES {
            return Err(NpkgError::PackValidation(format!(
                "recipe_provenance slice_recipes[{idx}] `slice_len_bytes` {slice_len} out of range"
            )));
        }
        let recipe_val = s_obj.get("recipe").ok_or_else(|| {
            NpkgError::PackValidation(format!(
                "recipe_provenance slice_recipes[{idx}] missing `recipe` object"
            ))
        })?;
        let recipe = ParsedNobleRecipeV1::from_json_value(
            recipe_val,
            &format!("recipe_provenance.slice_recipes[{idx}].recipe"),
        )?;
        if recipe.expected_contract_id != package_recipe.expected_contract_id {
            return Err(NpkgError::PackValidation(format!(
                "E_NPKG_RECIPE_CONTRACT_MISMATCH: slice_recipes[{idx}] (`{isa}`) recipe.expected_contract_id `{}` != package_recipe.expected_contract_id `{}`",
                recipe.expected_contract_id,
                package_recipe.expected_contract_id
            )));
        }
        if recipe.expected_output_blake3 != slice_exec_blake3 {
            return Err(NpkgError::PackValidation(format!(
                "E_NPKG_RECIPE_SLICE_MISMATCH: slice_recipes[{idx}] (`{isa}`) recipe.expected_output_blake3 `{}` != slice_exec_blake3 `{slice_exec_blake3}`",
                recipe.expected_output_blake3
            )));
        }
        slice_recipes.push(ParsedSliceRecipeEntry {
            isa_profile: isa,
            slice_exec_blake3,
            slice_len_bytes: slice_len,
            recipe,
        });
    }

    let parsed_prov = ParsedRecipeProvenanceV1 {
        schema,
        package_recipe,
        slice_recipes,
        provenance_blake3,
    };
    let computed_prov = parsed_prov.recompute_provenance_blake3();
    if computed_prov != parsed_prov.provenance_blake3 {
        return Err(NpkgError::PackValidation(format!(
            "E_NPKG_RECIPE_DIGEST_MISMATCH: provenance_blake3 mismatch: declared `{}`, recomputed `{computed_prov}`",
            parsed_prov.provenance_blake3
        )));
    }

    Ok(())
}

/// Pure `#![no_std]` validation helper for embedding `noble-npkg-recipe-provenance/v1` JSON into
/// `metadata.recipe_provenance` during `.npkg` packing.
///
/// Rejects non-UTF8, oversized (> 1 MiB), duplicate JSON keys, unknown top-level/slice/recipe
/// fields, missing/wrong `"schema": "noble-npkg-recipe-provenance/v1"`, split-brain slice
/// `expected_contract_id` / unbound `slice_exec_blake3`, and any forged/mismatched BLAKE3
/// self-digest (`recipe_blake3` or `provenance_blake3`).
pub fn validate_recipe_provenance_json_for_pack(
    bytes: &[u8],
) -> Result<serde_json::Value, NpkgError> {
    let max_u64 = u64::try_from(NPKG_MAX_RECIPE_PROVENANCE_BYTES).unwrap_or(1024 * 1024);
    let val = parse_strict_json_object(bytes, max_u64, "recipe_provenance")?;
    validate_recipe_provenance_value(&val, true)?;
    Ok(val)
}

/// Pure `#![no_std]` validation helper for packing a `noble-npkg-compact-witness/v1` payload into
/// the `.npkg` `witness` section.
///
/// **TRUST BOUNDARY:** Compact witnesses are strictly transport pointers or replayable proved
/// rewrite traces (`TransportPointerOrTraceOnly`) — NEVER standalone execution admission.
/// Enforces size `<= 65_536` bytes, valid UTF-8, strict object JSON (zero duplicate keys, zero
/// unknown fields), exact `"schema": "noble-npkg-compact-witness/v1"`, closed `"witness_kind"`
/// bounds, and recomputed canonical BLAKE3 self-digest verification (`witness_blake3`,
/// `E_NPKG_WITNESS_DIGEST_MISMATCH`) matching `noble-verify-core`.
pub fn validate_compact_witness_json_for_pack(bytes: &[u8]) -> Result<(), NpkgError> {
    const ALLOWED_TOP_KEYS: &[&str] = &["schema", "witness_kind", "witness_blake3"];
    const ALLOWED_CHUNKED_KEYS: &[&str] = &[
        "kind",
        "full_proof_blake3",
        "manifest_castore_root",
        "chunk_count",
        "total_logical_bytes",
        "shared_base_chunks",
    ];
    const ALLOWED_REWRITE_KEYS: &[&str] = &[
        "kind",
        "base_slice_blake3",
        "optimized_slice_blake3",
        "base_receipt_blake3",
        "rule_hashes",
        "rule_offsets",
        "ct_checked_final_program",
        "step_bound_non_increasing",
        "byte_len_before",
        "byte_len_after",
    ];

    let max_u64 = u64::try_from(NPKG_MAX_COMPACT_WITNESS_BYTES).unwrap_or(65_536);
    let val = parse_strict_json_object(bytes, max_u64, "compact_witness")?;
    let obj = val.as_object().ok_or_else(|| {
        NpkgError::PackValidation("compact_witness root must be a JSON object".into())
    })?;
    reject_unknown_json_fields(obj, ALLOWED_TOP_KEYS, NPKG_COMPACT_WITNESS_SCHEMA_V1)?;

    let schema = obj
        .get("schema")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            NpkgError::PackValidation("compact_witness missing string `schema`".into())
        })?;
    if schema != NPKG_COMPACT_WITNESS_SCHEMA_V1 {
        return Err(NpkgError::PackValidation(format!(
            "compact_witness schema `{schema}` != `{NPKG_COMPACT_WITNESS_SCHEMA_V1}`"
        )));
    }

    let witness_blake3 = require_lowercase_hex_64_field(obj, "witness_blake3")?;

    let kind_obj = obj
        .get("witness_kind")
        .and_then(serde_json::Value::as_object)
        .ok_or_else(|| {
            NpkgError::PackValidation(
                "compact_witness missing required object `witness_kind`".into(),
            )
        })?;
    let kind_tag = kind_obj
        .get("kind")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            NpkgError::PackValidation("compact_witness `witness_kind` missing string `kind`".into())
        })?;

    let witness_kind = match kind_tag {
        "chunked_castore_manifest_ref" => {
            reject_unknown_json_fields(kind_obj, ALLOWED_CHUNKED_KEYS, kind_tag)?;
            let full_proof_blake3 = require_lowercase_hex_64_field(kind_obj, "full_proof_blake3")?;
            let manifest_castore_root = kind_obj
                .get("manifest_castore_root")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "chunked_castore_manifest_ref missing `manifest_castore_root`".into(),
                    )
                })?;
            let Some(root_hex) = manifest_castore_root.strip_prefix("mantle/castore/") else {
                return Err(NpkgError::PackValidation(format!(
                    "manifest_castore_root `{manifest_castore_root}` must start with `mantle/castore/`"
                )));
            };
            if !is_lowercase_hex_64(root_hex) {
                return Err(NpkgError::InvalidHexHash {
                    field: "manifest_castore_root",
                    detail: format!(
                        "invalid 64-lowercase-hex castore root `{manifest_castore_root}`"
                    ),
                });
            }
            let chunk_count_u64 = kind_obj
                .get("chunk_count")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "chunked_castore_manifest_ref missing `chunk_count`".into(),
                    )
                })?;
            let shared_base_chunks_u64 = kind_obj
                .get("shared_base_chunks")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "chunked_castore_manifest_ref missing `shared_base_chunks`".into(),
                    )
                })?;
            let total_logical_bytes = kind_obj
                .get("total_logical_bytes")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "chunked_castore_manifest_ref missing `total_logical_bytes`".into(),
                    )
                })?;
            if chunk_count_u64 == 0
                || chunk_count_u64 > NPKG_MAX_COMPACT_WITNESS_CHUNKS
                || shared_base_chunks_u64 > chunk_count_u64
                || total_logical_bytes == 0
                || total_logical_bytes == u64::MAX
            {
                return Err(NpkgError::PackValidation(
                    "chunked_castore_manifest_ref chunk/size bounds invalid".into(),
                ));
            }
            let chunk_count = u32::try_from(chunk_count_u64).map_err(|_| {
                NpkgError::PackValidation(
                    "chunked_castore_manifest_ref `chunk_count` exceeds u32".into(),
                )
            })?;
            let shared_base_chunks = u32::try_from(shared_base_chunks_u64).map_err(|_| {
                NpkgError::PackValidation(
                    "chunked_castore_manifest_ref `shared_base_chunks` exceeds u32".into(),
                )
            })?;
            ParsedCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3,
                manifest_castore_root,
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            }
        }
        "proved_rewrite_trace_witness" => {
            reject_unknown_json_fields(kind_obj, ALLOWED_REWRITE_KEYS, kind_tag)?;
            let base_slice_blake3 =
                require_lowercase_hex_64_field(kind_obj, "base_slice_blake3")?;
            let optimized_slice_blake3 =
                require_lowercase_hex_64_field(kind_obj, "optimized_slice_blake3")?;
            let base_receipt_blake3 =
                require_lowercase_hex_64_field(kind_obj, "base_receipt_blake3")?;
            let rule_hashes_arr = kind_obj
                .get("rule_hashes")
                .and_then(serde_json::Value::as_array)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing `rule_hashes` array".into(),
                    )
                })?;
            let rule_offsets_arr = kind_obj
                .get("rule_offsets")
                .and_then(serde_json::Value::as_array)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing `rule_offsets` array".into(),
                    )
                })?;
            if rule_hashes_arr.is_empty()
                || rule_hashes_arr.len() > NPKG_MAX_COMPACT_REWRITE_RULES
                || rule_hashes_arr.len() != rule_offsets_arr.len()
            {
                return Err(NpkgError::PackValidation(
                    "proved_rewrite_trace_witness `rule_hashes`/`rule_offsets` length invalid"
                        .into(),
                ));
            }
            let mut rule_hashes = Vec::with_capacity(rule_hashes_arr.len());
            for item in rule_hashes_arr {
                let Some(hex) = item.as_str() else {
                    return Err(NpkgError::PackValidation(
                        "proved_rewrite_trace_witness `rule_hashes` entry must be string".into(),
                    ));
                };
                if !is_lowercase_hex_64(hex) {
                    return Err(NpkgError::InvalidHexHash {
                        field: "rule_hashes",
                        detail: format!("invalid 64-lowercase-hex rule hash `{hex}`"),
                    });
                }
                rule_hashes.push(hex);
            }
            let ct_checked_final_program = kind_obj
                .get("ct_checked_final_program")
                .and_then(serde_json::Value::as_bool)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing boolean `ct_checked_final_program`"
                            .into(),
                    )
                })?;
            let step_bound_non_increasing = kind_obj
                .get("step_bound_non_increasing")
                .and_then(serde_json::Value::as_bool)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing boolean `step_bound_non_increasing`"
                            .into(),
                    )
                })?;
            if !ct_checked_final_program || !step_bound_non_increasing {
                return Err(NpkgError::PackValidation(
                    "proved_rewrite_trace_witness requires ct_checked_final_program=true and step_bound_non_increasing=true".into(),
                ));
            }
            let before_u64 = kind_obj
                .get("byte_len_before")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing `byte_len_before`".into(),
                    )
                })?;
            let after_u64 = kind_obj
                .get("byte_len_after")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness missing `byte_len_after`".into(),
                    )
                })?;
            let byte_len_before = u32::try_from(before_u64).map_err(|_| {
                NpkgError::PackValidation(
                    "proved_rewrite_trace_witness `byte_len_before` exceeds u32".into(),
                )
            })?;
            let byte_len_after = u32::try_from(after_u64).map_err(|_| {
                NpkgError::PackValidation(
                    "proved_rewrite_trace_witness `byte_len_after` exceeds u32".into(),
                )
            })?;
            if byte_len_before == 0 || byte_len_after == 0 || byte_len_after > byte_len_before {
                return Err(NpkgError::PackValidation(
                    "proved_rewrite_trace_witness byte_len bounds invalid".into(),
                ));
            }
            let mut rule_offsets = Vec::with_capacity(rule_offsets_arr.len());
            for off_val in rule_offsets_arr {
                let Some(off_u64) = off_val.as_u64() else {
                    return Err(NpkgError::PackValidation(
                        "proved_rewrite_trace_witness `rule_offsets` entry must be u32".into(),
                    ));
                };
                let off = u32::try_from(off_u64).map_err(|_| {
                    NpkgError::PackValidation(
                        "proved_rewrite_trace_witness `rule_offsets` entry exceeds u32".into(),
                    )
                })?;
                if off >= byte_len_before {
                    return Err(NpkgError::PackValidation(format!(
                        "proved_rewrite_trace_witness rule_offset {off} >= byte_len_before {byte_len_before}"
                    )));
                }
                rule_offsets.push(off);
            }
            ParsedCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3,
                base_receipt_blake3,
                rule_hashes,
                rule_offsets,
                ct_checked_final_program,
                step_bound_non_increasing,
                byte_len_before,
                byte_len_after,
            }
        }
        other => {
            return Err(NpkgError::PackValidation(format!(
                "unsupported compact_witness `witness_kind.kind`: `{other}`"
            )));
        }
    };

    let parsed_witness = ParsedCompactWitnessV1 {
        schema,
        witness_kind,
        witness_blake3,
    };
    let computed_witness = parsed_witness.recompute_witness_blake3();
    if computed_witness != parsed_witness.witness_blake3 {
        return Err(NpkgError::PackValidation(format!(
            "E_NPKG_WITNESS_DIGEST_MISMATCH: witness_blake3 mismatch: declared `{}`, recomputed `{computed_witness}`",
            parsed_witness.witness_blake3
        )));
    }
    Ok(())
}

/// Strict fail-closed parser & BLAKE3 integrity verifier for `.npkg` containers.
/// Rejects `.unpkg` magic (`E_UNPKG_NOT_NPKG`), bad magic, unknown flags, unaligned
/// `payload`/`exec_text`, overlapping regions, truncated or trailing bytes, non-zero padding
/// bytes, or any 1-bit tamper anywhere in header, symtab, metadata, exec_text, payload, witness,
/// or approval.
pub fn parse_and_verify_npkg_integrity(bytes: &[u8]) -> Result<VerifiedNpkg, NpkgError> {
    let parts = parse_and_verify_container_raw(bytes, ContainerWireMagic::NpkgV1)?;
    Ok(VerifiedNpkg::from_parts(parts))
}

pub(crate) fn parse_and_verify_container_raw(
    bytes: &[u8],
    expected_magic: ContainerWireMagic,
) -> Result<ParsedContainerParts, NpkgError> {
    if expected_magic == ContainerWireMagic::NpkgV1 && crate::unpkg::is_unpkg_magic(bytes) {
        return Err(NpkgError::UnpkgNotNpkg);
    }
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgError::TooShort { len: bytes.len() });
    }
    if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > NPKG_MAX_FILE_BYTES {
        return Err(NpkgError::FileTooLarge { len: bytes.len() });
    }

    let header = decode_header(bytes)?;
    if header.magic != expected_magic.magic() {
        return Err(NpkgError::BadMagic);
    }
    if header.version != expected_magic.version() {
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
    let metadata_slice =
        checked_slice(bytes, header.metadata_off, header.metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(
        bytes,
        header.exec_text_off,
        header.exec_text_len,
        "exec_text",
    )?;
    let payload_slice = checked_slice(bytes, header.payload_off, header.payload_len, "payload")?;
    let witness_slice = checked_slice(bytes, header.witness_off, header.witness_len, "witness")?;
    let approval_slice =
        checked_slice(bytes, header.approval_off, header.approval_len, "approval")?;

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

    let is_fat_multi_isa = (header.flags & FLAG_FAT_MULTI_ISA) != 0;
    let mut symbols = decode_symtab(
        symtab_slice,
        header.symtab_count,
        header.exec_text_len,
        is_fat_multi_isa,
    )?;
    for sym in &mut symbols {
        sym.text_blake3 = symbol_text_blake3(exec_text_slice, sym)?;
    }

    let metadata = parse_strict_metadata_json(metadata_slice)?;
    reject_self_declared_admission("metadata.semantic_admission", metadata.semantic_admission)?;
    if let Some(ref prov) = metadata.recipe_provenance {
        validate_recipe_provenance_value(prov, is_fat_multi_isa)?;
    }
    for sym in &metadata.symbols {
        reject_self_declared_admission(
            &format!("symbols.{}.semantic_admission", sym.name),
            sym.semantic_admission,
        )?;
    }
    if decode_hex_32("metadata.spec_id", &metadata.spec_id)? != header.spec_id {
        return Err(NpkgError::MetadataIdMismatch("spec_id"));
    }
    if decode_hex_32("metadata.contract_id", &metadata.contract_id)? != header.contract_id {
        return Err(NpkgError::MetadataIdMismatch("contract_id"));
    }
    if decode_hex_32("metadata.abi_id", &metadata.abi_id)? != header.abi_id {
        return Err(NpkgError::MetadataIdMismatch("abi_id"));
    }

    let isa_slices = if is_fat_multi_isa {
        verify_fat_slices(&header, &metadata, &symbols, exec_text_slice, payload_slice)?
    } else {
        if !metadata.isa_slices.is_empty() {
            return Err(NpkgError::InconsistentFlags(
                "single-ISA v1 .npkg must not declare metadata.isa_slices without FLAG_FAT_MULTI_ISA",
            ));
        }
        let profile = IsaProfile::parse_v1_compatible(&metadata.isa_required)
            .ok_or_else(|| NpkgError::UnknownIsaProfile(metadata.isa_required.clone()))?;
        let extracted = extract_elf64_exec(payload_slice)?;
        let expected_kind = if has_exec_flag {
            ElfKind::Exec
        } else {
            ElfKind::Dyn
        };
        if extracted.kind != expected_kind {
            return Err(NpkgError::InconsistentFlags(
                "single-ISA ELF e_type disagrees with header FLAG_ELF_EXEC/FLAG_ELF_DYN",
            ));
        }
        if let Some(exp_mach) = profile.target_arch().expected_elf_machine() {
            if extracted.e_machine != exp_mach {
                return Err(NpkgError::SliceArchMismatch {
                    isa: profile,
                    detail: format!(
                        "ELF e_machine {} != expected {exp_mach} for {}",
                        extracted.e_machine,
                        profile.target_arch()
                    ),
                });
            }
        }
        if flag_has_exec && extracted.exec_text.as_slice() != exec_text_slice {
            return Err(NpkgError::SectionHashMismatch("payload_vs_exec"));
        }
        if metadata.symbols.len() != symbols.len() {
            return Err(NpkgError::BadSymbolEntry {
                index: 0,
                reason: "metadata.symbols count disagrees with binary symtab".into(),
            });
        }
        let mut sym_by_name: BTreeMap<&str, &NpkgSymbolEntry> = BTreeMap::new();
        for s in &symbols {
            sym_by_name.insert(s.name.as_str(), s);
        }
        let mut seen_meta_names: BTreeSet<&str> = BTreeSet::new();
        for (idx, ms) in metadata.symbols.iter().enumerate() {
            if !seen_meta_names.insert(ms.name.as_str()) {
                return Err(NpkgError::DuplicateSymbol(ms.name.clone()));
            }
            let Some(flat) = sym_by_name.get(ms.name.as_str()) else {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!("metadata symbol `{}` missing from binary symtab", ms.name),
                });
            };
            if flat.size != ms.size_bytes
                || flat.stack_bound != ms.stack_bound_bytes
                || ms.exec_offset.is_some_and(|off| off != flat.offset)
            {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!("metadata symbol `{}` disagrees with binary symtab", ms.name),
                });
            }
            if ms.exec_offset.is_none() && ms.vaddr.is_none() {
                return Err(NpkgError::BadSymbolEntry {
                    index: idx,
                    reason: format!(
                        "metadata symbol `{}` must locate itself with exec_offset or vaddr",
                        ms.name
                    ),
                });
            }
            validate_declared_symbol_metadata(exec_text_slice, 0, extracted.text_vaddr, ms, flat)?;
        }
        let stack_bound_bytes = metadata
            .max_stack_bound_bytes
            .unwrap_or_else(|| symbols.iter().map(|s| s.stack_bound).max().unwrap_or(0));
        let span_coverage = match profile.target_arch() {
            TargetArch::Wasm32 => None,
            arch => Some(compute_native_span_coverage(
                arch,
                exec_text_slice,
                0,
                &symbols,
            )?),
        };
        vec![VerifiedIsaSlice {
            isa_profile: profile,
            target_arch: profile.target_arch(),
            spec_id: header.spec_id,
            contract_id: header.contract_id,
            abi_id: header.abi_id,
            artifact_blake3: header.artifact_blake3,
            exec_blake3: header.exec_text_blake3,
            exec_offset: 0,
            size_bytes: header.exec_text_len,
            payload_offset: 0,
            payload_size_bytes: header.payload_len,
            stack_bound_bytes,
            declared_verification_tier: metadata.verification_tier.clone(),
            span_coverage,
            symbols: symbols.clone(),
        }]
    };

    Ok(ParsedContainerParts {
        header,
        symbols,
        isa_slices,
        metadata,
        metadata_bytes: metadata_slice.to_vec(),
        exec_text: exec_text_slice.to_vec(),
        payload: payload_slice.to_vec(),
        witness: witness_slice.to_vec(),
        approval: approval_slice.to_vec(),
    })
}
