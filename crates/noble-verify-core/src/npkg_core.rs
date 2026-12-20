#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc`, zero-POSIX, zero-`serde` `.npkg` v1 & v2 fat multi-ISA
//! binary container header, section table, zero-padding gap, BLAKE3, flat symtab, `NFAT`
//! directory, keyless BLAKE3 pin, and SP 800-208 LMS/HSS verifier.
//!
//! Operates strictly on `&[u8]` slices with ZERO filesystem, OS, or POSIX calls.
//!
//! TCB Invariants:
//! - `#![no_std]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` wildcards,
//!   ZERO raw `bool` parameters, ZERO `unwrap()`/`expect()`/`panic!()` in production code.
//! - Exhaustive closed enums (`NpkgCoreAuth`, `NpkgContainerFormat`, `NpkgElfKind`,
//!   `NpkgFatLayoutMode`, `NpkgCoreIsaProfile`, `NpkgCoreErrorKind`).
//! - Sealed private-field [`NpkgContainerView`] minted SOLELY by [`verify_npkg_container_bytes`]
//!   after complete structural integrity + authentication verification.

use alloc::{
    borrow::ToOwned,
    collections::BTreeSet,
    format,
    string::String,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le, validate_isa_code_slice, TargetIsa,
    ELF_MAGIC,
};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatCoreError, NfatSliceEntry, MAX_NFAT_SLICES, NFAT_HEADER_BYTES, NFAT_MAGIC,
    NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_elf_core::npkg_header_core::{
    validate_npkg_file_sections_disjoint, validate_npkg_header_geometry, NpkgHeaderCoreError,
};

use crate::pqc_lms::{
    ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature, VerifiedHssAudit, VerifiedLmsSignature,
};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00";
pub const NPKG_MAGIC_V2: [u8; 8] = *b"NPKG\x02\x00\x00\x00";
pub const NPKG_VERSION: u32 = 1;
pub const NPKG_VERSION_V2: u32 = 2;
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

pub const NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const NPKG_FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const NPKG_FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const NPKG_FLAG_ELF_EXEC: u32 = 1 << 3;
pub const NPKG_FLAG_ELF_DYN: u32 = 1 << 4;
pub const NPKG_FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
pub const NPKG_KNOWN_FLAGS_MASK: u32 = NPKG_FLAG_HAS_EXEC_TEXT
    | NPKG_FLAG_HAS_WITNESS
    | NPKG_FLAG_HAS_APPROVAL
    | NPKG_FLAG_ELF_EXEC
    | NPKG_FLAG_ELF_DYN
    | NPKG_FLAG_FAT_MULTI_ISA;

pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = *b"NFAT\x01\x00\x00\x00";
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16;
pub const NFAT_SLICE_RECORD_SIZE: usize = 64;

const _: () = assert!(NFAT_PAYLOAD_HEADER_SIZE == NFAT_HEADER_BYTES);
const _: () = assert!(NFAT_SLICE_RECORD_SIZE == NFAT_RECORD_BYTES);
const _: () = assert!(NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as usize);
const _: () = assert!(NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0] && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]);

pub const NPKG_LMS_SIGNING_DOMAIN: &str = "noble-lms-npkg/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-npkg/v2";

/// Exhaustive machine-readable error kind for `.npkg` core container verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgCoreErrorKind {
    TooShort,
    TooLarge,
    BadMagic,
    BadVersion,
    UnknownFlags,
    NonZeroReserved,
    FlagMismatch,
    LengthMismatch,
    HeaderHashMismatch,
    BadSymtab,
    SectionOob,
    Unaligned,
    Overlap,
    PaddingTamper,
    SectionHashMismatch,
    ArtifactHashMismatch,
    BadSymbol,
    SymbolForged,
    DuplicateSymbol,
    UnknownIsa,
    InvalidFat,
    DuplicateIsaProfile,
    SliceHashMismatch,
    SpecIdMismatch,
    ExecTextHashMismatch,
    LmsSignatureInvalid,
}

impl NpkgCoreErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::TooShort => "E_NPKG_CORE_TOO_SHORT",
            Self::TooLarge => "E_NPKG_CORE_TOO_LARGE",
            Self::BadMagic => "E_NPKG_CORE_BAD_MAGIC",
            Self::BadVersion => "E_NPKG_CORE_BAD_VERSION",
            Self::UnknownFlags => "E_NPKG_CORE_UNKNOWN_FLAGS",
            Self::NonZeroReserved => "E_NPKG_CORE_NONZERO_RESERVED",
            Self::FlagMismatch => "E_NPKG_CORE_FLAG_MISMATCH",
            Self::LengthMismatch => "E_NPKG_CORE_LENGTH_MISMATCH",
            Self::HeaderHashMismatch => "E_NPKG_CORE_HEADER_HASH_MISMATCH",
            Self::BadSymtab => "E_NPKG_CORE_BAD_SYMTAB",
            Self::SectionOob => "E_NPKG_CORE_SECTION_OOB",
            Self::Unaligned => "E_NPKG_CORE_UNALIGNED",
            Self::Overlap => "E_NPKG_CORE_OVERLAP",
            Self::PaddingTamper => "E_NPKG_CORE_PADDING_TAMPER",
            Self::SectionHashMismatch => "E_NPKG_CORE_SECTION_HASH_MISMATCH",
            Self::ArtifactHashMismatch => "E_NPKG_CORE_ARTIFACT_HASH_MISMATCH",
            Self::BadSymbol => "E_NPKG_CORE_BAD_SYMBOL",
            Self::SymbolForged => "E_NPKG_CORE_SYMBOL_FORGED",
            Self::DuplicateSymbol => "E_NPKG_CORE_DUPLICATE_SYMBOL",
            Self::UnknownIsa => "E_NPKG_CORE_UNKNOWN_ISA",
            Self::InvalidFat => "E_NPKG_CORE_INVALID_FAT",
            Self::DuplicateIsaProfile => "E_NPKG_CORE_DUPLICATE_ISA_PROFILE",
            Self::SliceHashMismatch => "E_NPKG_CORE_SLICE_HASH_MISMATCH",
            Self::SpecIdMismatch => "E_NPKG_CORE_SPEC_ID_MISMATCH",
            Self::ExecTextHashMismatch => "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH",
            Self::LmsSignatureInvalid => "E_NPKG_CORE_LMS_SIGNATURE_INVALID",
        }
    }
}

/// Structured fail-closed error returned by the `#![no_std]` `.npkg` verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgCoreError {
    pub kind: NpkgCoreErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NpkgCoreError {
    pub fn new(kind: NpkgCoreErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for NpkgCoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NpkgCoreError {}

/// Closed enum classifying the container format version and fat-bundle layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgContainerFormat {
    SingleIsaV1,
    FatMultiIsaV1,
    FatMultiIsaV2,
}

impl NpkgContainerFormat {
    pub const fn layout_mode(self) -> NpkgFatLayoutMode {
        match self {
            Self::SingleIsaV1 => NpkgFatLayoutMode::SingleIsa,
            Self::FatMultiIsaV1 | Self::FatMultiIsaV2 => NpkgFatLayoutMode::FatMultiIsa,
        }
    }

    pub const fn is_fat_multi_isa(self) -> bool {
        match self {
            Self::SingleIsaV1 => false,
            Self::FatMultiIsaV1 | Self::FatMultiIsaV2 => true,
        }
    }
}

/// Closed enum distinguishing single-ISA vs fat multi-ISA layout (replaces raw `bool` flags).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgFatLayoutMode {
    SingleIsa,
    FatMultiIsa,
}

impl NpkgFatLayoutMode {
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::SingleIsa => 0u8,
            Self::FatMultiIsa => 1u8,
        }
    }

    pub const fn from_is_fat_flag(flag_bits: u32) -> Self {
        if (flag_bits & NPKG_FLAG_FAT_MULTI_ISA) != 0 {
            Self::FatMultiIsa
        } else {
            Self::SingleIsa
        }
    }
}

/// Closed enum for the container payload ELF kind declared in header flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgElfKind {
    Exec,
    Dyn,
}

impl NpkgElfKind {
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::Exec => 0u8,
            Self::Dyn => 1u8,
        }
    }
}

/// Closed ISA profile wire enum for `NFAT` multi-ISA directory records.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgCoreIsaProfile { X86_64Avx512Vl, X86_64Avx2, X86_64Baseline, Aarch64Neon, Wasm32, Riscv64 }
impl NpkgCoreIsaProfile {
    pub const fn wire_id(self) -> u32 {
        match self { Self::X86_64Avx512Vl => 1, Self::X86_64Avx2 => 2, Self::X86_64Baseline => 3, Self::Aarch64Neon => 4, Self::Wasm32 => 5, Self::Riscv64 => 6 }
    }
    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id { 1 => Some(Self::X86_64Avx512Vl), 2 => Some(Self::X86_64Avx2), 3 => Some(Self::X86_64Baseline), 4 => Some(Self::Aarch64Neon), 5 => Some(Self::Wasm32), 6 => Some(Self::Riscv64), _ => None }
    }
    pub const fn as_str(self) -> &'static str {
        match self { Self::X86_64Avx512Vl => "x86_64-avx512vl", Self::X86_64Avx2 => "x86_64-avx2", Self::X86_64Baseline => "x86_64-baseline", Self::Aarch64Neon => "aarch64-neon", Self::Wasm32 => "wasm32", Self::Riscv64 => "riscv64" }
    }
    pub fn parse_strict(raw: &str) -> Option<Self> {
        match raw { "x86_64-avx512vl" => Some(Self::X86_64Avx512Vl), "x86_64-avx2" => Some(Self::X86_64Avx2), "x86_64-baseline" => Some(Self::X86_64Baseline), "aarch64-neon" => Some(Self::Aarch64Neon), "wasm32" => Some(Self::Wasm32), "riscv64" => Some(Self::Riscv64), _ => None }
    }
}

/// All 9 fields cryptographically bound by the `"noble-lms-npkg/v1"` signing message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
}

/// Computes the canonical domain-separated `"noble-lms-npkg/v1"` signing message
/// (fixed 283 bytes, strictly `<= LMS_MAX_MSG_BYTES`) binding ALL 9 container identity
/// and integrity fields with ZERO `..` wildcards.
pub fn canonical_npkg_lms_signing_message(inputs: &NpkgLmsSigningInputs) -> Vec<u8> {
    let NpkgLmsSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        layout,
    } = *inputs;

    let cap = NPKG_LMS_SIGNING_DOMAIN
        .len()
        .saturating_add(1)
        .saturating_add(8usize.saturating_mul(33))
        .saturating_add(1);
    let mut msg = Vec::with_capacity(cap);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(&spec_id);
    msg.push(0u8);
    msg.extend_from_slice(&contract_id);
    msg.push(0u8);
    msg.extend_from_slice(&abi_id);
    msg.push(0u8);
    msg.extend_from_slice(&artifact_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&exec_text_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&metadata_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&symtab_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&witness_blake3);
    msg.push(0u8);
    msg.push(layout.wire_byte());
    msg
}

/// All 12 fields cryptographically bound by the `"noble-lms-npkg/v2"` signing message,
/// extending v1 to also bind `version`, `elf_kind`, and `approval_blake3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV2 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub version: u32,
}

/// Computes the canonical domain-separated `"noble-lms-npkg/v2"` signing message
/// (fixed 321 bytes, strictly `<= LMS_MAX_MSG_BYTES`) binding ALL 12 container identity,
/// version, ELF kind, approval digest, and section integrity fields with ZERO `..` wildcards.
pub fn canonical_npkg_lms_signing_message_v2(inputs: &NpkgLmsSigningInputsV2) -> Vec<u8> {
    let NpkgLmsSigningInputsV2 {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        approval_blake3,
        layout,
        elf_kind,
        version,
    } = *inputs;

    let cap = NPKG_LMS_SIGNING_DOMAIN_V2
        .len()
        .saturating_add(1)
        .saturating_add(9usize.saturating_mul(33))
        .saturating_add(6);
    let mut msg = Vec::with_capacity(cap);
    msg.extend_from_slice(NPKG_LMS_SIGNING_DOMAIN_V2.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(&spec_id);
    msg.push(0u8);
    msg.extend_from_slice(&contract_id);
    msg.push(0u8);
    msg.extend_from_slice(&abi_id);
    msg.push(0u8);
    msg.extend_from_slice(&artifact_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&exec_text_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&metadata_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&symtab_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&witness_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&approval_blake3);
    msg.push(0u8);
    msg.push(layout.wire_byte());
    msg.push(elf_kind.wire_byte());
    msg.extend_from_slice(&version.to_le_bytes());
    msg
}

/// Closed authentication policy for [`verify_npkg_container_bytes`] (zero unauthenticated variant).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    /// Keyless zero-trust BLAKE3 pin: verifies `spec_id`, `exec_text_blake3`, and optional
    /// `artifact_blake3` in constant time against caller-pinned 32-byte digests.
    KeylessBlake3Pin {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: [u8; 32],
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    /// Post-quantum SP 800-208 1-level LMS (`H5` / `H10`) verification over the canonical
    /// `"noble-lms-npkg/v1"` message binding all 9 container identity/section digests.
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    /// Post-quantum SP 800-208 2-level HSS (`L = 2`, `H5` / `H10`) verification over the
    /// canonical `"noble-lms-npkg/v1"` message binding all 9 container identity/section digests.
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
    /// Post-quantum SP 800-208 1-level LMS (`H5` / `H10`) verification over the canonical
    /// `"noble-lms-npkg/v2"` message binding v1 fields plus `version`, `elf_kind`, and `approval_blake3`.
    PinnedLmsSignatureV2 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    /// Post-quantum SP 800-208 2-level HSS (`L = 2`, `H5` / `H10`) verification over the
    /// canonical `"noble-lms-npkg/v2"` message binding v1 fields plus `version`, `elf_kind`, and `approval_blake3`.
    PinnedHssSignatureV2 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
}

/// Sealed authentication verdict attached to [`NpkgContainerView`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgAuthVerdict {
    /// Keyless mode that checked no byte pin (`.npkg` v3 `ProofReplayWithOptionalPins` with
    /// neither `expected_exec_text_blake3` nor `expected_artifact_blake3`). Nothing about the
    /// publisher or the bytes was authenticated; admission refuses it (audit finding H1).
    Unauthenticated,
    /// Keyless mode that checked at least one consumer-pinned BLAKE3 byte digest.
    KeylessBlake3Pin,
    LmsVerified(VerifiedLmsSignature),
    HssVerified(VerifiedHssAudit),
}

/// Validated flat binary symtab entry inside `.npkg`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFlatSymbolEntry {
    name: String,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa: String,
}

impl NpkgFlatSymbolEntry {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub const fn exec_offset(&self) -> u32 {
        self.exec_offset
    }

    pub const fn size_bytes(&self) -> u32 {
        self.size_bytes
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub fn isa(&self) -> &str {
        &self.isa
    }
}

pub(crate) fn new_flat_symbol_entry_internal(
    name: String, exec_offset: u32, size_bytes: u32, stack_bound_bytes: u32, isa: String,
) -> NpkgFlatSymbolEntry {
    NpkgFlatSymbolEntry { name, exec_offset, size_bytes, stack_bound_bytes, isa }
}

/// Validated `NFAT` multi-ISA slice directory record & verified payload slice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFatSliceRecord<'a> {
    isa_profile: NpkgCoreIsaProfile,
    payload_offset: u64,
    payload_size_bytes: u64,
    artifact_blake3: [u8; 32],
    payload_slice: &'a [u8],
}

impl<'a> NpkgFatSliceRecord<'a> {
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile {
        self.isa_profile
    }

    pub const fn payload_offset(&self) -> u64 {
        self.payload_offset
    }

    pub const fn payload_size_bytes(&self) -> u64 {
        self.payload_size_bytes
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn payload_slice(&self) -> &'a [u8] {
        self.payload_slice
    }
}

pub(crate) fn new_fat_slice_record_internal<'a>(
    isa_profile: NpkgCoreIsaProfile, payload_offset: u64, payload_size_bytes: u64,
    artifact_blake3: [u8; 32], payload_slice: &'a [u8],
) -> NpkgFatSliceRecord<'a> {
    NpkgFatSliceRecord { isa_profile, payload_offset, payload_size_bytes, artifact_blake3, payload_slice }
}

/// Structurally verified (NOT yet caller-authenticated) `.npkg` binary view.
///
/// Exposed so higher-level loaders (such as `noble-embed`) can delegate 100% of binary header,
/// section bounds, zero-gap, BLAKE3, flat symtab, and `NFAT` directory verification to this
/// `#![no_std]` core before applying their own JSON/ELF/policy authentication layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a> {
    format: NpkgContainerFormat,
    version: u32,
    flags: u32,
    elf_kind: NpkgElfKind,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    header_blake3: [u8; 32],
    symtab_blake3: [u8; 32],
    metadata_blake3: [u8; 32],
    payload_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    witness_blake3: [u8; 32],
    approval_blake3: [u8; 32],
    symtab_off: u64,
    symtab_count: u32,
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
    symtab_slice: &'a [u8],
    metadata_slice: &'a [u8],
    payload_slice: &'a [u8],
    exec_text_slice: &'a [u8],
    witness_slice: &'a [u8],
    approval_slice: &'a [u8],
    symbols: Vec<NpkgFlatSymbolEntry>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
}

impl<'a> NpkgStructuralView<'a> {
    pub const fn format(&self) -> NpkgContainerFormat {
        self.format
    }

    pub const fn version(&self) -> u32 {
        self.version
    }

    pub const fn flags(&self) -> u32 {
        self.flags
    }

    pub const fn elf_kind(&self) -> NpkgElfKind {
        self.elf_kind
    }

    pub const fn is_fat_multi_isa(&self) -> bool {
        self.format.is_fat_multi_isa()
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

    pub const fn header_blake3(&self) -> &[u8; 32] {
        &self.header_blake3
    }

    pub const fn symtab_blake3(&self) -> &[u8; 32] {
        &self.symtab_blake3
    }

    pub const fn metadata_blake3(&self) -> &[u8; 32] {
        &self.metadata_blake3
    }

    pub const fn payload_blake3(&self) -> &[u8; 32] {
        &self.payload_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn witness_blake3(&self) -> &[u8; 32] {
        &self.witness_blake3
    }

    pub const fn approval_blake3(&self) -> &[u8; 32] {
        &self.approval_blake3
    }

    pub const fn symtab_off(&self) -> u64 {
        self.symtab_off
    }

    pub const fn symtab_count(&self) -> u32 {
        self.symtab_count
    }

    pub const fn metadata_off(&self) -> u64 {
        self.metadata_off
    }

    pub const fn metadata_len(&self) -> u64 {
        self.metadata_len
    }

    pub const fn payload_off(&self) -> u64 {
        self.payload_off
    }

    pub const fn payload_len(&self) -> u64 {
        self.payload_len
    }

    pub const fn exec_text_off(&self) -> u64 {
        self.exec_text_off
    }

    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    pub const fn witness_off(&self) -> u64 {
        self.witness_off
    }

    pub const fn witness_len(&self) -> u64 {
        self.witness_len
    }

    pub const fn approval_off(&self) -> u64 {
        self.approval_off
    }

    pub const fn approval_len(&self) -> u64 {
        self.approval_len
    }

    pub const fn total_file_len(&self) -> u64 {
        self.total_file_len
    }

    pub const fn symtab_slice(&self) -> &'a [u8] {
        self.symtab_slice
    }

    pub const fn metadata_slice(&self) -> &'a [u8] {
        self.metadata_slice
    }

    pub const fn payload_slice(&self) -> &'a [u8] {
        self.payload_slice
    }

    pub const fn exec_text_slice(&self) -> &'a [u8] {
        self.exec_text_slice
    }

    pub const fn witness_slice(&self) -> &'a [u8] {
        self.witness_slice
    }

    pub const fn approval_slice(&self) -> &'a [u8] {
        self.approval_slice
    }

    pub fn symbols(&self) -> &[NpkgFlatSymbolEntry] {
        &self.symbols
    }

    pub fn fat_slices(&self) -> &[NpkgFatSliceRecord<'a>] {
        &self.fat_slices
    }

    pub fn lms_signing_inputs(&self) -> NpkgLmsSigningInputs {
        NpkgLmsSigningInputs {
            spec_id: self.spec_id,
            contract_id: self.contract_id,
            abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3,
            exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3,
            symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3,
            layout: self.format.layout_mode(),
        }
    }

    pub fn canonical_lms_signing_message(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message(&self.lms_signing_inputs())
    }

    pub fn lms_signing_inputs_v2(&self) -> NpkgLmsSigningInputsV2 {
        NpkgLmsSigningInputsV2 {
            spec_id: self.spec_id,
            contract_id: self.contract_id,
            abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3,
            exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3,
            symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3,
            approval_blake3: self.approval_blake3,
            layout: self.format.layout_mode(),
            elf_kind: self.elf_kind,
            version: self.version,
        }
    }

    pub fn canonical_lms_signing_message_v2(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2())
    }
}

/// Sealed, authenticated `.npkg` v1 / v2 container view minted SOLELY by
/// [`verify_npkg_container_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgContainerView<'a> {
    structure: NpkgStructuralView<'a>,
    auth_verdict: NpkgAuthVerdict,
}

impl<'a> NpkgContainerView<'a> {
    pub const fn structure(&self) -> &NpkgStructuralView<'a> {
        &self.structure
    }

    pub const fn auth_verdict(&self) -> &NpkgAuthVerdict {
        &self.auth_verdict
    }

    pub const fn format(&self) -> NpkgContainerFormat {
        self.structure.format()
    }

    pub const fn version(&self) -> u32 {
        self.structure.version()
    }

    pub const fn flags(&self) -> u32 {
        self.structure.flags()
    }

    pub const fn elf_kind(&self) -> NpkgElfKind {
        self.structure.elf_kind()
    }

    pub const fn is_fat_multi_isa(&self) -> bool {
        self.structure.is_fat_multi_isa()
    }

    pub const fn spec_id(&self) -> &[u8; 32] {
        self.structure.spec_id()
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        self.structure.contract_id()
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        self.structure.abi_id()
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        self.structure.artifact_blake3()
    }

    pub const fn header_blake3(&self) -> &[u8; 32] {
        self.structure.header_blake3()
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        self.structure.exec_text_blake3()
    }

    pub const fn exec_text_off(&self) -> u64 {
        self.structure.exec_text_off()
    }

    pub const fn exec_text_len(&self) -> u64 {
        self.structure.exec_text_len()
    }

    pub const fn payload_off(&self) -> u64 {
        self.structure.payload_off()
    }

    pub const fn payload_len(&self) -> u64 {
        self.structure.payload_len()
    }

    pub const fn symtab_slice(&self) -> &'a [u8] {
        self.structure.symtab_slice()
    }

    pub const fn metadata_slice(&self) -> &'a [u8] {
        self.structure.metadata_slice()
    }

    pub const fn payload_slice(&self) -> &'a [u8] {
        self.structure.payload_slice()
    }

    pub const fn exec_text_slice(&self) -> &'a [u8] {
        self.structure.exec_text_slice()
    }

    pub const fn witness_slice(&self) -> &'a [u8] {
        self.structure.witness_slice()
    }

    pub const fn approval_slice(&self) -> &'a [u8] {
        self.structure.approval_slice()
    }

    pub fn symbols(&self) -> &[NpkgFlatSymbolEntry] {
        self.structure.symbols()
    }

    pub fn fat_slices(&self) -> &[NpkgFatSliceRecord<'a>] {
        self.structure.fat_slices()
    }
}

struct DecodedHeader {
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

fn read_arr_8(bytes: &[u8], off: usize) -> Result<[u8; 8], NpkgCoreError> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))?;
    let mut out = [0u8; 8];
    out.copy_from_slice(slice);
    Ok(out)
}

fn read_arr_32(bytes: &[u8], off: usize) -> Result<[u8; 32], NpkgCoreError> {
    let end = off
        .checked_add(32)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Ok(out)
}

fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, NpkgCoreError> {
    read_u32_le(bytes, off)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))
}

fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, NpkgCoreError> {
    read_u64_le(bytes, off)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))
}

fn decode_header(bytes: &[u8]) -> Result<DecodedHeader, NpkgCoreError> {
    if bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::TooShort,
            format!("input {} B < {NPKG_HEADER_SIZE} B header", bytes.len()),
        ));
    }
    Ok(DecodedHeader {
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

fn checked_slice<'a>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
) -> Result<&'a [u8], NpkgCoreError> {
    if len == 0 {
        if off != 0 {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::SectionOob,
                format!("empty section `{name}` has non-zero offset {off}"),
            ));
        }
        return Ok(&[]);
    }
    let start = usize::try_from(off).map_err(|_| {
        NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} offset overflow"))
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} length overflow"))
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} span overflow"))
    })?;
    bytes.get(start..end).ok_or_else(|| {
        NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} exceeds buffer"))
    })
}

fn verify_zero_gaps(
    buf: &[u8],
    regions: &mut [(usize, usize, &'static str)],
) -> Result<(), NpkgCoreError> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let mut cursor: usize = 0;
    let mut prev_name: &'static str = "start";
    for &(start, end, name) in regions.iter() {
        if start < cursor {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::Overlap,
                format!("regions `{prev_name}` and `{name}` overlap"),
            ));
        }
        for (rel, &b) in buf[cursor..start].iter().enumerate() {
            if b != 0 {
                return Err(NpkgCoreError::new(
                    NpkgCoreErrorKind::PaddingTamper,
                    format!(
                        "non-zero padding byte 0x{b:02x} at offset {}",
                        cursor.saturating_add(rel)
                    ),
                ));
            }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() {
        if b != 0 {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::PaddingTamper,
                format!(
                    "non-zero trailing padding byte 0x{b:02x} at offset {}",
                    cursor.saturating_add(rel)
                ),
            ));
        }
    }
    Ok(())
}

fn decode_nul_padded_str(slice: &[u8], field: &'static str) -> Result<String, NpkgCoreError> {
    let first_nul = slice.iter().position(|&b| b == 0).ok_or_else(|| {
        NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymbol,
            format!("{field} missing NUL terminator"),
        )
    })?;
    if first_nul == 0 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymbol,
            format!("{field} is empty"),
        ));
    }
    if slice[first_nul..].iter().any(|&b| b != 0) {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymbol,
            format!("{field} has non-zero bytes after NUL"),
        ));
    }
    core::str::from_utf8(&slice[0..first_nul])
        .map(ToOwned::to_owned)
        .map_err(|e| {
            NpkgCoreError::new(
                NpkgCoreErrorKind::BadSymbol,
                format!("{field} invalid UTF-8: {e}"),
            )
        })
}

fn map_npkg_header_core_err(err: NpkgHeaderCoreError, context: &'static str) -> NpkgCoreError {
    let kind = match err {
        NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => {
            NpkgCoreErrorKind::TooShort
        }
        NpkgHeaderCoreError::PayloadOverlapsHeader
        | NpkgHeaderCoreError::ExecTextOverlapsHeader
        | NpkgHeaderCoreError::PayloadExecTextOverlap => NpkgCoreErrorKind::Overlap,
        NpkgHeaderCoreError::EmptyPayload
        | NpkgHeaderCoreError::PayloadOverflow
        | NpkgHeaderCoreError::PayloadExceedsFile
        | NpkgHeaderCoreError::TextOverflow
        | NpkgHeaderCoreError::TextExceedsPayload
        | NpkgHeaderCoreError::EmptyExecText
        | NpkgHeaderCoreError::ExecTextOverflow
        | NpkgHeaderCoreError::ExecTextExceedsFile
        | NpkgHeaderCoreError::EmptySlice
        | NpkgHeaderCoreError::SliceOverflow
        | NpkgHeaderCoreError::SliceExceedsPayload
        | NpkgHeaderCoreError::EntryOverflow
        | NpkgHeaderCoreError::EntryExceedsSlice => NpkgCoreErrorKind::SectionOob,
    };
    NpkgCoreError::new(kind, format!("{context} ({err:?})"))
}

fn decode_flat_symtab(
    bytes: &[u8],
    count: u32,
    total_file_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    layout: NpkgFatLayoutMode,
) -> Result<Vec<NpkgFlatSymbolEntry>, NpkgCoreError> {
    if count > NPKG_MAX_SYMBOLS {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymtab,
            format!("symtab_count {count} exceeds cap {NPKG_MAX_SYMBOLS}"),
        ));
    }
    let count_usize = usize::try_from(count).map_err(|_| {
        NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_count overflows usize")
    })?;
    let expected_len = count_usize
        .checked_mul(NPKG_SYMTAB_ENTRY_SIZE)
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab size overflow"))?;
    if bytes.len() != expected_len {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymtab,
            "symtab length mismatch",
        ));
    }

    let mut out = Vec::with_capacity(count_usize);
    let mut seen_single: BTreeSet<String> = BTreeSet::new();
    let mut seen_fat: BTreeSet<(String, String)> = BTreeSet::new();

    for idx in 0..count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &bytes[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded_str(&entry[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let offset = u32::from_le_bytes([entry[64], entry[65], entry[66], entry[67]]);
        let size = u32::from_le_bytes([entry[68], entry[69], entry[70], entry[71]]);
        let stack_bound = u32::from_le_bytes([entry[72], entry[73], entry[74], entry[75]]);
        let reserved = u32::from_le_bytes([entry[76], entry[77], entry[78], entry[79]]);
        if reserved != 0 {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::BadSymbol,
                format!("symtab[{idx}] reserved field non-zero"),
            ));
        }
        if size == 0 {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::BadSymbol,
                format!("symtab[{idx}] `{name}` has zero size"),
            ));
        }
        let header_len_u64 = u64::try_from(NPKG_HEADER_SIZE).map_err(|_| {
            NpkgCoreError::new(NpkgCoreErrorKind::SymbolForged, "header size exceeds u64")
        })?;
        validate_npkg_header_geometry(
            total_file_len,
            header_len_u64,
            exec_text_off,
            exec_text_len,
            u64::from(offset),
            u64::from(size),
        )
        .map_err(|_| {
            NpkgCoreError::new(
                NpkgCoreErrorKind::SymbolForged,
                format!(
                    "symbol `{name}` span [{offset}..+{size}) exceeds exec_text ({exec_text_len})"
                ),
            )
        })?;
        let isa = decode_nul_padded_str(&entry[80..128], "sym.isa")?;
        if isa == "riscv64" || isa.starts_with("riscv64+") || isa.starts_with("riscv64-") {
            validate_isa_code_slice(TargetIsa::Riscv64, u64::from(offset), u64::from(size), exec_text_len)
                .map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, format!("riscv64 symbol `{name}` [{offset}..+{size}) not 4-byte aligned")))?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                if NpkgCoreIsaProfile::parse_strict(&isa).is_none() {
                    return Err(NpkgCoreError::new(
                        NpkgCoreErrorKind::UnknownIsa,
                        format!("fat symtab[{idx}] has unsupported ISA `{isa}`"),
                    ));
                }
                if !seen_fat.insert((name.clone(), isa.clone())) {
                    return Err(NpkgCoreError::new(
                        NpkgCoreErrorKind::DuplicateSymbol,
                        format!("duplicate fat symbol `{name}@{isa}`"),
                    ));
                }
            }
            NpkgFatLayoutMode::SingleIsa => {
                if !seen_single.insert(name.clone()) {
                    return Err(NpkgCoreError::new(
                        NpkgCoreErrorKind::DuplicateSymbol,
                        format!("duplicate symbol `{name}`"),
                    ));
                }
            }
        }
        out.push(NpkgFlatSymbolEntry {
            name,
            exec_offset: offset,
            size_bytes: size,
            stack_bound_bytes: stack_bound,
            isa,
        });
    }
    Ok(out)
}

fn map_nfat_core_err(err: NfatCoreError, context: &'static str) -> NpkgCoreError {
    let kind = match err {
        NfatCoreError::TruncatedHeader
        | NfatCoreError::BadMagic
        | NfatCoreError::NonZeroReserved
        | NfatCoreError::ZeroSlices
        | NfatCoreError::SliceCountExceedsMax
        | NfatCoreError::DirectoryExceedsPayload
        | NfatCoreError::RecordOutOfBounds
        | NfatCoreError::InvalidAlignment
        | NfatCoreError::PaddingGapExceedsMax => NpkgCoreErrorKind::InvalidFat,
        NfatCoreError::EmptySlice
        | NfatCoreError::SliceOverflow
        | NfatCoreError::SliceExceedsPayload => NpkgCoreErrorKind::SectionOob,
        NfatCoreError::SliceOverlapsDirectory | NfatCoreError::SliceOrderOrOverlap => {
            NpkgCoreErrorKind::Overlap
        }
        NfatCoreError::SliceMisaligned => NpkgCoreErrorKind::Unaligned,
        NfatCoreError::DuplicateIsaWireId => NpkgCoreErrorKind::DuplicateIsaProfile,
        NfatCoreError::NonZeroPaddingByte => NpkgCoreErrorKind::PaddingTamper,
    };
    NpkgCoreError::new(kind, format!("{context} ({err:?})"))
}

fn decode_nfat_directory<'a>(payload: &'a [u8]) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgCoreError> {
    let nfat_hdr =
        parse_nfat_header(payload).map_err(|err| map_nfat_core_err(err, "fat directory header"))?;
    let count_usize = usize::try_from(nfat_hdr.slice_count).map_err(|_| {
        NpkgCoreError::new(NpkgCoreErrorKind::InvalidFat, "fat slice count overflow")
    })?;
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| {
        NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, "fat payload len overflows u64")
    })?;

    let mut entries: Vec<NfatSliceEntry> = Vec::with_capacity(count_usize);
    let mut meta: Vec<(NpkgCoreIsaProfile, [u8; 32])> = Vec::with_capacity(count_usize);
    for idx in 0..count_usize {
        let entry = parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count)
            .map_err(|err| map_nfat_core_err(err, "fat directory record"))?;
        let Some(isa_profile) = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id) else {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::UnknownIsa,
                format!("fat directory record[{idx}] unknown ISA wire_id={}", entry.isa_wire_id),
            ));
        };
        let rec_off = NFAT_PAYLOAD_HEADER_SIZE.saturating_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE));
        let rec_b3 = read_arr_32(payload, rec_off.saturating_add(32))?;
        entries.push(entry);
        meta.push((isa_profile, rec_b3));
    }

    let _validated_tbl = verify_nfat_slice_table_and_zero_gaps(
        payload,
        nfat_hdr.dir_end,
        &entries,
        NFAT_SLICE_ALIGN_8,
        payload_len_u64,
    )
    .map_err(|err| map_nfat_core_err(err, "fat slice table & zero gaps"))?;

    let mut records = Vec::with_capacity(count_usize);
    for (entry, (isa_profile, rec_b3)) in entries.into_iter().zip(meta.into_iter()) {
        let slice_bytes = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        if *blake3::hash(slice_bytes).as_bytes() != rec_b3 {
            return Err(NpkgCoreError::new(NpkgCoreErrorKind::SliceHashMismatch, format!("fat slice `{}` artifact BLAKE3 mismatch", isa_profile.as_str())));
        }
        if isa_profile == NpkgCoreIsaProfile::Riscv64 && slice_bytes.starts_with(&ELF_MAGIC) {
            parse_elf64_header_for_isa(slice_bytes, TargetIsa::Riscv64)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("riscv64 fat slice ELF64 e_machine/header invalid: {e:?}")))?;
        }
        records.push(NpkgFatSliceRecord {
            isa_profile,
            payload_offset: entry.offset,
            payload_size_bytes: entry.len,
            artifact_blake3: rec_b3,
            payload_slice: slice_bytes,
        });
    }
    Ok(records)
}

/// Verifies `.npkg` v1 / v2 structural integrity, zero-padding gaps, all 6 section BLAKE3
/// digests, flat symtab bounds, and `NFAT` fat-directory slices strictly in memory (`#![no_std]`).
///
/// NOTE: Does NOT perform caller authentication (keyless pin or LMS/HSS). Call
/// [`verify_npkg_container_bytes`] for full authenticated admission.
pub fn verify_npkg_structural_bytes<'a>(
    npkg_bytes: &'a [u8],
) -> Result<NpkgStructuralView<'a>, NpkgCoreError> {
    if npkg_bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::TooShort,
            format!("input {} B < {NPKG_HEADER_SIZE} B header", npkg_bytes.len()),
        ));
    }
    let file_len_u64 = u64::try_from(npkg_bytes.len())
        .map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::TooLarge, "file size overflows u64"))?;
    if file_len_u64 > NPKG_MAX_FILE_BYTES {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::TooLarge,
            format!("file {file_len_u64} B > max {NPKG_MAX_FILE_BYTES} B"),
        ));
    }

    let DecodedHeader {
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
    } = decode_header(npkg_bytes)?;

    let format = match (magic, version) {
        (m, v) if m == NPKG_MAGIC && v == NPKG_VERSION => {
            match NpkgFatLayoutMode::from_is_fat_flag(flags) {
                NpkgFatLayoutMode::SingleIsa => NpkgContainerFormat::SingleIsaV1,
                NpkgFatLayoutMode::FatMultiIsa => NpkgContainerFormat::FatMultiIsaV1,
            }
        }
        (m, v) if m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2 => {
            if (flags & NPKG_FLAG_FAT_MULTI_ISA) == 0 {
                return Err(NpkgCoreError::new(
                    NpkgCoreErrorKind::FlagMismatch,
                    ".npkg v2 container requires NPKG_FLAG_FAT_MULTI_ISA",
                ));
            }
            NpkgContainerFormat::FatMultiIsaV2
        }
        (m, v) if m == NPKG_MAGIC || m == NPKG_MAGIC_V2 => {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::BadVersion,
                format!("unsupported or mismatched .npkg version {v}"),
            ));
        }
        _ => {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::BadMagic,
                "invalid .npkg magic bytes",
            ));
        }
    };

    if (flags & !NPKG_KNOWN_FLAGS_MASK) != 0 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::UnknownFlags,
            format!("unknown .npkg flags 0x{flags:08x}"),
        ));
    }
    if reserved_zero != 0 || padding_zero != [0u8; 32] {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::NonZeroReserved,
            "header reserved/padding bytes must be zero",
        ));
    }
    let has_elf_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0;
    let has_elf_dyn = (flags & NPKG_FLAG_ELF_DYN) != 0;
    let elf_kind = match (has_elf_exec, has_elf_dyn) {
        (true, false) => NpkgElfKind::Exec,
        (false, true) => NpkgElfKind::Dyn,
        (false, false) | (true, true) => {
            return Err(NpkgCoreError::new(
                NpkgCoreErrorKind::FlagMismatch,
                "exactly one of ELF_EXEC or ELF_DYN must be set",
            ));
        }
    };
    if total_file_len != file_len_u64 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::LengthMismatch,
            format!("header total_file_len {total_file_len} != actual {file_len_u64}"),
        ));
    }
    if *blake3::hash(&npkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes() != header_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::HeaderHashMismatch,
            "header BLAKE3 mismatch",
        ));
    }
    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE)
        || symtab_count > NPKG_MAX_SYMBOLS
    {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::BadSymtab,
            "invalid symtab entry size or symbol count",
        ));
    }
    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionOob,
            "invalid metadata length",
        ));
    }
    if payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::Unaligned,
            "payload empty or not 4096-byte aligned",
        ));
    }
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::FlagMismatch,
            "header section flags disagree with section lengths",
        ));
    }
    if exec_text_len == 0 || exec_text_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::Unaligned,
            "exec_text empty or not 4096-byte aligned",
        ));
    }

    let header_len_u64 = u64::try_from(NPKG_HEADER_SIZE)
        .map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "header size exceeds u64"))?;
    validate_npkg_file_sections_disjoint(
        file_len_u64,
        header_len_u64,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
    )
    .map_err(|err| map_npkg_header_core_err(err, "npkg header/payload/exec_text geometry"))?;

    let symtab_len = u64::from(symtab_count)
        .checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| {
            NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_len overflow")
        })?;

    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;

    let mut regions: Vec<(usize, usize, &'static str)> = Vec::with_capacity(7);
    regions.push((0, NPKG_HEADER_SIZE, "header"));
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"),
        (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"),
        (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"),
        (approval_off, approval_len, "approval"),
    ] {
        if len > 0 {
            let start = usize::try_from(off).map_err(|_| {
                NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} offset overflow"))
            })?;
            let sz = usize::try_from(len).map_err(|_| {
                NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} len overflow"))
            })?;
            let end = start.checked_add(sz).ok_or_else(|| {
                NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} end overflow"))
            })?;
            regions.push((start, end, name));
        }
    }
    verify_zero_gaps(npkg_bytes, &mut regions)?;

    if *blake3::hash(symtab_slice).as_bytes() != symtab_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "symtab BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(metadata_slice).as_bytes() != metadata_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "metadata BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(exec_text_slice).as_bytes() != exec_text_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "exec_text BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(payload_slice).as_bytes() != payload_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "payload BLAKE3 mismatch",
        ));
    }
    if artifact_blake3 != payload_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::ArtifactHashMismatch,
            "header artifact_blake3 != payload_blake3",
        ));
    }
    if *blake3::hash(witness_slice).as_bytes() != witness_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "witness BLAKE3 mismatch",
        ));
    }
    if *blake3::hash(approval_slice).as_bytes() != approval_blake3 {
        return Err(NpkgCoreError::new(
            NpkgCoreErrorKind::SectionHashMismatch,
            "approval BLAKE3 mismatch",
        ));
    }

    let layout = format.layout_mode();
    let symbols = decode_flat_symtab(
        symtab_slice,
        symtab_count,
        total_file_len,
        exec_text_off,
        exec_text_len,
        layout,
    )?;
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => Vec::new(),
        NpkgFatLayoutMode::FatMultiIsa => decode_nfat_directory(payload_slice)?,
    };

    Ok(NpkgStructuralView {
        format,
        version,
        flags,
        elf_kind,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        header_blake3,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        symtab_off,
        symtab_count,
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
        symtab_slice,
        metadata_slice,
        payload_slice,
        exec_text_slice,
        witness_slice,
        approval_slice,
        symbols,
        fat_slices,
    })
}

/// Pure `#![no_std]` zero-POSIX `.npkg` v1 & v2 container verifier operating strictly on `&[u8]`.
///
/// Verifies complete binary structure, header/section BLAKE3 integrity, zero-padding gaps,
/// flat symtab, `NFAT` multi-ISA directory (when fat), AND closed-enum authentication
/// (`KeylessBlake3Pin`, `PinnedLmsSignature`, or `PinnedHssSignature`) before returning the
/// sealed [`NpkgContainerView`].
pub fn verify_npkg_container_bytes<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
    let structure = verify_npkg_structural_bytes(npkg_bytes)?;

    let auth_verdict = match auth {
        NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            if !ct_root_eq(structure.spec_id(), expected_spec_id) {
                return Err(NpkgCoreError::new(
                    NpkgCoreErrorKind::SpecIdMismatch,
                    "container spec_id disagrees with pinned BLAKE3 spec_id",
                ));
            }
            if !ct_root_eq(structure.exec_text_blake3(), expected_exec_text_blake3) {
                return Err(NpkgCoreError::new(
                    NpkgCoreErrorKind::ExecTextHashMismatch,
                    "container exec_text_blake3 disagrees with pinned BLAKE3 digest",
                ));
            }
            if let Some(expected_art) = expected_artifact_blake3 {
                if !ct_root_eq(structure.artifact_blake3(), expected_art) {
                    return Err(NpkgCoreError::new(
                        NpkgCoreErrorKind::ArtifactHashMismatch,
                        "container artifact_blake3 disagrees with pinned BLAKE3 digest",
                    ));
                }
            }
            NpkgAuthVerdict::KeylessBlake3Pin
        }
        NpkgCoreAuth::PinnedLmsSignature { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message();
            let verified = verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 LMS verification failed: {e}"),
                )
            })?;
            NpkgAuthVerdict::LmsVerified(verified)
        }
        NpkgCoreAuth::PinnedHssSignature { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message();
            let audit = verify_hss_signature(pubkey, &msg, signature).map_err(|e| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 HSS verification failed: {e}"),
                )
            })?;
            NpkgAuthVerdict::HssVerified(audit)
        }
        NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message_v2();
            let verified = verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 LMS v2 verification failed: {e}"),
                )
            })?;
            NpkgAuthVerdict::LmsVerified(verified)
        }
        NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message_v2();
            let audit = verify_hss_signature(pubkey, &msg, signature).map_err(|e| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::LmsSignatureInvalid,
                    format!("SP 800-208 HSS v2 verification failed: {e}"),
                )
            })?;
            NpkgAuthVerdict::HssVerified(audit)
        }
    };

    Ok(NpkgContainerView {
        structure,
        auth_verdict,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pqc_lms::test_signer::TestLmsTree;
    use crate::pqc_lms::LmsTreeHeight;
    use alloc::vec;

    fn align_up(v: usize, align: usize) -> usize {
        (v + align - 1) / align * align
    }

    fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
        let mut e = [0u8; 128];
        e[..name.len()].copy_from_slice(name.as_bytes());
        e[64..68].copy_from_slice(&off.to_le_bytes());
        e[68..72].copy_from_slice(&size.to_le_bytes());
        e[72..76].copy_from_slice(&stack.to_le_bytes());
        e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
        e
    }

    fn build_npkg_fixture(
        magic: [u8; 8],
        version: u32,
        extra_flags: u32,
        spec_id: [u8; 32],
        symtab: &[u8],
        symtab_count: u32,
        metadata: &[u8],
        exec_text: &[u8],
        payload: &[u8],
    ) -> Vec<u8> {
        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = out.len() as u64;
        out.extend_from_slice(symtab);
        let metadata_off = align_up(out.len(), 8);
        out.resize(metadata_off, 0);
        out.extend_from_slice(metadata);
        let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(exec_text_off, 0);
        out.extend_from_slice(exec_text);
        let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(payload_off, 0);
        out.extend_from_slice(payload);

        let total_len = out.len() as u64;
        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | extra_flags;
        let contract_id = *blake3::hash(b"test-contract-id").as_bytes();
        let abi_id = *blake3::hash(b"test-abi-id").as_bytes();
        let payload_b3 = *blake3::hash(payload).as_bytes();
        let symtab_b3 = *blake3::hash(symtab).as_bytes();
        let meta_b3 = *blake3::hash(metadata).as_bytes();
        let exec_b3 = *blake3::hash(exec_text).as_bytes();
        let empty_b3 = *blake3::hash(&[]).as_bytes();

        out[0..8].copy_from_slice(&magic);
        out[8..12].copy_from_slice(&version.to_le_bytes());
        out[12..16].copy_from_slice(&flags.to_le_bytes());
        out[16..48].copy_from_slice(&spec_id);
        out[48..80].copy_from_slice(&contract_id);
        out[80..112].copy_from_slice(&abi_id);
        out[112..144].copy_from_slice(&payload_b3);
        out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
        out[152..156].copy_from_slice(&symtab_count.to_le_bytes());
        out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
        out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
        out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
        out[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
        out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        out[240..248].copy_from_slice(&total_len.to_le_bytes());
        out[256..288].copy_from_slice(&symtab_b3);
        out[288..320].copy_from_slice(&meta_b3);
        out[320..352].copy_from_slice(&payload_b3);
        out[352..384].copy_from_slice(&exec_b3);
        out[384..416].copy_from_slice(&empty_b3);
        out[416..448].copy_from_slice(&empty_b3);
        let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        out[480..512].copy_from_slice(&hdr_b3);
        out
    }

    fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
        let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
        let mut out = vec![0u8; dir_end];
        out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
        out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
        for (idx, &(profile, bytes)) in slices.iter().enumerate() {
            let off = align_up(out.len(), 16);
            out.resize(off, 0);
            out.extend_from_slice(bytes);
            let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
            out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
            out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
            out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
            let b3 = *blake3::hash(bytes).as_bytes();
            out[rec + 32..rec + 64].copy_from_slice(&b3);
        }
        out
    }

    #[test]
    fn valid_v1_single_isa_keyless_lms_and_hss_and_tamper_kills() {
        let spec_id = *blake3::hash(b"spec-v1-blake3").as_bytes();
        let exec_text = [0x90u8, 0xc3u8, 0x90u8, 0xc3u8];
        let payload = b"\x7fELF-mock-payload-bytes";
        let sym = make_symtab_entry("noble_k", 0, 4, 0, "x86_64-baseline");
        let meta = br#"{"schema":"npkg-metadata/v1"}"#;
        let container = build_npkg_fixture(
            NPKG_MAGIC,
            NPKG_VERSION,
            0,
            spec_id,
            &sym,
            1,
            meta,
            &exec_text,
            payload,
        );

        let exec_b3 = *blake3::hash(&exec_text).as_bytes();
        let art_b3 = *blake3::hash(payload).as_bytes();

        // 1. Keyless BLAKE3 pin passes
        let view = verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(art_b3),
            },
        )
        .expect("valid v1 keyless");
        assert_eq!(view.format(), NpkgContainerFormat::SingleIsaV1);
        assert_eq!(view.elf_kind(), NpkgElfKind::Dyn);
        assert_eq!(view.exec_text_slice(), &exec_text);
        assert_eq!(view.payload_slice(), payload);
        assert_eq!(view.symbols().len(), 1);
        assert_eq!(view.symbols()[0].name(), "noble_k");

        // 2. SP 800-208 LMS H5 signature verification passes
        let tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x12u8; 16],
            [0x34u8; 32],
            &[3],
        );
        let pk = tree.public_key();
        let msg = view.structure().canonical_lms_signing_message();
        let sig = tree.sign(3, [0x56u8; 32], &msg);
        let lms_view = verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::PinnedLmsSignature {
                pubkey: &pk,
                signature: &sig,
            },
        )
        .expect("valid v1 LMS");
        assert!(matches!(lms_view.auth_verdict(), NpkgAuthVerdict::LmsVerified(v) if v.leaf_index_q() == 3));

        // 3. SP 800-208 2-level HSS signature verification passes
        let child = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x78u8; 16],
            [0x9au8; 32],
            &[9],
        );
        let root_pk = HssPublicKey::from_top_lms_pubkey(pk.clone());
        let child_pk = child.public_key();
        let sig0 = tree.sign(3, [0xabu8; 32], &child_pk.to_bytes());
        let sig1 = child.sign(9, [0xcdu8; 32], &msg);
        let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1).expect("HSS sig");
        let hss_view = verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::PinnedHssSignature {
                pubkey: &root_pk,
                signature: &hss_sig,
            },
        )
        .expect("valid v1 HSS");
        assert!(matches!(hss_view.auth_verdict(), NpkgAuthVerdict::HssVerified(a) if a.level1_leaf_q() == 9));

        // 4. 1-bit tamper in exec_text -> SectionHashMismatch
        let mut tampered_exec = container.clone();
        let exec_off = view.exec_text_off() as usize;
        tampered_exec[exec_off] ^= 0x01;
        assert_eq!(
            verify_npkg_container_bytes(
                &tampered_exec,
                &NpkgCoreAuth::PinnedLmsSignature {
                    pubkey: &pk,
                    signature: &sig,
                },
            )
            .unwrap_err()
            .kind,
            NpkgCoreErrorKind::SectionHashMismatch
        );

        // 5. 1-bit tamper in header -> HeaderHashMismatch
        let mut tampered_hdr = container.clone();
        tampered_hdr[20] ^= 0x80;
        assert_eq!(
            verify_npkg_structural_bytes(&tampered_hdr).unwrap_err().kind,
            NpkgCoreErrorKind::HeaderHashMismatch
        );

        // 6. 1-bit tamper in zero-padding gap -> PaddingTamper
        let mut tampered_gap = container.clone();
        tampered_gap[exec_off - 1] = 0xff;
        assert_eq!(
            verify_npkg_structural_bytes(&tampered_gap).unwrap_err().kind,
            NpkgCoreErrorKind::PaddingTamper
        );

        // 7. Truncation / length mismatch -> TooShort / LengthMismatch
        assert_eq!(
            verify_npkg_structural_bytes(&container[..100]).unwrap_err().kind,
            NpkgCoreErrorKind::TooShort
        );
        assert_eq!(
            verify_npkg_structural_bytes(&container[..container.len() - 1])
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::LengthMismatch
        );

        // 8. Wrong keyless pin -> SpecIdMismatch / ExecTextHashMismatch
        let mut wrong_spec = spec_id;
        wrong_spec[0] ^= 0x01;
        assert_eq!(
            verify_npkg_container_bytes(
                &container,
                &NpkgCoreAuth::KeylessBlake3Pin {
                    expected_spec_id: wrong_spec,
                    expected_exec_text_blake3: exec_b3,
                    expected_artifact_blake3: None,
                },
            )
            .unwrap_err()
            .kind,
            NpkgCoreErrorKind::SpecIdMismatch
        );
    }

    #[test]
    fn valid_v2_fat_multi_isa_container_and_tamper_rejection() {
        let spec_id = *blake3::hash(b"spec-v2-fat-multi-isa").as_bytes();
        let x86_art = b"x86-64-avx512-elf-slice";
        let arm_art = b"aarch64-neon-elf-slice";
        let nfat_payload = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_art),
            (NpkgCoreIsaProfile::Aarch64Neon, arm_art),
        ]);

        let mut exec_text = vec![0u8; 4096 + 8];
        exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
        exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);

        let mut symtab = Vec::new();
        symtab.extend_from_slice(&make_symtab_entry("noble_blake3", 0, 4, 0, "x86_64-avx512vl"));
        symtab.extend_from_slice(&make_symtab_entry("noble_blake3", 4096, 8, 0, "aarch64-neon"));
        let meta = br#"{"schema":"npkg-fat-metadata/v1"}"#;

        let container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &nfat_payload,
        );
        let exec_b3 = *blake3::hash(&exec_text).as_bytes();
        let view = verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: None,
            },
        )
        .expect("valid v2 fat container");
        assert_eq!(view.format(), NpkgContainerFormat::FatMultiIsaV2);
        assert!(view.is_fat_multi_isa());
        assert_eq!(view.fat_slices().len(), 2);
        assert_eq!(
            view.fat_slices()[0].isa_profile(),
            NpkgCoreIsaProfile::X86_64Avx512Vl
        );
        assert_eq!(view.fat_slices()[0].payload_slice(), x86_art);
        assert_eq!(
            view.fat_slices()[1].isa_profile(),
            NpkgCoreIsaProfile::Aarch64Neon
        );
        assert_eq!(view.fat_slices()[1].payload_slice(), arm_art);

        // v2 magic with v1 version -> BadVersion
        let mut bad_ver = container.clone();
        bad_ver[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        assert_eq!(
            verify_npkg_structural_bytes(&bad_ver).unwrap_err().kind,
            NpkgCoreErrorKind::BadVersion
        );

        // Tamper inside NFAT slice with recomputed outer header/payload hash -> SliceHashMismatch
        let mut bad_nfat = nfat_payload.clone();
        let last = bad_nfat.len() - 1;
        bad_nfat[last] ^= 0x01;
        let tampered_slice_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &bad_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&tampered_slice_container)
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::SliceHashMismatch
        );

        // Forged symbol span exceeding exec_text_len -> SymbolForged via Verus npkg_header_core.
        let forged_sym = make_symtab_entry("forged_oob", 0, 8192, 0, "x86_64-avx512vl");
        let forged_sym_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &forged_sym,
            1,
            meta,
            &exec_text,
            &nfat_payload,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&forged_sym_container)
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::SymbolForged
        );

        // Fat v2 slice escaping payload_len -> SectionOob via Verus validate_npkg_v2_slice_entry.
        let mut oob_nfat = nfat_payload.clone();
        let rec0 = NFAT_PAYLOAD_HEADER_SIZE;
        let oob_len = (oob_nfat.len() as u64) + 64;
        oob_nfat[rec0 + 16..rec0 + 24].copy_from_slice(&oob_len.to_le_bytes());
        let oob_slice_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &oob_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&oob_slice_container)
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::SectionOob
        );

        // Duplicate ISA wire_id in NFAT directory -> DuplicateIsaProfile via Verus nld1_nfat_core.
        let mut dup_isa_nfat = nfat_payload.clone();
        let rec1 = NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE;
        dup_isa_nfat[rec1..rec1 + 4]
            .copy_from_slice(&NpkgCoreIsaProfile::X86_64Avx512Vl.wire_id().to_le_bytes());
        let dup_isa_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &dup_isa_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&dup_isa_container)
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::DuplicateIsaProfile
        );

        // Overlapping NFAT slice 1 -> Overlap via Verus validate_nfat_slice_table.
        let mut ov_nfat = nfat_payload.clone();
        let rec0_off = u64::from_le_bytes(ov_nfat[rec0 + 8..rec0 + 16].try_into().unwrap());
        ov_nfat[rec1 + 8..rec1 + 16].copy_from_slice(&rec0_off.to_le_bytes());
        let ov_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &ov_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&ov_container).unwrap_err().kind,
            NpkgCoreErrorKind::Overlap
        );

        // Non-zero inter-slice padding byte -> PaddingTamper via Verus verify_nfat_slice_table_and_zero_gaps.
        let mut dirty_nfat = nfat_payload.clone();
        let slice0_end = (rec0_off as usize) + x86_art.len();
        dirty_nfat[slice0_end] = 0x55;
        let dirty_container = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec_id,
            &symtab,
            2,
            meta,
            &exec_text,
            &dirty_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&dirty_container)
                .unwrap_err()
                .kind,
            NpkgCoreErrorKind::PaddingTamper
        );
    }

    #[test]
    fn p2_7_lms_signing_message_v2_binds_version_elf_kind_and_approval_blake3() {
        let spec_id = [0x21u8; 32];
        let exec_text = [0x90u8, 0xC3];
        let symtab = make_symtab_entry("f", 0, 2, 0, "x86_64-baseline");
        let meta = br#"{"schema":"noble-pinned-spec-manifest/v2"}"#;
        let payload = [0x7fu8, b'E', b'L', b'F', 2, 1, 1, 0];

        let container = build_npkg_fixture(
            NPKG_MAGIC,
            NPKG_VERSION,
            NPKG_FLAG_ELF_DYN,
            spec_id,
            &symtab,
            1,
            meta,
            &exec_text,
            &payload,
        );
        let view = verify_npkg_structural_bytes(&container).expect("valid v1 container");
        let v2_msg = view.canonical_lms_signing_message_v2();
        assert_eq!(v2_msg.len(), 321);
        assert!(v2_msg.starts_with(NPKG_LMS_SIGNING_DOMAIN_V2.as_bytes()));

        let tree = TestLmsTree::from_seed_for_leaves(
            LmsTreeHeight::H5,
            [0x11u8; 16],
            [0x22u8; 32],
            &[0],
        );
        let pk = tree.public_key();
        let sig_v2 = tree.sign(0, [0x33u8; 32], &v2_msg);

        verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::PinnedLmsSignatureV2 {
                pubkey: &pk,
                signature: &sig_v2,
            },
        )
        .expect("PinnedLmsSignatureV2 must verify authentic container");

        // Changing elf_kind from Dyn to Exec (with recomputed header_blake3) MUST invalidate the v2 signature!
        let mut exec_container = container.clone();
        let exec_flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_EXEC;
        exec_container[12..16].copy_from_slice(&exec_flags.to_le_bytes());
        let exec_hdr_b3 = *blake3::hash(&exec_container[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        exec_container[480..512].copy_from_slice(&exec_hdr_b3);
        assert_eq!(
            verify_npkg_container_bytes(
                &exec_container,
                &NpkgCoreAuth::PinnedLmsSignatureV2 {
                    pubkey: &pk,
                    signature: &sig_v2,
                },
            )
            .unwrap_err()
            .kind,
            NpkgCoreErrorKind::LmsSignatureInvalid
        );

        // Changing version or approval_blake3 in NpkgLmsSigningInputsV2 changes the message bytes!
        let mut altered = view.lms_signing_inputs_v2();
        altered.approval_blake3[0] ^= 0x01;
        assert_ne!(canonical_npkg_lms_signing_message_v2(&altered), v2_msg);
        let mut altered_ver = view.lms_signing_inputs_v2();
        altered_ver.version = NPKG_VERSION_V2;
        assert_ne!(canonical_npkg_lms_signing_message_v2(&altered_ver), v2_msg);
    }
}
