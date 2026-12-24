#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` `.npkg` v1 & v2 container header, section table, zero-padding gap,
//! BLAKE3, flat symtab, `NFAT` directory, keyless BLAKE3 pin, and SP 800-208 LMS/HSS verifier.

use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec::Vec};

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
use crate::recipe::{define_kind_error, delegate_getters, impl_getters};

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
pub const NPKG_KNOWN_FLAGS_MASK: u32 = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_WITNESS
    | NPKG_FLAG_HAS_APPROVAL | NPKG_FLAG_ELF_EXEC | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;

pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = *b"NFAT\x01\x00\x00\x00";
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16;
pub const NFAT_SLICE_RECORD_SIZE: usize = 64;

const _: () = assert!(NFAT_PAYLOAD_HEADER_SIZE == NFAT_HEADER_BYTES);
const _: () = assert!(NFAT_SLICE_RECORD_SIZE == NFAT_RECORD_BYTES);
const _: () = assert!(NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as usize);
const _: () = assert!(NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0] && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]);

pub const NPKG_LMS_SIGNING_DOMAIN: &str = "noble-lms-npkg/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-npkg/v2";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgCoreErrorKind {
    TooShort, TooLarge, BadMagic, BadVersion, UnknownFlags, NonZeroReserved, FlagMismatch,
    LengthMismatch, HeaderHashMismatch, BadSymtab, SectionOob, Unaligned, Overlap, PaddingTamper,
    SectionHashMismatch, ArtifactHashMismatch, BadSymbol, SymbolForged, DuplicateSymbol,
    UnknownIsa, InvalidFat, DuplicateIsaProfile, SliceHashMismatch, SpecIdMismatch,
    ExecTextHashMismatch, LmsSignatureInvalid,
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

define_kind_error!(NpkgCoreError, NpkgCoreErrorKind);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgContainerFormat { SingleIsaV1, FatMultiIsaV1, FatMultiIsaV2 }
impl NpkgContainerFormat {
    pub const fn layout_mode(self) -> NpkgFatLayoutMode {
        match self { Self::SingleIsaV1 => NpkgFatLayoutMode::SingleIsa, Self::FatMultiIsaV1 | Self::FatMultiIsaV2 => NpkgFatLayoutMode::FatMultiIsa }
    }
    pub const fn is_fat_multi_isa(self) -> bool { !matches!(self, Self::SingleIsaV1) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgFatLayoutMode { SingleIsa, FatMultiIsa }
impl NpkgFatLayoutMode {
    pub const fn wire_byte(self) -> u8 { match self { Self::SingleIsa => 0u8, Self::FatMultiIsa => 1u8 } }
    pub const fn from_is_fat_flag(flag_bits: u32) -> Self {
        if (flag_bits & NPKG_FLAG_FAT_MULTI_ISA) != 0 { Self::FatMultiIsa } else { Self::SingleIsa }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgElfKind { Exec, Dyn }
impl NpkgElfKind {
    pub const fn wire_byte(self) -> u8 { match self { Self::Exec => 0u8, Self::Dyn => 1u8 } }
}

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

fn build_npkg_lms_msg(domain: &str, digests: &[&[u8; 32]], tail: &[u8]) -> Vec<u8> {
    let cap = domain.len().saturating_add(1).saturating_add(digests.len().saturating_mul(33)).saturating_add(tail.len());
    let mut msg = Vec::with_capacity(cap);
    msg.extend_from_slice(domain.as_bytes());
    msg.push(0u8);
    for d in digests { msg.extend_from_slice(*d); msg.push(0u8); }
    msg.extend_from_slice(tail);
    msg
}

pub fn canonical_npkg_lms_signing_message(inputs: &NpkgLmsSigningInputs) -> Vec<u8> {
    let NpkgLmsSigningInputs {
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, layout,
    } = inputs;
    build_npkg_lms_msg(
        NPKG_LMS_SIGNING_DOMAIN,
        &[spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3],
        &[layout.wire_byte()],
    )
}

pub fn canonical_npkg_lms_signing_message_v2(inputs: &NpkgLmsSigningInputsV2) -> Vec<u8> {
    let NpkgLmsSigningInputsV2 {
        spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
        symtab_blake3, witness_blake3, approval_blake3, layout, elf_kind, version,
    } = inputs;
    let ver = version.to_le_bytes();
    build_npkg_lms_msg(
        NPKG_LMS_SIGNING_DOMAIN_V2,
        &[spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, approval_blake3],
        &[layout.wire_byte(), elf_kind.wire_byte(), ver[0], ver[1], ver[2], ver[3]],
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    KeylessBlake3Pin {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: [u8; 32],
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignature { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature },
    PinnedHssSignature { pubkey: &'a HssPublicKey, signature: &'a HssSignature },
    PinnedLmsSignatureV2 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature },
    PinnedHssSignatureV2 { pubkey: &'a HssPublicKey, signature: &'a HssSignature },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgAuthVerdict {
    Unauthenticated,
    KeylessBlake3Pin,
    LmsVerified(VerifiedLmsSignature),
    HssVerified(VerifiedHssAudit),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFlatSymbolEntry {
    name: String,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa: String,
}

impl_getters!(NpkgFlatSymbolEntry {
    ref name: str,
    copy exec_offset: u32,
    copy size_bytes: u32,
    copy stack_bound_bytes: u32,
    ref isa: str,
});

pub(crate) fn new_flat_symbol_entry_internal(
    name: String, exec_offset: u32, size_bytes: u32, stack_bound_bytes: u32, isa: String,
) -> NpkgFlatSymbolEntry {
    NpkgFlatSymbolEntry { name, exec_offset, size_bytes, stack_bound_bytes, isa }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFatSliceRecord<'a> {
    isa_profile: NpkgCoreIsaProfile,
    payload_offset: u64,
    payload_size_bytes: u64,
    artifact_blake3: [u8; 32],
    payload_slice: &'a [u8],
}

impl_getters!(NpkgFatSliceRecord<'a> {
    copy isa_profile: NpkgCoreIsaProfile,
    copy payload_offset: u64,
    copy payload_size_bytes: u64,
    cref artifact_blake3: [u8; 32],
    copy payload_slice: &'a [u8],
});

pub(crate) fn new_fat_slice_record_internal<'a>(
    isa_profile: NpkgCoreIsaProfile, payload_offset: u64, payload_size_bytes: u64,
    artifact_blake3: [u8; 32], payload_slice: &'a [u8],
) -> NpkgFatSliceRecord<'a> {
    NpkgFatSliceRecord { isa_profile, payload_offset, payload_size_bytes, artifact_blake3, payload_slice }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a> {
    format: NpkgContainerFormat, version: u32, flags: u32, elf_kind: NpkgElfKind,
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], artifact_blake3: [u8; 32],
    header_blake3: [u8; 32], symtab_blake3: [u8; 32], metadata_blake3: [u8; 32],
    payload_blake3: [u8; 32], exec_text_blake3: [u8; 32], witness_blake3: [u8; 32],
    approval_blake3: [u8; 32],
    symtab_off: u64, symtab_count: u32, metadata_off: u64, metadata_len: u64,
    payload_off: u64, payload_len: u64, exec_text_off: u64, exec_text_len: u64,
    witness_off: u64, witness_len: u64, approval_off: u64, approval_len: u64, total_file_len: u64,
    symtab_slice: &'a [u8], metadata_slice: &'a [u8], payload_slice: &'a [u8],
    exec_text_slice: &'a [u8], witness_slice: &'a [u8], approval_slice: &'a [u8],
    symbols: Vec<NpkgFlatSymbolEntry>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
}

impl_getters!(NpkgStructuralView<'a> {
    copy format: NpkgContainerFormat, copy version: u32, copy flags: u32, copy elf_kind: NpkgElfKind,
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32], cref artifact_blake3: [u8; 32],
    cref header_blake3: [u8; 32], cref symtab_blake3: [u8; 32], cref metadata_blake3: [u8; 32],
    cref payload_blake3: [u8; 32], cref exec_text_blake3: [u8; 32], cref witness_blake3: [u8; 32],
    cref approval_blake3: [u8; 32],
    copy symtab_off: u64, copy symtab_count: u32, copy metadata_off: u64, copy metadata_len: u64,
    copy payload_off: u64, copy payload_len: u64, copy exec_text_off: u64, copy exec_text_len: u64,
    copy witness_off: u64, copy witness_len: u64, copy approval_off: u64, copy approval_len: u64,
    copy total_file_len: u64,
    copy symtab_slice: &'a [u8], copy metadata_slice: &'a [u8], copy payload_slice: &'a [u8],
    copy exec_text_slice: &'a [u8], copy witness_slice: &'a [u8], copy approval_slice: &'a [u8],
    ref symbols: [NpkgFlatSymbolEntry], ref fat_slices: [NpkgFatSliceRecord<'a>],
});

impl<'a> NpkgStructuralView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool { self.format.is_fat_multi_isa() }
    pub fn lms_signing_inputs(&self) -> NpkgLmsSigningInputs {
        NpkgLmsSigningInputs {
            spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3, exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3, layout: self.format.layout_mode(),
        }
    }
    pub fn canonical_lms_signing_message(&self) -> Vec<u8> { canonical_npkg_lms_signing_message(&self.lms_signing_inputs()) }
    pub fn lms_signing_inputs_v2(&self) -> NpkgLmsSigningInputsV2 {
        NpkgLmsSigningInputsV2 {
            spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id,
            artifact_blake3: self.artifact_blake3, exec_text_blake3: self.exec_text_blake3,
            metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3,
            witness_blake3: self.witness_blake3, approval_blake3: self.approval_blake3,
            layout: self.format.layout_mode(), elf_kind: self.elf_kind, version: self.version,
        }
    }
    pub fn canonical_lms_signing_message_v2(&self) -> Vec<u8> { canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2()) }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgContainerView<'a> {
    structure: NpkgStructuralView<'a>,
    auth_verdict: NpkgAuthVerdict,
}

impl_getters!(NpkgContainerView<'a> { cref structure: NpkgStructuralView<'a>, cref auth_verdict: NpkgAuthVerdict });
delegate_getters!(NpkgContainerView<'a> => structure {
    const format: NpkgContainerFormat, const version: u32, const flags: u32, const elf_kind: NpkgElfKind,
    const is_fat_multi_isa: bool,
    const spec_id: &[u8; 32], const contract_id: &[u8; 32], const abi_id: &[u8; 32],
    const artifact_blake3: &[u8; 32], const header_blake3: &[u8; 32], const exec_text_blake3: &[u8; 32],
    const exec_text_off: u64, const exec_text_len: u64, const payload_off: u64, const payload_len: u64,
    const symtab_slice: &'a [u8], const metadata_slice: &'a [u8], const payload_slice: &'a [u8],
    const exec_text_slice: &'a [u8], const witness_slice: &'a [u8], const approval_slice: &'a [u8],
    fn symbols: &[NpkgFlatSymbolEntry], fn fat_slices: &[NpkgFatSliceRecord<'a>],
});

fn read_arr<const N: usize>(bytes: &[u8], off: usize) -> Result<[u8; N], NpkgCoreError> {
    let end = off.checked_add(N).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "header offset overflow"))?;
    let slice = bytes.get(off..end).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))?;
    let mut out = [0u8; N];
    out.copy_from_slice(slice);
    Ok(out)
}
fn hdr_u32(bytes: &[u8], off: usize) -> Result<u32, NpkgCoreError> {
    read_u32_le(bytes, off).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))
}
fn hdr_u64(bytes: &[u8], off: usize) -> Result<u64, NpkgCoreError> {
    read_u64_le(bytes, off).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))
}

pub(crate) fn checked_slice_with<'a, E>(
    bytes: &'a [u8], off: u64, len: u64, name: &'static str, mk_err: impl Fn(String) -> E,
) -> Result<&'a [u8], E> {
    if len == 0 {
        return if off != 0 { Err(mk_err(format!("empty section `{name}` has non-zero offset {off}"))) } else { Ok(&[]) };
    }
    let start = usize::try_from(off).map_err(|_| mk_err(format!("{name} offset overflow")))?;
    let sz = usize::try_from(len).map_err(|_| mk_err(format!("{name} length overflow")))?;
    let end = start.checked_add(sz).ok_or_else(|| mk_err(format!("{name} span overflow")))?;
    bytes.get(start..end).ok_or_else(|| mk_err(format!("{name} exceeds buffer")))
}

fn checked_slice<'a>(bytes: &'a [u8], off: u64, len: u64, name: &'static str) -> Result<&'a [u8], NpkgCoreError> {
    checked_slice_with(bytes, off, len, name, |m| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, m))
}

pub(crate) fn verify_zero_gaps_with<E>(
    buf: &[u8], regions: &mut [(usize, usize, &'static str)],
    mk_overlap: impl Fn(&'static str, &'static str) -> E,
    mk_pad: impl Fn(bool, u8, usize) -> E,
) -> Result<(), E> {
    regions.sort_by_key(|&(start, end, _)| (start, end));
    let (mut cursor, mut prev_name) = (0usize, "start");
    for &(start, end, name) in regions.iter() {
        if start < cursor { return Err(mk_overlap(prev_name, name)); }
        for (rel, &b) in buf[cursor..start].iter().enumerate() {
            if b != 0 { return Err(mk_pad(false, b, cursor.saturating_add(rel))); }
        }
        cursor = end;
        prev_name = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() {
        if b != 0 { return Err(mk_pad(true, b, cursor.saturating_add(rel))); }
    }
    Ok(())
}

pub(crate) fn decode_nul_padded_with<E>(slice: &[u8], field: &'static str, mk_err: impl Fn(String) -> E) -> Result<String, E> {
    let first_nul = slice.iter().position(|&b| b == 0).ok_or_else(|| mk_err(format!("{field} missing NUL terminator")))?;
    if first_nul == 0 { return Err(mk_err(format!("{field} is empty"))); }
    if slice[first_nul..].iter().any(|&b| b != 0) { return Err(mk_err(format!("{field} has non-zero bytes after NUL"))); }
    core::str::from_utf8(&slice[..first_nul]).map(ToOwned::to_owned).map_err(|e| mk_err(format!("{field} invalid UTF-8: {e}")))
}

fn map_npkg_header_core_err(err: NpkgHeaderCoreError, context: &'static str) -> NpkgCoreError {
    let kind = match err {
        NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => NpkgCoreErrorKind::TooShort,
        NpkgHeaderCoreError::PayloadOverlapsHeader | NpkgHeaderCoreError::ExecTextOverlapsHeader | NpkgHeaderCoreError::PayloadExecTextOverlap => NpkgCoreErrorKind::Overlap,
        NpkgHeaderCoreError::EmptyPayload | NpkgHeaderCoreError::PayloadOverflow | NpkgHeaderCoreError::PayloadExceedsFile
        | NpkgHeaderCoreError::TextOverflow | NpkgHeaderCoreError::TextExceedsPayload | NpkgHeaderCoreError::EmptyExecText
        | NpkgHeaderCoreError::ExecTextOverflow | NpkgHeaderCoreError::ExecTextExceedsFile | NpkgHeaderCoreError::EmptySlice
        | NpkgHeaderCoreError::SliceOverflow | NpkgHeaderCoreError::SliceExceedsPayload | NpkgHeaderCoreError::EntryOverflow
        | NpkgHeaderCoreError::EntryExceedsSlice => NpkgCoreErrorKind::SectionOob,
    };
    NpkgCoreError::new(kind, format!("{context} ({err:?})"))
}

fn decode_flat_symtab(
    bytes: &[u8], count: u32, total_file_len: u64, exec_text_off: u64, exec_text_len: u64, layout: NpkgFatLayoutMode,
) -> Result<Vec<NpkgFlatSymbolEntry>, NpkgCoreError> {
    if count > NPKG_MAX_SYMBOLS {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, format!("symtab_count {count} exceeds cap {NPKG_MAX_SYMBOLS}")));
    }
    let count_usize = usize::try_from(count).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_count overflows usize"))?;
    let expected_len = count_usize.checked_mul(NPKG_SYMTAB_ENTRY_SIZE).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab size overflow"))?;
    if bytes.len() != expected_len {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab length mismatch"));
    }
    let header_len_u64 = u64::try_from(NPKG_HEADER_SIZE).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SymbolForged, "header size exceeds u64"))?;
    let (mut out, mut seen_single, mut seen_fat) = (Vec::with_capacity(count_usize), BTreeSet::new(), BTreeSet::new());

    for idx in 0..count_usize {
        let base = idx.saturating_mul(NPKG_SYMTAB_ENTRY_SIZE);
        let entry = &bytes[base..base.saturating_add(NPKG_SYMTAB_ENTRY_SIZE)];
        let name = decode_nul_padded_with(&entry[0..NPKG_SYM_NAME_MAX], "sym.name", |m| NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, m))?;
        let offset = u32::from_le_bytes([entry[64], entry[65], entry[66], entry[67]]);
        let size = u32::from_le_bytes([entry[68], entry[69], entry[70], entry[71]]);
        let stack_bound = u32::from_le_bytes([entry[72], entry[73], entry[74], entry[75]]);
        let reserved = u32::from_le_bytes([entry[76], entry[77], entry[78], entry[79]]);
        if reserved != 0 { return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, format!("symtab[{idx}] reserved field non-zero"))); }
        if size == 0 { return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, format!("symtab[{idx}] `{name}` has zero size"))); }
        validate_npkg_header_geometry(total_file_len, header_len_u64, exec_text_off, exec_text_len, u64::from(offset), u64::from(size))
            .map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SymbolForged, format!("symbol `{name}` span [{offset}..+{size}) exceeds exec_text ({exec_text_len})")))?;
        let isa = decode_nul_padded_with(&entry[80..128], "sym.isa", |m| NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, m))?;
        if isa == "riscv64" || isa.starts_with("riscv64+") || isa.starts_with("riscv64-") {
            validate_isa_code_slice(TargetIsa::Riscv64, u64::from(offset), u64::from(size), exec_text_len)
                .map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, format!("riscv64 symbol `{name}` [{offset}..+{size}) not 4-byte aligned")))?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                if NpkgCoreIsaProfile::parse_strict(&isa).is_none() {
                    return Err(NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("fat symtab[{idx}] has unsupported ISA `{isa}`")));
                }
                if !seen_fat.insert((name.clone(), isa.clone())) {
                    return Err(NpkgCoreError::new(NpkgCoreErrorKind::DuplicateSymbol, format!("duplicate fat symbol `{name}@{isa}`")));
                }
            }
            NpkgFatLayoutMode::SingleIsa => {
                if !seen_single.insert(name.clone()) {
                    return Err(NpkgCoreError::new(NpkgCoreErrorKind::DuplicateSymbol, format!("duplicate symbol `{name}`")));
                }
            }
        }
        out.push(NpkgFlatSymbolEntry { name, exec_offset: offset, size_bytes: size, stack_bound_bytes: stack_bound, isa });
    }
    Ok(out)
}

fn map_nfat_core_err(err: NfatCoreError, context: &'static str) -> NpkgCoreError {
    let kind = match err {
        NfatCoreError::TruncatedHeader | NfatCoreError::BadMagic | NfatCoreError::NonZeroReserved
        | NfatCoreError::ZeroSlices | NfatCoreError::SliceCountExceedsMax | NfatCoreError::DirectoryExceedsPayload
        | NfatCoreError::RecordOutOfBounds | NfatCoreError::InvalidAlignment | NfatCoreError::PaddingGapExceedsMax => NpkgCoreErrorKind::InvalidFat,
        NfatCoreError::EmptySlice | NfatCoreError::SliceOverflow | NfatCoreError::SliceExceedsPayload => NpkgCoreErrorKind::SectionOob,
        NfatCoreError::SliceOverlapsDirectory | NfatCoreError::SliceOrderOrOverlap => NpkgCoreErrorKind::Overlap,
        NfatCoreError::SliceMisaligned => NpkgCoreErrorKind::Unaligned,
        NfatCoreError::DuplicateIsaWireId => NpkgCoreErrorKind::DuplicateIsaProfile,
        NfatCoreError::NonZeroPaddingByte => NpkgCoreErrorKind::PaddingTamper,
    };
    NpkgCoreError::new(kind, format!("{context} ({err:?})"))
}

fn decode_nfat_directory<'a>(payload: &'a [u8]) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgCoreError> {
    let nfat_hdr = parse_nfat_header(payload).map_err(|e| map_nfat_core_err(e, "fat directory header"))?;
    let count = usize::try_from(nfat_hdr.slice_count).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::InvalidFat, "fat slice count overflow"))?;
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, "fat payload len overflows u64"))?;
    let (mut entries, mut meta) = (Vec::<NfatSliceEntry>::with_capacity(count), Vec::with_capacity(count));
    for idx in 0..count {
        let entry = parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count).map_err(|e| map_nfat_core_err(e, "fat directory record"))?;
        let isa_profile = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id)
            .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("fat directory record[{idx}] unknown ISA wire_id={}", entry.isa_wire_id)))?;
        let rec_off = NFAT_PAYLOAD_HEADER_SIZE.saturating_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE));
        meta.push((isa_profile, read_arr::<32>(payload, rec_off.saturating_add(32))?));
        entries.push(entry);
    }
    verify_nfat_slice_table_and_zero_gaps(payload, nfat_hdr.dir_end, &entries, NFAT_SLICE_ALIGN_8, payload_len_u64)
        .map_err(|e| map_nfat_core_err(e, "fat slice table & zero gaps"))?;
    entries.into_iter().zip(meta).map(|(entry, (isa_profile, rec_b3))| {
        let slice_bytes = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        if *blake3::hash(slice_bytes).as_bytes() != rec_b3 {
            return Err(NpkgCoreError::new(NpkgCoreErrorKind::SliceHashMismatch, format!("fat slice `{}` artifact BLAKE3 mismatch", isa_profile.as_str())));
        }
        if isa_profile == NpkgCoreIsaProfile::Riscv64 && slice_bytes.starts_with(&ELF_MAGIC) {
            parse_elf64_header_for_isa(slice_bytes, TargetIsa::Riscv64)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("riscv64 fat slice ELF64 e_machine/header invalid: {e:?}")))?;
        }
        Ok(NpkgFatSliceRecord { isa_profile, payload_offset: entry.offset, payload_size_bytes: entry.len, artifact_blake3: rec_b3, payload_slice: slice_bytes })
    }).collect()
}

pub fn verify_npkg_structural_bytes<'a>(npkg_bytes: &'a [u8]) -> Result<NpkgStructuralView<'a>, NpkgCoreError> {
    if npkg_bytes.len() < NPKG_HEADER_SIZE {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::TooShort, format!("input {} B < {NPKG_HEADER_SIZE} B header", npkg_bytes.len())));
    }
    let file_len_u64 = u64::try_from(npkg_bytes.len()).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::TooLarge, "file size overflows u64"))?;
    if file_len_u64 > NPKG_MAX_FILE_BYTES {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::TooLarge, format!("file {file_len_u64} B > max {NPKG_MAX_FILE_BYTES} B")));
    }

    let (magic, version, flags) = (read_arr::<8>(npkg_bytes, 0)?, hdr_u32(npkg_bytes, 8)?, hdr_u32(npkg_bytes, 12)?);
    let (spec_id, contract_id, abi_id, artifact_blake3) = (
        read_arr::<32>(npkg_bytes, 16)?, read_arr::<32>(npkg_bytes, 48)?,
        read_arr::<32>(npkg_bytes, 80)?, read_arr::<32>(npkg_bytes, 112)?,
    );
    let (symtab_off, symtab_count, symtab_entry_size) = (hdr_u64(npkg_bytes, 144)?, hdr_u32(npkg_bytes, 152)?, hdr_u32(npkg_bytes, 156)?);
    let (metadata_off, metadata_len, payload_off, payload_len) = (hdr_u64(npkg_bytes, 160)?, hdr_u64(npkg_bytes, 168)?, hdr_u64(npkg_bytes, 176)?, hdr_u64(npkg_bytes, 184)?);
    let (exec_text_off, exec_text_len, witness_off, witness_len) = (hdr_u64(npkg_bytes, 192)?, hdr_u64(npkg_bytes, 200)?, hdr_u64(npkg_bytes, 208)?, hdr_u64(npkg_bytes, 216)?);
    let (approval_off, approval_len, total_file_len, reserved_zero) = (hdr_u64(npkg_bytes, 224)?, hdr_u64(npkg_bytes, 232)?, hdr_u64(npkg_bytes, 240)?, hdr_u64(npkg_bytes, 248)?);
    let (symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3) = (
        read_arr::<32>(npkg_bytes, 256)?, read_arr::<32>(npkg_bytes, 288)?,
        read_arr::<32>(npkg_bytes, 320)?, read_arr::<32>(npkg_bytes, 352)?,
    );
    let (witness_blake3, approval_blake3, padding_zero, header_blake3) = (
        read_arr::<32>(npkg_bytes, 384)?, read_arr::<32>(npkg_bytes, 416)?,
        read_arr::<32>(npkg_bytes, 448)?, read_arr::<32>(npkg_bytes, 480)?,
    );

    let format = match (magic, version) {
        (m, v) if m == NPKG_MAGIC && v == NPKG_VERSION => match NpkgFatLayoutMode::from_is_fat_flag(flags) {
            NpkgFatLayoutMode::SingleIsa => NpkgContainerFormat::SingleIsaV1,
            NpkgFatLayoutMode::FatMultiIsa => NpkgContainerFormat::FatMultiIsaV1,
        },
        (m, v) if m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2 => {
            if (flags & NPKG_FLAG_FAT_MULTI_ISA) == 0 {
                return Err(NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, ".npkg v2 container requires NPKG_FLAG_FAT_MULTI_ISA"));
            }
            NpkgContainerFormat::FatMultiIsaV2
        }
        (m, v) if m == NPKG_MAGIC || m == NPKG_MAGIC_V2 => return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadVersion, format!("unsupported or mismatched .npkg version {v}"))),
        _ => return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadMagic, "invalid .npkg magic bytes")),
    };

    if (flags & !NPKG_KNOWN_FLAGS_MASK) != 0 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::UnknownFlags, format!("unknown .npkg flags 0x{flags:08x}")));
    }
    if reserved_zero != 0 || padding_zero != [0u8; 32] {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::NonZeroReserved, "header reserved/padding bytes must be zero"));
    }
    let elf_kind = match ((flags & NPKG_FLAG_ELF_EXEC) != 0, (flags & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => NpkgElfKind::Exec,
        (false, true) => NpkgElfKind::Dyn,
        (false, false) | (true, true) => return Err(NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, "exactly one of ELF_EXEC or ELF_DYN must be set")),
    };
    if total_file_len != file_len_u64 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::LengthMismatch, format!("header total_file_len {total_file_len} != actual {file_len_u64}")));
    }
    if *blake3::hash(&npkg_bytes[..NPKG_HEADER_HASH_COVERED]).as_bytes() != header_blake3 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::HeaderHashMismatch, "header BLAKE3 mismatch"));
    }
    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE) || symtab_count > NPKG_MAX_SYMBOLS {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "invalid symtab entry size or symbol count"));
    }
    if metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, "invalid metadata length"));
    }
    if payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, "payload empty or not 4096-byte aligned"));
    }
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, "header section flags disagree with section lengths"));
    }
    if exec_text_len == 0 || exec_text_off % NPKG_PAGE_SIZE != 0 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, "exec_text empty or not 4096-byte aligned"));
    }

    let header_len_u64 = u64::try_from(NPKG_HEADER_SIZE).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "header size exceeds u64"))?;
    validate_npkg_file_sections_disjoint(file_len_u64, header_len_u64, payload_off, payload_len, exec_text_off, exec_text_len)
        .map_err(|e| map_npkg_header_core_err(e, "npkg header/payload/exec_text geometry"))?;

    let symtab_len = u64::from(symtab_count).checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_len overflow"))?;
    let symtab_slice = checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")?;
    let metadata_slice = checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")?;
    let exec_text_slice = checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")?;
    let payload_slice = checked_slice(npkg_bytes, payload_off, payload_len, "payload")?;
    let witness_slice = checked_slice(npkg_bytes, witness_off, witness_len, "witness")?;
    let approval_slice = checked_slice(npkg_bytes, approval_off, approval_len, "approval")?;

    let mut regions = Vec::with_capacity(7);
    regions.push((0usize, NPKG_HEADER_SIZE, "header"));
    for (off, len, name) in [
        (symtab_off, symtab_len, "symtab"), (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"), (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"), (approval_off, approval_len, "approval"),
    ] {
        if len > 0 {
            let start = usize::try_from(off).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} offset overflow")))?;
            let sz = usize::try_from(len).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} len overflow")))?;
            let end = start.checked_add(sz).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, format!("{name} end overflow")))?;
            regions.push((start, end, name));
        }
    }
    verify_zero_gaps_with(
        npkg_bytes,
        &mut regions,
        |prev, name| NpkgCoreError::new(NpkgCoreErrorKind::Overlap, format!("regions `{prev}` and `{name}` overlap")),
        |trailing, b, off| {
            let lbl = if trailing { "non-zero trailing padding byte" } else { "non-zero padding byte" };
            NpkgCoreError::new(NpkgCoreErrorKind::PaddingTamper, format!("{lbl} 0x{b:02x} at offset {off}"))
        },
    )?;

    for (slice, expected, name) in [
        (symtab_slice, symtab_blake3, "symtab"),
        (metadata_slice, metadata_blake3, "metadata"),
        (exec_text_slice, exec_text_blake3, "exec_text"),
        (payload_slice, payload_blake3, "payload"),
        (witness_slice, witness_blake3, "witness"),
        (approval_slice, approval_blake3, "approval"),
    ] {
        if *blake3::hash(slice).as_bytes() != expected {
            return Err(NpkgCoreError::new(NpkgCoreErrorKind::SectionHashMismatch, format!("{name} BLAKE3 mismatch")));
        }
    }
    if artifact_blake3 != payload_blake3 {
        return Err(NpkgCoreError::new(NpkgCoreErrorKind::ArtifactHashMismatch, "header artifact_blake3 != payload_blake3"));
    }

    let layout = format.layout_mode();
    let symbols = decode_flat_symtab(symtab_slice, symtab_count, total_file_len, exec_text_off, exec_text_len, layout)?;
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => Vec::new(),
        NpkgFatLayoutMode::FatMultiIsa => decode_nfat_directory(payload_slice)?,
    };

    Ok(NpkgStructuralView {
        format, version, flags, elf_kind, spec_id, contract_id, abi_id, artifact_blake3,
        header_blake3, symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3,
        witness_blake3, approval_blake3, symtab_off, symtab_count, metadata_off, metadata_len,
        payload_off, payload_len, exec_text_off, exec_text_len, witness_off, witness_len,
        approval_off, approval_len, total_file_len, symtab_slice, metadata_slice, payload_slice,
        exec_text_slice, witness_slice, approval_slice, symbols, fat_slices,
    })
}

pub fn verify_npkg_container_bytes<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
    let structure = verify_npkg_structural_bytes(npkg_bytes)?;
    let auth_verdict = match auth {
        NpkgCoreAuth::KeylessBlake3Pin { expected_spec_id, expected_exec_text_blake3, expected_artifact_blake3 } => {
            if !ct_root_eq(structure.spec_id(), expected_spec_id) {
                return Err(NpkgCoreError::new(NpkgCoreErrorKind::SpecIdMismatch, "container spec_id disagrees with pinned BLAKE3 spec_id"));
            }
            if !ct_root_eq(structure.exec_text_blake3(), expected_exec_text_blake3) {
                return Err(NpkgCoreError::new(NpkgCoreErrorKind::ExecTextHashMismatch, "container exec_text_blake3 disagrees with pinned BLAKE3 digest"));
            }
            if let Some(expected_art) = expected_artifact_blake3 {
                if !ct_root_eq(structure.artifact_blake3(), expected_art) {
                    return Err(NpkgCoreError::new(NpkgCoreErrorKind::ArtifactHashMismatch, "container artifact_blake3 disagrees with pinned BLAKE3 digest"));
                }
            }
            NpkgAuthVerdict::KeylessBlake3Pin
        }
        NpkgCoreAuth::PinnedLmsSignature { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message();
            NpkgAuthVerdict::LmsVerified(verify_lms_signature(pubkey, signature, &msg)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("SP 800-208 LMS verification failed: {e}")))?)
        }
        NpkgCoreAuth::PinnedHssSignature { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message();
            NpkgAuthVerdict::HssVerified(verify_hss_signature(pubkey, &msg, signature)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("SP 800-208 HSS verification failed: {e}")))?)
        }
        NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message_v2();
            NpkgAuthVerdict::LmsVerified(verify_lms_signature(pubkey, signature, &msg)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("SP 800-208 LMS v2 verification failed: {e}")))?)
        }
        NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature } => {
            let msg = structure.canonical_lms_signing_message_v2();
            NpkgAuthVerdict::HssVerified(verify_hss_signature(pubkey, &msg, signature)
                .map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("SP 800-208 HSS v2 verification failed: {e}")))?)
        }
    };
    Ok(NpkgContainerView { structure, auth_verdict })
}
