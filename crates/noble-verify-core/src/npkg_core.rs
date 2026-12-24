#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` `.npkg` v1 & v2 container header, section table, zero-padding gap,
//! BLAKE3, flat symtab, `NFAT` directory, keyless BLAKE3 pin, and SP 800-208 LMS/HSS verifier.

use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec::Vec};
use noble_pcc_elf_core::{
    elf64_loader::{parse_elf64_header_for_isa, read_u32_le, read_u64_le, validate_isa_code_slice, TargetIsa, ELF_MAGIC},
    nld1_nfat_core::{parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps, NfatCoreError, MAX_NFAT_SLICES, NFAT_HEADER_BYTES, NFAT_MAGIC, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8},
    npkg_header_core::{validate_npkg_file_sections_disjoint, validate_npkg_header_geometry, NpkgHeaderCoreError},
};
use crate::{
    pqc_lms::{ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature, VerifiedHssAudit, VerifiedLmsSignature},
    recipe::{define_kind_enum, define_kind_error, delegate_getters, ensure, impl_getters},
};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00"; pub const NPKG_MAGIC_V2: [u8; 8] = *b"NPKG\x02\x00\x00\x00";
pub const NPKG_VERSION: u32 = 1; pub const NPKG_VERSION_V2: u32 = 2;
pub const NPKG_HEADER_SIZE: usize = 512; pub const NPKG_HEADER_HASH_COVERED: usize = 480;
pub const NPKG_PAGE_SIZE: u64 = 4096; pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128;
pub const NPKG_SYM_NAME_MAX: usize = 64; pub const NPKG_SYM_ISA_MAX: usize = 48;
pub const NPKG_MAX_SYMBOLS: u32 = 4096; pub const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
pub const NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024; pub const NPKG_MAX_ISA_SLICES: usize = 16;
pub const NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1 << 0; pub const NPKG_FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const NPKG_FLAG_HAS_APPROVAL: u32 = 1 << 2; pub const NPKG_FLAG_ELF_EXEC: u32 = 1 << 3;
pub const NPKG_FLAG_ELF_DYN: u32 = 1 << 4; pub const NPKG_FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
pub const NPKG_KNOWN_FLAGS_MASK: u32 = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_WITNESS | NPKG_FLAG_HAS_APPROVAL | NPKG_FLAG_ELF_EXEC | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = *b"NFAT\x01\x00\x00\x00";
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16; pub const NFAT_SLICE_RECORD_SIZE: usize = 64;
const _: () = assert!(NFAT_PAYLOAD_HEADER_SIZE == NFAT_HEADER_BYTES && NFAT_SLICE_RECORD_SIZE == NFAT_RECORD_BYTES && NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as usize && NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0] && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]);
pub const NPKG_LMS_SIGNING_DOMAIN: &str = "noble-lms-npkg/v1"; pub const NPKG_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-npkg/v2";

define_kind_enum!(NpkgCoreErrorKind {
    TooShort => "E_NPKG_CORE_TOO_SHORT", TooLarge => "E_NPKG_CORE_TOO_LARGE", BadMagic => "E_NPKG_CORE_BAD_MAGIC",
    BadVersion => "E_NPKG_CORE_BAD_VERSION", UnknownFlags => "E_NPKG_CORE_UNKNOWN_FLAGS", NonZeroReserved => "E_NPKG_CORE_NONZERO_RESERVED",
    FlagMismatch => "E_NPKG_CORE_FLAG_MISMATCH", LengthMismatch => "E_NPKG_CORE_LENGTH_MISMATCH", HeaderHashMismatch => "E_NPKG_CORE_HEADER_HASH_MISMATCH",
    BadSymtab => "E_NPKG_CORE_BAD_SYMTAB", SectionOob => "E_NPKG_CORE_SECTION_OOB", Unaligned => "E_NPKG_CORE_UNALIGNED",
    Overlap => "E_NPKG_CORE_OVERLAP", PaddingTamper => "E_NPKG_CORE_PADDING_TAMPER", SectionHashMismatch => "E_NPKG_CORE_SECTION_HASH_MISMATCH",
    ArtifactHashMismatch => "E_NPKG_CORE_ARTIFACT_HASH_MISMATCH", BadSymbol => "E_NPKG_CORE_BAD_SYMBOL", SymbolForged => "E_NPKG_CORE_SYMBOL_FORGED",
    DuplicateSymbol => "E_NPKG_CORE_DUPLICATE_SYMBOL", UnknownIsa => "E_NPKG_CORE_UNKNOWN_ISA", InvalidFat => "E_NPKG_CORE_INVALID_FAT",
    DuplicateIsaProfile => "E_NPKG_CORE_DUPLICATE_ISA_PROFILE", SliceHashMismatch => "E_NPKG_CORE_SLICE_HASH_MISMATCH",
    SpecIdMismatch => "E_NPKG_CORE_SPEC_ID_MISMATCH", ExecTextHashMismatch => "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH", LmsSignatureInvalid => "E_NPKG_CORE_LMS_SIGNATURE_INVALID",
});
define_kind_error!(NpkgCoreError, NpkgCoreErrorKind);

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum NpkgContainerFormat { SingleIsaV1, FatMultiIsaV1, FatMultiIsaV2 }
impl NpkgContainerFormat {
    pub const fn layout_mode(self) -> NpkgFatLayoutMode { match self { Self::SingleIsaV1 => NpkgFatLayoutMode::SingleIsa, Self::FatMultiIsaV1 | Self::FatMultiIsaV2 => NpkgFatLayoutMode::FatMultiIsa } }
    pub const fn is_fat_multi_isa(self) -> bool { !matches!(self, Self::SingleIsaV1) }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum NpkgFatLayoutMode { SingleIsa, FatMultiIsa }
impl NpkgFatLayoutMode {
    pub const fn wire_byte(self) -> u8 { match self { Self::SingleIsa => 0, Self::FatMultiIsa => 1 } }
    pub const fn from_is_fat_flag(flag_bits: u32) -> Self { if (flag_bits & NPKG_FLAG_FAT_MULTI_ISA) != 0 { Self::FatMultiIsa } else { Self::SingleIsa } }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum NpkgElfKind { Exec, Dyn }
impl NpkgElfKind { pub const fn wire_byte(self) -> u8 { match self { Self::Exec => 0, Self::Dyn => 1 } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] pub enum NpkgCoreIsaProfile { X86_64Avx512Vl, X86_64Avx2, X86_64Baseline, Aarch64Neon, Wasm32, Riscv64 }
impl NpkgCoreIsaProfile {
    pub const fn wire_id(self) -> u32 { match self { Self::X86_64Avx512Vl => 1, Self::X86_64Avx2 => 2, Self::X86_64Baseline => 3, Self::Aarch64Neon => 4, Self::Wasm32 => 5, Self::Riscv64 => 6 } }
    pub const fn from_wire_id(id: u32) -> Option<Self> { match id { 1 => Some(Self::X86_64Avx512Vl), 2 => Some(Self::X86_64Avx2), 3 => Some(Self::X86_64Baseline), 4 => Some(Self::Aarch64Neon), 5 => Some(Self::Wasm32), 6 => Some(Self::Riscv64), _ => None } }
    pub const fn as_str(self) -> &'static str { match self { Self::X86_64Avx512Vl => "x86_64-avx512vl", Self::X86_64Avx2 => "x86_64-avx2", Self::X86_64Baseline => "x86_64-baseline", Self::Aarch64Neon => "aarch64-neon", Self::Wasm32 => "wasm32", Self::Riscv64 => "riscv64" } }
    pub fn parse_strict(raw: &str) -> Option<Self> { match raw { "x86_64-avx512vl" => Some(Self::X86_64Avx512Vl), "x86_64-avx2" => Some(Self::X86_64Avx2), "x86_64-baseline" => Some(Self::X86_64Baseline), "aarch64-neon" => Some(Self::Aarch64Neon), "wasm32" => Some(Self::Wasm32), "riscv64" => Some(Self::Riscv64), _ => None } }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputs { pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub artifact_blake3: [u8; 32], pub exec_text_blake3: [u8; 32], pub metadata_blake3: [u8; 32], pub symtab_blake3: [u8; 32], pub witness_blake3: [u8; 32], pub layout: NpkgFatLayoutMode }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV2 { pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub artifact_blake3: [u8; 32], pub exec_text_blake3: [u8; 32], pub metadata_blake3: [u8; 32], pub symtab_blake3: [u8; 32], pub witness_blake3: [u8; 32], pub approval_blake3: [u8; 32], pub layout: NpkgFatLayoutMode, pub elf_kind: NpkgElfKind, pub version: u32 }

pub(crate) fn build_npkg_lms_msg(domain: &str, digests: &[&[u8; 32]], tail: &[u8]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(domain.len() + 1 + digests.len() * 33 + tail.len());
    msg.extend_from_slice(domain.as_bytes()); msg.push(0);
    for d in digests { msg.extend_from_slice(*d); msg.push(0); }
    msg.extend_from_slice(tail); msg
}
pub fn canonical_npkg_lms_signing_message(i: &NpkgLmsSigningInputs) -> Vec<u8> {
    let NpkgLmsSigningInputs { spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, layout } = i;
    build_npkg_lms_msg(NPKG_LMS_SIGNING_DOMAIN, &[spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3], &[layout.wire_byte()])
}
pub fn canonical_npkg_lms_signing_message_v2(i: &NpkgLmsSigningInputsV2) -> Vec<u8> {
    let NpkgLmsSigningInputsV2 { spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, approval_blake3, layout, elf_kind, version } = i;
    let v = version.to_le_bytes();
    build_npkg_lms_msg(NPKG_LMS_SIGNING_DOMAIN_V2, &[spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3, approval_blake3], &[layout.wire_byte(), elf_kind.wire_byte(), v[0], v[1], v[2], v[3]])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    KeylessBlake3Pin { expected_spec_id: [u8; 32], expected_exec_text_blake3: [u8; 32], expected_artifact_blake3: Option<[u8; 32]> },
    PinnedLmsSignature { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature }, PinnedHssSignature { pubkey: &'a HssPublicKey, signature: &'a HssSignature },
    PinnedLmsSignatureV2 { pubkey: &'a LmsPublicKey, signature: &'a LmsSignature }, PinnedHssSignatureV2 { pubkey: &'a HssPublicKey, signature: &'a HssSignature },
}
#[derive(Clone, Debug, PartialEq, Eq)] pub enum NpkgAuthVerdict { Unauthenticated, KeylessBlake3Pin, LmsVerified(VerifiedLmsSignature), HssVerified(VerifiedHssAudit) }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct NpkgFlatSymbolEntry { name: String, exec_offset: u32, size_bytes: u32, stack_bound_bytes: u32, isa: String }
impl_getters!(NpkgFlatSymbolEntry { ref name: str, copy exec_offset: u32, copy size_bytes: u32, copy stack_bound_bytes: u32, ref isa: str });
pub(crate) fn new_flat_symbol_entry_internal(name: String, exec_offset: u32, size_bytes: u32, stack_bound_bytes: u32, isa: String) -> NpkgFlatSymbolEntry { NpkgFlatSymbolEntry { name, exec_offset, size_bytes, stack_bound_bytes, isa } }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct NpkgFatSliceRecord<'a> { isa_profile: NpkgCoreIsaProfile, payload_offset: u64, payload_size_bytes: u64, artifact_blake3: [u8; 32], payload_slice: &'a [u8] }
impl_getters!(NpkgFatSliceRecord<'a> { copy isa_profile: NpkgCoreIsaProfile, copy payload_offset: u64, copy payload_size_bytes: u64, cref artifact_blake3: [u8; 32], copy payload_slice: &'a [u8] });
pub(crate) fn new_fat_slice_record_internal<'a>(isa_profile: NpkgCoreIsaProfile, payload_offset: u64, payload_size_bytes: u64, artifact_blake3: [u8; 32], payload_slice: &'a [u8]) -> NpkgFatSliceRecord<'a> { NpkgFatSliceRecord { isa_profile, payload_offset, payload_size_bytes, artifact_blake3, payload_slice } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a> {
    format: NpkgContainerFormat, version: u32, flags: u32, elf_kind: NpkgElfKind,
    spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], artifact_blake3: [u8; 32], header_blake3: [u8; 32],
    symtab_blake3: [u8; 32], metadata_blake3: [u8; 32], payload_blake3: [u8; 32], exec_text_blake3: [u8; 32], witness_blake3: [u8; 32], approval_blake3: [u8; 32],
    symtab_off: u64, symtab_count: u32, metadata_off: u64, metadata_len: u64, payload_off: u64, payload_len: u64,
    exec_text_off: u64, exec_text_len: u64, witness_off: u64, witness_len: u64, approval_off: u64, approval_len: u64, total_file_len: u64,
    symtab_slice: &'a [u8], metadata_slice: &'a [u8], payload_slice: &'a [u8], exec_text_slice: &'a [u8], witness_slice: &'a [u8], approval_slice: &'a [u8],
    symbols: Vec<NpkgFlatSymbolEntry>, fat_slices: Vec<NpkgFatSliceRecord<'a>>,
}
impl_getters!(NpkgStructuralView<'a> {
    copy format: NpkgContainerFormat, copy version: u32, copy flags: u32, copy elf_kind: NpkgElfKind,
    cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32], cref artifact_blake3: [u8; 32], cref header_blake3: [u8; 32],
    cref symtab_blake3: [u8; 32], cref metadata_blake3: [u8; 32], cref payload_blake3: [u8; 32], cref exec_text_blake3: [u8; 32], cref witness_blake3: [u8; 32], cref approval_blake3: [u8; 32],
    copy symtab_off: u64, copy symtab_count: u32, copy metadata_off: u64, copy metadata_len: u64, copy payload_off: u64, copy payload_len: u64,
    copy exec_text_off: u64, copy exec_text_len: u64, copy witness_off: u64, copy witness_len: u64, copy approval_off: u64, copy approval_len: u64, copy total_file_len: u64,
    copy symtab_slice: &'a [u8], copy metadata_slice: &'a [u8], copy payload_slice: &'a [u8], copy exec_text_slice: &'a [u8], copy witness_slice: &'a [u8], copy approval_slice: &'a [u8],
    ref symbols: [NpkgFlatSymbolEntry], ref fat_slices: [NpkgFatSliceRecord<'a>],
});
impl<'a> NpkgStructuralView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool { self.format.is_fat_multi_isa() }
    pub fn lms_signing_inputs(&self) -> NpkgLmsSigningInputs { NpkgLmsSigningInputs { spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id, artifact_blake3: self.artifact_blake3, exec_text_blake3: self.exec_text_blake3, metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3, witness_blake3: self.witness_blake3, layout: self.format.layout_mode() } }
    pub fn canonical_lms_signing_message(&self) -> Vec<u8> { canonical_npkg_lms_signing_message(&self.lms_signing_inputs()) }
    pub fn lms_signing_inputs_v2(&self) -> NpkgLmsSigningInputsV2 { NpkgLmsSigningInputsV2 { spec_id: self.spec_id, contract_id: self.contract_id, abi_id: self.abi_id, artifact_blake3: self.artifact_blake3, exec_text_blake3: self.exec_text_blake3, metadata_blake3: self.metadata_blake3, symtab_blake3: self.symtab_blake3, witness_blake3: self.witness_blake3, approval_blake3: self.approval_blake3, layout: self.format.layout_mode(), elf_kind: self.elf_kind, version: self.version } }
    pub fn canonical_lms_signing_message_v2(&self) -> Vec<u8> { canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2()) }
}
#[derive(Clone, Debug, PartialEq, Eq)] pub struct NpkgContainerView<'a> { structure: NpkgStructuralView<'a>, auth_verdict: NpkgAuthVerdict }
impl_getters!(NpkgContainerView<'a> { cref structure: NpkgStructuralView<'a>, cref auth_verdict: NpkgAuthVerdict });
delegate_getters!(NpkgContainerView<'a> => structure {
    const format: NpkgContainerFormat, const version: u32, const flags: u32, const elf_kind: NpkgElfKind, const is_fat_multi_isa: bool,
    const spec_id: &[u8; 32], const contract_id: &[u8; 32], const abi_id: &[u8; 32], const artifact_blake3: &[u8; 32], const header_blake3: &[u8; 32], const exec_text_blake3: &[u8; 32],
    const exec_text_off: u64, const exec_text_len: u64, const payload_off: u64, const payload_len: u64,
    const symtab_slice: &'a [u8], const metadata_slice: &'a [u8], const payload_slice: &'a [u8], const exec_text_slice: &'a [u8], const witness_slice: &'a [u8], const approval_slice: &'a [u8],
    fn symbols: &[NpkgFlatSymbolEntry], fn fat_slices: &[NpkgFatSliceRecord<'a>],
});

pub(crate) fn read_arr_with<const N: usize, E>(b: &[u8], off: usize, mk_err: impl FnOnce() -> E) -> Result<[u8; N], E> {
    let s = off.checked_add(N).and_then(|e| b.get(off..e)).ok_or_else(mk_err)?;
    let mut out = [0u8; N]; out.copy_from_slice(s); Ok(out)
}
pub(crate) fn hdr_u32_with<E>(b: &[u8], off: usize, mk_err: impl FnOnce() -> E) -> Result<u32, E> { read_u32_le(b, off).ok_or_else(mk_err) }
pub(crate) fn hdr_u64_with<E>(b: &[u8], off: usize, mk_err: impl FnOnce() -> E) -> Result<u64, E> { read_u64_le(b, off).ok_or_else(mk_err) }

pub(crate) struct RawNpkgBaseHeader {
    pub magic: [u8; 8], pub version: u32, pub flags: u32,
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32], pub artifact_blake3: [u8; 32],
    pub symtab_off: u64, pub symtab_count: u32, pub symtab_entry_size: u32,
    pub metadata_off: u64, pub metadata_len: u64, pub payload_off: u64, pub payload_len: u64,
    pub exec_text_off: u64, pub exec_text_len: u64, pub witness_off: u64, pub witness_len: u64,
    pub approval_off: u64, pub approval_len: u64, pub total_file_len: u64, pub reserved_zero: u64,
    pub symtab_blake3: [u8; 32], pub metadata_blake3: [u8; 32], pub payload_blake3: [u8; 32], pub exec_text_blake3: [u8; 32],
    pub witness_blake3: [u8; 32], pub approval_blake3: [u8; 32], pub slot_448: [u8; 32], pub header_blake3: [u8; 32],
}
pub(crate) fn parse_npkg_base_header<E>(b: &[u8], mk_err: impl Fn() -> E) -> Result<RawNpkgBaseHeader, E> {
    Ok(RawNpkgBaseHeader {
        magic: read_arr_with(b, 0, &mk_err)?, version: hdr_u32_with(b, 8, &mk_err)?, flags: hdr_u32_with(b, 12, &mk_err)?,
        spec_id: read_arr_with(b, 16, &mk_err)?, contract_id: read_arr_with(b, 48, &mk_err)?, abi_id: read_arr_with(b, 80, &mk_err)?, artifact_blake3: read_arr_with(b, 112, &mk_err)?,
        symtab_off: hdr_u64_with(b, 144, &mk_err)?, symtab_count: hdr_u32_with(b, 152, &mk_err)?, symtab_entry_size: hdr_u32_with(b, 156, &mk_err)?,
        metadata_off: hdr_u64_with(b, 160, &mk_err)?, metadata_len: hdr_u64_with(b, 168, &mk_err)?, payload_off: hdr_u64_with(b, 176, &mk_err)?, payload_len: hdr_u64_with(b, 184, &mk_err)?,
        exec_text_off: hdr_u64_with(b, 192, &mk_err)?, exec_text_len: hdr_u64_with(b, 200, &mk_err)?, witness_off: hdr_u64_with(b, 208, &mk_err)?, witness_len: hdr_u64_with(b, 216, &mk_err)?,
        approval_off: hdr_u64_with(b, 224, &mk_err)?, approval_len: hdr_u64_with(b, 232, &mk_err)?, total_file_len: hdr_u64_with(b, 240, &mk_err)?, reserved_zero: hdr_u64_with(b, 248, &mk_err)?,
        symtab_blake3: read_arr_with(b, 256, &mk_err)?, metadata_blake3: read_arr_with(b, 288, &mk_err)?, payload_blake3: read_arr_with(b, 320, &mk_err)?, exec_text_blake3: read_arr_with(b, 352, &mk_err)?,
        witness_blake3: read_arr_with(b, 384, &mk_err)?, approval_blake3: read_arr_with(b, 416, &mk_err)?, slot_448: read_arr_with(b, 448, &mk_err)?, header_blake3: read_arr_with(b, 480, &mk_err)?,
    })
}
pub(crate) fn checked_slice_with<'a, E>(bytes: &'a [u8], off: u64, len: u64, name: &'static str, mk_err: impl Fn(String) -> E) -> Result<&'a [u8], E> {
    if len == 0 { return if off != 0 { Err(mk_err(format!("empty `{name}` has off {off}"))) } else { Ok(&[]) }; }
    let start = usize::try_from(off).map_err(|_| mk_err(format!("{name} off overflow")))?;
    let end = usize::try_from(len).ok().and_then(|sz| start.checked_add(sz)).ok_or_else(|| mk_err(format!("{name} span overflow")))?;
    bytes.get(start..end).ok_or_else(|| mk_err(format!("{name} exceeds buffer")))
}
pub(crate) fn push_section_regions<E>(regions: &mut Vec<(usize, usize, &'static str)>, items: &[(u64, u64, &'static str)], mk_err: impl Fn(&'static str) -> E) -> Result<(), E> {
    for &(off, len, name) in items {
        if len > 0 {
            let s = usize::try_from(off).map_err(|_| mk_err(name))?;
            let e = usize::try_from(len).ok().and_then(|l| s.checked_add(l)).ok_or_else(|| mk_err(name))?;
            regions.push((s, e, name));
        }
    }
    Ok(())
}
pub(crate) fn verify_zero_gaps_with<E>(buf: &[u8], regions: &mut [(usize, usize, &'static str)], mk_overlap: impl Fn(&'static str, &'static str) -> E, mk_pad: impl Fn(bool, u8, usize) -> E) -> Result<(), E> {
    regions.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cursor, mut prev) = (0usize, "start");
    for &(s, e, name) in regions.iter() {
        ensure!(s >= cursor, mk_overlap(prev, name));
        for (rel, &b) in buf[cursor..s].iter().enumerate() { ensure!(b == 0, mk_pad(false, b, cursor.saturating_add(rel))); }
        cursor = e; prev = name;
    }
    for (rel, &b) in buf[cursor..].iter().enumerate() { ensure!(b == 0, mk_pad(true, b, cursor.saturating_add(rel))); }
    Ok(())
}
pub(crate) fn decode_nul_padded_with<E>(slice: &[u8], field: &'static str, mk_err: impl Fn(String) -> E) -> Result<String, E> {
    let nul = slice.iter().position(|&b| b == 0).ok_or_else(|| mk_err(format!("{field} missing NUL")))?;
    ensure!(nul != 0 && slice[nul..].iter().all(|&b| b == 0), mk_err(format!("{field} invalid NUL padding")));
    core::str::from_utf8(&slice[..nul]).map(ToOwned::to_owned).map_err(|e| mk_err(format!("{field} invalid UTF-8: {e}")))
}
pub(crate) fn decode_elf_kind_from_flags<E>(flags: u32, mk_err: impl FnOnce() -> E) -> Result<NpkgElfKind, E> {
    match ((flags & NPKG_FLAG_ELF_EXEC) != 0, (flags & NPKG_FLAG_ELF_DYN) != 0) { (true, false) => Ok(NpkgElfKind::Exec), (false, true) => Ok(NpkgElfKind::Dyn), _ => Err(mk_err()) }
}

fn checked_slice<'a>(b: &'a [u8], off: u64, len: u64, name: &'static str) -> Result<&'a [u8], NpkgCoreError> { checked_slice_with(b, off, len, name, |m| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, m)) }
fn map_npkg_header_core_err(err: NpkgHeaderCoreError, ctx: &'static str) -> NpkgCoreError {
    let kind = match err {
        NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => NpkgCoreErrorKind::TooShort,
        NpkgHeaderCoreError::PayloadOverlapsHeader | NpkgHeaderCoreError::ExecTextOverlapsHeader | NpkgHeaderCoreError::PayloadExecTextOverlap => NpkgCoreErrorKind::Overlap,
        NpkgHeaderCoreError::EmptyPayload | NpkgHeaderCoreError::PayloadOverflow | NpkgHeaderCoreError::PayloadExceedsFile | NpkgHeaderCoreError::TextOverflow | NpkgHeaderCoreError::TextExceedsPayload | NpkgHeaderCoreError::EmptyExecText | NpkgHeaderCoreError::ExecTextOverflow | NpkgHeaderCoreError::ExecTextExceedsFile | NpkgHeaderCoreError::EmptySlice | NpkgHeaderCoreError::SliceOverflow | NpkgHeaderCoreError::SliceExceedsPayload | NpkgHeaderCoreError::EntryOverflow | NpkgHeaderCoreError::EntryExceedsSlice => NpkgCoreErrorKind::SectionOob,
    };
    NpkgCoreError::new(kind, format!("{ctx} ({err:?})"))
}
fn decode_flat_symtab(bytes: &[u8], count: u32, total_file_len: u64, exec_text_off: u64, exec_text_len: u64, layout: NpkgFatLayoutMode) -> Result<Vec<NpkgFlatSymbolEntry>, NpkgCoreError> {
    let count_u = usize::try_from(count).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_count overflow"))?;
    ensure!(count <= NPKG_MAX_SYMBOLS && count_u.checked_mul(NPKG_SYMTAB_ENTRY_SIZE) == Some(bytes.len()), NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab header/len mismatch"));
    let (mut out, mut seen_single, mut seen_fat) = (Vec::with_capacity(count_u), BTreeSet::new(), BTreeSet::new());
    for idx in 0..count_u {
        let e = &bytes[idx * NPKG_SYMTAB_ENTRY_SIZE..(idx + 1) * NPKG_SYMTAB_ENTRY_SIZE];
        let name = decode_nul_padded_with(&e[0..NPKG_SYM_NAME_MAX], "sym.name", |m| NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, m))?;
        let (off, size, stack, res) = (read_u32_le(e, 64).unwrap_or(0), read_u32_le(e, 68).unwrap_or(0), read_u32_le(e, 72).unwrap_or(0), read_u32_le(e, 76).unwrap_or(1));
        ensure!(res == 0 && size != 0, NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, format!("symtab[{idx}] bad reserved/size")));
        validate_npkg_header_geometry(total_file_len, NPKG_HEADER_SIZE as u64, exec_text_off, exec_text_len, u64::from(off), u64::from(size)).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::SymbolForged, format!("`{name}` exceeds exec_text")))?;
        let isa = decode_nul_padded_with(&e[80..128], "sym.isa", |m| NpkgCoreError::new(NpkgCoreErrorKind::BadSymbol, m))?;
        if isa == "riscv64" || isa.starts_with("riscv64+") || isa.starts_with("riscv64-") {
            validate_isa_code_slice(TargetIsa::Riscv64, u64::from(off), u64::from(size), exec_text_len).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, format!("riscv64 `{name}` misaligned")))?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                ensure!(NpkgCoreIsaProfile::parse_strict(&isa).is_some(), NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("unsupported ISA `{isa}`")));
                ensure!(seen_fat.insert((name.clone(), isa.clone())), NpkgCoreError::new(NpkgCoreErrorKind::DuplicateSymbol, format!("dup `{name}@{isa}`")));
            }
            NpkgFatLayoutMode::SingleIsa => ensure!(seen_single.insert(name.clone()), NpkgCoreError::new(NpkgCoreErrorKind::DuplicateSymbol, format!("dup `{name}`"))),
        }
        out.push(NpkgFlatSymbolEntry { name, exec_offset: off, size_bytes: size, stack_bound_bytes: stack, isa });
    }
    Ok(out)
}
fn map_nfat_core_err(err: NfatCoreError, ctx: &'static str) -> NpkgCoreError {
    let kind = match err {
        NfatCoreError::EmptySlice | NfatCoreError::SliceOverflow | NfatCoreError::SliceExceedsPayload => NpkgCoreErrorKind::SectionOob,
        NfatCoreError::SliceOverlapsDirectory | NfatCoreError::SliceOrderOrOverlap => NpkgCoreErrorKind::Overlap,
        NfatCoreError::SliceMisaligned => NpkgCoreErrorKind::Unaligned, NfatCoreError::DuplicateIsaWireId => NpkgCoreErrorKind::DuplicateIsaProfile,
        NfatCoreError::NonZeroPaddingByte => NpkgCoreErrorKind::PaddingTamper,
        NfatCoreError::TruncatedHeader | NfatCoreError::BadMagic | NfatCoreError::NonZeroReserved | NfatCoreError::ZeroSlices | NfatCoreError::SliceCountExceedsMax | NfatCoreError::DirectoryExceedsPayload | NfatCoreError::RecordOutOfBounds | NfatCoreError::InvalidAlignment | NfatCoreError::PaddingGapExceedsMax => NpkgCoreErrorKind::InvalidFat,
    };
    NpkgCoreError::new(kind, format!("{ctx} ({err:?})"))
}
fn decode_nfat_directory<'a>(payload: &'a [u8]) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgCoreError> {
    let hdr = parse_nfat_header(payload).map_err(|e| map_nfat_core_err(e, "fat hdr"))?;
    let count = usize::try_from(hdr.slice_count).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::InvalidFat, "fat slice count overflow"))?;
    let (mut entries, mut meta) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for idx in 0..count {
        let entry = parse_nfat_slice_record(payload, idx, hdr.slice_count).map_err(|e| map_nfat_core_err(e, "fat rec"))?;
        let isa = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("unknown ISA wire_id={}", entry.isa_wire_id)))?;
        meta.push((isa, read_arr_with::<32, _>(payload, NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE + 32, || NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated fat"))?));
        entries.push(entry);
    }
    verify_nfat_slice_table_and_zero_gaps(payload, hdr.dir_end, &entries, NFAT_SLICE_ALIGN_8, payload.len() as u64).map_err(|e| map_nfat_core_err(e, "fat gaps"))?;
    entries.into_iter().zip(meta).map(|(entry, (isa_profile, rec_b3))| {
        let slice = checked_slice(payload, entry.offset, entry.len, "fat_payload_slice")?;
        ensure!(*blake3::hash(slice).as_bytes() == rec_b3, NpkgCoreError::new(NpkgCoreErrorKind::SliceHashMismatch, format!("fat slice `{}` BLAKE3 mismatch", isa_profile.as_str())));
        if isa_profile == NpkgCoreIsaProfile::Riscv64 && slice.starts_with(&ELF_MAGIC) { parse_elf64_header_for_isa(slice, TargetIsa::Riscv64).map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::UnknownIsa, format!("riscv64 ELF64 invalid: {e:?}")))?; }
        Ok(NpkgFatSliceRecord { isa_profile, payload_offset: entry.offset, payload_size_bytes: entry.len, artifact_blake3: rec_b3, payload_slice: slice })
    }).collect()
}

pub fn verify_npkg_structural_bytes<'a>(b: &'a [u8]) -> Result<NpkgStructuralView<'a>, NpkgCoreError> {
    ensure!(b.len() >= NPKG_HEADER_SIZE, NpkgCoreError::new(NpkgCoreErrorKind::TooShort, format!("input {} B < {NPKG_HEADER_SIZE} B", b.len())));
    let file_len_u64 = u64::try_from(b.len()).map_err(|_| NpkgCoreError::new(NpkgCoreErrorKind::TooLarge, "file size overflow"))?;
    ensure!(file_len_u64 <= NPKG_MAX_FILE_BYTES, NpkgCoreError::new(NpkgCoreErrorKind::TooLarge, "file exceeds max"));
    let h = parse_npkg_base_header(b, || NpkgCoreError::new(NpkgCoreErrorKind::TooShort, "truncated .npkg header"))?;
    let format = match (h.magic, h.version) {
        (m, v) if m == NPKG_MAGIC && v == NPKG_VERSION => match NpkgFatLayoutMode::from_is_fat_flag(h.flags) { NpkgFatLayoutMode::SingleIsa => NpkgContainerFormat::SingleIsaV1, NpkgFatLayoutMode::FatMultiIsa => NpkgContainerFormat::FatMultiIsaV1 },
        (m, v) if m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2 => { ensure!((h.flags & NPKG_FLAG_FAT_MULTI_ISA) != 0, NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, ".npkg v2 requires FAT_MULTI_ISA")); NpkgContainerFormat::FatMultiIsaV2 }
        (m, v) if m == NPKG_MAGIC || m == NPKG_MAGIC_V2 => return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadVersion, format!("unsupported version {v}"))),
        _ => return Err(NpkgCoreError::new(NpkgCoreErrorKind::BadMagic, "invalid .npkg magic")),
    };
    ensure!((h.flags & !NPKG_KNOWN_FLAGS_MASK) == 0, NpkgCoreError::new(NpkgCoreErrorKind::UnknownFlags, format!("unknown flags 0x{:08x}", h.flags)));
    ensure!(h.reserved_zero == 0 && h.slot_448 == [0u8; 32], NpkgCoreError::new(NpkgCoreErrorKind::NonZeroReserved, "header reserved/padding must be zero"));
    let elf_kind = decode_elf_kind_from_flags(h.flags, || NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, "exactly one of ELF_EXEC or ELF_DYN must be set"))?;
    ensure!(h.total_file_len == file_len_u64, NpkgCoreError::new(NpkgCoreErrorKind::LengthMismatch, "header total_file_len mismatch"));
    ensure!(*blake3::hash(&b[..NPKG_HEADER_HASH_COVERED]).as_bytes() == h.header_blake3, NpkgCoreError::new(NpkgCoreErrorKind::HeaderHashMismatch, "header BLAKE3 mismatch"));
    ensure!(usize::try_from(h.symtab_entry_size).ok() == Some(NPKG_SYMTAB_ENTRY_SIZE) && h.symtab_count <= NPKG_MAX_SYMBOLS, NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "invalid symtab header"));
    ensure!(h.metadata_len != 0 && h.metadata_len <= NPKG_MAX_METADATA_BYTES, NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, "invalid metadata length"));
    ensure!(h.payload_len != 0 && h.payload_off % NPKG_PAGE_SIZE == 0 && h.exec_text_len != 0 && h.exec_text_off % NPKG_PAGE_SIZE == 0, NpkgCoreError::new(NpkgCoreErrorKind::Unaligned, "payload/exec_text empty or unaligned"));
    ensure!(((h.flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) == (h.exec_text_len > 0) && ((h.flags & NPKG_FLAG_HAS_WITNESS) != 0) == (h.witness_len > 0) && ((h.flags & NPKG_FLAG_HAS_APPROVAL) != 0) == (h.approval_len > 0), NpkgCoreError::new(NpkgCoreErrorKind::FlagMismatch, "section flags disagree with lengths"));
    validate_npkg_file_sections_disjoint(file_len_u64, NPKG_HEADER_SIZE as u64, h.payload_off, h.payload_len, h.exec_text_off, h.exec_text_len).map_err(|e| map_npkg_header_core_err(e, "npkg section geometry"))?;
    let symtab_len = u64::from(h.symtab_count).checked_mul(u64::from(h.symtab_entry_size)).ok_or_else(|| NpkgCoreError::new(NpkgCoreErrorKind::BadSymtab, "symtab_len overflow"))?;
    let (symtab_slice, metadata_slice, exec_text_slice, payload_slice, witness_slice, approval_slice) = (
        checked_slice(b, h.symtab_off, symtab_len, "symtab")?, checked_slice(b, h.metadata_off, h.metadata_len, "metadata")?,
        checked_slice(b, h.exec_text_off, h.exec_text_len, "exec_text")?, checked_slice(b, h.payload_off, h.payload_len, "payload")?,
        checked_slice(b, h.witness_off, h.witness_len, "witness")?, checked_slice(b, h.approval_off, h.approval_len, "approval")?,
    );
    let mut regions = alloc::vec![(0usize, NPKG_HEADER_SIZE, "header")];
    push_section_regions(&mut regions, &[(h.symtab_off, symtab_len, "symtab"), (h.metadata_off, h.metadata_len, "metadata"), (h.exec_text_off, h.exec_text_len, "exec_text"), (h.payload_off, h.payload_len, "payload"), (h.witness_off, h.witness_len, "witness"), (h.approval_off, h.approval_len, "approval")], |n| NpkgCoreError::new(NpkgCoreErrorKind::SectionOob, n))?;
    verify_zero_gaps_with(b, &mut regions, |p, n| NpkgCoreError::new(NpkgCoreErrorKind::Overlap, format!("`{p}` and `{n}` overlap")), |_, byte, off| NpkgCoreError::new(NpkgCoreErrorKind::PaddingTamper, format!("non-zero pad 0x{byte:02x} at {off}")))?;
    for (s, exp, name) in [(symtab_slice, h.symtab_blake3, "symtab"), (metadata_slice, h.metadata_blake3, "metadata"), (exec_text_slice, h.exec_text_blake3, "exec_text"), (payload_slice, h.payload_blake3, "payload"), (witness_slice, h.witness_blake3, "witness"), (approval_slice, h.approval_blake3, "approval")] {
        ensure!(*blake3::hash(s).as_bytes() == exp, NpkgCoreError::new(NpkgCoreErrorKind::SectionHashMismatch, format!("{name} BLAKE3 mismatch")));
    }
    ensure!(h.artifact_blake3 == h.payload_blake3, NpkgCoreError::new(NpkgCoreErrorKind::ArtifactHashMismatch, "artifact_blake3 != payload_blake3"));
    let layout = format.layout_mode();
    let symbols = decode_flat_symtab(symtab_slice, h.symtab_count, h.total_file_len, h.exec_text_off, h.exec_text_len, layout)?;
    let fat_slices = match layout { NpkgFatLayoutMode::SingleIsa => Vec::new(), NpkgFatLayoutMode::FatMultiIsa => decode_nfat_directory(payload_slice)? };
    Ok(NpkgStructuralView {
        format, version: h.version, flags: h.flags, elf_kind, spec_id: h.spec_id, contract_id: h.contract_id, abi_id: h.abi_id,
        artifact_blake3: h.artifact_blake3, header_blake3: h.header_blake3, symtab_blake3: h.symtab_blake3, metadata_blake3: h.metadata_blake3,
        payload_blake3: h.payload_blake3, exec_text_blake3: h.exec_text_blake3, witness_blake3: h.witness_blake3, approval_blake3: h.approval_blake3,
        symtab_off: h.symtab_off, symtab_count: h.symtab_count, metadata_off: h.metadata_off, metadata_len: h.metadata_len,
        payload_off: h.payload_off, payload_len: h.payload_len, exec_text_off: h.exec_text_off, exec_text_len: h.exec_text_len,
        witness_off: h.witness_off, witness_len: h.witness_len, approval_off: h.approval_off, approval_len: h.approval_len,
        total_file_len: h.total_file_len, symtab_slice, metadata_slice, payload_slice, exec_text_slice, witness_slice, approval_slice, symbols, fat_slices,
    })
}

pub fn verify_npkg_container_bytes<'a>(npkg_bytes: &'a [u8], auth: &NpkgCoreAuth<'_>) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
    let structure = verify_npkg_structural_bytes(npkg_bytes)?;
    let auth_verdict = match auth {
        NpkgCoreAuth::KeylessBlake3Pin { expected_spec_id, expected_exec_text_blake3, expected_artifact_blake3 } => {
            ensure!(ct_root_eq(structure.spec_id(), expected_spec_id), NpkgCoreError::new(NpkgCoreErrorKind::SpecIdMismatch, "spec_id pin mismatch"));
            ensure!(ct_root_eq(structure.exec_text_blake3(), expected_exec_text_blake3), NpkgCoreError::new(NpkgCoreErrorKind::ExecTextHashMismatch, "exec_text_blake3 pin mismatch"));
            ensure!(expected_artifact_blake3.as_ref().is_none_or(|e| ct_root_eq(structure.artifact_blake3(), e)), NpkgCoreError::new(NpkgCoreErrorKind::ArtifactHashMismatch, "artifact_blake3 pin mismatch"));
            NpkgAuthVerdict::KeylessBlake3Pin
        }
        NpkgCoreAuth::PinnedLmsSignature { pubkey, signature } | NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature } => {
            let msg = if matches!(auth, NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey: _, signature: _ }) { structure.canonical_lms_signing_message_v2() } else { structure.canonical_lms_signing_message() };
            NpkgAuthVerdict::LmsVerified(verify_lms_signature(pubkey, signature, &msg).map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("LMS failed: {e}")))?)
        }
        NpkgCoreAuth::PinnedHssSignature { pubkey, signature } | NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature } => {
            let msg = if matches!(auth, NpkgCoreAuth::PinnedHssSignatureV2 { pubkey: _, signature: _ }) { structure.canonical_lms_signing_message_v2() } else { structure.canonical_lms_signing_message() };
            NpkgAuthVerdict::HssVerified(verify_hss_signature(pubkey, &msg, signature).map_err(|e| NpkgCoreError::new(NpkgCoreErrorKind::LmsSignatureInvalid, format!("HSS failed: {e}")))?)
        }
    };
    Ok(NpkgContainerView { structure, auth_verdict })
}
