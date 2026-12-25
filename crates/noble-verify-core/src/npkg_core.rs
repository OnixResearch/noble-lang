#![forbid(unsafe_code)]
use crate::{pqc_lms::*, recipe::*};
use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec, vec::Vec};
use noble_pcc_elf_core::{
    elf64_loader::*, nld1_nfat_core::*, npkg_header_core::*,
    npkg_v3_seal_core::verify_npkg_v3_symbol_in_exec_bounds,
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
pub const NPKG_LMS_SIGNING_DOMAIN: &str = "noble-lms-npkg/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-npkg/v2";
const _: () = assert!(
    NFAT_PAYLOAD_HEADER_SIZE == NFAT_HEADER_BYTES
        && NFAT_SLICE_RECORD_SIZE == NFAT_RECORD_BYTES
        && NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as usize
        && NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0]
        && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]
);
define_kind_enum!(NpkgCoreErrorKind {
    TooShort => "E_NPKG_CORE_TOO_SHORT",
    TooLarge => "E_NPKG_CORE_TOO_LARGE",
    BadMagic => "E_NPKG_CORE_BAD_MAGIC",
    BadVersion => "E_NPKG_CORE_BAD_VERSION",
    UnknownFlags => "E_NPKG_CORE_UNKNOWN_FLAGS",
    NonZeroReserved => "E_NPKG_CORE_NONZERO_RESERVED",
    FlagMismatch => "E_NPKG_CORE_FLAG_MISMATCH",
    LengthMismatch => "E_NPKG_CORE_LENGTH_MISMATCH",
    HeaderHashMismatch => "E_NPKG_CORE_HEADER_HASH_MISMATCH",
    BadSymtab => "E_NPKG_CORE_BAD_SYMTAB",
    SectionOob => "E_NPKG_CORE_SECTION_OOB",
    Unaligned => "E_NPKG_CORE_UNALIGNED",
    Overlap => "E_NPKG_CORE_OVERLAP",
    PaddingTamper => "E_NPKG_CORE_PADDING_TAMPER",
    SectionHashMismatch => "E_NPKG_CORE_SECTION_HASH_MISMATCH",
    ArtifactHashMismatch => "E_NPKG_CORE_ARTIFACT_HASH_MISMATCH",
    BadSymbol => "E_NPKG_CORE_BAD_SYMBOL",
    SymbolForged => "E_NPKG_CORE_SYMBOL_FORGED",
    DuplicateSymbol => "E_NPKG_CORE_DUPLICATE_SYMBOL",
    UnknownIsa => "E_NPKG_CORE_UNKNOWN_ISA",
    InvalidFat => "E_NPKG_CORE_INVALID_FAT",
    DuplicateIsaProfile => "E_NPKG_CORE_DUPLICATE_ISA_PROFILE",
    SliceHashMismatch => "E_NPKG_CORE_SLICE_HASH_MISMATCH",
    SpecIdMismatch => "E_NPKG_CORE_SPEC_ID_MISMATCH",
    ExecTextHashMismatch => "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH",
    LmsSignatureInvalid => "E_NPKG_CORE_LMS_SIGNATURE_INVALID",
});
define_kind_error!(NpkgCoreError, NpkgCoreErrorKind);
#[inline]
fn cerr(k: NpkgCoreErrorKind, m: impl Into<String>) -> NpkgCoreError {
    NpkgCoreError::new(k, m)
}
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
        !matches!(self, Self::SingleIsaV1)
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgFatLayoutMode {
    SingleIsa = 0,
    FatMultiIsa = 1,
}
impl NpkgFatLayoutMode {
    pub const fn wire_byte(self) -> u8 {
        self as u8
    }
    pub const fn from_is_fat_flag(flag_bits: u32) -> Self {
        if (flag_bits & NPKG_FLAG_FAT_MULTI_ISA) != 0 {
            Self::FatMultiIsa
        } else {
            Self::SingleIsa
        }
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgElfKind {
    Exec = 0,
    Dyn = 1,
}
impl NpkgElfKind {
    pub const fn wire_byte(self) -> u8 {
        self as u8
    }
}
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgCoreIsaProfile {
    X86_64Avx512Vl = 1,
    X86_64Avx2 = 2,
    X86_64Baseline = 3,
    Aarch64Neon = 4,
    Wasm32 = 5,
    Riscv64 = 6,
}
impl_str_enum!(NpkgCoreIsaProfile, as_str, parse_opt parse_strict {
    X86_64Avx512Vl => "x86_64-avx512vl",
    X86_64Avx2 => "x86_64-avx2",
    X86_64Baseline => "x86_64-baseline",
    Aarch64Neon => "aarch64-neon",
    Wasm32 => "wasm32",
    Riscv64 => "riscv64",
});
impl NpkgCoreIsaProfile {
    pub const fn wire_id(self) -> u32 {
        self as u32
    }
    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id {
            1 => Some(Self::X86_64Avx512Vl),
            2 => Some(Self::X86_64Avx2),
            3 => Some(Self::X86_64Baseline),
            4 => Some(Self::Aarch64Neon),
            5 => Some(Self::Wasm32),
            6 => Some(Self::Riscv64),
            _ => None,
        }
    }
    pub(crate) fn parse_relaxed(raw: &str) -> Option<Self> {
        Self::parse_strict(raw).or_else(|| {
            if raw == "x86_64" || raw.starts_with("x86_64+") {
                Some(if raw.contains("avx512") {
                    Self::X86_64Avx512Vl
                } else if raw.contains("avx2") {
                    Self::X86_64Avx2
                } else {
                    Self::X86_64Baseline
                })
            } else if raw == "aarch64" || raw.starts_with("aarch64+") {
                Some(Self::Aarch64Neon)
            } else if raw == "riscv64" || raw.starts_with("riscv64+") || raw.starts_with("riscv64-")
            {
                Some(Self::Riscv64)
            } else {
                None
            }
        })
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
pub(crate) fn build_npkg_lms_msg(domain: &str, digests: &[&[u8; 32]], tail: &[u8]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(domain.len() + 1 + digests.len() * 33 + tail.len());
    msg.extend_from_slice(domain.as_bytes());
    msg.push(0);
    for d in digests {
        msg.extend_from_slice(*d);
        msg.push(0);
    }
    msg.extend_from_slice(tail);
    msg
}
pub fn canonical_npkg_lms_signing_message(i: &NpkgLmsSigningInputs) -> Vec<u8> {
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
    } = i;
    build_npkg_lms_msg(
        NPKG_LMS_SIGNING_DOMAIN,
        &[
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            metadata_blake3,
            symtab_blake3,
            witness_blake3,
        ],
        &[layout.wire_byte()],
    )
}
pub fn canonical_npkg_lms_signing_message_v2(i: &NpkgLmsSigningInputsV2) -> Vec<u8> {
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
    } = i;
    let v = version.to_le_bytes();
    build_npkg_lms_msg(
        NPKG_LMS_SIGNING_DOMAIN_V2,
        &[
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            metadata_blake3,
            symtab_blake3,
            witness_blake3,
            approval_blake3,
        ],
        &[
            layout.wire_byte(),
            elf_kind.wire_byte(),
            v[0],
            v[1],
            v[2],
            v[3],
        ],
    )
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    KeylessBlake3Pin {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: [u8; 32],
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
    PinnedLmsSignatureV2 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    PinnedHssSignatureV2 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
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
    pub(crate) name: String,
    pub(crate) exec_offset: u32,
    pub(crate) size_bytes: u32,
    pub(crate) stack_bound_bytes: u32,
    pub(crate) isa: String,
}
impl_getters!(NpkgFlatSymbolEntry {
    ref name: str,
    copy exec_offset: u32,
    copy size_bytes: u32,
    copy stack_bound_bytes: u32,
    ref isa: str,
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFatSliceRecord<'a> {
    pub(crate) isa_profile: NpkgCoreIsaProfile,
    pub(crate) payload_offset: u64,
    pub(crate) payload_size_bytes: u64,
    pub(crate) artifact_blake3: [u8; 32],
    pub(crate) payload_slice: &'a [u8],
}
impl_getters!(NpkgFatSliceRecord<'a> {
    copy isa_profile: NpkgCoreIsaProfile,
    copy payload_offset: u64,
    copy payload_size_bytes: u64,
    cref artifact_blake3: [u8; 32],
    copy payload_slice: &'a [u8],
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a> {
    format: NpkgContainerFormat,
    elf_kind: NpkgElfKind,
    h: RawNpkgBaseHeader,
    s: CommonNpkgSlices<'a>,
    symbols: Vec<NpkgFlatSymbolEntry>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
}
impl_getters!(NpkgStructuralView<'a> {
    copy format: NpkgContainerFormat,
    copy elf_kind: NpkgElfKind,
    ref symbols: [NpkgFlatSymbolEntry],
    ref fat_slices: [NpkgFatSliceRecord<'a>],
});
delegate_getters!(NpkgStructuralView<'a> => h {
    copy version: u32,
    copy flags: u32,
    cref spec_id: [u8; 32],
    cref contract_id: [u8; 32],
    cref abi_id: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref header_blake3: [u8; 32],
    cref symtab_blake3: [u8; 32],
    cref metadata_blake3: [u8; 32],
    cref payload_blake3: [u8; 32],
    cref exec_text_blake3: [u8; 32],
    cref witness_blake3: [u8; 32],
    cref approval_blake3: [u8; 32],
    copy symtab_off: u64,
    copy symtab_count: u32,
    copy metadata_off: u64,
    copy metadata_len: u64,
    copy payload_off: u64,
    copy payload_len: u64,
    copy exec_text_off: u64,
    copy exec_text_len: u64,
    copy witness_off: u64,
    copy witness_len: u64,
    copy approval_off: u64,
    copy approval_len: u64,
    copy total_file_len: u64,
});
delegate_getters!(NpkgStructuralView<'a> => s {
    copy symtab_slice => symtab: &'a [u8],
    copy metadata_slice => metadata: &'a [u8],
    copy payload_slice => payload: &'a [u8],
    copy exec_text_slice => exec_text: &'a [u8],
    copy witness_slice => witness: &'a [u8],
    copy approval_slice => approval: &'a [u8],
});
impl<'a> NpkgStructuralView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool {
        self.format.is_fat_multi_isa()
    }
    pub fn canonical_lms_signing_message(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message(&self.lms_signing_inputs())
    }
    pub fn canonical_lms_signing_message_v2(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2())
    }
    pub fn lms_signing_inputs(&self) -> NpkgLmsSigningInputs {
        let h = &self.h;
        NpkgLmsSigningInputs {
            spec_id: h.spec_id,
            contract_id: h.contract_id,
            abi_id: h.abi_id,
            artifact_blake3: h.artifact_blake3,
            exec_text_blake3: h.exec_text_blake3,
            metadata_blake3: h.metadata_blake3,
            symtab_blake3: h.symtab_blake3,
            witness_blake3: h.witness_blake3,
            layout: self.format.layout_mode(),
        }
    }
    pub fn lms_signing_inputs_v2(&self) -> NpkgLmsSigningInputsV2 {
        let h = &self.h;
        NpkgLmsSigningInputsV2 {
            spec_id: h.spec_id,
            contract_id: h.contract_id,
            abi_id: h.abi_id,
            artifact_blake3: h.artifact_blake3,
            exec_text_blake3: h.exec_text_blake3,
            metadata_blake3: h.metadata_blake3,
            symtab_blake3: h.symtab_blake3,
            witness_blake3: h.witness_blake3,
            approval_blake3: h.approval_blake3,
            layout: self.format.layout_mode(),
            elf_kind: self.elf_kind,
            version: h.version,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgContainerView<'a> {
    structure: NpkgStructuralView<'a>,
    auth_verdict: NpkgAuthVerdict,
}
impl_getters!(NpkgContainerView<'a> {
    cref structure: NpkgStructuralView<'a>,
    cref auth_verdict: NpkgAuthVerdict,
});
delegate_getters!(NpkgContainerView<'a> => structure {
    const format: NpkgContainerFormat,
    const version: u32,
    const flags: u32,
    const elf_kind: NpkgElfKind,
    const is_fat_multi_isa: bool,
    const spec_id: &[u8; 32],
    const contract_id: &[u8; 32],
    const abi_id: &[u8; 32],
    const artifact_blake3: &[u8; 32],
    const header_blake3: &[u8; 32],
    const exec_text_blake3: &[u8; 32],
    const exec_text_off: u64,
    const exec_text_len: u64,
    const payload_off: u64,
    const payload_len: u64,
    const symtab_slice: &'a [u8],
    const metadata_slice: &'a [u8],
    const payload_slice: &'a [u8],
    const exec_text_slice: &'a [u8],
    const witness_slice: &'a [u8],
    const approval_slice: &'a [u8],
    fn symbols: &[NpkgFlatSymbolEntry],
    fn fat_slices: &[NpkgFatSliceRecord<'a>],
});
pub(crate) fn read_arr_with<const N: usize, E>(
    b: &[u8],
    off: usize,
    mk: impl FnOnce() -> E,
) -> Result<[u8; N], E> {
    let mut out = [0u8; N];
    out.copy_from_slice(
        off.checked_add(N)
            .and_then(|e| b.get(off..e))
            .ok_or_else(mk)?,
    );
    Ok(out)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RawNpkgBaseHeader {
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
    pub slot_448: [u8; 32],
    pub header_blake3: [u8; 32],
}
pub(crate) fn parse_npkg_base_header<E>(
    b: &[u8],
    mk: impl Fn() -> E,
) -> Result<RawNpkgBaseHeader, E> {
    let (u32a, u64a) = (
        |o| read_u32_le(b, o).ok_or_else(&mk),
        |o| read_u64_le(b, o).ok_or_else(&mk),
    );
    Ok(RawNpkgBaseHeader {
        magic: read_arr_with(b, 0, &mk)?,
        version: u32a(8)?,
        flags: u32a(12)?,
        spec_id: read_arr_with(b, 16, &mk)?,
        contract_id: read_arr_with(b, 48, &mk)?,
        abi_id: read_arr_with(b, 80, &mk)?,
        artifact_blake3: read_arr_with(b, 112, &mk)?,
        symtab_off: u64a(144)?,
        symtab_count: u32a(152)?,
        symtab_entry_size: u32a(156)?,
        metadata_off: u64a(160)?,
        metadata_len: u64a(168)?,
        payload_off: u64a(176)?,
        payload_len: u64a(184)?,
        exec_text_off: u64a(192)?,
        exec_text_len: u64a(200)?,
        witness_off: u64a(208)?,
        witness_len: u64a(216)?,
        approval_off: u64a(224)?,
        approval_len: u64a(232)?,
        total_file_len: u64a(240)?,
        reserved_zero: u64a(248)?,
        symtab_blake3: read_arr_with(b, 256, &mk)?,
        metadata_blake3: read_arr_with(b, 288, &mk)?,
        payload_blake3: read_arr_with(b, 320, &mk)?,
        exec_text_blake3: read_arr_with(b, 352, &mk)?,
        witness_blake3: read_arr_with(b, 384, &mk)?,
        approval_blake3: read_arr_with(b, 416, &mk)?,
        slot_448: read_arr_with(b, 448, &mk)?,
        header_blake3: read_arr_with(b, 480, &mk)?,
    })
}
pub(crate) fn checked_slice_with<'a, E>(
    bytes: &'a [u8],
    off: u64,
    len: u64,
    name: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<&'a [u8], E> {
    if len == 0 {
        return if off != 0 {
            Err(mk(format!("empty `{name}` off {off}")))
        } else {
            Ok(&[])
        };
    }
    let s = usize::try_from(off).map_err(|_| mk(format!("{name} off ovf")))?;
    bytes
        .get(
            s..usize::try_from(len)
                .ok()
                .and_then(|n| s.checked_add(n))
                .ok_or_else(|| mk(format!("{name} span ovf")))?,
        )
        .ok_or_else(|| mk(format!("{name} OOB")))
}
pub(crate) fn decode_nul_padded_with<E>(
    slice: &[u8],
    field: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<String, E> {
    let nul = slice
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| mk(format!("{field} missing NUL")))?;
    ensure!(
        nul != 0 && slice[nul..].iter().all(|&b| b == 0),
        mk(format!("{field} bad NUL pad"))
    );
    core::str::from_utf8(&slice[..nul])
        .map(ToOwned::to_owned)
        .map_err(|e| mk(format!("{field} bad UTF-8: {e}")))
}
pub(crate) fn decode_elf_kind_from_flags<E>(
    flags: u32,
    mk: impl FnOnce() -> E,
) -> Result<NpkgElfKind, E> {
    match (
        (flags & NPKG_FLAG_ELF_EXEC) != 0,
        (flags & NPKG_FLAG_ELF_DYN) != 0,
    ) {
        (true, false) => Ok(NpkgElfKind::Exec),
        (false, true) => Ok(NpkgElfKind::Dyn),
        _ => Err(mk()),
    }
}
impl RawNpkgBaseHeader {
    pub(crate) fn check_section_flags_and_sizes(&self, nz_syms: bool) -> Result<(), u8> {
        ensure!(
            usize::try_from(self.symtab_entry_size).ok() == Some(NPKG_SYMTAB_ENTRY_SIZE)
                && self.symtab_count <= NPKG_MAX_SYMBOLS
                && (!nz_syms || self.symtab_count != 0),
            0
        );
        ensure!(
            self.metadata_len != 0 && self.metadata_len <= NPKG_MAX_METADATA_BYTES,
            1
        );
        ensure!(
            self.payload_len != 0
                && self.payload_off % NPKG_PAGE_SIZE == 0
                && self.exec_text_len != 0
                && self.exec_text_off % NPKG_PAGE_SIZE == 0,
            2
        );
        ensure!(
            ((self.flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) == (self.exec_text_len > 0)
                && ((self.flags & NPKG_FLAG_HAS_WITNESS) != 0) == (self.witness_len > 0)
                && ((self.flags & NPKG_FLAG_HAS_APPROVAL) != 0) == (self.approval_len > 0),
            3
        );
        Ok(())
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CommonNpkgSlices<'a> {
    pub symtab: &'a [u8],
    pub metadata: &'a [u8],
    pub exec_text: &'a [u8],
    pub payload: &'a [u8],
    pub witness: &'a [u8],
    pub approval: &'a [u8],
    pub extra: &'a [u8],
}
pub(crate) fn verify_common_npkg_sections<'a, E>(
    b: &'a [u8],
    h: &RawNpkgBaseHeader,
    header_size: usize,
    extra: Option<(u64, u64, [u8; 32], &'static str)>,
    mk_oob: impl Fn(String) -> E,
    mk_ovl: impl Fn(&'static str, &'static str) -> E,
    mk_pad: impl Fn(u8, usize) -> E,
    mk_hash: impl Fn(&'static str) -> E,
    mk_art: impl FnOnce() -> E,
) -> Result<CommonNpkgSlices<'a>, E> {
    let symtab_len = u64::from(h.symtab_count)
        .checked_mul(u64::from(h.symtab_entry_size))
        .ok_or_else(|| mk_oob("symtab_len ovf".into()))?;
    let specs = [
        (h.symtab_off, symtab_len, h.symtab_blake3, "symtab"),
        (
            h.metadata_off,
            h.metadata_len,
            h.metadata_blake3,
            "metadata",
        ),
        (
            h.exec_text_off,
            h.exec_text_len,
            h.exec_text_blake3,
            "exec_text",
        ),
        (h.payload_off, h.payload_len, h.payload_blake3, "payload"),
        (h.witness_off, h.witness_len, h.witness_blake3, "witness"),
        (
            h.approval_off,
            h.approval_len,
            h.approval_blake3,
            "approval",
        ),
    ];
    let (mut regions, mut slices) = (vec![(0usize, header_size, "header")], [&b""[..]; 7]);
    for (i, &(off, len, _, name)) in specs.iter().chain(extra.iter()).enumerate() {
        slices[i] = checked_slice_with(b, off, len, name, &mk_oob)?;
        if len > 0 {
            regions.push((off as usize, off as usize + len as usize, name));
        }
    }
    regions.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cur, mut prev) = (0usize, "start");
    for &(s, e, name) in regions
        .iter()
        .chain(core::iter::once(&(b.len(), b.len(), "end")))
    {
        ensure!(s >= cur, mk_ovl(prev, name));
        if let Some((rel, &byte)) = b[cur..s].iter().enumerate().find(|&(_, &x)| x != 0) {
            return Err(mk_pad(byte, cur + rel));
        }
        cur = e;
        prev = name;
    }
    for (i, &(_, _, exp, name)) in specs.iter().chain(extra.iter()).enumerate() {
        ensure!(ct_root_eq(&blake3_bytes(slices[i]), &exp), mk_hash(name));
    }
    ensure!(ct_root_eq(&h.artifact_blake3, &h.payload_blake3), mk_art());
    Ok(CommonNpkgSlices {
        symtab: slices[0],
        metadata: slices[1],
        exec_text: slices[2],
        payload: slices[3],
        witness: slices[4],
        approval: slices[5],
        extra: slices[6],
    })
}
pub(crate) fn decode_npkg_symtab<E>(
    symtab: &[u8],
    h: &RawNpkgBaseHeader,
    hdr_len: u64,
    layout: NpkgFatLayoutMode,
    strict_single_isa: bool,
    mk_err: impl Fn(u8, String) -> E,
) -> Result<(Vec<NpkgFlatSymbolEntry>, Vec<NpkgCoreIsaProfile>), E> {
    let (n, exec_len_usize) = (
        h.symtab_count as usize,
        usize::try_from(h.exec_text_len).map_err(|_| mk_err(1, "exec_text_len ovf".into()))?,
    );
    let (mut syms, mut profs, mut s1, mut sf) = (
        Vec::with_capacity(n),
        Vec::with_capacity(n),
        BTreeSet::new(),
        BTreeSet::new(),
    );
    for idx in 0..n {
        let e = &symtab[idx * NPKG_SYMTAB_ENTRY_SIZE..(idx + 1) * NPKG_SYMTAB_ENTRY_SIZE];
        let name = decode_nul_padded_with(&e[0..NPKG_SYM_NAME_MAX], "sym.name", |m| mk_err(0, m))?;
        let (off, size, stack, res) = (
            read_u32_le(e, 64).unwrap_or(0),
            read_u32_le(e, 68).unwrap_or(0),
            read_u32_le(e, 72).unwrap_or(0),
            read_u32_le(e, 76).unwrap_or(1),
        );
        ensure!(
            res == 0 && size != 0,
            mk_err(0, "bad symtab reserved/size".into())
        );
        validate_npkg_header_geometry(
            h.total_file_len,
            hdr_len,
            h.exec_text_off,
            h.exec_text_len,
            u64::from(off),
            u64::from(size),
        )
        .map_err(|_| mk_err(1, format!("`{name}` OOB")))?;
        let (ou, su) = (
            usize::try_from(off).map_err(|_| mk_err(1, format!("`{name}` OOB")))?,
            usize::try_from(size).map_err(|_| mk_err(1, format!("`{name}` OOB")))?,
        );
        verify_npkg_v3_symbol_in_exec_bounds(ou, su, exec_len_usize)
            .map_err(|_| mk_err(1, format!("`{name}` OOB")))?;
        let isa =
            decode_nul_padded_with(&e[80..80 + NPKG_SYM_ISA_MAX], "sym.isa", |m| mk_err(0, m))?;
        let prof = NpkgCoreIsaProfile::parse_relaxed(&isa);
        if strict_single_isa {
            ensure!(prof.is_some(), mk_err(3, format!("bad ISA `{isa}`")));
        }
        if let Some(tisa) = match prof {
            Some(NpkgCoreIsaProfile::Riscv64) => Some(TargetIsa::Riscv64),
            Some(NpkgCoreIsaProfile::Aarch64Neon) if strict_single_isa => Some(TargetIsa::Aarch64),
            _ => None,
        } {
            validate_isa_code_slice(tisa, u64::from(off), u64::from(size), h.exec_text_len)
                .map_err(|_| mk_err(2, "sym misaligned".into()))?;
        }
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => {
                ensure!(
                    NpkgCoreIsaProfile::parse_strict(&isa).is_some(),
                    mk_err(3, "bad ISA".into())
                );
                ensure!(
                    sf.insert((name.clone(), isa.clone())),
                    mk_err(4, "dup fat sym".into())
                );
            }
            NpkgFatLayoutMode::SingleIsa => {
                if strict_single_isa {
                    ensure!(
                        profs.first().is_none_or(|&fp| Some(fp) == prof),
                        mk_err(3, "mixed single ISA".into())
                    );
                }
                ensure!(s1.insert(name.clone()), mk_err(4, "dup sym".into()));
            }
        }
        if let Some(p) = prof {
            profs.push(p);
        }
        syms.push(NpkgFlatSymbolEntry {
            name,
            exec_offset: off,
            size_bytes: size,
            stack_bound_bytes: stack,
            isa,
        });
    }
    Ok((syms, profs))
}
pub(crate) fn decode_nfat_entries_with_hdr<'a, E>(
    payload: &'a [u8],
    slice_count: u32,
    dir_end: usize,
    mk_nfat: impl Fn(NfatCoreError, &'static str) -> E,
    mk_isa: impl Fn(u32) -> E,
    mk_oob: impl Fn(String) -> E,
    mk_hash: impl Fn(NpkgCoreIsaProfile) -> E,
) -> Result<Vec<NpkgFatSliceRecord<'a>>, E> {
    let count = usize::try_from(slice_count).map_err(|_| mk_oob("fat count".into()))?;
    let (mut entries, mut meta) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for idx in 0..count {
        let entry = parse_nfat_slice_record(payload, idx, slice_count)
            .map_err(|e| mk_nfat(e, "fat rec"))?;
        meta.push((
            NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id)
                .ok_or_else(|| mk_isa(entry.isa_wire_id))?,
            read_arr_with::<32, _>(
                payload,
                NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES + 32,
                || mk_oob("trunc fat".into()),
            )?,
        ));
        entries.push(entry);
    }
    verify_nfat_slice_table_and_zero_gaps(
        payload,
        dir_end,
        &entries,
        NFAT_SLICE_ALIGN_8,
        payload.len() as u64,
    )
    .map_err(|e| mk_nfat(e, "fat gaps"))?;
    entries
        .into_iter()
        .zip(meta)
        .map(|(entry, (isa_profile, rec_b3))| {
            let slice = checked_slice_with(
                payload,
                entry.offset,
                entry.len,
                "fat_payload_slice",
                &mk_oob,
            )?;
            ensure!(
                ct_root_eq(&blake3_bytes(slice), &rec_b3),
                mk_hash(isa_profile)
            );
            Ok(NpkgFatSliceRecord {
                isa_profile,
                payload_offset: entry.offset,
                payload_size_bytes: entry.len,
                artifact_blake3: rec_b3,
                payload_slice: slice,
            })
        })
        .collect()
}
fn map_nfat_core_err(err: NfatCoreError, ctx: &'static str) -> NpkgCoreError {
    use NfatCoreError as F;
    cerr(
        match err {
            F::EmptySlice | F::SliceOverflow | F::SliceExceedsPayload => {
                NpkgCoreErrorKind::SectionOob
            }
            F::SliceOverlapsDirectory | F::SliceOrderOrOverlap => NpkgCoreErrorKind::Overlap,
            F::SliceMisaligned => NpkgCoreErrorKind::Unaligned,
            F::DuplicateIsaWireId => NpkgCoreErrorKind::DuplicateIsaProfile,
            F::NonZeroPaddingByte => NpkgCoreErrorKind::PaddingTamper,
            _ => NpkgCoreErrorKind::InvalidFat,
        },
        format!("{ctx} ({err:?})"),
    )
}
pub fn verify_npkg_structural_bytes<'a>(
    b: &'a [u8],
) -> Result<NpkgStructuralView<'a>, NpkgCoreError> {
    use NpkgCoreErrorKind as K;
    ensure!(
        b.len() >= NPKG_HEADER_SIZE,
        cerr(K::TooShort, "input too short")
    );
    let file_len_u64 = u64::try_from(b.len()).map_err(|_| cerr(K::TooLarge, "size ovf"))?;
    ensure!(
        file_len_u64 <= NPKG_MAX_FILE_BYTES,
        cerr(K::TooLarge, "exceeds max")
    );
    let h = parse_npkg_base_header(b, || cerr(K::TooShort, "trunc hdr"))?;
    let format = match (h.magic, h.version) {
        (m, v) if m == NPKG_MAGIC && v == NPKG_VERSION => {
            match NpkgFatLayoutMode::from_is_fat_flag(h.flags) {
                NpkgFatLayoutMode::SingleIsa => NpkgContainerFormat::SingleIsaV1,
                NpkgFatLayoutMode::FatMultiIsa => NpkgContainerFormat::FatMultiIsaV1,
            }
        }
        (m, v) if m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2 => {
            ensure!(
                (h.flags & NPKG_FLAG_FAT_MULTI_ISA) != 0,
                cerr(K::FlagMismatch, "v2 requires FAT_MULTI_ISA")
            );
            NpkgContainerFormat::FatMultiIsaV2
        }
        (m, v) if m == NPKG_MAGIC || m == NPKG_MAGIC_V2 => {
            return Err(cerr(K::BadVersion, format!("bad version {v}")))
        }
        _ => return Err(cerr(K::BadMagic, "bad magic")),
    };
    ensure!(
        (h.flags & !NPKG_KNOWN_FLAGS_MASK) == 0,
        cerr(K::UnknownFlags, "unknown flags")
    );
    ensure!(
        h.reserved_zero == 0 && h.slot_448 == [0u8; 32],
        cerr(K::NonZeroReserved, "reserved non-zero")
    );
    let elf_kind = decode_elf_kind_from_flags(h.flags, || {
        cerr(K::FlagMismatch, "need ELF_EXEC xor ELF_DYN")
    })?;
    ensure!(
        h.total_file_len == file_len_u64,
        cerr(K::LengthMismatch, "total_file_len mismatch")
    );
    ensure!(
        ct_root_eq(
            &blake3_bytes(&b[..NPKG_HEADER_HASH_COVERED]),
            &h.header_blake3
        ),
        cerr(K::HeaderHashMismatch, "hdr BLAKE3 mismatch")
    );
    h.check_section_flags_and_sizes(false).map_err(|c| {
        cerr(
            match c {
                0 => K::BadSymtab,
                1 => K::SectionOob,
                2 => K::Unaligned,
                _ => K::FlagMismatch,
            },
            "bad section hdr",
        )
    })?;
    validate_npkg_file_sections_disjoint(
        file_len_u64,
        NPKG_HEADER_SIZE as u64,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
    )
    .map_err(|e| {
        cerr(
            match e {
                NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => {
                    K::TooShort
                }
                NpkgHeaderCoreError::PayloadOverlapsHeader
                | NpkgHeaderCoreError::ExecTextOverlapsHeader
                | NpkgHeaderCoreError::PayloadExecTextOverlap => K::Overlap,
                _ => K::SectionOob,
            },
            format!("npkg geom ({e:?})"),
        )
    })?;
    let s = verify_common_npkg_sections(
        b,
        &h,
        NPKG_HEADER_SIZE,
        None,
        |m| cerr(K::SectionOob, m),
        |p, n| cerr(K::Overlap, format!("{p}/{n} overlap")),
        |byte, off| cerr(K::PaddingTamper, format!("pad 0x{byte:02x}@{off}")),
        |n| cerr(K::SectionHashMismatch, format!("{n} hash")),
        || cerr(K::ArtifactHashMismatch, "artifact != payload"),
    )?;
    let layout = format.layout_mode();
    let (symbols, _) = decode_npkg_symtab(
        s.symtab,
        &h,
        NPKG_HEADER_SIZE as u64,
        layout,
        false,
        |c, m| {
            cerr(
                match c {
                    0 => K::BadSymbol,
                    1 => K::SymbolForged,
                    2 => K::Unaligned,
                    3 => K::UnknownIsa,
                    _ => K::DuplicateSymbol,
                },
                m,
            )
        },
    )?;
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => Vec::new(),
        NpkgFatLayoutMode::FatMultiIsa => {
            let hdr = parse_nfat_header(s.payload).map_err(|e| map_nfat_core_err(e, "fat hdr"))?;
            let recs = decode_nfat_entries_with_hdr(
                s.payload,
                hdr.slice_count,
                hdr.dir_end,
                map_nfat_core_err,
                |w| cerr(K::UnknownIsa, format!("bad wire_id={w}")),
                |m| cerr(K::SectionOob, m),
                |p| cerr(K::SliceHashMismatch, format!("{} hash", p.as_str())),
            )?;
            for r in &recs {
                if r.isa_profile == NpkgCoreIsaProfile::Riscv64
                    && r.payload_slice.starts_with(&ELF_MAGIC)
                {
                    parse_elf64_header_for_isa(r.payload_slice, TargetIsa::Riscv64)
                        .map_err(|e| cerr(K::UnknownIsa, format!("riscv64 ELF: {e:?}")))?;
                }
            }
            recs
        }
    };
    Ok(NpkgStructuralView {
        format,
        elf_kind,
        h,
        s,
        symbols,
        fat_slices,
    })
}
pub fn verify_npkg_container_bytes<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
    use NpkgCoreErrorKind as K;
    let structure = verify_npkg_structural_bytes(npkg_bytes)?;
    let msg = |v2: bool| {
        if v2 {
            structure.canonical_lms_signing_message_v2()
        } else {
            structure.canonical_lms_signing_message()
        }
    };
    let auth_verdict = match auth {
        NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            ensure!(
                ct_root_eq(structure.spec_id(), expected_spec_id),
                cerr(K::SpecIdMismatch, "spec_id mismatch")
            );
            ensure!(
                ct_root_eq(structure.exec_text_blake3(), expected_exec_text_blake3),
                cerr(K::ExecTextHashMismatch, "exec_text mismatch")
            );
            ensure!(
                expected_artifact_blake3
                    .as_ref()
                    .is_none_or(|e| ct_root_eq(structure.artifact_blake3(), e)),
                cerr(K::ArtifactHashMismatch, "artifact mismatch")
            );
            NpkgAuthVerdict::KeylessBlake3Pin
        }
        NpkgCoreAuth::PinnedLmsSignature { pubkey, signature }
        | NpkgCoreAuth::PinnedLmsSignatureV2 { pubkey, signature } => NpkgAuthVerdict::LmsVerified(
            verify_lms_signature(
                pubkey,
                signature,
                &msg(matches!(
                    auth,
                    NpkgCoreAuth::PinnedLmsSignatureV2 {
                        pubkey: _,
                        signature: _
                    }
                )),
            )
            .map_err(|e| cerr(K::LmsSignatureInvalid, format!("LMS: {e}")))?,
        ),
        NpkgCoreAuth::PinnedHssSignature { pubkey, signature }
        | NpkgCoreAuth::PinnedHssSignatureV2 { pubkey, signature } => NpkgAuthVerdict::HssVerified(
            verify_hss_signature(
                pubkey,
                &msg(matches!(
                    auth,
                    NpkgCoreAuth::PinnedHssSignatureV2 {
                        pubkey: _,
                        signature: _
                    }
                )),
                signature,
            )
            .map_err(|e| cerr(K::LmsSignatureInvalid, format!("HSS: {e}")))?,
        ),
    };
    Ok(NpkgContainerView {
        structure,
        auth_verdict,
    })
}
