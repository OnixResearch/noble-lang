#![forbid(unsafe_code)]
//! One Executable-Image Authority: `LoaderImage<StaticPvh | DynamicCarrier>`,
//! `RxRange`, and `VerifiedLmsDossierApproval` (zero `Deserialize`/`Default` on witnesses).

use std::fmt;
use std::marker::PhantomData;

use serde::Serialize;

use noble_pcc_elf_core::elf64_loader::{
    ELF64_PHENTSIZE, ElfCoreError, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD, PtLoadEntry,
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_pt_load_geometry,
    validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr,
};
#[cfg(feature = "pvh-audit")]
use noble_pcc_core::pvh_pt_audit::{
    R5BootFacts, StaticPvhBootLayout, audit_r5_boot_image, audit_static_pvh_boot_image,
};

use crate::pqc_lms::{
    canonical_approval_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature,
    VerifiedLmsSignature,
};
pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use crate::release::check::decode_hex_32;

pub const E_LOADER_ELF_HEADER: &str = "E_LOADER_ELF_HEADER";
pub const E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC: &str = "E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC";
pub const E_LOADER_PHDR_PARSE: &str = "E_LOADER_PHDR_PARSE";
pub const E_LOADER_PT_LOAD_GEOMETRY: &str = "E_LOADER_PT_LOAD_GEOMETRY";
pub const E_LOADER_PVH_PHYSICAL_PLACEMENT: &str = "E_LOADER_PVH_PHYSICAL_PLACEMENT";
pub const E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH: &str = "E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH";
pub const E_LOADER_EMPTY_RANGE: &str = "E_LOADER_EMPTY_RANGE";
pub const E_LOADER_RANGE_NOT_CONTAINED: &str = "E_LOADER_RANGE_NOT_CONTAINED";
pub const E_LOADER_RANGE_FLAGS_MISMATCH: &str = "E_LOADER_RANGE_FLAGS_MISMATCH";
pub const E_LOADER_NON_FILE_BACKED_RX: &str = "E_LOADER_NON_FILE_BACKED_RX";
pub const E_LOADER_IMAGE_MISMATCH: &str = "E_LOADER_IMAGE_MISMATCH";
pub const E_LOADER_R5_BOOT_AUDIT: &str = "E_LOADER_R5_BOOT_AUDIT";
pub const E_PROFILE_DOSSIER_APPROVAL_INVALID: &str = "E_PROFILE_DOSSIER_APPROVAL_INVALID";
pub const LMS_DOSSIER_APPROVAL_SCHEMA: &str = "noble-spec-dossier-lms-approval/v1";

/// Sealed, cryptographically verified CNSA 2.0 LMS detached dossier approval (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsDossierApproval {
    dossier_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    approved_by: String,
    approved_at_utc: String,
    signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}

impl VerifiedLmsDossierApproval {
    pub fn dossier_blake3(&self) -> &str { &self.dossier_blake3 }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn approved_by(&self) -> &str { &self.approved_by }
    pub fn approved_at_utc(&self) -> &str { &self.approved_at_utc }
    pub fn signature_kind(&self) -> &str { &self.signature_kind }
    pub fn lms_signature(&self) -> &VerifiedLmsSignature { &self.lms_signature }
}

fn hex32(b: [u8; 32]) -> String { blake3::Hash::from_bytes(b).to_hex().to_string() }

/// Verify an [`UntrustedLmsDossierApproval`] against [`LmsPublicKey`] and expected 4-layer identity.
pub fn verify_lms_signed_dossier_approval(
    approval: &UntrustedLmsDossierApproval,
    pubkey: &LmsPublicKey,
    expected_dossier_blake3: [u8; 32],
    expected_spec_id: [u8; 32],
    expected_contract_id: [u8; 32],
    expected_abi_id: [u8; 32],
) -> Result<VerifiedLmsDossierApproval, LoaderImageError> {
    let UntrustedLmsDossierApproval {
        ref schema, ref dossier_blake3, ref spec_id, ref contract_id, ref abi_id,
        ref approved_by, ref approved_at_utc, ref signature_kind, ref lms_signature_hex,
    } = *approval;
    let inv = |msg: String| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, msg);
    if schema != LMS_DOSSIER_APPROVAL_SCHEMA {
        return Err(inv(format!("unexpected LMS dossier approval schema `{schema}` (required `{LMS_DOSSIER_APPROVAL_SCHEMA}`)")));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(inv(format!("unexpected LMS dossier approval signature_kind `{signature_kind}` (required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`)")));
    }
    if approved_by.trim().is_empty() || approved_at_utc.trim().is_empty() {
        return Err(inv("LMS dossier approval requires non-empty approved_by and approved_at_utc".into()));
    }
    let check_pin = |raw: &str, field: &str, expected: [u8; 32]| -> Result<[u8; 32], LoaderImageError> {
        let parsed = decode_hex_32(raw, field).map_err(|e| inv(e.message))?;
        if parsed != expected {
            return Err(inv(format!("LMS dossier approval {field} `{raw}` disagrees with expected `{}`", hex32(expected))));
        }
        Ok(parsed)
    };
    let parsed_dossier = check_pin(dossier_blake3, "dossier_blake3", expected_dossier_blake3)?;
    let parsed_spec = check_pin(spec_id, "spec_id", expected_spec_id)?;
    let parsed_contract = check_pin(contract_id, "contract_id", expected_contract_id)?;
    let parsed_abi = check_pin(abi_id, "abi_id", expected_abi_id)?;

    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let signing_msg = canonical_approval_signing_message(
        &parsed_dossier, &parsed_spec, &parsed_contract, &parsed_abi, approved_by, approved_at_utc,
    ).map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let lms_signature = verify_lms_signature(pubkey, &sig, &signing_msg).map_err(|e| LoaderImageError::new(e.code, e.message))?;

    Ok(VerifiedLmsDossierApproval {
        dossier_blake3: hex32(parsed_dossier), spec_id: hex32(parsed_spec),
        contract_id: hex32(parsed_contract), abi_id: hex32(parsed_abi),
        approved_by: approved_by.clone(), approved_at_utc: approved_at_utc.clone(),
        signature_kind: signature_kind.clone(), lms_signature,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhysAddr(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VirtAddr(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImageOffset(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileOffset(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImageError { pub code: String, pub message: String }

impl LoaderImageError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code: code.to_string(), message: message.into() }
    }
}
impl fmt::Display for LoaderImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}
impl std::error::Error for LoaderImageError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;

/// Immutable, Verus-validated executable ELF64 image parameterized by loader mode (zero `Deserialize`/`Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}

/// Private-constructor handle binding a verified, file-backed, W^X-compliant RX byte range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxRange {
    image_blake3: [u8; 32],
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
    range_blake3: [u8; 32],
}

impl RxRange {
    pub fn image_blake3(&self) -> [u8; 32] { self.image_blake3 }
    pub fn image_generation(&self) -> u64 { self.image_generation }
    pub fn vaddr(&self) -> u64 { self.vaddr }
    pub fn virt_addr(&self) -> VirtAddr { VirtAddr(self.vaddr) }
    pub fn file_offset(&self) -> u64 { self.file_offset }
    pub fn file_off(&self) -> FileOffset { FileOffset(self.file_offset) }
    pub fn len(&self) -> u64 { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    pub fn range_blake3(&self) -> [u8; 32] { self.range_blake3 }
}

fn map_elf_validation_error(err: ElfCoreError) -> LoaderImageError {
    let code = match err {
        ElfCoreError::StaticPvhRequiresEtExec => E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
        ElfCoreError::ForbiddenDynamicPhdr | ElfCoreError::ForbiddenRelocOrDynamicShdr => E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
        ElfCoreError::PhdrTableOutOfBounds => E_LOADER_PHDR_PARSE,
        ElfCoreError::TruncatedHeader | ElfCoreError::BadMagic | ElfCoreError::BadClass
        | ElfCoreError::BadEndian | ElfCoreError::BadVersion | ElfCoreError::BadMachine
        | ElfCoreError::BadEhsize | ElfCoreError::BadPhentsize | ElfCoreError::ExtendedPhnum
        | ElfCoreError::BadElfType | ElfCoreError::ShdrTableOutOfBounds => E_LOADER_ELF_HEADER,
        ElfCoreError::ExecutableGnuStack | ElfCoreError::SegmentPageCongruenceViolation
        | ElfCoreError::SegmentFileszExceedsMemsz | ElfCoreError::SegmentFileOutOfBounds
        | ElfCoreError::SegmentVaddrOverflow | ElfCoreError::SegmentPaddrOverflow
        | ElfCoreError::SegmentWxViolation | ElfCoreError::SegmentUnsortedOrPageOverlap
        | ElfCoreError::PvhPaddrVaddrMismatch | ElfCoreError::PvhPhysicalOverlap
        | ElfCoreError::VaddrRangeOverflow | ElfCoreError::VaddrNotContained
        | ElfCoreError::SegmentFlagsMismatch => E_LOADER_PT_LOAD_GEOMETRY,
    };
    LoaderImageError::new(code, format!("Verus ELF64 validation failed: {err:?}"))
}

fn parse_phdrs(bytes: &[u8], forbid_dynamic: bool) -> Result<Vec<PtLoadEntry>, LoaderImageError> {
    let hdr = parse_elf64_header(bytes).map_err(|e| LoaderImageError::new(E_LOADER_ELF_HEADER, format!("invalid ELF64 header: {e:?}")))?;
    if forbid_dynamic {
        validate_static_pvh_phdr_and_shdr(bytes, &hdr).map_err(map_elf_validation_error)?;
    }
    let phdr_err = |msg: &str| LoaderImageError::new(E_LOADER_PHDR_PARSE, msg);
    let mut pt_loads = Vec::with_capacity(usize::from(hdr.e_phnum));
    for i in 0..usize::from(hdr.e_phnum) {
        let off = (hdr.e_phoff as usize).checked_add(i.saturating_mul(usize::from(ELF64_PHENTSIZE)))
            .ok_or_else(|| phdr_err("program header offset overflow"))?;
        let p_type = read_u32_le(bytes, off).ok_or_else(|| phdr_err("truncated p_type in PHDR"))?;
        if !forbid_dynamic && p_type == PT_GNU_STACK {
            let p_flags = read_u32_le(bytes, off.saturating_add(4)).ok_or_else(|| phdr_err("truncated p_flags in PT_GNU_STACK"))?;
            if (p_flags & PF_X) != 0 {
                return Err(LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, "executable PT_GNU_STACK (PF_X) forbidden on DynamicCarrier"));
            }
        }
        if p_type == PT_LOAD {
            pt_loads.push(PtLoadEntry {
                p_flags: read_u32_le(bytes, off.saturating_add(4)).ok_or_else(|| phdr_err("truncated p_flags"))?,
                p_offset: read_u64_le(bytes, off.saturating_add(8)).ok_or_else(|| phdr_err("truncated p_offset"))?,
                p_vaddr: read_u64_le(bytes, off.saturating_add(16)).ok_or_else(|| phdr_err("truncated p_vaddr"))?,
                p_paddr: read_u64_le(bytes, off.saturating_add(24)).ok_or_else(|| phdr_err("truncated p_paddr"))?,
                p_filesz: read_u64_le(bytes, off.saturating_add(32)).ok_or_else(|| phdr_err("truncated p_filesz"))?,
                p_memsz: read_u64_le(bytes, off.saturating_add(40)).ok_or_else(|| phdr_err("truncated p_memsz"))?,
            });
        }
    }
    if !forbid_dynamic {
        validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads).map_err(map_elf_validation_error)?;
    }
    validate_pt_load_geometry(&pt_loads, bytes.len() as u64)
        .map_err(|e| LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, format!("PT_LOAD geometry validation failed: {e:?}")))?;
    Ok(pt_loads)
}

impl LoaderImage<StaticPvh> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt_loads)
            .map_err(|e| LoaderImageError::new(E_LOADER_PVH_PHYSICAL_PLACEMENT, format!("PVH physical placement failed: {e:?}")))?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self { bytes, image_blake3, image_generation: generation, pt_loads, _mode: PhantomData })
    }

    #[cfg(feature = "pvh-audit")]
    pub fn audit_r5_boot(&self) -> Result<R5BootFacts, LoaderImageError> {
        audit_r5_boot_image(&self.bytes).map_err(|e| LoaderImageError::new(E_LOADER_R5_BOOT_AUDIT, format!("Verus R5 boot image audit failed: {e:?}")))
    }

    #[cfg(feature = "pvh-audit")]
    pub fn audit_static_pvh_boot(&self, layout: &StaticPvhBootLayout) -> Result<R5BootFacts, LoaderImageError> {
        audit_static_pvh_boot_image(&self.bytes, layout).map_err(|e| LoaderImageError::new(E_LOADER_R5_BOOT_AUDIT, format!("Verus static PVH boot audit failed: {e:?}")))
    }
}

impl LoaderImage<DynamicCarrier> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, false)?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self { bytes, image_blake3, image_generation: generation, pt_loads, _mode: PhantomData })
    }
}

impl<Mode> LoaderImage<Mode> {
    pub fn bytes(&self) -> &[u8] { &self.bytes }
    pub fn image_blake3(&self) -> [u8; 32] { self.image_blake3 }
    pub fn image_generation(&self) -> u64 { self.image_generation }
    pub fn pt_loads(&self) -> &[PtLoadEntry] { &self.pt_loads }

    fn checked_file_slice(&self, file_offset: u64, len: u64) -> Result<&[u8], LoaderImageError> {
        let non_fb = |m: &str| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, m);
        let start = usize::try_from(file_offset).map_err(|_| non_fb("RX file_offset exceeds usize"))?;
        let len_usize = usize::try_from(len).map_err(|_| non_fb("RX len exceeds usize"))?;
        let end = start.checked_add(len_usize).ok_or_else(|| non_fb("RX file slice end overflowed usize"))?;
        self.bytes.get(start..end).ok_or_else(|| {
            LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, format!("RX file slice [0x{start:x}..0x{end:x}) out of bounds for image len 0x{:x}", self.bytes.len()))
        })
    }

    pub fn rx_slice(&self, range: &RxRange) -> Result<&[u8], LoaderImageError> {
        if range.image_blake3() != self.image_blake3 || range.image_generation() != self.image_generation {
            return Err(LoaderImageError::new(E_LOADER_IMAGE_MISMATCH, "RxRange does not belong to this LoaderImage instance/generation"));
        }
        self.checked_file_slice(range.file_offset(), range.len())
    }

    pub fn rx_range(&self, vaddr: u64, len: u64) -> Result<RxRange, LoaderImageError> {
        if len == 0 {
            return Err(LoaderImageError::new(E_LOADER_EMPTY_RANGE, "RX range length must be non-zero"));
        }
        let seg_idx = find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W).map_err(|e| match e {
            ElfCoreError::SegmentFlagsMismatch => LoaderImageError::new(E_LOADER_RANGE_FLAGS_MISMATCH, format!("range [0x{vaddr:x}..+0x{len:x}) violates RX (!W) segment flags")),
            other => LoaderImageError::new(E_LOADER_RANGE_NOT_CONTAINED, format!("range [0x{vaddr:x}..+0x{len:x}) not contained in PT_LOAD: {other:?}")),
        })?;
        let seg = &self.pt_loads[seg_idx];
        let delta = vaddr.saturating_sub(seg.p_vaddr);
        let end_in_seg = delta.checked_add(len).ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX delta + len overflowed u64"))?;
        if end_in_seg > seg.p_filesz {
            return Err(LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, format!("RX range [0x{vaddr:x}..+0x{len:x}) extends into BSS (0x{end_in_seg:x} > 0x{:x})", seg.p_filesz)));
        }
        let file_offset = seg.p_offset.checked_add(delta).ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX file_offset overflowed u64"))?;
        let slice = self.checked_file_slice(file_offset, len)?;
        Ok(RxRange {
            image_blake3: self.image_blake3, image_generation: self.image_generation,
            vaddr, file_offset, len, range_blake3: *blake3::hash(slice).as_bytes(),
        })
    }
}
