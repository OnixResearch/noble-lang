#![forbid(unsafe_code)]
//! One Executable-Image Authority: `LoaderImage<StaticPvh | DynamicCarrier>`, `RxRange`, and `VerifiedLmsDossierApproval`.

use std::{fmt, marker::PhantomData};
use serde::Serialize;

use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le, validate_dynamic_carrier_header_and_pt_loads,
    validate_pt_load_geometry, validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr, ElfCoreError, PtLoadEntry,
    ELF64_PHENTSIZE, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
#[cfg(feature = "pvh-audit")]
use noble_pcc_core::pvh_pt_audit::{audit_r5_boot_image, audit_static_pvh_boot_image, R5BootFacts, StaticPvhBootLayout};

use crate::pqc_lms::{canonical_approval_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature, VerifiedLmsSignature};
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsDossierApproval { dossier_blake3: String, spec_id: String, contract_id: String, abi_id: String, approved_by: String, approved_at_utc: String, signature_kind: String, lms_signature: VerifiedLmsSignature }
impl VerifiedLmsDossierApproval {
    pub fn dossier_blake3(&self) -> &str { &self.dossier_blake3 } pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id } pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn approved_by(&self) -> &str { &self.approved_by } pub fn approved_at_utc(&self) -> &str { &self.approved_at_utc }
    pub fn signature_kind(&self) -> &str { &self.signature_kind } pub fn lms_signature(&self) -> &VerifiedLmsSignature { &self.lms_signature }
}
fn hex32(b: [u8; 32]) -> String { crate::pqc_lms::encode_hex(&b) }

pub fn verify_lms_signed_dossier_approval(
    approval: &UntrustedLmsDossierApproval, pubkey: &LmsPublicKey, expected_dossier_blake3: [u8; 32],
    expected_spec_id: [u8; 32], expected_contract_id: [u8; 32], expected_abi_id: [u8; 32],
) -> Result<VerifiedLmsDossierApproval, LoaderImageError> {
    let UntrustedLmsDossierApproval { ref schema, ref dossier_blake3, ref spec_id, ref contract_id, ref abi_id, ref approved_by, ref approved_at_utc, ref signature_kind, ref lms_signature_hex } = *approval;
    let inv = |m: String| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, m);
    if schema != LMS_DOSSIER_APPROVAL_SCHEMA { return Err(inv(format!("unexpected schema `{schema}`"))); }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND { return Err(inv(format!("unexpected signature_kind `{signature_kind}`"))); }
    if approved_by.trim().is_empty() || approved_at_utc.trim().is_empty() { return Err(inv("empty approved_by/approved_at_utc".into())); }
    let check_pin = |raw: &str, f: &str, exp: [u8; 32]| -> Result<[u8; 32], LoaderImageError> {
        let p = decode_hex_32(raw, f).map_err(|e| inv(e.message))?;
        if p != exp { return Err(inv(format!("approval {f} `{raw}` != `{}`", hex32(exp)))); } Ok(p)
    };
    let (pd, ps, pc, pa) = (check_pin(dossier_blake3, "dossier_blake3", expected_dossier_blake3)?, check_pin(spec_id, "spec_id", expected_spec_id)?, check_pin(contract_id, "contract_id", expected_contract_id)?, check_pin(abi_id, "abi_id", expected_abi_id)?);
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let msg = canonical_approval_signing_message(&pd, &ps, &pc, &pa, approved_by, approved_at_utc).map_err(|e| LoaderImageError::new(e.code, e.message))?;
    let lms_signature = verify_lms_signature(pubkey, &sig, &msg).map_err(|e| LoaderImageError::new(e.code, e.message))?;
    Ok(VerifiedLmsDossierApproval { dossier_blake3: hex32(pd), spec_id: hex32(ps), contract_id: hex32(pc), abi_id: hex32(pa), approved_by: approved_by.clone(), approved_at_utc: approved_at_utc.clone(), signature_kind: signature_kind.clone(), lms_signature })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct PhysAddr(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct VirtAddr(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct ImageOffset(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct FileOffset(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)] pub struct LoaderImageError { pub code: String, pub message: String }
impl LoaderImageError { pub fn new(code: &'static str, msg: impl Into<String>) -> Self { Self { code: code.into(), message: msg.into() } } }
impl fmt::Display for LoaderImageError { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) } }
impl std::error::Error for LoaderImageError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct StaticPvh;
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct DynamicCarrier;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> { bytes: Vec<u8>, image_blake3: [u8; 32], image_generation: u64, pt_loads: Vec<PtLoadEntry>, _mode: PhantomData<Mode> }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxRange { image_blake3: [u8; 32], image_generation: u64, vaddr: u64, file_offset: u64, len: u64, range_blake3: [u8; 32] }
impl RxRange {
    pub fn image_blake3(&self) -> [u8; 32] { self.image_blake3 } pub fn image_generation(&self) -> u64 { self.image_generation }
    pub fn vaddr(&self) -> u64 { self.vaddr } pub fn virt_addr(&self) -> VirtAddr { VirtAddr(self.vaddr) }
    pub fn file_offset(&self) -> u64 { self.file_offset } pub fn file_off(&self) -> FileOffset { FileOffset(self.file_offset) }
    pub fn len(&self) -> u64 { self.len } pub fn is_empty(&self) -> bool { self.len == 0 } pub fn range_blake3(&self) -> [u8; 32] { self.range_blake3 }
}

fn map_elf_validation_error(err: ElfCoreError) -> LoaderImageError {
    LoaderImageError::new(match err {
        ElfCoreError::StaticPvhRequiresEtExec => E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
        ElfCoreError::ForbiddenDynamicPhdr | ElfCoreError::ForbiddenRelocOrDynamicShdr => E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
        ElfCoreError::PhdrTableOutOfBounds => E_LOADER_PHDR_PARSE,
        ElfCoreError::TruncatedHeader | ElfCoreError::BadMagic | ElfCoreError::BadClass | ElfCoreError::BadEndian | ElfCoreError::BadVersion | ElfCoreError::BadMachine | ElfCoreError::BadEhsize | ElfCoreError::BadPhentsize | ElfCoreError::ExtendedPhnum | ElfCoreError::BadElfType | ElfCoreError::ShdrTableOutOfBounds => E_LOADER_ELF_HEADER,
        ElfCoreError::ExecutableGnuStack | ElfCoreError::SegmentPageCongruenceViolation | ElfCoreError::SegmentFileszExceedsMemsz | ElfCoreError::SegmentFileOutOfBounds | ElfCoreError::SegmentVaddrOverflow | ElfCoreError::SegmentPaddrOverflow | ElfCoreError::SegmentWxViolation | ElfCoreError::SegmentUnsortedOrPageOverlap | ElfCoreError::PvhPaddrVaddrMismatch | ElfCoreError::PvhPhysicalOverlap | ElfCoreError::VaddrRangeOverflow | ElfCoreError::VaddrNotContained | ElfCoreError::SegmentFlagsMismatch => E_LOADER_PT_LOAD_GEOMETRY,
    }, format!("Verus ELF64 validation failed: {err:?}"))
}

fn parse_phdrs(bytes: &[u8], forbid_dynamic: bool) -> Result<Vec<PtLoadEntry>, LoaderImageError> {
    let hdr = parse_elf64_header(bytes).map_err(|e| LoaderImageError::new(E_LOADER_ELF_HEADER, format!("invalid ELF64 header: {e:?}")))?;
    if forbid_dynamic { validate_static_pvh_phdr_and_shdr(bytes, &hdr).map_err(map_elf_validation_error)?; }
    let (pe, mut pt_loads) = (|m: &str| LoaderImageError::new(E_LOADER_PHDR_PARSE, m), Vec::with_capacity(usize::from(hdr.e_phnum)));
    for i in 0..usize::from(hdr.e_phnum) {
        let off = (hdr.e_phoff as usize).checked_add(i.saturating_mul(usize::from(ELF64_PHENTSIZE))).ok_or_else(|| pe("PHDR overflow"))?;
        let p_type = read_u32_le(bytes, off).ok_or_else(|| pe("p_type"))?;
        if !forbid_dynamic && p_type == PT_GNU_STACK { if (read_u32_le(bytes, off.saturating_add(4)).ok_or_else(|| pe("PT_GNU_STACK"))? & PF_X) != 0 { return Err(LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, "executable PT_GNU_STACK forbidden")); } }
        if p_type == PT_LOAD {
            pt_loads.push(PtLoadEntry { p_flags: read_u32_le(bytes, off.saturating_add(4)).ok_or_else(|| pe("p_flags"))?, p_offset: read_u64_le(bytes, off.saturating_add(8)).ok_or_else(|| pe("p_offset"))?, p_vaddr: read_u64_le(bytes, off.saturating_add(16)).ok_or_else(|| pe("p_vaddr"))?, p_paddr: read_u64_le(bytes, off.saturating_add(24)).ok_or_else(|| pe("p_paddr"))?, p_filesz: read_u64_le(bytes, off.saturating_add(32)).ok_or_else(|| pe("p_filesz"))?, p_memsz: read_u64_le(bytes, off.saturating_add(40)).ok_or_else(|| pe("p_memsz"))? });
        }
    }
    if !forbid_dynamic { validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads).map_err(map_elf_validation_error)?; }
    validate_pt_load_geometry(&pt_loads, bytes.len() as u64).map_err(|e| LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, format!("PT_LOAD geometry failed: {e:?}")))?;
    Ok(pt_loads)
}

impl LoaderImage<StaticPvh> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt_loads).map_err(|e| LoaderImageError::new(E_LOADER_PVH_PHYSICAL_PLACEMENT, format!("PVH placement failed: {e:?}")))?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self { bytes, image_blake3, image_generation: generation, pt_loads, _mode: PhantomData })
    }
    #[cfg(feature = "pvh-audit")] pub fn audit_r5_boot(&self) -> Result<R5BootFacts, LoaderImageError> { audit_r5_boot_image(&self.bytes).map_err(|e| LoaderImageError::new(E_LOADER_R5_BOOT_AUDIT, format!("Verus R5 boot audit failed: {e:?}"))) }
    #[cfg(feature = "pvh-audit")] pub fn audit_static_pvh_boot(&self, layout: &StaticPvhBootLayout) -> Result<R5BootFacts, LoaderImageError> { audit_static_pvh_boot_image(&self.bytes, layout).map_err(|e| LoaderImageError::new(E_LOADER_R5_BOOT_AUDIT, format!("Verus static PVH boot audit failed: {e:?}"))) }
}
impl LoaderImage<DynamicCarrier> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, false)?; let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self { bytes, image_blake3, image_generation: generation, pt_loads, _mode: PhantomData })
    }
}
impl<Mode> LoaderImage<Mode> {
    pub fn bytes(&self) -> &[u8] { &self.bytes } pub fn image_blake3(&self) -> [u8; 32] { self.image_blake3 }
    pub fn image_generation(&self) -> u64 { self.image_generation } pub fn pt_loads(&self) -> &[PtLoadEntry] { &self.pt_loads }
    fn checked_file_slice(&self, file_offset: u64, len: u64) -> Result<&[u8], LoaderImageError> {
        let nf = |m: &str| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, m);
        let (s, l) = (usize::try_from(file_offset).map_err(|_| nf("file_offset overflow"))?, usize::try_from(len).map_err(|_| nf("len overflow"))?);
        let e = s.checked_add(l).ok_or_else(|| nf("file slice end overflow"))?;
        self.bytes.get(s..e).ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, format!("RX slice [0x{s:x}..0x{e:x}) OOB")))
    }
    pub fn rx_slice(&self, range: &RxRange) -> Result<&[u8], LoaderImageError> {
        if range.image_blake3() != self.image_blake3 || range.image_generation() != self.image_generation { return Err(LoaderImageError::new(E_LOADER_IMAGE_MISMATCH, "RxRange belongs to different LoaderImage")); }
        self.checked_file_slice(range.file_offset(), range.len())
    }
    pub fn rx_range(&self, vaddr: u64, len: u64) -> Result<RxRange, LoaderImageError> {
        if len == 0 { return Err(LoaderImageError::new(E_LOADER_EMPTY_RANGE, "RX range length must be non-zero")); }
        let idx = find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W).map_err(|e| match e {
            ElfCoreError::SegmentFlagsMismatch => LoaderImageError::new(E_LOADER_RANGE_FLAGS_MISMATCH, format!("[0x{vaddr:x}..+0x{len:x}) violates RX (!W)")),
            other => LoaderImageError::new(E_LOADER_RANGE_NOT_CONTAINED, format!("[0x{vaddr:x}..+0x{len:x}) not in PT_LOAD: {other:?}")),
        })?;
        let seg = &self.pt_loads[idx]; let delta = vaddr.saturating_sub(seg.p_vaddr);
        if delta.checked_add(len).ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "delta+len overflow"))? > seg.p_filesz { return Err(LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX range extends into BSS")); }
        let file_offset = seg.p_offset.checked_add(delta).ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "file_offset overflow"))?;
        Ok(RxRange { image_blake3: self.image_blake3, image_generation: self.image_generation, vaddr, file_offset, len, range_blake3: *blake3::hash(self.checked_file_slice(file_offset, len)?).as_bytes() })
    }
}
