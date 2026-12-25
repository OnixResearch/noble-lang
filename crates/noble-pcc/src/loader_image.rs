pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use crate::{
    pqc_lms::{
        canonical_approval_signing_message, encode_hex, verify_lms_signature, LmsPublicKey,
        LmsSignature, VerifiedLmsSignature,
    },
    release::check::decode_hex_32,
};
use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_pt_load_geometry,
    validate_pvh_physical_placement, validate_static_pvh_phdr_and_shdr, ElfCoreError, PtLoadEntry,
    ELF64_PHENTSIZE, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
use serde::Serialize;
use std::marker::PhantomData;
pub_codes!(
    E_LOADER_ELF_HEADER,
    E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
    E_LOADER_PHDR_PARSE,
    E_LOADER_PT_LOAD_GEOMETRY,
    E_LOADER_PVH_PHYSICAL_PLACEMENT,
    E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
    E_LOADER_EMPTY_RANGE,
    E_LOADER_RANGE_NOT_CONTAINED,
    E_LOADER_RANGE_FLAGS_MISMATCH,
    E_LOADER_NON_FILE_BACKED_RX,
    E_LOADER_IMAGE_MISMATCH,
    E_PROFILE_DOSSIER_APPROVAL_INVALID
);
pub const LMS_DOSSIER_APPROVAL_SCHEMA: &str = "noble-spec-dossier-lms-approval/v1";
crate::define_string_error!(LoaderImageError);
#[doc = "```compile_fail,E0451\nuse noble_pcc::{loader_image::VerifiedLmsDossierApproval, pqc_lms::VerifiedLmsSignature}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedLmsDossierApproval { VerifiedLmsDossierApproval { dossier_blake3: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), approved_by: String::new(), approved_at_utc: String::new(), signature_kind: String::new(), lms_signature } }\n```"]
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
    getters!(
        str dossier_blake3: &str;
        str spec_id: &str;
        str contract_id: &str;
        str abi_id: &str;
        str approved_by: &str;
        str approved_at_utc: &str;
        str signature_kind: &str;
        ref lms_signature: VerifiedLmsSignature;
    );
}
pub fn verify_lms_signed_dossier_approval(
    approval: &UntrustedLmsDossierApproval,
    pubkey: &LmsPublicKey,
    exp_d: [u8; 32],
    exp_s: [u8; 32],
    exp_c: [u8; 32],
    exp_a: [u8; 32],
) -> Result<VerifiedLmsDossierApproval, LoaderImageError> {
    let UntrustedLmsDossierApproval {
        ref schema,
        ref dossier_blake3,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref approved_by,
        ref approved_at_utc,
        ref signature_kind,
        ref lms_signature_hex,
    } = *approval;
    let (inv, lmse) = (
        |m: String| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, m),
        |e: crate::pqc_lms::LmsError| LoaderImageError::new(e.code, e.message),
    );
    ensure_err!(
        schema == LMS_DOSSIER_APPROVAL_SCHEMA
            && signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND
            && !approved_by.trim().is_empty()
            && !approved_at_utc.trim().is_empty(),
        inv(format!(
            "invalid approval schema `{schema}`/signature_kind/metadata"
        ))
    );
    let pin = |raw: &str, f: &str, exp: [u8; 32]| -> Result<[u8; 32], LoaderImageError> {
        let p = decode_hex_32(raw, f).map_err(|e| inv(e.message))?;
        (p == exp)
            .then_some(p)
            .ok_or_else(|| inv(format!("approval {f} `{raw}` != `{}`", encode_hex(&exp))))
    };
    let (pd, ps, pc, pa) = (
        pin(dossier_blake3, "dossier_blake3", exp_d)?,
        pin(spec_id, "spec_id", exp_s)?,
        pin(contract_id, "contract_id", exp_c)?,
        pin(abi_id, "abi_id", exp_a)?,
    );
    let lms_signature = verify_lms_signature(
        pubkey,
        &LmsSignature::from_hex(lms_signature_hex).map_err(lmse)?,
        &canonical_approval_signing_message(&pd, &ps, &pc, &pa, approved_by, approved_at_utc)
            .map_err(lmse)?,
    )
    .map_err(lmse)?;
    Ok(VerifiedLmsDossierApproval {
        dossier_blake3: encode_hex(&pd),
        spec_id: encode_hex(&ps),
        contract_id: encode_hex(&pc),
        abi_id: encode_hex(&pa),
        approved_by: approved_by.clone(),
        approved_at_utc: approved_at_utc.clone(),
        signature_kind: signature_kind.clone(),
        lms_signature,
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;
#[derive(Clone, Debug, PartialEq, Eq)]
#[doc = "```compile_fail,E0451\nuse std::marker::PhantomData; use noble_pcc::loader_image::{LoaderImage, StaticPvh}; fn forge() -> LoaderImage<StaticPvh> { LoaderImage { bytes: Vec::new(), image_blake3: [0u8; 32], image_generation: 0, pt_loads: Vec::new(), _mode: PhantomData } }\n```"]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::loader_image::RxRange; fn forge() -> RxRange { RxRange { image_blake3: [0u8; 32], image_generation: 0, vaddr: 0, file_offset: 0, len: 0, range_blake3: [0u8; 32] } }\n```"]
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
    getters!(
        copy image_blake3: [u8; 32];
        copy image_generation: u64;
        copy vaddr: u64;
        copy file_offset: u64;
        copy len: u64;
        copy range_blake3: [u8; 32];
    );
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
fn map_elf_err(err: ElfCoreError) -> LoaderImageError {
    use ElfCoreError as E;
    LoaderImageError::new(
        match err {
            E::StaticPvhRequiresEtExec => E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
            E::ForbiddenDynamicPhdr | E::ForbiddenRelocOrDynamicShdr => {
                E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH
            }
            E::PhdrTableOutOfBounds => E_LOADER_PHDR_PARSE,
            E::TruncatedHeader
            | E::BadMagic
            | E::BadClass
            | E::BadEndian
            | E::BadVersion
            | E::BadMachine
            | E::BadEhsize
            | E::BadPhentsize
            | E::ExtendedPhnum
            | E::BadElfType
            | E::ShdrTableOutOfBounds => E_LOADER_ELF_HEADER,
            E::ExecutableGnuStack
            | E::SegmentPageCongruenceViolation
            | E::SegmentFileszExceedsMemsz
            | E::SegmentFileOutOfBounds
            | E::SegmentVaddrOverflow
            | E::SegmentPaddrOverflow
            | E::SegmentWxViolation
            | E::SegmentUnsortedOrPageOverlap
            | E::PvhPaddrVaddrMismatch
            | E::PvhPhysicalOverlap
            | E::VaddrRangeOverflow
            | E::VaddrNotContained
            | E::SegmentFlagsMismatch => E_LOADER_PT_LOAD_GEOMETRY,
        },
        format!("Verus ELF64 validation failed: {err:?}"),
    )
}
fn parse_phdrs(bytes: &[u8], forbid_dynamic: bool) -> Result<Vec<PtLoadEntry>, LoaderImageError> {
    let (hdr, pe) = (
        parse_elf64_header(bytes).map_err(|e| {
            LoaderImageError::new(E_LOADER_ELF_HEADER, format!("invalid ELF64 header: {e:?}"))
        })?,
        |m: &str| LoaderImageError::new(E_LOADER_PHDR_PARSE, m),
    );
    if forbid_dynamic {
        validate_static_pvh_phdr_and_shdr(bytes, &hdr).map_err(map_elf_err)?;
    }
    let mut pt_loads = Vec::with_capacity(usize::from(hdr.e_phnum));
    for i in 0..usize::from(hdr.e_phnum) {
        let off = (hdr.e_phoff as usize)
            .checked_add(i.saturating_mul(usize::from(ELF64_PHENTSIZE)))
            .ok_or_else(|| pe("PHDR ovf"))?;
        let (pt, pf) = (
            read_u32_le(bytes, off).ok_or_else(|| pe("p_type"))?,
            read_u32_le(bytes, off + 4).ok_or_else(|| pe("p_flags"))?,
        );
        ensure_err!(
            forbid_dynamic || pt != PT_GNU_STACK || (pf & PF_X) == 0,
            LoaderImageError::new(E_LOADER_PT_LOAD_GEOMETRY, "exec PT_GNU_STACK forbidden")
        );
        if pt == PT_LOAD {
            let r64 = |d| read_u64_le(bytes, off + d).ok_or_else(|| pe("phdr"));
            pt_loads.push(PtLoadEntry {
                p_flags: pf,
                p_offset: r64(8)?,
                p_vaddr: r64(16)?,
                p_paddr: r64(24)?,
                p_filesz: r64(32)?,
                p_memsz: r64(40)?,
            });
        }
    }
    if !forbid_dynamic {
        validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads).map_err(map_elf_err)?;
    }
    validate_pt_load_geometry(&pt_loads, bytes.len() as u64).map_err(|e| {
        LoaderImageError::new(
            E_LOADER_PT_LOAD_GEOMETRY,
            format!("PT_LOAD geometry failed: {e:?}"),
        )
    })?;
    Ok(pt_loads)
}
impl LoaderImage<StaticPvh> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_PVH_PHYSICAL_PLACEMENT,
                format!("PVH placement failed: {e:?}"),
            )
        })?;
        Ok(Self::finish(bytes, generation, pt))
    }
}
impl LoaderImage<DynamicCarrier> {
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt = parse_phdrs(&bytes, false)?;
        Ok(Self::finish(bytes, generation, pt))
    }
}
impl<Mode> LoaderImage<Mode> {
    fn finish(bytes: Vec<u8>, image_generation: u64, pt_loads: Vec<PtLoadEntry>) -> Self {
        Self {
            image_blake3: *blake3::hash(&bytes).as_bytes(),
            bytes,
            image_generation,
            pt_loads,
            _mode: PhantomData,
        }
    }
    getters!(slice bytes: u8; copy image_blake3: [u8; 32]; copy image_generation: u64; slice pt_loads: PtLoadEntry;);
    fn checked_file_slice(&self, off: u64, len: u64) -> Result<&[u8], LoaderImageError> {
        let nf = |m: &str| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, m);
        let (s, l) = (
            usize::try_from(off).map_err(|_| nf("off ovf"))?,
            usize::try_from(len).map_err(|_| nf("len ovf"))?,
        );
        self.bytes
            .get(s..s.checked_add(l).ok_or_else(|| nf("end ovf"))?)
            .ok_or_else(|| {
                LoaderImageError::new(
                    E_LOADER_NON_FILE_BACKED_RX,
                    format!("RX slice [0x{s:x}..+0x{l:x}) OOB"),
                )
            })
    }
    pub fn rx_slice(&self, range: &RxRange) -> Result<&[u8], LoaderImageError> {
        ensure_err!(
            range.image_blake3() == self.image_blake3
                && range.image_generation() == self.image_generation,
            LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "RxRange belongs to different LoaderImage"
            )
        );
        self.checked_file_slice(range.file_offset(), range.len())
    }
    pub fn rx_range(&self, vaddr: u64, len: u64) -> Result<RxRange, LoaderImageError> {
        ensure_err!(
            len != 0,
            LoaderImageError::new(E_LOADER_EMPTY_RANGE, "RX range length must be non-zero")
        );
        let seg =
            &self.pt_loads[find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W)
                .map_err(|e| {
                    LoaderImageError::new(
                        if matches!(e, ElfCoreError::SegmentFlagsMismatch) {
                            E_LOADER_RANGE_FLAGS_MISMATCH
                        } else {
                            E_LOADER_RANGE_NOT_CONTAINED
                        },
                        format!("[0x{vaddr:x}..+0x{len:x}): {e:?}"),
                    )
                })?];
        let delta = vaddr.saturating_sub(seg.p_vaddr);
        ensure_err!(
            delta.checked_add(len).is_some_and(|e| e <= seg.p_filesz),
            LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX range extends into BSS")
        );
        let file_offset = seg
            .p_offset
            .checked_add(delta)
            .ok_or_else(|| LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "file_offset ovf"))?;
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr,
            file_offset,
            len,
            range_blake3: *blake3::hash(self.checked_file_slice(file_offset, len)?).as_bytes(),
        })
    }
}
