use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec::Vec};

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, blake3_hash_domain_nul_payload};
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le,
    validate_dynamic_carrier_header_and_pt_loads, validate_isa_code_slice,
    validate_isa_entry_point, validate_pt_load_geometry, validate_pvh_physical_placement,
    validate_static_pvh_phdr_and_shdr, PtLoadEntry, ELF64_PHENTSIZE, ELF_MAGIC, ET_DYN, ET_EXEC,
    PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, parse_nld1_header_envelope,
    verify_nfat_slice_table_and_zero_gaps, NfatSliceEntry, MAX_NLD1_WIRE_BYTES, NFAT_HEADER_BYTES,
    NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_header_geometry,
    validate_npkg_v3_proof_bijection, validate_npkg_v3_proof_table_zero_gaps,
    validate_npkg_v3_section_layout, NpkgV3CoreError, NpkgV3ProofEntryGeom,
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_PROOF_ENTRY_BYTES,
    NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;

use crate::auth::V3SigningInputs;
use crate::types::{
    deny, AdmitError, AdmitErrorKind, MinimalElfKind, MinimalFatLayout, MinimalIsaProfile,
};

const NPKG_MAGIC_V1: [u8; 8] = [0x4e, 0x50, 0x4b, 0x47, 1, 0, 0, 0];
const NPKG_MAGIC_V2: [u8; 8] = [0x4e, 0x50, 0x4b, 0x47, 2, 0, 0, 0];
const NPKG_HEADER_SIZE: usize = 512;
const NPKG_V3_HEADER_USIZE: usize = NPKG_V3_HEADER_SIZE as usize;
const NPKG_HEADER_HASH_COVERED: usize = 480;
const NPKG_PAGE_SIZE: u64 = 4096;
const NPKG_SYMTAB_ENTRY_SIZE: usize = 128;
const NPKG_SYM_NAME_MAX: usize = 64;
const NPKG_SYM_ISA_MAX: usize = 48;
const NPKG_MAX_SYMBOLS: u32 = 4096;
const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
const NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;
const NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
const NPKG_FLAG_HAS_WITNESS: u32 = 1 << 1;
const NPKG_FLAG_HAS_APPROVAL: u32 = 1 << 2;
const NPKG_FLAG_ELF_EXEC: u32 = 1 << 3;
const NPKG_FLAG_ELF_DYN: u32 = 1 << 4;
const NPKG_FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
const NPKG_V3_KNOWN_FLAGS_MASK: u32 = 0x7f;
const NPKG_V3_EXT_HEADER_DOMAIN: &[u8] = b"noble-npkg-v3-ext-hdr/v1";
const AARCH64_NOP_LE: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
const RISCV64_NOP_LE: [u8; 4] = [0x13, 0x00, 0x00, 0x00];

#[derive(Clone, Debug)]
pub struct ParsedProofEntry<'a> {
    pub symbol_name: String, pub isa_profile: MinimalIsaProfile, pub spec_id: [u8; 32],
    pub artifact_blake3: [u8; 32], pub nld1_blake3: [u8; 32], pub target_root: String, pub nld1_slice: &'a [u8],
}

#[derive(Clone, Debug)]
pub struct VerifiedV3Structure<'a> { pub signing_inputs: V3SigningInputs, pub proof_entries: Vec<ParsedProofEntry<'a>> }

fn read_arr<const N: usize>(buf: &[u8], off: usize) -> Result<[u8; N], AdmitError> {
    let end = off.checked_add(N).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "offset overflow"))?;
    let s = buf.get(off..end).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "truncated header"))?;
    let mut out = [0u8; N];
    out.copy_from_slice(s);
    Ok(out)
}
fn hdr_u32(buf: &[u8], off: usize) -> Result<u32, AdmitError> { read_u32_le(buf, off).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "truncated u32")) }
fn hdr_u64(buf: &[u8], off: usize) -> Result<u64, AdmitError> { read_u64_le(buf, off).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "truncated u64")) }

fn checked_slice<'a>(buf: &'a [u8], off: u64, len: u64, name: &str) -> Result<&'a [u8], AdmitError> {
    if len == 0 {
        return if off == 0 { Ok(&[]) } else { deny(AdmitErrorKind::StructuralInvalid, format!("empty `{name}` nonzero off")) };
    }
    let s = usize::try_from(off).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "off overflow"))?;
    let l = usize::try_from(len).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "len overflow"))?;
    let e = s.checked_add(l).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "span overflow"))?;
    buf.get(s..e).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("{name} OOB")))
}

fn decode_nul_padded(slice: &[u8], field: &str) -> Result<String, AdmitError> {
    let nul = slice.iter().position(|&b| b == 0)
        .ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("{field} missing NUL")))?;
    if nul == 0 || slice[nul..].iter().any(|&b| b != 0) {
        return deny(AdmitErrorKind::StructuralInvalid, format!("{field} empty/dirty NUL"));
    }
    core::str::from_utf8(&slice[..nul]).map(ToOwned::to_owned)
        .map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("{field} bad UTF-8")))
}

fn map_v3_core_err(err: NpkgV3CoreError, ctx: &str) -> AdmitError {
    let kind = match err {
        NpkgV3CoreError::UnverifiedDepthForbidden => AdmitErrorKind::UnverifiedForbidden,
        NpkgV3CoreError::MissingProofTableFlag | NpkgV3CoreError::MissingEmbeddedNld1
        | NpkgV3CoreError::ProofCountMismatch | NpkgV3CoreError::EmptyNld1Blob => AdmitErrorKind::MissingEmbeddedNld1,
        NpkgV3CoreError::ProofPaddingTamper => AdmitErrorKind::ProofTampered,
        NpkgV3CoreError::BadVersion | NpkgV3CoreError::BadProofEntrySize | NpkgV3CoreError::ProofTableUnaligned
        | NpkgV3CoreError::ProofTableOverflow | NpkgV3CoreError::ProofTableExceedsFile
        | NpkgV3CoreError::ProofTableOverlap | NpkgV3CoreError::SectionGeometryInvalid
        | NpkgV3CoreError::TruncatedProofTableHeader | NpkgV3CoreError::BadProofTableMagic
        | NpkgV3CoreError::NonZeroProofTableReserved | NpkgV3CoreError::ProofDirectoryExceedsSection
        | NpkgV3CoreError::ProofEntryCountExceedsMax | NpkgV3CoreError::Nld1BlobUnaligned
        | NpkgV3CoreError::Nld1BlobOverflow | NpkgV3CoreError::Nld1BlobExceedsSection
        | NpkgV3CoreError::Nld1BlobOverlapOrUnsorted | NpkgV3CoreError::ProofStackBoundMismatch
        | NpkgV3CoreError::ProofIsaWireIdMismatch | NpkgV3CoreError::Riscv64SliceInvalid
        | NpkgV3CoreError::Riscv64CodeMisaligned
        | NpkgV3CoreError::SecondaryContainerForbidden
        | NpkgV3CoreError::TruncatedDepTableHeader
        | NpkgV3CoreError::BadDepTableMagic
        | NpkgV3CoreError::NonZeroDepTableReserved
        | NpkgV3CoreError::DepCountExceedsMax
        | NpkgV3CoreError::DepTableLenMismatch => AdmitErrorKind::StructuralInvalid,
    };
    AdmitError::new(kind, format!("{ctx}: {err:?}"))
}

fn verify_zero_gaps(buf: &[u8], regions: &mut [(usize, usize)]) -> Result<(), AdmitError> {
    regions.sort_by_key(|&(s, e)| (s, e));
    let mut cur = 0usize;
    for &(s, e) in regions.iter() {
        if s < cur { return deny(AdmitErrorKind::StructuralInvalid, "overlapping sections"); }
        if buf[cur..s].iter().any(|&b| b != 0) { return deny(AdmitErrorKind::ProofTampered, "non-zero gap"); }
        cur = e;
    }
    if buf[cur..].iter().any(|&b| b != 0) { return deny(AdmitErrorKind::ProofTampered, "non-zero tail"); }
    Ok(())
}

fn verify_rx_gap_padding(gap: &[u8], gap_off: usize, isa: MinimalIsaProfile) -> Result<(), AdmitError> {
    if gap.is_empty() { return Ok(()); }
    match isa {
        MinimalIsaProfile::X86_64Baseline | MinimalIsaProfile::X86_64Avx2 | MinimalIsaProfile::X86_64Avx512Vl => {
            if gap.iter().any(|&b| b != 0x00 && b != 0x90 && b != 0xcc) {
                return deny(AdmitErrorKind::RxGapUnverified, "unverified byte in x86_64 RX gap");
            }
        }
        MinimalIsaProfile::Aarch64Neon | MinimalIsaProfile::Riscv64 => {
            if gap.iter().all(|&b| b == 0) { return Ok(()); }
            if gap_off % 4 != 0 || gap.len() % 4 != 0 {
                return deny(AdmitErrorKind::RxGapUnverified, "unaligned non-zero 4B-ISA RX gap");
            }
            let nop = if matches!(isa, MinimalIsaProfile::Aarch64Neon) { AARCH64_NOP_LE } else { RISCV64_NOP_LE };
            if gap.chunks_exact(4).any(|w| w != [0, 0, 0, 0] && w != nop) {
                return deny(AdmitErrorKind::RxGapUnverified, "unverified word in RX gap");
            }
        }
        MinimalIsaProfile::Wasm32 => {
            if gap.iter().any(|&b| b != 0) { return deny(AdmitErrorKind::RxGapUnverified, "non-zero wasm32 gap"); }
        }
    }
    Ok(())
}

fn verify_elf64_payload(elf: &[u8], elf_kind: MinimalElfKind, isa: MinimalIsaProfile) -> Result<Vec<u8>, AdmitError> {
    let target = isa.target_isa().ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "wasm32 ELF64"))?;
    let hdr = parse_elf64_header_for_isa(elf, target)
        .map_err(|e| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("ELF64 hdr: {e:?}")))?;
    let want_ty = match elf_kind { MinimalElfKind::Exec => ET_EXEC, MinimalElfKind::Dyn => ET_DYN };
    if hdr.e_type != want_ty { return deny(AdmitErrorKind::StructuralInvalid, "ELF64 e_type mismatch"); }
    validate_isa_entry_point(target, hdr.e_entry)
        .map_err(|e| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("e_entry: {e:?}")))?;
    if matches!(elf_kind, MinimalElfKind::Exec) {
        validate_static_pvh_phdr_and_shdr(elf, &hdr)
            .map_err(|e| AdmitError::new(AdmitErrorKind::ElfWxViolation, format!("ET_EXEC phdr/shdr: {e:?}")))?;
    }
    if hdr.e_phnum == 0 { return deny(AdmitErrorKind::ElfWxViolation, "ELF64 e_phnum == 0"); }
    let phoff = usize::try_from(hdr.e_phoff).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "phoff"))?;
    let phent = usize::from(ELF64_PHENTSIZE);
    let (mut loads, mut entry_in_pf_x) = (Vec::<PtLoadEntry>::new(), false);
    for idx in 0..usize::from(hdr.e_phnum) {
        let base = idx.checked_mul(phent).and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "phdr off"))?;
        let (p_type, p_flags) = (hdr_u32(elf, base)?, hdr_u32(elf, base + 4)?);
        if p_type == PT_INTERP || p_type == PT_TLS || (p_type == PT_DYNAMIC && matches!(elf_kind, MinimalElfKind::Exec)) { return deny(AdmitErrorKind::ElfWxViolation, "forbidden PT_INTERP/PT_TLS/ET_EXEC PT_DYNAMIC"); }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 { return deny(AdmitErrorKind::ElfWxViolation, "exec stack"); }
        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) { return deny(AdmitErrorKind::ElfWxViolation, "W+X PT_LOAD"); }
            let (p_offset, p_vaddr, p_paddr, p_filesz, p_memsz) = (
                hdr_u64(elf, base + 8)?, hdr_u64(elf, base + 16)?, hdr_u64(elf, base + 24)?,
                hdr_u64(elf, base + 32)?, hdr_u64(elf, base + 40)?,
            );
            if hdr.e_entry != 0 && (p_flags & PF_X) != 0 {
                let end = p_vaddr.checked_add(p_filesz).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "vaddr ovf"))?;
                if hdr.e_entry >= p_vaddr && hdr.e_entry < end { entry_in_pf_x = true; }
            }
            loads.push(PtLoadEntry { p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz });
        }
    }
    if loads.is_empty() { return deny(AdmitErrorKind::ElfWxViolation, "ELF64 missing PT_LOAD"); }
    loads.sort_by_key(|s| s.p_vaddr);
    let elf_len = u64::try_from(elf.len()).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "elf len"))?;
    validate_pt_load_geometry(&loads, elf_len)
        .map_err(|e| AdmitError::new(AdmitErrorKind::ElfWxViolation, format!("PT_LOAD geom: {e:?}")))?;
    match elf_kind {
        MinimalElfKind::Exec => validate_pvh_physical_placement(&loads)
            .map_err(|e| AdmitError::new(AdmitErrorKind::ElfWxViolation, format!("PVH phys: {e:?}")))?,
        MinimalElfKind::Dyn => validate_dynamic_carrier_header_and_pt_loads(&hdr, &loads)
            .map_err(|e| AdmitError::new(AdmitErrorKind::ElfWxViolation, format!("ET_DYN geom: {e:?}")))?,
    }
    if hdr.e_entry != 0 && !entry_in_pf_x { return deny(AdmitErrorKind::ElfWxViolation, "e_entry outside PF_X"); }
    let mut pf_x = Vec::new();
    for seg in &loads {
        if (seg.p_flags & PF_X) != 0 {
            if seg.p_filesz != seg.p_memsz { return deny(AdmitErrorKind::ElfWxViolation, "non-file-backed PF_X"); }
            pf_x.extend_from_slice(checked_slice(elf, seg.p_offset, seg.p_filesz, "elf_pf_x")?);
        }
    }
    if pf_x.is_empty() { return deny(AdmitErrorKind::ElfWxViolation, "ELF64 missing PF_X"); }
    Ok(pf_x)
}

fn verify_nfat_payload(
    payload: &[u8], elf_kind: MinimalElfKind, exec_text: &[u8], syms: &[(String, u32, u32, MinimalIsaProfile)],
) -> Result<(), AdmitError> {
    let hdr = parse_nfat_header(payload)
        .map_err(|e| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("NFAT hdr: {e:?}")))?;
    let cnt = usize::try_from(hdr.slice_count).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "NFAT cnt"))?;
    let plen = u64::try_from(payload.len()).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "NFAT len"))?;
    let (mut entries, mut metas) = (Vec::<NfatSliceEntry>::with_capacity(cnt), Vec::with_capacity(cnt));
    for idx in 0..cnt {
        let e = parse_nfat_slice_record(payload, idx, hdr.slice_count)
            .map_err(|e| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("NFAT rec: {e:?}")))?;
        let isa = MinimalIsaProfile::from_wire_id(e.isa_wire_id)
            .ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "unknown NFAT ISA"))?;
        entries.push(e);
        metas.push((isa, read_arr::<32>(payload, NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES + 32)?));
    }
    let _ = verify_nfat_slice_table_and_zero_gaps(payload, hdr.dir_end, &entries, NFAT_SLICE_ALIGN_8, plen)
        .map_err(|e| AdmitError::new(AdmitErrorKind::StructuralInvalid, format!("NFAT table: {e:?}")))?;
    let mut covered = BTreeSet::new();
    for (e, (isa, b3)) in entries.into_iter().zip(metas.into_iter()) {
        let s = checked_slice(payload, e.offset, e.len, "nfat_slice")?;
        if !ct_root_eq(&blake3_hash_256(s), &b3) { return deny(AdmitErrorKind::ProofTampered, "NFAT slice hash"); }
        if isa.target_isa().is_some() {
            let pfx = verify_elf64_payload(s, elf_kind, isa)?;
            let mut span: Option<(usize, usize)> = None;
            for &(_, off, sz, p) in syms {
                if p == isa {
                    let (lo, hi) = (off as usize, (off + sz) as usize);
                    span = Some(match span { None => (lo, hi), Some((a, b)) => (a.min(lo), b.max(hi)) });
                }
            }
            let (lo, hi) = span.ok_or_else(|| AdmitError::new(AdmitErrorKind::ArtifactBindingMismatch, "orphan NFAT ELF slice"))?;
            let end = lo.checked_add(pfx.len()).ok_or_else(|| AdmitError::new(AdmitErrorKind::ArtifactBindingMismatch, "NFAT PF_X ovf"))?;
            if end < hi || end > exec_text.len() || pfx.as_slice() != &exec_text[lo..end]
                || syms.iter().any(|&(_, o, sz, p)| p != isa && (o as usize) < end && ((o + sz) as usize) > lo)
            {
                return deny(AdmitErrorKind::ArtifactBindingMismatch, "NFAT ELF PF_X != exec_text");
            }
            covered.insert(isa);
        }
    }
    if syms.iter().any(|&(_, _, _, p)| p.target_isa().is_some() && !covered.contains(&p)) {
        return deny(AdmitErrorKind::ArtifactBindingMismatch, "missing NFAT ELF slice for symbol ISA");
    }
    Ok(())
}

pub fn verify_npkg_v3_structure<'a>(bytes: &'a [u8]) -> Result<VerifiedV3Structure<'a>, AdmitError> {
    if bytes.len() >= 12 {
        let (m, v) = (&bytes[0..8], read_u32_le(bytes, 8).unwrap_or(0));
        if (m == NPKG_MAGIC_V1 && v == 1) || (m == NPKG_MAGIC_V2 && v == 2) {
            return deny(AdmitErrorKind::LegacyUnreplayedRetired, "legacy .npkg v1/v2 retired");
        }
    }
    if bytes.len() < NPKG_V3_HEADER_USIZE { return deny(AdmitErrorKind::StructuralInvalid, "truncated v3 header"); }
    let file_len = u64::try_from(bytes.len()).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "len ovf"))?;
    if file_len > NPKG_MAX_FILE_BYTES { return deny(AdmitErrorKind::StructuralInvalid, "file too large"); }
    let (magic, version, flags) = (read_arr::<8>(bytes, 0)?, hdr_u32(bytes, 8)?, hdr_u32(bytes, 12)?);
    if magic != NPKG_MAGIC_V3 || version != NPKG_VERSION_V3 { return deny(AdmitErrorKind::StructuralInvalid, "bad v3 magic/ver"); }
    if (flags & !NPKG_V3_KNOWN_FLAGS_MASK) != 0 { return deny(AdmitErrorKind::StructuralInvalid, "unknown flags"); }

    let (spec_id, contract_id, abi_id, artifact_blake3) =
        (read_arr::<32>(bytes, 16)?, read_arr::<32>(bytes, 48)?, read_arr::<32>(bytes, 80)?, read_arr::<32>(bytes, 112)?);
    let (symtab_off, symtab_count, symtab_entry_size) = (hdr_u64(bytes, 144)?, hdr_u32(bytes, 152)?, hdr_u32(bytes, 156)?);
    let (metadata_off, metadata_len, payload_off, payload_len) =
        (hdr_u64(bytes, 160)?, hdr_u64(bytes, 168)?, hdr_u64(bytes, 176)?, hdr_u64(bytes, 184)?);
    let (exec_text_off, exec_text_len, witness_off, witness_len) =
        (hdr_u64(bytes, 192)?, hdr_u64(bytes, 200)?, hdr_u64(bytes, 208)?, hdr_u64(bytes, 216)?);
    let (approval_off, approval_len, total_file_len, reserved_zero) =
        (hdr_u64(bytes, 224)?, hdr_u64(bytes, 232)?, hdr_u64(bytes, 240)?, hdr_u64(bytes, 248)?);
    let (symtab_blake3, metadata_blake3, payload_blake3, exec_text_blake3) =
        (read_arr::<32>(bytes, 256)?, read_arr::<32>(bytes, 288)?, read_arr::<32>(bytes, 320)?, read_arr::<32>(bytes, 352)?);
    let (witness_blake3, approval_blake3, ext_hdr_claimed, header_blake3) =
        (read_arr::<32>(bytes, 384)?, read_arr::<32>(bytes, 416)?, read_arr::<32>(bytes, 448)?, read_arr::<32>(bytes, 480)?);
    let ext_hdr_64 = read_arr::<64>(bytes, NPKG_HEADER_SIZE)?;
    let (proof_table_off, proof_table_len, proof_table_count, proof_table_entry_size) =
        (hdr_u64(bytes, 512)?, hdr_u64(bytes, 520)?, hdr_u32(bytes, 528)?, hdr_u32(bytes, 532)?);
    let (verification_depth, v3_reserved, proof_table_blake3) =
        (hdr_u32(bytes, 536)?, hdr_u32(bytes, 540)?, read_arr::<32>(bytes, 544)?);

    if reserved_zero != 0 || v3_reserved != 0 || total_file_len != file_len {
        return deny(AdmitErrorKind::StructuralInvalid, "reserved nonzero or total_file_len mismatch");
    }
    if !ct_root_eq(&blake3_hash_domain_nul_payload(NPKG_V3_EXT_HEADER_DOMAIN, &ext_hdr_64), &ext_hdr_claimed)
        || !ct_root_eq(&blake3_hash_256(&bytes[..NPKG_HEADER_HASH_COVERED]), &header_blake3)
    {
        return deny(AdmitErrorKind::ProofTampered, "v3 header/ext-header BLAKE3 mismatch");
    }
    let elf_kind = match ((flags & NPKG_FLAG_ELF_EXEC) != 0, (flags & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => MinimalElfKind::Exec,
        (false, true) => MinimalElfKind::Dyn,
        (false, false) | (true, true) => return deny(AdmitErrorKind::StructuralInvalid, "bad ELF_EXEC/ELF_DYN flags"),
    };
    if ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
        || (flags & NPKG_FLAG_HAS_PROOF_TABLE) == 0
    {
        return deny(AdmitErrorKind::MissingEmbeddedNld1, "section flag mismatch or missing proof table");
    }
    if usize::try_from(symtab_entry_size).ok() != Some(NPKG_SYMTAB_ENTRY_SIZE)
        || symtab_count == 0 || symtab_count > NPKG_MAX_SYMBOLS
        || metadata_len == 0 || metadata_len > NPKG_MAX_METADATA_BYTES
        || payload_len == 0 || payload_off % NPKG_PAGE_SIZE != 0
        || exec_text_len == 0 || exec_text_off % NPKG_PAGE_SIZE != 0
    {
        return deny(AdmitErrorKind::StructuralInvalid, "invalid symtab/metadata/page alignment");
    }
    validate_npkg_v3_section_layout(
        version, flags, verification_depth, file_len, symtab_count, payload_off, payload_len,
        exec_text_off, exec_text_len, proof_table_off, proof_table_len, proof_table_count, proof_table_entry_size,
    ).map_err(|e| map_v3_core_err(e, "validate_npkg_v3_section_layout"))?;

    let symtab_len = u64::from(symtab_count).checked_mul(u64::from(symtab_entry_size))
        .ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "symtab len ovf"))?;
    let (symtab, metadata, exec_text, payload, witness, approval, proof_table) = (
        checked_slice(bytes, symtab_off, symtab_len, "symtab")?,
        checked_slice(bytes, metadata_off, metadata_len, "metadata")?,
        checked_slice(bytes, exec_text_off, exec_text_len, "exec_text")?,
        checked_slice(bytes, payload_off, payload_len, "payload")?,
        checked_slice(bytes, witness_off, witness_len, "witness")?,
        checked_slice(bytes, approval_off, approval_len, "approval")?,
        checked_slice(bytes, proof_table_off, proof_table_len, "proof_table")?,
    );
    let mut regions = Vec::with_capacity(8);
    regions.push((0usize, NPKG_V3_HEADER_USIZE));
    for (off, len) in [
        (symtab_off, symtab_len), (metadata_off, metadata_len), (exec_text_off, exec_text_len),
        (payload_off, payload_len), (witness_off, witness_len), (approval_off, approval_len),
        (proof_table_off, proof_table_len),
    ] {
        if len > 0 {
            let s = usize::try_from(off).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "off"))?;
            let l = usize::try_from(len).map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "len"))?;
            regions.push((s, s.checked_add(l).ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "end"))?));
        }
    }
    verify_zero_gaps(bytes, &mut regions)?;
    if !ct_root_eq(&blake3_hash_256(symtab), &symtab_blake3)
        || !ct_root_eq(&blake3_hash_256(metadata), &metadata_blake3)
        || !ct_root_eq(&blake3_hash_256(exec_text), &exec_text_blake3)
        || !ct_root_eq(&blake3_hash_256(payload), &payload_blake3)
        || !ct_root_eq(&artifact_blake3, &payload_blake3)
        || !ct_root_eq(&blake3_hash_256(witness), &witness_blake3)
        || !ct_root_eq(&blake3_hash_256(approval), &approval_blake3)
        || !ct_root_eq(&blake3_hash_256(proof_table), &proof_table_blake3)
    {
        return deny(AdmitErrorKind::ProofTampered, "section BLAKE3 mismatch");
    }

    let layout = if (flags & NPKG_FLAG_FAT_MULTI_ISA) != 0 { MinimalFatLayout::FatMultiIsa } else { MinimalFatLayout::SingleIsa };
    let sym_count = symtab_count as usize;
    let (mut syms, mut stack_bounds, mut isa_ids) = (Vec::with_capacity(sym_count), Vec::with_capacity(sym_count), Vec::with_capacity(sym_count));
    let (mut seen_single, mut seen_fat) = (BTreeSet::<String>::new(), BTreeSet::<(String, String)>::new());
    for idx in 0..sym_count {
        let e = &symtab[idx * NPKG_SYMTAB_ENTRY_SIZE..(idx + 1) * NPKG_SYMTAB_ENTRY_SIZE];
        let name = decode_nul_padded(&e[0..NPKG_SYM_NAME_MAX], "sym.name")?;
        let (off, sz, sb, sym_res) = (hdr_u32(e, 64)?, hdr_u32(e, 68)?, hdr_u32(e, 72)?, hdr_u32(e, 76)?);
        if sym_res != 0 || sz == 0 { return deny(AdmitErrorKind::StructuralInvalid, "bad sym entry"); }
        validate_npkg_header_geometry(file_len, NPKG_V3_HEADER_SIZE, exec_text_off, exec_text_len, u64::from(off), u64::from(sz))
            .map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "sym exceeds exec_text"))?;
        let isa_raw = decode_nul_padded(&e[80..80 + NPKG_SYM_ISA_MAX], "sym.isa")?;
        let prof = MinimalIsaProfile::parse_symbol_isa(&isa_raw)
            .ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "unsupported ISA"))?;
        if let Some(t) = prof.target_isa() {
            validate_isa_code_slice(t, u64::from(off), u64::from(sz), exec_text_len)
                .map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "ISA code align"))?;
        }
        match layout {
            MinimalFatLayout::FatMultiIsa => {
                if MinimalIsaProfile::parse_strict(&isa_raw).is_none() || !seen_fat.insert((name.clone(), isa_raw)) {
                    return deny(AdmitErrorKind::StructuralInvalid, "non-canonical or duplicate fat sym");
                }
            }
            MinimalFatLayout::SingleIsa => {
                if let Some(&(_, _, _, p0)) = syms.first() {
                    if prof != p0 { return deny(AdmitErrorKind::StructuralInvalid, "non-homogeneous ISA"); }
                }
                if !seen_single.insert(name.clone()) { return deny(AdmitErrorKind::StructuralInvalid, "duplicate sym"); }
            }
        }
        stack_bounds.push(sb);
        isa_ids.push(prof.wire_id());
        syms.push((name, off, sz, prof));
    }

    let mut intervals: Vec<(usize, usize, MinimalIsaProfile)> = syms.iter().map(|&(_, o, sz, p)| (o as usize, (o + sz) as usize, p)).collect();
    intervals.sort_by_key(|&(s, e, _)| (s, e));
    let (mut rx_cur, mut prev_p) = (0usize, None::<MinimalIsaProfile>);
    for &(s, e, p) in &intervals {
        if s < rx_cur || e > exec_text.len() { return deny(AdmitErrorKind::StructuralInvalid, "overlapping RX sym"); }
        let gap_isa = match prev_p { None => p, Some(pp) if pp == p => p, Some(_) => MinimalIsaProfile::Wasm32 };
        verify_rx_gap_padding(&exec_text[rx_cur..s], rx_cur, gap_isa)?;
        rx_cur = e;
        prev_p = Some(p);
    }
    if let Some(lp) = prev_p { verify_rx_gap_padding(&exec_text[rx_cur..], rx_cur, lp)?; }

    match layout {
        MinimalFatLayout::SingleIsa => {
            let &(_, _, _, p0) = syms.first().ok_or_else(|| AdmitError::new(AdmitErrorKind::StructuralInvalid, "empty symtab"))?;
            if payload.starts_with(&ELF_MAGIC) {
                if verify_elf64_payload(payload, elf_kind, p0)?.as_slice() != exec_text { return deny(AdmitErrorKind::ArtifactBindingMismatch, "exec_text != ELF PT_LOAD PF_X"); }
            } else if payload != exec_text { return deny(AdmitErrorKind::ArtifactBindingMismatch, "flat payload != exec_text"); }
        }
        MinimalFatLayout::FatMultiIsa => verify_nfat_payload(payload, elf_kind, exec_text, &syms)?,
    }

    let pt_hdr = parse_npkg_v3_proof_table_header(proof_table, symtab_count)
        .map_err(|e| map_v3_core_err(e, "parse_npkg_v3_proof_table_header"))?;
    let (mut geoms, mut metas) = (Vec::with_capacity(sym_count), Vec::with_capacity(sym_count));
    let (hb, eb) = (NPKG_PROOF_TABLE_HEADER_BYTES as usize, NPKG_PROOF_ENTRY_BYTES as usize);
    for idx in 0..sym_count {
        let e = &proof_table[hb + idx * eb..hb + (idx + 1) * eb];
        let (e_spec, e_contract, e_abi, e_art, e_nld1) = (
            read_arr::<32>(e, 0)?, read_arr::<32>(e, 32)?, read_arr::<32>(e, 64)?,
            read_arr::<32>(e, 96)?, read_arr::<32>(e, 128)?,
        );
        let (nld1_off, nld1_len, sb, isa_id, depth, res) = (
            hdr_u64(e, 160)?, hdr_u64(e, 168)?, hdr_u32(e, 176)?, hdr_u32(e, 180)?, hdr_u32(e, 184)?, hdr_u32(e, 188)?,
        );
        if res != 0 { return deny(AdmitErrorKind::StructuralInvalid, "nonzero NPTB reserved"); }
        let target_root = decode_nul_padded(&e[192..256], "proof_entry.target_root")?;
        geoms.push(NpkgV3ProofEntryGeom { nld1_off, nld1_len, stack_bound_bytes: sb, isa_wire_id: isa_id, verification_depth: depth });
        metas.push((e_spec, e_contract, e_abi, e_art, e_nld1, target_root));
    }
    validate_npkg_v3_proof_bijection(proof_table_len, pt_hdr.dir_end, &geoms, &stack_bounds, &isa_ids)
        .map_err(|e| map_v3_core_err(e, "validate_npkg_v3_proof_bijection"))?;
    validate_npkg_v3_proof_table_zero_gaps(proof_table, pt_hdr.dir_end, &geoms)
        .map_err(|e| map_v3_core_err(e, "validate_npkg_v3_proof_table_zero_gaps"))?;

    let mut proof_entries = Vec::with_capacity(sym_count);
    for ((geom, (e_spec, e_contract, e_abi, e_art, e_nld1, target_root)), (sym_name, sym_off, sym_sz, sym_prof)) in
        geoms.into_iter().zip(metas.into_iter()).zip(syms.into_iter())
    {
        if !ct_root_eq(&e_spec, &spec_id) { return deny(AdmitErrorKind::SpecIdMismatch, "proof entry spec_id mismatch"); }
        if !ct_root_eq(&e_contract, &contract_id) || !ct_root_eq(&e_abi, &abi_id) { return deny(AdmitErrorKind::ArtifactBindingMismatch, "proof entry contract/abi mismatch"); }
        let rx_slice = &exec_text[sym_off as usize..(sym_off + sym_sz) as usize];
        if !ct_root_eq(&blake3_hash_256(rx_slice), &e_art) { return deny(AdmitErrorKind::ArtifactBindingMismatch, "proof entry artifact_blake3 mismatch"); }
        let nld1_slice = checked_slice(proof_table, geom.nld1_off, geom.nld1_len, "nld1")?;
        if !ct_root_eq(&blake3_hash_256(nld1_slice), &e_nld1) { return deny(AdmitErrorKind::ProofTampered, "embedded NLD1 BLAKE3 mismatch"); }
        parse_nld1_header_envelope(nld1_slice, MAX_NLD1_WIRE_BYTES)
            .map_err(|e| AdmitError::new(AdmitErrorKind::ProofTampered, format!("embedded NLD1 hdr: {e:?}")))?;
        proof_entries.push(ParsedProofEntry {
            symbol_name: sym_name, isa_profile: sym_prof, spec_id: e_spec,
            artifact_blake3: e_art, nld1_blake3: e_nld1, target_root, nld1_slice,
        });
    }
    Ok(VerifiedV3Structure {
        signing_inputs: V3SigningInputs {
            spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, metadata_blake3,
            symtab_blake3, witness_blake3, approval_blake3, proof_table_blake3,
            layout, elf_kind, version, verification_depth,
        },
        proof_entries,
    })
}
