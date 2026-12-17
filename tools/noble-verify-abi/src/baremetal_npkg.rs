#![forbid(unsafe_code)]
//! Zero-alloc `#![no_std]` bare-metal `.npkg` v1/v2 container verifier backed
//! directly by Verus-verified `noble-pcc-elf-core` (`npkg_header_core` + `elf64_loader`)
//! and pure `#![no_std]` BLAKE3 (`r[DSHELL-C99-01]`).
//!
//! Eliminates unverified hand-written C99 container parsing on bare-metal targets
//! (`x86_64-unknown-none`, `aarch64-unknown-none`, `riscv64gc-unknown-none-elf`,
//! `wasm32-unknown-none`) while requiring ZERO heap allocation, ZERO `std`,
//! ZERO `alloc`, ZERO POSIX, and ZERO `unsafe`.

use noble_pcc_elf_core::elf64_loader::{read_u32_le, read_u64_le};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatCoreError, NfatSliceEntry, NFAT_HEADER_BYTES, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_elf_core::npkg_header_core::{
    validate_npkg_file_sections_disjoint, validate_npkg_header_geometry, NpkgHeaderCoreError,
};

use crate::{AbiStatus, NobleNpkgVerifyOut};

pub const BAREMETAL_NPKG_MAGIC: [u8; 8] = [b'N', b'P', b'K', b'G', 1, 0, 0, 0];
pub const BAREMETAL_NPKG_MAGIC_V2: [u8; 8] = [b'N', b'P', b'K', b'G', 2, 0, 0, 0];
pub const BAREMETAL_NPKG_VERSION_V1: u32 = 1;
pub const BAREMETAL_NPKG_VERSION_V2: u32 = 2;
pub const BAREMETAL_NPKG_HEADER_SIZE: usize = 512;
pub const BAREMETAL_NPKG_HEADER_HASH_COVERED: usize = 480;
pub const BAREMETAL_NPKG_PAGE_SIZE: u64 = 4096;
pub const BAREMETAL_NPKG_SYMTAB_ENTRY_SIZE: u32 = 128;
pub const BAREMETAL_NPKG_SYM_NAME_MAX: usize = 64;
pub const BAREMETAL_NPKG_SYM_ISA_MAX: usize = 48;
pub const BAREMETAL_NPKG_MAX_SYMBOLS: u32 = 4096;
pub const BAREMETAL_NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;

pub const BAREMETAL_NFAT_MAGIC: [u8; 8] = [b'N', b'F', b'A', b'T', 1, 0, 0, 0];
pub const BAREMETAL_NFAT_HEADER_SIZE: usize = 16;
pub const BAREMETAL_NFAT_SLICE_REC_SIZE: usize = 64;
pub const BAREMETAL_NPKG_MAX_ISA_SLICES: usize = 16;

pub const BAREMETAL_NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const BAREMETAL_NPKG_FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const BAREMETAL_NPKG_FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const BAREMETAL_NPKG_FLAG_ELF_EXEC: u32 = 1 << 3;
pub const BAREMETAL_NPKG_FLAG_ELF_DYN: u32 = 1 << 4;
pub const BAREMETAL_NPKG_FLAG_FAT_MULTI_ISA: u32 = 1 << 5;
pub const BAREMETAL_NPKG_KNOWN_FLAGS_MASK: u32 = 0x3F;

#[derive(Clone, Copy)]
struct Span {
    start: u64,
    end: u64,
}

/// Constant-time 32-byte digest equality (zero `std`, zero `unsafe`).
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    let mut i = 0usize;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

fn read_arr32(buf: &[u8], off: usize) -> Option<[u8; 32]> {
    let slice = buf.get(off..off.checked_add(32)?)?;
    let mut out = [0u8; 32];
    out.copy_from_slice(slice);
    Some(out)
}

fn check_nul_padded(buf: &[u8]) -> Option<usize> {
    let mut first_nul = buf.len();
    let mut i = 0usize;
    while i < buf.len() {
        if buf[i] == 0 {
            first_nul = i;
            break;
        }
        i += 1;
    }
    if first_nul == 0 || first_nul == buf.len() {
        return None;
    }
    let mut j = first_nul;
    while j < buf.len() {
        if buf[j] != 0 {
            return None;
        }
        j += 1;
    }
    Some(first_nul)
}

fn map_header_core_err(err: NpkgHeaderCoreError) -> AbiStatus {
    match err {
        NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => {
            AbiStatus::NpkgTooShort
        }
        NpkgHeaderCoreError::EmptyPayload
        | NpkgHeaderCoreError::PayloadOverflow
        | NpkgHeaderCoreError::PayloadExceedsFile
        | NpkgHeaderCoreError::TextOverflow
        | NpkgHeaderCoreError::TextExceedsPayload
        | NpkgHeaderCoreError::EmptyExecText
        | NpkgHeaderCoreError::ExecTextOverflow
        | NpkgHeaderCoreError::ExecTextExceedsFile => AbiStatus::NpkgSectionOob,
        NpkgHeaderCoreError::PayloadOverlapsHeader
        | NpkgHeaderCoreError::ExecTextOverlapsHeader
        | NpkgHeaderCoreError::PayloadExecTextOverlap => AbiStatus::NpkgOverlap,
        NpkgHeaderCoreError::EmptySlice
        | NpkgHeaderCoreError::SliceOverflow
        | NpkgHeaderCoreError::SliceExceedsPayload
        | NpkgHeaderCoreError::EntryOverflow
        | NpkgHeaderCoreError::EntryExceedsSlice => AbiStatus::NpkgInvalidFat,
    }
}

fn checked_span(off: u64, len: u64, total: u64) -> Result<Span, AbiStatus> {
    if len == 0 {
        if off != 0 {
            return Err(AbiStatus::NpkgSectionOob);
        }
        return Ok(Span { start: 0, end: 0 });
    }
    let end = off.checked_add(len).ok_or(AbiStatus::NpkgSectionOob)?;
    if end > total {
        return Err(AbiStatus::NpkgSectionOob);
    }
    Ok(Span { start: off, end })
}

fn sort_spans(spans: &mut [Span]) {
    let mut i = 1usize;
    while i < spans.len() {
        let key = spans[i];
        let mut j = i;
        while j > 0 {
            let prev = spans[j - 1];
            let prev_gt = prev.start > key.start || (prev.start == key.start && prev.end > key.end);
            if !prev_gt {
                break;
            }
            spans[j] = prev;
            j -= 1;
        }
        spans[j] = key;
        i += 1;
    }
}

fn validate_symtab_baremetal(
    sym_bytes: &[u8],
    count: u32,
    exec_text_len: u64,
    is_fat: bool,
) -> Result<(), AbiStatus> {
    let entry_sz = BAREMETAL_NPKG_SYMTAB_ENTRY_SIZE as usize;
    let count_usize = usize::try_from(count).map_err(|_| AbiStatus::NpkgBadSymtab)?;
    let expected_bytes = count_usize
        .checked_mul(entry_sz)
        .ok_or(AbiStatus::NpkgBadSymtab)?;
    if sym_bytes.len() != expected_bytes {
        return Err(AbiStatus::NpkgBadSymtab);
    }

    let mut i = 0usize;
    while i < count_usize {
        let base = i * entry_sz;
        let e = &sym_bytes[base..base + entry_sz];
        let name_len = check_nul_padded(&e[0..BAREMETAL_NPKG_SYM_NAME_MAX])
            .ok_or(AbiStatus::NpkgBadSymbol)?;
        let isa_len = check_nul_padded(&e[80..80 + BAREMETAL_NPKG_SYM_ISA_MAX])
            .ok_or(AbiStatus::NpkgBadSymbol)?;

        let offset = read_u32_le(e, 64).ok_or(AbiStatus::NpkgBadSymbol)?;
        let size = read_u32_le(e, 68).ok_or(AbiStatus::NpkgBadSymbol)?;
        let reserved = read_u32_le(e, 76).ok_or(AbiStatus::NpkgBadSymbol)?;
        let end = (offset as u64)
            .checked_add(size as u64)
            .ok_or(AbiStatus::NpkgBadSymbol)?;
        if reserved != 0 || size == 0 || end > exec_text_len {
            return Err(AbiStatus::NpkgBadSymbol);
        }

        let name = &e[0..name_len];
        let isa = &e[80..80 + isa_len];

        let mut j = 0usize;
        while j < i {
            let pbase = j * entry_sz;
            let prev = &sym_bytes[pbase..pbase + entry_sz];
            let prev_name_len = check_nul_padded(&prev[0..BAREMETAL_NPKG_SYM_NAME_MAX])
                .ok_or(AbiStatus::NpkgBadSymbol)?;
            let same_name = &prev[0..prev_name_len] == name;
            let dup = if is_fat {
                let prev_isa_len = check_nul_padded(&prev[80..80 + BAREMETAL_NPKG_SYM_ISA_MAX])
                    .ok_or(AbiStatus::NpkgBadSymbol)?;
                same_name && (&prev[80..80 + prev_isa_len] == isa)
            } else {
                same_name
            };
            if dup {
                return Err(AbiStatus::NpkgDuplicateSymbol);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

fn map_nfat_core_err(err: NfatCoreError) -> AbiStatus {
    match err {
        NfatCoreError::TruncatedHeader
        | NfatCoreError::BadMagic
        | NfatCoreError::ZeroSlices
        | NfatCoreError::SliceCountExceedsMax
        | NfatCoreError::NonZeroReserved
        | NfatCoreError::DirectoryExceedsPayload
        | NfatCoreError::RecordOutOfBounds
        | NfatCoreError::EmptySlice
        | NfatCoreError::SliceOverflow
        | NfatCoreError::InvalidAlignment
        | NfatCoreError::PaddingGapExceedsMax => AbiStatus::NpkgInvalidFat,
        NfatCoreError::SliceExceedsPayload => AbiStatus::NpkgSectionOob,
        NfatCoreError::SliceMisaligned => AbiStatus::NpkgUnaligned,
        NfatCoreError::SliceOverlapsDirectory | NfatCoreError::SliceOrderOrOverlap => {
            AbiStatus::NpkgOverlap
        }
        NfatCoreError::DuplicateIsaWireId => AbiStatus::NpkgDuplicateIsa,
        NfatCoreError::NonZeroPaddingByte => AbiStatus::NpkgPaddingTamper,
    }
}

fn validate_nfat_payload_baremetal(payload: &[u8]) -> Result<u32, AbiStatus> {
    let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| AbiStatus::NpkgTooLarge)?;
    let nfat_hdr = parse_nfat_header(payload).map_err(map_nfat_core_err)?;
    let sc = nfat_hdr.slice_count as usize;
    if sc == 0 || sc > BAREMETAL_NPKG_MAX_ISA_SLICES {
        return Err(AbiStatus::NpkgInvalidFat);
    }

    let mut entries = [NfatSliceEntry {
        isa_wire_id: 0,
        offset: 0,
        len: 0,
    }; BAREMETAL_NPKG_MAX_ISA_SLICES];
    let mut hashes = [[0u8; 32]; BAREMETAL_NPKG_MAX_ISA_SLICES];

    let mut i = 0usize;
    while i < sc {
        let entry =
            parse_nfat_slice_record(payload, i, nfat_hdr.slice_count).map_err(map_nfat_core_err)?;
        if entry.isa_wire_id == 0 || entry.isa_wire_id > 5 {
            return Err(AbiStatus::NpkgUnknownIsa);
        }
        let rec_off = NFAT_HEADER_BYTES + i * NFAT_RECORD_BYTES;
        let expected_hash = read_arr32(payload, rec_off + 32).ok_or(AbiStatus::NpkgInvalidFat)?;
        entries[i] = entry;
        hashes[i] = expected_hash;
        i += 1;
    }

    // Verus-verified NFAT slice table non-overlap, uniqueness, and zero-gap check!
    let _validated_tbl = verify_nfat_slice_table_and_zero_gaps(
        payload,
        nfat_hdr.dir_end,
        &entries[..sc],
        NFAT_SLICE_ALIGN_8,
        payload_len_u64,
    )
    .map_err(map_nfat_core_err)?;

    let mut j = 0usize;
    while j < sc {
        let s_start = usize::try_from(entries[j].offset).map_err(|_| AbiStatus::NpkgInvalidFat)?;
        let s_len = usize::try_from(entries[j].len).map_err(|_| AbiStatus::NpkgInvalidFat)?;
        let s_end = s_start.checked_add(s_len).ok_or(AbiStatus::NpkgInvalidFat)?;
        let slice_bytes = payload.get(s_start..s_end).ok_or(AbiStatus::NpkgInvalidFat)?;
        let got_hash = *blake3::hash(slice_bytes).as_bytes();
        if !ct_eq_32(&got_hash, &hashes[j]) {
            return Err(AbiStatus::NpkgSliceHashMismatch);
        }
        j += 1;
    }

    Ok(nfat_hdr.slice_count)
}

/// Zero-alloc `#![no_std]` bare-metal `.npkg` v1/v2 full structural, geometry,
/// zero-padding, symtab, NFAT, and BLAKE3 verification backed by Verus
/// `noble_pcc_elf_core::npkg_header_core`.
pub fn verify_npkg_baremetal(buf: &[u8]) -> Result<NobleNpkgVerifyOut, AbiStatus> {
    let total_len = u64::try_from(buf.len()).map_err(|_| AbiStatus::NpkgTooLarge)?;
    if buf.len() < BAREMETAL_NPKG_HEADER_SIZE {
        return Err(AbiStatus::NpkgTooShort);
    }
    if total_len > BAREMETAL_NPKG_MAX_FILE_BYTES {
        return Err(AbiStatus::NpkgTooLarge);
    }
    let version = read_u32_le(buf, 8).ok_or(AbiStatus::NpkgTooShort)?;
    let flags = read_u32_le(buf, 12).ok_or(AbiStatus::NpkgTooShort)?;
    let magic_v1 = buf[0..8] == BAREMETAL_NPKG_MAGIC;
    let magic_v2 = buf[0..8] == BAREMETAL_NPKG_MAGIC_V2;
    if !magic_v1 && !magic_v2 {
        return Err(AbiStatus::NpkgBadMagic);
    }
    if (magic_v1 && version != BAREMETAL_NPKG_VERSION_V1)
        || (magic_v2 && version != BAREMETAL_NPKG_VERSION_V2)
    {
        return Err(AbiStatus::NpkgBadVersion);
    }
    if (flags & !BAREMETAL_NPKG_KNOWN_FLAGS_MASK) != 0 {
        return Err(AbiStatus::NpkgUnknownFlags);
    }
    if magic_v2 && (flags & BAREMETAL_NPKG_FLAG_FAT_MULTI_ISA) == 0 {
        return Err(AbiStatus::NpkgFlagMismatch);
    }
    let is_exec = (flags & BAREMETAL_NPKG_FLAG_ELF_EXEC) != 0;
    let is_dyn = (flags & BAREMETAL_NPKG_FLAG_ELF_DYN) != 0;
    if is_exec == is_dyn {
        return Err(AbiStatus::NpkgFlagMismatch);
    }
    let elf_kind = if is_exec { 0u32 } else { 1u32 };
    let is_fat = (flags & BAREMETAL_NPKG_FLAG_FAT_MULTI_ISA) != 0;

    let spec_id = read_arr32(buf, 16).ok_or(AbiStatus::NpkgTooShort)?;
    let contract_id = read_arr32(buf, 48).ok_or(AbiStatus::NpkgTooShort)?;
    let abi_id = read_arr32(buf, 80).ok_or(AbiStatus::NpkgTooShort)?;
    let artifact_blake3 = read_arr32(buf, 112).ok_or(AbiStatus::NpkgTooShort)?;

    let symtab_off = read_u64_le(buf, 144).ok_or(AbiStatus::NpkgTooShort)?;
    let symtab_count = read_u32_le(buf, 152).ok_or(AbiStatus::NpkgTooShort)?;
    let symtab_entry_size = read_u32_le(buf, 156).ok_or(AbiStatus::NpkgTooShort)?;
    let metadata_off = read_u64_le(buf, 160).ok_or(AbiStatus::NpkgTooShort)?;
    let metadata_len = read_u64_le(buf, 168).ok_or(AbiStatus::NpkgTooShort)?;
    let payload_off = read_u64_le(buf, 176).ok_or(AbiStatus::NpkgTooShort)?;
    let payload_len = read_u64_le(buf, 184).ok_or(AbiStatus::NpkgTooShort)?;
    let exec_text_off = read_u64_le(buf, 192).ok_or(AbiStatus::NpkgTooShort)?;
    let exec_text_len = read_u64_le(buf, 200).ok_or(AbiStatus::NpkgTooShort)?;
    let witness_off = read_u64_le(buf, 208).ok_or(AbiStatus::NpkgTooShort)?;
    let witness_len = read_u64_le(buf, 216).ok_or(AbiStatus::NpkgTooShort)?;
    let approval_off = read_u64_le(buf, 224).ok_or(AbiStatus::NpkgTooShort)?;
    let approval_len = read_u64_le(buf, 232).ok_or(AbiStatus::NpkgTooShort)?;
    let total_file_len = read_u64_le(buf, 240).ok_or(AbiStatus::NpkgTooShort)?;
    let reserved_zero = read_u64_le(buf, 248).ok_or(AbiStatus::NpkgTooShort)?;

    let symtab_blake3 = read_arr32(buf, 256).ok_or(AbiStatus::NpkgTooShort)?;
    let metadata_blake3 = read_arr32(buf, 288).ok_or(AbiStatus::NpkgTooShort)?;
    let payload_blake3 = read_arr32(buf, 320).ok_or(AbiStatus::NpkgTooShort)?;
    let exec_text_blake3 = read_arr32(buf, 352).ok_or(AbiStatus::NpkgTooShort)?;
    let witness_blake3 = read_arr32(buf, 384).ok_or(AbiStatus::NpkgTooShort)?;
    let approval_blake3 = read_arr32(buf, 416).ok_or(AbiStatus::NpkgTooShort)?;
    let padding_zero = read_arr32(buf, 448).ok_or(AbiStatus::NpkgTooShort)?;
    let header_blake3 = read_arr32(buf, 480).ok_or(AbiStatus::NpkgTooShort)?;

    if reserved_zero != 0 {
        return Err(AbiStatus::NpkgNonZeroReserved);
    }
    let mut pz_i = 0usize;
    while pz_i < 32 {
        if padding_zero[pz_i] != 0 {
            return Err(AbiStatus::NpkgNonZeroReserved);
        }
        pz_i += 1;
    }
    if total_file_len != total_len {
        return Err(AbiStatus::NpkgLengthMismatch);
    }

    let computed_hdr = *blake3::hash(&buf[0..BAREMETAL_NPKG_HEADER_HASH_COVERED]).as_bytes();
    if !ct_eq_32(&computed_hdr, &header_blake3) {
        return Err(AbiStatus::NpkgHeaderHashMismatch);
    }

    if ((flags & BAREMETAL_NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        || ((flags & BAREMETAL_NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        || ((flags & BAREMETAL_NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    {
        return Err(AbiStatus::NpkgFlagMismatch);
    }
    if symtab_entry_size != BAREMETAL_NPKG_SYMTAB_ENTRY_SIZE
        || symtab_count > BAREMETAL_NPKG_MAX_SYMBOLS
    {
        return Err(AbiStatus::NpkgBadSymtab);
    }
    if payload_len == 0 || (payload_off % BAREMETAL_NPKG_PAGE_SIZE) != 0 {
        return Err(AbiStatus::NpkgUnaligned);
    }
    if exec_text_len > 0 && (exec_text_off % BAREMETAL_NPKG_PAGE_SIZE) != 0 {
        return Err(AbiStatus::NpkgUnaligned);
    }
    if !ct_eq_32(&artifact_blake3, &payload_blake3) {
        return Err(AbiStatus::NpkgArtifactHashMismatch);
    }

    // Verus-verified container geometry & header/payload/exec_text disjointness proof!
    let _geom = validate_npkg_header_geometry(
        total_file_len,
        BAREMETAL_NPKG_HEADER_SIZE as u64,
        payload_off,
        payload_len,
        0,
        0,
    )
    .map_err(map_header_core_err)?;
    if exec_text_len > 0 {
        let _disjoint = validate_npkg_file_sections_disjoint(
            total_file_len,
            BAREMETAL_NPKG_HEADER_SIZE as u64,
            payload_off,
            payload_len,
            exec_text_off,
            exec_text_len,
        )
        .map_err(map_header_core_err)?;
    }

    let sym_len = (symtab_count as u64)
        .checked_mul(symtab_entry_size as u64)
        .ok_or(AbiStatus::NpkgBadSymtab)?;
    let section_offs = [
        symtab_off,
        metadata_off,
        exec_text_off,
        payload_off,
        witness_off,
        approval_off,
    ];
    let section_lens = [
        sym_len,
        metadata_len,
        exec_text_len,
        payload_len,
        witness_len,
        approval_len,
    ];
    let section_hashes = [
        symtab_blake3,
        metadata_blake3,
        exec_text_blake3,
        payload_blake3,
        witness_blake3,
        approval_blake3,
    ];

    let mut spans = [Span { start: 0, end: 0 }; 7];
    spans[0] = Span {
        start: 0,
        end: BAREMETAL_NPKG_HEADER_SIZE as u64,
    };
    let mut nspans = 1usize;

    let mut i = 0usize;
    while i < 6 {
        let sp = checked_span(section_offs[i], section_lens[i], total_len)?;
        if section_lens[i] > 0 {
            spans[nspans] = sp;
            nspans += 1;
        }
        i += 1;
    }

    sort_spans(&mut spans[..nspans]);
    let mut cursor = 0u64;
    let mut s_idx = 0usize;
    while s_idx < nspans {
        if spans[s_idx].start < cursor {
            return Err(AbiStatus::NpkgOverlap);
        }
        let p_start = usize::try_from(cursor).map_err(|_| AbiStatus::NpkgSectionOob)?;
        let p_end = usize::try_from(spans[s_idx].start).map_err(|_| AbiStatus::NpkgSectionOob)?;
        let mut p = p_start;
        while p < p_end {
            if buf[p] != 0 {
                return Err(AbiStatus::NpkgPaddingTamper);
            }
            p += 1;
        }
        cursor = spans[s_idx].end;
        s_idx += 1;
    }
    let tail_start = usize::try_from(cursor).map_err(|_| AbiStatus::NpkgSectionOob)?;
    let mut p = tail_start;
    while p < buf.len() {
        if buf[p] != 0 {
            return Err(AbiStatus::NpkgPaddingTamper);
        }
        p += 1;
    }

    let mut h_idx = 0usize;
    while h_idx < 6 {
        let sec_slice = if section_lens[h_idx] > 0 {
            let st = usize::try_from(section_offs[h_idx]).map_err(|_| AbiStatus::NpkgSectionOob)?;
            let ln = usize::try_from(section_lens[h_idx]).map_err(|_| AbiStatus::NpkgSectionOob)?;
            let en = st.checked_add(ln).ok_or(AbiStatus::NpkgSectionOob)?;
            buf.get(st..en).ok_or(AbiStatus::NpkgSectionOob)?
        } else {
            &[]
        };
        let got = *blake3::hash(sec_slice).as_bytes();
        if !ct_eq_32(&got, &section_hashes[h_idx]) {
            return Err(AbiStatus::NpkgSectionHashMismatch);
        }
        h_idx += 1;
    }

    if symtab_count > 0 {
        let st = usize::try_from(symtab_off).map_err(|_| AbiStatus::NpkgBadSymtab)?;
        let ln = usize::try_from(sym_len).map_err(|_| AbiStatus::NpkgBadSymtab)?;
        let en = st.checked_add(ln).ok_or(AbiStatus::NpkgBadSymtab)?;
        let sym_bytes = buf.get(st..en).ok_or(AbiStatus::NpkgBadSymtab)?;
        validate_symtab_baremetal(sym_bytes, symtab_count, exec_text_len, is_fat)?;
    }

    let fat_slice_count = if is_fat {
        let st = usize::try_from(payload_off).map_err(|_| AbiStatus::NpkgSectionOob)?;
        let ln = usize::try_from(payload_len).map_err(|_| AbiStatus::NpkgSectionOob)?;
        let en = st.checked_add(ln).ok_or(AbiStatus::NpkgSectionOob)?;
        let payload_bytes = buf.get(st..en).ok_or(AbiStatus::NpkgSectionOob)?;
        validate_nfat_payload_baremetal(payload_bytes)?
    } else {
        0u32
    };

    let npkg_blake3 = *blake3::hash(buf).as_bytes();
    Ok(NobleNpkgVerifyOut {
        version,
        flags,
        elf_kind,
        is_fat_multi_isa: if is_fat { 1 } else { 0 },
        sym_count: symtab_count,
        fat_slice_count,
        selected_isa_wire_id: 0,
        reserved: 0,
        symtab_off,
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
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        npkg_blake3,
    })
}
