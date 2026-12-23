#![forbid(unsafe_code)]
//! Out-of-TCB `#![no_std]` + `alloc` `.npkg` v3 container producer/packer.
//!
//! Carved out of the minimal verifier-only TCB crate `noble-verify-core`: verifiers only parse,
//! authenticate, and CIC-replay `.npkg` v3 containers (`noble_verify_core::npkg_v3_core`).

use alloc::{format, vec, vec::Vec};

use noble_pcc_elf_core::npkg_header_core::{
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_MAX_V3_PROOF_ENTRIES, NPKG_PROOF_ALIGN_8,
    NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC,
    NPKG_V3_DEPTH_SPEC_VERIFIED, NPKG_VERSION_V3,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE,
    NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX,
};
use noble_verify_core::npkg_v3_core::{
    compute_v3_ext_header_blake3, verify_npkg_v3_structural_bytes, NpkgV3Error, NpkgV3ErrorKind,
    NPKG_V3_HEADER_SIZE_USIZE,
};

/// Producer input describing one exported `(isa_slice, symbol)` and its mandatory embedded `NLD1` delta.
#[derive(Clone, Debug)]
pub struct NpkgV3BuildSymbol<'a> {
    pub name: &'a str,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_profile: NpkgCoreIsaProfile,
    pub spec_id: [u8; 32],
    pub target_root: &'a str,
    pub nld1_bytes: &'a [u8],
}

/// Producer inputs for building a canonical `.npkg` v3 container (`r[NPKGV3-PACK-01]`).
#[derive(Clone, Debug)]
pub struct NpkgV3BuildInputs<'a> {
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub metadata_bytes: &'a [u8],
    pub exec_text_bytes: &'a [u8],
    pub payload_bytes: &'a [u8],
    pub witness_bytes: &'a [u8],
    pub approval_bytes: &'a [u8],
    pub symbols: &'a [NpkgV3BuildSymbol<'a>],
}

fn align_up_usize(v: usize, align: usize) -> Result<usize, NpkgV3Error> {
    let rem = v % align;
    if rem == 0 {
        Ok(v)
    } else {
        v.checked_add(align - rem).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "alignment overflow")
        })
    }
}

fn write_nul_padded(dst: &mut [u8], src: &str, field: &'static str) -> Result<(), NpkgV3Error> {
    let bytes = src.as_bytes();
    if bytes.is_empty() || bytes.len() >= dst.len() || bytes.contains(&0u8) {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            format!("invalid NUL-padded field `{field}`: `{src}`"),
        ));
    }
    dst.fill(0);
    dst[0..bytes.len()].copy_from_slice(bytes);
    Ok(())
}

/// Builds a canonical `.npkg` v3 container with Verus-compliant 576 B header, 4 KiB-aligned
/// `exec_text`/`payload`, zero-padded gaps, and mandatory 1-to-1 `NPTB` embedded `NLD1` proof table.
///
/// Fails closed with [`E_NPKG_V3_MISSING_EMBEDDED_NLD1`] if any symbol lacks a non-empty `NLD1`
/// proof delta or `target_root`, and self-verifies structural validity before returning.
pub fn build_npkg_v3_bytes(inputs: &NpkgV3BuildInputs<'_>) -> Result<Vec<u8>, NpkgV3Error> {
    let NpkgV3BuildInputs {
        layout,
        elf_kind,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes,
        exec_text_bytes,
        payload_bytes,
        witness_bytes,
        approval_bytes,
        symbols,
    } = *inputs;

    if symbols.is_empty() {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::MissingEmbeddedNld1,
            "cannot build .npkg v3 with zero exported symbols",
        ));
    }
    let sym_count_u32 = u32::try_from(symbols.len()).map_err(|_| {
        NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol count exceeds u32")
    })?;
    if sym_count_u32 > NPKG_MAX_V3_PROOF_ENTRIES {
        return Err(NpkgV3Error::new(
            NpkgV3ErrorKind::StructuralInvalid,
            "symbol count exceeds NPKG_MAX_V3_PROOF_ENTRIES",
        ));
    }

    // 1. Encode flat symtab (128 B/entry) + NPTB proof table (16 B header + 256 B/entry + 8B-aligned NLD1 blobs).
    let mut symtab = Vec::with_capacity(symbols.len().saturating_mul(NPKG_SYMTAB_ENTRY_SIZE));
    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
        .checked_add(symbols.len().saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize))
        .ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "proof directory size overflow")
        })?;
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&sym_count_u32.to_le_bytes());
    // bytes 12..16 reserved_zero = 0

    for (idx, sym) in symbols.iter().enumerate() {
        if sym.nld1_bytes.is_empty() || sym.target_root.trim().is_empty() {
            return Err(NpkgV3Error::new(
                NpkgV3ErrorKind::MissingEmbeddedNld1,
                format!(
                    "refusing to pack .npkg v3 symbol `{}` without non-empty embedded NLD1 delta and target_root",
                    sym.name
                ),
            ));
        }
        let s_start = usize::try_from(sym.exec_offset).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol exec_offset overflow")
        })?;
        let s_len = usize::try_from(sym.size_bytes).map_err(|_| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol size_bytes overflow")
        })?;
        let s_end = s_start.checked_add(s_len).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, "symbol span overflow")
        })?;
        let sym_rx = exec_text_bytes.get(s_start..s_end).ok_or_else(|| {
            NpkgV3Error::new(
                NpkgV3ErrorKind::StructuralInvalid,
                format!("symbol `{}` span exceeds exec_text", sym.name),
            )
        })?;
        let sym_art_b3 = *blake3::hash(sym_rx).as_bytes();
        let nld1_b3 = *blake3::hash(sym.nld1_bytes).as_bytes();

        let mut sym_entry = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        write_nul_padded(&mut sym_entry[0..NPKG_SYM_NAME_MAX], sym.name, "sym.name")?;
        sym_entry[64..68].copy_from_slice(&sym.exec_offset.to_le_bytes());
        sym_entry[68..72].copy_from_slice(&sym.size_bytes.to_le_bytes());
        sym_entry[72..76].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        write_nul_padded(
            &mut sym_entry[80..80 + NPKG_SYM_ISA_MAX],
            sym.isa_profile.as_str(),
            "sym.isa",
        )?;
        symtab.extend_from_slice(&sym_entry);

        let nld1_off = align_up_usize(proof_table.len(), NPKG_PROOF_ALIGN_8 as usize)?;
        proof_table.resize(nld1_off, 0);
        proof_table.extend_from_slice(sym.nld1_bytes);

        let rec_off = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
            .saturating_add(idx.saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize));
        let rec = &mut proof_table[rec_off..rec_off.saturating_add(NPKG_PROOF_ENTRY_BYTES as usize)];
        rec[0..32].copy_from_slice(&sym.spec_id);
        rec[32..64].copy_from_slice(&contract_id);
        rec[64..96].copy_from_slice(&abi_id);
        rec[96..128].copy_from_slice(&sym_art_b3);
        rec[128..160].copy_from_slice(&nld1_b3);
        rec[160..168].copy_from_slice(&(nld1_off as u64).to_le_bytes());
        rec[168..176].copy_from_slice(&(sym.nld1_bytes.len() as u64).to_le_bytes());
        rec[176..180].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        rec[180..184].copy_from_slice(&sym.isa_profile.wire_id().to_le_bytes());
        rec[184..188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        // rec[188..192] reserved_zero = 0
        write_nul_padded(&mut rec[192..256], sym.target_root, "proof_entry.target_root")?;
    }

    // 2. Assemble outer sections with deterministic zero-padded alignment gaps.
    let mut out = vec![0u8; NPKG_V3_HEADER_SIZE_USIZE];

    let symtab_off = align_up_usize(out.len(), 8)?;
    out.resize(symtab_off, 0);
    out.extend_from_slice(&symtab);

    let metadata_off = align_up_usize(out.len(), 8)?;
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata_bytes);

    let exec_text_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text_bytes);

    let payload_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(payload_off, 0);
    out.extend_from_slice(payload_bytes);

    let (witness_off, witness_len) = if witness_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up_usize(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(witness_bytes);
        (off as u64, witness_bytes.len() as u64)
    };

    let (approval_off, approval_len) = if approval_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up_usize(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(approval_bytes);
        (off as u64, approval_bytes.len() as u64)
    };

    let proof_table_off = align_up_usize(out.len(), NPKG_PROOF_ALIGN_8 as usize)?;
    out.resize(proof_table_off, 0);
    out.extend_from_slice(&proof_table);

    let total_file_len = out.len() as u64;
    let mut flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_PROOF_TABLE;
    if !witness_bytes.is_empty() {
        flags |= NPKG_FLAG_HAS_WITNESS;
    }
    if !approval_bytes.is_empty() {
        flags |= NPKG_FLAG_HAS_APPROVAL;
    }
    match elf_kind {
        NpkgElfKind::Exec => flags |= NPKG_FLAG_ELF_EXEC,
        NpkgElfKind::Dyn => flags |= NPKG_FLAG_ELF_DYN,
    }
    match layout {
        NpkgFatLayoutMode::SingleIsa => {}
        NpkgFatLayoutMode::FatMultiIsa => flags |= NPKG_FLAG_FAT_MULTI_ISA,
    }

    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata_bytes).as_bytes();
    let payload_b3 = *blake3::hash(payload_bytes).as_bytes();
    let exec_b3 = *blake3::hash(exec_text_bytes).as_bytes();
    let witness_b3 = *blake3::hash(witness_bytes).as_bytes();
    let approval_b3 = *blake3::hash(approval_bytes).as_bytes();
    let proof_table_b3 = *blake3::hash(&proof_table).as_bytes();

    // Populate 64-byte v3 extension header [512..576)
    let mut ext_hdr = [0u8; 64];
    ext_hdr[0..8].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    ext_hdr[8..16].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    ext_hdr[16..20].copy_from_slice(&sym_count_u32.to_le_bytes());
    ext_hdr[20..24].copy_from_slice(&(NPKG_PROOF_ENTRY_BYTES as u32).to_le_bytes());
    ext_hdr[24..28].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    // ext_hdr[28..32] reserved_zero = 0
    ext_hdr[32..64].copy_from_slice(&proof_table_b3);
    out[512..576].copy_from_slice(&ext_hdr);
    let ext_hdr_b3 = compute_v3_ext_header_blake3(&ext_hdr);

    // Populate 512-byte base header [0..512)
    out[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    out[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&sym_count_u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text_bytes.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&witness_off.to_le_bytes());
    out[216..224].copy_from_slice(&witness_len.to_le_bytes());
    out[224..232].copy_from_slice(&approval_off.to_le_bytes());
    out[232..240].copy_from_slice(&approval_len.to_le_bytes());
    out[240..248].copy_from_slice(&total_file_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    out[448..480].copy_from_slice(&ext_hdr_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    // Self-verify structural invariants before returning!
    let _ = verify_npkg_v3_structural_bytes(&out)?;
    Ok(out)
}

