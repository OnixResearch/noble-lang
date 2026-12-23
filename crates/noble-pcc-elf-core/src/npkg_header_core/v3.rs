//! Verus-verified `#![no_std]` `.npkg` v3 Mandatory Embedded `NLD1` Proof-Table
//! & RISC-V 64 Slice Geometry Core (`r[NPKGV3-WIRE-01]`, `r[RV64-NPKG-01]`).
//!
//! Proves in exact mathematical integer arithmetic with zero overflow, zero `unsafe`,
//! zero `assume`/`admit`/`external_body`, and zero lint suppressions:
//! 1. `.npkg` v3 header (`version == 3`, 576 B) requires `verification_depth == SPEC_VERIFIED`,
//!    a non-empty `proof_table` section disjoint from `header`, `payload`, and `exec_text`,
//!    and `proof_table_count == symtab_count > 0`.
//! 2. Exact 1-to-1 positional bijection between every exported `(isa_slice, symbol)` in
//!    `symtab[0..sym_count)` and its non-empty, 8-byte-aligned, strictly ordered, pairwise
//!    disjoint embedded `NLD1` proof delta inside `[dir_end, proof_table_len)`.
//! 3. Zero-padding gap enforcement across every inter-blob and trailing gap in `proof_table`.
//! 4. RISC-V 64 fat-slice bounds containment + 4-byte instruction alignment (`EM_RISCV = 243`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::elf64_loader::{read_u32_le, RISCV64_INST_ALIGN};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::spec_u32_le;
use super::{validate_npkg_v2_slice_entry, ValidatedNpkgSliceEntry};
#[cfg(verus_keep_ghost)]
use super::{spec_in_byte_span, spec_npkg_file_sections_disjoint, spec_npkg_v2_slice_entry_valid};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAGIC_V3: [u8; 8] = [0x4e, 0x50, 0x4b, 0x47, 3, 0, 0, 0];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_VERSION_V3: u32 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_HEADER_SIZE: u64 = 576;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_HAS_PROOF_TABLE: u32 = 1 << 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_V3_DEPTH_SPEC_VERIFIED: u32 = 3;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PROOF_TABLE_MAGIC: [u8; 8] = [0x4e, 0x50, 0x54, 0x42, 1, 0, 0, 0];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PROOF_TABLE_HEADER_BYTES: u64 = 16;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PROOF_ENTRY_BYTES: u64 = 256;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PROOF_ALIGN_8: u64 = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_V3_PROOF_ENTRIES: u32 = 4096;

/// Canonical 8-byte magic for optional `.npkg` v3 / CAS dependency table (`NDEP\x01\x00\x00\x00`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_DEP_TABLE_MAGIC: [u8; 8] = [0x4e, 0x44, 0x45, 0x50, 1, 0, 0, 0];
/// Fixed `NDEP` v1 dependency table header length (`16` bytes: 8 B magic + 4 B dep_count + 4 B reserved=0).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_DEP_TABLE_HEADER_BYTES: u64 = 16;
/// Fixed `NDEP` v1 dependency record length (`64` bytes: 32 B dep_artifact_blake3 + 32 B dep_abi_id).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_DEP_RECORD_BYTES: u64 = 64;
/// Maximum store dependencies per `.npkg` v3 / CAS DAG node (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_DEPS: u32 = 64;

/// Fail-closed error enum for `.npkg` v3 proof-table and RISC-V 64 slice verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3CoreError {
    BadVersion,
    UnverifiedDepthForbidden,
    MissingProofTableFlag,
    MissingEmbeddedNld1,
    BadProofEntrySize,
    ProofCountMismatch,
    ProofTableUnaligned,
    ProofTableOverflow,
    ProofTableExceedsFile,
    ProofTableOverlap,
    SectionGeometryInvalid,
    TruncatedProofTableHeader,
    BadProofTableMagic,
    NonZeroProofTableReserved,
    ProofDirectoryExceedsSection,
    ProofEntryCountExceedsMax,
    EmptyNld1Blob,
    Nld1BlobUnaligned,
    Nld1BlobOverflow,
    Nld1BlobExceedsSection,
    Nld1BlobOverlapOrUnsorted,
    ProofStackBoundMismatch,
    ProofIsaWireIdMismatch,
    ProofPaddingTamper,
    Riscv64SliceInvalid,
    Riscv64CodeMisaligned,
    SecondaryContainerForbidden,
    TruncatedDepTableHeader,
    BadDepTableMagic,
    NonZeroDepTableReserved,
    DepCountExceedsMax,
    DepTableLenMismatch,
}

/// Validated `NDEP\x01\x00\x00\x00` dependency-table header returned by [`parse_npkg_v3_dep_table_header`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNpkgV3DepTableHeader {
    pub dep_count: u32,
    pub total_bytes: u64,
}

/// Validated `.npkg` v3 outer section endpoints returned by [`validate_npkg_v3_section_layout`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNpkgV3SectionLayout {
    pub payload_end: u64,
    pub exec_text_end: u64,
    pub proof_table_end: u64,
}

/// Validated `NPTB` proof-table directory header returned by [`parse_npkg_v3_proof_table_header`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedNpkgV3ProofTableHeader {
    pub entry_count: u32,
    pub dir_end: u64,
}

/// Per-symbol proof entry geometry extracted from `NPTB` directory slot `i`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntryGeom {
    pub nld1_off: u64,
    pub nld1_len: u64,
    pub stack_bound_bytes: u32,
    pub isa_wire_id: u32,
    pub verification_depth: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_spans_disjoint(a_start: int, a_end: int, b_start: int, b_end: int) -> bool {
    a_end <= b_start || b_end <= a_start
}

pub open spec fn spec_npkg_v3_section_layout_valid(
    version: u32,
    flags: u32,
    verification_depth: u32,
    total_len: u64,
    symtab_count: u32,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_count: u32,
    proof_table_entry_size: u32,
) -> bool {
    version == NPKG_VERSION_V3
        && (flags & NPKG_FLAG_HAS_PROOF_TABLE) != 0u32
        && verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
        && symtab_count > 0u32
        && symtab_count <= NPKG_MAX_V3_PROOF_ENTRIES
        && proof_table_count == symtab_count
        && proof_table_entry_size as u64 == NPKG_PROOF_ENTRY_BYTES
        && proof_table_len > 0u64
        && (proof_table_off % NPKG_PROOF_ALIGN_8) == 0u64
        && proof_table_off >= NPKG_V3_HEADER_SIZE
        && (proof_table_off as int) + (proof_table_len as int) <= u64::MAX as int
        && (proof_table_off as int) + (proof_table_len as int) <= total_len as int
        && spec_npkg_file_sections_disjoint(
            total_len,
            NPKG_V3_HEADER_SIZE,
            payload_off,
            payload_len,
            exec_text_off,
            exec_text_len,
        )
        && spec_spans_disjoint(
            proof_table_off as int,
            (proof_table_off as int) + (proof_table_len as int),
            payload_off as int,
            (payload_off as int) + (payload_len as int),
        )
        && spec_spans_disjoint(
            proof_table_off as int,
            (proof_table_off as int) + (proof_table_len as int),
            exec_text_off as int,
            (exec_text_off as int) + (exec_text_len as int),
        )
}

pub open spec fn spec_nptb_magic_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= NPKG_PROOF_TABLE_HEADER_BYTES as int
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x50u8
        && bytes[2] == 0x54u8
        && bytes[3] == 0x42u8
        && bytes[4] == 1u8
        && bytes[5] == 0u8
        && bytes[6] == 0u8
        && bytes[7] == 0u8
}

/// Exact single executable wire container magic predicate: ONLY `.npkg` v3 (`NPKG\x03\x00\x00\x00`).
pub open spec fn spec_npkg_v3_magic_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= 8
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x50u8
        && bytes[2] == 0x4bu8
        && bytes[3] == 0x47u8
        && bytes[4] == 3u8
        && bytes[5] == 0u8
        && bytes[6] == 0u8
        && bytes[7] == 0u8
}

/// Exact `NDEP\x01\x00\x00\x00` optional dependency-table magic predicate.
pub open spec fn spec_ndep_magic_ok(bytes: Seq<u8>) -> bool {
    bytes.len() >= NPKG_DEP_TABLE_HEADER_BYTES as int
        && bytes[0] == 0x4eu8
        && bytes[1] == 0x44u8
        && bytes[2] == 0x45u8
        && bytes[3] == 0x50u8
        && bytes[4] == 1u8
        && bytes[5] == 0u8
        && bytes[6] == 0u8
        && bytes[7] == 0u8
}

/// Proof that retired `.nsto` (`NSTO\x01`), unverified `.unpkg` (`UNPK\x01`), and legacy
/// `.npkg` v1/v2 wire magics ALL fail [`spec_npkg_v3_magic_ok`].
pub proof fn lemma_secondary_container_magics_refuted(
    nsto: Seq<u8>,
    unpkg: Seq<u8>,
    v1: Seq<u8>,
    v2: Seq<u8>,
)
    requires
        nsto.len() >= 8 && nsto[0] == 0x4eu8 && nsto[1] == 0x53u8 && nsto[2] == 0x54u8 && nsto[3] == 0x4fu8,
        unpkg.len() >= 8 && unpkg[0] == 0x55u8 && unpkg[1] == 0x4eu8 && unpkg[2] == 0x50u8 && unpkg[3] == 0x4bu8,
        v1.len() >= 8 && v1[4] == 1u8,
        v2.len() >= 8 && v2[4] == 2u8,
    ensures
        !spec_npkg_v3_magic_ok(nsto),
        !spec_npkg_v3_magic_ok(unpkg),
        !spec_npkg_v3_magic_ok(v1),
        !spec_npkg_v3_magic_ok(v2),
{
}

pub open spec fn spec_npkg_v3_proof_bijection_valid(
    pt_len: u64,
    dir_end: u64,
    entries: Seq<NpkgV3ProofEntryGeom>,
    sym_stack_bounds: Seq<u32>,
    sym_isa_wire_ids: Seq<u32>,
) -> bool {
    entries.len() > 0
        && entries.len() == sym_stack_bounds.len()
        && entries.len() == sym_isa_wire_ids.len()
        && dir_end <= pt_len
        && (forall|i: int| #![trigger entries[i]]
            0 <= i < entries.len() ==> (
                entries[i].verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
                && entries[i].nld1_len > 0u64
                && (entries[i].nld1_off % NPKG_PROOF_ALIGN_8) == 0u64
                && entries[i].nld1_off >= dir_end
                && (entries[i].nld1_off as int) + (entries[i].nld1_len as int) <= u64::MAX as int
                && (entries[i].nld1_off as int) + (entries[i].nld1_len as int) <= pt_len as int
                && entries[i].stack_bound_bytes == sym_stack_bounds[i]
                && entries[i].isa_wire_id == sym_isa_wire_ids[i]
            ))
        && (forall|a: int, b: int| #![trigger entries[a], entries[b]]
            0 <= a < b < entries.len() ==>
                (entries[a].nld1_off as int) + (entries[a].nld1_len as int)
                    <= (entries[b].nld1_off as int))
}

pub open spec fn spec_npkg_v3_proof_spans_ordered(
    pt_len: u64,
    dir_end: u64,
    entries: Seq<NpkgV3ProofEntryGeom>,
) -> bool {
    entries.len() > 0
        && dir_end <= pt_len
        && (forall|i: int| #![trigger entries[i]]
            0 <= i < entries.len() ==> (
                entries[i].nld1_len > 0u64
                && entries[i].nld1_off >= dir_end
                && (entries[i].nld1_off as int) + (entries[i].nld1_len as int) <= u64::MAX as int
                && (entries[i].nld1_off as int) + (entries[i].nld1_len as int) <= pt_len as int
            ))
        && (forall|a: int, b: int| #![trigger entries[a], entries[b]]
            0 <= a < b < entries.len() ==>
                (entries[a].nld1_off as int) + (entries[a].nld1_len as int)
                    <= (entries[b].nld1_off as int))
}

pub open spec fn spec_bytes_all_zero(buf: Seq<u8>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi ==> #[trigger] buf[k] == 0u8
}

pub open spec fn spec_riscv64_npkg_slice_valid(
    slice_off: u64,
    slice_len: u64,
    payload_len: u64,
    entry_off: u64,
    exec_len: u64,
) -> bool {
    spec_npkg_v2_slice_entry_valid(slice_off, slice_len, payload_len, entry_off, exec_len)
        && exec_len > 0u64
        && (entry_off % RISCV64_INST_ALIGN) == 0u64
        && (exec_len % RISCV64_INST_ALIGN) == 0u64
}

pub proof fn lemma_v3_bijection_every_symbol_covered_and_disjoint(
    pt_len: u64,
    dir_end: u64,
    entries: Seq<NpkgV3ProofEntryGeom>,
    sym_stack_bounds: Seq<u32>,
    sym_isa_wire_ids: Seq<u32>,
)
    requires
        spec_npkg_v3_proof_bijection_valid(
            pt_len,
            dir_end,
            entries,
            sym_stack_bounds,
            sym_isa_wire_ids,
        ),
    ensures
        forall|i: int| #![trigger entries[i]]
            0 <= i < entries.len() ==> (
                entries[i].nld1_len > 0u64
                && entries[i].verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
                && (forall|addr: int|
                    spec_in_byte_span(
                        addr,
                        entries[i].nld1_off as int,
                        (entries[i].nld1_off as int) + (entries[i].nld1_len as int),
                    ) ==> spec_in_byte_span(addr, dir_end as int, pt_len as int))
            ),
        forall|a: int, b: int| #![trigger entries[a], entries[b]]
            0 <= a < b < entries.len() ==> (
                forall|addr: int|
                    !(#[trigger] spec_in_byte_span(
                        addr,
                        entries[a].nld1_off as int,
                        (entries[a].nld1_off as int) + (entries[a].nld1_len as int),
                    )
                    && #[trigger] spec_in_byte_span(
                        addr,
                        entries[b].nld1_off as int,
                        (entries[b].nld1_off as int) + (entries[b].nld1_len as int),
                    ))
            ),
{
}

} // verus!

/// Verus-verified `.npkg` v3 header, mandatory `SPEC_VERIFIED` depth, non-empty proof-table,
/// symbol-count bijection pre-check, and 4-section pairwise disjointness validator.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_npkg_v3_section_layout_valid(
            version,
            flags,
            verification_depth,
            total_len,
            symtab_count,
            payload_off,
            payload_len,
            exec_text_off,
            exec_text_len,
            proof_table_off,
            proof_table_len,
            proof_table_count,
            proof_table_entry_size,
        ),
        match res {
            Ok(layout) =>
                (layout.payload_end as int) == (payload_off as int) + (payload_len as int)
                && (layout.exec_text_end as int) == (exec_text_off as int) + (exec_text_len as int)
                && (layout.proof_table_end as int) == (proof_table_off as int) + (proof_table_len as int)
                && layout.proof_table_end <= total_len,
            Err(_) => true,
        },
))]
pub fn validate_npkg_v3_section_layout(
    version: u32,
    flags: u32,
    verification_depth: u32,
    total_len: u64,
    symtab_count: u32,
    payload_off: u64,
    payload_len: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_count: u32,
    proof_table_entry_size: u32,
) -> Result<ValidatedNpkgV3SectionLayout, NpkgV3CoreError> {
    if version != NPKG_VERSION_V3 {
        return Err(NpkgV3CoreError::BadVersion);
    }
    if (flags & NPKG_FLAG_HAS_PROOF_TABLE) == 0u32 {
        return Err(NpkgV3CoreError::MissingProofTableFlag);
    }
    if verification_depth != NPKG_V3_DEPTH_SPEC_VERIFIED {
        return Err(NpkgV3CoreError::UnverifiedDepthForbidden);
    }
    if symtab_count == 0u32 || symtab_count > NPKG_MAX_V3_PROOF_ENTRIES {
        return Err(NpkgV3CoreError::ProofEntryCountExceedsMax);
    }
    if proof_table_count != symtab_count {
        return Err(NpkgV3CoreError::ProofCountMismatch);
    }
    if proof_table_entry_size as u64 != NPKG_PROOF_ENTRY_BYTES {
        return Err(NpkgV3CoreError::BadProofEntrySize);
    }
    if proof_table_len == 0u64 {
        return Err(NpkgV3CoreError::MissingEmbeddedNld1);
    }
    if (proof_table_off % NPKG_PROOF_ALIGN_8) != 0u64 {
        return Err(NpkgV3CoreError::ProofTableUnaligned);
    }
    if proof_table_off < NPKG_V3_HEADER_SIZE {
        return Err(NpkgV3CoreError::ProofTableOverlap);
    }
    let proof_table_end = match proof_table_off.checked_add(proof_table_len) {
        Some(end) => end,
        None => return Err(NpkgV3CoreError::ProofTableOverflow),
    };
    if proof_table_end > total_len {
        return Err(NpkgV3CoreError::ProofTableExceedsFile);
    }
    let (payload_end, exec_text_end) = match super::validate_npkg_file_sections_disjoint(
        total_len,
        NPKG_V3_HEADER_SIZE,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
    ) {
        Ok(ends) => ends,
        Err(_) => return Err(NpkgV3CoreError::SectionGeometryInvalid),
    };
    if proof_table_end > payload_off && payload_end > proof_table_off {
        return Err(NpkgV3CoreError::ProofTableOverlap);
    }
    if proof_table_end > exec_text_off && exec_text_end > proof_table_off {
        return Err(NpkgV3CoreError::ProofTableOverlap);
    }
    Ok(ValidatedNpkgV3SectionLayout {
        payload_end,
        exec_text_end,
        proof_table_end,
    })
}

/// Parses and validates the 16-byte `NPTB\x01\x00\x00\x00` proof-table header and directory span.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) =>
                spec_nptb_magic_ok(pt_bytes@)
                && hdr.entry_count == expected_count
                && hdr.entry_count > 0u32
                && hdr.entry_count <= NPKG_MAX_V3_PROOF_ENTRIES
                && spec_u32_le(pt_bytes@, 8) == hdr.entry_count as int
                && spec_u32_le(pt_bytes@, 12) == 0
                && (hdr.dir_end as int)
                    == (NPKG_PROOF_TABLE_HEADER_BYTES as int)
                        + (hdr.entry_count as int) * (NPKG_PROOF_ENTRY_BYTES as int)
                && (hdr.dir_end as int) <= pt_bytes@.len(),
            Err(_) => true,
        },
))]
pub fn parse_npkg_v3_proof_table_header(
    pt_bytes: &[u8],
    expected_count: u32,
) -> Result<ValidatedNpkgV3ProofTableHeader, NpkgV3CoreError> {
    if pt_bytes.len() < NPKG_PROOF_TABLE_HEADER_BYTES as usize {
        return Err(NpkgV3CoreError::TruncatedProofTableHeader);
    }
    if pt_bytes[0] != 0x4e
        || pt_bytes[1] != 0x50
        || pt_bytes[2] != 0x54
        || pt_bytes[3] != 0x42
        || pt_bytes[4] != 1
        || pt_bytes[5] != 0
        || pt_bytes[6] != 0
        || pt_bytes[7] != 0
    {
        return Err(NpkgV3CoreError::BadProofTableMagic);
    }
    let entry_count = match read_u32_le(pt_bytes, 8) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::TruncatedProofTableHeader),
    };
    let reserved = match read_u32_le(pt_bytes, 12) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::TruncatedProofTableHeader),
    };
    if reserved != 0u32 {
        return Err(NpkgV3CoreError::NonZeroProofTableReserved);
    }
    if entry_count == 0u32 || entry_count > NPKG_MAX_V3_PROOF_ENTRIES {
        return Err(NpkgV3CoreError::ProofEntryCountExceedsMax);
    }
    if entry_count != expected_count {
        return Err(NpkgV3CoreError::ProofCountMismatch);
    }
    let dir_bytes = match (entry_count as u64).checked_mul(NPKG_PROOF_ENTRY_BYTES) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::ProofDirectoryExceedsSection),
    };
    let dir_end = match NPKG_PROOF_TABLE_HEADER_BYTES.checked_add(dir_bytes) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::ProofDirectoryExceedsSection),
    };
    if dir_end > pt_bytes.len() as u64 {
        return Err(NpkgV3CoreError::ProofDirectoryExceedsSection);
    }
    Ok(ValidatedNpkgV3ProofTableHeader {
        entry_count,
        dir_end,
    })
}

/// Verus-verified 1-to-1 `(isa_slice, exported_symbol) -> NLD1` proof-table bijection validator.
///
/// Proves that EVERY exported symbol index `0 <= i < entries.len()` carries:
/// - `verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED`,
/// - exact `stack_bound_bytes` and `isa_wire_id` parity with `symtab[i]`,
/// - a non-empty, 8-byte-aligned, overflow-free, bounds-contained `NLD1` blob inside `[dir_end, pt_len)`,
/// - pairwise disjointness across all proof entries (no overlapping/shared or missing blobs).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_npkg_v3_proof_bijection_valid(
            pt_len,
            dir_end,
            entries@,
            sym_stack_bounds@,
            sym_isa_wire_ids@,
        ),
        match res {
            Ok(last_end) =>
                spec_npkg_v3_proof_bijection_valid(
                    pt_len,
                    dir_end,
                    entries@,
                    sym_stack_bounds@,
                    sym_isa_wire_ids@,
                )
                && dir_end <= last_end
                && last_end <= pt_len,
            Err(_) => !spec_npkg_v3_proof_bijection_valid(
                pt_len,
                dir_end,
                entries@,
                sym_stack_bounds@,
                sym_isa_wire_ids@,
            ),
        },
))]
pub fn validate_npkg_v3_proof_bijection(
    pt_len: u64,
    dir_end: u64,
    entries: &[NpkgV3ProofEntryGeom],
    sym_stack_bounds: &[u32],
    sym_isa_wire_ids: &[u32],
) -> Result<u64, NpkgV3CoreError> {
    if entries.len() == 0 {
        return Err(NpkgV3CoreError::MissingEmbeddedNld1);
    }
    if entries.len() != sym_stack_bounds.len() || entries.len() != sym_isa_wire_ids.len() {
        return Err(NpkgV3CoreError::ProofCountMismatch);
    }
    if dir_end > pt_len {
        return Err(NpkgV3CoreError::ProofDirectoryExceedsSection);
    }

    let mut i: usize = 0;
    let mut prev_end: u64 = dir_end;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entries@.len() > 0,
            entries@.len() == sym_stack_bounds@.len(),
            entries@.len() == sym_isa_wire_ids@.len(),
            dir_end <= pt_len,
            0 <= i <= entries@.len(),
            dir_end <= prev_end <= pt_len,
            i > 0 ==> (prev_end as int)
                == (entries@[i - 1].nld1_off as int) + (entries@[i - 1].nld1_len as int),
            forall|k: int| #![trigger entries@[k]]
                0 <= k < i ==> (
                    entries@[k].verification_depth == NPKG_V3_DEPTH_SPEC_VERIFIED
                    && entries@[k].nld1_len > 0u64
                    && (entries@[k].nld1_off % NPKG_PROOF_ALIGN_8) == 0u64
                    && entries@[k].nld1_off >= dir_end
                    && (entries@[k].nld1_off as int) + (entries@[k].nld1_len as int) <= u64::MAX as int
                    && (entries@[k].nld1_off as int) + (entries@[k].nld1_len as int) <= pt_len as int
                    && entries@[k].stack_bound_bytes == sym_stack_bounds@[k]
                    && entries@[k].isa_wire_id == sym_isa_wire_ids@[k]
                ),
            forall|a: int, b: int| #![trigger entries@[a], entries@[b]]
                0 <= a < b < i ==>
                    (entries@[a].nld1_off as int) + (entries@[a].nld1_len as int)
                        <= (entries@[b].nld1_off as int),
        decreases entries@.len() - i,
    ))]
    while i < entries.len() {
        let e = &entries[i];
        if e.verification_depth != NPKG_V3_DEPTH_SPEC_VERIFIED {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@[i as int].verification_depth != NPKG_V3_DEPTH_SPEC_VERIFIED);
            }
            return Err(NpkgV3CoreError::UnverifiedDepthForbidden);
        }
        if e.nld1_len == 0u64 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@[i as int].nld1_len == 0u64);
            }
            return Err(NpkgV3CoreError::EmptyNld1Blob);
        }
        if (e.nld1_off % NPKG_PROOF_ALIGN_8) != 0u64 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((entries@[i as int].nld1_off % NPKG_PROOF_ALIGN_8) != 0u64);
            }
            return Err(NpkgV3CoreError::Nld1BlobUnaligned);
        }
        if e.nld1_off < dir_end {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@[i as int].nld1_off < dir_end);
            }
            return Err(NpkgV3CoreError::Nld1BlobOverlapOrUnsorted);
        }
        if i > 0 && e.nld1_off < prev_end {
            #[cfg(verus_keep_ghost)]
            proof! {
                let a = (i - 1) as int;
                let b = i as int;
                assert(0 <= a < b < entries@.len());
                assert((entries@[a].nld1_off as int) + (entries@[a].nld1_len as int)
                    > (entries@[b].nld1_off as int));
            }
            return Err(NpkgV3CoreError::Nld1BlobOverlapOrUnsorted);
        }
        let end = match e.nld1_off.checked_add(e.nld1_len) {
            Some(v) => v,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((entries@[i as int].nld1_off as int) + (entries@[i as int].nld1_len as int) > u64::MAX as int);
                }
                return Err(NpkgV3CoreError::Nld1BlobOverflow);
            }
        };
        if end > pt_len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((entries@[i as int].nld1_off as int) + (entries@[i as int].nld1_len as int) > pt_len as int);
            }
            return Err(NpkgV3CoreError::Nld1BlobExceedsSection);
        }
        if e.stack_bound_bytes != sym_stack_bounds[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@[i as int].stack_bound_bytes != sym_stack_bounds@[i as int]);
            }
            return Err(NpkgV3CoreError::ProofStackBoundMismatch);
        }
        if e.isa_wire_id != sym_isa_wire_ids[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@[i as int].isa_wire_id != sym_isa_wire_ids@[i as int]);
            }
            return Err(NpkgV3CoreError::ProofIsaWireIdMismatch);
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            if i > 0 {
                assert(forall|a: int| #![trigger entries@[a]]
                    0 <= a < i ==>
                        (entries@[a].nld1_off as int) + (entries@[a].nld1_len as int)
                            <= (entries@[i as int].nld1_off as int));
            }
        }
        prev_end = end;
        i = i + 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_v3_bijection_every_symbol_covered_and_disjoint(
            pt_len,
            dir_end,
            entries@,
            sym_stack_bounds@,
            sym_isa_wire_ids@,
        );
    }

    Ok(prev_end)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi,
        hi <= buf@.len(),
    ensures
        res.is_ok() <==> spec_bytes_all_zero(buf@, lo as int, hi as int),
))]
fn check_v3_zero_gap(buf: &[u8], lo: usize, hi: usize) -> Result<(), NpkgV3CoreError> {
    let mut k: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= buf@.len(),
            spec_bytes_all_zero(buf@, lo as int, k as int),
        decreases hi - k,
    ))]
    while k < hi {
        if buf[k] != 0u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(lo <= k < hi && buf@[k as int] != 0u8);
            }
            return Err(NpkgV3CoreError::ProofPaddingTamper);
        }
        k = k + 1;
    }
    Ok(())
}

/// Verus-verified zero-padding gap checker over the entire `NPTB` proof-table section:
/// checks every inter-`NLD1` alignment gap `[prev_end, entries[i].nld1_off)` and the
/// trailing gap `[last_end, pt_bytes.len())` are identically `0x00`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pt_bytes@.len() <= u64::MAX as int,
        spec_npkg_v3_proof_spans_ordered(pt_bytes@.len() as u64, dir_end, entries@),
    ensures
        res.is_ok() ==> (
            spec_bytes_all_zero(pt_bytes@, dir_end as int, entries@[0].nld1_off as int)
            && (forall|k: int| #![trigger entries@[k]]
                0 <= k && k + 1 < entries@.len() ==>
                    spec_bytes_all_zero(
                        pt_bytes@,
                        (entries@[k].nld1_off as int) + (entries@[k].nld1_len as int),
                        entries@[k + 1].nld1_off as int,
                    ))
            && spec_bytes_all_zero(
                pt_bytes@,
                (entries@[entries@.len() - 1].nld1_off as int)
                    + (entries@[entries@.len() - 1].nld1_len as int),
                pt_bytes@.len() as int,
            )
        ),
))]
pub fn validate_npkg_v3_proof_table_zero_gaps(
    pt_bytes: &[u8],
    dir_end: u64,
    entries: &[NpkgV3ProofEntryGeom],
) -> Result<(), NpkgV3CoreError> {
    #[cfg(verus_keep_ghost)]
    let pt_len_usize: usize = pt_bytes.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pt_len_usize as int == pt_bytes@.len());
        assert(dir_end as int <= pt_len_usize as int);
    }
    let mut cursor: usize = dir_end as usize;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pt_len_usize == pt_bytes@.len(),
            pt_bytes@.len() <= u64::MAX as int,
            spec_npkg_v3_proof_spans_ordered(pt_bytes@.len() as u64, dir_end, entries@),
            0 <= i <= entries@.len(),
            cursor <= pt_bytes@.len(),
            i == 0 ==> cursor as int == dir_end as int,
            i > 0 ==> cursor as int
                == (entries@[i - 1].nld1_off as int) + (entries@[i - 1].nld1_len as int),
            i > 0 ==> spec_bytes_all_zero(pt_bytes@, dir_end as int, entries@[0].nld1_off as int),
            forall|k: int| #![trigger entries@[k]]
                0 <= k && k + 1 < i ==>
                    spec_bytes_all_zero(
                        pt_bytes@,
                        (entries@[k].nld1_off as int) + (entries@[k].nld1_len as int),
                        entries@[k + 1].nld1_off as int,
                    ),
        decreases entries@.len() - i,
    ))]
    while i < entries.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((entries@[i as int].nld1_off as int) + (entries@[i as int].nld1_len as int) <= pt_len_usize as int);
            if i == 0 {
                assert(dir_end as int <= entries@[0].nld1_off as int);
            } else {
                assert((entries@[i - 1].nld1_off as int) + (entries@[i - 1].nld1_len as int) <= entries@[i as int].nld1_off as int);
            }
        }
        let start = entries[i].nld1_off as usize;
        let len = entries[i].nld1_len as usize;
        check_v3_zero_gap(pt_bytes, cursor, start)?;
        cursor = start + len;
        i = i + 1;
    }

    check_v3_zero_gap(pt_bytes, cursor, pt_bytes.len())?;
    Ok(())
}

/// Verus-verified RISC-V 64 fat-slice bounds & 4-byte instruction alignment validator (`r[RV64-NPKG-01]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_riscv64_npkg_slice_valid(
            slice_off,
            slice_len,
            payload_len,
            entry_off,
            exec_len,
        ),
        match res {
            Ok(span) =>
                spec_riscv64_npkg_slice_valid(
                    slice_off,
                    slice_len,
                    payload_len,
                    entry_off,
                    exec_len,
                )
                && (span.slice_end as int) == (slice_off as int) + (slice_len as int)
                && (span.entry_abs_start as int) == (slice_off as int) + (entry_off as int)
                && (span.entry_abs_end as int)
                    == (slice_off as int) + (entry_off as int) + (exec_len as int),
            Err(_) => !spec_riscv64_npkg_slice_valid(
                slice_off,
                slice_len,
                payload_len,
                entry_off,
                exec_len,
            ),
        },
))]
pub fn validate_riscv64_npkg_slice_entry(
    slice_off: u64,
    slice_len: u64,
    payload_len: u64,
    entry_off: u64,
    exec_len: u64,
) -> Result<ValidatedNpkgSliceEntry, NpkgV3CoreError> {
    let span = match validate_npkg_v2_slice_entry(slice_off, slice_len, payload_len, entry_off, exec_len) {
        Ok(s) => s,
        Err(_) => return Err(NpkgV3CoreError::Riscv64SliceInvalid),
    };
    if exec_len == 0u64 || (entry_off % RISCV64_INST_ALIGN) != 0u64 || (exec_len % RISCV64_INST_ALIGN) != 0u64 {
        return Err(NpkgV3CoreError::Riscv64CodeMisaligned);
    }
    Ok(span)
}

/// Closed release key custody profile for `.npkg` v3 admission verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreNpkgCustodyProfile {
    Production,
    DevTestOnly,
}

/// Closed fail-closed error enum for [`verify_npkg_v3_custody_and_binding_counts`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgV3CustodyBindingError {
    LegacyContainerRetired,
    UnsupportedFutureVersion,
    DevKeyForbiddenInProduction,
    EmptyExecSymbols,
    InsufficientStatements,
    InsufficientCodeBindings,
}

/// Verus-verified `.npkg` v3 custody policy, legacy v1/v2 container refusal, and consumer
/// statement/code-binding cardinality completeness check.
///
/// Proves bidirectionally:
/// - `container_version == 3` (all legacy `< 3` and unknown `> 3` container versions rejected),
/// - `Production` custody unconditionally forbids dev-CI keys,
/// - `exec_symbol_count > 0`, `stmt_count >= exec_symbol_count`, and
///   `code_binding_count >= exec_symbol_count`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            container_version == NPKG_VERSION_V3
                && (custody == CoreNpkgCustodyProfile::Production ==> !is_dev_ci_key)
                && exec_symbol_count > 0
                && stmt_count >= exec_symbol_count
                && code_binding_count >= exec_symbol_count
        ),
        match res {
            Ok(()) =>
                container_version == NPKG_VERSION_V3
                    && (custody == CoreNpkgCustodyProfile::Production ==> !is_dev_ci_key)
                    && exec_symbol_count > 0
                    && stmt_count >= exec_symbol_count
                    && code_binding_count >= exec_symbol_count,
            Err(NpkgV3CustodyBindingError::LegacyContainerRetired) =>
                container_version < NPKG_VERSION_V3,
            Err(NpkgV3CustodyBindingError::UnsupportedFutureVersion) =>
                container_version > NPKG_VERSION_V3,
            Err(NpkgV3CustodyBindingError::DevKeyForbiddenInProduction) =>
                container_version == NPKG_VERSION_V3
                    && custody == CoreNpkgCustodyProfile::Production
                    && is_dev_ci_key,
            Err(NpkgV3CustodyBindingError::EmptyExecSymbols) =>
                container_version == NPKG_VERSION_V3
                    && (custody == CoreNpkgCustodyProfile::Production ==> !is_dev_ci_key)
                    && exec_symbol_count == 0,
            Err(NpkgV3CustodyBindingError::InsufficientStatements) =>
                container_version == NPKG_VERSION_V3
                    && (custody == CoreNpkgCustodyProfile::Production ==> !is_dev_ci_key)
                    && exec_symbol_count > 0
                    && stmt_count < exec_symbol_count,
            Err(NpkgV3CustodyBindingError::InsufficientCodeBindings) =>
                container_version == NPKG_VERSION_V3
                    && (custody == CoreNpkgCustodyProfile::Production ==> !is_dev_ci_key)
                    && exec_symbol_count > 0
                    && stmt_count >= exec_symbol_count
                    && code_binding_count < exec_symbol_count,
        },
))]
pub fn verify_npkg_v3_custody_and_binding_counts(
    container_version: u32,
    custody: CoreNpkgCustodyProfile,
    is_dev_ci_key: bool,
    exec_symbol_count: usize,
    stmt_count: usize,
    code_binding_count: usize,
) -> Result<(), NpkgV3CustodyBindingError> {
    if container_version < NPKG_VERSION_V3 {
        return Err(NpkgV3CustodyBindingError::LegacyContainerRetired);
    }
    if container_version > NPKG_VERSION_V3 {
        return Err(NpkgV3CustodyBindingError::UnsupportedFutureVersion);
    }
    if matches!(custody, CoreNpkgCustodyProfile::Production) && is_dev_ci_key {
        return Err(NpkgV3CustodyBindingError::DevKeyForbiddenInProduction);
    }
    if exec_symbol_count == 0 {
        return Err(NpkgV3CustodyBindingError::EmptyExecSymbols);
    }
    if stmt_count < exec_symbol_count {
        return Err(NpkgV3CustodyBindingError::InsufficientStatements);
    }
    if code_binding_count < exec_symbol_count {
        return Err(NpkgV3CustodyBindingError::InsufficientCodeBindings);
    }
    Ok(())
}

/// Verus-verified single executable container magic gate: accepts ONLY `.npkg` v3
/// (`NPKG\x03\x00\x00\x00`) and rejects retired `.nsto`, `.unpkg`, legacy `.npkg` v1/v2,
/// and any other container format fail-closed.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_npkg_v3_magic_ok(bytes@),
        match res {
            Ok(()) => spec_npkg_v3_magic_ok(bytes@),
            Err(NpkgV3CoreError::BadVersion) => bytes@.len() < 8,
            Err(NpkgV3CoreError::SecondaryContainerForbidden) =>
                bytes@.len() >= 8 && !spec_npkg_v3_magic_ok(bytes@),
            Err(_) => false,
        },
))]
pub fn validate_single_executable_container_magic(bytes: &[u8]) -> Result<(), NpkgV3CoreError> {
    if bytes.len() < 8usize {
        return Err(NpkgV3CoreError::BadVersion);
    }
    if bytes[0] != 0x4eu8
        || bytes[1] != 0x50u8
        || bytes[2] != 0x4bu8
        || bytes[3] != 0x47u8
        || bytes[4] != 3u8
        || bytes[5] != 0u8
        || bytes[6] != 0u8
        || bytes[7] != 0u8
    {
        return Err(NpkgV3CoreError::SecondaryContainerForbidden);
    }
    Ok(())
}

/// Verus-verified `NDEP\x01\x00\x00\x00` store-native / `.npkg` v3 dependency-table header parser:
/// proves exact magic, zero reserved bytes, `dep_count <= 64`, and exact whole-buffer consumption
/// `16 + dep_count * 64 == bytes.len()` (zero trailing bytes, zero `u64` overflow).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hdr) =>
                bytes@.len() >= NPKG_DEP_TABLE_HEADER_BYTES as int
                && spec_ndep_magic_ok(bytes@)
                && hdr.dep_count == spec_u32_le(bytes@, 8)
                && hdr.dep_count <= NPKG_MAX_DEPS
                && spec_u32_le(bytes@, 12) == 0u32
                && (hdr.total_bytes as int)
                    == (NPKG_DEP_TABLE_HEADER_BYTES as int)
                        + (hdr.dep_count as int) * (NPKG_DEP_RECORD_BYTES as int)
                && (hdr.total_bytes as int) == bytes@.len(),
            Err(_) => !(
                bytes@.len() >= NPKG_DEP_TABLE_HEADER_BYTES as int
                && spec_ndep_magic_ok(bytes@)
                && spec_u32_le(bytes@, 8) <= NPKG_MAX_DEPS
                && spec_u32_le(bytes@, 12) == 0u32
                && (NPKG_DEP_TABLE_HEADER_BYTES as int)
                    + (spec_u32_le(bytes@, 8) as int) * (NPKG_DEP_RECORD_BYTES as int)
                    == bytes@.len()
            ),
        },
))]
pub fn parse_npkg_v3_dep_table_header(
    bytes: &[u8],
) -> Result<ValidatedNpkgV3DepTableHeader, NpkgV3CoreError> {
    if bytes.len() < NPKG_DEP_TABLE_HEADER_BYTES as usize {
        return Err(NpkgV3CoreError::TruncatedDepTableHeader);
    }
    if bytes[0] != 0x4eu8
        || bytes[1] != 0x44u8
        || bytes[2] != 0x45u8
        || bytes[3] != 0x50u8
        || bytes[4] != 1u8
        || bytes[5] != 0u8
        || bytes[6] != 0u8
        || bytes[7] != 0u8
    {
        return Err(NpkgV3CoreError::BadDepTableMagic);
    }
    let dep_count = match read_u32_le(bytes, 8usize) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::TruncatedDepTableHeader),
    };
    let reserved = match read_u32_le(bytes, 12usize) {
        Some(v) => v,
        None => return Err(NpkgV3CoreError::TruncatedDepTableHeader),
    };
    if reserved != 0u32 {
        return Err(NpkgV3CoreError::NonZeroDepTableReserved);
    }
    if dep_count > NPKG_MAX_DEPS {
        return Err(NpkgV3CoreError::DepCountExceedsMax);
    }
    let total_bytes = NPKG_DEP_TABLE_HEADER_BYTES + (dep_count as u64) * NPKG_DEP_RECORD_BYTES;
    if total_bytes != bytes.len() as u64 {
        return Err(NpkgV3CoreError::DepTableLenMismatch);
    }
    Ok(ValidatedNpkgV3DepTableHeader {
        dep_count,
        total_bytes,
    })
}
