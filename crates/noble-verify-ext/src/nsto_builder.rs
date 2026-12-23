#![forbid(unsafe_code)]
//! Out-of-TCB deterministic `NSTO` v1 Store-Linked Artifact Builder.
//!
//! Moved out of the minimal verifier TCB (`noble-verify-core`) into `noble-verify-ext`
//! so only parsing, verification, and base-table hot-swap admission remain inside the TCB.

use alloc::{collections::BTreeSet, format, vec, vec::Vec};

use noble_pcc_elf_core::store_link_core::{
    align_up_16_u64, NSTO_A64_B_OPCODE_VAL, NSTO_A64_BRK0, NSTO_A64_IMM26_MAX_FWD, NSTO_A64_NOP,
    NSTO_DEP_RECORD_BYTES, NSTO_ENTRY_RECORD_BYTES, NSTO_HEADER_BYTES, NSTO_MAGIC, NSTO_MAX_DEPS,
    NSTO_MAX_ENTRIES, NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION, NSTO_X86_INT3,
    NSTO_X86_JMP_REL32_OPCODE, NSTO_X86_MAX_FWD_REL32,
};
use noble_verify_core::store_linked::{
    parse_and_verify_nsto, NstoDepRecord, NstoError, NstoErrorKind, NstoIsa, NSTO_MAX_FILE_BYTES,
};

/// Input specification for one exported entry when constructing an `NSTO` v1 binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoEntrySpec {
    pub contract_id: [u8; 32],
    pub body: Vec<u8>,
    pub stack_bound_bytes: u32,
    pub cap_mask: u64,
}

/// Deterministically builds a canonical `NSTO` v1 binary with 8-byte W^X entry
/// trampolines and 16-byte-aligned verified function bodies (zero unverified bytes).
pub fn build_nsto_bytes(
    isa: NstoIsa,
    deps: &[NstoDepRecord],
    entries: &[NstoEntrySpec],
) -> Result<Vec<u8>, NstoError> {
    if entries.is_empty() {
        return Err(NstoError::new(
            NstoErrorKind::ZeroEntries,
            "NSTO artifact must export at least 1 entry",
        ));
    }
    if entries.len() > NSTO_MAX_ENTRIES as usize {
        return Err(NstoError::new(
            NstoErrorKind::EntryCountExceedsMax,
            format!("entry count {} exceeds max {}", entries.len(), NSTO_MAX_ENTRIES),
        ));
    }
    if deps.len() > NSTO_MAX_DEPS as usize {
        return Err(NstoError::new(
            NstoErrorKind::DepCountExceedsMax,
            format!("dep count {} exceeds max {}", deps.len(), NSTO_MAX_DEPS),
        ));
    }

    let mut seen = BTreeSet::new();
    for (idx, e) in entries.iter().enumerate() {
        if !seen.insert(e.contract_id) {
            return Err(NstoError::new(
                NstoErrorKind::DuplicateContractId,
                format!("duplicate contract_id at input entry {idx}"),
            ));
        }
        if e.body.is_empty() {
            return Err(NstoError::new(
                NstoErrorKind::EmptyBody,
                format!("empty function body at input entry {idx}"),
            ));
        }
        if matches!(isa, NstoIsa::Aarch64Neon) && (e.body.len() % 4 != 0) {
            return Err(NstoError::new(
                NstoErrorKind::BadBodyAlignment,
                format!("AArch64 body at entry {idx} length {} is not 4-byte aligned", e.body.len()),
            ));
        }
    }

    let entry_count = entries.len() as u32;
    let dep_count = deps.len() as u32;
    let table_end_u64 = (NSTO_HEADER_BYTES as u64)
        + (dep_count as u64) * (NSTO_DEP_RECORD_BYTES as u64)
        + (entry_count as u64) * (NSTO_ENTRY_RECORD_BYTES as u64);
    let code_offset_u64 = align_up_16_u64(table_end_u64)
        .map_err(|e| NstoError::from_core(e, "code_offset align_up_16 failed"))?;
    let tramp_end_usize = (entry_count as usize) * (NSTO_TRAMPOLINE_STRIDE as usize);

    let mut code: Vec<u8> = vec![0u8; tramp_end_usize];
    let mut body_offsets: Vec<u32> = Vec::with_capacity(entries.len());

    for (idx, e) in entries.iter().enumerate() {
        let aligned_off = align_up_16_u64(code.len() as u64)
            .map_err(|err| NstoError::from_core(err, "body offset alignment overflow"))?;
        let aligned_usize = usize::try_from(aligned_off).map_err(|_| {
            NstoError::new(NstoErrorKind::LayoutOverflow, "aligned body offset exceeds usize")
        })?;
        let pad_len = aligned_usize - code.len();
        append_isa_padding(&mut code, isa, pad_len)?;

        let body_offset_u32 = u32::try_from(code.len()).map_err(|_| {
            NstoError::new(
                NstoErrorKind::TrampolineDisplacementOverflow,
                format!("body offset for entry {idx} exceeds u32"),
            )
        })?;
        let _body_len_u32 = u32::try_from(e.body.len()).map_err(|_| {
            NstoError::new(
                NstoErrorKind::BodyOutOfBounds,
                format!("body length for entry {idx} exceeds u32"),
            )
        })?;
        body_offsets.push(body_offset_u32);
        code.extend_from_slice(&e.body);
    }

    for (idx, &body_offset) in body_offsets.iter().enumerate() {
        let slot_off = idx * (NSTO_TRAMPOLINE_STRIDE as usize);
        match isa {
            NstoIsa::X86_64Baseline => {
                let next_rip = (slot_off as u64) + 5u64;
                let delta = (body_offset as u64)
                    .checked_sub(next_rip)
                    .ok_or_else(|| NstoError::new(NstoErrorKind::BuildInvalid, "x86 rel32 underflow"))?;
                if delta > NSTO_X86_MAX_FWD_REL32 {
                    return Err(NstoError::new(
                        NstoErrorKind::TrampolineDisplacementOverflow,
                        "x86 jmp rel32 exceeds i32::MAX",
                    ));
                }
                let rel32_bytes = (delta as u32).to_le_bytes();
                let tramp = [
                    NSTO_X86_JMP_REL32_OPCODE,
                    rel32_bytes[0],
                    rel32_bytes[1],
                    rel32_bytes[2],
                    rel32_bytes[3],
                    NSTO_X86_INT3,
                    NSTO_X86_INT3,
                    NSTO_X86_INT3,
                ];
                let dst = code.get_mut(slot_off..slot_off + 8).ok_or_else(|| {
                    NstoError::new(NstoErrorKind::TrampolineOutOfBounds, "trampoline slice OOB")
                })?;
                dst.copy_from_slice(&tramp);
            }
            NstoIsa::Aarch64Neon => {
                let delta = (body_offset as u64)
                    .checked_sub(slot_off as u64)
                    .ok_or_else(|| NstoError::new(NstoErrorKind::BuildInvalid, "a64 delta underflow"))?;
                if delta % 4 != 0 {
                    return Err(NstoError::new(
                        NstoErrorKind::BadBodyAlignment,
                        "AArch64 trampoline target not 4-byte aligned",
                    ));
                }
                let imm26 = delta / 4;
                if imm26 > NSTO_A64_IMM26_MAX_FWD as u64 {
                    return Err(NstoError::new(
                        NstoErrorKind::TrampolineDisplacementOverflow,
                        "AArch64 B imm26 exceeds max forward displacement",
                    ));
                }
                let b_word = (NSTO_A64_B_OPCODE_VAL | (imm26 as u32)).to_le_bytes();
                let brk_word = NSTO_A64_BRK0.to_le_bytes();
                let tramp = [
                    b_word[0], b_word[1], b_word[2], b_word[3],
                    brk_word[0], brk_word[1], brk_word[2], brk_word[3],
                ];
                let dst = code.get_mut(slot_off..slot_off + 8).ok_or_else(|| {
                    NstoError::new(NstoErrorKind::TrampolineOutOfBounds, "trampoline slice OOB")
                })?;
                dst.copy_from_slice(&tramp);
            }
        }
    }

    let code_len_u64 = code.len() as u64;
    let total_len_u64 = code_offset_u64
        .checked_add(code_len_u64)
        .ok_or_else(|| NstoError::new(NstoErrorKind::LayoutOverflow, "total_len overflow"))?;
    if total_len_u64 > NSTO_MAX_FILE_BYTES {
        return Err(NstoError::new(
            NstoErrorKind::FileTooLarge,
            format!("NSTO artifact length {total_len_u64} exceeds max {NSTO_MAX_FILE_BYTES}"),
        ));
    }
    let total_len_usize = usize::try_from(total_len_u64)
        .map_err(|_| NstoError::new(NstoErrorKind::LayoutOverflow, "total_len exceeds usize"))?;

    let mut out = Vec::with_capacity(total_len_usize);
    out.extend_from_slice(&NSTO_MAGIC);
    out.extend_from_slice(&NSTO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&isa.wire_id().to_le_bytes());
    out.extend_from_slice(&entry_count.to_le_bytes());
    out.extend_from_slice(&dep_count.to_le_bytes());
    out.extend_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
    out.extend_from_slice(&code_offset_u64.to_le_bytes());
    out.extend_from_slice(&code_len_u64.to_le_bytes());

    for dep in deps {
        out.extend_from_slice(&dep.dep_artifact_blake3);
        out.extend_from_slice(&dep.dep_abi_id);
    }

    for (idx, e) in entries.iter().enumerate() {
        let body_off = *body_offsets.get(idx).ok_or_else(|| {
            NstoError::new(NstoErrorKind::BuildInvalid, "missing computed body_offset")
        })?;
        let body_len = e.body.len() as u32;
        out.extend_from_slice(&e.contract_id);
        out.extend_from_slice(&(idx as u32).to_le_bytes());
        out.extend_from_slice(&body_off.to_le_bytes());
        out.extend_from_slice(&body_len.to_le_bytes());
        out.extend_from_slice(&e.stack_bound_bytes.to_le_bytes());
        out.extend_from_slice(&e.cap_mask.to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    }

    let pad_bytes = (code_offset_u64 - table_end_u64) as usize;
    out.resize(out.len() + pad_bytes, 0u8);
    out.extend_from_slice(&code);

    let _verified = parse_and_verify_nsto(&out)?;
    Ok(out)
}

fn append_isa_padding(buf: &mut Vec<u8>, isa: NstoIsa, count: usize) -> Result<(), NstoError> {
    if count == 0 {
        return Ok(());
    }
    match isa {
        NstoIsa::X86_64Baseline => {
            buf.resize(buf.len() + count, NSTO_X86_INT3);
            Ok(())
        }
        NstoIsa::Aarch64Neon => {
            if count % 4 != 0 {
                return Err(NstoError::new(
                    NstoErrorKind::BadBodyAlignment,
                    "AArch64 padding length must be a multiple of 4 bytes",
                ));
            }
            let nop_bytes = NSTO_A64_NOP.to_le_bytes();
            for _ in 0..(count / 4) {
                buf.extend_from_slice(&nop_bytes);
            }
            Ok(())
        }
    }
}
