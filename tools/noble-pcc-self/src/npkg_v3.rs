use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String, vec, vec::Vec};

use noble_pcc_elf_core::npkg_header_core::{NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES};
use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::{
    parse_and_verify_npkg_v3_proof_table_dir, verify_npkg_v3_exec_text_gaps,
    verify_npkg_v3_header_and_sections_from_bytes, NpkgV3ErrorKind, NpkgV3SymExecSpan,
    NPKG_V3_PROOF_ENTRY_GEOM_ZERO, NPKG_V3_SYMTAB_ENTRY_BYTES,
};
use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::{
    pcc_self_extract_v3_signing_inputs, pcc_self_parse_v3_sym_entry_core,
    pcc_self_verify_nfat_payload_core, pcc_self_verify_single_isa_payload_core,
    pcc_self_verify_v3_proof_entry_core,
};

use crate::auth::V3SigningInputs;
use crate::types::{
    deny, AdmitError, AdmitErrorKind, MinimalElfKind, MinimalFatLayout, MinimalIsaProfile,
};

#[derive(Clone, Debug)]
pub struct ParsedProofEntry<'a> {
    pub symbol_name: String,
    pub isa_profile: MinimalIsaProfile,
    pub spec_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub nld1_blake3: [u8; 32],
    pub target_root: String,
    pub rx_slice: &'a [u8],
    pub nld1_slice: &'a [u8],
}

#[derive(Clone, Debug)]
pub struct VerifiedV3Structure<'a> {
    pub signing_inputs: V3SigningInputs,
    pub proof_entries: Vec<ParsedProofEntry<'a>>,
}

fn map_v3_kind(k: NpkgV3ErrorKind) -> AdmitError {
    AdmitError::new(AdmitErrorKind::from_v3_kind(k), format!("{k:?}"))
}
fn utf8_str(b: &[u8]) -> Result<String, AdmitError> {
    core::str::from_utf8(b)
        .map(ToOwned::to_owned)
        .map_err(|_| AdmitError::new(AdmitErrorKind::StructuralInvalid, "bad UTF-8"))
}

pub fn verify_npkg_v3_structure<'a>(
    bytes: &'a [u8],
) -> Result<VerifiedV3Structure<'a>, AdmitError> {
    let w = verify_npkg_v3_header_and_sections_from_bytes(bytes).map_err(map_v3_kind)?;
    let spans = w.section_spans();
    let symtab = &bytes[spans[0].off..spans[0].off + spans[0].len];
    let exec_text = &bytes[spans[2].off..spans[2].off + spans[2].len];
    let payload = &bytes[spans[3].off..spans[3].off + spans[3].len];
    let proof_table = &bytes[spans[6].off..spans[6].off + spans[6].len];
    let is_exec = w.elf_kind_wire() == 0;
    let is_fat = w.is_fat_multi_isa();
    let elf_kind = if is_exec {
        MinimalElfKind::Exec
    } else {
        MinimalElfKind::Dyn
    };
    let layout = if is_fat {
        MinimalFatLayout::FatMultiIsa
    } else {
        MinimalFatLayout::SingleIsa
    };
    let signing_inputs = pcc_self_extract_v3_signing_inputs(
        bytes,
        w.proof_table_blake3(),
        layout,
        elf_kind,
        w.version(),
        w.verification_depth(),
    )
    .ok_or_else(|| {
        AdmitError::new(
            AdmitErrorKind::StructuralInvalid,
            "truncated header digests",
        )
    })?;

    let sym_count = w.symtab_count() as usize;
    let (mut syms, mut stack_bounds, mut isa_ids, mut sym_spans) = (
        Vec::with_capacity(sym_count),
        Vec::with_capacity(sym_count),
        Vec::with_capacity(sym_count),
        Vec::with_capacity(sym_count),
    );
    let (mut seen_single, mut seen_fat) = (BTreeSet::new(), BTreeSet::new());
    for idx in 0..sym_count {
        let e = &symtab[idx * NPKG_V3_SYMTAB_ENTRY_BYTES..(idx + 1) * NPKG_V3_SYMTAB_ENTRY_BYTES];
        let (name_len, isa_len, prof, exec_off, size_bytes, stack_bound) =
            pcc_self_parse_v3_sym_entry_core(
                e,
                w.total_file_len(),
                spans[2].off as u64,
                spans[2].len as u64,
                is_fat,
            )
            .map_err(|k| AdmitError::new(k, format!("symtab[{idx}]: {}", k.code())))?;
        let name = utf8_str(&e[..name_len])?;
        if is_fat {
            if !seen_fat.insert((name.clone(), utf8_str(&e[80..80 + isa_len])?)) {
                return deny(AdmitErrorKind::StructuralInvalid, "dup fat sym");
            }
        } else if syms.first().is_some_and(|&(_, _, _, p0)| prof != p0)
            || !seen_single.insert(name.clone())
        {
            return deny(AdmitErrorKind::StructuralInvalid, "mixed/dup sym");
        }
        stack_bounds.push(stack_bound);
        isa_ids.push(prof.wire_id());
        sym_spans.push(NpkgV3SymExecSpan {
            exec_off: exec_off as usize,
            exec_end: (exec_off as usize).saturating_add(size_bytes as usize),
            isa_wire_id: prof.wire_id(),
        });
        syms.push((name, exec_off, size_bytes, prof));
    }

    let mut sorted_spans = sym_spans.clone();
    sorted_spans.sort_by_key(|sp| (sp.exec_off, sp.exec_end));
    verify_npkg_v3_exec_text_gaps(exec_text, &sorted_spans).map_err(|e| match e {
        NpkgV3ErrorKind::ProofTampered => {
            AdmitError::new(AdmitErrorKind::RxGapUnverified, "unverified RX gap")
        }
        other => map_v3_kind(other),
    })?;
    let payload_res = if is_fat {
        pcc_self_verify_nfat_payload_core(payload, is_exec, exec_text, &sym_spans)
    } else {
        pcc_self_verify_single_isa_payload_core(payload, is_exec, syms[0].3.wire_id(), exec_text)
    };
    payload_res.map_err(|k| AdmitError::new(k, format!("payload binding: {}", k.code())))?;

    let (mut geoms, mut tr_lens) = (
        vec![NPKG_V3_PROOF_ENTRY_GEOM_ZERO; sym_count],
        vec![0; sym_count],
    );
    parse_and_verify_npkg_v3_proof_table_dir(
        proof_table,
        &stack_bounds,
        &isa_ids,
        &mut geoms,
        &mut tr_lens,
    )
    .map_err(map_v3_kind)?;

    let (hb, eb) = (
        NPKG_PROOF_TABLE_HEADER_BYTES as usize,
        NPKG_PROOF_ENTRY_BYTES as usize,
    );
    let mut proof_entries = Vec::with_capacity(sym_count);
    for (idx, (symbol_name, sym_off, sym_sz, isa_profile)) in syms.into_iter().enumerate() {
        let e = &proof_table[hb + idx * eb..hb + (idx + 1) * eb];
        let g = geoms[idx];
        let rx_slice = &exec_text[sym_off as usize..(sym_off + sym_sz) as usize];
        let nld1_slice = &proof_table[g.nld1_off as usize..(g.nld1_off + g.nld1_len) as usize];
        let (spec_id, artifact_blake3, nld1_blake3) = pcc_self_verify_v3_proof_entry_core(
            e,
            &signing_inputs.spec_id,
            &signing_inputs.contract_id,
            &signing_inputs.abi_id,
            rx_slice,
            nld1_slice,
        )
        .map_err(|k| AdmitError::new(k, format!("proof entry[{idx}]: {}", k.code())))?;
        let target_root = utf8_str(&e[192..192 + tr_lens[idx]])?;
        proof_entries.push(ParsedProofEntry {
            symbol_name,
            isa_profile,
            spec_id,
            artifact_blake3,
            nld1_blake3,
            target_root,
            rx_slice,
            nld1_slice,
        });
    }
    Ok(VerifiedV3Structure {
        signing_inputs,
        proof_entries,
    })
}
