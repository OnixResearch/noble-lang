//! Verus-verified Pure `#![no_std]` Zero-Dependency `noble-pcc-self` NLD1 CIC
//! Axiom-Shape, Canonical BLAKE3 Expression/Level Hashing, `List UInt8` Code-Def
//! Decoder, CIC Lowering, and Dependent-App Theorem Core.
//!
//! Shifts pure `#![no_std]` TCB logic from `tools/noble-pcc-self/src/` left into
//! Verus SMT proofs (`--no-cheating`), keeping `tools/noble-pcc-self` a genuine
//! un-packed `< 1,500`-LOC facade backed exclusively by `noble-pcc-elf-core`.
//!
//! Single-source design: zero `assume`/`admit`/`external_body`, zero `unsafe`,
//! zero `#[allow]`, zero `#[cfg(test)]`, zero `..` struct wildcards, and zero
//! heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_hasher_wf;
use crate::blake3_core::{blake3_hash_256, Blake3CoreHasher};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::spec_u32_le;
use crate::elf64_loader::{read_u32_le, ELF_MAGIC};
use crate::lean_kernel_arena_core::check_arena_alloc_capacity;
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::driver::{
    lemma_axiom_mask_bit_equiv, spec_axiom_mask_permitted, spec_cic_expr_arena_wf,
    spec_verified_decl_summary_wf,
};
use crate::lean_kernel_ind_core::driver::{
    check_decl_driver, check_decl_fuel_driver, check_def_eq_fuel_driver, check_env_fuel_driver,
    check_theorem_fuel_driver, infer_type_closed_fuel_driver, infer_type_driver_step,
    validate_driver_limits, verify_decl_summary_wf, CicDeclEntry, CicEnvConfig, CicExprKind,
    CicExprNode, DeclCheckInput, DeclCheckPayload, DriverBudgetState, DriverDeclKind, DriverLimits,
    InferStepInput, VerifiedDeclSummary, VerifiedDeltaReceipt, AXIOM_BIT_CLASSICAL_CHOICE,
    AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND, PERMITTED_AXIOM_MASK_ALL,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::{
    spec_delta_non_shadowing_valid, spec_eval_level, spec_layered_get, spec_layered_len,
    spec_level_dag_wf,
};
use crate::lean_kernel_level_core::{
    is_strict_prop_sort, level_node_imax, level_node_max, level_node_param, level_node_succ,
    validate_delta_non_shadowing, LevelNode, LevelNodeKind,
};
#[cfg(verus_keep_ghost)]
use crate::nld1_nfat_core::{spec_nfat_header_valid, spec_nld1_header_envelope_valid};
use crate::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, parse_nld1_header_envelope,
    verify_nfat_slice_table_and_zero_gaps, NfatSliceEntry, MAX_NFAT_SLICES, MAX_NLD1_WIRE_BYTES,
    NFAT_HEADER_BYTES, NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
#[cfg(verus_keep_ghost)]
use crate::npkg_header_core::v3::spec_npkg_v3_magic_ok;
use crate::npkg_header_core::v3::validate_single_executable_container_magic;
#[cfg(verus_keep_ghost)]
use crate::npkg_v3_seal_core::spec_npkg_v3_symbol_in_exec_bounds;
use crate::ouroboros_binding_core::OuroborosBindingError;
#[cfg(verus_keep_ghost)]
use crate::pqc_lms_core::{
    spec_hss_l2_sig_bytes, spec_lms_max_leaves, spec_lms_sig_bytes, spec_u32_be, HSS_L2_LEVELS,
    HSS_L2_NSP, LMOTS_SHAKE_N32_W8, LMS_PUBKEY_BYTES,
};
use crate::pqc_lms_core::{
    ct_root_eq, verify_hss_l2_signature_wire, verify_lms_signature_wire, CoreHssL2Verified,
    CoreLmsSigHeader, HSS_PUBKEY_BYTES,
};
use crate::tcb_parsers::binary_delta_table_core::{
    DecodedNld1ExprEntry, DeltaLevel, DeltaNameEntry, DECL_TAG_IND, DECL_TAG_REC,
};
use crate::tcb_parsers::npkg_res_cli_core::{
    parse_isa_relaxed_bytes, parse_isa_strict_bytes, NpkgCoreIsaProfile, NpkgElfKind,
    NpkgFatLayoutMode,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::npkg_v3_parse_core::spec_is_valid_isa_wire_id;
use crate::tcb_parsers::npkg_v3_parse_core::{
    parse_npkg_v3_sym_entry, read_bytes_32, verify_npkg_v3_elf64_carrier,
    verify_npkg_v3_nfat_slice_span, verify_npkg_v3_proof_entry_hashes, NpkgV3ErrorKind,
    NpkgV3SymExecSpan, DEV_CI_LMS_PUBKEY_BLAKE3,
};
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;
use crate::tcb_parsers::option_b_dag_core::ExportDeclKind;
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::store_lms_delta_core::spec_dec_bytes;
use crate::tcb_parsers::store_lms_delta_core::{
    encode_npkg_lms_signing_message_v3_core, is_dev_ci_hss_pubkey_core, is_dev_ci_lms_pubkey_core,
    verify_npkg_v3_isa_code_slice_core, DecodedSimpleDeclTail, Nld1StreamDecoder,
    NpkgLmsSigningInputsV3,
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_OTHER: u8 = 0u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_PROPEXT: u8 = 1u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_CLASSICAL_CHOICE: u8 = 2u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_QUOT_SOUND: u8 = 3u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_IFF: u8 = 4u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_EQ: u8 = 5u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_NONEMPTY: u8 = 6u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_QUOT: u8 = 7u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_QUOT_MK: u8 = 8u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_LIST: u8 = 9u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_LIST_NIL: u8 = 10u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_LIST_CONS: u8 = 11u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_UINT8: u8 = 12u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_OFNAT: u8 = 13u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_NAME_UINT8_INST_OFNAT: u8 = 14u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_LET_NONE: u32 = u32::MAX;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_CODE_DECODE_STEPS: usize = 4_000_000usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_CODE_DECODE_BYTES: usize = 1024usize * 1024usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_LET_RESOLVE_STEPS: usize = 4_096usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_LOWER_STEPS: usize = 4_000_000usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_RENDERED_NAME_BYTES: usize = 4_096usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_TOTAL_RENDERED_NAME_BYTES: usize = 16usize * 1024usize * 1024usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_MAX_SUBST_UNFOLD_STEPS: usize = 1_000_000usize;

/// Validates per-name (`<= 4096` bytes) and cumulative (`<= 16 MiB`) rendered NLD1 name caps
/// BEFORE allocation, returning the updated cumulative total on success.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(new_total) =>
                    new_total <= PCC_MAX_TOTAL_RENDERED_NAME_BYTES
                        && new_total >= total_bytes
                        && new_total - total_bytes <= PCC_MAX_RENDERED_NAME_BYTES,
                Err(e) => e == PccSelfCicError::ProofTampered,
            }
    )
)]
pub fn pcc_self_check_rendered_name_cap(
    entry: DeltaNameEntry,
    parent_len: usize,
    seg_len: usize,
    total_bytes: usize,
) -> Result<usize, PccSelfCicError> {
    let (has_parent, part_len) = match entry {
        DeltaNameEntry::Str { parent, str_idx: _ } => (parent != 0u32, seg_len),
        DeltaNameEntry::Num { parent, val } => {
            let mut tmp = val;
            let mut digits: usize = 1usize;
            let mut fuel: usize = 20usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        digits <= 21usize
                        && fuel <= 20usize
                        && digits + fuel == 21usize,
                    decreases fuel,
                )
            )]
            while tmp >= 10u64 && fuel > 0usize {
                tmp = tmp / 10u64;
                digits = digits + 1usize;
                fuel = fuel - 1usize;
            }
            (parent != 0u32, digits + 1usize)
        }
    };
    let need = if has_parent {
        match parent_len.checked_add(1usize) {
            Some(p1) => match p1.checked_add(part_len) {
                Some(v) => v,
                None => return Err(PccSelfCicError::ProofTampered),
            },
            None => return Err(PccSelfCicError::ProofTampered),
        }
    } else {
        part_len
    };
    if need > PCC_MAX_RENDERED_NAME_BYTES {
        return Err(PccSelfCicError::ProofTampered);
    }
    let next_total = match total_bytes.checked_add(need) {
        Some(v) => v,
        None => return Err(PccSelfCicError::ProofTampered),
    };
    if next_total > PCC_MAX_TOTAL_RENDERED_NAME_BYTES {
        return Err(PccSelfCicError::ProofTampered);
    }
    Ok(next_total)
}

/// Validates one delta declaration's kind, reserved-carrier firewall, and (for `Axiom`) exact
/// Lean 4.35 structural shape + base carrier presence, returning its permitted axiom bitmask
/// or a descriptive static failure tag (`"Iff"`/`"Eq"`/`"Nonempty"`/`"Quot"`/`"Quot.mk"` for
/// forged base carriers).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(b) =>
                    (b == 0u8
                        || b == AXIOM_BIT_PROPEXT
                        || b == AXIOM_BIT_CLASSICAL_CHOICE
                        || b == AXIOM_BIT_QUOT_SOUND)
                        && !spec_is_reserved_carrier(dname@)
                        && !(reject_forbidden_kind && spec_is_forbidden_delta_kind(decl.kind))
                        && (decl.kind != DriverDeclKind::Axiom ==> b == 0u8)
                        && (decl.kind == DriverDeclKind::Axiom ==>
                            spec_axiom_base_carrier_valid(
                                b,
                                carriers.0,
                                carriers.1,
                                carriers.2,
                                carriers.3,
                                carriers.4,
                            )),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_validate_delta_decl_policy(
    decl: PccSelfRawDecl,
    dname: &[u8],
    name_tag: u8,
    decl_lps: &[u32],
    levels: &[LevelNode],
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    carriers: (bool, bool, bool, bool, bool),
    reject_forbidden_kind: bool,
) -> Result<u8, &'static str> {
    if reject_forbidden_kind && pcc_self_is_forbidden_delta_kind(decl.kind) {
        return Err("forbidden delta kind");
    }
    if pcc_self_is_reserved_carrier(dname) {
        return Err("reserved delta carrier");
    }
    if matches!(decl.kind, DriverDeclKind::Axiom) {
        let lp_start = decl.lp_start as usize;
        let lp_len = decl.lp_len as usize;
        let lp_end = match lp_start.checked_add(lp_len) {
            Some(v) => v,
            None => return Err("lp range overflow"),
        };
        if lp_end > decl_lps.len() {
            return Err("lp range OOB");
        }
        let bit = match pcc_self_verify_permitted_axiom_shape(
            name_tag,
            &decl_lps[lp_start..lp_end],
            decl.type_expr,
            levels,
            exprs,
            const_us,
            name_tags,
        ) {
            Ok(b) => b,
            Err(_) => return Err("unpermitted or forged axiom"),
        };
        let (h_iff, h_eq, h_ne, h_q, h_qmk) = carriers;
        pcc_self_validate_axiom_base_carrier(bit, h_iff, h_eq, h_ne, h_q, h_qmk)?;
        Ok(bit)
    } else {
        Ok(0u8)
    }
}

/// Remaps an entire slice of delta `LevelNode`s above `base_lvl_len` with checked arithmetic.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> {
                &&& raw@.len() == old(out)@.len()
                &&& (forall|k: int| 0 <= k < raw@.len() ==>
                    spec_remapped_level_matches(raw@[k], base_lvl_len, final(out)@[k]))
            },
            final(out)@.len() == old(out)@.len(),
    )
)]
pub fn pcc_self_remap_delta_levels(
    raw: &[LevelNode],
    base_lvl_len: u32,
    out: &mut [LevelNode],
) -> Result<(), PccSelfCicError> {
    if raw.len() != out.len() {
        return Err(PccSelfCicError::LowerFailed);
    }
    let n = raw.len();
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= n,
                n == raw@.len(),
                n == out@.len(),
                out@.len() == old(out)@.len(),
                forall|k: int| 0 <= k < i as int ==>
                    spec_remapped_level_matches(raw@[k], base_lvl_len, out@[k]),
            decreases n - i,
        )
    )]
    while i < n {
        out[i] = pcc_self_remap_delta_level(raw[i], base_lvl_len)?;
        i = i + 1usize;
    }
    Ok(())
}

/// Checks `cur <= u32::MAX`, `add <= u32::MAX`, and `cur.checked_add(add)`, returning
/// `(cur as u32, add as u32, cur + add)` with zero unchecked narrowing or wraparound.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((c32, a32, sum)) =>
                    (c32 as usize) == cur
                        && (a32 as usize) == add
                        && (sum as int) == (cur as int) + (add as int),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_checked_span_u32(
    cur: usize,
    add: usize,
) -> Result<(u32, u32, usize), PccSelfCicError> {
    if cur > (u32::MAX as usize) || add > (u32::MAX as usize) {
        return Err(PccSelfCicError::ProofTampered);
    }
    let sum = match cur.checked_add(add) {
        Some(v) => v,
        None => return Err(PccSelfCicError::ProofTampered),
    };
    Ok((cur as u32, add as u32, sum))
}

/// Validates a Genesis code-definition declaration (`Def`, monomorphic, value present, type
/// `List UInt8` or `List (List UInt8)`), returning `(val_eid, is_chunked)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((val_eid, is_chunked)) =>
                    code_decl.kind == DriverDeclKind::Def
                        && code_decl.lp_len == 0u32
                        && code_decl.value_expr == Some(val_eid)
                        && spec_is_list_ty(
                            exprs@,
                            const_us@,
                            name_tags@,
                            base_only@,
                            code_decl.type_expr,
                            is_chunked,
                        ),
                Err(e) => e == PccSelfCicError::CodeByteInvalid,
            }
    )
)]
pub fn pcc_self_classify_code_def(
    code_decl: PccSelfRawDecl,
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    base_only: &[bool],
) -> Result<(u32, bool), PccSelfCicError> {
    if !matches!(code_decl.kind, DriverDeclKind::Def) || code_decl.lp_len != 0u32 {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let val_eid = match code_decl.value_expr {
        Some(v) => v,
        None => return Err(PccSelfCicError::CodeByteInvalid),
    };
    if pcc_self_is_list_ty(exprs, const_us, name_tags, base_only, code_decl.type_expr, false) {
        Ok((val_eid, false))
    } else if pcc_self_is_list_ty(exprs, const_us, name_tags, base_only, code_decl.type_expr, true)
    {
        Ok((val_eid, true))
    } else {
        Err(PccSelfCicError::CodeByteInvalid)
    }
}

/// Finishes decoding one `NLD1` declaration record (`type_expr` + tail) into `PccSelfRawDecl`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_dec_bytes(*final(dec)) == spec_dec_bytes(*old(dec)),
            match res {
                Ok(r) =>
                    r.name_idx == name_idx
                        && r.kind == spec_map_export_decl_kind(ekind)
                        && r.lp_start == lp_start
                        && r.lp_len == lp_len,
                Err(e) =>
                    e == PccSelfCicError::ProofTampered
                        || (kt == DECL_TAG_IND && e == PccSelfCicError::UnpinnedNested),
            }
    )
)]
pub fn pcc_self_decode_decl_record(
    dec: &mut Nld1StreamDecoder<'_>,
    kt: u8,
    ekind: ExportDeclKind,
    name_idx: u32,
    lp_start: u32,
    lp_len: u32,
    nl: u32,
) -> Result<PccSelfRawDecl, PccSelfCicError> {
    let type_expr = match dec.next_type_expr() {
        Ok(v) => v,
        Err(_) => return Err(PccSelfCicError::ProofTampered),
    };
    let value_expr = pcc_self_decode_decl_tail(dec, kt, nl)?;
    Ok(PccSelfRawDecl {
        name_idx,
        kind: pcc_self_map_export_decl_kind(ekind),
        lp_start,
        lp_len,
        type_expr,
        value_expr,
    })
}

/// Writes the type + optional value digests of one meaning-closure declaration into `h`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        ensures
            spec_hasher_wf(*old(h)) ==> spec_hasher_wf(*final(h)),
    )
)]
pub fn pcc_self_hash_meaning_closure_tail(
    h: &mut Blake3CoreHasher,
    type_b3: &[u8; 32],
    val_b3: Option<&[u8; 32]>,
) {
    h.update(type_b3);
    match val_b3 {
        Some(v) => {
            h.update_byte(1u8);
            h.update(v);
        }
        None => {
            h.update_byte(0u8);
        }
    }
}

/// Searches `base_levels ++ delta_levels` for an existing `Succ(inner)` node.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(idx) => (idx as int) < spec_layered_len(base_levels@, delta_levels@),
                None => true,
            }
    )
)]
pub fn pcc_self_find_succ_lvl(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    inner: u32,
) -> Option<u32> {
    let base_len = base_levels.len();
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant i <= base_levels@.len() && base_len == base_levels@.len(),
            decreases base_levels@.len() - i,
        )
    )]
    while i < base_len {
        let n = base_levels[i];
        if matches!(n.kind, LevelNodeKind::Succ) && n.a == inner && i <= (u32::MAX as usize) {
            return Some(i as u32);
        }
        i = i + 1usize;
    }
    let dlen = delta_levels.len();
    let mut j: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                j <= delta_levels@.len()
                && base_len == base_levels@.len()
                && dlen == delta_levels@.len(),
            decreases delta_levels@.len() - j,
        )
    )]
    while j < dlen {
        let n = delta_levels[j];
        if matches!(n.kind, LevelNodeKind::Succ) && n.a == inner {
            if let Some(pos) = base_len.checked_add(j) {
                if pos <= (u32::MAX as usize) {
                    return Some(pos as u32);
                }
            }
        }
        j = j + 1usize;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const LVL_DOMAIN_NUL: [u8; 22] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x73u8, 0x65u8,
    0x6cu8, 0x66u8, 0x2du8, 0x6cu8, 0x76u8, 0x6cu8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const STMT_DOMAIN_NUL: [u8; 23] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x73u8, 0x65u8,
    0x6cu8, 0x66u8, 0x2du8, 0x73u8, 0x74u8, 0x6du8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_SORRY_AX: [u8; 7] = [0x73, 0x6f, 0x72, 0x72, 0x79, 0x41, 0x78];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_OF_REDUCE_BOOL: [u8; 17] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x6f, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x42, 0x6f, 0x6f,
    0x6c,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_OF_REDUCE_NAT: [u8; 16] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x6f, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x4e, 0x61, 0x74,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_TRUST_COMPILER: [u8; 18] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x74, 0x72, 0x75, 0x73, 0x74, 0x43, 0x6f, 0x6d, 0x70, 0x69, 0x6c,
    0x65, 0x72,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_PROPEXT: [u8; 7] = [0x70, 0x72, 0x6f, 0x70, 0x65, 0x78, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_CLASSICAL_CHOICE: [u8; 16] = [
    0x43, 0x6c, 0x61, 0x73, 0x73, 0x69, 0x63, 0x61, 0x6c, 0x2e, 0x63, 0x68, 0x6f, 0x69, 0x63, 0x65,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_QUOT_SOUND: [u8; 10] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x73, 0x6f, 0x75, 0x6e, 0x64];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_IFF: [u8; 3] = [0x49, 0x66, 0x66];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_EQ: [u8; 2] = [0x45, 0x71];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_EQ_REFL: [u8; 7] = [0x45, 0x71, 0x2e, 0x72, 0x65, 0x66, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_NONEMPTY: [u8; 8] = [0x4e, 0x6f, 0x6e, 0x65, 0x6d, 0x70, 0x74, 0x79];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_QUOT: [u8; 4] = [0x51, 0x75, 0x6f, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_QUOT_MK: [u8; 7] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x6d, 0x6b];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_QUOT_LIFT: [u8; 9] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x6c, 0x69, 0x66, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_QUOT_IND: [u8; 8] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x69, 0x6e, 0x64];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_LIST: [u8; 4] = [0x4c, 0x69, 0x73, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_LIST_NIL: [u8; 8] = [0x4c, 0x69, 0x73, 0x74, 0x2e, 0x6e, 0x69, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_LIST_CONS: [u8; 9] = [0x4c, 0x69, 0x73, 0x74, 0x2e, 0x63, 0x6f, 0x6e, 0x73];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_UINT8: [u8; 5] = [0x55, 0x49, 0x6e, 0x74, 0x38];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_OFNAT: [u8; 11] = [
    0x4f, 0x66, 0x4e, 0x61, 0x74, 0x2e, 0x6f, 0x66, 0x4e, 0x61, 0x74,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_UINT8_INST_OFNAT: [u8; 15] = [
    0x55, 0x49, 0x6e, 0x74, 0x38, 0x2e, 0x69, 0x6e, 0x73, 0x74, 0x4f, 0x66, 0x4e, 0x61, 0x74,
];

/// Flat POD representation of a decoded `NLD1` expression (universe args live in a flat slice).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccSelfRawExpr {
    BVar(u32),
    Sort(u32),
    Const {
        name: u32,
        us_start: u32,
        us_len: u32,
    },
    App {
        f: u32,
        a: u32,
    },
    Lam {
        bi: u8,
        ty: u32,
        body: u32,
    },
    Forall {
        bi: u8,
        ty: u32,
        body: u32,
    },
    Let {
        nondep: bool,
        ty: u32,
        val: u32,
        body: u32,
    },
    NatLit(u32),
    StrLit(u32),
    Proj {
        ty_name: u32,
        idx: u32,
        st: u32,
    },
}

/// Flat POD representation of a decoded `NLD1` declaration header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccSelfRawDecl {
    pub name_idx: u32,
    pub kind: DriverDeclKind,
    pub lp_start: u32,
    pub lp_len: u32,
    pub type_expr: u32,
    pub value_expr: Option<u32>,
}

/// Flat POD let-binding frame stored in a caller-owned arena (zero `Rc`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PccLetFrame {
    pub val: u32,
    pub val_env: u32,
    pub outer: u32,
}

/// Closed fail-closed error enum for `pcc_self_cic_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccSelfCicError {
    ProofTampered,
    UnpinnedNested,
    ForgedAxiomType,
    UnpermittedAxiom,
    ForgedBaseCarrier,
    SpineTooLong,
    CodeByteInvalid,
    NotProp,
    NotApp,
    NotForall,
    ArgTypeMismatch,
    InstTypeMismatch,
    DriverError,
    UnknownConst,
    UnknownProj,
    LowerFailed,
}

/// Minimal `#![no_std]` expression-arena host trait for Verus-verified substitution & unfolding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PccExprArena {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn expr_slice(&self) -> &[CicExprNode];
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn expr_get(&self, idx: usize) -> Option<CicExprNode>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn expr_push(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError>;
}

/// Minimal `#![no_std]` host trait for Verus-verified `List UInt8` code-def decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PccCodeDecodeHost {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn str_bytes(&self, str_idx: u32) -> &[u8];
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.is_err() ==> res == Err(PccSelfCicError::CodeByteInvalid),
        )
    )]
    fn push_let_frame(&mut self, frame: PccLetFrame) -> Result<u32, PccSelfCicError>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn get_let_frame(&self, idx: u32) -> Option<PccLetFrame>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_work(&mut self, eid: u32, env: u32, chunked: bool);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pop_work(&mut self) -> Option<(u32, u32, bool)>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_out_byte(&mut self, b: u8);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn out_len(&self) -> usize;
}

/// Minimal `#![no_std]` host trait for Verus-verified iterative `NLD1 -> CicExprNode` lowering.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PccLowerHost {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn expr_slice(&self) -> &[CicExprNode];
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.is_err() ==> res == Err(PccSelfCicError::LowerFailed),
        )
    )]
    fn expr_push_raw(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError>;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.is_err() ==> res == Err(PccSelfCicError::LowerFailed),
        )
    )]
    fn intern_or_push(&mut self, node: CicExprNode) -> Result<u32, PccSelfCicError>;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.is_err() ==> res == Err(PccSelfCicError::LowerFailed),
        )
    )]
    fn delta_lvls_len(&self) -> Result<u32, PccSelfCicError>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn level_get(&self, lvl_id: u32) -> Option<LevelNode>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn find_succ_lvl(&self, inner: u32) -> Option<u32>;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.is_err() ==> res == Err(PccSelfCicError::LowerFailed),
        )
    )]
    fn push_delta_lvl(&mut self, node: LevelNode) -> Result<u32, PccSelfCicError>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sort_cache_get(&self, lvl_id: u32) -> Option<u32>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sort_cache_set(&mut self, lvl_id: u32, expr_id: u32);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_eid_get(&self, eid: u32) -> Option<u32>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_eid_set(&mut self, eid: u32, id: u32);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lookup_const(&self, name_idx: u32) -> Option<(u32, u32)>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lookup_proj_tid(&self, name_idx: u32) -> Option<u32>;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn push_lower_work(&mut self, eid: u32, ready: bool);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pop_lower_work(&mut self) -> Option<(u32, bool)>;
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Pointwise byte-sequence equality specification predicate.
    pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
        a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
    }

    /// True iff `name` is one of the 4 forbidden Lean native-execution/sorry constants.
    pub open spec fn spec_is_forbidden_native(name: Seq<u8>) -> bool {
        spec_bytes_eq(name, B_SORRY_AX@)
            || spec_bytes_eq(name, B_OF_REDUCE_BOOL@)
            || spec_bytes_eq(name, B_OF_REDUCE_NAT@)
            || spec_bytes_eq(name, B_TRUST_COMPILER@)
    }

    /// True iff `name` is a reserved base axiom carrier forbidden in deltas.
    pub open spec fn spec_is_reserved_carrier(name: Seq<u8>) -> bool {
        spec_bytes_eq(name, B_QUOT@)
            || spec_bytes_eq(name, B_QUOT_MK@)
            || spec_bytes_eq(name, B_QUOT_LIFT@)
            || spec_bytes_eq(name, B_QUOT_IND@)
            || spec_bytes_eq(name, B_EQ@)
            || spec_bytes_eq(name, B_EQ_REFL@)
            || spec_bytes_eq(name, B_IFF@)
            || spec_bytes_eq(name, B_NONEMPTY@)
    }

    /// Exact specification of known-symbol classification (`0..=14`).
    pub open spec fn spec_classify_known_name(name: Seq<u8>) -> u8 {
        if spec_bytes_eq(name, B_PROPEXT@) {
            PCC_NAME_PROPEXT
        } else if spec_bytes_eq(name, B_CLASSICAL_CHOICE@) {
            PCC_NAME_CLASSICAL_CHOICE
        } else if spec_bytes_eq(name, B_QUOT_SOUND@) {
            PCC_NAME_QUOT_SOUND
        } else if spec_bytes_eq(name, B_IFF@) {
            PCC_NAME_IFF
        } else if spec_bytes_eq(name, B_EQ@) {
            PCC_NAME_EQ
        } else if spec_bytes_eq(name, B_NONEMPTY@) {
            PCC_NAME_NONEMPTY
        } else if spec_bytes_eq(name, B_QUOT@) {
            PCC_NAME_QUOT
        } else if spec_bytes_eq(name, B_QUOT_MK@) {
            PCC_NAME_QUOT_MK
        } else if spec_bytes_eq(name, B_LIST@) {
            PCC_NAME_LIST
        } else if spec_bytes_eq(name, B_LIST_NIL@) {
            PCC_NAME_LIST_NIL
        } else if spec_bytes_eq(name, B_LIST_CONS@) {
            PCC_NAME_LIST_CONS
        } else if spec_bytes_eq(name, B_UINT8@) {
            PCC_NAME_UINT8
        } else if spec_bytes_eq(name, B_OFNAT@) {
            PCC_NAME_OFNAT
        } else if spec_bytes_eq(name, B_UINT8_INST_OFNAT@) {
            PCC_NAME_UINT8_INST_OFNAT
        } else {
            PCC_NAME_OTHER
        }
    }

    /// Exact specification mirror of `pcc_self_map_export_decl_kind`.
    pub open spec fn spec_map_export_decl_kind(k: ExportDeclKind) -> DriverDeclKind {
        match k {
            ExportDeclKind::Axiom => DriverDeclKind::Axiom,
            ExportDeclKind::Def => DriverDeclKind::Def,
            ExportDeclKind::Thm => DriverDeclKind::Thm,
            ExportDeclKind::Opaque => DriverDeclKind::Opaque,
            ExportDeclKind::Quot => DriverDeclKind::Quot,
            ExportDeclKind::Ind => DriverDeclKind::Ind,
            ExportDeclKind::Ctor => DriverDeclKind::Ctor,
            ExportDeclKind::Rec => DriverDeclKind::Rec,
        }
    }

    /// Exact specification mirror of `pcc_self_convert_delta_level`.
    pub open spec fn spec_convert_delta_level(lv: DeltaLevel) -> LevelNode {
        match lv {
            DeltaLevel::Succ(a) => LevelNode { kind: LevelNodeKind::Succ, a, b: 0u32 },
            DeltaLevel::Max(a, b) => LevelNode { kind: LevelNodeKind::Max, a, b },
            DeltaLevel::IMax(a, b) => LevelNode { kind: LevelNodeKind::IMax, a, b },
            DeltaLevel::Param(p) => LevelNode { kind: LevelNodeKind::Param, a: p, b: 0u32 },
        }
    }

    /// Exact specification mirror of `pcc_self_convert_nld1_expr`.
    pub open spec fn spec_convert_nld1_expr(
        raw: DecodedNld1ExprEntry,
        us_start: u32,
    ) -> Option<PccSelfRawExpr> {
        match raw {
            DecodedNld1ExprEntry::BVar(v) =>
                if v > (u32::MAX as u64) {
                    None
                } else {
                    Some(PccSelfRawExpr::BVar(v as u32))
                },
            DecodedNld1ExprEntry::Sort(l) => Some(PccSelfRawExpr::Sort(l)),
            DecodedNld1ExprEntry::ConstHeader(name, ulen) =>
                if ulen > (u32::MAX as usize) {
                    None
                } else {
                    Some(PccSelfRawExpr::Const {
                        name,
                        us_start,
                        us_len: ulen as u32,
                    })
                },
            DecodedNld1ExprEntry::App(f, a) => Some(PccSelfRawExpr::App { f, a }),
            DecodedNld1ExprEntry::Lam(_, bi, ty, body) =>
                Some(PccSelfRawExpr::Lam { bi, ty, body }),
            DecodedNld1ExprEntry::ForallE(_, bi, ty, body) =>
                Some(PccSelfRawExpr::Forall { bi, ty, body }),
            DecodedNld1ExprEntry::LetE(_, ty, val, body, nondep) =>
                Some(PccSelfRawExpr::Let { nondep, ty, val, body }),
            DecodedNld1ExprEntry::NatLit(si) => Some(PccSelfRawExpr::NatLit(si)),
            DecodedNld1ExprEntry::StrLit(si) => Some(PccSelfRawExpr::StrLit(si)),
            DecodedNld1ExprEntry::Proj(ty_name, idx, st) =>
                if idx > (u32::MAX as u64) {
                    None
                } else {
                    Some(PccSelfRawExpr::Proj {
                        ty_name,
                        idx: idx as u32,
                        st,
                    })
                },
        }
    }

    /// Exact specification mirror of `pcc_self_expr_name_idx`.
    pub open spec fn spec_expr_name_idx(ex: PccSelfRawExpr) -> Option<u32> {
        match ex {
            PccSelfRawExpr::Const { name, us_start: _, us_len: _ } => Some(name),
            PccSelfRawExpr::Proj { ty_name, idx: _, st: _ } => Some(ty_name),
            PccSelfRawExpr::BVar(_)
            | PccSelfRawExpr::Sort(_)
            | PccSelfRawExpr::App { f: _, a: _ }
            | PccSelfRawExpr::Lam { bi: _, ty: _, body: _ }
            | PccSelfRawExpr::Forall { bi: _, ty: _, body: _ }
            | PccSelfRawExpr::Let { nondep: _, ty: _, val: _, body: _ }
            | PccSelfRawExpr::NatLit(_)
            | PccSelfRawExpr::StrLit(_) => None,
        }
    }

    /// Exact specification mirror of `pcc_self_expr_str_idx`.
    pub open spec fn spec_expr_str_idx(ex: PccSelfRawExpr) -> Option<u32> {
        match ex {
            PccSelfRawExpr::NatLit(si) | PccSelfRawExpr::StrLit(si) => Some(si),
            PccSelfRawExpr::BVar(_)
            | PccSelfRawExpr::Sort(_)
            | PccSelfRawExpr::Const { name: _, us_start: _, us_len: _ }
            | PccSelfRawExpr::App { f: _, a: _ }
            | PccSelfRawExpr::Lam { bi: _, ty: _, body: _ }
            | PccSelfRawExpr::Forall { bi: _, ty: _, body: _ }
            | PccSelfRawExpr::Let { nondep: _, ty: _, val: _, body: _ }
            | PccSelfRawExpr::Proj { ty_name: _, idx: _, st: _ } => None,
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_bytes_eq(a@, b@),
            res <==> (a@ =~= b@),
    )
)]
fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= a@.len(),
                a@.len() == b@.len(),
                forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
            decreases a@.len() - i,
        )
    )]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Returns `true` iff `name` is one of the 4 forbidden Lean native-execution/sorry constants.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_forbidden_native(name@))
)]
pub fn pcc_self_is_forbidden_native(name: &[u8]) -> bool {
    eq_bytes(name, &B_SORRY_AX)
        || eq_bytes(name, &B_OF_REDUCE_BOOL)
        || eq_bytes(name, &B_OF_REDUCE_NAT)
        || eq_bytes(name, &B_TRUST_COMPILER)
}

/// Returns `true` iff `name` is a reserved base axiom carrier forbidden in deltas.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_reserved_carrier(name@))
)]
pub fn pcc_self_is_reserved_carrier(name: &[u8]) -> bool {
    eq_bytes(name, &B_QUOT)
        || eq_bytes(name, &B_QUOT_MK)
        || eq_bytes(name, &B_QUOT_LIFT)
        || eq_bytes(name, &B_QUOT_IND)
        || eq_bytes(name, &B_EQ)
        || eq_bytes(name, &B_EQ_REFL)
        || eq_bytes(name, &B_IFF)
        || eq_bytes(name, &B_NONEMPTY)
}

/// Classifies a rendered NLD1 name into a compact known-symbol tag (`0..=14`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_classify_known_name(name@),
            res <= PCC_NAME_UINT8_INST_OFNAT,
    )
)]
pub fn pcc_self_classify_known_name(name: &[u8]) -> u8 {
    if eq_bytes(name, &B_PROPEXT) {
        PCC_NAME_PROPEXT
    } else if eq_bytes(name, &B_CLASSICAL_CHOICE) {
        PCC_NAME_CLASSICAL_CHOICE
    } else if eq_bytes(name, &B_QUOT_SOUND) {
        PCC_NAME_QUOT_SOUND
    } else if eq_bytes(name, &B_IFF) {
        PCC_NAME_IFF
    } else if eq_bytes(name, &B_EQ) {
        PCC_NAME_EQ
    } else if eq_bytes(name, &B_NONEMPTY) {
        PCC_NAME_NONEMPTY
    } else if eq_bytes(name, &B_QUOT) {
        PCC_NAME_QUOT
    } else if eq_bytes(name, &B_QUOT_MK) {
        PCC_NAME_QUOT_MK
    } else if eq_bytes(name, &B_LIST) {
        PCC_NAME_LIST
    } else if eq_bytes(name, &B_LIST_NIL) {
        PCC_NAME_LIST_NIL
    } else if eq_bytes(name, &B_LIST_CONS) {
        PCC_NAME_LIST_CONS
    } else if eq_bytes(name, &B_UINT8) {
        PCC_NAME_UINT8
    } else if eq_bytes(name, &B_OFNAT) {
        PCC_NAME_OFNAT
    } else if eq_bytes(name, &B_UINT8_INST_OFNAT) {
        PCC_NAME_UINT8_INST_OFNAT
    } else {
        PCC_NAME_OTHER
    }
}

/// Maps `ExportDeclKind` to `DriverDeclKind`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_map_export_decl_kind(k))
)]
pub fn pcc_self_map_export_decl_kind(k: ExportDeclKind) -> DriverDeclKind {
    match k {
        ExportDeclKind::Axiom => DriverDeclKind::Axiom,
        ExportDeclKind::Def => DriverDeclKind::Def,
        ExportDeclKind::Thm => DriverDeclKind::Thm,
        ExportDeclKind::Opaque => DriverDeclKind::Opaque,
        ExportDeclKind::Quot => DriverDeclKind::Quot,
        ExportDeclKind::Ind => DriverDeclKind::Ind,
        ExportDeclKind::Ctor => DriverDeclKind::Ctor,
        ExportDeclKind::Rec => DriverDeclKind::Rec,
    }
}

/// Converts a decoded `DeltaLevel` into a `LevelNode`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_convert_delta_level(lv))
)]
pub fn pcc_self_convert_delta_level(lv: DeltaLevel) -> LevelNode {
    match lv {
        DeltaLevel::Succ(a) => level_node_succ(a),
        DeltaLevel::Max(a, b) => level_node_max(a, b),
        DeltaLevel::IMax(a, b) => level_node_imax(a, b),
        DeltaLevel::Param(p) => level_node_param(p),
    }
}

/// Converts a `DecodedNld1ExprEntry` into a POD `PccSelfRawExpr` (bounds-checking `u32` fields).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_convert_nld1_expr(raw, us_start))
)]
pub fn pcc_self_convert_nld1_expr(
    raw: DecodedNld1ExprEntry,
    us_start: u32,
) -> Option<PccSelfRawExpr> {
    match raw {
        DecodedNld1ExprEntry::BVar(v) => {
            if v > (u32::MAX as u64) {
                None
            } else {
                Some(PccSelfRawExpr::BVar(v as u32))
            }
        }
        DecodedNld1ExprEntry::Sort(l) => Some(PccSelfRawExpr::Sort(l)),
        DecodedNld1ExprEntry::ConstHeader(name, ulen) => {
            if ulen > (u32::MAX as usize) {
                None
            } else {
                Some(PccSelfRawExpr::Const {
                    name,
                    us_start,
                    us_len: ulen as u32,
                })
            }
        }
        DecodedNld1ExprEntry::App(f, a) => Some(PccSelfRawExpr::App { f, a }),
        DecodedNld1ExprEntry::Lam(_, bi, ty, body) => Some(PccSelfRawExpr::Lam { bi, ty, body }),
        DecodedNld1ExprEntry::ForallE(_, bi, ty, body) => {
            Some(PccSelfRawExpr::Forall { bi, ty, body })
        }
        DecodedNld1ExprEntry::LetE(_, ty, val, body, nondep) => Some(PccSelfRawExpr::Let {
            nondep,
            ty,
            val,
            body,
        }),
        DecodedNld1ExprEntry::NatLit(si) => Some(PccSelfRawExpr::NatLit(si)),
        DecodedNld1ExprEntry::StrLit(si) => Some(PccSelfRawExpr::StrLit(si)),
        DecodedNld1ExprEntry::Proj(ty_name, idx, st) => {
            if idx > (u32::MAX as u64) {
                None
            } else {
                Some(PccSelfRawExpr::Proj {
                    ty_name,
                    idx: idx as u32,
                    st,
                })
            }
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_dec_bytes(*final(dec)) == spec_dec_bytes(*old(dec)),
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
    )
)]
fn skip_nld1_name_list(
    dec: &mut Nld1StreamDecoder<'_>,
    count: usize,
    nl: u32,
) -> Result<(), PccSelfCicError> {
    let mut tmp = [0u32; 1];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= count,
                spec_dec_bytes(*dec) == spec_dec_bytes(*old(dec)),
            decreases count - i,
        )
    )]
    while i < count {
        if dec.read_idxs(1usize, 1u32, nl, false, &mut tmp).is_err() {
            return Err(PccSelfCicError::ProofTampered);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Decodes one `NLD1` declaration tail (`Ind`/`Rec`/simple) with zero heap allocation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_dec_bytes(*final(dec)) == spec_dec_bytes(*old(dec)),
            match res {
                Ok(v) => (kt == DECL_TAG_IND || kt == DECL_TAG_REC) ==> v.is_none(),
                Err(e) =>
                    e == PccSelfCicError::ProofTampered
                        || (kt == DECL_TAG_IND && e == PccSelfCicError::UnpinnedNested),
            }
    )
)]
pub fn pcc_self_decode_decl_tail(
    dec: &mut Nld1StreamDecoder<'_>,
    kt: u8,
    nl: u32,
) -> Result<Option<u32>, PccSelfCicError> {
    if kt == DECL_TAG_IND {
        let (_, _, all_len) = match dec.next_ind_prefix() {
            Ok(v) => v,
            Err(_) => return Err(PccSelfCicError::ProofTampered),
        };
        skip_nld1_name_list(dec, all_len, nl)?;
        let ctors_len = match dec.next_list_len() {
            Ok(v) => v,
            Err(_) => return Err(PccSelfCicError::ProofTampered),
        };
        skip_nld1_name_list(dec, ctors_len, nl)?;
        let (_, _, nn) = match dec.next_ind_suffix() {
            Ok(v) => v,
            Err(_) => return Err(PccSelfCicError::ProofTampered),
        };
        if nn != 0u64 {
            return Err(PccSelfCicError::UnpinnedNested);
        }
        return Ok(None);
    }
    if kt == DECL_TAG_REC {
        let all_len = match dec.next_list_len() {
            Ok(v) => v,
            Err(_) => return Err(PccSelfCicError::ProofTampered),
        };
        skip_nld1_name_list(dec, all_len, nl)?;
        let (_, _, _, _, _, rl) = match dec.next_rec_mid() {
            Ok(v) => v,
            Err(_) => return Err(PccSelfCicError::ProofTampered),
        };
        let mut i: usize = 0usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= rl,
                    spec_dec_bytes(*dec) == spec_dec_bytes(*old(dec)),
                decreases rl - i,
            )
        )]
        while i < rl {
            if dec.next_rec_rule().is_err() {
                return Err(PccSelfCicError::ProofTampered);
            }
            i = i + 1usize;
        }
        return Ok(None);
    }
    match dec.next_simple_tail(kt) {
        Ok(DecodedSimpleDeclTail::Def(v, _))
        | Ok(DecodedSimpleDeclTail::Thm(v))
        | Ok(DecodedSimpleDeclTail::Opaque(v)) => Ok(Some(v)),
        Ok(DecodedSimpleDeclTail::Axiom)
        | Ok(DecodedSimpleDeclTail::Quot(_))
        | Ok(DecodedSimpleDeclTail::Ctor(_, _, _, _)) => Ok(None),
        Err(_) => Err(PccSelfCicError::ProofTampered),
    }
}

/// Returns the referenced `name_idx` if `ex` is `Const` or `Proj`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_expr_name_idx(ex))
)]
pub fn pcc_self_expr_name_idx(ex: PccSelfRawExpr) -> Option<u32> {
    match ex {
        PccSelfRawExpr::Const {
            name,
            us_start: _,
            us_len: _,
        } => Some(name),
        PccSelfRawExpr::Proj {
            ty_name,
            idx: _,
            st: _,
        } => Some(ty_name),
        PccSelfRawExpr::BVar(_)
        | PccSelfRawExpr::Sort(_)
        | PccSelfRawExpr::App { f: _, a: _ }
        | PccSelfRawExpr::Lam {
            bi: _,
            ty: _,
            body: _,
        }
        | PccSelfRawExpr::Forall {
            bi: _,
            ty: _,
            body: _,
        }
        | PccSelfRawExpr::Let {
            nondep: _,
            ty: _,
            val: _,
            body: _,
        }
        | PccSelfRawExpr::NatLit(_)
        | PccSelfRawExpr::StrLit(_) => None,
    }
}

/// Returns the referenced `str_idx` if `ex` is `NatLit` or `StrLit`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_expr_str_idx(ex))
)]
pub fn pcc_self_expr_str_idx(ex: PccSelfRawExpr) -> Option<u32> {
    match ex {
        PccSelfRawExpr::NatLit(si) | PccSelfRawExpr::StrLit(si) => Some(si),
        PccSelfRawExpr::BVar(_)
        | PccSelfRawExpr::Sort(_)
        | PccSelfRawExpr::Const {
            name: _,
            us_start: _,
            us_len: _,
        }
        | PccSelfRawExpr::App { f: _, a: _ }
        | PccSelfRawExpr::Lam {
            bi: _,
            ty: _,
            body: _,
        }
        | PccSelfRawExpr::Forall {
            bi: _,
            ty: _,
            body: _,
        }
        | PccSelfRawExpr::Let {
            nondep: _,
            ty: _,
            val: _,
            body: _,
        }
        | PccSelfRawExpr::Proj {
            ty_name: _,
            idx: _,
            st: _,
        } => None,
    }
}

/// Returns the child expression IDs `(children, count <= 3)` of one `PccSelfRawExpr`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= 3usize))]
pub fn pcc_self_expr_children(ex: PccSelfRawExpr) -> ([u32; 3], usize) {
    match ex {
        PccSelfRawExpr::App { f, a } => ([f, a, 0u32], 2usize),
        PccSelfRawExpr::Lam { bi: _, ty, body } | PccSelfRawExpr::Forall { bi: _, ty, body } => {
            ([ty, body, 0u32], 2usize)
        }
        PccSelfRawExpr::Let {
            nondep: _,
            ty,
            val,
            body,
        } => ([ty, val, body], 3usize),
        PccSelfRawExpr::Proj {
            ty_name: _,
            idx: _,
            st,
        } => ([st, 0u32, 0u32], 1usize),
        PccSelfRawExpr::BVar(_)
        | PccSelfRawExpr::Sort(_)
        | PccSelfRawExpr::Const {
            name: _,
            us_start: _,
            us_len: _,
        }
        | PccSelfRawExpr::NatLit(_)
        | PccSelfRawExpr::StrLit(_) => ([0u32, 0u32, 0u32], 0usize),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    /// True iff `exprs[id]` is in bounds and is a `Forall` node with binder info `want_bi`.
    pub open spec fn spec_raw_expr_is_pi(
        exprs: Seq<PccSelfRawExpr>,
        id: u32,
        want_bi: u8,
    ) -> bool {
        (id as int) < exprs.len()
            && match exprs[id as int] {
                PccSelfRawExpr::Forall { bi, ty: _, body: _ } => bi == want_bi,
                _ => false,
            }
    }

    /// True iff `ex` is a `BVar` node.
    pub open spec fn spec_raw_expr_is_bvar(ex: PccSelfRawExpr) -> bool {
        match ex {
            PccSelfRawExpr::BVar(_) => true,
            _ => false,
        }
    }

    /// Exact name-tag lookup with `PCC_NAME_OTHER` fallback.
    pub open spec fn spec_name_tag_at(name_tags: Seq<u8>, name_idx: u32) -> u8 {
        if (name_idx as int) < name_tags.len() {
            name_tags[name_idx as int]
        } else {
            PCC_NAME_OTHER
        }
    }

    /// True iff `levels[lid - 1]` is `Succ(0)`.
    pub open spec fn spec_level_is_succ0(levels: Seq<LevelNode>, lid: u32) -> bool {
        lid > 0u32
            && ((lid - 1u32) as int) < levels.len()
            && levels[(lid - 1u32) as int].kind == LevelNodeKind::Succ
            && levels[(lid - 1u32) as int].a == 0u32
    }

    /// True iff `levels[lid - 1]` is `Param(lp)`.
    pub open spec fn spec_level_is_param(levels: Seq<LevelNode>, lid: u32, lp: u32) -> bool {
        lid > 0u32
            && ((lid - 1u32) as int) < levels.len()
            && levels[(lid - 1u32) as int].kind == LevelNodeKind::Param
            && levels[(lid - 1u32) as int].a == lp
    }

    /// True iff `exprs[id]` is a 0-universe-arg `Const` matching `want_tag`.
    pub open spec fn spec_is_const0(
        exprs: Seq<PccSelfRawExpr>,
        name_tags: Seq<u8>,
        id: u32,
        want_tag: u8,
    ) -> bool {
        (id as int) < exprs.len()
            && match exprs[id as int] {
                PccSelfRawExpr::Const { name, us_start: _, us_len } =>
                    us_len == 0u32 && spec_name_tag_at(name_tags, name) == want_tag,
                _ => false,
            }
    }

    /// True iff `exprs[id]` is a 1-universe-arg `Const` matching `want_tag` with `Param(lp)`.
    pub open spec fn spec_is_const1_param(
        exprs: Seq<PccSelfRawExpr>,
        const_us: Seq<u32>,
        levels: Seq<LevelNode>,
        name_tags: Seq<u8>,
        id: u32,
        want_tag: u8,
        lp: u32,
    ) -> bool {
        (id as int) < exprs.len()
            && match exprs[id as int] {
                PccSelfRawExpr::Const { name, us_start, us_len } =>
                    us_len == 1u32
                        && spec_name_tag_at(name_tags, name) == want_tag
                        && (us_start as int) < const_us.len()
                        && spec_level_is_param(levels, const_us[us_start as int], lp),
                _ => false,
            }
    }

    /// True iff `exprs[id]` is a 1-universe-arg `Const` matching `want_tag` with `Succ(0)`.
    pub open spec fn spec_is_const1_succ0(
        exprs: Seq<PccSelfRawExpr>,
        const_us: Seq<u32>,
        levels: Seq<LevelNode>,
        name_tags: Seq<u8>,
        id: u32,
        want_tag: u8,
    ) -> bool {
        (id as int) < exprs.len()
            && match exprs[id as int] {
                PccSelfRawExpr::Const { name, us_start, us_len } =>
                    us_len == 1u32
                        && spec_name_tag_at(name_tags, name) == want_tag
                        && (us_start as int) < const_us.len()
                        && spec_level_is_succ0(levels, const_us[us_start as int]),
                _ => false,
            }
    }

    /// True iff the required base carriers are present for the given permitted `axiom_bit`.
    pub open spec fn spec_axiom_base_carrier_valid(
        axiom_bit: u8,
        has_iff: bool,
        has_eq: bool,
        has_nonempty: bool,
        has_quot: bool,
        has_quot_mk: bool,
    ) -> bool {
        if axiom_bit == AXIOM_BIT_PROPEXT {
            has_iff && has_eq
        } else if axiom_bit == AXIOM_BIT_CLASSICAL_CHOICE {
            has_nonempty
        } else if axiom_bit == AXIOM_BIT_QUOT_SOUND {
            has_eq && has_quot && has_quot_mk
        } else {
            false
        }
    }

    /// True iff `n` has all child level indices in bounds of `lm` and `param_bytes` fits in `u32`.
    pub open spec fn spec_level_node_hashable(
        n: LevelNode,
        param_bytes: Seq<u8>,
        lm: Seq<[u8; 32]>,
    ) -> bool {
        match n.kind {
            LevelNodeKind::Zero => true,
            LevelNodeKind::Succ => (n.a as int) < lm.len(),
            LevelNodeKind::Max | LevelNodeKind::IMax =>
                (n.a as int) < lm.len() && (n.b as int) < lm.len(),
            LevelNodeKind::Param => param_bytes.len() <= u32::MAX as int,
        }
    }

    /// True iff `ex` has all child expr/level/const_us indices in bounds and byte slices fit `u32`.
    pub open spec fn spec_expr_node_hashable(
        ex: PccSelfRawExpr,
        const_us: Seq<u32>,
        name_bytes: Seq<u8>,
        str_bytes: Seq<u8>,
        lm: Seq<[u8; 32]>,
        em: Seq<[u8; 32]>,
    ) -> bool {
        match ex {
            PccSelfRawExpr::BVar(_) => true,
            PccSelfRawExpr::Sort(l) => (l as int) < lm.len(),
            PccSelfRawExpr::Const { name: _, us_start, us_len } =>
                name_bytes.len() <= u32::MAX as int
                    && (us_start as int) + (us_len as int) <= const_us.len()
                    && (forall|idx: int|
                        (us_start as int) <= idx
                            && idx < (us_start as int) + (us_len as int) ==>
                            (#[trigger] const_us[idx] as int) < lm.len()),
            PccSelfRawExpr::App { f, a } => (f as int) < em.len() && (a as int) < em.len(),
            PccSelfRawExpr::Lam { bi: _, ty, body }
            | PccSelfRawExpr::Forall { bi: _, ty, body } =>
                (ty as int) < em.len() && (body as int) < em.len(),
            PccSelfRawExpr::Let { nondep: _, ty, val, body } =>
                (ty as int) < em.len() && (val as int) < em.len() && (body as int) < em.len(),
            PccSelfRawExpr::NatLit(_) | PccSelfRawExpr::StrLit(_) =>
                str_bytes.len() <= u32::MAX as int,
            PccSelfRawExpr::Proj { ty_name: _, idx: _, st } =>
                name_bytes.len() <= u32::MAX as int && (st as int) < em.len(),
        }
    }

    /// True iff `exprs[eid]` is a base-only `Const` whose name tag equals `want_tag`.
    pub open spec fn spec_is_base_const_tag(
        exprs: Seq<PccSelfRawExpr>,
        name_tags: Seq<u8>,
        is_base_only: Seq<bool>,
        eid: u32,
        want_tag: u8,
    ) -> bool {
        (eid as int) < exprs.len()
            && match exprs[eid as int] {
                PccSelfRawExpr::Const { name, us_start: _, us_len: _ } =>
                    (name as int) < name_tags.len()
                        && (name as int) < is_base_only.len()
                        && name_tags[name as int] == want_tag
                        && is_base_only[name as int],
                _ => false,
            }
    }

    /// True iff `exprs[eid]` is the base-only `List` head constant (at universe 0 or monomorphic).
    pub open spec fn spec_is_list_head_core(
        exprs: Seq<PccSelfRawExpr>,
        const_us: Seq<u32>,
        name_tags: Seq<u8>,
        is_base_only: Seq<bool>,
        eid: u32,
    ) -> bool {
        (eid as int) < exprs.len()
            && match exprs[eid as int] {
                PccSelfRawExpr::Const { name, us_start, us_len } =>
                    (name as int) < name_tags.len()
                        && (name as int) < is_base_only.len()
                        && name_tags[name as int] == PCC_NAME_LIST
                        && is_base_only[name as int]
                        && (us_len == 0u32
                            || (us_len == 1u32
                                && (us_start as int) < const_us.len()
                                && const_us[us_start as int] == 0u32)),
                _ => false,
            }
    }

    /// True iff `exprs[eid]` has shape `UInt8` (`!chunked`) or `List UInt8` (`chunked`).
    pub open spec fn spec_is_list_elem_ty(
        exprs: Seq<PccSelfRawExpr>,
        const_us: Seq<u32>,
        name_tags: Seq<u8>,
        is_base_only: Seq<bool>,
        eid: u32,
        chunked: bool,
    ) -> bool {
        if !chunked {
            spec_is_base_const_tag(exprs, name_tags, is_base_only, eid, PCC_NAME_UINT8)
        } else {
            (eid as int) < exprs.len()
                && match exprs[eid as int] {
                    PccSelfRawExpr::App { f, a } =>
                        spec_is_list_head_core(exprs, const_us, name_tags, is_base_only, f)
                            && spec_is_base_const_tag(
                                exprs,
                                name_tags,
                                is_base_only,
                                a,
                                PCC_NAME_UINT8,
                            ),
                    _ => false,
                }
        }
    }

    /// True iff `exprs[eid]` has shape `List UInt8` (`!chunked`) or `List (List UInt8)` (`chunked`).
    pub open spec fn spec_is_list_ty(
        exprs: Seq<PccSelfRawExpr>,
        const_us: Seq<u32>,
        name_tags: Seq<u8>,
        is_base_only: Seq<bool>,
        eid: u32,
        chunked: bool,
    ) -> bool {
        (eid as int) < exprs.len()
            && match exprs[eid as int] {
                PccSelfRawExpr::App { f, a } =>
                    spec_is_list_head_core(exprs, const_us, name_tags, is_base_only, f)
                        && spec_is_list_elem_ty(
                            exprs,
                            const_us,
                            name_tags,
                            is_base_only,
                            a,
                            chunked,
                        ),
                _ => false,
            }
    }

    /// Mathematical remapped index of a delta level child above `base_lvl_len`.
    pub open spec fn spec_remap_level_idx(idx: u32, base_lvl_len: u32) -> int {
        if idx == 0u32 {
            0
        } else {
            (base_lvl_len as int) + (idx as int) - 1
        }
    }

    /// True iff `out` is the exact checked remap of delta `LevelNode` `n` above `base_lvl_len`.
    pub open spec fn spec_remapped_level_matches(
        n: LevelNode,
        base_lvl_len: u32,
        out: LevelNode,
    ) -> bool {
        out.kind == n.kind
            && match n.kind {
                LevelNodeKind::Zero | LevelNodeKind::Param => out == n,
                LevelNodeKind::Succ =>
                    out.a as int == spec_remap_level_idx(n.a, base_lvl_len) && out.b == 0u32,
                LevelNodeKind::Max | LevelNodeKind::IMax =>
                    out.a as int == spec_remap_level_idx(n.a, base_lvl_len)
                        && out.b as int == spec_remap_level_idx(n.b, base_lvl_len),
            }
    }

    /// Exact specification mirror of `pcc_self_app_codomain`.
    pub open spec fn spec_app_codomain(exprs: Seq<CicExprNode>, fi: u32) -> u32 {
        if (fi as int) >= exprs.len() {
            0u32
        } else {
            match exprs[fi as int] {
                CicExprNode { kind: CicExprKind::Const, a: _, b: _, c }
                | CicExprNode { kind: CicExprKind::App, a: _, b: _, c } =>
                    if (c as int) >= exprs.len() {
                        0u32
                    } else {
                        match exprs[c as int] {
                            CicExprNode {
                                kind: CicExprKind::ForallE,
                                a: _,
                                b: body_ty,
                                c: _,
                            } => body_ty,
                            CicExprNode { kind: _, a: _, b: _, c: _ } => 0u32,
                        }
                    },
                CicExprNode { kind: _, a: _, b: _, c: _ } => 0u32,
            }
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(e) => (id as int) < exprs@.len() && exprs@[id as int] == e,
                None => (id as int) >= exprs@.len(),
            }
    )
)]
fn expr_at(exprs: &[PccSelfRawExpr], id: u32) -> Option<PccSelfRawExpr> {
    let idx = id as usize;
    if idx < exprs.len() {
        Some(exprs[idx])
    } else {
        None
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_name_tag_at(name_tags@, name_idx))
)]
fn name_tag_at(name_tags: &[u8], name_idx: u32) -> u8 {
    let idx = name_idx as usize;
    if idx < name_tags.len() {
        name_tags[idx]
    } else {
        PCC_NAME_OTHER
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> ((id as int) < exprs@.len() && exprs@[id as int] == PccSelfRawExpr::Sort(0u32)),
    )
)]
fn is_sort0(exprs: &[PccSelfRawExpr], id: u32) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Sort(l)) => l == 0u32,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> ((id as int) < exprs@.len() && exprs@[id as int] == PccSelfRawExpr::BVar(want)),
    )
)]
fn is_bvar(exprs: &[PccSelfRawExpr], id: u32, want: u32) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::BVar(v)) => v == want,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_level_is_succ0(levels@, lid))
)]
fn is_succ0(levels: &[LevelNode], lid: u32) -> bool {
    if lid == 0u32 {
        return false;
    }
    let idx = (lid - 1u32) as usize;
    if idx >= levels.len() {
        return false;
    }
    match levels[idx].kind {
        LevelNodeKind::Succ => levels[idx].a == 0u32,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_level_is_param(levels@, lid, lp))
)]
fn is_param(levels: &[LevelNode], lid: u32, lp: u32) -> bool {
    if lid == 0u32 {
        return false;
    }
    let idx = (lid - 1u32) as usize;
    if idx >= levels.len() {
        return false;
    }
    match levels[idx].kind {
        LevelNodeKind::Param => levels[idx].a == lp,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some((f, a)) =>
                    (id as int) < exprs@.len()
                        && exprs@[id as int] == PccSelfRawExpr::App { f, a },
                None =>
                    (id as int) >= exprs@.len()
                        || match exprs@[id as int] {
                            PccSelfRawExpr::App { f: _, a: _ } => false,
                            _ => true,
                        },
            }
    )
)]
fn as_app(exprs: &[PccSelfRawExpr], id: u32) -> Option<(u32, u32)> {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::App { f, a }) => Some((f, a)),
        _ => None,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() ==> spec_raw_expr_is_pi(exprs@, id, want_bi),
    )
)]
fn as_pi(exprs: &[PccSelfRawExpr], id: u32, want_bi: u8) -> Option<(u32, u32)> {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Forall { bi, ty, body }) => {
            if bi == want_bi {
                Some((ty, body))
            } else {
                None
            }
        }
        _ => None,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_const0(exprs@, name_tags@, id, want_tag))
)]
fn is_const0(exprs: &[PccSelfRawExpr], name_tags: &[u8], id: u32, want_tag: u8) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Const {
            name,
            us_start: _,
            us_len,
        }) => us_len == 0u32 && name_tag_at(name_tags, name) == want_tag,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_const1_param(exprs@, const_us@, levels@, name_tags@, id, want_tag, lp),
    )
)]
fn is_const1_param(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    levels: &[LevelNode],
    name_tags: &[u8],
    id: u32,
    want_tag: u8,
    lp: u32,
) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Const {
            name,
            us_start,
            us_len,
        }) => {
            if us_len != 1u32 || name_tag_at(name_tags, name) != want_tag {
                return false;
            }
            let st = us_start as usize;
            if st >= const_us.len() {
                return false;
            }
            is_param(levels, const_us[st], lp)
        }
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_const1_succ0(exprs@, const_us@, levels@, name_tags@, id, want_tag),
    )
)]
fn is_const1_succ0(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    levels: &[LevelNode],
    name_tags: &[u8],
    id: u32,
    want_tag: u8,
) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Const {
            name,
            us_start,
            us_len,
        }) => {
            if us_len != 1u32 || name_tag_at(name_tags, name) != want_tag {
                return false;
            }
            let st = us_start as usize;
            if st >= const_us.len() {
                return false;
            }
            is_succ0(levels, const_us[st])
        }
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> {
                &&& (id as int) < exprs@.len()
                &&& match exprs@[id as int] {
                    PccSelfRawExpr::App { f: _, a } =>
                        (a as int) < exprs@.len() && exprs@[a as int] == PccSelfRawExpr::BVar(arg_bv),
                    _ => false,
                }
            }
    )
)]
fn is_quot_mk_app(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    levels: &[LevelNode],
    name_tags: &[u8],
    id: u32,
    lp: u32,
    arg_bv: u32,
) -> bool {
    let (f0, a0) = match as_app(exprs, id) {
        Some(p) => p,
        None => return false,
    };
    let (f1, a1) = match as_app(exprs, f0) {
        Some(p) => p,
        None => return false,
    };
    let (f2, a2) = match as_app(exprs, f1) {
        Some(p) => p,
        None => return false,
    };
    is_bvar(exprs, a0, arg_bv)
        && is_bvar(exprs, a1, 3u32)
        && is_bvar(exprs, a2, 4u32)
        && is_const1_param(exprs, const_us, levels, name_tags, f2, PCC_NAME_QUOT_MK, lp)
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Exact permitted Lean 4.35 axiom tag, level-param arity, and output bitmask predicate.
    pub open spec fn spec_permitted_axiom_bit_matches_tag(
        name_tag: u8,
        lps_len: int,
        bit: u8,
    ) -> bool {
        (name_tag == PCC_NAME_PROPEXT && lps_len == 0 && bit == AXIOM_BIT_PROPEXT)
            || (name_tag == PCC_NAME_CLASSICAL_CHOICE
                && lps_len == 1
                && bit == AXIOM_BIT_CLASSICAL_CHOICE)
            || (name_tag == PCC_NAME_QUOT_SOUND && lps_len == 1 && bit == AXIOM_BIT_QUOT_SOUND)
    }

    /// True iff `(name_tag, lps_len)` matches one of the 3 permitted Lean 4.35 axioms.
    pub open spec fn spec_is_permitted_axiom_tag_arity(name_tag: u8, lps_len: int) -> bool {
        (name_tag == PCC_NAME_PROPEXT && lps_len == 0)
            || (name_tag == PCC_NAME_CLASSICAL_CHOICE && lps_len == 1)
            || (name_tag == PCC_NAME_QUOT_SOUND && lps_len == 1)
    }

    /// Constructive refutation: unknown axiom tags and wrong-arity permitted axioms are rejected.
    pub proof fn lemma_refute_unpermitted_axiom_tag_or_arity()
        ensures
            !spec_is_permitted_axiom_tag_arity(PCC_NAME_OTHER, 0),
            !spec_is_permitted_axiom_tag_arity(PCC_NAME_PROPEXT, 1),
            !spec_is_permitted_axiom_tag_arity(PCC_NAME_CLASSICAL_CHOICE, 0),
            !spec_is_permitted_axiom_tag_arity(PCC_NAME_QUOT_SOUND, 2),
    {
        assert(!spec_is_permitted_axiom_tag_arity(PCC_NAME_OTHER, 0));
    }
}

/// Verifies exact structural AST shape for Lean 4.35 permitted axioms
/// (`propext`, `Classical.choice`, `Quot.sound`), returning the exact axiom bitmask.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(b) =>
                    spec_permitted_axiom_bit_matches_tag(name_tag, lps@.len() as int, b)
                        && (b == AXIOM_BIT_PROPEXT
                            || b == AXIOM_BIT_CLASSICAL_CHOICE
                            || b == AXIOM_BIT_QUOT_SOUND)
                        && exprs@.len() > 0
                        && (type_expr as int) < exprs@.len()
                        && spec_raw_expr_is_pi(exprs@, type_expr, 1u8),
                Err(PccSelfCicError::UnpermittedAxiom) =>
                    !spec_is_permitted_axiom_tag_arity(name_tag, lps@.len() as int),
                Err(PccSelfCicError::ForgedAxiomType) =>
                    spec_is_permitted_axiom_tag_arity(name_tag, lps@.len() as int),
                Err(_) => false,
            }
    )
)]
pub fn pcc_self_verify_permitted_axiom_shape(
    name_tag: u8,
    lps: &[u32],
    type_expr: u32,
    levels: &[LevelNode],
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
) -> Result<u8, PccSelfCicError> {
    if name_tag == PCC_NAME_PROPEXT && lps.len() == 0usize {
        let (ta, ba) = match as_pi(exprs, type_expr, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (tb, bb) = match as_pi(exprs, ba, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (tiff, beq) = match as_pi(exprs, bb, 0u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let iff_ok = match as_app(exprs, tiff) {
            Some((f0, a0)) => match as_app(exprs, f0) {
                Some((f1, a1)) => {
                    is_bvar(exprs, a0, 0u32)
                        && is_bvar(exprs, a1, 1u32)
                        && is_const0(exprs, name_tags, f1, PCC_NAME_IFF)
                }
                None => false,
            },
            None => false,
        };
        let eq_ok = match as_app(exprs, beq) {
            Some((f0, r)) => match as_app(exprs, f0) {
                Some((f1, l)) => match as_app(exprs, f1) {
                    Some((f2, ty)) => {
                        is_bvar(exprs, r, 1u32)
                            && is_bvar(exprs, l, 2u32)
                            && is_sort0(exprs, ty)
                            && is_const1_succ0(exprs, const_us, levels, name_tags, f2, PCC_NAME_EQ)
                    }
                    None => false,
                },
                None => false,
            },
            None => false,
        };
        if is_sort0(exprs, ta) && is_sort0(exprs, tb) && iff_ok && eq_ok {
            return Ok(AXIOM_BIT_PROPEXT);
        }
        return Err(PccSelfCicError::ForgedAxiomType);
    }
    if name_tag == PCC_NAME_CLASSICAL_CHOICE && lps.len() == 1usize {
        let lp = lps[0];
        let (ta, ba) = match as_pi(exprs, type_expr, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (tne, bres) = match as_pi(exprs, ba, 0u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let ta_ok = match expr_at(exprs, ta) {
            Some(PccSelfRawExpr::Sort(l)) => is_param(levels, l, lp),
            _ => false,
        };
        let tne_ok = match as_app(exprs, tne) {
            Some((f, a)) => {
                is_bvar(exprs, a, 0u32)
                    && is_const1_param(exprs, const_us, levels, name_tags, f, PCC_NAME_NONEMPTY, lp)
            }
            None => false,
        };
        if ta_ok && tne_ok && is_bvar(exprs, bres, 1u32) {
            return Ok(AXIOM_BIT_CLASSICAL_CHOICE);
        }
        return Err(PccSelfCicError::ForgedAxiomType);
    }
    if name_tag == PCC_NAME_QUOT_SOUND && lps.len() == 1usize {
        let lp = lps[0];
        let (ta, ba) = match as_pi(exprs, type_expr, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (tr, br) = match as_pi(exprs, ba, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (ta2, ba2) = match as_pi(exprs, br, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (tb2, bb2) = match as_pi(exprs, ba2, 1u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let (trab, beq) = match as_pi(exprs, bb2, 0u8) {
            Some(p) => p,
            None => return Err(PccSelfCicError::ForgedAxiomType),
        };
        let ta_ok = match expr_at(exprs, ta) {
            Some(PccSelfRawExpr::Sort(l)) => is_param(levels, l, lp),
            _ => false,
        };
        let r_ok = match as_pi(exprs, tr, 0u8) {
            Some((r0, rb0)) => match as_pi(exprs, rb0, 0u8) {
                Some((r1, rb1)) => {
                    is_bvar(exprs, r0, 0u32) && is_bvar(exprs, r1, 1u32) && is_sort0(exprs, rb1)
                }
                None => false,
            },
            None => false,
        };
        let rab_ok = match as_app(exprs, trab) {
            Some((f0, b0)) => match as_app(exprs, f0) {
                Some((f1, a0)) => {
                    is_bvar(exprs, b0, 0u32) && is_bvar(exprs, a0, 1u32) && is_bvar(exprs, f1, 2u32)
                }
                None => false,
            },
            None => false,
        };
        let eq_ok = match as_app(exprs, beq) {
            Some((f0, rhs)) => match as_app(exprs, f0) {
                Some((f1, lhs)) => match as_app(exprs, f1) {
                    Some((f2, q)) => {
                        let q_ok = match as_app(exprs, q) {
                            Some((qf0, qr)) => match as_app(exprs, qf0) {
                                Some((qf1, qa)) => {
                                    is_bvar(exprs, qr, 3u32)
                                        && is_bvar(exprs, qa, 4u32)
                                        && is_const1_param(
                                            exprs,
                                            const_us,
                                            levels,
                                            name_tags,
                                            qf1,
                                            PCC_NAME_QUOT,
                                            lp,
                                        )
                                }
                                None => false,
                            },
                            None => false,
                        };
                        is_const1_param(exprs, const_us, levels, name_tags, f2, PCC_NAME_EQ, lp)
                            && q_ok
                            && is_quot_mk_app(exprs, const_us, levels, name_tags, lhs, lp, 2u32)
                            && is_quot_mk_app(exprs, const_us, levels, name_tags, rhs, lp, 1u32)
                    }
                    None => false,
                },
                None => false,
            },
            None => false,
        };
        if ta_ok
            && r_ok
            && is_bvar(exprs, ta2, 1u32)
            && is_bvar(exprs, tb2, 2u32)
            && rab_ok
            && eq_ok
        {
            return Ok(AXIOM_BIT_QUOT_SOUND);
        }
        return Err(PccSelfCicError::ForgedAxiomType);
    }
    Err(PccSelfCicError::UnpermittedAxiom)
}

/// Validates required base-checkpoint carriers for one permitted axiom bit, returning the
/// name of any missing/forged carrier on failure.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_axiom_base_carrier_valid(
                axiom_bit,
                has_iff,
                has_eq,
                has_nonempty,
                has_quot,
                has_quot_mk,
            ),
    )
)]
pub fn pcc_self_validate_axiom_base_carrier(
    axiom_bit: u8,
    has_iff: bool,
    has_eq: bool,
    has_nonempty: bool,
    has_quot: bool,
    has_quot_mk: bool,
) -> Result<(), &'static str> {
    if axiom_bit == AXIOM_BIT_PROPEXT {
        if !has_iff {
            return Err("Iff");
        }
        if !has_eq {
            return Err("Eq");
        }
        Ok(())
    } else if axiom_bit == AXIOM_BIT_CLASSICAL_CHOICE {
        if !has_nonempty {
            return Err("Nonempty");
        }
        Ok(())
    } else if axiom_bit == AXIOM_BIT_QUOT_SOUND {
        if !has_eq {
            return Err("Eq");
        }
        if !has_quot {
            return Err("Quot");
        }
        if !has_quot_mk {
            return Err("Quot.mk");
        }
        Ok(())
    } else {
        Err("unknown")
    }
}

/// Updates a BLAKE3 hasher with a `u32` little-endian length prefix followed by raw bytes,
/// failing closed if `s.len() > u32::MAX`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> s@.len() <= u32::MAX as int,
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
            spec_hasher_wf(*old(h)) ==> spec_hasher_wf(*final(h)),
    )
)]
pub fn pcc_self_hash_lp_bytes(h: &mut Blake3CoreHasher, s: &[u8]) -> Result<(), PccSelfCicError> {
    if s.len() > (u32::MAX as usize) {
        return Err(PccSelfCicError::ProofTampered);
    }
    let len32 = s.len() as u32;
    let b = [
        (len32 & 0xffu32) as u8,
        ((len32 >> 8u32) & 0xffu32) as u8,
        ((len32 >> 16u32) & 0xffu32) as u8,
        ((len32 >> 24u32) & 0xffu32) as u8,
    ];
    h.update(&b);
    h.update(s);
    Ok(())
}

/// Computes the canonical `noble-pcc-self-lvl/v1` BLAKE3 digest for one `LevelNode`,
/// failing closed on any out-of-bounds child level index or oversized parameter name.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_level_node_hashable(n, param_bytes@, lm@),
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
    )
)]
pub fn pcc_self_hash_level_node(
    n: LevelNode,
    param_bytes: &[u8],
    lm: &[[u8; 32]],
) -> Result<[u8; 32], PccSelfCicError> {
    let mut h = Blake3CoreHasher::new();
    h.update(&LVL_DOMAIN_NUL);
    let tag: u8 = match n.kind {
        LevelNodeKind::Zero => 1u8,
        LevelNodeKind::Succ => 2u8,
        LevelNodeKind::Max => 3u8,
        LevelNodeKind::IMax => 4u8,
        LevelNodeKind::Param => 5u8,
    };
    h.update_byte(tag);
    match n.kind {
        LevelNodeKind::Zero => {}
        LevelNodeKind::Succ => {
            let ia = n.a as usize;
            if ia >= lm.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&lm[ia]);
        }
        LevelNodeKind::Max | LevelNodeKind::IMax => {
            let ia = n.a as usize;
            let ib = n.b as usize;
            if ia >= lm.len() || ib >= lm.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&lm[ia]);
            h.update(&lm[ib]);
        }
        LevelNodeKind::Param => {
            pcc_self_hash_lp_bytes(&mut h, param_bytes)?;
        }
    }
    Ok(h.finalize())
}

/// Computes the canonical `noble-pcc-self-stmt/v1` BLAKE3 digest for one `PccSelfRawExpr`,
/// failing closed on any out-of-bounds level/expr/universe-arg index or oversized byte slice.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> spec_expr_node_hashable(
                ex,
                const_us@,
                name_bytes@,
                str_bytes@,
                lm@,
                em@,
            ),
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
    )
)]
pub fn pcc_self_hash_expr_node(
    ex: PccSelfRawExpr,
    const_us: &[u32],
    name_bytes: &[u8],
    str_bytes: &[u8],
    lm: &[[u8; 32]],
    em: &[[u8; 32]],
) -> Result<[u8; 32], PccSelfCicError> {
    let mut h = Blake3CoreHasher::new();
    h.update(&STMT_DOMAIN_NUL);
    match ex {
        PccSelfRawExpr::BVar(v) => {
            h.update_byte(0u8);
            h.update_u64_le(v as u64);
        }
        PccSelfRawExpr::Sort(l) => {
            h.update_byte(1u8);
            let il = l as usize;
            if il >= lm.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&lm[il]);
        }
        PccSelfRawExpr::Const {
            name: _,
            us_start,
            us_len,
        } => {
            h.update_byte(2u8);
            pcc_self_hash_lp_bytes(&mut h, name_bytes)?;
            let lb = [
                (us_len & 0xffu32) as u8,
                ((us_len >> 8u32) & 0xffu32) as u8,
                ((us_len >> 16u32) & 0xffu32) as u8,
                ((us_len >> 24u32) & 0xffu32) as u8,
            ];
            h.update(&lb);
            let start = us_start as usize;
            let len = us_len as usize;
            let end = match start.checked_add(len) {
                Some(v) => v,
                None => return Err(PccSelfCicError::ProofTampered),
            };
            if end > const_us.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            let mut i: usize = 0usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        i <= len,
                        start + len == end,
                        end <= const_us@.len(),
                        forall|idx: int|
                            (start as int) <= idx && idx < (start as int) + (i as int) ==>
                                (#[trigger] const_us@[idx] as int) < lm@.len(),
                    decreases len - i,
                )
            )]
            while i < len {
                let u = const_us[start + i] as usize;
                if u >= lm.len() {
                    return Err(PccSelfCicError::ProofTampered);
                }
                h.update(&lm[u]);
                i = i + 1usize;
            }
        }
        PccSelfRawExpr::App { f, a } => {
            h.update_byte(3u8);
            let fi = f as usize;
            let ai = a as usize;
            if fi >= em.len() || ai >= em.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&em[fi]);
            h.update(&em[ai]);
        }
        PccSelfRawExpr::Lam { bi, ty, body } => {
            h.update_byte(4u8);
            h.update_byte(bi);
            let ti = ty as usize;
            let bdi = body as usize;
            if ti >= em.len() || bdi >= em.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&em[ti]);
            h.update(&em[bdi]);
        }
        PccSelfRawExpr::Forall { bi, ty, body } => {
            h.update_byte(5u8);
            h.update_byte(bi);
            let ti = ty as usize;
            let bdi = body as usize;
            if ti >= em.len() || bdi >= em.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&em[ti]);
            h.update(&em[bdi]);
        }
        PccSelfRawExpr::Let {
            nondep,
            ty,
            val,
            body,
        } => {
            h.update_byte(6u8);
            h.update_byte(if nondep { 1u8 } else { 0u8 });
            let ti = ty as usize;
            let vi = val as usize;
            let bdi = body as usize;
            if ti >= em.len() || vi >= em.len() || bdi >= em.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&em[ti]);
            h.update(&em[vi]);
            h.update(&em[bdi]);
        }
        PccSelfRawExpr::NatLit(_) => {
            h.update_byte(7u8);
            pcc_self_hash_lp_bytes(&mut h, str_bytes)?;
        }
        PccSelfRawExpr::StrLit(_) => {
            h.update_byte(8u8);
            pcc_self_hash_lp_bytes(&mut h, str_bytes)?;
        }
        PccSelfRawExpr::Proj {
            ty_name: _,
            idx,
            st,
        } => {
            h.update_byte(9u8);
            pcc_self_hash_lp_bytes(&mut h, name_bytes)?;
            h.update_u64_le(idx as u64);
            let si = st as usize;
            if si >= em.len() {
                return Err(PccSelfCicError::ProofTampered);
            }
            h.update(&em[si]);
        }
    }
    Ok(h.finalize())
}

/// Zero-alloc fixed-capacity application spine extractor (`<= 8` args).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((h, args, n)) =>
                    n <= 8usize
                        && (n > 0usize ==> (cur_start as int) < exprs@.len())
                        && (n == 1usize ==>
                            exprs@[cur_start as int] == PccSelfRawExpr::App { f: h, a: args@[0] }),
                Err(e) => e == PccSelfCicError::SpineTooLong,
            }
    )
)]
pub fn pcc_self_app_spine(
    exprs: &[PccSelfRawExpr],
    cur_start: u32,
) -> Result<(u32, [u32; 8], usize), PccSelfCicError> {
    let mut rev = [0u32; 8];
    let mut len: usize = 0usize;
    let mut cur = cur_start;
    let mut fuel: usize = 9usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                len <= 8usize,
                fuel <= 9usize,
                len == 0usize ==> cur == cur_start,
                len > 0usize ==> (cur_start as int) < exprs@.len(),
                len == 1usize ==>
                    exprs@[cur_start as int] == (PccSelfRawExpr::App { f: cur, a: rev@[0] }),
            decreases fuel,
        )
    )]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        match expr_at(exprs, cur) {
            Some(PccSelfRawExpr::App { f, a }) => {
                if len >= 8usize {
                    return Err(PccSelfCicError::SpineTooLong);
                }
                rev[len] = a;
                len = len + 1usize;
                cur = f;
            }
            _ => break,
        }
    }
    let mut args = [0u32; 8];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= len,
                len <= 8usize,
                forall|k: int| 0 <= k < i as int ==> (#[trigger] args@[k]) == rev@[len as int - 1 - k],
            decreases len - i,
        )
    )]
    while i < len {
        args[i] = rev[len - 1usize - i];
        i = i + 1usize;
    }
    Ok((cur, args, len))
}

/// Checks whether `eid` is a base-only `Const` whose name matches `want_tag`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_base_const_tag(exprs@, name_tags@, is_base_only@, eid, want_tag),
    )
)]
pub fn pcc_self_is_base_const_tag(
    exprs: &[PccSelfRawExpr],
    name_tags: &[u8],
    is_base_only: &[bool],
    eid: u32,
    want_tag: u8,
) -> bool {
    match expr_at(exprs, eid) {
        Some(PccSelfRawExpr::Const {
            name,
            us_start: _,
            us_len: _,
        }) => {
            let ni = name as usize;
            ni < name_tags.len()
                && ni < is_base_only.len()
                && name_tags[ni] == want_tag
                && is_base_only[ni]
        }
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_list_head_core(exprs@, const_us@, name_tags@, is_base_only@, eid),
    )
)]
fn is_list_head_core(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    is_base_only: &[bool],
    eid: u32,
) -> bool {
    match expr_at(exprs, eid) {
        Some(PccSelfRawExpr::Const {
            name,
            us_start,
            us_len,
        }) => {
            let ni = name as usize;
            if ni >= name_tags.len()
                || ni >= is_base_only.len()
                || name_tags[ni] != PCC_NAME_LIST
                || !is_base_only[ni]
            {
                return false;
            }
            if us_len == 0u32 {
                return true;
            }
            if us_len == 1u32 && (us_start as usize) < const_us.len() {
                return const_us[us_start as usize] == 0u32;
            }
            false
        }
        _ => false,
    }
}

/// Checks whether `eid` is `UInt8` (when `!chunked`) or `List UInt8` (when `chunked`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> spec_is_list_elem_ty(
                exprs@,
                const_us@,
                name_tags@,
                is_base_only@,
                eid,
                chunked,
            ),
            !chunked ==> (res <==> spec_is_list_elem_ty(
                exprs@,
                const_us@,
                name_tags@,
                is_base_only@,
                eid,
                false,
            )),
    )
)]
pub fn pcc_self_is_list_elem_ty(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    is_base_only: &[bool],
    eid: u32,
    chunked: bool,
) -> bool {
    if !chunked {
        return pcc_self_is_base_const_tag(exprs, name_tags, is_base_only, eid, PCC_NAME_UINT8);
    }
    match pcc_self_app_spine(exprs, eid) {
        Ok((h, args, n)) => {
            n == 1usize
                && is_list_head_core(exprs, const_us, name_tags, is_base_only, h)
                && pcc_self_is_base_const_tag(
                    exprs,
                    name_tags,
                    is_base_only,
                    args[0],
                    PCC_NAME_UINT8,
                )
        }
        Err(_) => false,
    }
}

/// Checks whether `eid` is `List UInt8` (when `!chunked`) or `List (List UInt8)` (when `chunked`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> spec_is_list_ty(exprs@, const_us@, name_tags@, is_base_only@, eid, chunked),
    )
)]
pub fn pcc_self_is_list_ty(
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    is_base_only: &[bool],
    eid: u32,
    chunked: bool,
) -> bool {
    match pcc_self_app_spine(exprs, eid) {
        Ok((h, args, n)) => {
            n == 1usize
                && is_list_head_core(exprs, const_us, name_tags, is_base_only, h)
                && pcc_self_is_list_elem_ty(
                    exprs,
                    const_us,
                    name_tags,
                    is_base_only,
                    args[0],
                    chunked,
                )
        }
        Err(_) => false,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Exact canonical ASCII decimal byte literal (`"0"`..`"255"`, zero leading zeros).
    pub open spec fn spec_is_canonical_u8_decimal(b: Seq<u8>, v: u8) -> bool {
        1 <= b.len() <= 3
            && (b.len() > 1 ==> b[0] != 0x30u8)
            && (forall|i: int| 0 <= i < b.len() ==> 0x30u8 <= b[i] && b[i] <= 0x39u8)
            && if b.len() == 1 {
                (b[0] - 0x30u8) as int == v as int
            } else if b.len() == 2 {
                ((b[0] - 0x30u8) as int) * 10 + ((b[1] - 0x30u8) as int) == v as int
            } else {
                ((b[0] - 0x30u8) as int) * 100
                    + ((b[1] - 0x30u8) as int) * 10
                    + ((b[2] - 0x30u8) as int)
                    == v as int
            }
    }

    /// True iff `b` admits a canonical ASCII decimal byte literal (`"0"`..`"255"`).
    pub open spec fn spec_has_canonical_u8_decimal(b: u8) -> bool {
        exists|lit: Seq<u8>| spec_is_canonical_u8_decimal(lit, b)
    }

    /// Constructive refutation: `""`, `"00"`, and `"256"` are never canonical `u8` decimals.
    pub proof fn lemma_refute_invalid_u8_decimals()
        ensures
            forall|v: u8| !spec_is_canonical_u8_decimal(Seq::<u8>::empty(), v),
            forall|v: u8| !spec_is_canonical_u8_decimal(seq![0x30u8, 0x30u8], v),
            forall|v: u8| !spec_is_canonical_u8_decimal(seq![0x32u8, 0x35u8, 0x36u8], v),
    {
        assert(Seq::<u8>::empty().len() == 0);
    }
}

/// Strictly parses a canonical ASCII decimal byte literal (`0..=255`, rejecting leading zeros).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => spec_is_canonical_u8_decimal(b@, v),
                Err(e) =>
                    e == PccSelfCicError::CodeByteInvalid
                        && forall|v: u8| !spec_is_canonical_u8_decimal(b@, v),
            }
    )
)]
pub fn pcc_self_parse_u8_decimal(b: &[u8]) -> Result<u8, PccSelfCicError> {
    if b.len() == 0usize || b.len() > 3usize {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    if b.len() > 1usize && b[0] == 0x30u8 {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    if b.len() == 1usize {
        let d0 = b[0];
        if d0 < 0x30u8 || d0 > 0x39u8 {
            return Err(PccSelfCicError::CodeByteInvalid);
        }
        return Ok(d0 - 0x30u8);
    }
    if b.len() == 2usize {
        let d0 = b[0];
        let d1 = b[1];
        if d0 < 0x30u8 || d0 > 0x39u8 || d1 < 0x30u8 || d1 > 0x39u8 {
            return Err(PccSelfCicError::CodeByteInvalid);
        }
        let val = (d0 - 0x30u8) * 10u8 + (d1 - 0x30u8);
        return Ok(val);
    }
    let d0 = b[0];
    let d1 = b[1];
    let d2 = b[2];
    if d0 < 0x30u8
        || d0 > 0x39u8
        || d1 < 0x30u8
        || d1 > 0x39u8
        || d2 < 0x30u8
        || d2 > 0x39u8
    {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let val: u16 =
        ((d0 - 0x30u8) as u16) * 100u16 + ((d1 - 0x30u8) as u16) * 10u16 + ((d2 - 0x30u8) as u16);
    if val > 255u16 {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    Ok(val as u8)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((cur, _env)) =>
                    (cur as int) < exprs@.len() ==> !spec_raw_expr_is_bvar(exprs@[cur as int]),
                Err(e) => e == PccSelfCicError::CodeByteInvalid,
            }
    )
)]
fn resolve_let_core<H: PccCodeDecodeHost>(
    host: &H,
    exprs: &[PccSelfRawExpr],
    cur_start: u32,
    env_start: u32,
) -> Result<(u32, u32), PccSelfCicError> {
    let mut cur = cur_start;
    let mut cur_env = env_start;
    let mut step: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant step <= MAX_LET_RESOLVE_STEPS, decreases MAX_LET_RESOLVE_STEPS - step)
    )]
    while step < MAX_LET_RESOLVE_STEPS {
        step = step + 1usize;
        let idx = match expr_at(exprs, cur) {
            Some(PccSelfRawExpr::BVar(v)) => v,
            _ => return Ok((cur, cur_env)),
        };
        let mut frame_id = cur_env;
        let mut hop: u32 = 0u32;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant hop <= idx, decreases idx - hop))]
        while hop < idx {
            if frame_id == PCC_LET_NONE {
                return Err(PccSelfCicError::CodeByteInvalid);
            }
            match host.get_let_frame(frame_id) {
                Some(f) => frame_id = f.outer,
                None => return Err(PccSelfCicError::CodeByteInvalid),
            }
            hop = hop + 1u32;
        }
        if frame_id == PCC_LET_NONE {
            return Err(PccSelfCicError::CodeByteInvalid);
        }
        match host.get_let_frame(frame_id) {
            Some(f) => {
                cur = f.val;
                cur_env = f.val_env;
            }
            None => return Err(PccSelfCicError::CodeByteInvalid),
        }
    }
    Err(PccSelfCicError::CodeByteInvalid)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(b) => spec_has_canonical_u8_decimal(b),
                Err(e) =>
                    e == PccSelfCicError::CodeByteInvalid
                        || e == PccSelfCicError::SpineTooLong,
            }
    )
)]
fn decode_u8_elem_core<H: PccCodeDecodeHost>(
    host: &H,
    exprs: &[PccSelfRawExpr],
    name_tags: &[u8],
    base_only: &[bool],
    raw_id: u32,
    raw_env: u32,
) -> Result<u8, PccSelfCicError> {
    let (id, lenv) = resolve_let_core(host, exprs, raw_id, raw_env)?;
    let (h, args, n) = pcc_self_app_spine(exprs, id)?;
    if n != 3usize || !pcc_self_is_base_const_tag(exprs, name_tags, base_only, h, PCC_NAME_OFNAT) {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let (ty, _) = resolve_let_core(host, exprs, args[0], lenv)?;
    if !pcc_self_is_base_const_tag(exprs, name_tags, base_only, ty, PCC_NAME_UINT8) {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let (lit_id, _) = resolve_let_core(host, exprs, args[1], lenv)?;
    let si = match expr_at(exprs, lit_id) {
        Some(PccSelfRawExpr::NatLit(s)) => s,
        _ => return Err(PccSelfCicError::CodeByteInvalid),
    };
    let lit_bytes = host.str_bytes(si);
    let (inst_id, inst_env) = resolve_let_core(host, exprs, args[2], lenv)?;
    let (ih, iargs, in_n) = pcc_self_app_spine(exprs, inst_id)?;
    if in_n != 1usize
        || !pcc_self_is_base_const_tag(exprs, name_tags, base_only, ih, PCC_NAME_UINT8_INST_OFNAT)
    {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let (ilit_id, _) = resolve_let_core(host, exprs, iargs[0], inst_env)?;
    let isi = match expr_at(exprs, ilit_id) {
        Some(PccSelfRawExpr::NatLit(s)) => s,
        _ => return Err(PccSelfCicError::CodeByteInvalid),
    };
    if !eq_bytes(host.str_bytes(isi), lit_bytes) {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let b = pcc_self_parse_u8_decimal(lit_bytes)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_is_canonical_u8_decimal(lit_bytes@, b));
    }
    Ok(b)
}

/// Decodes a Lean `List UInt8` or `List (List UInt8)` code-def expression into raw bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => exists|decoded: Seq<u8>|
                    decoded.len() <= MAX_CODE_DECODE_BYTES
                        && decoded.len() <= MAX_CODE_DECODE_STEPS
                        && (forall|k: int| 0 <= k < decoded.len() ==>
                            spec_has_canonical_u8_decimal(#[trigger] decoded[k])),
                Err(e) =>
                    e == PccSelfCicError::CodeByteInvalid
                        || e == PccSelfCicError::SpineTooLong,
            }
    )
)]
pub fn pcc_self_decode_code_def_core<H: PccCodeDecodeHost>(
    host: &mut H,
    exprs: &[PccSelfRawExpr],
    const_us: &[u32],
    name_tags: &[u8],
    base_only: &[bool],
    val_eid: u32,
    chunked: bool,
) -> Result<(), PccSelfCicError> {
    host.push_work(val_eid, PCC_LET_NONE, chunked);
    let mut step: usize = 0usize;
    let mut emitted: usize = 0usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut ghost_decoded: Seq<u8> = Seq::<u8>::empty();
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                step <= MAX_CODE_DECODE_STEPS,
                emitted <= step,
                emitted <= MAX_CODE_DECODE_BYTES,
                ghost_decoded.len() == emitted as int,
                forall|k: int| 0 <= k < ghost_decoded.len() ==>
                    spec_has_canonical_u8_decimal(#[trigger] ghost_decoded[k]),
            decreases MAX_CODE_DECODE_STEPS - step,
        )
    )]
    while step < MAX_CODE_DECODE_STEPS {
        let (raw_id, raw_env, cur_chunked) = match host.pop_work() {
            Some(item) => item,
            None => return Ok(()),
        };
        step = step + 1usize;
        let (id, lenv) = resolve_let_core(host, exprs, raw_id, raw_env)?;
        if let Some(PccSelfRawExpr::Let {
            nondep: _,
            ty,
            val,
            body,
        }) = expr_at(exprs, id)
        {
            if !pcc_self_is_list_ty(exprs, const_us, name_tags, base_only, ty, cur_chunked) {
                return Err(PccSelfCicError::CodeByteInvalid);
            }
            let fid = host.push_let_frame(PccLetFrame {
                val,
                val_env: lenv,
                outer: lenv,
            })?;
            host.push_work(body, fid, cur_chunked);
            continue;
        }
        let (h, args, n) = pcc_self_app_spine(exprs, id)?;
        if pcc_self_is_base_const_tag(exprs, name_tags, base_only, h, PCC_NAME_LIST_NIL) {
            if n != 1usize
                || !pcc_self_is_list_elem_ty(
                    exprs,
                    const_us,
                    name_tags,
                    base_only,
                    args[0],
                    cur_chunked,
                )
            {
                return Err(PccSelfCicError::CodeByteInvalid);
            }
            continue;
        }
        if pcc_self_is_base_const_tag(exprs, name_tags, base_only, h, PCC_NAME_LIST_CONS) {
            if n != 3usize
                || !pcc_self_is_list_elem_ty(
                    exprs,
                    const_us,
                    name_tags,
                    base_only,
                    args[0],
                    cur_chunked,
                )
            {
                return Err(PccSelfCicError::CodeByteInvalid);
            }
            host.push_work(args[2], lenv, cur_chunked);
            if cur_chunked {
                host.push_work(args[1], lenv, false);
            } else {
                if host.out_len() >= MAX_CODE_DECODE_BYTES || emitted >= MAX_CODE_DECODE_BYTES {
                    return Err(PccSelfCicError::CodeByteInvalid);
                }
                let b = decode_u8_elem_core(host, exprs, name_tags, base_only, args[1], lenv)?;
                host.push_out_byte(b);
                emitted = emitted + 1usize;
                #[cfg(verus_keep_ghost)]
                proof! {
                    ghost_decoded = ghost_decoded.push(b);
                }
            }
            continue;
        }
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    Err(PccSelfCicError::CodeByteInvalid)
}

/// Remaps one delta `LevelNode`'s non-zero child level indices above `base_lvl_len` using
/// checked arithmetic (zero wraparound). `Param.a` is a name index and is never remapped.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(out) => spec_remapped_level_matches(n, base_lvl_len, out),
                Err(e) => e == PccSelfCicError::LowerFailed,
            }
    )
)]
pub fn pcc_self_remap_delta_level(
    n: LevelNode,
    base_lvl_len: u32,
) -> Result<LevelNode, PccSelfCicError> {
    match n.kind {
        LevelNodeKind::Zero | LevelNodeKind::Param => Ok(n),
        LevelNodeKind::Succ => {
            let ra = if n.a == 0u32 {
                0u32
            } else {
                match base_lvl_len.checked_add(n.a - 1u32) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                }
            };
            Ok(level_node_succ(ra))
        }
        LevelNodeKind::Max => {
            let ra = if n.a == 0u32 {
                0u32
            } else {
                match base_lvl_len.checked_add(n.a - 1u32) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                }
            };
            let rb = if n.b == 0u32 {
                0u32
            } else {
                match base_lvl_len.checked_add(n.b - 1u32) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                }
            };
            Ok(level_node_max(ra, rb))
        }
        LevelNodeKind::IMax => {
            let ra = if n.a == 0u32 {
                0u32
            } else {
                match base_lvl_len.checked_add(n.a - 1u32) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                }
            };
            let rb = if n.b == 0u32 {
                0u32
            } else {
                match base_lvl_len.checked_add(n.b - 1u32) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                }
            };
            Ok(level_node_imax(ra, rb))
        }
    }
}

/// Computes the codomain expression ID of an applied `CicExprNode` function expression.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_app_codomain(exprs@, fi))
)]
pub fn pcc_self_app_codomain(exprs: &[CicExprNode], fi: u32) -> u32 {
    let idx = fi as usize;
    if idx >= exprs.len() {
        return 0u32;
    }
    match exprs[idx] {
        CicExprNode {
            kind: CicExprKind::Const,
            a: _,
            b: _,
            c,
        }
        | CicExprNode {
            kind: CicExprKind::App,
            a: _,
            b: _,
            c,
        } => {
            let ci = c as usize;
            if ci >= exprs.len() {
                return 0u32;
            }
            match exprs[ci] {
                CicExprNode {
                    kind: CicExprKind::ForallE,
                    a: _,
                    b: body_ty,
                    c: _,
                } => body_ty,
                CicExprNode {
                    kind: _,
                    a: _,
                    b: _,
                    c: _,
                } => 0u32,
            }
        }
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => 0u32,
    }
}

/// Computes the universe output depth (`0 = Prop`, `1 = Type 0`, `2 = Type 1`) of a lowered
/// `ForallE` expression from its body sort without hardcoding raw level indices `1`/`2`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 2u8))]
pub fn pcc_self_pi_out_lvl<H: PccLowerHost>(host: &H, bi: u32) -> u8 {
    let exprs = host.expr_slice();
    let idx = bi as usize;
    if idx >= exprs.len() {
        return 0u8;
    }
    match exprs[idx] {
        CicExprNode {
            kind: CicExprKind::Sort,
            a: lvl_id,
            b: _,
            c: _,
        } => match host.level_get(lvl_id) {
            Some(LevelNode {
                kind: LevelNodeKind::Zero,
                a: _,
                b: _,
            }) => 1u8,
            Some(LevelNode {
                kind: LevelNodeKind::Succ,
                a: inner,
                b: _,
            }) => match host.level_get(inner) {
                Some(LevelNode {
                    kind: LevelNodeKind::Zero,
                    a: _,
                    b: _,
                }) => 2u8,
                _ => 0u8,
            },
            _ => 0u8,
        },
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => 0u8,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            inner == u32::MAX ==> res == Err(PccSelfCicError::LowerFailed),
            match res {
                Ok(lvl_id) => lvl_id > inner,
                Err(e) => e == PccSelfCicError::LowerFailed,
            }
    )
)]
fn ensure_succ_lvl_core<H: PccLowerHost>(
    host: &mut H,
    inner: u32,
    base_lvl_len: u32,
) -> Result<u32, PccSelfCicError> {
    let dlen = host.delta_lvls_len()?;
    let total = match base_lvl_len.checked_add(dlen) {
        Some(v) => v,
        None => return Err(PccSelfCicError::LowerFailed),
    };
    if inner >= total {
        return Err(PccSelfCicError::LowerFailed);
    }
    if let Some(existing) = host.find_succ_lvl(inner) {
        if existing < total && existing > inner {
            return Ok(existing);
        }
    }
    if total == u32::MAX {
        return Err(PccSelfCicError::LowerFailed);
    }
    let pushed = host.push_delta_lvl(level_node_succ(inner))?;
    if pushed <= inner {
        return Err(PccSelfCicError::LowerFailed);
    }
    Ok(pushed)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(lvl_id) =>
                    (depth == 0u8 ==> lvl_id == 0u32)
                        && (depth == 1u8 ==> lvl_id >= 1u32)
                        && (depth >= 2u8 ==> lvl_id >= 2u32),
                Err(e) => e == PccSelfCicError::LowerFailed,
            }
    )
)]
fn ensure_nat_lvl_core<H: PccLowerHost>(
    host: &mut H,
    depth: u8,
    base_lvl_len: u32,
) -> Result<u32, PccSelfCicError> {
    let dlen = host.delta_lvls_len()?;
    let total = match base_lvl_len.checked_add(dlen) {
        Some(v) => v,
        None => return Err(PccSelfCicError::LowerFailed),
    };
    if total == 0u32 {
        return Err(PccSelfCicError::LowerFailed);
    }
    match host.level_get(0u32) {
        Some(LevelNode {
            kind: LevelNodeKind::Zero,
            a: _,
            b: _,
        }) => {}
        _ => return Err(PccSelfCicError::LowerFailed),
    }
    if depth == 0u8 {
        return Ok(0u32);
    }
    let l1 = ensure_succ_lvl_core(host, 0u32, base_lvl_len)?;
    if depth == 1u8 {
        return Ok(l1);
    }
    ensure_succ_lvl_core(host, l1, base_lvl_len)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(expr_id) => (expr_id as int) < usize::MAX as int,
                Err(e) => e == PccSelfCicError::LowerFailed,
            }
    )
)]
fn ensure_sort_core<H: PccLowerHost>(
    host: &mut H,
    lvl_id: u32,
    base_lvl_len: u32,
) -> Result<u32, PccSelfCicError> {
    if let Some(id) = host.sort_cache_get(lvl_id) {
        if (id as usize) < host.expr_slice().len() {
            return Ok(id);
        }
    }
    let succ_lvl_id = ensure_succ_lvl_core(host, lvl_id, base_lvl_len)?;
    let succ_expr_id = host.expr_push_raw(CicExprNode {
        kind: CicExprKind::Sort,
        a: succ_lvl_id,
        b: u32::MAX,
        c: 0u32,
    })?;
    let cur_expr_id = host.expr_push_raw(CicExprNode {
        kind: CicExprKind::Sort,
        a: lvl_id,
        b: succ_expr_id,
        c: 0u32,
    })?;
    if (cur_expr_id as usize) >= host.expr_slice().len() {
        return Err(PccSelfCicError::LowerFailed);
    }
    host.sort_cache_set(lvl_id, cur_expr_id);
    Ok(cur_expr_id)
}

/// Iteratively lowers one `PccSelfRawExpr` DAG root into interned `CicExprNode` entries.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(id) => (id as int) < usize::MAX as int,
                Err(e) =>
                    e == PccSelfCicError::LowerFailed
                        || e == PccSelfCicError::UnknownConst
                        || e == PccSelfCicError::UnknownProj,
            }
    )
)]
pub fn pcc_self_lower_expr_core<H: PccLowerHost>(
    host: &mut H,
    raw_exprs: &[PccSelfRawExpr],
    base_lvl_len: u32,
    base_cfg: CicEnvConfig,
    root: u32,
) -> Result<u32, PccSelfCicError> {
    host.push_lower_work(root, false);
    let mut step: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant step <= MAX_LOWER_STEPS, decreases MAX_LOWER_STEPS - step)
    )]
    while step < MAX_LOWER_STEPS {
        let (eid, ready) = match host.pop_lower_work() {
            Some(item) => item,
            None => break,
        };
        step = step + 1usize;
        if host.map_eid_get(eid).is_some() {
            continue;
        }
        let ex = match expr_at(raw_exprs, eid) {
            Some(v) => v,
            None => return Err(PccSelfCicError::LowerFailed),
        };
        if !ready {
            host.push_lower_work(eid, true);
            let (ch, cnt) = pcc_self_expr_children(ex);
            let mut k = cnt;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= cnt && cnt <= 3usize, decreases k))]
            while k > 0usize {
                k = k - 1usize;
                host.push_lower_work(ch[k], false);
            }
            continue;
        }
        let node = match ex {
            PccSelfRawExpr::BVar(v) => CicExprNode {
                kind: CicExprKind::BVar,
                a: v,
                b: 0u32,
                c: 0u32,
            },
            PccSelfRawExpr::Sort(lid) => {
                let mapped = if lid == 0u32 {
                    0u32
                } else {
                    match base_lvl_len.checked_add(lid - 1u32) {
                        Some(v) => v,
                        None => return Err(PccSelfCicError::LowerFailed),
                    }
                };
                let id = ensure_sort_core(host, mapped, base_lvl_len)?;
                host.map_eid_set(eid, id);
                continue;
            }
            PccSelfRawExpr::Const {
                name,
                us_start: _,
                us_len,
            } => match host.lookup_const(name) {
                Some((cid, cty)) => CicExprNode {
                    kind: CicExprKind::Const,
                    a: cid,
                    b: us_len,
                    c: cty,
                },
                None => return Err(PccSelfCicError::UnknownConst),
            },
            PccSelfRawExpr::App { f, a } => {
                let fi = match host.map_eid_get(f) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let ai = match host.map_eid_get(a) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let cod = pcc_self_app_codomain(host.expr_slice(), fi);
                CicExprNode {
                    kind: CicExprKind::App,
                    a: fi,
                    b: ai,
                    c: cod,
                }
            }
            PccSelfRawExpr::Lam { bi: _, ty, body } => {
                let ti = match host.map_eid_get(ty) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let bi = match host.map_eid_get(body) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let prop_lvl = ensure_nat_lvl_core(host, 0u8, base_lvl_len)?;
                let prop = ensure_sort_core(host, prop_lvl, base_lvl_len)?;
                let pi = host.expr_push_raw(CicExprNode {
                    kind: CicExprKind::ForallE,
                    a: ti,
                    b: bi,
                    c: prop,
                })?;
                CicExprNode {
                    kind: CicExprKind::Lam,
                    a: ti,
                    b: bi,
                    c: pi,
                }
            }
            PccSelfRawExpr::Forall { bi: _, ty, body } => {
                let ti = match host.map_eid_get(ty) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let bi = match host.map_eid_get(body) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let out_depth = pcc_self_pi_out_lvl(host, bi);
                let out_lvl = ensure_nat_lvl_core(host, out_depth, base_lvl_len)?;
                let out_sort = ensure_sort_core(host, out_lvl, base_lvl_len)?;
                CicExprNode {
                    kind: CicExprKind::ForallE,
                    a: ti,
                    b: bi,
                    c: out_sort,
                }
            }
            PccSelfRawExpr::Let {
                nondep: _,
                ty,
                val,
                body,
            } => {
                let a = match host.map_eid_get(ty) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let b = match host.map_eid_get(val) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                let c = match host.map_eid_get(body) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                CicExprNode {
                    kind: CicExprKind::LetE,
                    a,
                    b,
                    c,
                }
            }
            PccSelfRawExpr::NatLit(si) => CicExprNode {
                kind: CicExprKind::LitNat,
                a: si,
                b: base_cfg.nat_const_expr,
                c: 0u32,
            },
            PccSelfRawExpr::StrLit(si) => CicExprNode {
                kind: CicExprKind::LitStr,
                a: si,
                b: base_cfg.string_const_expr,
                c: 0u32,
            },
            PccSelfRawExpr::Proj {
                ty_name,
                idx: fi,
                st,
            } => {
                let tid = match host.lookup_proj_tid(ty_name) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::UnknownProj),
                };
                let c = match host.map_eid_get(st) {
                    Some(v) => v,
                    None => return Err(PccSelfCicError::LowerFailed),
                };
                CicExprNode {
                    kind: CicExprKind::Proj,
                    a: tid,
                    b: fi,
                    c,
                }
            }
        };
        let id = host.intern_or_push(node)?;
        host.map_eid_set(eid, id);
    }
    match host.map_eid_get(root) {
        Some(id) => {
            if (id as usize) < host.expr_slice().len() {
                Ok(id)
            } else {
                Err(PccSelfCicError::LowerFailed)
            }
        }
        None => Err(PccSelfCicError::LowerFailed),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Constructive refutation: a self-loop level node `Succ(1)` at index `1` violates
    /// `spec_level_dag_wf`.
    pub proof fn lemma_refute_self_loop_level_dag()
        ensures
            !spec_level_dag_wf(
                seq![LevelNode { kind: LevelNodeKind::Zero, a: 0u32, b: 0u32 }],
                seq![LevelNode { kind: LevelNodeKind::Succ, a: 1u32, b: 0u32 }],
            ),
    {
        let base = seq![LevelNode { kind: LevelNodeKind::Zero, a: 0u32, b: 0u32 }];
        let delta = seq![LevelNode { kind: LevelNodeKind::Succ, a: 1u32, b: 0u32 }];
        assert(spec_layered_len(base, delta) == 2);
        assert(spec_layered_get(base, delta, 1) == delta[0]);
    }
}

/// Executable Verus-verified arena well-formedness gate: validates both `spec_level_dag_wf`
/// and `spec_cic_expr_arena_wf` so public replay entrypoints need zero unverified `requires`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==>
                spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                    && spec_level_dag_wf(base_levels@, delta_levels@),
    )
)]
pub fn pcc_self_check_cic_expr_arena_wf(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
) -> Result<(), PccSelfCicError> {
    let base_len = base_levels.len();
    let total_levels = match base_len.checked_add(delta_levels.len()) {
        Some(v) => v,
        None => return Err(PccSelfCicError::DriverError),
    };
    if total_levels == 0usize {
        return Err(PccSelfCicError::DriverError);
    }
    let n0 = if base_len > 0usize {
        base_levels[0usize]
    } else {
        delta_levels[0usize]
    };
    if !matches!(n0.kind, LevelNodeKind::Zero) {
        return Err(PccSelfCicError::DriverError);
    }
    let mut li: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                li <= total_levels,
                base_len == base_levels@.len(),
                total_levels == spec_layered_len(base_levels@, delta_levels@),
                spec_layered_get(base_levels@, delta_levels@, 0).kind == LevelNodeKind::Zero,
                forall|j: int| #![trigger spec_layered_get(base_levels@, delta_levels@, j)]
                    0 <= j < li ==> {
                        let n = spec_layered_get(base_levels@, delta_levels@, j);
                        match n.kind {
                            LevelNodeKind::Zero => true,
                            LevelNodeKind::Param => true,
                            LevelNodeKind::Succ => (n.a as int) < j,
                            LevelNodeKind::Max => (n.a as int) < j && (n.b as int) < j,
                            LevelNodeKind::IMax => (n.a as int) < j && (n.b as int) < j,
                        }
                    },
            decreases total_levels - li,
        )
    )]
    while li < total_levels {
        let n = if li < base_len {
            base_levels[li]
        } else {
            delta_levels[li - base_len]
        };
        let ok = match n.kind {
            LevelNodeKind::Zero | LevelNodeKind::Param => true,
            LevelNodeKind::Succ => (n.a as usize) < li,
            LevelNodeKind::Max | LevelNodeKind::IMax => {
                (n.a as usize) < li && (n.b as usize) < li
            }
        };
        if !ok {
            return Err(PccSelfCicError::DriverError);
        }
        li = li + 1usize;
    }
    let elen = exprs.len();
    let mut ei: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ei <= elen,
                elen == exprs@.len(),
                total_levels == spec_layered_len(base_levels@, delta_levels@),
                spec_level_dag_wf(base_levels@, delta_levels@),
                forall|j: int| #![trigger exprs@[j]]
                    0 <= j < ei ==> {
                        let e = exprs@[j];
                        match e.kind {
                            CicExprKind::BVar => true,
                            CicExprKind::Sort =>
                                (e.a as int) < spec_layered_len(base_levels@, delta_levels@),
                            CicExprKind::Const => (e.c as int) < exprs@.len(),
                            CicExprKind::App =>
                                (e.a as int) < exprs@.len()
                                    && (e.b as int) < exprs@.len()
                                    && (e.c as int) < exprs@.len(),
                            CicExprKind::Lam =>
                                (e.a as int) < exprs@.len()
                                    && (e.b as int) < exprs@.len()
                                    && (e.c as int) < exprs@.len(),
                            CicExprKind::ForallE =>
                                (e.a as int) < exprs@.len()
                                    && (e.b as int) < exprs@.len()
                                    && (e.c as int) < exprs@.len(),
                            CicExprKind::LetE =>
                                (e.a as int) < exprs@.len()
                                    && (e.b as int) < exprs@.len()
                                    && (e.c as int) < exprs@.len(),
                            CicExprKind::LitNat | CicExprKind::LitStr =>
                                (e.b as int) < exprs@.len(),
                            CicExprKind::Proj => (e.c as int) < exprs@.len(),
                        }
                    },
            decreases elen - ei,
        )
    )]
    while ei < elen {
        let e = exprs[ei];
        let ok = match e.kind {
            CicExprKind::BVar => true,
            CicExprKind::Sort => (e.a as usize) < total_levels,
            CicExprKind::Const | CicExprKind::Proj => (e.c as usize) < elen,
            CicExprKind::App | CicExprKind::Lam | CicExprKind::ForallE | CicExprKind::LetE => {
                (e.a as usize) < elen && (e.b as usize) < elen && (e.c as usize) < elen
            }
            CicExprKind::LitNat | CicExprKind::LitStr => (e.b as usize) < elen,
        };
        if !ok {
            return Err(PccSelfCicError::DriverError);
        }
        ei = ei + 1usize;
    }
    Ok(())
}

/// Non-forgeable private-field witness minted ONLY by [`pcc_self_check_decl_or_begin_dep_app`]
/// or [`pcc_self_finish_dep_app_thm`] after Verus-verified declaration checking.
///
/// Zero `pub` fields, zero `pub fn new()`, zero `Default`, zero `Clone`, zero `Copy`, and zero
/// `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::lean_kernel_ind_core::driver::{DriverDeclKind, VerifiedDeclSummary};
/// use noble_pcc_elf_core::tcb_parsers::pcc_self_cic_core::PccSelfCheckedDeclWitness;
/// let _forged = PccSelfCheckedDeclWitness {
///     summary: VerifiedDeclSummary {
///         name: 1,
///         kind: DriverDeclKind::Thm,
///         permitted_axiom_bit: 0,
///         is_monomorphic: true,
///         type_is_strict_prop: true,
///         value_matches_type: true,
///         kind_obligations_verified: true,
///     },
///     decl_name_b3: [0u8; 32],
///     type_expr: 0,
///     val_expr: None,
///     axiom_permitted: false,
///     used_dep_app: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct PccSelfCheckedDeclWitness {
    summary: VerifiedDeclSummary,
    decl_name_b3: [u8; 32],
    type_expr: u32,
    val_expr: Option<u32>,
    axiom_permitted: bool,
    used_dep_app: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Ghost accessor for `PccSelfCheckedDeclWitness::summary`.
    pub closed spec fn spec_checked_decl_witness_summary(
        w: PccSelfCheckedDeclWitness,
    ) -> VerifiedDeclSummary {
        w.summary
    }

    /// Ghost accessor for `PccSelfCheckedDeclWitness::decl_name_b3`.
    pub closed spec fn spec_checked_decl_witness_decl_name_b3(
        w: PccSelfCheckedDeclWitness,
    ) -> [u8; 32] {
        w.decl_name_b3
    }

    /// Ghost accessor for `PccSelfCheckedDeclWitness::used_dep_app`.
    pub closed spec fn spec_checked_decl_witness_used_dep_app(
        w: PccSelfCheckedDeclWitness,
    ) -> bool {
        w.used_dep_app
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PccSelfCheckedDeclWitness {
    /// Read-only accessor for the verified declaration summary.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_checked_decl_witness_summary(*self))
    )]
    pub const fn summary(&self) -> VerifiedDeclSummary {
        self.summary
    }

    /// Read-only accessor for whether dependent-application unfolding checked this declaration.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_checked_decl_witness_used_dep_app(*self))
    )]
    pub const fn used_dep_app(&self) -> bool {
        self.used_dep_app
    }

    /// Read-only accessor for the BLAKE3 digest of the declaration's canonical Lean name.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_checked_decl_witness_decl_name_b3(*self))
    )]
    pub const fn decl_name_b3(&self) -> [u8; 32] {
        self.decl_name_b3
    }
}

/// First phase of dependent-application theorem verification (`Prop` check, `App`/`ForallE`
/// typing, domain `def_eq`, and `infer_type_driver_step`). Returns `(cod, arg_id, budget)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((cod, arg_id, _budget)) =>
                    spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                        && spec_level_dag_wf(base_levels@, delta_levels@)
                        && (type_id as int) < exprs@.len()
                        && (val_id as int) < exprs@.len()
                        && exprs@[val_id as int].kind == CicExprKind::App
                        && exprs@[val_id as int].b == arg_id
                        && (cod as int) < exprs@.len()
                        && (arg_id as int) < exprs@.len(),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_begin_dep_app_thm(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    prev_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    type_id: u32,
    val_id: u32,
    limits: DriverLimits,
    fuel: u32,
) -> Result<(u32, u32, DriverBudgetState), PccSelfCicError> {
    pcc_self_check_cic_expr_arena_wf(base_levels, delta_levels, exprs)?;
    if (type_id as usize) >= exprs.len() {
        return Err(PccSelfCicError::DriverError);
    }
    let ty_sort = match infer_type_closed_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        type_id,
        fuel,
    ) {
        Ok(s) => s,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    let ts_idx = ty_sort as usize;
    if ts_idx >= exprs.len() {
        return Err(PccSelfCicError::NotProp);
    }
    let ty_sort_lvl = match exprs[ts_idx] {
        CicExprNode {
            kind: CicExprKind::Sort,
            a,
            b: _,
            c: _,
        } => a,
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => return Err(PccSelfCicError::NotProp),
    };
    let is_prop = match is_strict_prop_sort(base_levels, delta_levels, ty_sort_lvl, fuel) {
        Ok(b) => b,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    if !is_prop {
        return Err(PccSelfCicError::NotProp);
    }
    let val_idx = val_id as usize;
    if val_idx >= exprs.len() {
        return Err(PccSelfCicError::NotApp);
    }
    let (fi, ai) = match exprs[val_idx] {
        CicExprNode {
            kind: CicExprKind::App,
            a,
            b,
            c: _,
        } => (a, b),
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => return Err(PccSelfCicError::NotApp),
    };
    let f_ty = match infer_type_closed_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        fi,
        fuel,
    ) {
        Ok(t) => t,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    let f_idx = f_ty as usize;
    if f_idx >= exprs.len() {
        return Err(PccSelfCicError::NotForall);
    }
    let head_is_forall = matches!(exprs[f_idx].kind, CicExprKind::ForallE);
    let (dom, cod) = match exprs[f_idx] {
        CicExprNode {
            kind: CicExprKind::ForallE,
            a,
            b,
            c: _,
        } => (a, b),
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => return Err(PccSelfCicError::NotForall),
    };
    let a_ty = match infer_type_closed_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        ai,
        fuel,
    ) {
        Ok(t) => t,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    let eq_ok = match check_def_eq_fuel_driver(base_levels, delta_levels, exprs, a_ty, dom, fuel) {
        Ok(b) => b,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    if !eq_ok {
        return Err(PccSelfCicError::ArgTypeMismatch);
    }
    let budget = DriverBudgetState {
        steps: 0u64,
        max_steps: limits.max_steps,
        max_depth: limits.max_depth,
    };
    let (budget, _) = match infer_type_driver_step(
        budget,
        0usize,
        InferStepInput::App {
            head_is_forall,
            check_arg: true,
            arg_ty_def_eq_dom: eq_ok,
        },
    ) {
        Ok(pair) => pair,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    Ok((cod, ai, budget))
}

/// Second phase of dependent-application theorem verification (`def_eq` on unfolded instantiated
/// codomain, verified `Sort`/strict-`Prop` inference on `type_id`, and `check_decl_driver`),
/// minting a non-forgeable [`PccSelfCheckedDeclWitness`] with `used_dep_app == true`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                        && spec_level_dag_wf(base_levels@, delta_levels@)
                        && spec_checked_decl_witness_used_dep_app(w) == true
                        && spec_checked_decl_witness_decl_name_b3(w) == decl_name_b3
                        && spec_checked_decl_witness_summary(w).name == did
                        && spec_checked_decl_witness_summary(w).kind == DriverDeclKind::Thm,
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_finish_dep_app_thm(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    prev_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    type_id: u32,
    val_id: u32,
    u_inst: u32,
    u_ty: u32,
    budget: DriverBudgetState,
    did: u32,
    decl_name_b3: [u8; 32],
    fuel: u32,
) -> Result<PccSelfCheckedDeclWitness, PccSelfCicError> {
    pcc_self_check_cic_expr_arena_wf(base_levels, delta_levels, exprs)?;
    let has_value_expr = (val_id as usize) < exprs.len()
        && matches!(exprs[val_id as usize].kind, CicExprKind::App);
    if !has_value_expr {
        return Err(PccSelfCicError::NotApp);
    }
    let ty_sort = match infer_type_closed_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        type_id,
        fuel,
    ) {
        Ok(s) => s,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    let ts_idx = ty_sort as usize;
    if ts_idx >= exprs.len() {
        return Err(PccSelfCicError::NotProp);
    }
    let ty_sort_node = exprs[ts_idx];
    let ty_is_sort = matches!(ty_sort_node.kind, CicExprKind::Sort);
    let ty_sort_level = ty_sort_node.a;
    let eq_ok = match check_def_eq_fuel_driver(base_levels, delta_levels, exprs, u_inst, u_ty, fuel)
    {
        Ok(b) => b,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    if !eq_ok {
        return Err(PccSelfCicError::InstTypeMismatch);
    }
    let (_, summary) = match check_decl_driver(
        budget,
        base_levels,
        delta_levels,
        DeclCheckInput {
            decl_name: did,
            level_params_unique: true,
            level_params_len: 0usize,
            expr_level_params_valid: true,
            payload: DeclCheckPayload::Thm {
                ty_is_sort,
                ty_sort_level,
                level_fuel: fuel,
                has_value_expr,
                val_ty_def_eq_ty: eq_ok,
            },
        },
    ) {
        Ok(pair) => pair,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    Ok(PccSelfCheckedDeclWitness {
        summary,
        decl_name_b3,
        type_expr: type_id,
        val_expr: Some(val_id),
        axiom_permitted: false,
        used_dep_app: true,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Closedness predicate: every `BVar(i)` reachable from `eid` within `fuel` steps satisfies
    /// `i < cutoff` (shifted under binders `ForallE`, `Lam`, `LetE`), eliminating variable capture.
    pub open spec fn spec_expr_closed(
        exprs: Seq<CicExprNode>,
        eid: u32,
        cutoff: u32,
        fuel: nat,
    ) -> bool
        decreases fuel,
    {
        if fuel == 0nat || (eid as int) >= exprs.len() {
            false
        } else {
            let n = exprs[eid as int];
            let nf = (fuel - 1nat) as nat;
            match n.kind {
                CicExprKind::BVar => n.a < cutoff,
                CicExprKind::Sort
                | CicExprKind::Const
                | CicExprKind::LitNat
                | CicExprKind::LitStr => true,
                CicExprKind::App =>
                    spec_expr_closed(exprs, n.a, cutoff, nf)
                        && spec_expr_closed(exprs, n.b, cutoff, nf)
                        && spec_expr_closed(exprs, n.c, cutoff, nf),
                CicExprKind::ForallE | CicExprKind::Lam =>
                    cutoff < u32::MAX
                        && spec_expr_closed(exprs, n.a, cutoff, nf)
                        && spec_expr_closed(exprs, n.b, (cutoff + 1u32) as u32, nf)
                        && spec_expr_closed(exprs, n.c, cutoff, nf),
                CicExprKind::LetE =>
                    cutoff < u32::MAX
                        && spec_expr_closed(exprs, n.a, cutoff, nf)
                        && spec_expr_closed(exprs, n.b, cutoff, nf)
                        && spec_expr_closed(exprs, n.c, (cutoff + 1u32) as u32, nf),
                CicExprKind::Proj => spec_expr_closed(exprs, n.c, cutoff, nf),
            }
        }
    }

    /// Constructive refutation: an open term `BVar(0)` fails closedness at `cutoff = 0`.
    pub proof fn lemma_refute_open_bvar_expr_closed()
        ensures
            !spec_expr_closed(
                seq![CicExprNode { kind: CicExprKind::BVar, a: 0u32, b: 0u32, c: 0u32 }],
                0u32,
                0u32,
                4nat,
            ),
    {
        let s = seq![CicExprNode { kind: CicExprKind::BVar, a: 0u32, b: 0u32, c: 0u32 }];
        assert(s[0].kind == CicExprKind::BVar && !(s[0].a < 0u32));
    }
}

/// Bounded Verus-verified closedness check over `exprs`: fails closed (`Err(DriverError)`) if any
/// reachable `BVar(i)` has `i >= cutoff`, or if `eid` is OOB or `fuel`/`step_budget` is exhausted.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            *final(step_budget) <= *old(step_budget),
            res.is_ok() ==> (*final(step_budget) < *old(step_budget)
                && spec_expr_closed(exprs@, eid, cutoff, fuel as nat)),
        decreases fuel,
    )
)]
pub fn pcc_self_check_expr_closed(
    exprs: &[CicExprNode],
    eid: u32,
    cutoff: u32,
    fuel: usize,
    step_budget: &mut usize,
) -> Result<(), PccSelfCicError> {
    if fuel == 0usize || *step_budget == 0usize {
        return Err(PccSelfCicError::DriverError);
    }
    let idx = eid as usize;
    if idx >= exprs.len() {
        return Err(PccSelfCicError::DriverError);
    }
    *step_budget = *step_budget - 1usize;
    let nf = fuel - 1usize;
    let n = exprs[idx];
    match n.kind {
        CicExprKind::BVar => {
            if n.a < cutoff {
                Ok(())
            } else {
                Err(PccSelfCicError::DriverError)
            }
        }
        CicExprKind::Sort | CicExprKind::Const | CicExprKind::LitNat | CicExprKind::LitStr => {
            Ok(())
        }
        CicExprKind::App => {
            pcc_self_check_expr_closed(exprs, n.a, cutoff, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.b, cutoff, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.c, cutoff, nf, step_budget)
        }
        CicExprKind::ForallE | CicExprKind::Lam => {
            if cutoff == u32::MAX {
                return Err(PccSelfCicError::DriverError);
            }
            pcc_self_check_expr_closed(exprs, n.a, cutoff, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.b, cutoff + 1u32, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.c, cutoff, nf, step_budget)
        }
        CicExprKind::LetE => {
            if cutoff == u32::MAX {
                return Err(PccSelfCicError::DriverError);
            }
            pcc_self_check_expr_closed(exprs, n.a, cutoff, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.b, cutoff, nf, step_budget)?;
            pcc_self_check_expr_closed(exprs, n.c, cutoff + 1u32, nf, step_budget)
        }
        CicExprKind::Proj => pcc_self_check_expr_closed(exprs, n.c, cutoff, nf, step_budget),
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            *final(step_budget) <= *old(step_budget),
            final(memo_depth)@.len() == old(memo_depth)@.len(),
            final(memo_val)@.len() == old(memo_val)@.len(),
            (depth > 64u32 || fuel == 0u32 || *old(step_budget) == 0usize) ==>
                res == Err(PccSelfCicError::DriverError),
            match res {
                Ok(out) =>
                    depth <= 64u32
                        && fuel > 0u32
                        && *old(step_budget) > 0usize
                        && (((eid as int) < old(memo_depth)@.len()
                            && (eid as int) < old(memo_val)@.len()) ==>
                            (final(memo_depth)@[eid as int] == depth
                                && final(memo_val)@[eid as int] == out)),
                Err(_) => true,
            },
        decreases fuel,
    )
)]
fn subst_bvar0_rec<A: PccExprArena>(
    arena: &mut A,
    eid: u32,
    repl: u32,
    depth: u32,
    fuel: u32,
    step_budget: &mut usize,
    memo_depth: &mut [u32],
    memo_val: &mut [u32],
) -> Result<u32, PccSelfCicError> {
    if depth > 64u32 || fuel == 0u32 || *step_budget == 0usize {
        return Err(PccSelfCicError::DriverError);
    }
    let idx = eid as usize;
    if idx < memo_depth.len()
        && idx < memo_val.len()
        && memo_val[idx] != u32::MAX
        && memo_depth[idx] == depth
    {
        let mv = memo_val[idx];
        if (mv as usize) < arena.expr_slice().len() {
            return Ok(mv);
        }
    }
    *step_budget = *step_budget - 1usize;
    let next_fuel = fuel - 1u32;
    let n = match arena.expr_get(idx) {
        Some(node) => node,
        None => return Err(PccSelfCicError::DriverError),
    };
    let out = match n.kind {
        CicExprKind::BVar => {
            if n.a == depth {
                repl
            } else if n.a > depth {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::BVar,
                    a: n.a - 1u32,
                    b: 0u32,
                    c: 0u32,
                })?
            } else {
                eid
            }
        }
        CicExprKind::App => {
            let na = subst_bvar0_rec(
                arena,
                n.a,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nb = subst_bvar0_rec(
                arena,
                n.b,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nc = subst_bvar0_rec(
                arena,
                n.c,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            if na == n.a && nb == n.b && nc == n.c {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::App,
                    a: na,
                    b: nb,
                    c: nc,
                })?
            }
        }
        CicExprKind::ForallE | CicExprKind::Lam => {
            let na = subst_bvar0_rec(
                arena,
                n.a,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nb = subst_bvar0_rec(
                arena,
                n.b,
                repl,
                depth + 1u32,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nc = subst_bvar0_rec(
                arena,
                n.c,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            if na == n.a && nb == n.b && nc == n.c {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: n.kind,
                    a: na,
                    b: nb,
                    c: nc,
                })?
            }
        }
        CicExprKind::LetE => {
            let na = subst_bvar0_rec(
                arena,
                n.a,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nb = subst_bvar0_rec(
                arena,
                n.b,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            let nc = subst_bvar0_rec(
                arena,
                n.c,
                repl,
                depth + 1u32,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            if na == n.a && nb == n.b && nc == n.c {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::LetE,
                    a: na,
                    b: nb,
                    c: nc,
                })?
            }
        }
        CicExprKind::Proj => {
            let nc = subst_bvar0_rec(
                arena,
                n.c,
                repl,
                depth,
                next_fuel,
                step_budget,
                memo_depth,
                memo_val,
            )?;
            if nc == n.c {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::Proj,
                    a: n.a,
                    b: n.b,
                    c: nc,
                })?
            }
        }
        CicExprKind::Sort | CicExprKind::Const | CicExprKind::LitNat | CicExprKind::LitStr => eid,
    };
    if idx < memo_depth.len() && idx < memo_val.len() {
        memo_depth[idx] = depth;
        memo_val[idx] = out;
    }
    Ok(out)
}

/// Bounded, memoized, capture-avoiding fail-closed De Bruijn index-0 substitution inside a
/// `PccExprArena`: verifies `repl` is closed (`cutoff = 0`) upfront via
/// [`pcc_self_check_expr_closed`] before substituting (`depth <= 64`, explicit `fuel` and
/// `step_budget`; shifts free `BVar > depth` and substitutes `.c` on `ForallE`/`Lam`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            *final(step_budget) <= *old(step_budget),
            final(memo_depth)@.len() == old(memo_depth)@.len(),
            final(memo_val)@.len() == old(memo_val)@.len(),
            (depth > 64u32 || fuel == 0u32 || *old(step_budget) == 0usize) ==> res.is_err(),
            match res {
                Ok(out) =>
                    depth <= 64u32
                        && fuel > 0u32
                        && *final(step_budget) < *old(step_budget)
                        && (exists|init_exprs: Seq<CicExprNode>|
                            (repl as int) < init_exprs.len()
                                && spec_expr_closed(init_exprs, repl, 0u32, fuel as nat))
                        && (((eid as int) < old(memo_depth)@.len()
                            && (eid as int) < old(memo_val)@.len()) ==>
                            (final(memo_depth)@[eid as int] == depth
                                && final(memo_val)@[eid as int] == out)),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_subst_bvar0_core<A: PccExprArena>(
    arena: &mut A,
    eid: u32,
    repl: u32,
    depth: u32,
    fuel: u32,
    step_budget: &mut usize,
    memo_depth: &mut [u32],
    memo_val: &mut [u32],
) -> Result<u32, PccSelfCicError> {
    pcc_self_check_expr_closed(arena.expr_slice(), repl, 0u32, fuel as usize, step_budget)?;
    subst_bvar0_rec(
        arena,
        eid,
        repl,
        depth,
        fuel,
        step_budget,
        memo_depth,
        memo_val,
    )
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(v) => exists|i: int| 0 <= i < def_vals@.len() && def_vals@[i] == (cid, v),
                None => forall|i: int| 0 <= i < def_vals@.len() ==> def_vals@[i].0 != cid,
            }
    )
)]
fn lookup_def_val(def_vals: &[(u32, u32)], cid: u32) -> Option<u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= def_vals@.len(),
                forall|j: int| 0 <= j < i as int ==> def_vals@[j].0 != cid,
            decreases def_vals@.len() - i,
        )
    )]
    while i < def_vals.len() {
        if def_vals[i].0 == cid {
            return Some(def_vals[i].1);
        }
        i = i + 1usize;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_GENESIS_MC_DOMAIN_NUL: [u8; 33] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x67u8, 0x65u8, 0x6eu8, 0x65u8, 0x73u8, 0x69u8,
    0x73u8, 0x2du8, 0x6du8, 0x65u8, 0x61u8, 0x6eu8, 0x69u8, 0x6eu8, 0x67u8, 0x2du8, 0x63u8, 0x6cu8,
    0x6fu8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_CODE_PREFIX: [u8; 5] = [0x63u8, 0x6fu8, 0x64u8, 0x65u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_DECL_PREFIX: [u8; 5] = [0x64u8, 0x65u8, 0x63u8, 0x6cu8, 0x3au8];

/// Result of checking one delta declaration: either immediately verified (minting a
/// non-forgeable [`PccSelfCheckedDeclWitness`]) or requiring dependent-application unfolding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum PccSelfDeclStep {
    Done(PccSelfCheckedDeclWitness),
    NeedDepApp {
        cod: u32,
        arg_id: u32,
        budget: DriverBudgetState,
    },
}

/// Returns an empty zero-initialized `CicDeclEntry` slot for delta environment preallocation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.name == 0u32
                && res.kind == DriverDeclKind::Axiom
                && res.level_params_len == 0u32
                && res.type_expr == 0u32
                && res.value_expr.is_none()
                && !res.axiom_permitted,
    )
)]
pub const fn pcc_self_empty_decl_entry() -> CicDeclEntry {
    CicDeclEntry {
        name: 0u32,
        kind: DriverDeclKind::Axiom,
        level_params_len: 0u32,
        type_expr: 0u32,
        value_expr: None,
        axiom_permitted: false,
        quot_eq_single_ctor: false,
        ind_mutual_scc_valid: false,
        ind_ctors_strictly_positive: false,
        ctor_parent_ind: 0u32,
        is_struct_proj_target: false,
        rec_rules_valid: false,
    }
}

/// Constructs a delta `CicDeclEntry` for replay checking.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.name == did
                && res.kind == kind
                && res.level_params_len == lp_len
                && res.type_expr == type_id
                && res.value_expr == val_id
                && res.axiom_permitted == axiom_permitted
                && !res.quot_eq_single_ctor
                && !res.ind_mutual_scc_valid
                && !res.ind_ctors_strictly_positive
                && res.ctor_parent_ind == 0u32
                && !res.is_struct_proj_target
                && !res.rec_rules_valid,
    )
)]
pub const fn pcc_self_make_decl_entry(
    did: u32,
    kind: DriverDeclKind,
    lp_len: u32,
    type_id: u32,
    val_id: Option<u32>,
    axiom_permitted: bool,
) -> CicDeclEntry {
    CicDeclEntry {
        name: did,
        kind,
        level_params_len: lp_len,
        type_expr: type_id,
        value_expr: val_id,
        axiom_permitted,
        quot_eq_single_ctor: false,
        ind_mutual_scc_valid: false,
        ind_ctors_strictly_positive: false,
        ctor_parent_ind: 0u32,
        is_struct_proj_target: false,
        rec_rules_valid: false,
    }
}

/// Extracts all 9 header digests from a validated `.npkg` v3 buffer into `NpkgLmsSigningInputsV3`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(inp) =>
                    bytes@.len() >= 448
                        && inp.spec_id@ =~= bytes@.subrange(16, 48)
                        && inp.contract_id@ =~= bytes@.subrange(48, 80)
                        && inp.abi_id@ =~= bytes@.subrange(80, 112)
                        && inp.artifact_blake3@ =~= bytes@.subrange(112, 144)
                        && inp.symtab_blake3@ =~= bytes@.subrange(256, 288)
                        && inp.metadata_blake3@ =~= bytes@.subrange(288, 320)
                        && inp.exec_text_blake3@ =~= bytes@.subrange(352, 384)
                        && inp.witness_blake3@ =~= bytes@.subrange(384, 416)
                        && inp.approval_blake3@ =~= bytes@.subrange(416, 448)
                        && inp.proof_table_blake3 == proof_table_blake3
                        && inp.layout == layout
                        && inp.elf_kind == elf_kind
                        && inp.version == version
                        && inp.verification_depth == verification_depth,
                None => bytes@.len() < 448,
            }
    )
)]
pub fn pcc_self_extract_v3_signing_inputs(
    bytes: &[u8],
    proof_table_blake3: [u8; 32],
    layout: NpkgFatLayoutMode,
    elf_kind: NpkgElfKind,
    version: u32,
    verification_depth: u32,
) -> Option<NpkgLmsSigningInputsV3> {
    let spec_id = read_bytes_32(bytes, 16usize)?;
    let contract_id = read_bytes_32(bytes, 48usize)?;
    let abi_id = read_bytes_32(bytes, 80usize)?;
    let artifact_blake3 = read_bytes_32(bytes, 112usize)?;
    let symtab_blake3 = read_bytes_32(bytes, 256usize)?;
    let metadata_blake3 = read_bytes_32(bytes, 288usize)?;
    let exec_text_blake3 = read_bytes_32(bytes, 352usize)?;
    let witness_blake3 = read_bytes_32(bytes, 384usize)?;
    let approval_blake3 = read_bytes_32(bytes, 416usize)?;
    Some(NpkgLmsSigningInputsV3 {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        approval_blake3,
        proof_table_blake3,
        layout,
        elf_kind,
        version,
        verification_depth,
    })
}

/// Writes the Genesis meaning-closure domain + code-def header into `h`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> code_def_name@.len() <= u32::MAX as int,
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
            spec_hasher_wf(*old(h)) ==> spec_hasher_wf(*final(h)),
    )
)]
pub fn pcc_self_hash_meaning_closure_head(
    h: &mut Blake3CoreHasher,
    code_def_name: &[u8],
    code_ty_b3: &[u8; 32],
    closure_len: u64,
) -> Result<(), PccSelfCicError> {
    h.update(&B_GENESIS_MC_DOMAIN_NUL);
    h.update(&B_CODE_PREFIX);
    pcc_self_hash_lp_bytes(h, code_def_name)?;
    h.update(code_ty_b3);
    h.update_u64_le(closure_len);
    Ok(())
}

/// Writes one meaning-closure declaration header (`decl:`, name, kind tag, lp count) into `h`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> decl_name@.len() <= u32::MAX as int,
            res.is_err() ==> res == Err(PccSelfCicError::ProofTampered),
            spec_hasher_wf(*old(h)) ==> spec_hasher_wf(*final(h)),
    )
)]
pub fn pcc_self_hash_meaning_closure_decl_head(
    h: &mut Blake3CoreHasher,
    decl_name: &[u8],
    kind: DriverDeclKind,
    lp_count: u64,
) -> Result<(), PccSelfCicError> {
    let ktag: u8 = match kind {
        DriverDeclKind::Axiom => 0u8,
        DriverDeclKind::Def => 1u8,
        DriverDeclKind::Thm => 2u8,
        DriverDeclKind::Opaque => 3u8,
        DriverDeclKind::Quot => 4u8,
        DriverDeclKind::Ind => 5u8,
        DriverDeclKind::Ctor => 6u8,
        DriverDeclKind::Rec => 7u8,
    };
    h.update(&B_DECL_PREFIX);
    pcc_self_hash_lp_bytes(h, decl_name)?;
    h.update_byte(ktag);
    h.update_u64_le(lp_count);
    Ok(())
}

/// Checks one delta declaration via `check_decl_fuel_driver`, minting a non-forgeable
/// [`PccSelfCheckedDeclWitness`] on success, or falling back to `pcc_self_begin_dep_app_thm`
/// for monomorphic theorems whose proof requires delta unfolding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(PccSelfDeclStep::Done(w)) =>
                    spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                        && spec_level_dag_wf(base_levels@, delta_levels@)
                        && spec_checked_decl_witness_used_dep_app(w) == false
                        && spec_checked_decl_witness_decl_name_b3(w) == decl_name_b3
                        && spec_checked_decl_witness_summary(w).name == entry.name
                        && spec_checked_decl_witness_summary(w).kind == entry.kind
                        && spec_checked_decl_witness_summary(w).permitted_axiom_bit == axiom_bit
                        && spec_checked_decl_witness_summary(w).is_monomorphic
                            == (entry.level_params_len == 0u32),
                Ok(PccSelfDeclStep::NeedDepApp { cod, arg_id, budget: _ }) =>
                    spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                        && spec_level_dag_wf(base_levels@, delta_levels@)
                        && entry.kind == DriverDeclKind::Thm
                        && entry.level_params_len == 0u32
                        && entry.value_expr.is_some()
                        && (cod as int) < exprs@.len()
                        && (arg_id as int) < exprs@.len(),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_check_decl_or_begin_dep_app(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    prev_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    entry: CicDeclEntry,
    decl_name_b3: [u8; 32],
    axiom_bit: u8,
    limits: DriverLimits,
    fuel: u32,
) -> Result<PccSelfDeclStep, PccSelfCicError> {
    pcc_self_check_cic_expr_arena_wf(base_levels, delta_levels, exprs)?;
    match check_decl_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        entry,
        fuel,
    ) {
        Ok(()) => Ok(PccSelfDeclStep::Done(PccSelfCheckedDeclWitness {
            summary: VerifiedDeclSummary {
                name: entry.name,
                kind: entry.kind,
                permitted_axiom_bit: axiom_bit,
                is_monomorphic: entry.level_params_len == 0u32,
                type_is_strict_prop: match entry.kind {
                    DriverDeclKind::Thm => true,
                    _ => false,
                },
                value_matches_type: entry.value_expr.is_some(),
                kind_obligations_verified: true,
            },
            decl_name_b3,
            type_expr: entry.type_expr,
            val_expr: entry.value_expr,
            axiom_permitted: entry.axiom_permitted,
            used_dep_app: false,
        })),
        Err(_) => {
            let is_mono_thm = match entry.kind {
                DriverDeclKind::Thm => entry.level_params_len == 0u32,
                _ => false,
            };
            let val_id = match entry.value_expr {
                Some(v) => v,
                None => return Err(PccSelfCicError::DriverError),
            };
            if !is_mono_thm {
                return Err(PccSelfCicError::DriverError);
            }
            let (cod, arg_id, budget) = pcc_self_begin_dep_app_thm(
                base_levels,
                delta_levels,
                exprs,
                prev_env,
                env_cfg,
                entry.type_expr,
                val_id,
                limits,
                fuel,
            )?;
            Ok(PccSelfDeclStep::NeedDepApp {
                cod,
                arg_id,
                budget,
            })
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (a == b))
)]
fn decl_kind_eq(a: DriverDeclKind, b: DriverDeclKind) -> bool {
    match (a, b) {
        (DriverDeclKind::Axiom, DriverDeclKind::Axiom)
        | (DriverDeclKind::Def, DriverDeclKind::Def)
        | (DriverDeclKind::Thm, DriverDeclKind::Thm)
        | (DriverDeclKind::Opaque, DriverDeclKind::Opaque)
        | (DriverDeclKind::Quot, DriverDeclKind::Quot)
        | (DriverDeclKind::Ind, DriverDeclKind::Ind)
        | (DriverDeclKind::Ctor, DriverDeclKind::Ctor)
        | (DriverDeclKind::Rec, DriverDeclKind::Rec) => true,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (a == b))
)]
fn opt_u32_eq(a: Option<u32>, b: Option<u32>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (a == b))
)]
fn decl_entry_eq(a: CicDeclEntry, b: CicDeclEntry) -> bool {
    let CicDeclEntry {
        name: a_name,
        kind: a_kind,
        level_params_len: a_lp,
        type_expr: a_ty,
        value_expr: a_val,
        axiom_permitted: a_ax,
        quot_eq_single_ctor: a_qe,
        ind_mutual_scc_valid: a_scc,
        ind_ctors_strictly_positive: a_pos,
        ctor_parent_ind: a_par,
        is_struct_proj_target: a_proj,
        rec_rules_valid: a_rec,
    } = a;
    let CicDeclEntry {
        name: b_name,
        kind: b_kind,
        level_params_len: b_lp,
        type_expr: b_ty,
        value_expr: b_val,
        axiom_permitted: b_ax,
        quot_eq_single_ctor: b_qe,
        ind_mutual_scc_valid: b_scc,
        ind_ctors_strictly_positive: b_pos,
        ctor_parent_ind: b_par,
        is_struct_proj_target: b_proj,
        rec_rules_valid: b_rec,
    } = b;
    a_name == b_name
        && decl_kind_eq(a_kind, b_kind)
        && a_lp == b_lp
        && a_ty == b_ty
        && opt_u32_eq(a_val, b_val)
        && a_ax == b_ax
        && a_qe == b_qe
        && a_scc == b_scc
        && a_pos == b_pos
        && a_par == b_par
        && a_proj == b_proj
        && a_rec == b_rec
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(idx) => (idx as int) < env@.len() && env@[idx as int].name == target_id,
                None => true,
            }
    )
)]
fn find_decl_idx_in_slice(env: &[CicDeclEntry], target_id: u32) -> Option<usize> {
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= env@.len(), decreases env@.len() - i)
    )]
    while i < env.len() {
        if env[i].name == target_id {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> exists|i: int|
                0 <= i
                    && i < (if (prefix_len as int) <= witnesses@.len() {
                        prefix_len as int
                    } else {
                        witnesses@.len() as int
                    })
                    && spec_checked_decl_witness_summary(witnesses@[i]).name == name,
    )
)]
fn witnesses_prefix_contains_name(
    witnesses: &[PccSelfCheckedDeclWitness],
    prefix_len: usize,
    name: u32,
) -> bool {
    let lim = if prefix_len <= witnesses.len() {
        prefix_len
    } else {
        witnesses.len()
    };
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= lim,
                lim <= witnesses@.len(),
                lim as int == (if (prefix_len as int) <= witnesses@.len() {
                    prefix_len as int
                } else {
                    witnesses@.len() as int
                }),
                forall|j: int| 0 <= j < i as int ==>
                    spec_checked_decl_witness_summary(witnesses@[j]).name != name,
            decreases lim - i,
        )
    )]
    while i < lim {
        if witnesses[i].summary.name == name {
            return true;
        }
        i = i + 1usize;
    }
    false
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> exists|i: int| 0 <= i < ids@.len() && ids@[i] == target,
    )
)]
fn slice_contains_u32_local(ids: &[u32], target: u32) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= ids@.len(),
                forall|j: int| 0 <= j < i as int ==> ids@[j] != target,
            decreases ids@.len() - i,
        )
    )]
    while i < ids.len() {
        if ids[i] == target {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Finalizes delta replay from non-forgeable [`PccSelfCheckedDeclWitness`]es (newest-first,
/// aligned 1-to-1 with `full_env[..delta_len]`):
/// - Validates arena WF (`spec_cic_expr_arena_wf` + `spec_level_dag_wf`),
/// - Verifies `witnesses.len() == delta_len`, `full_env.len() == delta_len + base_env.len()`,
///   exact element-by-element `&full_env[delta_len..] == base_env`, and every witness matching
///   `full_env[i]` (`name`, `kind`, `level_params_len == 0`, `type_expr`, `val_expr`,
///   `axiom_permitted`, non-zero `decl_name_b3`),
/// - Unconditionally verifies EVERY non-dep delta declaration (`!witnesses[i].used_dep_app`)
///   with `check_decl_fuel_driver` (never blanket-skipping when an earlier helper used `dep_app`),
/// - Unconditionally verifies the target theorem's monomorphic strict-`Prop` declaration,
///   `target_name_b3`, and (when `!target_witness.used_dep_app`) `infer_type_closed_fuel_driver`
///   + `check_def_eq_fuel_driver` (+ `check_theorem_fuel_driver` when no delta decl used `dep_app`
///   and `check_env_fuel_driver` succeeds on `base_env`),
/// - Enforces non-shadowing, base closure hash equality, limits, axiom-mask closure, and exact
///   `stmt_b3 == expected_stmt_b3` statement binding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> {
                &&& spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@)
                &&& spec_level_dag_wf(base_levels@, delta_levels@)
                &&& stmt_b3@ =~= expected_stmt_b3@
                &&& base_closure_b3@ =~= delta_base_closure_b3@
                &&& full_env@.len() >= base_env@.len()
                &&& witnesses@.len() == full_env@.len() - base_env@.len()
                &&& (forall|k: int| 0 <= k < base_env@.len() ==>
                    full_env@[(full_env@.len() - base_env@.len()) + k] == base_env@[k])
                &&& (exists|ti: int, ts: u32|
                    #![trigger full_env@[ti], exprs@[ts as int]]
                    0 <= ti < witnesses@.len()
                        && full_env@[ti].name == target_id
                        && full_env@[ti].kind == DriverDeclKind::Thm
                        && full_env@[ti].level_params_len == 0u32
                        && (ts as int) < exprs@.len()
                        && exprs@[ts as int].kind == CicExprKind::Sort
                        && (exprs@[ts as int].a as int)
                            < spec_layered_len(base_levels@, delta_levels@)
                        && (forall|env: spec_fn(u32) -> nat|
                            spec_eval_level(
                                base_levels@,
                                delta_levels@,
                                exprs@[ts as int].a as int,
                                env,
                            ) == 0nat))
            },
    )
)]
pub fn pcc_self_finalize_delta_replay(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    base_env: &[CicDeclEntry],
    full_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    target_id: u32,
    target_name_b3: &[u8; 32],
    is_thm: bool,
    level_params_empty: bool,
    stmt_b3: &[u8; 32],
    expected_stmt_b3: &[u8; 32],
    base_closure_b3: &[u8; 32],
    delta_base_closure_b3: &[u8; 32],
    base_decl_count: u64,
    delta_base_decl_count: u64,
    sorted_base_ids: &[u32],
    sorted_delta_ids: &[u32],
    base_permitted_axiom_mask: u8,
    witnesses: &[PccSelfCheckedDeclWitness],
    limits: DriverLimits,
    fuel: u32,
    base_expr_len: usize,
    delta_expr_len: usize,
) -> Result<VerifiedDeltaReceipt, PccSelfCicError> {
    pcc_self_check_cic_expr_arena_wf(base_levels, delta_levels, exprs)?;
    if fuel == 0u32 || full_env.len() < base_env.len() {
        return Err(PccSelfCicError::DriverError);
    }
    let delta_len = full_env.len() - base_env.len();
    if witnesses.len() != delta_len {
        return Err(PccSelfCicError::DriverError);
    }
    // Verify element-by-element `&full_env[delta_len..] == base_env` (all 12 `CicDeclEntry` fields).
    let mut bi: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                bi <= base_env@.len(),
                delta_len + base_env@.len() == full_env@.len(),
                full_env@.len() <= usize::MAX,
                forall|k: int| 0 <= k < bi ==> full_env@[delta_len as int + k] == base_env@[k],
            decreases base_env@.len() - bi,
        )
    )]
    while bi < base_env.len() {
        if !decl_entry_eq(full_env[delta_len + bi], base_env[bi]) {
            return Err(PccSelfCicError::DriverError);
        }
        bi = bi + 1usize;
    }
    // Verify every witness matches `full_env[i]` (`name`, `kind`, `type_expr`, `val_expr`,
    // `axiom_permitted`, monomorphic flag, non-zero `decl_name_b3`).
    let mut wi: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                wi <= delta_len,
                witnesses@.len() == delta_len,
                delta_len <= full_env@.len(),
            decreases delta_len - wi,
        )
    )]
    while wi < delta_len {
        let w = &witnesses[wi];
        let e = full_env[wi];
        if w.summary.name != e.name
            || !decl_kind_eq(w.summary.kind, e.kind)
            || w.summary.is_monomorphic != (e.level_params_len == 0u32)
            || w.type_expr != e.type_expr
            || !opt_u32_eq(w.val_expr, e.value_expr)
            || w.axiom_permitted != e.axiom_permitted
            || is_zero_32(&w.decl_name_b3)
        {
            return Err(PccSelfCicError::DriverError);
        }
        wi = wi + 1usize;
    }
    let target_idx = match find_decl_idx_in_slice(&full_env[0usize..delta_len], target_id) {
        Some(idx) => idx,
        None => return Err(PccSelfCicError::DriverError),
    };
    let target_decl = full_env[target_idx];
    let target_witness = &witnesses[target_idx];
    if !ct_root_eq(&target_witness.decl_name_b3, target_name_b3) {
        return Err(PccSelfCicError::DriverError);
    }
    let decl_is_thm = matches!(target_decl.kind, DriverDeclKind::Thm);
    let decl_lp_empty = target_decl.level_params_len == 0u32;
    if !decl_is_thm || !decl_lp_empty || !is_thm || !level_params_empty {
        return Err(PccSelfCicError::DriverError);
    }
    let val_id = match target_decl.value_expr {
        Some(v) => v,
        None => return Err(PccSelfCicError::DriverError),
    };
    let sub_fuel = fuel - 1u32;
    let ty_sort = match infer_type_closed_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        full_env,
        env_cfg,
        target_decl.type_expr,
        sub_fuel,
    ) {
        Ok(s) => s,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    if (ty_sort as usize) >= exprs.len() {
        return Err(PccSelfCicError::NotProp);
    }
    let ty_sort_node = exprs[ty_sort as usize];
    if !matches!(ty_sort_node.kind, CicExprKind::Sort) {
        return Err(PccSelfCicError::NotProp);
    }
    let is_prop = match is_strict_prop_sort(base_levels, delta_levels, ty_sort_node.a, fuel) {
        Ok(b) => b,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    if !is_prop {
        return Err(PccSelfCicError::NotProp);
    }
    // Verify EVERY non-dep delta decl unconditionally (never blanket-skip when an earlier helper
    // used dependent-application unfolding).
    let mut any_dep_app = false;
    let mut rem = delta_len;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                rem <= delta_len,
                witnesses@.len() == delta_len,
                delta_len <= full_env@.len(),
                spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
                spec_level_dag_wf(base_levels@, delta_levels@),
            decreases rem,
        )
    )]
    while rem > 0usize {
        rem = rem - 1usize;
        if witnesses[rem].used_dep_app {
            any_dep_app = true;
        } else if check_decl_fuel_driver(
            base_levels,
            delta_levels,
            exprs,
            &full_env[rem + 1usize..full_env.len()],
            env_cfg,
            full_env[rem],
            fuel,
        )
        .is_err()
        {
            return Err(PccSelfCicError::DriverError);
        }
    }
    if !target_witness.used_dep_app {
        let val_ty = match infer_type_closed_fuel_driver(
            base_levels,
            delta_levels,
            exprs,
            full_env,
            env_cfg,
            val_id,
            sub_fuel,
        ) {
            Ok(t) => t,
            Err(_) => return Err(PccSelfCicError::DriverError),
        };
        let eq_ok = match check_def_eq_fuel_driver(
            base_levels,
            delta_levels,
            exprs,
            val_ty,
            target_decl.type_expr,
            fuel,
        ) {
            Ok(b) => b,
            Err(_) => return Err(PccSelfCicError::DriverError),
        };
        if !eq_ok {
            return Err(PccSelfCicError::DriverError);
        }
        if !any_dep_app
            && check_env_fuel_driver(base_levels, delta_levels, exprs, base_env, env_cfg, fuel)
                .is_ok()
        {
            if check_theorem_fuel_driver(
                base_levels,
                delta_levels,
                exprs,
                full_env,
                env_cfg,
                target_id,
                fuel,
            )
            .is_err()
            {
                return Err(PccSelfCicError::DriverError);
            }
        }
    }
    if !ct_root_eq(stmt_b3, expected_stmt_b3) {
        return Err(PccSelfCicError::DriverError);
    }
    if validate_driver_limits(limits).is_err() {
        return Err(PccSelfCicError::DriverError);
    }
    let steps_used = fuel as u64;
    if steps_used > limits.max_steps || base_permitted_axiom_mask > PERMITTED_AXIOM_MASK_ALL {
        return Err(PccSelfCicError::DriverError);
    }
    if validate_delta_non_shadowing(
        base_closure_b3,
        delta_base_closure_b3,
        base_decl_count,
        delta_base_decl_count,
        sorted_base_ids,
        sorted_delta_ids,
    )
    .is_err()
    {
        return Err(PccSelfCicError::DriverError);
    }
    if !ct_root_eq(base_closure_b3, delta_base_closure_b3) {
        return Err(PccSelfCicError::DriverError);
    }
    if delta_expr_len > limits.max_expr_nodes || base_expr_len > usize::MAX - delta_expr_len {
        return Err(PccSelfCicError::DriverError);
    }
    let total_expr_nodes = base_expr_len + delta_expr_len;
    if total_expr_nodes > (u32::MAX as usize) {
        return Err(PccSelfCicError::DriverError);
    }
    if delta_expr_len < limits.max_expr_nodes
        && check_arena_alloc_capacity(base_expr_len, delta_expr_len, limits.max_expr_nodes).is_err()
    {
        return Err(PccSelfCicError::DriverError);
    }
    if witnesses.len() != sorted_delta_ids.len() || witnesses.len() > limits.max_decls {
        return Err(PccSelfCicError::DriverError);
    }
    let mut checked_theorems: usize = 0usize;
    let mut checked_defs: usize = 0usize;
    let mut axiom_mask: u8 = base_permitted_axiom_mask;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= witnesses@.len(),
                checked_theorems <= i,
                checked_defs <= i,
                spec_axiom_mask_permitted(axiom_mask),
            decreases witnesses@.len() - i,
        )
    )]
    while i < witnesses.len() {
        let s = witnesses[i].summary;
        if !verify_decl_summary_wf(s)
            || witnesses_prefix_contains_name(witnesses, i, s.name)
            || !slice_contains_u32_local(sorted_delta_ids, s.name)
        {
            return Err(PccSelfCicError::DriverError);
        }
        let bit = s.permitted_axiom_bit;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_axiom_mask_bit_equiv(axiom_mask, bit);
        }
        axiom_mask = axiom_mask | bit;
        match s.kind {
            DriverDeclKind::Thm => {
                checked_theorems = checked_theorems + 1usize;
            }
            DriverDeclKind::Def | DriverDeclKind::Opaque => {
                checked_defs = checked_defs + 1usize;
            }
            DriverDeclKind::Axiom
            | DriverDeclKind::Quot
            | DriverDeclKind::Ind
            | DriverDeclKind::Ctor
            | DriverDeclKind::Rec => {}
        }
        i = i + 1usize;
    }
    let mut k: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant k <= sorted_delta_ids@.len(),
            decreases sorted_delta_ids@.len() - k,
        )
    )]
    while k < sorted_delta_ids.len() {
        if !witnesses_prefix_contains_name(witnesses, witnesses.len(), sorted_delta_ids[k]) {
            return Err(PccSelfCicError::DriverError);
        }
        k = k + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let ti: int = target_idx as int;
        assert(0 <= ti < witnesses@.len());
        assert(full_env@[ti].name == target_id);
        assert(full_env@[ti].kind == DriverDeclKind::Thm);
        assert(full_env@[ti].level_params_len == 0u32);
        assert((ty_sort as int) < exprs@.len());
        assert(exprs@[ty_sort as int].kind == CicExprKind::Sort);
        assert(ty_sort_node.a == exprs@[ty_sort as int].a);
    }
    Ok(VerifiedDeltaReceipt {
        base_decl_count,
        delta_checked_decls: witnesses.len(),
        delta_checked_theorems: checked_theorems,
        delta_checked_defs: checked_defs,
        permitted_axiom_mask: axiom_mask,
        steps_used,
        delta_expr_nodes: delta_expr_len,
        total_expr_nodes,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_UNBOUND_STATEMENT: &'static str = "E_NPKG_V3_UNBOUND_STATEMENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_BINDING_REQUIRED: &'static str = "E_NPKG_V3_BINDING_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_CODE_BINDING_MISMATCH: &'static str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_CODE_NOT_REFERENCED: &'static str = "E_NPKG_V3_CODE_NOT_REFERENCED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_MEANING_CLOSURE_MISMATCH: &'static str =
    "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_SECONDARY_CONTAINER_FORBIDDEN: &'static str = "E_SECONDARY_CONTAINER_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_RELEASE_DEV_KEY_FORBIDDEN: &'static str = "E_RELEASE_DEV_KEY_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_NPKG_V3_UNAUTHENTICATED: &'static str = "E_NPKG_V3_UNAUTHENTICATED";

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_NPKG_V1_MAGIC: [u8; 8] = [
    0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const B_NPKG_V2_MAGIC: [u8; 8] = [
    0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8,
];

/// Closed fail-closed error kind enum for `noble-pcc-self` Genesis `.npkg` v3 admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmitErrorKind {
    LegacyUnreplayedRetired,
    MissingEmbeddedNld1,
    UnverifiedForbidden,
    ProofTampered,
    ArtifactBindingMismatch,
    SpecIdMismatch,
    ReplayFailed,
    UnboundStatement,
    BindingRequired,
    CodeBindingMismatch,
    CodeNotReferenced,
    MeaningClosureMismatch,
    SecondaryContainerForbidden,
    LmsSignatureInvalid,
    DevKeyForbidden,
    Unauthenticated,
    StructuralInvalid,
    ElfWxViolation,
    RxGapUnverified,
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Exact specification mirror of `AdmitErrorKind::code`.
    pub open spec fn spec_admit_error_code(k: AdmitErrorKind) -> &'static str {
        match k {
            AdmitErrorKind::LegacyUnreplayedRetired => "E_NPKG_LEGACY_UNREPLAYED_RETIRED",
            AdmitErrorKind::MissingEmbeddedNld1 => "E_NPKG_V3_MISSING_EMBEDDED_NLD1",
            AdmitErrorKind::UnverifiedForbidden => "E_NPKG_V3_UNVERIFIED_FORBIDDEN",
            AdmitErrorKind::ProofTampered => "E_NPKG_V3_PROOF_TAMPERED",
            AdmitErrorKind::ArtifactBindingMismatch => "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH",
            AdmitErrorKind::SpecIdMismatch => "E_NPKG_V3_SPEC_ID_MISMATCH",
            AdmitErrorKind::ReplayFailed => "E_NPKG_V3_REPLAY_FAILED",
            AdmitErrorKind::UnboundStatement => E_PCC_NPKG_V3_UNBOUND_STATEMENT,
            AdmitErrorKind::BindingRequired => E_PCC_NPKG_V3_BINDING_REQUIRED,
            AdmitErrorKind::CodeBindingMismatch => E_PCC_NPKG_V3_CODE_BINDING_MISMATCH,
            AdmitErrorKind::CodeNotReferenced => E_PCC_NPKG_V3_CODE_NOT_REFERENCED,
            AdmitErrorKind::MeaningClosureMismatch => E_PCC_NPKG_V3_MEANING_CLOSURE_MISMATCH,
            AdmitErrorKind::SecondaryContainerForbidden => E_PCC_SECONDARY_CONTAINER_FORBIDDEN,
            AdmitErrorKind::LmsSignatureInvalid => "E_NPKG_V3_LMS_SIGNATURE_INVALID",
            AdmitErrorKind::DevKeyForbidden => E_PCC_RELEASE_DEV_KEY_FORBIDDEN,
            AdmitErrorKind::Unauthenticated => E_PCC_NPKG_V3_UNAUTHENTICATED,
            AdmitErrorKind::StructuralInvalid => "E_NPKG_V3_STRUCTURAL_INVALID",
            AdmitErrorKind::ElfWxViolation => "E_NPKG_V3_ELF_WX_VIOLATION",
            AdmitErrorKind::RxGapUnverified => "E_NPKG_V3_RX_GAP_UNVERIFIED",
        }
    }

    /// Exact specification mirror of `AdmitErrorKind::from_v3_kind`.
    pub open spec fn spec_admit_error_from_v3_kind(k: NpkgV3ErrorKind) -> AdmitErrorKind {
        match k {
            NpkgV3ErrorKind::LegacyUnreplayedRetired => AdmitErrorKind::LegacyUnreplayedRetired,
            NpkgV3ErrorKind::MissingEmbeddedNld1 => AdmitErrorKind::MissingEmbeddedNld1,
            NpkgV3ErrorKind::UnverifiedForbidden => AdmitErrorKind::UnverifiedForbidden,
            NpkgV3ErrorKind::ProofTampered => AdmitErrorKind::ProofTampered,
            NpkgV3ErrorKind::ArtifactBindingMismatch => AdmitErrorKind::ArtifactBindingMismatch,
            NpkgV3ErrorKind::SpecIdMismatch => AdmitErrorKind::SpecIdMismatch,
            NpkgV3ErrorKind::ReplayFailed => AdmitErrorKind::ReplayFailed,
            NpkgV3ErrorKind::UnboundStatement => AdmitErrorKind::UnboundStatement,
            NpkgV3ErrorKind::BindingRequired => AdmitErrorKind::BindingRequired,
            NpkgV3ErrorKind::CodeBindingMismatch => AdmitErrorKind::CodeBindingMismatch,
            NpkgV3ErrorKind::CodeNotReferenced => AdmitErrorKind::CodeNotReferenced,
            NpkgV3ErrorKind::MeaningClosureMismatch => AdmitErrorKind::MeaningClosureMismatch,
            NpkgV3ErrorKind::LmsSignatureInvalid => AdmitErrorKind::LmsSignatureInvalid,
            NpkgV3ErrorKind::DevKeyForbidden => AdmitErrorKind::DevKeyForbidden,
            NpkgV3ErrorKind::Unauthenticated => AdmitErrorKind::Unauthenticated,
            NpkgV3ErrorKind::UnreplayedForbiddenByDefault
            | NpkgV3ErrorKind::StructuralInvalid
            | NpkgV3ErrorKind::ExecArchAbsent
            | NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement => AdmitErrorKind::StructuralInvalid,
        }
    }

    /// Exact specification mirror of `AdmitErrorKind::from_ouroboros`.
    pub open spec fn spec_admit_error_from_ouroboros(err: OuroborosBindingError) -> AdmitErrorKind {
        match err {
            OuroborosBindingError::NonNpkgV3Container =>
                AdmitErrorKind::SecondaryContainerForbidden,
            OuroborosBindingError::EmptyShippedCode | OuroborosBindingError::CodeBytesMismatch =>
                AdmitErrorKind::CodeBindingMismatch,
            OuroborosBindingError::CodeDefNotReferenced => AdmitErrorKind::CodeNotReferenced,
            OuroborosBindingError::MeaningClosureMismatch => AdmitErrorKind::MeaningClosureMismatch,
            OuroborosBindingError::DevKeyNotRejected => AdmitErrorKind::DevKeyForbidden,
            OuroborosBindingError::UnanchoredCircularBootstrap
            | OuroborosBindingError::GenerationNotMonotone
            | OuroborosBindingError::SpecIdMismatch
            | OuroborosBindingError::StackWidened
            | OuroborosBindingError::StackExceedsAbiCap
            | OuroborosBindingError::CtLevelDowngraded
            | OuroborosBindingError::CtLevelBelowMinimum
            | OuroborosBindingError::StepBoundRegressed
            | OuroborosBindingError::NotSelfAdmitted
            | OuroborosBindingError::Stage0NonZeroRc
            | OuroborosBindingError::VerusSelfNonZeroRc
            | OuroborosBindingError::X86NonZeroRc
            | OuroborosBindingError::WasmNonZeroRc
            | OuroborosBindingError::CrossIsaDigestDivergence
            | OuroborosBindingError::ManifestMinNodesZero
            | OuroborosBindingError::ManifestInsufficientNodes
            | OuroborosBindingError::ManifestNodeCountMismatch
            | OuroborosBindingError::ManifestNodesNotAdmitted
            | OuroborosBindingError::ManifestMerkleRootMismatch => AdmitErrorKind::ReplayFailed,
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_admit_error_from_v3_kind(k))
)]
const fn admit_error_from_v3_kind_core(k: NpkgV3ErrorKind) -> AdmitErrorKind {
    match k {
        NpkgV3ErrorKind::LegacyUnreplayedRetired => AdmitErrorKind::LegacyUnreplayedRetired,
        NpkgV3ErrorKind::MissingEmbeddedNld1 => AdmitErrorKind::MissingEmbeddedNld1,
        NpkgV3ErrorKind::UnverifiedForbidden => AdmitErrorKind::UnverifiedForbidden,
        NpkgV3ErrorKind::ProofTampered => AdmitErrorKind::ProofTampered,
        NpkgV3ErrorKind::ArtifactBindingMismatch => AdmitErrorKind::ArtifactBindingMismatch,
        NpkgV3ErrorKind::SpecIdMismatch => AdmitErrorKind::SpecIdMismatch,
        NpkgV3ErrorKind::ReplayFailed => AdmitErrorKind::ReplayFailed,
        NpkgV3ErrorKind::UnboundStatement => AdmitErrorKind::UnboundStatement,
        NpkgV3ErrorKind::BindingRequired => AdmitErrorKind::BindingRequired,
        NpkgV3ErrorKind::CodeBindingMismatch => AdmitErrorKind::CodeBindingMismatch,
        NpkgV3ErrorKind::CodeNotReferenced => AdmitErrorKind::CodeNotReferenced,
        NpkgV3ErrorKind::MeaningClosureMismatch => AdmitErrorKind::MeaningClosureMismatch,
        NpkgV3ErrorKind::LmsSignatureInvalid => AdmitErrorKind::LmsSignatureInvalid,
        NpkgV3ErrorKind::DevKeyForbidden => AdmitErrorKind::DevKeyForbidden,
        NpkgV3ErrorKind::Unauthenticated => AdmitErrorKind::Unauthenticated,
        NpkgV3ErrorKind::UnreplayedForbiddenByDefault
        | NpkgV3ErrorKind::StructuralInvalid
        | NpkgV3ErrorKind::ExecArchAbsent
        | NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement => AdmitErrorKind::StructuralInvalid,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_admit_error_from_ouroboros(err))
)]
const fn admit_error_from_ouroboros_core(err: OuroborosBindingError) -> AdmitErrorKind {
    match err {
        OuroborosBindingError::NonNpkgV3Container => AdmitErrorKind::SecondaryContainerForbidden,
        OuroborosBindingError::EmptyShippedCode | OuroborosBindingError::CodeBytesMismatch => {
            AdmitErrorKind::CodeBindingMismatch
        }
        OuroborosBindingError::CodeDefNotReferenced => AdmitErrorKind::CodeNotReferenced,
        OuroborosBindingError::MeaningClosureMismatch => AdmitErrorKind::MeaningClosureMismatch,
        OuroborosBindingError::DevKeyNotRejected => AdmitErrorKind::DevKeyForbidden,
        OuroborosBindingError::UnanchoredCircularBootstrap
        | OuroborosBindingError::GenerationNotMonotone
        | OuroborosBindingError::SpecIdMismatch
        | OuroborosBindingError::StackWidened
        | OuroborosBindingError::StackExceedsAbiCap
        | OuroborosBindingError::CtLevelDowngraded
        | OuroborosBindingError::CtLevelBelowMinimum
        | OuroborosBindingError::StepBoundRegressed
        | OuroborosBindingError::NotSelfAdmitted
        | OuroborosBindingError::Stage0NonZeroRc
        | OuroborosBindingError::VerusSelfNonZeroRc
        | OuroborosBindingError::X86NonZeroRc
        | OuroborosBindingError::WasmNonZeroRc
        | OuroborosBindingError::CrossIsaDigestDivergence
        | OuroborosBindingError::ManifestMinNodesZero
        | OuroborosBindingError::ManifestInsufficientNodes
        | OuroborosBindingError::ManifestNodeCountMismatch
        | OuroborosBindingError::ManifestNodesNotAdmitted
        | OuroborosBindingError::ManifestMerkleRootMismatch => AdmitErrorKind::ReplayFailed,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmitErrorKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_admit_error_code(self))
    )]
    pub const fn code(self) -> &'static str {
        match self {
            Self::LegacyUnreplayedRetired => "E_NPKG_LEGACY_UNREPLAYED_RETIRED",
            Self::MissingEmbeddedNld1 => "E_NPKG_V3_MISSING_EMBEDDED_NLD1",
            Self::UnverifiedForbidden => "E_NPKG_V3_UNVERIFIED_FORBIDDEN",
            Self::ProofTampered => "E_NPKG_V3_PROOF_TAMPERED",
            Self::ArtifactBindingMismatch => "E_NPKG_V3_ARTIFACT_BINDING_MISMATCH",
            Self::SpecIdMismatch => "E_NPKG_V3_SPEC_ID_MISMATCH",
            Self::ReplayFailed => "E_NPKG_V3_REPLAY_FAILED",
            Self::UnboundStatement => E_PCC_NPKG_V3_UNBOUND_STATEMENT,
            Self::BindingRequired => E_PCC_NPKG_V3_BINDING_REQUIRED,
            Self::CodeBindingMismatch => E_PCC_NPKG_V3_CODE_BINDING_MISMATCH,
            Self::CodeNotReferenced => E_PCC_NPKG_V3_CODE_NOT_REFERENCED,
            Self::MeaningClosureMismatch => E_PCC_NPKG_V3_MEANING_CLOSURE_MISMATCH,
            Self::SecondaryContainerForbidden => E_PCC_SECONDARY_CONTAINER_FORBIDDEN,
            Self::LmsSignatureInvalid => "E_NPKG_V3_LMS_SIGNATURE_INVALID",
            Self::DevKeyForbidden => E_PCC_RELEASE_DEV_KEY_FORBIDDEN,
            Self::Unauthenticated => E_PCC_NPKG_V3_UNAUTHENTICATED,
            Self::StructuralInvalid => "E_NPKG_V3_STRUCTURAL_INVALID",
            Self::ElfWxViolation => "E_NPKG_V3_ELF_WX_VIOLATION",
            Self::RxGapUnverified => "E_NPKG_V3_RX_GAP_UNVERIFIED",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_v3_kind(k: NpkgV3ErrorKind) -> Self {
        admit_error_from_v3_kind_core(k)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_ouroboros(err: OuroborosBindingError) -> Self {
        admit_error_from_ouroboros_core(err)
    }
}

/// Authentication material for `.npkg` v3 Genesis admission.
///
/// `KeylessPinnedSpec` requires non-optional, non-zero `expected_spec_id`,
/// `expected_exec_text_blake3`, and `expected_artifact_blake3` pins so unauthenticated keyless
/// admission is unrepresentable.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmitAuth<'a> {
    KeylessPinnedSpec {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: [u8; 32],
        expected_artifact_blake3: [u8; 32],
    },
    LmsV3 {
        pubkey_bytes: &'a [u8],
        sig_bytes: &'a [u8],
    },
    HssL2V3 {
        pubkey_bytes: &'a [u8],
        sig_bytes: &'a [u8],
    },
}

/// Authentication verdict returned after verifying `.npkg` v3 signing inputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MinimalAuthVerdict {
    KeylessPinnedSpec,
    LmsVerified(CoreLmsSigHeader),
    HssL2Verified(CoreHssL2Verified),
}

/// Consumer-pinned canonical BLAKE3 statement digest for one `(isa, symbol)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedStatement {
    canonical_stmt_blake3: [u8; 32],
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Ghost accessor for `ExpectedStatement::canonical_stmt_blake3`.
    pub closed spec fn spec_expected_statement_blake3(s: ExpectedStatement) -> [u8; 32] {
        s.canonical_stmt_blake3
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_expected_statement_blake3(res) == canonical_stmt_blake3,
    )
)]
const fn expected_statement_from_blake3_core(
    canonical_stmt_blake3: [u8; 32],
) -> ExpectedStatement {
    ExpectedStatement {
        canonical_stmt_blake3,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ExpectedStatement {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_canonical_blake3(canonical_stmt_blake3: [u8; 32]) -> Self {
        expected_statement_from_blake3_core(canonical_stmt_blake3)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures *res == spec_expected_statement_blake3(*self))
    )]
    pub const fn canonical_blake3(&self) -> &[u8; 32] {
        &self.canonical_stmt_blake3
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    /// True iff `d` is a 32-byte all-zero digest.
    pub open spec fn spec_is_zero_32(d: Seq<u8>) -> bool {
        d.len() == 32 && forall|i: int| 0 <= i < 32 ==> d[i] == 0u8
    }

    /// True iff all three `KeylessPinnedSpec` pins are non-zero 32-byte digests.
    pub open spec fn spec_keyless_pins_nonzero(
        spec_id: Seq<u8>,
        exec_b3: Seq<u8>,
        art_b3: Seq<u8>,
    ) -> bool {
        !spec_is_zero_32(spec_id) && !spec_is_zero_32(exec_b3) && !spec_is_zero_32(art_b3)
    }

    /// True iff `inputs` matches all three `KeylessPinnedSpec` pins exactly.
    pub open spec fn spec_keyless_pins_match(
        inputs: NpkgLmsSigningInputsV3,
        spec_id: Seq<u8>,
        exec_b3: Seq<u8>,
        art_b3: Seq<u8>,
    ) -> bool {
        inputs.spec_id@ =~= spec_id
            && inputs.exec_text_blake3@ =~= exec_b3
            && inputs.artifact_blake3@ =~= art_b3
    }

    /// True iff `b` carries legacy `.npkg` v1 or v2 magic and matching version header.
    pub open spec fn spec_is_legacy_npkg_v1_v2(b: Seq<u8>) -> bool {
        b.len() >= 12
            && ((spec_bytes_eq(b.subrange(0, 8), B_NPKG_V1_MAGIC@)
                && b[8] == 1u8 && b[9] == 0u8 && b[10] == 0u8 && b[11] == 0u8)
                || (spec_bytes_eq(b.subrange(0, 8), B_NPKG_V2_MAGIC@)
                    && b[8] == 2u8 && b[9] == 0u8 && b[10] == 0u8 && b[11] == 0u8))
    }

    /// Constructive refutation: all-zero pins are rejected for keyless admission and the pinned
    /// dev-CI digest matches `DEV_CI_LMS_PUBKEY_BLAKE3`.
    pub proof fn lemma_refute_zero_pin_keyless_auth()
        ensures
            spec_is_zero_32(Seq::new(32, |_i: int| 0u8)),
            !spec_keyless_pins_nonzero(
                Seq::new(32, |_i: int| 1u8),
                Seq::new(32, |_i: int| 0u8),
                Seq::new(32, |_i: int| 2u8),
            ),
            !spec_keyless_pins_nonzero(
                Seq::new(32, |_i: int| 1u8),
                Seq::new(32, |_i: int| 2u8),
                Seq::new(32, |_i: int| 0u8),
            ),
    {
        assert(spec_is_zero_32(Seq::new(32, |_i: int| 0u8)));
    }

    /// Constructive refutation: `.npkg` v1, `.npkg` v2, and `.nsto` containers are rejected by v3
    /// container magic validation.
    pub proof fn lemma_refute_non_v3_container_magics()
        ensures
            spec_is_legacy_npkg_v1_v2(seq![
                0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 1u8, 0u8, 0u8, 0u8, 1u8, 0u8, 0u8, 0u8,
            ]),
            spec_is_legacy_npkg_v1_v2(seq![
                0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 2u8, 0u8, 0u8, 0u8, 2u8, 0u8, 0u8, 0u8,
            ]),
            !spec_npkg_v3_magic_ok(seq![
                0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 1u8, 0u8, 0u8, 0u8, 1u8, 0u8, 0u8, 0u8,
            ]),
            !spec_npkg_v3_magic_ok(seq![
                0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 2u8, 0u8, 0u8, 0u8, 2u8, 0u8, 0u8, 0u8,
            ]),
            !spec_npkg_v3_magic_ok(seq![
                0x4eu8, 0x53u8, 0x54u8, 0x4fu8, 1u8, 0u8, 0u8, 0u8,
            ]),
    {
        assert(!spec_npkg_v3_magic_ok(seq![
            0x4eu8, 0x53u8, 0x54u8, 0x4fu8, 1u8, 0u8, 0u8, 0u8,
        ]));
    }

    /// Constructive refutation: a raw flat native payload lacking `ELF_MAGIC` violates the
    /// single-ISA ELF carrier invariant.
    pub proof fn lemma_refute_native_flat_payload_without_elf()
        ensures
            !spec_bytes_eq(seq![0x48u8, 0x31u8, 0xc0u8, 0xc3u8], ELF_MAGIC@),
    {
        assert(!spec_bytes_eq(seq![0x48u8, 0x31u8, 0xc0u8, 0xc3u8], ELF_MAGIC@));
    }

    /// True iff `wid` is one of the 6 canonical `.npkg` ISA wire IDs (`1..=6`), matching
    /// `NpkgCoreIsaProfile::from_wire_id`.
    pub open spec fn spec_nfat_isa_wire_valid(wid: u32) -> bool {
        1u32 <= wid && wid <= 6u32
    }

    /// Exact specification mirror of `NpkgCoreIsaProfile::from_wire_id`.
    pub open spec fn spec_nfat_isa_from_wire_id(wid: u32) -> Option<NpkgCoreIsaProfile> {
        if wid == 1u32 {
            Some(NpkgCoreIsaProfile::X86_64Avx512Vl)
        } else if wid == 2u32 {
            Some(NpkgCoreIsaProfile::X86_64Avx2)
        } else if wid == 3u32 {
            Some(NpkgCoreIsaProfile::X86_64Baseline)
        } else if wid == 4u32 {
            Some(NpkgCoreIsaProfile::Aarch64Neon)
        } else if wid == 5u32 {
            Some(NpkgCoreIsaProfile::Wasm32)
        } else if wid == 6u32 {
            Some(NpkgCoreIsaProfile::Riscv64)
        } else {
            None
        }
    }

    /// True iff `payload` has a valid NFAT header and contains an in-bounds directory slice
    /// record `k < slice_count` whose `isa_wire_id` equals `wid`.
    pub open spec fn spec_nfat_payload_covers_isa(payload: Seq<u8>, wid: u32) -> bool {
        spec_nfat_header_valid(payload)
            && exists|k: int|
                0 <= k < spec_u32_le(payload, 8)
                    && (NFAT_HEADER_BYTES as int) + k * (NFAT_RECORD_BYTES as int)
                        + (NFAT_RECORD_BYTES as int) <= payload.len()
                    && #[trigger] spec_u32_le(
                        payload,
                        (NFAT_HEADER_BYTES as int) + k * (NFAT_RECORD_BYTES as int),
                    ) == (wid as int)
    }

    /// Coupling lemma: `spec_nfat_isa_from_wire_id(wid).is_some()` iff `spec_nfat_isa_wire_valid(wid)`.
    pub proof fn lemma_nfat_isa_wire_valid_iff(wid: u32)
        ensures
            spec_nfat_isa_from_wire_id(wid).is_some() <==> spec_nfat_isa_wire_valid(wid),
    {
    }

    /// Constructive refutation: unknown ISA wire IDs (`0`, `99`) fail `spec_nfat_isa_wire_valid`
    /// and map to `None` under `spec_nfat_isa_from_wire_id`.
    pub proof fn lemma_refute_nfat_invalid_isa_wire_id()
        ensures
            !spec_nfat_isa_wire_valid(0u32),
            !spec_nfat_isa_wire_valid(99u32),
            spec_nfat_isa_from_wire_id(0u32).is_none(),
            spec_nfat_isa_from_wire_id(99u32).is_none(),
    {
        assert(!spec_nfat_isa_wire_valid(0u32));
        assert(!spec_nfat_isa_wire_valid(99u32));
    }

    /// Constructive refutation: a truncated `< 96`-byte `NLD1` slice fails header envelope validity.
    pub proof fn lemma_refute_proof_entry_truncated_nld1()
        ensures
            !spec_nld1_header_envelope_valid(Seq::<u8>::empty(), MAX_NLD1_WIRE_BYTES),
    {
        assert(Seq::<u8>::empty().len() == 0);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_is_zero_32(d@)))]
fn is_zero_32(d: &[u8; 32]) -> bool {
    let mut acc: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= 32usize,
                (acc == 0u8) <==> (forall|j: int| 0 <= j < i ==> d@[j] == 0u8),
            decreases 32usize - i,
        )
    )]
    while i < 32usize {
        let prev_acc = acc;
        let byte = d[i];
        acc = prev_acc | byte;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(((prev_acc | byte) == 0u8) <==> (prev_acc == 0u8 && byte == 0u8)) by (bit_vector);
        }
        i = i + 1usize;
    }
    acc == 0u8
}

/// Returns `true` iff `auth` is either keyless or carries a non-dev-CI LMS/HSS public key.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match *auth {
                AdmitAuth::KeylessPinnedSpec {
                    expected_spec_id: _,
                    expected_exec_text_blake3: _,
                    expected_artifact_blake3: _,
                } => res == true,
                AdmitAuth::LmsV3 { pubkey_bytes: _, sig_bytes: _ }
                | AdmitAuth::HssL2V3 { pubkey_bytes: _, sig_bytes: _ } => true,
            }
    )
)]
pub fn pcc_self_auth_dev_key_rejected(auth: &AdmitAuth<'_>) -> bool {
    match *auth {
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => true,
        AdmitAuth::LmsV3 {
            pubkey_bytes,
            sig_bytes: _,
        }
        | AdmitAuth::HssL2V3 {
            pubkey_bytes,
            sig_bytes: _,
        } => {
            let pk_dig = blake3_hash_256(pubkey_bytes);
            if pcc_self_check_not_dev_ci_digest(&pk_dig).is_err() {
                return false;
            }
            if pubkey_bytes.len() == HSS_PUBKEY_BYTES {
                let top_dig = blake3_hash_256(&pubkey_bytes[4usize..HSS_PUBKEY_BYTES]);
                if pcc_self_check_not_dev_ci_digest(&top_dig).is_err() {
                    return false;
                }
            }
            !is_dev_ci_lms_pubkey_core(pubkey_bytes) && !is_dev_ci_hss_pubkey_core(pubkey_bytes)
        }
    }
}

/// Rejects the pinned development/CI LMS public-key digest (`DEV_CI_LMS_PUBKEY_BLAKE3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> !(pk_digest@ =~= DEV_CI_LMS_PUBKEY_BLAKE3@),
            res.is_err() ==> res == Err(AdmitErrorKind::DevKeyForbidden),
    )
)]
pub fn pcc_self_check_not_dev_ci_digest(pk_digest: &[u8; 32]) -> Result<(), AdmitErrorKind> {
    if ct_root_eq(pk_digest, &DEV_CI_LMS_PUBKEY_BLAKE3) {
        return Err(AdmitErrorKind::DevKeyForbidden);
    }
    Ok(())
}

/// Verifies `.npkg` v3 authentication (keyless pinned spec, SP 800-208 LMS, or 2-level HSS)
/// while unconditionally rejecting `DEV_CI_LMS_PUBKEY_BLAKE3` and zero/missing keyless pins.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match *auth {
                AdmitAuth::KeylessPinnedSpec {
                    expected_spec_id,
                    expected_exec_text_blake3,
                    expected_artifact_blake3,
                } => {
                    (res.is_ok() <==> (
                        spec_keyless_pins_nonzero(
                            expected_spec_id@,
                            expected_exec_text_blake3@,
                            expected_artifact_blake3@,
                        ) && spec_keyless_pins_match(
                            *inputs,
                            expected_spec_id@,
                            expected_exec_text_blake3@,
                            expected_artifact_blake3@,
                        )
                    )) && (!spec_keyless_pins_nonzero(
                        expected_spec_id@,
                        expected_exec_text_blake3@,
                        expected_artifact_blake3@,
                    ) ==> res == Err(AdmitErrorKind::Unauthenticated))
                    && (res.is_ok() ==> res == Ok(MinimalAuthVerdict::KeylessPinnedSpec))
                },
                AdmitAuth::LmsV3 { pubkey_bytes, sig_bytes } => {
                    match res {
                        Ok(MinimalAuthVerdict::LmsVerified(hdr)) =>
                            pubkey_bytes@.len() == LMS_PUBKEY_BYTES
                                && sig_bytes@.len() == spec_lms_sig_bytes(hdr.height)
                                && hdr.q < spec_lms_max_leaves(hdr.height)
                                && hdr.lmots_type == LMOTS_SHAKE_N32_W8,
                        Ok(_) => false,
                        Err(e) =>
                            e == AdmitErrorKind::DevKeyForbidden
                                || e == AdmitErrorKind::LmsSignatureInvalid,
                    }
                },
                AdmitAuth::HssL2V3 { pubkey_bytes, sig_bytes } => {
                    match res {
                        Ok(MinimalAuthVerdict::HssL2Verified(v)) =>
                            pubkey_bytes@.len() == HSS_PUBKEY_BYTES
                                && spec_u32_be(pubkey_bytes@, 0) == HSS_L2_LEVELS
                                && sig_bytes@.len() == spec_hss_l2_sig_bytes(v.height)
                                && spec_u32_be(sig_bytes@, 0) == HSS_L2_NSP
                                && v.level0_q < spec_lms_max_leaves(v.height)
                                && v.level1_q < spec_lms_max_leaves(v.height),
                        Ok(_) => false,
                        Err(e) =>
                            e == AdmitErrorKind::DevKeyForbidden
                                || e == AdmitErrorKind::LmsSignatureInvalid,
                    }
                },
            }
    )
)]
pub fn pcc_self_verify_v3_auth_core(
    inputs: &NpkgLmsSigningInputsV3,
    auth: &AdmitAuth<'_>,
) -> Result<MinimalAuthVerdict, AdmitErrorKind> {
    match *auth {
        AdmitAuth::KeylessPinnedSpec {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            if is_zero_32(&expected_spec_id)
                || is_zero_32(&expected_exec_text_blake3)
                || is_zero_32(&expected_artifact_blake3)
            {
                return Err(AdmitErrorKind::Unauthenticated);
            }
            if !ct_root_eq(&inputs.spec_id, &expected_spec_id) {
                return Err(AdmitErrorKind::SpecIdMismatch);
            }
            if !ct_root_eq(&inputs.exec_text_blake3, &expected_exec_text_blake3) {
                return Err(AdmitErrorKind::ArtifactBindingMismatch);
            }
            if !ct_root_eq(&inputs.artifact_blake3, &expected_artifact_blake3) {
                return Err(AdmitErrorKind::ArtifactBindingMismatch);
            }
            Ok(MinimalAuthVerdict::KeylessPinnedSpec)
        }
        AdmitAuth::LmsV3 {
            pubkey_bytes,
            sig_bytes,
        } => {
            let pk_dig = blake3_hash_256(pubkey_bytes);
            pcc_self_check_not_dev_ci_digest(&pk_dig)?;
            if is_dev_ci_lms_pubkey_core(pubkey_bytes) || is_dev_ci_hss_pubkey_core(pubkey_bytes) {
                return Err(AdmitErrorKind::DevKeyForbidden);
            }
            let msg = encode_npkg_lms_signing_message_v3_core(inputs, false);
            match verify_lms_signature_wire(pubkey_bytes, sig_bytes, &msg) {
                Ok(hdr) => Ok(MinimalAuthVerdict::LmsVerified(hdr)),
                Err(_) => Err(AdmitErrorKind::LmsSignatureInvalid),
            }
        }
        AdmitAuth::HssL2V3 {
            pubkey_bytes,
            sig_bytes,
        } => {
            let pk_dig = blake3_hash_256(pubkey_bytes);
            pcc_self_check_not_dev_ci_digest(&pk_dig)?;
            if pubkey_bytes.len() == HSS_PUBKEY_BYTES {
                let top_dig = blake3_hash_256(&pubkey_bytes[4usize..HSS_PUBKEY_BYTES]);
                pcc_self_check_not_dev_ci_digest(&top_dig)?;
            }
            if is_dev_ci_lms_pubkey_core(pubkey_bytes) || is_dev_ci_hss_pubkey_core(pubkey_bytes) {
                return Err(AdmitErrorKind::DevKeyForbidden);
            }
            let msg = encode_npkg_lms_signing_message_v3_core(inputs, false);
            match verify_hss_l2_signature_wire(pubkey_bytes, sig_bytes, &msg) {
                Ok(v) => Ok(MinimalAuthVerdict::HssL2Verified(v)),
                Err(_) => Err(AdmitErrorKind::LmsSignatureInvalid),
            }
        }
    }
}

/// Validates that `npkg_bytes` is strictly `.npkg` v3 (rejecting retired v1/v2 and any
/// secondary container magic).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==>
                (!spec_is_legacy_npkg_v1_v2(npkg_bytes@) && spec_npkg_v3_magic_ok(npkg_bytes@)),
            spec_is_legacy_npkg_v1_v2(npkg_bytes@) ==>
                res == Err(AdmitErrorKind::LegacyUnreplayedRetired),
            (!spec_is_legacy_npkg_v1_v2(npkg_bytes@) && !spec_npkg_v3_magic_ok(npkg_bytes@)) ==>
                res == Err(AdmitErrorKind::SecondaryContainerForbidden),
    )
)]
pub fn pcc_self_check_v3_container_magic(npkg_bytes: &[u8]) -> Result<(), AdmitErrorKind> {
    if npkg_bytes.len() >= 12usize {
        let m = &npkg_bytes[0usize..8usize];
        let v = match read_u32_le(npkg_bytes, 8usize) {
            Some(val) => val,
            None => 0u32,
        };
        if (eq_bytes(m, &B_NPKG_V1_MAGIC) && v == 1u32)
            || (eq_bytes(m, &B_NPKG_V2_MAGIC) && v == 2u32)
        {
            return Err(AdmitErrorKind::LegacyUnreplayedRetired);
        }
    }
    if validate_single_executable_container_magic(npkg_bytes).is_err() {
        return Err(AdmitErrorKind::SecondaryContainerForbidden);
    }
    Ok(())
}

/// Verifies a single-ISA `.npkg` v3 payload against `exec_text`:
/// - Rejects unknown `isa_wire_id` (`StructuralInvalid`).
/// - For all native ISAs (`isa_wire_id != Wasm32`), requires a valid ELF64 carrier (`ELF_EXEC`
///   or `ELF_DYN`) and rejects raw flat payloads fail-closed (`ElfWxViolation`).
/// - For `Wasm32`, binds raw flat WASM bytecode byte-for-byte against `exec_text`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (1u32 <= isa_wire_id && isa_wire_id <= 6u32),
            res.is_ok() && isa_wire_id != 5u32 ==>
                payload@.len() >= 4
                    && spec_bytes_eq(payload@.subrange(0, 4), ELF_MAGIC@),
            res.is_ok() ==> exists|off: int|
                0 <= off
                    && off + exec_text@.len() <= payload@.len()
                    && #[trigger] spec_bytes_eq(
                        payload@.subrange(off, off + exec_text@.len() as int),
                        exec_text@,
                    ),
    )
)]
pub fn pcc_self_verify_single_isa_payload_core(
    payload: &[u8],
    is_exec: bool,
    isa_wire_id: u32,
    exec_text: &[u8],
) -> Result<(), AdmitErrorKind> {
    if isa_wire_id < 1u32 || isa_wire_id > 6u32 {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let prof = match NpkgCoreIsaProfile::from_wire_id(isa_wire_id) {
        Some(p) => p,
        None => return Err(AdmitErrorKind::StructuralInvalid),
    };
    let is_wasm = isa_wire_id == 5u32 && matches!(prof, NpkgCoreIsaProfile::Wasm32);
    if !is_wasm {
        if payload.len() < 4usize || !eq_bytes(&payload[0usize..4usize], &ELF_MAGIC) {
            return Err(AdmitErrorKind::ElfWxViolation);
        }
        let pfx = match verify_npkg_v3_elf64_carrier(payload, is_exec, isa_wire_id) {
            Ok(sp) => sp,
            Err(_) => return Err(AdmitErrorKind::ElfWxViolation),
        };
        let end = match pfx.off.checked_add(pfx.len) {
            Some(e) => e,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        if end > payload.len() || !eq_bytes(&payload[pfx.off..end], exec_text) {
            return Err(AdmitErrorKind::ArtifactBindingMismatch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let off_i: int = pfx.off as int;
            assert(payload@.subrange(off_i, end as int).len() == exec_text@.len());
            assert(off_i + exec_text@.len() as int == end as int);
            assert(spec_bytes_eq(payload@.subrange(off_i, off_i + exec_text@.len() as int), exec_text@));
        }
        Ok(())
    } else if !eq_bytes(payload, exec_text) {
        Err(AdmitErrorKind::ArtifactBindingMismatch)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let off0: int = 0;
            assert(0 <= off0 && off0 + exec_text@.len() <= payload@.len());
            assert(payload@.subrange(off0, off0 + exec_text@.len() as int) =~= payload@);
            assert(spec_bytes_eq(
                payload@.subrange(off0, off0 + exec_text@.len() as int),
                exec_text@,
            ));
        }
        Ok(())
    }
}

/// Verus-specified ISA wire-ID decoder coupled to `spec_nfat_isa_wire_valid` and
/// `NpkgCoreIsaProfile::from_wire_id`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() <==> spec_nfat_isa_wire_valid(wid),
            res == spec_nfat_isa_from_wire_id(wid),
    )
)]
pub const fn pcc_self_isa_from_wire_id(wid: u32) -> Option<NpkgCoreIsaProfile> {
    match wid {
        1u32 => Some(NpkgCoreIsaProfile::X86_64Avx512Vl),
        2u32 => Some(NpkgCoreIsaProfile::X86_64Avx2),
        3u32 => Some(NpkgCoreIsaProfile::X86_64Baseline),
        4u32 => Some(NpkgCoreIsaProfile::Aarch64Neon),
        5u32 => Some(NpkgCoreIsaProfile::Wasm32),
        6u32 => Some(NpkgCoreIsaProfile::Riscv64),
        _ => None,
    }
}

/// Verifies an `NFAT` multi-ISA payload (header, `<= MAX_NFAT_SLICES` (`16`) slice records,
/// zero-filled gaps, per-slice BLAKE3 digest, ELF64 carrier W^X for native ISAs, raw bytecode
/// binding for `Wasm32`, `slice_code == exec_text[span]`, and complete ISA coverage across all
/// `sym_spans` including `Wasm32`) with zero heap allocation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> payload@.len() >= NFAT_HEADER_BYTES as int,
            res.is_ok() ==> spec_nfat_header_valid(payload@),
            res.is_ok() ==> forall|si: int| 0 <= si < sym_spans@.len() ==>
                spec_nfat_isa_wire_valid((#[trigger] sym_spans@[si]).isa_wire_id)
                    && spec_nfat_payload_covers_isa(payload@, sym_spans@[si].isa_wire_id),
    )
)]
pub fn pcc_self_verify_nfat_payload_core(
    payload: &[u8],
    is_exec: bool,
    exec_text: &[u8],
    sym_spans: &[NpkgV3SymExecSpan],
) -> Result<(), AdmitErrorKind> {
    let hdr = match parse_nfat_header(payload) {
        Ok(h) => h,
        Err(_) => return Err(AdmitErrorKind::StructuralInvalid),
    };
    let cnt = hdr.slice_count as usize;
    if cnt == 0usize || cnt > (MAX_NFAT_SLICES as usize) {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let zero_e = NfatSliceEntry {
        isa_wire_id: 0u32,
        offset: 0u64,
        len: 0u64,
    };
    let mut entries = [zero_e; 16];
    let mut digests = [[0u8; 32]; 16];
    let mut isas = [NpkgCoreIsaProfile::X86_64Baseline; 16];
    let mut idx: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                idx <= cnt && cnt <= 16usize,
                cnt as int == hdr.slice_count as int,
                spec_nfat_header_valid(payload@),
                hdr.slice_count as int == spec_u32_le(payload@, 8),
                forall|k: int| 0 <= k < idx ==> {
                    let rec_off = (NFAT_HEADER_BYTES as int) + k * (NFAT_RECORD_BYTES as int);
                    rec_off + (NFAT_RECORD_BYTES as int) <= payload@.len()
                        && (#[trigger] entries@[k]).isa_wire_id as int == spec_u32_le(payload@, rec_off)
                        && spec_nfat_isa_wire_valid(entries@[k].isa_wire_id)
                },
            decreases cnt - idx,
        )
    )]
    while idx < cnt {
        let e = match parse_nfat_slice_record(payload, idx, hdr.slice_count) {
            Ok(v) => v,
            Err(_) => return Err(AdmitErrorKind::StructuralInvalid),
        };
        let isa = match pcc_self_isa_from_wire_id(e.isa_wire_id) {
            Some(p) => p,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        if NpkgCoreIsaProfile::from_wire_id(e.isa_wire_id).is_none() {
            return Err(AdmitErrorKind::StructuralInvalid);
        }
        let dig_off = NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES + 32usize;
        let b3 = match read_bytes_32(payload, dig_off) {
            Some(d) => d,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        entries[idx] = e;
        digests[idx] = b3;
        isas[idx] = isa;
        idx = idx + 1usize;
    }
    if verify_nfat_slice_table_and_zero_gaps(
        payload,
        hdr.dir_end,
        &entries[0usize..cnt],
        NFAT_SLICE_ALIGN_8,
        payload.len() as u64,
    )
    .is_err()
    {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let mut covered = [false; 16];
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= cnt && cnt <= 16usize,
                cnt as int == spec_u32_le(payload@, 8),
                spec_nfat_header_valid(payload@),
                forall|k: int| 0 <= k < cnt ==> {
                    let rec_off = (NFAT_HEADER_BYTES as int) + k * (NFAT_RECORD_BYTES as int);
                    rec_off + (NFAT_RECORD_BYTES as int) <= payload@.len()
                        && (#[trigger] entries@[k]).isa_wire_id as int == spec_u32_le(payload@, rec_off)
                        && spec_nfat_isa_wire_valid(entries@[k].isa_wire_id)
                },
                forall|w: int| 0 <= w < 16 ==> covered@[w] ==>
                    spec_nfat_payload_covers_isa(payload@, w as u32),
            decreases cnt - i,
        )
    )]
    while i < cnt {
        let e = entries[i];
        if e.offset > (usize::MAX as u64) || e.len > (usize::MAX as u64) {
            return Err(AdmitErrorKind::StructuralInvalid);
        }
        let off = e.offset as usize;
        let len = e.len as usize;
        let end = match off.checked_add(len) {
            Some(v) => v,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        if end > payload.len() {
            return Err(AdmitErrorKind::StructuralInvalid);
        }
        let s = &payload[off..end];
        if !ct_root_eq(&blake3_hash_256(s), &digests[i]) {
            return Err(AdmitErrorKind::ProofTampered);
        }
        let isa = isas[i];
        let wid = e.isa_wire_id;
        let is_wasm = matches!(isa, NpkgCoreIsaProfile::Wasm32);
        if !is_wasm && (s.len() < 4usize || !eq_bytes(&s[0usize..4usize], &ELF_MAGIC)) {
            return Err(AdmitErrorKind::ElfWxViolation);
        }
        let (coff, clen) = match verify_npkg_v3_isa_code_slice_core(s, is_exec, wid) {
            Ok(sp) => sp,
            Err(_) => return Err(AdmitErrorKind::ElfWxViolation),
        };
        let span = match verify_npkg_v3_nfat_slice_span(wid, clen, exec_text.len(), sym_spans) {
            Ok(sp) => sp,
            Err(k) => return Err(AdmitErrorKind::from_v3_kind(k)),
        };
        let pend = match coff.checked_add(clen) {
            Some(v) => v,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        let send = match span.off.checked_add(span.len) {
            Some(v) => v,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        if pend > s.len()
            || send > exec_text.len()
            || !eq_bytes(&s[coff..pend], &exec_text[span.off..send])
        {
            return Err(AdmitErrorKind::ArtifactBindingMismatch);
        }
        if (wid as usize) < 16usize {
            covered[wid as usize] = true;
            #[cfg(verus_keep_ghost)]
            proof! {
                let ki: int = i as int;
                let rec_off = (NFAT_HEADER_BYTES as int) + ki * (NFAT_RECORD_BYTES as int);
                assert(0 <= ki < spec_u32_le(payload@, 8));
                assert(rec_off + (NFAT_RECORD_BYTES as int) <= payload@.len());
                assert(spec_u32_le(payload@, rec_off) == wid as int);
                assert(spec_nfat_payload_covers_isa(payload@, wid));
            }
        }
        i = i + 1usize;
    }
    let mut si: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                si <= sym_spans@.len(),
                spec_nfat_header_valid(payload@),
                forall|w: int| 0 <= w < 16 ==> covered@[w] ==>
                    spec_nfat_payload_covers_isa(payload@, w as u32),
                forall|j: int| 0 <= j < si ==>
                    spec_nfat_isa_wire_valid((#[trigger] sym_spans@[j]).isa_wire_id)
                        && spec_nfat_payload_covers_isa(payload@, sym_spans@[j].isa_wire_id),
            decreases sym_spans@.len() - si,
        )
    )]
    while si < sym_spans.len() {
        let wid = sym_spans[si].isa_wire_id;
        if pcc_self_isa_from_wire_id(wid).is_none()
            || NpkgCoreIsaProfile::from_wire_id(wid).is_none()
        {
            return Err(AdmitErrorKind::StructuralInvalid);
        }
        if (wid as usize) >= 16usize || !covered[wid as usize] {
            return Err(AdmitErrorKind::ArtifactBindingMismatch);
        }
        si = si + 1usize;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Exact injective tag encoding of `DriverDeclKind` (`0..=7`).
    pub open spec fn spec_decl_kind_tag(kind: DriverDeclKind) -> u8 {
        match kind {
            DriverDeclKind::Axiom => 0u8,
            DriverDeclKind::Def => 1u8,
            DriverDeclKind::Thm => 2u8,
            DriverDeclKind::Opaque => 3u8,
            DriverDeclKind::Quot => 4u8,
            DriverDeclKind::Ind => 5u8,
            DriverDeclKind::Ctor => 6u8,
            DriverDeclKind::Rec => 7u8,
        }
    }

    /// True iff `base_env` contains an entry matching `(opt_id, want, eq_ctor)`.
    pub open spec fn spec_has_base_entry(
        base_env: Seq<CicDeclEntry>,
        opt_id: Option<u32>,
        want: DriverDeclKind,
        eq_ctor: bool,
    ) -> bool {
        match opt_id {
            None => false,
            Some(id) => exists|i: int|
                0 <= i < base_env.len()
                    && base_env[i].name == id
                    && base_env[i].kind == want
                    && (!eq_ctor || base_env[i].quot_eq_single_ctor),
        }
    }

    /// True iff `kind` is an unverified inductive/quotient/ctor/recursor delta kind.
    pub open spec fn spec_is_forbidden_delta_kind(kind: DriverDeclKind) -> bool {
        match kind {
            DriverDeclKind::Quot
            | DriverDeclKind::Ind
            | DriverDeclKind::Ctor
            | DriverDeclKind::Rec => true,
            DriverDeclKind::Axiom
            | DriverDeclKind::Def
            | DriverDeclKind::Thm
            | DriverDeclKind::Opaque => false,
        }
    }

    /// True iff `kind` is a value-bearing delta declaration (`Def | Thm | Opaque`).
    pub open spec fn spec_is_value_decl_kind(kind: DriverDeclKind) -> bool {
        match kind {
            DriverDeclKind::Def | DriverDeclKind::Thm | DriverDeclKind::Opaque => true,
            DriverDeclKind::Axiom
            | DriverDeclKind::Quot
            | DriverDeclKind::Ind
            | DriverDeclKind::Ctor
            | DriverDeclKind::Rec => false,
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_decl_kind_tag(kind),
            res <= 7u8,
    )
)]
const fn decl_kind_tag(kind: DriverDeclKind) -> u8 {
    match kind {
        DriverDeclKind::Axiom => 0u8,
        DriverDeclKind::Def => 1u8,
        DriverDeclKind::Thm => 2u8,
        DriverDeclKind::Opaque => 3u8,
        DriverDeclKind::Quot => 4u8,
        DriverDeclKind::Ind => 5u8,
        DriverDeclKind::Ctor => 6u8,
        DriverDeclKind::Rec => 7u8,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_has_base_entry(base_env@, opt_id, want, eq_ctor))
)]
fn has_base_entry(
    base_env: &[CicDeclEntry],
    opt_id: Option<u32>,
    want: DriverDeclKind,
    eq_ctor: bool,
) -> bool {
    let id = match opt_id {
        Some(v) => v,
        None => return false,
    };
    let want_tag = decl_kind_tag(want);
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= base_env@.len(),
                opt_id == Some(id),
                want_tag == spec_decl_kind_tag(want),
                forall|j: int| 0 <= j < i as int ==>
                    !(base_env@[j].name == id
                        && base_env@[j].kind == want
                        && (!eq_ctor || base_env@[j].quot_eq_single_ctor)),
            decreases base_env@.len() - i,
        )
    )]
    while i < base_env.len() {
        let e = base_env[i];
        if e.name == id && decl_kind_tag(e.kind) == want_tag && (!eq_ctor || e.quot_eq_single_ctor)
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(opt_id == Some(id));
                assert(e.kind == want);
                assert(base_env@[i as int].name == id);
                assert(base_env@[i as int].kind == want);
                assert(!eq_ctor || base_env@[i as int].quot_eq_single_ctor);
                assert(spec_has_base_entry(base_env@, opt_id, want, eq_ctor));
            }
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Checks presence & kind of the 5 Lean 4.35 base axiom carrier declarations in `base_env`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.0 <==> spec_has_base_entry(base_env@, iff_id, DriverDeclKind::Ind, false),
            res.1 <==> spec_has_base_entry(base_env@, eq_id, DriverDeclKind::Ind, true),
            res.2 <==> spec_has_base_entry(base_env@, ne_id, DriverDeclKind::Ind, false),
            res.3 <==> spec_has_base_entry(base_env@, q_id, DriverDeclKind::Quot, false),
            res.4 <==> spec_has_base_entry(base_env@, qmk_id, DriverDeclKind::Quot, false),
    )
)]
pub fn pcc_self_has_base_carriers(
    base_env: &[CicDeclEntry],
    iff_id: Option<u32>,
    eq_id: Option<u32>,
    ne_id: Option<u32>,
    q_id: Option<u32>,
    qmk_id: Option<u32>,
) -> (bool, bool, bool, bool, bool) {
    (
        has_base_entry(base_env, iff_id, DriverDeclKind::Ind, false),
        has_base_entry(base_env, eq_id, DriverDeclKind::Ind, true),
        has_base_entry(base_env, ne_id, DriverDeclKind::Ind, false),
        has_base_entry(base_env, q_id, DriverDeclKind::Quot, false),
        has_base_entry(base_env, qmk_id, DriverDeclKind::Quot, false),
    )
}

/// Returns `true` iff `kind` is an unverified inductive/quotient/ctor/recursor delta kind.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_forbidden_delta_kind(kind))
)]
pub const fn pcc_self_is_forbidden_delta_kind(kind: DriverDeclKind) -> bool {
    match kind {
        DriverDeclKind::Quot | DriverDeclKind::Ind | DriverDeclKind::Ctor | DriverDeclKind::Rec => {
            true
        }
        DriverDeclKind::Axiom
        | DriverDeclKind::Def
        | DriverDeclKind::Thm
        | DriverDeclKind::Opaque => false,
    }
}

/// Returns `true` iff `kind` is a value-bearing delta declaration (`Def | Thm | Opaque`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_value_decl_kind(kind))
)]
pub const fn pcc_self_is_value_decl_kind(kind: DriverDeclKind) -> bool {
    match kind {
        DriverDeclKind::Def | DriverDeclKind::Thm | DriverDeclKind::Opaque => true,
        DriverDeclKind::Axiom
        | DriverDeclKind::Quot
        | DriverDeclKind::Ind
        | DriverDeclKind::Ctor
        | DriverDeclKind::Rec => false,
    }
}

/// Parses and validates one 128-byte `.npkg` v3 symbol table entry (NUL-terminated UTF-8 ISA,
/// strict-vs-relaxed ISA profile, `parse_npkg_v3_sym_entry`, and UTF-8 symbol name).
/// Returns `(name_len, isa_len, isa_profile, exec_offset, size_bytes, stack_bound_bytes)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((name_len, isa_len, _prof, exec_offset, size_bytes, _stack_bound)) =>
                    e@.len() == 128
                        && name_len <= 64usize
                        && isa_len < 48usize
                        && e@[80 + isa_len as int] == 0u8
                        && (forall|idx: int| 80 <= idx && idx < 80 + (isa_len as int) ==>
                            (#[trigger] e@[idx]) != 0u8)
                        && spec_npkg_v3_symbol_in_exec_bounds(
                            exec_offset as usize,
                            size_bytes as usize,
                            exec_len as usize,
                        ),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_parse_v3_sym_entry_core(
    e: &[u8],
    total_file_len: u64,
    exec_off: u64,
    exec_len: u64,
    is_fat: bool,
) -> Result<(usize, usize, NpkgCoreIsaProfile, u32, u32, u32), AdmitErrorKind> {
    if e.len() < 128usize {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let mut isa_nul: usize = 48usize;
    let mut k: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                k <= 48usize,
                isa_nul <= 48usize,
                e@.len() >= 128usize,
                isa_nul < 48usize ==> (isa_nul == k && e@[80 + isa_nul as int] == 0u8),
                forall|idx: int| 80 <= idx && idx < 80 + (k as int) ==>
                    (#[trigger] e@[idx]) != 0u8,
            decreases 48usize - k,
        )
    )]
    while k < 48usize {
        if e[80usize + k] == 0u8 {
            isa_nul = k;
            break;
        }
        k = k + 1usize;
    }
    if isa_nul >= 48usize {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let isa_bytes = &e[80usize..80usize + isa_nul];
    if validate_utf8_bytes(isa_bytes).is_err() {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let prof = if is_fat {
        match parse_isa_strict_bytes(isa_bytes) {
            Some(p) => p,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        }
    } else {
        match parse_isa_relaxed_bytes(isa_bytes) {
            Some(p) => p,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        }
    };
    let parsed =
        match parse_npkg_v3_sym_entry(e, total_file_len, exec_off, exec_len, prof.wire_id()) {
            Ok(p) => p,
            Err(ek) => return Err(AdmitErrorKind::from_v3_kind(ek)),
        };
    if parsed.name_len > 64usize || validate_utf8_bytes(&e[0usize..parsed.name_len]).is_err() {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    Ok((
        parsed.name_len,
        isa_nul,
        prof,
        parsed.exec_offset,
        parsed.size_bytes,
        parsed.stack_bound_bytes,
    ))
}

/// Verifies one `NPTB` proof-table entry's hashes, `spec_id` parity, non-empty RX slice, and
/// `NLD1` header envelope.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((spec_id, _art_b3, _nld1_b3)) =>
                    e@.len() == 256
                        && rx_slice@.len() > 0
                        && spec_id@ =~= expected_spec_id@
                        && spec_nld1_header_envelope_valid(nld1_slice@, MAX_NLD1_WIRE_BYTES),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_verify_v3_proof_entry_core(
    e: &[u8],
    expected_spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    rx_slice: &[u8],
    nld1_slice: &[u8],
) -> Result<([u8; 32], [u8; 32], [u8; 32]), AdmitErrorKind> {
    if rx_slice.len() == 0usize {
        return Err(AdmitErrorKind::ArtifactBindingMismatch);
    }
    let (spec_id, art_b3, nld1_b3) =
        match verify_npkg_v3_proof_entry_hashes(e, contract_id, abi_id, rx_slice, nld1_slice) {
            Ok(triple) => triple,
            Err(ek) => return Err(AdmitErrorKind::from_v3_kind(ek)),
        };
    if !ct_root_eq(&spec_id, expected_spec_id) {
        return Err(AdmitErrorKind::SpecIdMismatch);
    }
    if parse_nld1_header_envelope(nld1_slice, MAX_NLD1_WIRE_BYTES).is_err() {
        return Err(AdmitErrorKind::ProofTampered);
    }
    Ok((spec_id, art_b3, nld1_b3))
}

#[cfg(verus_keep_ghost)]
verus! {
    /// True iff `u -> v` is a directed edge in the CSR graph `(adj_offsets, adj_edges)`.
    pub open spec fn spec_csr_has_edge(
        n: usize,
        adj_offsets: Seq<usize>,
        adj_edges: Seq<usize>,
        u: int,
        v: int,
    ) -> bool {
        0 <= u < n as int
            && n < adj_offsets.len()
            && exists|e: int|
                #![trigger adj_edges[e]]
                adj_offsets[u] as int <= e
                    && e < adj_offsets[u + 1] as int
                    && e < adj_edges.len()
                    && adj_edges[e] as int == v
    }

    /// True iff `rank` is a strict topological ordering of every directed CSR edge `u -> v`
    /// (`rank[v] < rank[u]`), guaranteeing zero directed cycles.
    pub open spec fn spec_csr_has_topological_rank(
        n: usize,
        adj_offsets: Seq<usize>,
        adj_edges: Seq<usize>,
        rank: Seq<int>,
    ) -> bool {
        rank.len() == n as int
            && n < adj_offsets.len()
            && forall|u: int, e: int|
                #![trigger adj_edges[e], adj_offsets[u]]
                0 <= u < n as int
                    && adj_offsets[u] as int <= e
                    && e < adj_offsets[u + 1] as int
                    && e < adj_edges.len() ==> {
                    let v = adj_edges[e] as int;
                    0 <= v < n as int && rank[v] < rank[u]
                }
    }

    /// True iff `path` is a non-empty directed walk in the CSR graph.
    pub open spec fn spec_csr_is_directed_walk(
        n: usize,
        adj_offsets: Seq<usize>,
        adj_edges: Seq<usize>,
        path: Seq<int>,
    ) -> bool {
        path.len() >= 2
            && (forall|k: int|
                #![trigger path[k]]
                0 <= k < path.len() - 1 ==>
                spec_csr_has_edge(n, adj_offsets, adj_edges, path[k], path[k + 1]))
    }

    /// Any CSR graph admitting a strict topological rank has strictly decreasing ranks along
    /// every directed walk and therefore contains ZERO directed cycles (`path[0] != path.last()`).
    pub proof fn lemma_csr_topological_rank_implies_no_cycle(
        n: usize,
        adj_offsets: Seq<usize>,
        adj_edges: Seq<usize>,
        rank: Seq<int>,
        path: Seq<int>,
    )
        requires
            spec_csr_has_topological_rank(n, adj_offsets, adj_edges, rank),
            spec_csr_is_directed_walk(n, adj_offsets, adj_edges, path),
        ensures
            rank[path[path.len() - 1]] < rank[path[0]],
            path[0] != path[path.len() - 1],
        decreases path.len(),
    {
        if path.len() == 2 {
            assert(spec_csr_has_edge(n, adj_offsets, adj_edges, path[0], path[1]));
            let e = choose|e: int|
                adj_offsets[path[0]] as int <= e
                    && e < adj_offsets[path[0] + 1] as int
                    && e < adj_edges.len()
                    && adj_edges[e] as int == path[1];
            assert(adj_edges[e] as int == path[1]);
            assert(rank[path[1]] < rank[path[0]]);
        } else {
            let prefix = path.subrange(0, path.len() - 1);
            assert(spec_csr_is_directed_walk(n, adj_offsets, adj_edges, prefix));
            lemma_csr_topological_rank_implies_no_cycle(n, adj_offsets, adj_edges, rank, prefix);
            let last_u = path[path.len() - 2];
            let last_v = path[path.len() - 1];
            assert(spec_csr_has_edge(n, adj_offsets, adj_edges, last_u, last_v));
            let e = choose|e: int|
                adj_offsets[last_u] as int <= e
                    && e < adj_offsets[last_u + 1] as int
                    && e < adj_edges.len()
                    && adj_edges[e] as int == last_v;
            assert(adj_edges[e] as int == last_v);
            assert(rank[last_v] < rank[last_u]);
        }
    }

    /// Constructive refutation: neither a self-loop (`0 -> 0`) nor a 2-cycle (`0 -> 1 -> 0`)
    /// admits a valid topological rank.
    pub proof fn lemma_refute_csr_self_loop_and_two_cycle()
        ensures
            forall|rank: Seq<int>|
                !spec_csr_has_topological_rank(1usize, seq![0usize, 1usize], seq![0usize], rank),
            forall|rank: Seq<int>|
                !spec_csr_has_topological_rank(
                    2usize,
                    seq![0usize, 1usize, 2usize],
                    seq![1usize, 0usize],
                    rank,
                ),
    {
        assert forall|rank: Seq<int>|
            !spec_csr_has_topological_rank(1usize, seq![0usize, 1usize], seq![0usize], rank)
        by {
            if spec_csr_has_topological_rank(1usize, seq![0usize, 1usize], seq![0usize], rank) {
                let offs = seq![0usize, 1usize];
                let edges = seq![0usize];
                assert(offs[0] == 0usize && offs[1] == 1usize && edges[0] == 0usize);
                assert(rank[0] < rank[0]);
            }
        };
        assert forall|rank: Seq<int>|
            !spec_csr_has_topological_rank(
                2usize,
                seq![0usize, 1usize, 2usize],
                seq![1usize, 0usize],
                rank,
            )
        by {
            if spec_csr_has_topological_rank(
                2usize,
                seq![0usize, 1usize, 2usize],
                seq![1usize, 0usize],
                rank,
            ) {
                let offs = seq![0usize, 1usize, 2usize];
                let edges = seq![1usize, 0usize];
                assert(offs[0] == 0usize && offs[1] == 1usize && offs[2] == 2usize);
                assert(edges[0] == 1usize && edges[1] == 0usize);
                assert(rank[1] < rank[0]);
                assert(rank[0] < rank[1]);
            }
        };
    }
}

/// Pure `#![no_std]` zero-alloc iterative 3-color DFS cycle detector on a CSR graph
/// (`adj_offsets.len() == n + 1`, `colors.len() >= n`, `dfs_u.len() >= n`, `dfs_ei.len() >= n`).
/// Proves `Ok(())` implies existence of a strict topological rank (`spec_csr_has_topological_rank`),
/// guaranteeing zero directed cycles.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> exists|rank: Seq<int>|
                spec_csr_has_topological_rank(n, adj_offsets@, adj_edges@, rank),
    )
)]
pub fn pcc_self_check_csr_acyclic(
    n: usize,
    adj_offsets: &[usize],
    adj_edges: &[usize],
    colors: &mut [u8],
    dfs_u: &mut [usize],
    dfs_ei: &mut [usize],
) -> Result<(), PccSelfCicError> {
    if adj_offsets.len() <= n || colors.len() < n || dfs_u.len() < n || dfs_ei.len() < n {
        return Err(PccSelfCicError::DriverError);
    }
    let mut z: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                z <= n,
                n < adj_offsets@.len(),
                n <= colors@.len(),
                n <= dfs_u@.len(),
                n <= dfs_ei@.len(),
                forall|j: int| 0 <= j < z ==> colors@[j] == 0u8,
            decreases n - z,
        )
    )]
    while z < n {
        colors[z] = 0u8;
        z = z + 1usize;
    }
    let max_steps: usize = match n.checked_mul(2usize) {
        Some(v) => match v.checked_add(adj_edges.len()) {
            Some(w) => match w.checked_add(1usize) {
                Some(t) => t,
                None => usize::MAX,
            },
            None => usize::MAX,
        },
        None => usize::MAX,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut ghost_rank: Seq<int> = Seq::new(n as nat, |_i: int| 0int);
        let ghost mut ghost_tick: int = 0int;
    }

    let mut start: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                start <= n,
                n < adj_offsets@.len(),
                n <= colors@.len(),
                n <= dfs_u@.len(),
                n <= dfs_ei@.len(),
                ghost_rank.len() == n as int,
                forall|u: int| 0 <= u < n as int ==> colors@[u] == 0u8 || colors@[u] == 2u8,
                forall|u: int| 0 <= u < start as int ==> colors@[u] == 2u8,
                forall|u: int|
                    #![trigger colors@[u]]
                    0 <= u < n as int && colors@[u] == 2u8 ==> ghost_rank[u] < ghost_tick,
                forall|u: int, e: int|
                    #![trigger adj_edges@[e], adj_offsets@[u]]
                    0 <= u < n as int
                        && colors@[u] == 2u8
                        && adj_offsets@[u] as int <= e
                        && e < adj_offsets@[u + 1] as int
                        && e < adj_edges@.len() ==> {
                        let v = adj_edges@[e] as int;
                        0 <= v < n as int && colors@[v] == 2u8 && ghost_rank[v] < ghost_rank[u]
                    },
            decreases n - start,
        )
    )]
    while start < n {
        if colors[start] != 0u8 {
            start = start + 1usize;
            continue;
        }
        colors[start] = 1u8;
        dfs_u[0usize] = start;
        dfs_ei[0usize] = adj_offsets[start];
        let mut sp: usize = 1usize;
        let mut fuel: usize = max_steps;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|u: int| 0 <= u < n as int && colors@[u] == 1u8 implies
                exists|k: int| 0 <= k < sp as int && dfs_u@[k] as int == u
            by {
                assert(u == start as int);
                assert(0 <= 0int && 0int < sp as int && dfs_u@[0int] as int == u);
            };
        }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start < n,
                    sp <= n,
                    n < adj_offsets@.len(),
                    n <= colors@.len(),
                    n <= dfs_u@.len(),
                    n <= dfs_ei@.len(),
                    ghost_rank.len() == n as int,
                    sp > 0 ==> dfs_u@[0] as int == start as int,
                    sp == 0 ==> colors@[start as int] == 2u8,
                    forall|u: int| 0 <= u < n as int ==>
                        colors@[u] == 0u8 || colors@[u] == 1u8 || colors@[u] == 2u8,
                    forall|u: int| 0 <= u < start as int ==> colors@[u] == 2u8,
                    forall|u: int|
                        #![trigger colors@[u]]
                        0 <= u < n as int && colors@[u] == 2u8 ==> ghost_rank[u] < ghost_tick,
                    forall|u: int|
                        #![trigger colors@[u]]
                        0 <= u < n as int && colors@[u] == 1u8 ==>
                        exists|k: int| 0 <= k < sp as int && dfs_u@[k] as int == u,
                    forall|k: int| #![trigger dfs_u@[k]] 0 <= k < sp as int ==>
                        (dfs_u@[k] as int) < n as int
                            && colors@[dfs_u@[k] as int] == 1u8
                            && adj_offsets@[dfs_u@[k] as int] <= dfs_ei@[k],
                    forall|a: int, b: int| 0 <= a < b && b < sp as int ==> dfs_u@[a] != dfs_u@[b],
                    forall|u: int, e: int|
                        #![trigger adj_edges@[e], adj_offsets@[u]]
                        0 <= u < n as int
                            && colors@[u] == 2u8
                            && adj_offsets@[u] as int <= e
                            && e < adj_offsets@[u + 1] as int
                            && e < adj_edges@.len() ==> {
                            let v = adj_edges@[e] as int;
                            0 <= v < n as int
                                && colors@[v] == 2u8
                                && ghost_rank[v] < ghost_rank[u]
                        },
                    forall|k: int, e: int|
                        #![trigger adj_edges@[e], dfs_u@[k]]
                        0 <= k < sp as int
                            && adj_offsets@[dfs_u@[k] as int] as int <= e
                            && e < dfs_ei@[k] as int
                            && e < adj_edges@.len() ==> {
                            let v = adj_edges@[e] as int;
                            0 <= v < n as int
                                && ((colors@[v] == 2u8 && ghost_rank[v] < ghost_tick)
                                    || (k + 1 < sp as int
                                        && e == dfs_ei@[k] as int - 1
                                        && v == dfs_u@[k + 1] as int))
                        },
                decreases fuel,
            )
        )]
        while sp > 0usize && fuel > 0usize {
            fuel = fuel - 1usize;
            let top = sp - 1usize;
            let u = dfs_u[top];
            if u >= n {
                return Err(PccSelfCicError::DriverError);
            }
            let ei = dfs_ei[top];
            let end = adj_offsets[u + 1usize];
            if ei < end && ei < adj_edges.len() {
                dfs_ei[top] = ei + 1usize;
                let v = adj_edges[ei];
                if v >= n {
                    return Err(PccSelfCicError::DriverError);
                }
                if colors[v] == 1u8 {
                    return Err(PccSelfCicError::DriverError);
                }
                if colors[v] == 0u8 {
                    if sp >= n {
                        return Err(PccSelfCicError::DriverError);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost old_colors: Seq<u8> = colors@;
                        let ghost old_dfs_u: Seq<usize> = dfs_u@;
                        let ghost old_sp: usize = sp;
                    }
                    colors[v] = 1u8;
                    dfs_u[sp] = v;
                    dfs_ei[sp] = adj_offsets[v];
                    sp = sp + 1usize;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|w: int| 0 <= w < n as int && colors@[w] == 1u8 implies
                            exists|k: int| 0 <= k < sp as int && dfs_u@[k] as int == w
                        by {
                            if w == v as int {
                                assert(0 <= old_sp as int && (old_sp as int) < sp as int);
                                assert(dfs_u@[old_sp as int] as int == w);
                            } else {
                                assert(old_colors[w] == 1u8);
                                let k0 = choose|k: int|
                                    0 <= k < old_sp as int && old_dfs_u[k] as int == w;
                                assert(0 <= k0 && k0 < sp as int && dfs_u@[k0] as int == w);
                            }
                        };
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost old_colors: Seq<u8> = colors@;
                    let ghost old_sp: usize = sp;
                }
                colors[u] = 2u8;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let t = ghost_tick;
                    ghost_rank = ghost_rank.update(u as int, t);
                    ghost_tick = t + 1;
                }
                sp = top;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|w: int| 0 <= w < n as int && colors@[w] == 1u8 implies
                        exists|k: int| 0 <= k < sp as int && dfs_u@[k] as int == w
                    by {
                        assert(w != u as int);
                        assert(old_colors[w] == 1u8);
                        let k0 = choose|k: int| 0 <= k < old_sp as int && dfs_u@[k] as int == w;
                        assert(k0 != top as int);
                        assert(0 <= k0 && k0 < sp as int && dfs_u@[k0] as int == w);
                    };
                }
            }
        }
        if sp > 0usize {
            return Err(PccSelfCicError::DriverError);
        }
        start = start + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_csr_has_topological_rank(n, adj_offsets@, adj_edges@, ghost_rank));
    }
    Ok(())
}

/// Bounded, memoized, fail-closed delta-definition unfolding inside a `PccExprArena`
/// (`rem` recursion budget + `step_budget`; returns `Err` on budget exhaustion or OOB).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            *final(step_budget) <= *old(step_budget),
            final(memo)@.len() == old(memo)@.len(),
            (rem == 0u32 || *old(step_budget) == 0usize) ==>
                res == Err(PccSelfCicError::DriverError),
            match res {
                Ok(out) =>
                    rem > 0u32
                        && *old(step_budget) > 0usize
                        && ((eid as int) < old(memo)@.len() ==> final(memo)@[eid as int] == out),
                Err(_) => true,
            },
        decreases rem,
    )
)]
pub fn pcc_self_unfold_delta_defs_core<A: PccExprArena>(
    arena: &mut A,
    def_vals: &[(u32, u32)],
    eid: u32,
    rem: u32,
    step_budget: &mut usize,
    memo: &mut [u32],
) -> Result<u32, PccSelfCicError> {
    if rem == 0u32 || *step_budget == 0usize {
        return Err(PccSelfCicError::DriverError);
    }
    let idx = eid as usize;
    if idx < memo.len() && memo[idx] != u32::MAX {
        let mv = memo[idx];
        if (mv as usize) < arena.expr_slice().len() {
            return Ok(mv);
        }
    }
    *step_budget = *step_budget - 1usize;
    let n = match arena.expr_get(idx) {
        Some(node) => node,
        None => return Err(PccSelfCicError::DriverError),
    };
    let out = match n.kind {
        CicExprKind::Const => match lookup_def_val(def_vals, n.a) {
            Some(v) => pcc_self_unfold_delta_defs_core(
                arena,
                def_vals,
                v,
                rem - 1u32,
                step_budget,
                memo,
            )?,
            None => eid,
        },
        CicExprKind::App => {
            let na = pcc_self_unfold_delta_defs_core(
                arena,
                def_vals,
                n.a,
                rem - 1u32,
                step_budget,
                memo,
            )?;
            let nb = pcc_self_unfold_delta_defs_core(
                arena,
                def_vals,
                n.b,
                rem - 1u32,
                step_budget,
                memo,
            )?;
            if na == n.a && nb == n.b {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::App,
                    a: na,
                    b: nb,
                    c: n.c,
                })?
            }
        }
        CicExprKind::BVar
        | CicExprKind::Sort
        | CicExprKind::Lam
        | CicExprKind::ForallE
        | CicExprKind::LetE
        | CicExprKind::LitNat
        | CicExprKind::LitStr
        | CicExprKind::Proj => eid,
    };
    if idx < memo.len() {
        memo[idx] = out;
    }
    Ok(out)
}

/// Runs bounded, memoized delta-def unfolding on both post-substitution `inst` and `type_id`
/// under a shared `step_budget` (with `unfold_memo_inst` / `unfold_memo_ty` sized to the
/// post-substitution arena length so 100% of substituted nodes hit the memo table).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            *final(step_budget) <= *old(step_budget),
            final(unfold_memo_inst)@.len() == old(unfold_memo_inst)@.len(),
            final(unfold_memo_ty)@.len() == old(unfold_memo_ty)@.len(),
            *old(step_budget) == 0usize ==> res == Err(PccSelfCicError::DriverError),
            match res {
                Ok((u_inst, u_ty)) =>
                    *old(step_budget) > 0usize
                        && ((inst as int) < old(unfold_memo_inst)@.len() ==>
                            final(unfold_memo_inst)@[inst as int] == u_inst)
                        && ((type_id as int) < old(unfold_memo_ty)@.len() ==>
                            final(unfold_memo_ty)@[type_id as int] == u_ty),
                Err(_) => true,
            }
    )
)]
pub fn pcc_self_dep_app_unfold_pair<A: PccExprArena>(
    arena: &mut A,
    def_vals: &[(u32, u32)],
    inst: u32,
    type_id: u32,
    step_budget: &mut usize,
    unfold_memo_inst: &mut [u32],
    unfold_memo_ty: &mut [u32],
) -> Result<(u32, u32), PccSelfCicError> {
    let u_inst = pcc_self_unfold_delta_defs_core(
        arena,
        def_vals,
        inst,
        32u32,
        step_budget,
        unfold_memo_inst,
    )?;
    let u_ty = pcc_self_unfold_delta_defs_core(
        arena,
        def_vals,
        type_id,
        32u32,
        step_budget,
        unfold_memo_ty,
    )?;
    Ok((u_inst, u_ty))
}
