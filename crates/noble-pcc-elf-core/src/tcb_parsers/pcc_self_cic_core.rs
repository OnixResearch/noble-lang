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

use crate::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use crate::elf64_loader::{read_u32_le, ELF_MAGIC};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::driver::spec_cic_expr_arena_wf;
use crate::lean_kernel_ind_core::driver::{
    check_decl_driver, check_decl_fuel_driver, check_def_eq_fuel_driver, check_env_fuel_driver,
    check_theorem_fuel_driver, infer_type_closed_fuel_driver, infer_type_driver_step,
    verify_export_delta_driver, CicDeclEntry, CicEnvConfig, CicExprKind, CicExprNode,
    DeclCheckInput, DeclCheckPayload, DriverBudgetState, DriverDeclKind, DriverLimits,
    InferStepInput, TargetRootPolicy, VerifiedDeclSummary, VerifiedDeltaReceipt,
    AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_level_core::spec_level_dag_wf;
use crate::lean_kernel_level_core::{
    level_node_imax, level_node_max, level_node_param, level_node_succ, LevelNode, LevelNodeKind,
};
use crate::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, parse_nld1_header_envelope,
    verify_nfat_slice_table_and_zero_gaps, NfatSliceEntry, MAX_NLD1_WIRE_BYTES, NFAT_HEADER_BYTES,
    NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_8,
};
use crate::npkg_header_core::v3::validate_single_executable_container_magic;
use crate::ouroboros_binding_core::OuroborosBindingError;
use crate::pqc_lms_core::{
    ct_root_eq, verify_hss_l2_signature_wire, verify_lms_signature_wire, CoreHssL2Verified,
    CoreLmsSigHeader,
};
use crate::tcb_parsers::binary_delta_table_core::{
    DecodedNld1ExprEntry, DeltaLevel, DECL_TAG_IND, DECL_TAG_REC,
};
use crate::tcb_parsers::npkg_res_cli_core::{
    parse_isa_relaxed_bytes, parse_isa_strict_bytes, NpkgCoreIsaProfile, NpkgElfKind,
    NpkgFatLayoutMode,
};
use crate::tcb_parsers::npkg_v3_parse_core::{
    parse_npkg_v3_sym_entry, read_bytes_32, verify_npkg_v3_elf64_carrier,
    verify_npkg_v3_nfat_slice_span, verify_npkg_v3_proof_entry_hashes, NpkgV3ErrorKind,
    NpkgV3SymExecSpan,
};
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;
use crate::tcb_parsers::option_b_dag_core::ExportDeclKind;
use crate::tcb_parsers::store_lms_delta_core::{
    encode_npkg_lms_signing_message_v3_core, is_dev_ci_hss_pubkey_core, is_dev_ci_lms_pubkey_core,
    DecodedSimpleDeclTail, Nld1StreamDecoder, NpkgLmsSigningInputsV3,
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
const MAX_CODE_DECODE_STEPS: usize = 4_000_000usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_CODE_DECODE_BYTES: usize = 1024usize * 1024usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_LET_RESOLVE_STEPS: usize = 4_096usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_LOWER_STEPS: usize = 4_000_000usize;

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
const B_SORRY_AX: [u8; 7] = [0x73, 0x6f, 0x72, 0x72, 0x79, 0x41, 0x78];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_OF_REDUCE_BOOL: [u8; 17] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x6f, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x42, 0x6f, 0x6f,
    0x6c,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_OF_REDUCE_NAT: [u8; 16] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x6f, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x4e, 0x61, 0x74,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_TRUST_COMPILER: [u8; 18] = [
    0x4c, 0x65, 0x61, 0x6e, 0x2e, 0x74, 0x72, 0x75, 0x73, 0x74, 0x43, 0x6f, 0x6d, 0x70, 0x69, 0x6c,
    0x65, 0x72,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_PROPEXT: [u8; 7] = [0x70, 0x72, 0x6f, 0x70, 0x65, 0x78, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_CLASSICAL_CHOICE: [u8; 16] = [
    0x43, 0x6c, 0x61, 0x73, 0x73, 0x69, 0x63, 0x61, 0x6c, 0x2e, 0x63, 0x68, 0x6f, 0x69, 0x63, 0x65,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_QUOT_SOUND: [u8; 10] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x73, 0x6f, 0x75, 0x6e, 0x64];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_IFF: [u8; 3] = [0x49, 0x66, 0x66];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_EQ: [u8; 2] = [0x45, 0x71];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_EQ_REFL: [u8; 7] = [0x45, 0x71, 0x2e, 0x72, 0x65, 0x66, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_NONEMPTY: [u8; 8] = [0x4e, 0x6f, 0x6e, 0x65, 0x6d, 0x70, 0x74, 0x79];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_QUOT: [u8; 4] = [0x51, 0x75, 0x6f, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_QUOT_MK: [u8; 7] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x6d, 0x6b];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_QUOT_LIFT: [u8; 9] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x6c, 0x69, 0x66, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_QUOT_IND: [u8; 8] = [0x51, 0x75, 0x6f, 0x74, 0x2e, 0x69, 0x6e, 0x64];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_LIST: [u8; 4] = [0x4c, 0x69, 0x73, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_LIST_NIL: [u8; 8] = [0x4c, 0x69, 0x73, 0x74, 0x2e, 0x6e, 0x69, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_LIST_CONS: [u8; 9] = [0x4c, 0x69, 0x73, 0x74, 0x2e, 0x63, 0x6f, 0x6e, 0x73];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_UINT8: [u8; 5] = [0x55, 0x49, 0x6e, 0x74, 0x38];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_OFNAT: [u8; 11] = [
    0x4f, 0x66, 0x4e, 0x61, 0x74, 0x2e, 0x6f, 0x66, 0x4e, 0x61, 0x74,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_UINT8_INST_OFNAT: [u8; 15] = [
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
    fn expr_get(&self, idx: usize) -> Option<CicExprNode>;
    fn expr_push(&mut self, node: CicExprNode) -> u32;
}

/// Minimal `#![no_std]` host trait for Verus-verified `List UInt8` code-def decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PccCodeDecodeHost {
    fn str_bytes(&self, str_idx: u32) -> &[u8];
    fn push_let_frame(&mut self, frame: PccLetFrame) -> u32;
    fn get_let_frame(&self, idx: u32) -> Option<PccLetFrame>;
    fn push_work(&mut self, eid: u32, env: u32, chunked: bool);
    fn pop_work(&mut self) -> Option<(u32, u32, bool)>;
    fn push_out_byte(&mut self, b: u8);
    fn out_len(&self) -> usize;
}

/// Minimal `#![no_std]` host trait for Verus-verified iterative `NLD1 -> CicExprNode` lowering.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait PccLowerHost {
    fn expr_slice(&self) -> &[CicExprNode];
    fn expr_push_raw(&mut self, node: CicExprNode) -> u32;
    fn intern_or_push(&mut self, node: CicExprNode) -> u32;
    fn delta_lvls_len(&self) -> u32;
    fn push_delta_lvl(&mut self, node: LevelNode);
    fn sort_cache_get(&self, lvl_id: u32) -> Option<u32>;
    fn sort_cache_set(&mut self, lvl_id: u32, expr_id: u32);
    fn map_eid_get(&self, eid: u32) -> Option<u32>;
    fn map_eid_set(&mut self, eid: u32, id: u32);
    fn lookup_const(&self, name_idx: u32) -> Option<(u32, u32)>;
    fn lookup_proj_tid(&self, name_idx: u32) -> Option<u32>;
    fn push_lower_work(&mut self, eid: u32, ready: bool);
    fn pop_lower_work(&mut self) -> Option<(u32, bool)>;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= a@.len() && a@.len() == b@.len(), decreases a@.len() - i)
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_is_forbidden_native(name: &[u8]) -> bool {
    eq_bytes(name, &B_SORRY_AX)
        || eq_bytes(name, &B_OF_REDUCE_BOOL)
        || eq_bytes(name, &B_OF_REDUCE_NAT)
        || eq_bytes(name, &B_TRUST_COMPILER)
}

/// Returns `true` iff `name` is a reserved base axiom carrier forbidden in deltas.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_convert_delta_level(lv: DeltaLevel) -> LevelNode {
    match lv {
        DeltaLevel::Succ(a) => level_node_succ(a),
        DeltaLevel::Max(a, b) => level_node_max(a, b),
        DeltaLevel::IMax(a, b) => level_node_imax(a, b),
        DeltaLevel::Param(p) => level_node_param(p),
    }
}

/// Converts a `DecodedNld1ExprEntry` into a POD `PccSelfRawExpr` (bounds-checking `u32` fields).
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn skip_nld1_name_list(
    dec: &mut Nld1StreamDecoder<'_>,
    count: usize,
    nl: u32,
) -> Result<(), PccSelfCicError> {
    let mut tmp = [0u32; 1];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= count, decreases count - i))]
    while i < count {
        if dec.read_idxs(1usize, 1u32, nl, false, &mut tmp).is_err() {
            return Err(PccSelfCicError::ProofTampered);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Decodes one `NLD1` declaration tail (`Ind`/`Rec`/simple) with zero heap allocation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rl, decreases rl - i))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn expr_at(exprs: &[PccSelfRawExpr], id: u32) -> Option<PccSelfRawExpr> {
    let idx = id as usize;
    if idx < exprs.len() {
        Some(exprs[idx])
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn name_tag_at(name_tags: &[u8], name_idx: u32) -> u8 {
    let idx = name_idx as usize;
    if idx < name_tags.len() {
        name_tags[idx]
    } else {
        PCC_NAME_OTHER
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_sort0(exprs: &[PccSelfRawExpr], id: u32) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::Sort(l)) => l == 0u32,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn is_bvar(exprs: &[PccSelfRawExpr], id: u32, want: u32) -> bool {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::BVar(v)) => v == want,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn as_app(exprs: &[PccSelfRawExpr], id: u32) -> Option<(u32, u32)> {
    match expr_at(exprs, id) {
        Some(PccSelfRawExpr::App { f, a }) => Some((f, a)),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Verifies exact structural AST shape for Lean 4.35 permitted axioms
/// (`propext`, `Classical.choice`, `Quot.sound`), returning the exact axiom bitmask.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(b) => b == AXIOM_BIT_PROPEXT
                    || b == AXIOM_BIT_CLASSICAL_CHOICE
                    || b == AXIOM_BIT_QUOT_SOUND,
                Err(_) => true,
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Updates a BLAKE3 hasher with a `u32` little-endian length prefix followed by raw bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_hash_lp_bytes(h: &mut Blake3CoreHasher, s: &[u8]) {
    let len32 = s.len() as u32;
    let b = [
        (len32 & 0xffu32) as u8,
        ((len32 >> 8u32) & 0xffu32) as u8,
        ((len32 >> 16u32) & 0xffu32) as u8,
        ((len32 >> 24u32) & 0xffu32) as u8,
    ];
    h.update(&b);
    h.update(s);
}

/// Computes the canonical `noble-pcc-self-lvl/v1` BLAKE3 digest for one `LevelNode`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_hash_level_node(n: LevelNode, param_bytes: &[u8], lm: &[[u8; 32]]) -> [u8; 32] {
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
            if (n.a as usize) < lm.len() {
                h.update(&lm[n.a as usize]);
            }
        }
        LevelNodeKind::Max | LevelNodeKind::IMax => {
            if (n.a as usize) < lm.len() {
                h.update(&lm[n.a as usize]);
            }
            if (n.b as usize) < lm.len() {
                h.update(&lm[n.b as usize]);
            }
        }
        LevelNodeKind::Param => {
            pcc_self_hash_lp_bytes(&mut h, param_bytes);
        }
    }
    h.finalize()
}

/// Computes the canonical `noble-pcc-self-stmt/v1` BLAKE3 digest for one `PccSelfRawExpr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_hash_expr_node(
    ex: PccSelfRawExpr,
    const_us: &[u32],
    name_bytes: &[u8],
    str_bytes: &[u8],
    lm: &[[u8; 32]],
    em: &[[u8; 32]],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&STMT_DOMAIN_NUL);
    match ex {
        PccSelfRawExpr::BVar(v) => {
            h.update_byte(0u8);
            h.update_u64_le(v as u64);
        }
        PccSelfRawExpr::Sort(l) => {
            h.update_byte(1u8);
            if (l as usize) < lm.len() {
                h.update(&lm[l as usize]);
            }
        }
        PccSelfRawExpr::Const {
            name: _,
            us_start,
            us_len,
        } => {
            h.update_byte(2u8);
            pcc_self_hash_lp_bytes(&mut h, name_bytes);
            let lb = [
                (us_len & 0xffu32) as u8,
                ((us_len >> 8u32) & 0xffu32) as u8,
                ((us_len >> 16u32) & 0xffu32) as u8,
                ((us_len >> 24u32) & 0xffu32) as u8,
            ];
            h.update(&lb);
            let start = us_start as usize;
            let len = us_len as usize;
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= len, decreases len - i))]
            while i < len {
                if start <= const_us.len() && i < const_us.len() - start {
                    let u = const_us[start + i] as usize;
                    if u < lm.len() {
                        h.update(&lm[u]);
                    }
                }
                i = i + 1usize;
            }
        }
        PccSelfRawExpr::App { f, a } => {
            h.update_byte(3u8);
            if (f as usize) < em.len() {
                h.update(&em[f as usize]);
            }
            if (a as usize) < em.len() {
                h.update(&em[a as usize]);
            }
        }
        PccSelfRawExpr::Lam { bi, ty, body } => {
            h.update_byte(4u8);
            h.update_byte(bi);
            if (ty as usize) < em.len() {
                h.update(&em[ty as usize]);
            }
            if (body as usize) < em.len() {
                h.update(&em[body as usize]);
            }
        }
        PccSelfRawExpr::Forall { bi, ty, body } => {
            h.update_byte(5u8);
            h.update_byte(bi);
            if (ty as usize) < em.len() {
                h.update(&em[ty as usize]);
            }
            if (body as usize) < em.len() {
                h.update(&em[body as usize]);
            }
        }
        PccSelfRawExpr::Let {
            nondep,
            ty,
            val,
            body,
        } => {
            h.update_byte(6u8);
            h.update_byte(if nondep { 1u8 } else { 0u8 });
            if (ty as usize) < em.len() {
                h.update(&em[ty as usize]);
            }
            if (val as usize) < em.len() {
                h.update(&em[val as usize]);
            }
            if (body as usize) < em.len() {
                h.update(&em[body as usize]);
            }
        }
        PccSelfRawExpr::NatLit(_) => {
            h.update_byte(7u8);
            pcc_self_hash_lp_bytes(&mut h, str_bytes);
        }
        PccSelfRawExpr::StrLit(_) => {
            h.update_byte(8u8);
            pcc_self_hash_lp_bytes(&mut h, str_bytes);
        }
        PccSelfRawExpr::Proj {
            ty_name: _,
            idx,
            st,
        } => {
            h.update_byte(9u8);
            pcc_self_hash_lp_bytes(&mut h, name_bytes);
            h.update_u64_le(idx as u64);
            if (st as usize) < em.len() {
                h.update(&em[st as usize]);
            }
        }
    }
    h.finalize()
}

/// Zero-alloc fixed-capacity application spine extractor (`<= 8` args).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, _, n)) => n <= 8usize,
                Err(_) => true,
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
        verus_spec(invariant len <= 8usize && fuel <= 9usize, decreases fuel)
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
        verus_spec(invariant i <= len && len <= 8usize, decreases len - i)
    )]
    while i < len {
        args[i] = rev[len - 1usize - i];
        i = i + 1usize;
    }
    Ok((cur, args, len))
}

/// Checks whether `eid` is a base-only `Const` whose name matches `want_tag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Strictly parses an ASCII decimal byte literal (`0..=255`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_parse_u8_decimal(b: &[u8]) -> Result<u8, PccSelfCicError> {
    if b.len() == 0usize || b.len() > 3usize {
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    let mut acc: u16 = 0u16;
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= b@.len() && b@.len() <= 3usize && acc <= 255u16, decreases b@.len() - i)
    )]
    while i < b.len() {
        let ch = b[i];
        if ch < 0x30u8 || ch > 0x39u8 {
            return Err(PccSelfCicError::CodeByteInvalid);
        }
        let next = acc * 10u16 + (ch - 0x30u8) as u16;
        if next > 255u16 {
            return Err(PccSelfCicError::CodeByteInvalid);
        }
        acc = next;
        i = i + 1usize;
    }
    Ok(acc as u8)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    pcc_self_parse_u8_decimal(lit_bytes)
}

/// Decodes a Lean `List UInt8` or `List (List UInt8)` code-def expression into raw bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant step <= MAX_CODE_DECODE_STEPS, decreases MAX_CODE_DECODE_STEPS - step)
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
            });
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
                if host.out_len() >= MAX_CODE_DECODE_BYTES {
                    return Err(PccSelfCicError::CodeByteInvalid);
                }
                let b = decode_u8_elem_core(host, exprs, name_tags, base_only, args[1], lenv)?;
                host.push_out_byte(b);
            }
            continue;
        }
        return Err(PccSelfCicError::CodeByteInvalid);
    }
    Err(PccSelfCicError::CodeByteInvalid)
}

/// Remaps one delta `LevelNode`'s non-zero child level indices above `base_lvl_len`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_remap_delta_level(n: LevelNode, base_lvl_len: u32) -> LevelNode {
    let ra = if n.a == 0u32 {
        0u32
    } else {
        base_lvl_len.wrapping_add(n.a - 1u32)
    };
    let rb = if n.b == 0u32 {
        0u32
    } else {
        base_lvl_len.wrapping_add(n.b - 1u32)
    };
    match n.kind {
        LevelNodeKind::Zero | LevelNodeKind::Param => n,
        LevelNodeKind::Succ => level_node_succ(ra),
        LevelNodeKind::Max => level_node_max(ra, rb),
        LevelNodeKind::IMax => level_node_imax(ra, rb),
    }
}

/// Computes the codomain expression ID of an applied `CicExprNode` function expression.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Computes the universe output level of a lowered `ForallE` expression from its body sort.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_pi_out_lvl(exprs: &[CicExprNode], bi: u32) -> u32 {
    let idx = bi as usize;
    if idx >= exprs.len() {
        return 0u32;
    }
    match exprs[idx] {
        CicExprNode {
            kind: CicExprKind::Sort,
            a: 0u32,
            b: _,
            c: _,
        } => 1u32,
        CicExprNode {
            kind: CicExprKind::Sort,
            a: 1u32,
            b: _,
            c: _,
        } => 2u32,
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => 0u32,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ensure_sort_core<H: PccLowerHost>(host: &mut H, lvl_id: u32, base_lvl_len: u32) -> u32 {
    if let Some(id) = host.sort_cache_get(lvl_id) {
        return id;
    }
    let succ_lvl_id = base_lvl_len.wrapping_add(host.delta_lvls_len());
    host.push_delta_lvl(level_node_succ(lvl_id));
    let succ_expr_id = host.expr_push_raw(CicExprNode {
        kind: CicExprKind::Sort,
        a: succ_lvl_id,
        b: u32::MAX,
        c: 0u32,
    });
    let cur_expr_id = host.expr_push_raw(CicExprNode {
        kind: CicExprKind::Sort,
        a: lvl_id,
        b: succ_expr_id,
        c: 0u32,
    });
    host.sort_cache_set(lvl_id, cur_expr_id);
    cur_expr_id
}

/// Iteratively lowers one `PccSelfRawExpr` DAG root into interned `CicExprNode` entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
                    base_lvl_len.wrapping_add(lid - 1u32)
                };
                let id = ensure_sort_core(host, mapped, base_lvl_len);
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
                let prop = ensure_sort_core(host, 0u32, base_lvl_len);
                let pi = host.expr_push_raw(CicExprNode {
                    kind: CicExprKind::ForallE,
                    a: ti,
                    b: bi,
                    c: prop,
                });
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
                let out_lvl = pcc_self_pi_out_lvl(host.expr_slice(), bi);
                let out_sort = ensure_sort_core(host, out_lvl, base_lvl_len);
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
        let id = host.intern_or_push(node);
        host.map_eid_set(eid, id);
    }
    match host.map_eid_get(root) {
        Some(id) => Ok(id),
        None => Err(PccSelfCicError::LowerFailed),
    }
}

/// First phase of dependent-application theorem verification (`Prop` check, `App`/`ForallE`
/// typing, domain `def_eq`, and `infer_type_driver_step`). Returns `(cod, arg_id, budget)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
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
    match exprs[ts_idx] {
        CicExprNode {
            kind: CicExprKind::Sort,
            a: 0u32,
            b: _,
            c: _,
        } => {}
        CicExprNode {
            kind: _,
            a: _,
            b: _,
            c: _,
        } => return Err(PccSelfCicError::NotProp),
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
            head_is_forall: true,
            check_arg: true,
            arg_ty_def_eq_dom: true,
        },
    ) {
        Ok(pair) => pair,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    Ok((cod, ai, budget))
}

/// Second phase of dependent-application theorem verification (`def_eq` on unfolded instantiated
/// codomain and `check_decl_driver`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
            spec_level_dag_wf(base_levels@, delta_levels@),
    )
)]
pub fn pcc_self_finish_dep_app_thm(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    u_inst: u32,
    u_ty: u32,
    budget: DriverBudgetState,
    did: u32,
    fuel: u32,
) -> Result<VerifiedDeclSummary, PccSelfCicError> {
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
                ty_is_sort: true,
                ty_sort_level: 0u32,
                level_fuel: fuel,
                has_value_expr: true,
                val_ty_def_eq_ty: true,
            },
        },
    ) {
        Ok(pair) => pair,
        Err(_) => return Err(PccSelfCicError::DriverError),
    };
    Ok(summary)
}

/// Bounded De Bruijn index-0 substitution inside a `PccExprArena` (`depth <= 64`, explicit `fuel`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
pub fn pcc_self_subst_bvar0_core<A: PccExprArena>(
    arena: &mut A,
    eid: u32,
    repl: u32,
    depth: u32,
    fuel: u32,
) -> u32 {
    if depth > 64u32 || fuel == 0u32 {
        return eid;
    }
    let next_fuel = fuel - 1u32;
    let n = match arena.expr_get(eid as usize) {
        Some(node) => node,
        None => return eid,
    };
    let updated = match n.kind {
        CicExprKind::BVar => {
            if n.a == depth {
                return repl;
            }
            return eid;
        }
        CicExprKind::App => {
            let na = pcc_self_subst_bvar0_core(arena, n.a, repl, depth, next_fuel);
            let nb = pcc_self_subst_bvar0_core(arena, n.b, repl, depth, next_fuel);
            let nc = pcc_self_subst_bvar0_core(arena, n.c, repl, depth, next_fuel);
            CicExprNode {
                kind: CicExprKind::App,
                a: na,
                b: nb,
                c: nc,
            }
        }
        CicExprKind::ForallE | CicExprKind::Lam => {
            let na = pcc_self_subst_bvar0_core(arena, n.a, repl, depth, next_fuel);
            let nb = pcc_self_subst_bvar0_core(arena, n.b, repl, depth + 1u32, next_fuel);
            CicExprNode {
                kind: n.kind,
                a: na,
                b: nb,
                c: n.c,
            }
        }
        CicExprKind::LetE => {
            let na = pcc_self_subst_bvar0_core(arena, n.a, repl, depth, next_fuel);
            let nb = pcc_self_subst_bvar0_core(arena, n.b, repl, depth, next_fuel);
            let nc = pcc_self_subst_bvar0_core(arena, n.c, repl, depth + 1u32, next_fuel);
            CicExprNode {
                kind: CicExprKind::LetE,
                a: na,
                b: nb,
                c: nc,
            }
        }
        CicExprKind::Proj => {
            let nc = pcc_self_subst_bvar0_core(arena, n.c, repl, depth, next_fuel);
            CicExprNode {
                kind: CicExprKind::Proj,
                a: n.a,
                b: n.b,
                c: nc,
            }
        }
        CicExprKind::Sort | CicExprKind::Const | CicExprKind::LitNat | CicExprKind::LitStr => {
            return eid;
        }
    };
    arena.expr_push(updated)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn lookup_def_val(def_vals: &[(u32, u32)], cid: u32) -> Option<u32> {
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= def_vals@.len(), decreases def_vals@.len() - i)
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

/// Result of checking one delta declaration: either immediately verified or requiring
/// dependent-application theorem unfolding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccDeclCheckStep {
    Verified(VerifiedDeclSummary),
    NeedDepApp {
        cod: u32,
        arg_id: u32,
        budget: DriverBudgetState,
    },
}

/// Returns an empty zero-initialized `CicDeclEntry` slot for delta environment preallocation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_hash_meaning_closure_head(
    h: &mut Blake3CoreHasher,
    code_def_name: &[u8],
    code_ty_b3: &[u8; 32],
    closure_len: u64,
) {
    h.update(&B_GENESIS_MC_DOMAIN_NUL);
    h.update(&B_CODE_PREFIX);
    pcc_self_hash_lp_bytes(h, code_def_name);
    h.update(code_ty_b3);
    h.update_u64_le(closure_len);
}

/// Writes one meaning-closure declaration header (`decl:`, name, kind tag, lp count) into `h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_hash_meaning_closure_decl_head(
    h: &mut Blake3CoreHasher,
    decl_name: &[u8],
    kind: DriverDeclKind,
    lp_count: u64,
) {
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
    pcc_self_hash_lp_bytes(h, decl_name);
    h.update_byte(ktag);
    h.update_u64_le(lp_count);
}

/// Checks one delta declaration via `check_decl_fuel_driver`, falling back to
/// `pcc_self_begin_dep_app_thm` for monomorphic theorems whose proof requires delta unfolding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    )
)]
pub fn pcc_self_check_decl_or_begin_dep_app(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    prev_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    entry: CicDeclEntry,
    axiom_bit: u8,
    limits: DriverLimits,
    fuel: u32,
) -> Result<PccDeclCheckStep, PccSelfCicError> {
    match check_decl_fuel_driver(
        base_levels,
        delta_levels,
        exprs,
        prev_env,
        env_cfg,
        entry,
        fuel,
    ) {
        Ok(()) => Ok(PccDeclCheckStep::Verified(VerifiedDeclSummary {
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
            Ok(PccDeclCheckStep::NeedDepApp {
                cod,
                arg_id,
                budget,
            })
        }
    }
}

/// Finalizes delta replay: runs `check_theorem_fuel_driver` when base env checks cleanly,
/// compares `stmt_b3` against `expected_stmt_b3`, and invokes `verify_export_delta_driver`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            spec_cic_expr_arena_wf(base_levels@, delta_levels@, exprs@),
    )
)]
pub fn pcc_self_finalize_delta_replay(
    base_levels: &[LevelNode],
    delta_levels: &[LevelNode],
    exprs: &[CicExprNode],
    base_env: &[CicDeclEntry],
    full_env: &[CicDeclEntry],
    env_cfg: CicEnvConfig,
    used_dep_thm: bool,
    target_id: u32,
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
    summaries: &[VerifiedDeclSummary],
    limits: DriverLimits,
    fuel: u32,
    base_expr_len: usize,
    delta_expr_len: usize,
) -> Result<VerifiedDeltaReceipt, PccSelfCicError> {
    if !used_dep_thm
        && check_env_fuel_driver(base_levels, delta_levels, exprs, base_env, env_cfg, fuel).is_ok()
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
    let exact_ast_matched = ct_root_eq(stmt_b3, expected_stmt_b3);
    match verify_export_delta_driver(
        base_closure_b3,
        delta_base_closure_b3,
        base_decl_count,
        delta_base_decl_count,
        sorted_base_ids,
        sorted_delta_ids,
        base_permitted_axiom_mask,
        summaries,
        TargetRootPolicy::TargetWithStmt {
            present_in_env: true,
            is_thm,
            level_params_empty,
            exact_ast_matched,
        },
        limits,
        fuel as u64,
        base_expr_len,
        delta_expr_len,
    ) {
        Ok(receipt) => Ok(receipt),
        Err(_) => Err(PccSelfCicError::DriverError),
    }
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
const B_NPKG_V1_MAGIC: [u8; 8] = [
    0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const B_NPKG_V2_MAGIC: [u8; 8] = [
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
    StructuralInvalid,
    ElfWxViolation,
    RxGapUnverified,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmitErrorKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
            Self::StructuralInvalid => "E_NPKG_V3_STRUCTURAL_INVALID",
            Self::ElfWxViolation => "E_NPKG_V3_ELF_WX_VIOLATION",
            Self::RxGapUnverified => "E_NPKG_V3_RX_GAP_UNVERIFIED",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_v3_kind(k: NpkgV3ErrorKind) -> Self {
        match k {
            NpkgV3ErrorKind::LegacyUnreplayedRetired => Self::LegacyUnreplayedRetired,
            NpkgV3ErrorKind::MissingEmbeddedNld1 => Self::MissingEmbeddedNld1,
            NpkgV3ErrorKind::UnverifiedForbidden => Self::UnverifiedForbidden,
            NpkgV3ErrorKind::ProofTampered => Self::ProofTampered,
            NpkgV3ErrorKind::ArtifactBindingMismatch => Self::ArtifactBindingMismatch,
            NpkgV3ErrorKind::SpecIdMismatch => Self::SpecIdMismatch,
            NpkgV3ErrorKind::ReplayFailed => Self::ReplayFailed,
            NpkgV3ErrorKind::UnboundStatement => Self::UnboundStatement,
            NpkgV3ErrorKind::BindingRequired => Self::BindingRequired,
            NpkgV3ErrorKind::CodeBindingMismatch => Self::CodeBindingMismatch,
            NpkgV3ErrorKind::CodeNotReferenced => Self::CodeNotReferenced,
            NpkgV3ErrorKind::MeaningClosureMismatch => Self::MeaningClosureMismatch,
            NpkgV3ErrorKind::LmsSignatureInvalid => Self::LmsSignatureInvalid,
            NpkgV3ErrorKind::DevKeyForbidden => Self::DevKeyForbidden,
            NpkgV3ErrorKind::Unauthenticated
            | NpkgV3ErrorKind::UnreplayedForbiddenByDefault
            | NpkgV3ErrorKind::StructuralInvalid
            | NpkgV3ErrorKind::ExecArchAbsent
            | NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement => Self::StructuralInvalid,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_ouroboros(err: OuroborosBindingError) -> Self {
        match err {
            OuroborosBindingError::NonNpkgV3Container => Self::SecondaryContainerForbidden,
            OuroborosBindingError::EmptyShippedCode | OuroborosBindingError::CodeBytesMismatch => {
                Self::CodeBindingMismatch
            }
            OuroborosBindingError::CodeDefNotReferenced => Self::CodeNotReferenced,
            OuroborosBindingError::MeaningClosureMismatch => Self::MeaningClosureMismatch,
            OuroborosBindingError::DevKeyNotRejected => Self::DevKeyForbidden,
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
            | OuroborosBindingError::ManifestMerkleRootMismatch => Self::ReplayFailed,
        }
    }
}

/// Authentication material for `.npkg` v3 Genesis admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmitAuth<'a> {
    KeylessPinnedSpec {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ExpectedStatement {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_canonical_blake3(canonical_stmt_blake3: [u8; 32]) -> Self {
        Self {
            canonical_stmt_blake3,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_blake3(&self) -> &[u8; 32] {
        &self.canonical_stmt_blake3
    }
}

/// Verifies `.npkg` v3 authentication (keyless pinned spec, SP 800-208 LMS, or 2-level HSS)
/// while unconditionally rejecting `DEV_CI_LMS_PUBKEY_BLAKE3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
            if !ct_root_eq(&inputs.spec_id, &expected_spec_id) {
                return Err(AdmitErrorKind::SpecIdMismatch);
            }
            if let Some(exp) = expected_exec_text_blake3 {
                if !ct_root_eq(&inputs.exec_text_blake3, &exp) {
                    return Err(AdmitErrorKind::ArtifactBindingMismatch);
                }
            }
            if let Some(exp) = expected_artifact_blake3 {
                if !ct_root_eq(&inputs.artifact_blake3, &exp) {
                    return Err(AdmitErrorKind::ArtifactBindingMismatch);
                }
            }
            Ok(MinimalAuthVerdict::KeylessPinnedSpec)
        }
        AdmitAuth::LmsV3 {
            pubkey_bytes,
            sig_bytes,
        } => {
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Verifies a single-ISA `.npkg` v3 payload (ELF64 carrier `PF_X` or flat code) against
/// `exec_text`, preserving `ElfWxViolation` and `ArtifactBindingMismatch`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_verify_single_isa_payload_core(
    payload: &[u8],
    is_exec: bool,
    isa_wire_id: u32,
    exec_text: &[u8],
) -> Result<(), AdmitErrorKind> {
    if payload.len() >= 4usize && eq_bytes(&payload[0usize..4usize], &ELF_MAGIC) {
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
        Ok(())
    } else if !eq_bytes(payload, exec_text) {
        Err(AdmitErrorKind::ArtifactBindingMismatch)
    } else {
        Ok(())
    }
}

/// Verifies an `NFAT` multi-ISA payload (header, `<= 8` slice records, zero-filled gaps,
/// per-slice BLAKE3 digest, ELF64 carrier W^X, `PF_X == exec_text` span, and complete native
/// ISA coverage) with zero heap allocation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    if cnt > 8usize {
        return Err(AdmitErrorKind::StructuralInvalid);
    }
    let zero_e = NfatSliceEntry {
        isa_wire_id: 0u32,
        offset: 0u64,
        len: 0u64,
    };
    let mut entries = [zero_e; 8];
    let mut digests = [[0u8; 32]; 8];
    let mut isas = [NpkgCoreIsaProfile::X86_64Baseline; 8];
    let mut idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx <= cnt && cnt <= 8usize, decreases cnt - idx))]
    while idx < cnt {
        let e = match parse_nfat_slice_record(payload, idx, hdr.slice_count) {
            Ok(v) => v,
            Err(_) => return Err(AdmitErrorKind::StructuralInvalid),
        };
        let isa = match NpkgCoreIsaProfile::from_wire_id(e.isa_wire_id) {
            Some(p) => p,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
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
    let mut covered = [false; 8];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cnt && cnt <= 8usize, decreases cnt - i))]
    while i < cnt {
        let e = entries[i];
        let off = e.offset as usize;
        let len = e.len as usize;
        let end = match off.checked_add(len) {
            Some(v) => v,
            None => return Err(AdmitErrorKind::StructuralInvalid),
        };
        if (off as u64) != e.offset || (len as u64) != e.len || end > payload.len() {
            return Err(AdmitErrorKind::StructuralInvalid);
        }
        let s = &payload[off..end];
        if !ct_root_eq(&blake3_hash_256(s), &digests[i]) {
            return Err(AdmitErrorKind::ProofTampered);
        }
        let isa = isas[i];
        let is_native = match isa {
            NpkgCoreIsaProfile::Wasm32 => false,
            _ => true,
        };
        if is_native {
            let wid = isa.wire_id();
            let pfx = match verify_npkg_v3_elf64_carrier(s, is_exec, wid) {
                Ok(sp) => sp,
                Err(_) => return Err(AdmitErrorKind::ElfWxViolation),
            };
            let span =
                match verify_npkg_v3_nfat_slice_span(wid, pfx.len, exec_text.len(), sym_spans) {
                    Ok(sp) => sp,
                    Err(k) => return Err(AdmitErrorKind::from_v3_kind(k)),
                };
            let pend = match pfx.off.checked_add(pfx.len) {
                Some(v) => v,
                None => return Err(AdmitErrorKind::StructuralInvalid),
            };
            let send = match span.off.checked_add(span.len) {
                Some(v) => v,
                None => return Err(AdmitErrorKind::StructuralInvalid),
            };
            if pend > s.len()
                || send > exec_text.len()
                || !eq_bytes(&s[pfx.off..pend], &exec_text[span.off..send])
            {
                return Err(AdmitErrorKind::ArtifactBindingMismatch);
            }
            if (wid as usize) < 8usize {
                covered[wid as usize] = true;
            }
        }
        i = i + 1usize;
    }
    let mut si: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant si <= sym_spans@.len(), decreases sym_spans@.len() - si)
    )]
    while si < sym_spans.len() {
        let wid = sym_spans[si].isa_wire_id;
        if let Some(p) = NpkgCoreIsaProfile::from_wire_id(wid) {
            let is_native = match p {
                NpkgCoreIsaProfile::Wasm32 => false,
                _ => true,
            };
            if is_native && ((wid as usize) >= 8usize || !covered[wid as usize]) {
                return Err(AdmitErrorKind::ArtifactBindingMismatch);
            }
        }
        si = si + 1usize;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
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
        verus_spec(invariant i <= base_env@.len(), decreases base_env@.len() - i)
    )]
    while i < base_env.len() {
        let e = base_env[i];
        if e.name == id && decl_kind_tag(e.kind) == want_tag && (!eq_ctor || e.quot_eq_single_ctor)
        {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Checks presence & kind of the 5 Lean 4.35 base axiom carrier declarations in `base_env`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
            invariant k <= 48usize && isa_nul <= 48usize && e@.len() >= 128usize,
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

/// Verifies one `NPTB` proof-table entry's hashes, `spec_id` parity, and `NLD1` header envelope.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pcc_self_verify_v3_proof_entry_core(
    e: &[u8],
    expected_spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    rx_slice: &[u8],
    nld1_slice: &[u8],
) -> Result<([u8; 32], [u8; 32], [u8; 32]), AdmitErrorKind> {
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

/// Pure `#![no_std]` zero-alloc iterative 3-color DFS cycle detector on a CSR graph
/// (`adj_offsets.len() == n + 1`, `colors.len() == n`, `dfs_u.len() >= n`, `dfs_ei.len() >= n`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    sp <= n,
                    n < adj_offsets@.len(),
                    n <= colors@.len(),
                    n <= dfs_u@.len(),
                    n <= dfs_ei@.len(),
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
                    colors[v] = 1u8;
                    dfs_u[sp] = v;
                    dfs_ei[sp] = adj_offsets[v];
                    sp = sp + 1usize;
                }
            } else {
                colors[u] = 2u8;
                sp = top;
            }
        }
        if sp > 0usize {
            return Err(PccSelfCicError::DriverError);
        }
        start = start + 1usize;
    }
    Ok(())
}

/// Bounded delta-definition unfolding inside a `PccExprArena` (`rem` recursion budget).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
pub fn pcc_self_unfold_delta_defs_core<A: PccExprArena>(
    arena: &mut A,
    def_vals: &[(u32, u32)],
    eid: u32,
    rem: u32,
) -> u32 {
    if rem == 0u32 {
        return eid;
    }
    let n = match arena.expr_get(eid as usize) {
        Some(node) => node,
        None => return eid,
    };
    match n.kind {
        CicExprKind::Const => match lookup_def_val(def_vals, n.a) {
            Some(v) => pcc_self_unfold_delta_defs_core(arena, def_vals, v, rem - 1u32),
            None => eid,
        },
        CicExprKind::App => {
            let na = pcc_self_unfold_delta_defs_core(arena, def_vals, n.a, rem - 1u32);
            let nb = pcc_self_unfold_delta_defs_core(arena, def_vals, n.b, rem - 1u32);
            if na == n.a && nb == n.b {
                eid
            } else {
                arena.expr_push(CicExprNode {
                    kind: CicExprKind::App,
                    a: na,
                    b: nb,
                    c: n.c,
                })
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
    }
}
