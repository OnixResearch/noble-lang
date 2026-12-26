//! Verus-verified `#![no_std]` Store CAS DAG, SP 800-208 LMS/HSS Envelope & Dev-Key Firewall,
//! `NLD1` Binary-Delta Decode/Allowlist, and `.npkg` v3 Replay/Admission Core
//! (`noble-pcc-elf-core::tcb_parsers::store_lms_delta_core`).
//!
//! Shifts the pure `#![no_std]` TCB logic of `noble-verify-core::{store_linked, pqc_lms,
//! binary_delta_export, npkg_v3_core}` left into Verus SMT proofs (`--no-cheating`):
//! - Store CAS DAG node validation, `NDEP` encode/decode, pin checks, 4 KiB W^X base-table
//!   registration/swap disjointness, table BLAKE3 hashing, and monotone/subtype hot-swap
//!   subsumption ([`verify_store_cas_node_dag_core`] -> [`VerifiedStoreCasDagWitness`]).
//! - SP 800-208 LMS / 2-level HSS envelope & dev-CI key custody firewall, hex wire codec,
//!   pubkey/signature framing, and canonical signing-message construction
//!   ([`verify_lms_envelope_core`], [`verify_hss_l2_envelope_core`] ->
//!   [`VerifiedLmsEnvelopeWitness`]).
//! - `NLD1` binary-delta payload hashing + envelope bounds, index/decl-tail decoding, bounded
//!   name-chain traversal, base-profile allowlist digest+verification, and whole-stream decode
//!   finalization ([`finalize_binary_delta_decode_witness`] ->
//!   [`VerifiedBinaryDeltaDecodeWitness`]).
//! - `.npkg` v3 canonical 358-byte LMS/embedded signing message encoding, `NpkgExecArch`,
//!   single-ISA / NFAT ELF64 carrier binding, proof-entry slice + NLD1 envelope checking,
//!   authentication/custody verification, replay pre/post checks, and seal-permit matching.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or `#[cfg_attr(verus_keep_ghost, verus_verify)]`
//! — zero `assume`/`admit`/`external_body`, zero `unsafe`, zero `#[allow]`, zero `..` wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::{blake3_hash_256, Blake3CoreHasher};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::spec_u64_le;
use crate::nld1_nfat_core::NLD1_HEADER_PREFIX_BYTES;
use crate::npkg_header_core::{
    parse_npkg_v3_dep_table_header, validate_single_executable_container_magic, NpkgV3CoreError,
    NpkgV3ProofEntryGeom, NPKG_DEP_RECORD_BYTES, NPKG_DEP_TABLE_HEADER_BYTES, NPKG_DEP_TABLE_MAGIC,
    NPKG_MAX_DEPS,
};
use crate::ouroboros_binding_core::{verify_genesis_delta_code_binding, GenesisCodeBoundWitness};
use crate::pqc_lms_core::{
    ct_eq_32, is_dev_ci_digest_ct, parse_hss_l2_pubkey_wire, parse_lms_pubkey_wire, read_u32_be,
    validate_hss_l2_signature_wire, validate_lms_signature_wire, verify_hss_l2_signature_wire,
    verify_lms_signature_wire, CoreLmsPubkey, CoreLmsTreeHeight, PqcLmsCoreError,
    HSS_L2_H10_SIGNATURE_BYTES, HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP,
    HSS_PUBKEY_BYTES, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES,
    LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES, LMS_PUBKEY_BYTES, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
    LMS_SIGNATURE_BYTES, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
};
use crate::store_link_core::{
    check_hotswap_dep_not_evicted, check_store_hotswap_subsumption, contract_id256_eq,
    parse_contract_id256, parse_store_dep_record, validate_base_table_disjoint_wx,
    validate_store_contract_ids_unique, ContractId256, StoreBaseRegion, StoreCasEntryRecord,
    StoreDagCoreError, StoreDepCoreError, STORE_DEP_RECORD_BYTES, STORE_MAX_BASE_SLOTS,
    STORE_MAX_DEPS, STORE_MAX_ENTRIES, STORE_TRAMPOLINE_STRIDE,
};
use crate::tcb_parsers::binary_delta_table_core::{
    decode_nld1_ctor_tail, decode_nld1_decl_prefix, decode_nld1_def_tail, decode_nld1_expr_entry,
    decode_nld1_idx, decode_nld1_ind_tail_prefix, decode_nld1_ind_tail_suffix,
    decode_nld1_level_entry, decode_nld1_list_len, decode_nld1_name_entry, decode_nld1_quot_tail,
    decode_nld1_rec_rule, decode_nld1_rec_tail_mid, decode_nld1_string_entry,
    extract_nld1_envelope_bounds, verify_base_profile_allowlist,
    verify_nld1_table_bounds_and_envelope, verify_nld1_table_section_exhaustion,
    BaseProfileAllowlistEntryDesc, BinaryDeltaHeader, BinaryDeltaTableCoreError,
    DecodedNld1ExprEntry, DeltaLevel, DeltaNameEntry, Nld1ByteSpan,
    VerifiedBaseProfileAllowlistWitness, VerifiedNld1TableBoundsWitness, DECL_TAG_AXIOM,
    DECL_TAG_CTOR, DECL_TAG_DEF, DECL_TAG_IND, DECL_TAG_OPAQUE, DECL_TAG_QUOT, DECL_TAG_REC,
    DECL_TAG_THM, HINT_TAG_ABBREV, HINT_TAG_OPAQUE, MAX_DELTA_RECURSION_DEPTH,
    MAX_DELTA_WIRE_BYTES, QUOT_TAG_CTOR, QUOT_TAG_LIFT, QUOT_TAG_TYPE,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::binary_delta_table_core::{
    spec_allowlist_witness_count, spec_tbl_witness_delta_decls, spec_tbl_witness_total_len,
};
use crate::tcb_parsers::linked_admission_core::verify_store_hotswap_subsumption_policy;
use crate::tcb_parsers::npkg_res_cli_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, RawNpkgBaseHeader, VerifiedNfatEntryCore,
    NPKG_ELF_MAGIC,
};
use crate::tcb_parsers::npkg_v3_parse_core::{
    map_npkg_v3_core_error, map_ouroboros_binding_error, npkg_v3_arch_id_of_isa_wire,
    npkg_v3_arch_machine_and_trap, npkg_v3_host_arch_id, parse_and_verify_npkg_v3_proof_table_dir,
    verify_npkg_v3_auth_pins, verify_npkg_v3_custody, verify_npkg_v3_elf64_carrier,
    verify_npkg_v3_nfat_slice_span, verify_npkg_v3_policy_mode, verify_npkg_v3_proof_entry_hashes,
    verify_npkg_v3_symtab_dep_and_arch_dir, NpkgV3ErrorKind, NpkgV3PolicyMode, NpkgV3SymExecSpan,
    ReleaseKeyCustodyProfile, VerifiedNpkgV3HeaderLayoutWitness,
    VerifiedNpkgV3PolicyBindingWitness, NPKG_V3_ARCH_AARCH64, NPKG_V3_ARCH_RISCV64,
    NPKG_V3_ARCH_X86_64, NPKG_V3_LMS_MSG_BYTES,
};
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;
use crate::tcb_parsers::option_b_dag_core::{ExportDeclKind, QuotKind, ReducibilityHint};
use crate::tcb_parsers::strict_json_core::decode_hex_nibble;

// ============================================================================
// Section 1: Constants & Single-Line Result Type Aliases
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_CAS_CODE_DIGEST_DOMAIN_BYTES: [u8; 24] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x2du8,
    0x63u8, 0x61u8, 0x73u8, 0x2du8, 0x63u8, 0x6fu8, 0x64u8, 0x65u8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_TABLE_DIGEST_DOMAIN_BYTES: [u8; 26] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x2du8,
    0x62u8, 0x61u8, 0x73u8, 0x65u8, 0x2du8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x2fu8, 0x76u8,
    0x31u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_CAS_NODE_DIGEST_DOMAIN_BYTES: [u8; 24] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8, 0x2du8,
    0x63u8, 0x61u8, 0x73u8, 0x2du8, 0x6eu8, 0x6fu8, 0x64u8, 0x65u8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8,
];
pub const STORE_CAS_CODE_DIGEST_DOMAIN: &[u8] = b"noble-store-cas-code/v1\0";
pub const STORE_TABLE_DIGEST_DOMAIN: &[u8] = b"noble-store-base-table/v1\0";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SECONDARY_CONTAINER_FORBIDDEN: &'static str = "E_SECONDARY_CONTAINER_FORBIDDEN";

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_ALGORITHM_LABEL_CORE: &'static str = "LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_H10_ALGORITHM_LABEL: &'static str = "LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_H5_ALGORITHM_LABEL: &'static str = "HSS_L2(LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8)";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_L2_H10_ALGORITHM_LABEL: &'static str = "HSS_L2(LMS_SHAKE_M32_H10+LMOTS_SHAKE_N32_W8)";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_DOSSIER_APPROVAL_SIGNATURE_KIND: &'static str = "lms_shake_m32_h5_cnsa2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5: &'static str = "hss_l2_lms_shake_m32_h5_cnsa2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10: &'static str = "hss_l2_lms_shake_m32_h10_cnsa2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_APPROVAL_SIGNING_DOMAIN: &'static str = "noble-lms-approval/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_RECEIPT_SIGNING_DOMAIN: &'static str = "noble-lms-receipt/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SPEC_MANIFEST_DOMAIN: &'static str = "noble-lms-spec-manifest/v1";

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_APPROVAL_DOMAIN_BYTES: [u8; 21] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x61u8, 0x70u8,
    0x70u8, 0x72u8, 0x6fu8, 0x76u8, 0x61u8, 0x6cu8, 0x2fu8, 0x76u8, 0x31u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_RECEIPT_DOMAIN_BYTES: [u8; 20] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x72u8, 0x65u8,
    0x63u8, 0x65u8, 0x69u8, 0x70u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SPEC_MANIFEST_DOMAIN_BYTES: [u8; 26] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x73u8, 0x70u8,
    0x65u8, 0x63u8, 0x2du8, 0x6du8, 0x61u8, 0x6eu8, 0x69u8, 0x66u8, 0x65u8, 0x73u8, 0x74u8, 0x2fu8,
    0x76u8, 0x31u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_DOMAIN_V3_BYTES: [u8; 17] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x6eu8, 0x70u8,
    0x6bu8, 0x67u8, 0x2fu8, 0x76u8, 0x33u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_PAYLOAD_DOMAIN_BYTES: [u8; 26] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2du8, 0x64u8,
    0x65u8, 0x6cu8, 0x74u8, 0x61u8, 0x2du8, 0x65u8, 0x78u8, 0x70u8, 0x6fu8, 0x72u8, 0x74u8, 0x2fu8,
    0x76u8, 0x31u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_ALLOWLIST_DOMAIN_BYTES: [u8; 36] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6eu8, 0x6cu8, 0x64u8, 0x31u8, 0x2du8, 0x62u8,
    0x61u8, 0x73u8, 0x65u8, 0x2du8, 0x70u8, 0x72u8, 0x6fu8, 0x66u8, 0x69u8, 0x6cu8, 0x65u8, 0x2du8,
    0x61u8, 0x6cu8, 0x6cu8, 0x6fu8, 0x77u8, 0x6cu8, 0x69u8, 0x73u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_RECEIPT_MSG_BYTES: usize = 20usize + 1usize + 96usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_SPEC_MANIFEST_MSG_BYTES: usize = 26usize + 1usize + 128usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LMS_APPROVAL_PREFIX_BYTES: usize = 21usize + 1usize + 128usize;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_BAD_HEX: &'static str = "E_LMS_BAD_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_BAD_PUBKEY_LEN: &'static str = "E_LMS_BAD_PUBKEY_LEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_BAD_PUBKEY_TYPE: &'static str = "E_LMS_BAD_PUBKEY_TYPE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_BAD_SIG_LEN: &'static str = "E_LMS_BAD_SIG_LEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_BAD_SIG_TYPE: &'static str = "E_LMS_BAD_SIG_TYPE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_OOB_LEAF: &'static str = "E_LMS_OOB_LEAF";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_MSG_TOO_LONG: &'static str = "E_LMS_MSG_TOO_LONG";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_ROOT_MISMATCH: &'static str = "E_LMS_ROOT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_HSS_BAD_LEVELS: &'static str = "E_HSS_BAD_LEVELS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_HSS_BAD_NSP: &'static str = "E_HSS_BAD_NSP";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_HSS_BAD_PUBKEY_LEN: &'static str = "E_HSS_BAD_PUBKEY_LEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_HSS_BAD_SIG_LEN: &'static str = "E_HSS_BAD_SIG_LEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_HSS_HEIGHT_MISMATCH: &'static str = "E_HSS_HEIGHT_MISMATCH";

pub type SliceSpan = (usize, usize);
pub type StoreSwapPlan = (u64, StoreBaseRegion);
pub type AllowlistVerifiedDigest = (VerifiedBaseProfileAllowlistWitness, [u8; 32]);
pub type SimpleDeclTailResult = (DecodedSimpleDeclTail, usize);
pub type V3KeylessAuthOutcome = (bool, ReleaseKeyCustodyProfile, bool);
pub type V3SignedAuthOutcome = (VerifiedLmsEnvelopeWitness, ReleaseKeyCustodyProfile, bool);
pub type Nld1NameStep = (DeltaNameEntry, u16);
pub type Nld1LevelStep = (DeltaLevel, u16);
pub type Nld1ExprStep = (DecodedNld1ExprEntry, u16);
pub type Nld1DeclHead = (u8, ExportDeclKind, u32, usize);
pub type Nld1IndPrefix = (u64, u64, usize);
pub type Nld1IndSuffix = (bool, bool, u64);
pub type Nld1RecMid = (u64, u64, u64, u64, bool, usize);
pub type Nld1RecRuleStep = (u32, u64, u32);
pub type Nld1StrBytesStep<'a> = (Nld1ByteSpan, &'a [u8]);
pub type ParsedHssSigParts = (LmsSigCore, LmsPkCore, LmsSigCore);

/// Single-item POD input for [`build_store_cas_node_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryInput {
    pub contract_id: [u8; 32],
    pub rx_len: usize,
    pub stack_bound_bytes: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreCasEntryInput {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of(contract_id: [u8; 32], rx_len: usize, stack_bound_bytes: u32) -> Self {
        Self {
            contract_id,
            rx_len,
            stack_bound_bytes,
        }
    }
}

/// Verified bundle returned by [`build_store_cas_node_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct BuiltStoreCasNodeCore {
    pub witness: VerifiedStoreCasDagWitness,
    pub artifact_blake3: [u8; 32],
    pub code_blake3: [u8; 32],
}

/// Verus-verified stateful `#![no_std]` `NLD1` wire decoder cursor.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Nld1StreamDecoder<'a> {
    b: &'a [u8],
    pos: usize,
    tw: VerifiedNld1TableBoundsWitness,
    section_ends: [usize; 5],
}

// ============================================================================
// Section 2: 3 Non-Forgeable Private-Field Sealed Witnesses (+6 E0451 Doctests)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by Store CAS DAG verification
/// ([`verify_store_cas_node_dag_core`], [`verify_store_cas_hotswap_core`], or
/// [`verify_store_cas_subtype_hotswap_core`]).
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness;
/// let _forged = VerifiedStoreCasDagWitness {
///     entry_count: 1,
///     dep_count: 0,
///     code_len: 64,
///     proof_admitted: true,
///     isa_wire_id: 1,
///     max_stack_bound_bytes: 128,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::VerifiedStoreCasDagWitness;
/// let _forged_empty = VerifiedStoreCasDagWitness {
///     entry_count: 0,
///     dep_count: 99,
///     code_len: 0,
///     proof_admitted: true,
///     isa_wire_id: 0,
///     max_stack_bound_bytes: u32::MAX,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStoreCasDagWitness {
    entry_count: u32,
    dep_count: u32,
    code_len: u64,
    proof_admitted: bool,
    isa_wire_id: u32,
    max_stack_bound_bytes: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStoreCasDagWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_entry_count(*self))
    )]
    pub const fn entry_count(&self) -> u32 {
        self.entry_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_dep_count(*self))
    )]
    pub const fn dep_count(&self) -> u32 {
        self.dep_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_proof_admitted(*self))
    )]
    pub const fn proof_admitted(&self) -> bool {
        self.proof_admitted
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_isa_wire_id(*self))
    )]
    pub const fn isa_wire_id(&self) -> u32 {
        self.isa_wire_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_witness_max_stack(*self))
    )]
    pub const fn max_stack_bound_bytes(&self) -> u32 {
        self.max_stack_bound_bytes
    }
}

/// Closed enum of supported SP 800-208 `LMS_SHAKE_M32_*` Merkle tree heights.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(usize)]
pub enum LmsTreeHeight {
    H5 = 5,
    H10 = 10,
}

/// Non-forgeable private-field witness minted ONLY by SP 800-208 LMS/HSS cryptographic
/// envelope verification ([`verify_lms_envelope_core`] or [`verify_hss_l2_envelope_core`]).
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::{
///     LmsTreeHeight, VerifiedLmsEnvelopeWitness,
/// };
/// let _forged = VerifiedLmsEnvelopeWitness {
///     levels: 1,
///     height: LmsTreeHeight::H5,
///     lmots_type: 12,
///     level0_q: 0,
///     level1_q: 0,
///     is_dev_ci_key: false,
///     pubkey_blake3: [0u8; 32],
///     child_pubkey_blake3: [0u8; 32],
///     message_blake3: [0u8; 32],
///     signature_blake3: [0u8; 32],
///     sig0_blake3: [0u8; 32],
///     sig1_blake3: [0u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::{
///     LmsTreeHeight, VerifiedLmsEnvelopeWitness,
/// };
/// let _forged_hss = VerifiedLmsEnvelopeWitness {
///     levels: 2,
///     height: LmsTreeHeight::H10,
///     lmots_type: 12,
///     level0_q: 0,
///     level1_q: 1,
///     is_dev_ci_key: true,
///     pubkey_blake3: [1u8; 32],
///     child_pubkey_blake3: [2u8; 32],
///     message_blake3: [3u8; 32],
///     signature_blake3: [4u8; 32],
///     sig0_blake3: [5u8; 32],
///     sig1_blake3: [6u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLmsEnvelopeWitness {
    levels: u32,
    height: LmsTreeHeight,
    lmots_type: u32,
    level0_q: u32,
    level1_q: u32,
    is_dev_ci_key: bool,
    pubkey_blake3: [u8; 32],
    child_pubkey_blake3: [u8; 32],
    message_blake3: [u8; 32],
    signature_blake3: [u8; 32],
    sig0_blake3: [u8; 32],
    sig1_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLmsEnvelopeWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_levels(*self))
    )]
    pub const fn levels(&self) -> u32 {
        self.levels
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_height(*self))
    )]
    pub const fn height(&self) -> LmsTreeHeight {
        self.height
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_lmots_type(*self))
    )]
    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_level0_q(*self))
    )]
    pub const fn level0_q(&self) -> u32 {
        self.level0_q
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_level1_q(*self))
    )]
    pub const fn level1_q(&self) -> u32 {
        self.level1_q
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_is_dev_ci(*self))
    )]
    pub const fn is_dev_ci_key(&self) -> bool {
        self.is_dev_ci_key
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_pubkey_b3(*self))
    )]
    pub const fn pubkey_blake3(&self) -> &[u8; 32] {
        &self.pubkey_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_child_pk_b3(*self))
    )]
    pub const fn child_pubkey_blake3(&self) -> &[u8; 32] {
        &self.child_pubkey_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_msg_b3(*self))
    )]
    pub const fn message_blake3(&self) -> &[u8; 32] {
        &self.message_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_sig_b3(*self))
    )]
    pub const fn signature_blake3(&self) -> &[u8; 32] {
        &self.signature_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_sig0_b3(*self))
    )]
    pub const fn sig0_blake3(&self) -> &[u8; 32] {
        &self.sig0_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_witness_sig1_b3(*self))
    )]
    pub const fn sig1_blake3(&self) -> &[u8; 32] {
        &self.sig1_blake3
    }
}

/// Non-forgeable private-field witness minted ONLY by [`finalize_binary_delta_decode_witness`]
/// after verified envelope bounds, payload BLAKE3 parity, exact 5-section exhaustion, and
/// declaration-name uniqueness checks pass.
///
/// Zero public fields, zero `Default`, zero `Deserialize`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness;
/// let _forged = VerifiedBinaryDeltaDecodeWitness {
///     wire_bytes_len: 96,
///     header: todo!(),
///     string_count: 0,
///     name_count: 0,
///     level_count: 0,
///     expr_count: 0,
///     decl_count: 0,
///     section_ends: [96; 5],
///     all_decl_names_unique: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::store_lms_delta_core::VerifiedBinaryDeltaDecodeWitness;
/// let _forged_trailing = VerifiedBinaryDeltaDecodeWitness {
///     wire_bytes_len: 128,
///     header: todo!(),
///     string_count: 1,
///     name_count: 1,
///     level_count: 1,
///     expr_count: 1,
///     decl_count: 1,
///     section_ends: [96, 100, 104, 108, 112],
///     all_decl_names_unique: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBinaryDeltaDecodeWitness {
    wire_bytes_len: usize,
    header: BinaryDeltaHeader,
    string_count: u32,
    name_count: u32,
    level_count: u32,
    expr_count: u32,
    decl_count: u32,
    section_ends: [usize; 5],
    all_decl_names_unique: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBinaryDeltaDecodeWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_wire_len(*self))
    )]
    pub const fn wire_bytes_len(&self) -> usize {
        self.wire_bytes_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_header(*self))
    )]
    pub const fn header(&self) -> &BinaryDeltaHeader {
        &self.header
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_decl_count(*self))
    )]
    pub const fn decl_count(&self) -> u32 {
        self.decl_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_all_unique(*self))
    )]
    pub const fn all_decl_names_unique(&self) -> bool {
        self.all_decl_names_unique
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_header(*self).base_closure_blake3)
    )]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.header.base_closure_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_header(*self).base_decl_count)
    )]
    pub const fn base_decl_count(&self) -> u32 {
        self.header.base_decl_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_header(*self).delta_decl_count)
    )]
    pub const fn delta_decl_count(&self) -> u32 {
        self.header.delta_decl_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_header(*self).delta_payload_blake3)
    )]
    pub const fn delta_payload_blake3(&self) -> [u8; 32] {
        self.header.delta_payload_blake3
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_string_count(*self))
    )]
    pub const fn string_count(&self) -> u32 {
        self.string_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_name_count(*self))
    )]
    pub const fn name_count(&self) -> u32 {
        self.name_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_level_count(*self))
    )]
    pub const fn level_count(&self) -> u32 {
        self.level_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_expr_count(*self))
    )]
    pub const fn expr_count(&self) -> u32 {
        self.expr_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_delta_witness_section_ends(*self))
    )]
    pub const fn section_ends(&self) -> [usize; 5] {
        self.section_ends
    }
}

// ============================================================================
// Section 3: Part A — Store CAS DAG Types, Spec Functions & Verified Core
// ============================================================================

/// Closed error kind enum for Store-Native CAS DAG verification, `NDEP` tables,
/// 4 KiB W^X `ArtifactBaseTable` operations, and hot-swap subsumption.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreDagErrorKind {
    SecondaryContainerForbidden,
    NpkgV3StructuralInvalid,
    UnadmittedNodeForbidden,
    DepTableInvalid,
    DepCountExceedsMax,
    HotswapIsaMismatch,
    ArtifactPinMismatch,
    CodePinMismatch,
    IsaPinMismatch,
    LayoutOverflow,
    ZeroEntries,
    EntryCountExceedsMax,
    CodeTooShortForTrampolines,
    BodyBeforeTrampolines,
    BadBodyAlignment,
    DuplicateContractId,
    TrampolineOutOfBounds,
    BadTrampolineOpcode,
    TrampolineTargetMismatch,
    BadTrampolinePadding,
    TrampolineDisplacementOverflow,
    BaseTableExceedsMax,
    NullOrEmptyBaseRegion,
    UnalignedBaseAddress,
    BaseRegionOverflow,
    BaseRegionsOverlap,
    InvalidBaseSlotIndex,
    InvalidEntrySlotIndex,
    SlotAddressOverflow,
    HotswapEntryCountShrank,
    HotswapContractMismatch,
    HotswapCapEscalation,
    HotswapStackWidened,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreDagErrorKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_store_dag_error_code(self))
    )]
    pub const fn code(self) -> &'static str {
        match self {
            Self::SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
            Self::NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
            Self::UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN",
            Self::DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
            Self::DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX",
            Self::HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH",
            Self::ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
            Self::CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH",
            Self::IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH",
            Self::LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
            Self::ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
            Self::EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX",
            Self::CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
            Self::BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES",
            Self::BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
            Self::DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID",
            Self::TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
            Self::BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE",
            Self::TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
            Self::BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING",
            Self::TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
            Self::BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL",
            Self::NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
            Self::UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE",
            Self::BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
            Self::BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP",
            Self::InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
            Self::InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT",
            Self::SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
            Self::HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK",
            Self::HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
            Self::HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION",
            Self::HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_core(err: StoreDagCoreError) -> Self {
        match err {
            StoreDagCoreError::ZeroEntries => Self::ZeroEntries,
            StoreDagCoreError::EntryCountExceedsMax => Self::EntryCountExceedsMax,
            StoreDagCoreError::CodeTooShortForTrampolines => Self::CodeTooShortForTrampolines,
            StoreDagCoreError::BodyBeforeTrampolines => Self::BodyBeforeTrampolines,
            StoreDagCoreError::BadBodyAlignment => Self::BadBodyAlignment,
            StoreDagCoreError::DuplicateContractId => Self::DuplicateContractId,
            StoreDagCoreError::TrampolineOutOfBounds => Self::TrampolineOutOfBounds,
            StoreDagCoreError::BadTrampolineOpcode => Self::BadTrampolineOpcode,
            StoreDagCoreError::TrampolineTargetMismatch => Self::TrampolineTargetMismatch,
            StoreDagCoreError::BadTrampolinePadding => Self::BadTrampolinePadding,
            StoreDagCoreError::TrampolineDisplacementOverflow => {
                Self::TrampolineDisplacementOverflow
            }
            StoreDagCoreError::BaseTableExceedsMax => Self::BaseTableExceedsMax,
            StoreDagCoreError::NullOrEmptyBaseRegion => Self::NullOrEmptyBaseRegion,
            StoreDagCoreError::UnalignedBaseAddress => Self::UnalignedBaseAddress,
            StoreDagCoreError::BaseRegionOverflow => Self::BaseRegionOverflow,
            StoreDagCoreError::BaseRegionsOverlap => Self::BaseRegionsOverlap,
            StoreDagCoreError::InvalidBaseSlotIndex => Self::InvalidBaseSlotIndex,
            StoreDagCoreError::InvalidEntrySlotIndex => Self::InvalidEntrySlotIndex,
            StoreDagCoreError::SlotAddressOverflow => Self::SlotAddressOverflow,
            StoreDagCoreError::HotswapEntryCountShrank => Self::HotswapEntryCountShrank,
            StoreDagCoreError::HotswapContractMismatch => Self::HotswapContractMismatch,
            StoreDagCoreError::HotswapCapEscalation => Self::HotswapCapEscalation,
            StoreDagCoreError::HotswapStackWidened => Self::HotswapStackWidened,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_single_container_err(err: NpkgV3CoreError) -> Self {
        match err {
            NpkgV3CoreError::SecondaryContainerForbidden => Self::SecondaryContainerForbidden,
            _ => Self::NpkgV3StructuralInvalid,
        }
    }
}

/// Pure `#![no_std]` POD dependency record stored in an `NDEP` table (`64` bytes on wire).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreDepRecord {
    pub dep_artifact_blake3: [u8; 32],
    pub dep_abi_id: [u8; 32],
}

/// Sealed `#![no_std]` Store CAS entry view pairing 256-bit byte `contract_id` with its
/// verified [`StoreCasEntryRecord`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreCasEntryView {
    contract_id: [u8; 32],
    core_record: StoreCasEntryRecord,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreCasEntryView {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified_parts(
        contract_id: [u8; 32],
        core_record: StoreCasEntryRecord,
    ) -> Self {
        Self {
            contract_id,
            core_record,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_contract_id(*self))
    )]
    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self))
    )]
    pub const fn core_record(&self) -> StoreCasEntryRecord {
        self.core_record
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self).slot_index)
    )]
    pub const fn slot_index(&self) -> u32 {
        self.core_record.slot_index
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self).body_offset)
    )]
    pub const fn body_offset(&self) -> u32 {
        self.core_record.body_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self).body_len)
    )]
    pub const fn body_len(&self) -> u32 {
        self.core_record.body_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self).stack_bound_bytes)
    )]
    pub const fn stack_bound_bytes(&self) -> u32 {
        self.core_record.stack_bound_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_entry_view_core_record(*self).cap_mask)
    )]
    pub const fn cap_mask(&self) -> u64 {
        self.core_record.cap_mask
    }
}

/// POD input record for hashing one active `ArtifactBaseTable` slot into `table_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreTableSlotDigestInput {
    pub dep_idx: u32,
    pub base_addr: u64,
    pub code_len: u64,
    pub entry_count: u32,
    pub isa_wire_id: u32,
    pub generation: u64,
    pub artifact_blake3: [u8; 32],
    pub code_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreTableSlotDigestInput {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of(
        dep_idx: u32,
        base_addr: u64,
        code_len: u64,
        entry_count: u32,
        isa_wire_id: u32,
        generation: u64,
        artifact_blake3: [u8; 32],
        code_blake3: [u8; 32],
    ) -> Self {
        Self {
            dep_idx,
            base_addr,
            code_len,
            entry_count,
            isa_wire_id,
            generation,
            artifact_blake3,
            code_blake3,
        }
    }
}

/// Parsed prefix of an LMS signature wire encoding (`1132` bytes before Merkle path).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LmsSigPrefixCore {
    pub q: u32,
    pub lmots_type: u32,
    pub c: [u8; 32],
    pub y: [[u8; 32]; LMOTS_P],
    pub height: LmsTreeHeight,
}

/// Decoded fixed-structure tail of a non-list `NLD1` declaration kind.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedSimpleDeclTail {
    Axiom,
    Thm(u32),
    Opaque(u32),
    Def(u32, ReducibilityHint),
    Quot(QuotKind),
    Ctor(u32, u64, u64, u64),
}

/// Canonical `.npkg` v3 LMS signing inputs (`358`-byte deterministic message).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV3 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub version: u32,
    pub verification_depth: u32,
}

/// Closed enum of executable CPU architectures supported by `.npkg` v3.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgExecArch {
    X86_64,
    Aarch64,
    Riscv64,
}

/// Verified slice bounds and hashes extracted from one `NPTB` proof-table entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedV3ProofEntryCore {
    pub tr_start: usize,
    pub tr_len: usize,
    pub rx_start: usize,
    pub rx_len: usize,
    pub nld1_start: usize,
    pub nld1_len: usize,
    pub spec_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub nld1_blake3: [u8; 32],
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_store_witness_entry_count(w: VerifiedStoreCasDagWitness) -> u32 {
    w.entry_count
}

pub closed spec fn spec_store_witness_dep_count(w: VerifiedStoreCasDagWitness) -> u32 {
    w.dep_count
}

pub closed spec fn spec_store_witness_code_len(w: VerifiedStoreCasDagWitness) -> u64 {
    w.code_len
}

pub closed spec fn spec_store_witness_proof_admitted(w: VerifiedStoreCasDagWitness) -> bool {
    w.proof_admitted
}

pub closed spec fn spec_store_witness_isa_wire_id(w: VerifiedStoreCasDagWitness) -> u32 {
    w.isa_wire_id
}

pub closed spec fn spec_store_witness_max_stack(w: VerifiedStoreCasDagWitness) -> u32 {
    w.max_stack_bound_bytes
}

pub closed spec fn spec_lms_witness_levels(w: VerifiedLmsEnvelopeWitness) -> u32 {
    w.levels
}

pub closed spec fn spec_lms_witness_height(w: VerifiedLmsEnvelopeWitness) -> LmsTreeHeight {
    w.height
}

pub closed spec fn spec_lms_witness_lmots_type(w: VerifiedLmsEnvelopeWitness) -> u32 {
    w.lmots_type
}

pub closed spec fn spec_lms_witness_level0_q(w: VerifiedLmsEnvelopeWitness) -> u32 {
    w.level0_q
}

pub closed spec fn spec_lms_witness_level1_q(w: VerifiedLmsEnvelopeWitness) -> u32 {
    w.level1_q
}

pub closed spec fn spec_lms_witness_is_dev_ci(w: VerifiedLmsEnvelopeWitness) -> bool {
    w.is_dev_ci_key
}

pub closed spec fn spec_lms_witness_pubkey_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.pubkey_blake3
}

pub closed spec fn spec_lms_witness_child_pk_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.child_pubkey_blake3
}

pub closed spec fn spec_lms_witness_msg_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.message_blake3
}

pub closed spec fn spec_lms_witness_sig_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.signature_blake3
}

pub closed spec fn spec_lms_witness_sig0_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.sig0_blake3
}

pub closed spec fn spec_lms_witness_sig1_b3(w: VerifiedLmsEnvelopeWitness) -> [u8; 32] {
    w.sig1_blake3
}

pub closed spec fn spec_delta_witness_wire_len(w: VerifiedBinaryDeltaDecodeWitness) -> usize {
    w.wire_bytes_len
}

pub closed spec fn spec_delta_witness_header(w: VerifiedBinaryDeltaDecodeWitness) -> BinaryDeltaHeader {
    w.header
}

pub closed spec fn spec_delta_witness_decl_count(w: VerifiedBinaryDeltaDecodeWitness) -> u32 {
    w.decl_count
}

pub closed spec fn spec_delta_witness_all_unique(w: VerifiedBinaryDeltaDecodeWitness) -> bool {
    w.all_decl_names_unique
}

pub closed spec fn spec_delta_witness_string_count(w: VerifiedBinaryDeltaDecodeWitness) -> u32 {
    w.string_count
}

pub closed spec fn spec_delta_witness_name_count(w: VerifiedBinaryDeltaDecodeWitness) -> u32 {
    w.name_count
}

pub closed spec fn spec_delta_witness_level_count(w: VerifiedBinaryDeltaDecodeWitness) -> u32 {
    w.level_count
}

pub closed spec fn spec_delta_witness_expr_count(w: VerifiedBinaryDeltaDecodeWitness) -> u32 {
    w.expr_count
}

pub closed spec fn spec_delta_witness_section_ends(w: VerifiedBinaryDeltaDecodeWitness) -> [usize; 5] {
    w.section_ends
}

pub closed spec fn spec_entry_view_contract_id(e: StoreCasEntryView) -> [u8; 32] {
    e.contract_id
}

pub closed spec fn spec_entry_view_core_record(e: StoreCasEntryView) -> StoreCasEntryRecord {
    e.core_record
}

pub closed spec fn spec_dec_bytes<'a>(d: Nld1StreamDecoder<'a>) -> Seq<u8> {
    d.b@
}

pub closed spec fn spec_dec_pos<'a>(d: Nld1StreamDecoder<'a>) -> usize {
    d.pos
}

pub open spec fn spec_store_dag_error_code(k: StoreDagErrorKind) -> &'static str {
    match k {
        StoreDagErrorKind::SecondaryContainerForbidden => E_SECONDARY_CONTAINER_FORBIDDEN,
        StoreDagErrorKind::NpkgV3StructuralInvalid => "E_STORE_DAG_NPKG_V3_INVALID",
        StoreDagErrorKind::UnadmittedNodeForbidden => "E_STORE_DAG_UNADMITTED_NODE_FORBIDDEN",
        StoreDagErrorKind::DepTableInvalid => "E_STORE_DAG_NDEP_INVALID",
        StoreDagErrorKind::DepCountExceedsMax => "E_STORE_DAG_DEP_COUNT_EXCEEDS_MAX",
        StoreDagErrorKind::HotswapIsaMismatch => "E_STORE_DAG_HOTSWAP_ISA_MISMATCH",
        StoreDagErrorKind::ArtifactPinMismatch => "E_STORE_DAG_ARTIFACT_PIN_MISMATCH",
        StoreDagErrorKind::CodePinMismatch => "E_STORE_DAG_CODE_PIN_MISMATCH",
        StoreDagErrorKind::IsaPinMismatch => "E_STORE_DAG_ISA_PIN_MISMATCH",
        StoreDagErrorKind::LayoutOverflow => "E_STORE_DAG_LAYOUT_OVERFLOW",
        StoreDagErrorKind::ZeroEntries => "E_STORE_DAG_ZERO_ENTRIES",
        StoreDagErrorKind::EntryCountExceedsMax => "E_STORE_DAG_ENTRY_COUNT_EXCEEDS_MAX",
        StoreDagErrorKind::CodeTooShortForTrampolines => "E_STORE_DAG_CODE_TOO_SHORT",
        StoreDagErrorKind::BodyBeforeTrampolines => "E_STORE_DAG_BODY_BEFORE_TRAMPOLINES",
        StoreDagErrorKind::BadBodyAlignment => "E_STORE_DAG_BAD_BODY_ALIGNMENT",
        StoreDagErrorKind::DuplicateContractId => "E_STORE_DAG_DUPLICATE_CONTRACT_ID",
        StoreDagErrorKind::TrampolineOutOfBounds => "E_STORE_DAG_TRAMPOLINE_OOB",
        StoreDagErrorKind::BadTrampolineOpcode => "E_STORE_DAG_BAD_TRAMPOLINE_OPCODE",
        StoreDagErrorKind::TrampolineTargetMismatch => "E_STORE_DAG_TRAMPOLINE_TARGET_MISMATCH",
        StoreDagErrorKind::BadTrampolinePadding => "E_STORE_DAG_BAD_TRAMPOLINE_PADDING",
        StoreDagErrorKind::TrampolineDisplacementOverflow => "E_STORE_DAG_TRAMPOLINE_DISP_OVERFLOW",
        StoreDagErrorKind::BaseTableExceedsMax => "E_STORE_DAG_BASE_TABLE_FULL",
        StoreDagErrorKind::NullOrEmptyBaseRegion => "E_STORE_DAG_NULL_OR_EMPTY_BASE",
        StoreDagErrorKind::UnalignedBaseAddress => "E_STORE_DAG_UNALIGNED_BASE",
        StoreDagErrorKind::BaseRegionOverflow => "E_STORE_DAG_BASE_OVERFLOW",
        StoreDagErrorKind::BaseRegionsOverlap => "E_STORE_DAG_BASE_OVERLAP",
        StoreDagErrorKind::InvalidBaseSlotIndex => "E_STORE_DAG_INVALID_BASE_SLOT",
        StoreDagErrorKind::InvalidEntrySlotIndex => "E_STORE_DAG_INVALID_ENTRY_SLOT",
        StoreDagErrorKind::SlotAddressOverflow => "E_STORE_DAG_SLOT_ADDR_OVERFLOW",
        StoreDagErrorKind::HotswapEntryCountShrank => "E_STORE_DAG_HOTSWAP_ENTRY_COUNT_SHRANK",
        StoreDagErrorKind::HotswapContractMismatch => "E_STORE_DAG_HOTSWAP_CONTRACT_MISMATCH",
        StoreDagErrorKind::HotswapCapEscalation => "E_STORE_DAG_HOTSWAP_CAP_ESCALATION",
        StoreDagErrorKind::HotswapStackWidened => "E_STORE_DAG_HOTSWAP_STACK_WIDENED",
    }
}

pub open spec fn spec_store_dag_from_core(err: StoreDagCoreError) -> StoreDagErrorKind {
    match err {
        StoreDagCoreError::ZeroEntries => StoreDagErrorKind::ZeroEntries,
        StoreDagCoreError::EntryCountExceedsMax => StoreDagErrorKind::EntryCountExceedsMax,
        StoreDagCoreError::CodeTooShortForTrampolines => {
            StoreDagErrorKind::CodeTooShortForTrampolines
        }
        StoreDagCoreError::BodyBeforeTrampolines => StoreDagErrorKind::BodyBeforeTrampolines,
        StoreDagCoreError::BadBodyAlignment => StoreDagErrorKind::BadBodyAlignment,
        StoreDagCoreError::DuplicateContractId => StoreDagErrorKind::DuplicateContractId,
        StoreDagCoreError::TrampolineOutOfBounds => StoreDagErrorKind::TrampolineOutOfBounds,
        StoreDagCoreError::BadTrampolineOpcode => StoreDagErrorKind::BadTrampolineOpcode,
        StoreDagCoreError::TrampolineTargetMismatch => StoreDagErrorKind::TrampolineTargetMismatch,
        StoreDagCoreError::BadTrampolinePadding => StoreDagErrorKind::BadTrampolinePadding,
        StoreDagCoreError::TrampolineDisplacementOverflow => {
            StoreDagErrorKind::TrampolineDisplacementOverflow
        }
        StoreDagCoreError::BaseTableExceedsMax => StoreDagErrorKind::BaseTableExceedsMax,
        StoreDagCoreError::NullOrEmptyBaseRegion => StoreDagErrorKind::NullOrEmptyBaseRegion,
        StoreDagCoreError::UnalignedBaseAddress => StoreDagErrorKind::UnalignedBaseAddress,
        StoreDagCoreError::BaseRegionOverflow => StoreDagErrorKind::BaseRegionOverflow,
        StoreDagCoreError::BaseRegionsOverlap => StoreDagErrorKind::BaseRegionsOverlap,
        StoreDagCoreError::InvalidBaseSlotIndex => StoreDagErrorKind::InvalidBaseSlotIndex,
        StoreDagCoreError::InvalidEntrySlotIndex => StoreDagErrorKind::InvalidEntrySlotIndex,
        StoreDagCoreError::SlotAddressOverflow => StoreDagErrorKind::SlotAddressOverflow,
        StoreDagCoreError::HotswapEntryCountShrank => StoreDagErrorKind::HotswapEntryCountShrank,
        StoreDagCoreError::HotswapContractMismatch => StoreDagErrorKind::HotswapContractMismatch,
        StoreDagCoreError::HotswapCapEscalation => StoreDagErrorKind::HotswapCapEscalation,
        StoreDagCoreError::HotswapStackWidened => StoreDagErrorKind::HotswapStackWidened,
    }
}

pub open spec fn spec_ndep_encoded_len(dep_count: int) -> int {
    (NPKG_DEP_TABLE_HEADER_BYTES as int) + dep_count * (STORE_DEP_RECORD_BYTES as int)
}

pub open spec fn spec_lms_height_val(h: LmsTreeHeight) -> usize {
    match h {
        LmsTreeHeight::H5 => LMS_TREE_HEIGHT,
        LmsTreeHeight::H10 => LMS_H10_TREE_HEIGHT,
    }
}

pub open spec fn spec_lms_max_leaves_val(h: LmsTreeHeight) -> u32 {
    match h {
        LmsTreeHeight::H5 => LMS_MAX_LEAVES,
        LmsTreeHeight::H10 => LMS_H10_MAX_LEAVES,
    }
}

pub open spec fn spec_lms_typecode_val(h: LmsTreeHeight) -> u32 {
    match h {
        LmsTreeHeight::H5 => LMS_SHAKE_M32_H5,
        LmsTreeHeight::H10 => LMS_SHAKE_M32_H10,
    }
}

pub open spec fn spec_lms_sig_bytes_val(h: LmsTreeHeight) -> usize {
    match h {
        LmsTreeHeight::H5 => LMS_SIGNATURE_BYTES,
        LmsTreeHeight::H10 => LMS_H10_SIGNATURE_BYTES,
    }
}

pub open spec fn spec_hss_sig_bytes_val(h: LmsTreeHeight) -> usize {
    match h {
        LmsTreeHeight::H5 => HSS_L2_H5_SIGNATURE_BYTES,
        LmsTreeHeight::H10 => HSS_L2_H10_SIGNATURE_BYTES,
    }
}

pub open spec fn spec_hex_lower_nibble(n: u8) -> u8 {
    if n < 10u8 {
        (0x30u8 + n) as u8
    } else {
        (0x61u8 + (n - 10u8)) as u8
    }
}

pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

pub open spec fn spec_map_pqc_lms_error_code(e: PqcLmsCoreError) -> &'static str {
    match e {
        PqcLmsCoreError::BadPubkeyLen => E_LMS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadPubkeyType => E_LMS_BAD_PUBKEY_TYPE,
        PqcLmsCoreError::BadSigLen => E_LMS_BAD_SIG_LEN,
        PqcLmsCoreError::BadSigType => E_LMS_BAD_SIG_TYPE,
        PqcLmsCoreError::OobLeaf => E_LMS_OOB_LEAF,
        PqcLmsCoreError::MsgTooLong => E_LMS_MSG_TOO_LONG,
        PqcLmsCoreError::RootMismatch => E_LMS_ROOT_MISMATCH,
        PqcLmsCoreError::BadHssLevels => E_HSS_BAD_LEVELS,
        PqcLmsCoreError::BadHssNsp => E_HSS_BAD_NSP,
        PqcLmsCoreError::BadHssPubkeyLen => E_HSS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadHssSigLen => E_HSS_BAD_SIG_LEN,
        PqcLmsCoreError::HssHeightMismatch => E_HSS_HEIGHT_MISMATCH,
    }
}

pub open spec fn spec_arch_id(a: NpkgExecArch) -> u8 {
    match a {
        NpkgExecArch::X86_64 => NPKG_V3_ARCH_X86_64,
        NpkgExecArch::Aarch64 => NPKG_V3_ARCH_AARCH64,
        NpkgExecArch::Riscv64 => NPKG_V3_ARCH_RISCV64,
    }
}

pub open spec fn spec_bytes32_eq(a: [u8; 32], b: [u8; 32]) -> bool {
    a@ == b@
}

pub open spec fn spec_is_valid_store_isa_wire(w: u32) -> bool {
    1u32 <= w && w <= 6u32
}

pub open spec fn spec_store_max_stack(entries: Seq<StoreCasEntryRecord>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0nat
    } else {
        let prev = spec_store_max_stack(entries.drop_last());
        let last = entries.last().stack_bound_bytes as nat;
        if last > prev { last } else { prev }
    }
}

pub open spec fn spec_subtype_contract_match(
    old_id: [u8; 32],
    new_id: [u8; 32],
    old_c: [u8; 32],
    new_c: [u8; 32],
) -> bool {
    if spec_bytes32_eq(old_id, old_c) {
        spec_bytes32_eq(new_id, new_c)
    } else {
        spec_bytes32_eq(new_id, old_id)
    }
}

pub open spec fn spec_slice_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

pub open spec fn spec_contract_id_from_b32(b: [u8; 32]) -> ContractId256 {
    ContractId256 {
        w0: spec_u64_le(b@, 0) as u64,
        w1: spec_u64_le(b@, 8) as u64,
        w2: spec_u64_le(b@, 16) as u64,
        w3: spec_u64_le(b@, 24) as u64,
    }
}

pub open spec fn spec_ndep_header_valid_len(dep_count: usize) -> bool {
    dep_count <= STORE_MAX_DEPS as usize
        && (NPKG_DEP_TABLE_HEADER_BYTES as usize) + dep_count * STORE_DEP_RECORD_BYTES <= 4112usize
}

pub open spec fn spec_approval_msg_len(by_len: int, at_len: int) -> int {
    (LMS_APPROVAL_PREFIX_BYTES as int) + 4 + by_len + 4 + at_len
}

} // verus!

/// Write a 32-bit little-endian integer into `out[off..off + 4]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            off + 4 <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            final(out)@[off as int] == (v & 0xffu32) as u8,
            final(out)@[off as int + 1] == ((v >> 8u32) & 0xffu32) as u8,
            final(out)@[off as int + 2] == ((v >> 16u32) & 0xffu32) as u8,
            final(out)@[off as int + 3] == ((v >> 24u32) & 0xffu32) as u8,
            forall|i: int| 0 <= i < final(out)@.len() && (i < off || i >= off + 4) ==> final(out)@[i] == old(out)@[i],
    )
)]
pub fn write_u32_le_into(out: &mut [u8], off: usize, v: u32) {
    out[off] = (v & 0xffu32) as u8;
    out[off + 1usize] = ((v >> 8u32) & 0xffu32) as u8;
    out[off + 2usize] = ((v >> 16u32) & 0xffu32) as u8;
    out[off + 3usize] = ((v >> 24u32) & 0xffu32) as u8;
}

/// Write a 32-bit big-endian integer into `out[off..off + 4]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            off + 4 <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            final(out)@[off as int] == ((v >> 24u32) & 0xffu32) as u8,
            final(out)@[off as int + 1] == ((v >> 16u32) & 0xffu32) as u8,
            final(out)@[off as int + 2] == ((v >> 8u32) & 0xffu32) as u8,
            final(out)@[off as int + 3] == (v & 0xffu32) as u8,
            forall|i: int| 0 <= i < final(out)@.len() && (i < off || i >= off + 4) ==> final(out)@[i] == old(out)@[i],
    )
)]
pub fn write_u32_be_into(out: &mut [u8], off: usize, v: u32) {
    out[off] = ((v >> 24u32) & 0xffu32) as u8;
    out[off + 1usize] = ((v >> 16u32) & 0xffu32) as u8;
    out[off + 2usize] = ((v >> 8u32) & 0xffu32) as u8;
    out[off + 3usize] = (v & 0xffu32) as u8;
}

/// Write a 64-bit little-endian integer into `out[off..off + 8]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            off + 8 <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            final(out)@[off as int] == (v & 0xffu64) as u8,
            final(out)@[off as int + 7] == ((v >> 56u64) & 0xffu64) as u8,
            forall|i: int| 0 <= i < final(out)@.len() && (i < off || i >= off + 8) ==> final(out)@[i] == old(out)@[i],
    )
)]
pub fn write_u64_le_into(out: &mut [u8], off: usize, v: u64) {
    out[off] = (v & 0xffu64) as u8;
    out[off + 1usize] = ((v >> 8u64) & 0xffu64) as u8;
    out[off + 2usize] = ((v >> 16u64) & 0xffu64) as u8;
    out[off + 3usize] = ((v >> 24u64) & 0xffu64) as u8;
    out[off + 4usize] = ((v >> 32u64) & 0xffu64) as u8;
    out[off + 5usize] = ((v >> 40u64) & 0xffu64) as u8;
    out[off + 6usize] = ((v >> 48u64) & 0xffu64) as u8;
    out[off + 7usize] = ((v >> 56u64) & 0xffu64) as u8;
}

/// Copy `src` into `dst[off..off + src.len()]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            off + src@.len() <= old(dst)@.len(),
            off + src@.len() <= usize::MAX,
        ensures
            final(dst)@.len() == old(dst)@.len(),
            forall|i: int| 0 <= i < src@.len() ==> final(dst)@[off + i] == src@[i],
            forall|i: int| 0 <= i < final(dst)@.len() && (i < off || i >= off + src@.len())
                ==> final(dst)@[i] == old(dst)@[i],
    )
)]
pub fn copy_slice_into(dst: &mut [u8], off: usize, src: &[u8]) {
    let mut i: usize = 0usize;
    let n = src.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == src@.len(),
            off + n <= dst@.len(),
            off + n <= usize::MAX,
            dst@.len() == old(dst)@.len(),
            forall|j: int| 0 <= j < i ==> dst@[off + j] == src@[j],
            forall|j: int| 0 <= j < dst@.len() && (j < off || j >= off + n)
                ==> dst@[j] == old(dst)@[j],
        decreases n - i,
    ))]
    while i < n {
        dst[off + i] = src[i];
        i = i + 1usize;
    }
}

/// Copy 32 bytes from `src[off..off + 32]` into a fixed `[u8; 32]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            off + 32 <= src@.len(),
            off + 32 <= usize::MAX,
        ensures
            forall|i: int| 0 <= i < 32 ==> res@[i] == src@[off + i],
    )
)]
pub fn copy_bytes32_at(src: &[u8], off: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            off + 32 <= src@.len(),
            off + 32 <= usize::MAX,
            forall|j: int| 0 <= j < i ==> out@[j] == src@[off + j],
        decreases 32 - i,
    ))]
    while i < 32usize {
        out[i] = src[off + i];
        i = i + 1usize;
    }
    out
}

/// Exact byte-slice equality check without `alloc`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_slice_bytes_eq(a@, b@),
    )
)]
pub fn slices_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    let n = a.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == a@.len() && n == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Convert 32 little-endian bytes into a [`ContractId256`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_contract_id_from_b32(*b),
    )
)]
pub fn contract_id_from_bytes32(b: &[u8; 32]) -> ContractId256 {
    match parse_contract_id256(b, 0usize) {
        Some(c) => c,
        None => ContractId256 {
            w0: 0u64,
            w1: 0u64,
            w2: 0u64,
            w3: 0u64,
        },
    }
}

/// Convert a [`ContractId256`] back into 32 little-endian bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@[0] == (c.w0 & 0xffu64) as u8,
            res@[8] == (c.w1 & 0xffu64) as u8,
            res@[16] == (c.w2 & 0xffu64) as u8,
            res@[24] == (c.w3 & 0xffu64) as u8,
    )
)]
pub fn contract_id_to_bytes32(c: ContractId256) -> [u8; 32] {
    let mut out = [0u8; 32];
    write_u64_le_into(&mut out, 0usize, c.w0);
    write_u64_le_into(&mut out, 8usize, c.w1);
    write_u64_le_into(&mut out, 16usize, c.w2);
    write_u64_le_into(&mut out, 24usize, c.w3);
    out
}

/// Compute `BLAKE3(STORE_CAS_CODE_DIGEST_DOMAIN || code)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res@.len() == 32)
)]
pub fn compute_store_cas_code_blake3_core(code: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&STORE_CAS_CODE_DIGEST_DOMAIN_BYTES);
    h.update(code);
    h.finalize()
}

/// Compute `BLAKE3("noble-store-cas-node/v1\0" || hdr_b3 || pt_b3 || ndep)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res@.len() == 32)
)]
pub fn compute_store_cas_node_artifact_blake3_core(
    hdr_b3: &[u8; 32],
    pt_b3: &[u8; 32],
    ndep: &[u8],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&STORE_CAS_NODE_DIGEST_DOMAIN_BYTES);
    h.update(hdr_b3);
    h.update(pt_b3);
    h.update(ndep);
    h.finalize()
}

/// Compute canonical `ArtifactBaseTable` BLAKE3 digest over all active slots.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res@.len() == 32)
)]
pub fn compute_store_table_blake3_core(slots: &[StoreTableSlotDigestInput]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&STORE_TABLE_DIGEST_DOMAIN_BYTES);
    let mut len_buf = [0u8; 4];
    write_u32_le_into(&mut len_buf, 0usize, slots.len() as u32);
    h.update(&len_buf);
    let mut i: usize = 0usize;
    let n = slots.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == slots@.len(),
        decreases n - i,
    ))]
    while i < n {
        let s = slots[i];
        let mut hdr = [0u8; 36];
        write_u32_le_into(&mut hdr, 0usize, s.dep_idx);
        write_u64_le_into(&mut hdr, 4usize, s.base_addr);
        write_u64_le_into(&mut hdr, 12usize, s.code_len);
        write_u32_le_into(&mut hdr, 20usize, s.entry_count);
        write_u32_le_into(&mut hdr, 24usize, s.isa_wire_id);
        write_u64_le_into(&mut hdr, 28usize, s.generation);
        h.update(&hdr);
        h.update(&s.artifact_blake3);
        h.update(&s.code_blake3);
        i = i + 1usize;
    }
    h.finalize()
}

/// Verify single-container `.npkg` v3 magic and map errors to [`StoreDagErrorKind`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> b@.len() >= 8,
    )
)]
pub fn verify_store_single_container_magic_core(b: &[u8]) -> Result<(), StoreDagErrorKind> {
    match validate_single_executable_container_magic(b) {
        Ok(()) => Ok(()),
        Err(e) => Err(StoreDagErrorKind::from_single_container_err(e)),
    }
}

/// Exact checked byte length of an `NDEP` table encoding `dep_count` dependencies.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) => dep_count <= STORE_MAX_DEPS as usize
                    && n as int == spec_ndep_encoded_len(dep_count as int)
                    && n <= 4112usize,
                Err(k) => dep_count > STORE_MAX_DEPS as usize
                    && k == StoreDagErrorKind::DepCountExceedsMax,
            },
    )
)]
pub fn ndep_encoded_len_core(dep_count: usize) -> Result<usize, StoreDagErrorKind> {
    if dep_count > STORE_MAX_DEPS as usize {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    let hdr = NPKG_DEP_TABLE_HEADER_BYTES as usize;
    Ok(hdr + dep_count * STORE_DEP_RECORD_BYTES)
}

/// Encode `deps` into a caller-provided `NDEP` buffer, returning exact written length.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(n) => deps@.len() <= STORE_MAX_DEPS as usize
                    && n as int == spec_ndep_encoded_len(deps@.len() as int)
                    && n <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
pub fn encode_ndep_table_into(
    deps: &[StoreDepRecord],
    out: &mut [u8],
) -> Result<usize, StoreDagErrorKind> {
    let total = match ndep_encoded_len_core(deps.len()) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if out.len() < total {
        return Err(StoreDagErrorKind::LayoutOverflow);
    }
    copy_slice_into(out, 0usize, &NPKG_DEP_TABLE_MAGIC);
    write_u32_le_into(out, 8usize, deps.len() as u32);
    write_u32_le_into(out, 12usize, 0u32);
    let hdr = NPKG_DEP_TABLE_HEADER_BYTES as usize;
    let mut i: usize = 0usize;
    let n = deps.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == deps@.len(),
            n <= STORE_MAX_DEPS as usize,
            hdr == NPKG_DEP_TABLE_HEADER_BYTES as usize,
            total == hdr + n * STORE_DEP_RECORD_BYTES,
            total <= out@.len(),
            out@.len() == old(out)@.len(),
        decreases n - i,
    ))]
    while i < n {
        let base = hdr + i * STORE_DEP_RECORD_BYTES;
        copy_slice_into(out, base, &deps[i].dep_artifact_blake3);
        copy_slice_into(out, base + 32usize, &deps[i].dep_abi_id);
        i = i + 1usize;
    }
    Ok(total)
}

/// Decode a validated `NDEP` table into `out[0..dep_count]`, returning `dep_count`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(cnt) => cnt <= STORE_MAX_DEPS as usize && cnt <= final(out)@.len(),
                Err(k) => k == StoreDagErrorKind::DepTableInvalid,
            },
    )
)]
pub fn decode_ndep_table_into(
    b: &[u8],
    out: &mut [StoreDepRecord],
) -> Result<usize, StoreDagErrorKind> {
    let hdr = match parse_npkg_v3_dep_table_header(b) {
        Ok(h) => h,
        Err(_) => return Err(StoreDagErrorKind::DepTableInvalid),
    };
    let cnt = hdr.dep_count as usize;
    if cnt > STORE_MAX_DEPS as usize || cnt > out.len() {
        return Err(StoreDagErrorKind::DepTableInvalid);
    }
    let hlen = NPKG_DEP_TABLE_HEADER_BYTES as usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= cnt,
            cnt <= STORE_MAX_DEPS as usize,
            cnt <= out@.len(),
            out@.len() == old(out)@.len(),
            hlen == NPKG_DEP_TABLE_HEADER_BYTES as usize,
        decreases cnt - i,
    ))]
    while i < cnt {
        let off = hlen + i * STORE_DEP_RECORD_BYTES;
        let rec = match parse_store_dep_record(b, off) {
            Ok(r) => r,
            Err(_) => return Err(StoreDagErrorKind::DepTableInvalid),
        };
        out[i] = StoreDepRecord {
            dep_artifact_blake3: contract_id_to_bytes32(rec.dep_artifact_blake3),
            dep_abi_id: contract_id_to_bytes32(rec.dep_abi_id),
        };
        i = i + 1usize;
    }
    Ok(cnt)
}

/// Verify optional artifact, code, and ISA pins for a `StoreCasNode` in constant time.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) =>
                    (match exp_art { Some(e) => spec_bytes32_eq(*art, *e), None => true })
                        && (match exp_code { Some(e) => spec_bytes32_eq(*code, *e), None => true })
                        && (match exp_isa_wire { Some(e) => isa_wire == e, None => true }),
                Err(k) =>
                    k == StoreDagErrorKind::ArtifactPinMismatch
                        || k == StoreDagErrorKind::CodePinMismatch
                        || k == StoreDagErrorKind::IsaPinMismatch,
            },
    )
)]
pub fn verify_store_cas_node_pins_core(
    art: &[u8; 32],
    code: &[u8; 32],
    isa_wire: u32,
    exp_art: Option<&[u8; 32]>,
    exp_code: Option<&[u8; 32]>,
    exp_isa_wire: Option<u32>,
) -> Result<(), StoreDagErrorKind> {
    if let Some(e) = exp_art {
        if !ct_eq_32(art, e) {
            return Err(StoreDagErrorKind::ArtifactPinMismatch);
        }
    }
    if let Some(e) = exp_code {
        if !ct_eq_32(code, e) {
            return Err(StoreDagErrorKind::CodePinMismatch);
        }
    }
    if let Some(e) = exp_isa_wire {
        if isa_wire != e {
            return Err(StoreDagErrorKind::IsaPinMismatch);
        }
    }
    Ok(())
}

/// Compute maximum `stack_bound_bytes` across a slice of `StoreCasEntryRecord`s.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res as nat == spec_store_max_stack(entries@),
            forall|i: int| 0 <= i < entries@.len() ==> entries@[i].stack_bound_bytes <= res,
    )
)]
pub fn compute_store_max_stack_bound(entries: &[StoreCasEntryRecord]) -> u32 {
    let mut best: u32 = 0u32;
    let mut i: usize = 0usize;
    let n = entries.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == entries@.len(),
            best as nat == spec_store_max_stack(entries@.take(i as int)),
            forall|j: int| 0 <= j < i ==> entries@[j].stack_bound_bytes <= best,
        decreases n - i,
    ))]
    while i < n {
        let cur = entries[i].stack_bound_bytes;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(entries@.take((i + 1) as int).drop_last() =~= entries@.take(i as int));
        }
        if cur > best {
            best = cur;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entries@.take(n as int) =~= entries@);
    }
    best
}

/// Verify Store CAS node invariants (`dep_count <= 64`, `1 <= entries <= 4096`, valid ISA,
/// unique contract IDs, trampoline-aligned `code_len`) and mint [`VerifiedStoreCasDagWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    1u32 <= spec_store_witness_entry_count(w)
                        && spec_store_witness_entry_count(w) == entries@.len() as u32
                        && spec_store_witness_entry_count(w) <= STORE_MAX_ENTRIES
                        && spec_store_witness_dep_count(w) <= STORE_MAX_DEPS
                        && spec_store_witness_code_len(w)
                            >= (spec_store_witness_entry_count(w) as u64) * 8u64
                        && spec_store_witness_proof_admitted(w) == proof_admitted
                        && spec_store_witness_isa_wire_id(w) == isa_wire_id
                        && spec_is_valid_store_isa_wire(isa_wire_id)
                        && spec_store_witness_max_stack(w) as nat == spec_store_max_stack(entries@),
                Err(_) => true,
            },
    )
)]
pub fn verify_store_cas_node_dag_core(
    entries: &[StoreCasEntryRecord],
    dep_count: usize,
    raw_img_len: u64,
    isa_wire_id: u32,
    proof_admitted: bool,
) -> Result<VerifiedStoreCasDagWitness, StoreDagErrorKind> {
    if dep_count > STORE_MAX_DEPS as usize {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    if entries.len() == 0usize {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if entries.len() > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    if isa_wire_id < 1u32 || isa_wire_id > 6u32 {
        return Err(StoreDagErrorKind::NpkgV3StructuralInvalid);
    }
    if let Err(e) = validate_store_contract_ids_unique(entries) {
        return Err(StoreDagErrorKind::from_core(e));
    }
    let entry_count = entries.len() as u32;
    let min_tramp = (entry_count as u64) * (STORE_TRAMPOLINE_STRIDE as u64);
    let code_len = if raw_img_len >= min_tramp {
        raw_img_len
    } else {
        min_tramp
    };
    let max_stack = compute_store_max_stack_bound(entries);
    Ok(VerifiedStoreCasDagWitness {
        entry_count,
        dep_count: dep_count as u32,
        code_len,
        proof_admitted,
        isa_wire_id,
        max_stack_bound_bytes: max_stack,
    })
}

/// Verify monotone hot-swap subsumption (`new ⊑ old`), ISA parity, stack non-widening, and
/// proof-admission monotonicity, minting [`VerifiedStoreCasDagWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    new_isa_wire == old_isa_wire
                        && spec_is_valid_store_isa_wire(new_isa_wire)
                        && (new_proof_admitted || !old_proof_admitted)
                        && new_entries@.len() >= old_entries@.len()
                        && 1 <= new_entries@.len() <= STORE_MAX_ENTRIES as usize
                        && spec_store_witness_entry_count(w) == new_entries@.len() as u32
                        && spec_store_witness_max_stack(w) as nat
                            <= spec_store_max_stack(old_entries@),
                Err(_) => true,
            },
    )
)]
pub fn verify_store_cas_hotswap_core(
    new_entries: &[StoreCasEntryRecord],
    old_entries: &[StoreCasEntryRecord],
    new_isa_wire: u32,
    old_isa_wire: u32,
    new_code_len: u64,
    new_dep_count: u32,
    new_proof_admitted: bool,
    old_proof_admitted: bool,
) -> Result<VerifiedStoreCasDagWitness, StoreDagErrorKind> {
    if new_isa_wire != old_isa_wire {
        return Err(StoreDagErrorKind::HotswapIsaMismatch);
    }
    if new_isa_wire < 1u32 || new_isa_wire > 6u32 {
        return Err(StoreDagErrorKind::NpkgV3StructuralInvalid);
    }
    if new_dep_count > STORE_MAX_DEPS {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    if new_entries.len() == 0usize {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if new_entries.len() > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    if let Err(e) = check_store_hotswap_subsumption(new_entries, old_entries) {
        return Err(StoreDagErrorKind::from_core(e));
    }
    let old_max = compute_store_max_stack_bound(old_entries);
    let new_max = compute_store_max_stack_bound(new_entries);
    if verify_store_hotswap_subsumption_policy(
        true,
        0u64,
        1u64,
        old_max as u64,
        new_max as u64,
        0u8,
        0u8,
        new_proof_admitted || !old_proof_admitted,
    )
    .is_err()
    {
        return Err(StoreDagErrorKind::HotswapStackWidened);
    }
    let ec = new_entries.len() as u32;
    let min_tramp = (ec as u64) * (STORE_TRAMPOLINE_STRIDE as u64);
    let eff_code_len = if new_code_len >= min_tramp {
        new_code_len
    } else {
        min_tramp
    };
    Ok(VerifiedStoreCasDagWitness {
        entry_count: ec,
        dep_count: new_dep_count,
        code_len: eff_code_len,
        proof_admitted: new_proof_admitted,
        isa_wire_id: new_isa_wire,
        max_stack_bound_bytes: new_max,
    })
}

/// Check whether `entries` contains an entry whose 256-bit `contract_id` equals `target`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> exists|i: int|
                0 <= i < entries@.len()
                    && spec_bytes32_eq(spec_entry_view_contract_id(entries@[i]), *target),
    )
)]
pub fn store_entries_contain_contract(entries: &[StoreCasEntryView], target: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    let n = entries.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == entries@.len(),
            forall|j: int| 0 <= j < i
                ==> !spec_bytes32_eq(spec_entry_view_contract_id(entries@[j]), *target),
        decreases n - i,
    ))]
    while i < n {
        if ct_eq_32(&entries[i].contract_id, target) {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Verify subtype hot-swap (`old_c -> new_c`) across `old_entries` and `new_entries`,
/// enforcing ISA parity, non-shrinking entry count, exact contract mapping, zero capability
/// escalation, and non-widening stack bounds, minting [`VerifiedStoreCasDagWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    new_isa_wire == old_isa_wire
                        && spec_is_valid_store_isa_wire(new_isa_wire)
                        && new_entries@.len() >= old_entries@.len()
                        && 1 <= new_entries@.len() <= STORE_MAX_ENTRIES as usize
                        && (forall|k: int| 0 <= k < old_entries@.len() ==>
                            spec_subtype_contract_match(
                                spec_entry_view_contract_id(old_entries@[k]),
                                spec_entry_view_contract_id(new_entries@[k]),
                                *old_c,
                                *new_c,
                            )
                                && (spec_entry_view_core_record(new_entries@[k]).cap_mask
                                    & !spec_entry_view_core_record(old_entries@[k]).cap_mask) == 0u64
                                && spec_entry_view_core_record(new_entries@[k]).stack_bound_bytes
                                    <= spec_entry_view_core_record(old_entries@[k]).stack_bound_bytes)
                        && spec_store_witness_entry_count(w) == new_entries@.len() as u32,
                Err(_) => true,
            },
    )
)]
pub fn verify_store_cas_subtype_hotswap_core(
    new_entries: &[StoreCasEntryView],
    old_entries: &[StoreCasEntryView],
    new_isa_wire: u32,
    old_isa_wire: u32,
    old_c: &[u8; 32],
    new_c: &[u8; 32],
    new_code_len: u64,
    new_dep_count: u32,
    new_proof_admitted: bool,
) -> Result<VerifiedStoreCasDagWitness, StoreDagErrorKind> {
    if new_isa_wire != old_isa_wire {
        return Err(StoreDagErrorKind::HotswapIsaMismatch);
    }
    if new_isa_wire < 1u32 || new_isa_wire > 6u32 {
        return Err(StoreDagErrorKind::NpkgV3StructuralInvalid);
    }
    if new_dep_count > STORE_MAX_DEPS {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    if new_entries.len() == 0usize {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if new_entries.len() > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    if !store_entries_contain_contract(old_entries, old_c)
        || !store_entries_contain_contract(new_entries, new_c)
    {
        return Err(StoreDagErrorKind::HotswapContractMismatch);
    }
    if new_entries.len() < old_entries.len() {
        return Err(StoreDagErrorKind::HotswapEntryCountShrank);
    }
    let mut i: usize = 0usize;
    let m = old_entries.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= m,
            m == old_entries@.len(),
            m <= new_entries@.len(),
            forall|k: int| 0 <= k < i ==>
                spec_subtype_contract_match(
                    old_entries@[k].contract_id,
                    new_entries@[k].contract_id,
                    *old_c,
                    *new_c,
                )
                    && (new_entries@[k].core_record.cap_mask
                        & !old_entries@[k].core_record.cap_mask) == 0u64
                    && new_entries@[k].core_record.stack_bound_bytes
                        <= old_entries@[k].core_record.stack_bound_bytes,
        decreases m - i,
    ))]
    while i < m {
        let o = old_entries[i];
        let e = new_entries[i];
        let is_replaced = ct_eq_32(&o.contract_id, old_c);
        let ok_id = if is_replaced {
            ct_eq_32(&e.contract_id, new_c)
        } else {
            ct_eq_32(&e.contract_id, &o.contract_id)
        };
        if !ok_id {
            return Err(StoreDagErrorKind::HotswapContractMismatch);
        }
        if (e.core_record.cap_mask & !o.core_record.cap_mask) != 0u64 {
            return Err(StoreDagErrorKind::HotswapCapEscalation);
        }
        if e.core_record.stack_bound_bytes > o.core_record.stack_bound_bytes {
            return Err(StoreDagErrorKind::HotswapStackWidened);
        }
        i = i + 1usize;
    }
    let mut max_stack: u32 = 0u32;
    let mut j: usize = 0usize;
    let n = new_entries.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= n,
            n == new_entries@.len(),
        decreases n - j,
    ))]
    while j < n {
        let s = new_entries[j].core_record.stack_bound_bytes;
        if s > max_stack {
            max_stack = s;
        }
        j = j + 1usize;
    }
    let ec = n as u32;
    let min_tramp = (ec as u64) * (STORE_TRAMPOLINE_STRIDE as u64);
    let eff_code_len = if new_code_len >= min_tramp {
        new_code_len
    } else {
        min_tramp
    };
    Ok(VerifiedStoreCasDagWitness {
        entry_count: ec,
        dep_count: new_dep_count,
        code_len: eff_code_len,
        proof_admitted: new_proof_admitted,
        isa_wire_id: new_isa_wire,
        max_stack_bound_bytes: max_stack,
    })
}

/// Validate registration of a new 4 KiB W^X `StoreBaseRegion` disjoint from all existing slots.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(reg) =>
                    reg.base_addr == addr
                        && reg.code_len == code_len
                        && reg.entry_count == entry_count
                        && existing@.len() < STORE_MAX_BASE_SLOTS,
                Err(_) => true,
            },
    )
)]
pub fn verify_store_base_region_register_core(
    existing: &[StoreBaseRegion],
    addr: u64,
    code_len: u64,
    entry_count: u32,
) -> Result<StoreBaseRegion, StoreDagErrorKind> {
    if existing.len() >= STORE_MAX_BASE_SLOTS {
        return Err(StoreDagErrorKind::BaseTableExceedsMax);
    }
    let reg = StoreBaseRegion {
        base_addr: addr,
        code_len,
        entry_count,
    };
    let mut all = [StoreBaseRegion {
        base_addr: 0u64,
        code_len: 0u64,
        entry_count: 0u32,
    }; STORE_MAX_BASE_SLOTS];
    let n = existing.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n < STORE_MAX_BASE_SLOTS,
            n == existing@.len(),
        decreases n - i,
    ))]
    while i < n {
        all[i] = existing[i];
        i = i + 1usize;
    }
    all[n] = reg;
    if let Err(e) = validate_base_table_disjoint_wx(&all[0..(n + 1usize)]) {
        return Err(StoreDagErrorKind::from_core(e));
    }
    Ok(reg)
}

/// Validate hot-swap slot transition: checked generation increment (`old_gen + 1`),
/// disjointness against all other active slots, AND disjointness from `old_region`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((gen, reg)) =>
                    old_gen < u64::MAX
                        && gen == old_gen + 1u64
                        && reg.base_addr == new_addr
                        && reg.code_len == new_code_len
                        && reg.entry_count == new_entry_count
                        && swap_idx < existing@.len(),
                Err(_) => true,
            },
    )
)]
pub fn verify_store_base_region_swap_core(
    existing: &[StoreBaseRegion],
    swap_idx: usize,
    old_gen: u64,
    new_addr: u64,
    new_code_len: u64,
    new_entry_count: u32,
) -> Result<StoreSwapPlan, StoreDagErrorKind> {
    if swap_idx >= existing.len() {
        return Err(StoreDagErrorKind::InvalidBaseSlotIndex);
    }
    if existing.len() > STORE_MAX_BASE_SLOTS {
        return Err(StoreDagErrorKind::BaseTableExceedsMax);
    }
    if old_gen == u64::MAX {
        return Err(StoreDagErrorKind::LayoutOverflow);
    }
    let next_gen = old_gen + 1u64;
    let old_reg = existing[swap_idx];
    let new_reg = StoreBaseRegion {
        base_addr: new_addr,
        code_len: new_code_len,
        entry_count: new_entry_count,
    };
    let mut all = [StoreBaseRegion {
        base_addr: 0u64,
        code_len: 0u64,
        entry_count: 0u32,
    }; STORE_MAX_BASE_SLOTS];
    let n = existing.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n <= STORE_MAX_BASE_SLOTS,
            n == existing@.len(),
            swap_idx < n,
        decreases n - i,
    ))]
    while i < n {
        if i == swap_idx {
            all[i] = new_reg;
        } else {
            all[i] = existing[i];
        }
        i = i + 1usize;
    }
    if let Err(e) = validate_base_table_disjoint_wx(&all[0..n]) {
        return Err(StoreDagErrorKind::from_core(e));
    }
    let pair = [old_reg, new_reg];
    if let Err(e) = validate_base_table_disjoint_wx(&pair) {
        return Err(StoreDagErrorKind::from_core(e));
    }
    Ok((next_gen, new_reg))
}

/// Verify that swapping slot `swap_idx` from `old_art` to `new_art` does not evict any
/// dependency required by `deps` (fixed-stack zero-alloc bridge over `check_hotswap_dep_not_evicted`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> swap_idx < tbl@.len(),
    )
)]
pub fn check_hotswap_deps_survive_core(
    swap_idx: usize,
    old_art: &[u8; 32],
    new_art: &[u8; 32],
    deps: &[StoreDepRecord],
    tbl: &[[u8; 32]],
) -> Result<(), StoreDepCoreError> {
    if deps.len() > STORE_MAX_DEPS as usize || tbl.len() > STORE_MAX_BASE_SLOTS {
        return Err(StoreDepCoreError::InvalidHotswapSlot);
    }
    let zero = ContractId256 {
        w0: 0u64,
        w1: 0u64,
        w2: 0u64,
        w3: 0u64,
    };
    let mut dep_cids = [zero; 64];
    let mut i: usize = 0usize;
    let dn = deps.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= dn <= 64,
            dn == deps@.len(),
        decreases dn - i,
    ))]
    while i < dn {
        dep_cids[i] = contract_id_from_bytes32(&deps[i].dep_artifact_blake3);
        i = i + 1usize;
    }
    let mut tbl_cids = [zero; 64];
    let mut j: usize = 0usize;
    let tn = tbl.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= tn <= 64,
            tn == tbl@.len(),
        decreases tn - j,
    ))]
    while j < tn {
        tbl_cids[j] = contract_id_from_bytes32(&tbl[j]);
        j = j + 1usize;
    }
    check_hotswap_dep_not_evicted(
        swap_idx,
        contract_id_from_bytes32(old_art),
        contract_id_from_bytes32(new_art),
        &dep_cids[0..dn],
        &tbl_cids[0..tn],
    )
}

// ============================================================================
// Section 4: Part B — SP 800-208 LMS/HSS Envelope, Dev-Key Firewall & Hex Core
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsTreeHeight {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_height_val(self))
    )]
    pub const fn height(self) -> usize {
        match self {
            Self::H5 => LMS_TREE_HEIGHT,
            Self::H10 => LMS_H10_TREE_HEIGHT,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_max_leaves_val(self))
    )]
    pub const fn max_leaves(self) -> u32 {
        match self {
            Self::H5 => LMS_MAX_LEAVES,
            Self::H10 => LMS_H10_MAX_LEAVES,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_typecode_val(self))
    )]
    pub const fn lms_typecode(self) -> u32 {
        match self {
            Self::H5 => LMS_SHAKE_M32_H5,
            Self::H10 => LMS_SHAKE_M32_H10,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_lms_sig_bytes_val(self))
    )]
    pub const fn signature_bytes(self) -> usize {
        match self {
            Self::H5 => LMS_SIGNATURE_BYTES,
            Self::H10 => LMS_H10_SIGNATURE_BYTES,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_hss_sig_bytes_val(self))
    )]
    pub const fn hss_l2_signature_bytes(self) -> usize {
        match self {
            Self::H5 => HSS_L2_H5_SIGNATURE_BYTES,
            Self::H10 => HSS_L2_H10_SIGNATURE_BYTES,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures true)
    )]
    pub const fn algorithm_label(self) -> &'static str {
        match self {
            Self::H5 => LMS_ALGORITHM_LABEL_CORE,
            Self::H10 => LMS_H10_ALGORITHM_LABEL,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures true)
    )]
    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        match self {
            Self::H5 => HSS_L2_H5_ALGORITHM_LABEL,
            Self::H10 => HSS_L2_H10_ALGORITHM_LABEL,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures true)
    )]
    pub const fn hss_approval_signature_kind(self) -> &'static str {
        match self {
            Self::H5 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5,
            Self::H10 => HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_lms_typecode(t: u32) -> Option<Self> {
        match t {
            LMS_SHAKE_M32_H5 => Some(Self::H5),
            LMS_SHAKE_M32_H10 => Some(Self::H10),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_core(h: CoreLmsTreeHeight) -> Self {
        match h {
            CoreLmsTreeHeight::H5 => Self::H5,
            CoreLmsTreeHeight::H10 => Self::H10,
        }
    }
}

/// Map a [`PqcLmsCoreError`] to its canonical static error-code string.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == spec_map_pqc_lms_error_code(e))
)]
pub const fn map_pqc_lms_core_error_code(e: PqcLmsCoreError) -> &'static str {
    match e {
        PqcLmsCoreError::BadPubkeyLen => E_LMS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadPubkeyType => E_LMS_BAD_PUBKEY_TYPE,
        PqcLmsCoreError::BadSigLen => E_LMS_BAD_SIG_LEN,
        PqcLmsCoreError::BadSigType => E_LMS_BAD_SIG_TYPE,
        PqcLmsCoreError::OobLeaf => E_LMS_OOB_LEAF,
        PqcLmsCoreError::MsgTooLong => E_LMS_MSG_TOO_LONG,
        PqcLmsCoreError::RootMismatch => E_LMS_ROOT_MISMATCH,
        PqcLmsCoreError::BadHssLevels => E_HSS_BAD_LEVELS,
        PqcLmsCoreError::BadHssNsp => E_HSS_BAD_NSP,
        PqcLmsCoreError::BadHssPubkeyLen => E_HSS_BAD_PUBKEY_LEN,
        PqcLmsCoreError::BadHssSigLen => E_HSS_BAD_SIG_LEN,
        PqcLmsCoreError::HssHeightMismatch => E_HSS_HEIGHT_MISMATCH,
    }
}

/// Encode a 4-bit nibble (`0..=15`) into a lowercase ASCII hex byte.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            n < 16u8,
        ensures
            res == spec_hex_lower_nibble(n),
            spec_is_lower_hex_byte(res),
    )
)]
pub const fn encode_hex_nibble(n: u8) -> u8 {
    if n < 10u8 {
        0x30u8 + n
    } else {
        0x61u8 + (n - 10u8)
    }
}

/// Encode `src` into lowercase ASCII hex bytes inside `out[0..2 * src.len()]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            src@.len() * 2 <= old(out)@.len(),
            src@.len() * 2 <= usize::MAX,
        ensures
            final(out)@.len() == old(out)@.len(),
            res == src@.len() * 2,
            forall|k: int| 0 <= k < src@.len() * 2 ==> spec_is_lower_hex_byte(final(out)@[k]),
    )
)]
pub fn encode_hex_into(src: &[u8], out: &mut [u8]) -> usize {
    let n = src.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == src@.len(),
            n * 2 <= out@.len(),
            n * 2 <= usize::MAX,
            out@.len() == old(out)@.len(),
            forall|k: int| 0 <= k < i * 2 ==> spec_is_lower_hex_byte(out@[k]),
        decreases n - i,
    ))]
    while i < n {
        let b = src[i];
        let hi = b / 16u8;
        let lo = b % 16u8;
        out[2usize * i] = encode_hex_nibble(hi);
        out[2usize * i + 1usize] = encode_hex_nibble(lo);
        i = i + 1usize;
    }
    n * 2usize
}

/// Encode a 16-byte array (`tree_i`) into 32 lowercase ASCII hex bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            forall|i: int| 0 <= i < 32 ==> spec_is_lower_hex_byte(res@[i]),
    )
)]
pub fn encode_hex_16(src: &[u8; 16]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let _n = encode_hex_into(src, &mut out);
    out
}

/// Encode a 32-byte digest into 64 lowercase ASCII hex bytes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            forall|i: int| 0 <= i < 64 ==> spec_is_lower_hex_byte(res@[i]),
    )
)]
pub fn encode_hex_32(src: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let _n = encode_hex_into(src, &mut out);
    out
}

/// Decode even-length ASCII hex bytes into `out[0..hex.len() / 2]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            old(out)@.len() >= hex@.len() / 2,
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(n) => hex@.len() % 2 == 0 && n == hex@.len() / 2,
                Err(code) => code == E_LMS_BAD_HEX,
            },
    )
)]
pub fn decode_hex_into(hex: &[u8], out: &mut [u8]) -> Result<usize, &'static str> {
    if hex.len() % 2usize != 0usize {
        return Err(E_LMS_BAD_HEX);
    }
    let pairs = hex.len() / 2usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= pairs,
            hex@.len() == pairs * 2,
            pairs * 2 <= usize::MAX,
            pairs <= out@.len(),
            out@.len() == old(out)@.len(),
        decreases pairs - i,
    ))]
    while i < pairs {
        let hi = match decode_hex_nibble(hex[2usize * i]) {
            Ok(v) => v,
            Err(_) => return Err(E_LMS_BAD_HEX),
        };
        let lo = match decode_hex_nibble(hex[2usize * i + 1usize]) {
            Ok(v) => v,
            Err(_) => return Err(E_LMS_BAD_HEX),
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1usize;
    }
    Ok(pairs)
}

/// Serialize a 56-byte SP 800-208 LMS public key wire encoding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == LMS_PUBKEY_BYTES,
    )
)]
pub fn encode_lms_pubkey_wire_core(
    height: LmsTreeHeight,
    lmots_type: u32,
    tree_i: &[u8; 16],
    root: &[u8; 32],
) -> [u8; LMS_PUBKEY_BYTES] {
    let mut out = [0u8; LMS_PUBKEY_BYTES];
    write_u32_be_into(&mut out, 0usize, height.lms_typecode());
    write_u32_be_into(&mut out, 4usize, lmots_type);
    copy_slice_into(&mut out, 8usize, tree_i);
    copy_slice_into(&mut out, 24usize, root);
    out
}

/// Serialize a 60-byte RFC 8554 2-level HSS public key wire encoding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == HSS_PUBKEY_BYTES,
    )
)]
pub fn encode_hss_pubkey_wire_core(
    levels: u32,
    top_pk_wire: &[u8; LMS_PUBKEY_BYTES],
) -> [u8; HSS_PUBKEY_BYTES] {
    let mut out = [0u8; HSS_PUBKEY_BYTES];
    write_u32_be_into(&mut out, 0usize, levels);
    copy_slice_into(&mut out, 4usize, top_pk_wire);
    out
}

/// Parse & validate an LMS signature prefix (`q`, `lmots_type`, `c`, `y[34]`, `height`) from wire.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(p) =>
                    b@.len() == spec_lms_sig_bytes_val(p.height)
                        && p.q < spec_lms_max_leaves_val(p.height)
                        && p.lmots_type == LMOTS_SHAKE_N32_W8,
                Err(_) => true,
            },
    )
)]
pub fn decode_lms_sig_prefix_core(b: &[u8]) -> Result<LmsSigPrefixCore, PqcLmsCoreError> {
    let hdr = match validate_lms_signature_wire(b) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let h = match hdr.height {
        CoreLmsTreeHeight::H5 => LmsTreeHeight::H5,
        CoreLmsTreeHeight::H10 => LmsTreeHeight::H10,
    };
    let c = copy_bytes32_at(b, 8usize);
    let mut y = [[0u8; 32]; LMOTS_P];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= LMOTS_P,
            b@.len() == spec_lms_sig_bytes_val(h),
        decreases LMOTS_P - i,
    ))]
    while i < LMOTS_P {
        y[i] = copy_bytes32_at(b, 40usize + i * 32usize);
        i = i + 1usize;
    }
    Ok(LmsSigPrefixCore {
        q: hdr.q,
        lmots_type: hdr.lmots_type,
        c,
        y,
        height: h,
    })
}

/// Encode a complete LMS signature (`prefix + path`) into `out`, returning exact byte length.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            path@.len() == spec_lms_height_val(height),
            old(out)@.len() >= spec_lms_sig_bytes_val(height),
        ensures
            final(out)@.len() == old(out)@.len(),
            res == spec_lms_sig_bytes_val(height),
    )
)]
pub fn encode_lms_sig_into(
    q: u32,
    lmots_type: u32,
    c: &[u8; 32],
    y: &[[u8; 32]; LMOTS_P],
    height: LmsTreeHeight,
    path: &[[u8; 32]],
    out: &mut [u8],
) -> usize {
    write_u32_be_into(out, 0usize, q);
    write_u32_be_into(out, 4usize, lmots_type);
    copy_slice_into(out, 8usize, c);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= LMOTS_P,
            out@.len() == old(out)@.len(),
            out@.len() >= spec_lms_sig_bytes_val(height),
        decreases LMOTS_P - i,
    ))]
    while i < LMOTS_P {
        copy_slice_into(out, 40usize + i * 32usize, &y[i]);
        i = i + 1usize;
    }
    write_u32_be_into(out, 40usize + LMOTS_P * 32usize, height.lms_typecode());
    let h = height.height();
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= h,
            h == path@.len(),
            h == spec_lms_height_val(height),
            out@.len() == old(out)@.len(),
            out@.len() >= spec_lms_sig_bytes_val(height),
        decreases h - j,
    ))]
    while j < h {
        copy_slice_into(out, LMS_SIG_PREFIX_BYTES + j * 32usize, &path[j]);
        j = j + 1usize;
    }
    height.signature_bytes()
}

/// Verify uniform tree height across 2-level HSS signature components.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(h) => h == h0 && h == hc && h == h1,
                Err(e) => (hc != h0 || h1 != h0) && e == PqcLmsCoreError::HssHeightMismatch,
            },
    )
)]
pub const fn verify_hss_parts_heights_core(
    h0: LmsTreeHeight,
    hc: LmsTreeHeight,
    h1: LmsTreeHeight,
) -> Result<LmsTreeHeight, PqcLmsCoreError> {
    if !match (h0, hc) {
        (LmsTreeHeight::H5, LmsTreeHeight::H5) | (LmsTreeHeight::H10, LmsTreeHeight::H10) => true,
        _ => false,
    } {
        return Err(PqcLmsCoreError::HssHeightMismatch);
    }
    if !match (h0, h1) {
        (LmsTreeHeight::H5, LmsTreeHeight::H5) | (LmsTreeHeight::H10, LmsTreeHeight::H10) => true,
        _ => false,
    } {
        return Err(PqcLmsCoreError::HssHeightMismatch);
    }
    Ok(h0)
}

/// Constant-time check whether an LMS public key wire byte slice matches the pinned dev-CI key.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures true)
)]
pub fn is_dev_ci_lms_pubkey_core(pk: &[u8]) -> bool {
    let digest = blake3_hash_256(pk);
    is_dev_ci_digest_ct(&digest)
}

/// Constant-time check whether a 2-level HSS public key wire slice uses the pinned dev-CI top key.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> pk@.len() == HSS_PUBKEY_BYTES,
    )
)]
pub fn is_dev_ci_hss_pubkey_core(pk: &[u8]) -> bool {
    if parse_hss_l2_pubkey_wire(pk).is_err() {
        return false;
    }
    if pk.len() != HSS_PUBKEY_BYTES {
        return false;
    }
    is_dev_ci_lms_pubkey_core(&pk[4usize..HSS_PUBKEY_BYTES])
}

/// Verify an SP 800-208 1-level LMS signature envelope, compute all canonical BLAKE3 digests
/// and dev-CI key status, and mint [`VerifiedLmsEnvelopeWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_lms_witness_levels(w) == 1u32
                        && spec_lms_witness_lmots_type(w) == LMOTS_SHAKE_N32_W8
                        && spec_lms_witness_level0_q(w)
                            < spec_lms_max_leaves_val(spec_lms_witness_height(w))
                        && sig_wire@.len()
                            == spec_lms_sig_bytes_val(spec_lms_witness_height(w)),
                Err(_) => true,
            },
    )
)]
pub fn verify_lms_envelope_core(
    pk_wire: &[u8; LMS_PUBKEY_BYTES],
    sig_wire: &[u8],
    msg: &[u8],
) -> Result<VerifiedLmsEnvelopeWitness, PqcLmsCoreError> {
    let hdr = match verify_lms_signature_wire(pk_wire, sig_wire, msg) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let height = match hdr.height {
        CoreLmsTreeHeight::H5 => LmsTreeHeight::H5,
        CoreLmsTreeHeight::H10 => LmsTreeHeight::H10,
    };
    let pk_b3 = blake3_hash_256(pk_wire);
    let msg_b3 = blake3_hash_256(msg);
    let sig_b3 = blake3_hash_256(sig_wire);
    let is_dev = is_dev_ci_digest_ct(&pk_b3);
    Ok(VerifiedLmsEnvelopeWitness {
        levels: 1u32,
        height,
        lmots_type: hdr.lmots_type,
        level0_q: hdr.q,
        level1_q: 0u32,
        is_dev_ci_key: is_dev,
        pubkey_blake3: pk_b3,
        child_pubkey_blake3: [0u8; 32],
        message_blake3: msg_b3,
        signature_blake3: sig_b3,
        sig0_blake3: sig_b3,
        sig1_blake3: [0u8; 32],
    })
}

/// Verify an RFC 8554 / SP 800-208 2-level HSS signature envelope, compute all root/child/
/// level-0/level-1 BLAKE3 digests and dev-CI top-key status, and mint [`VerifiedLmsEnvelopeWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_lms_witness_levels(w) == HSS_L2_LEVELS
                        && spec_lms_witness_lmots_type(w) == LMOTS_SHAKE_N32_W8
                        && spec_lms_witness_level0_q(w)
                            < spec_lms_max_leaves_val(spec_lms_witness_height(w))
                        && spec_lms_witness_level1_q(w)
                            < spec_lms_max_leaves_val(spec_lms_witness_height(w))
                        && sig_wire@.len()
                            == spec_hss_sig_bytes_val(spec_lms_witness_height(w)),
                Err(_) => true,
            },
    )
)]
pub fn verify_hss_l2_envelope_core(
    rpk_wire: &[u8; HSS_PUBKEY_BYTES],
    sig_wire: &[u8],
    msg: &[u8],
) -> Result<VerifiedLmsEnvelopeWitness, PqcLmsCoreError> {
    let verified = match verify_hss_l2_signature_wire(rpk_wire, sig_wire, msg) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let height = match verified.height {
        CoreLmsTreeHeight::H5 => LmsTreeHeight::H5,
        CoreLmsTreeHeight::H10 => LmsTreeHeight::H10,
    };
    let sig_len = height.signature_bytes();
    let e = 4usize + sig_len;
    let p = e + LMS_PUBKEY_BYTES;
    if sig_wire.len() != p + sig_len {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    let root_pk_b3 = blake3_hash_256(rpk_wire);
    let top_lms_b3 = blake3_hash_256(&rpk_wire[4usize..HSS_PUBKEY_BYTES]);
    let child_pk_b3 = blake3_hash_256(&sig_wire[e..p]);
    let msg_b3 = blake3_hash_256(msg);
    let sig_b3 = blake3_hash_256(sig_wire);
    let sig0_b3 = blake3_hash_256(&sig_wire[4usize..e]);
    let sig1_b3 = blake3_hash_256(&sig_wire[p..sig_wire.len()]);
    let is_dev = is_dev_ci_digest_ct(&top_lms_b3);
    Ok(VerifiedLmsEnvelopeWitness {
        levels: HSS_L2_LEVELS,
        height,
        lmots_type: LMOTS_SHAKE_N32_W8,
        level0_q: verified.level0_q,
        level1_q: verified.level1_q,
        is_dev_ci_key: is_dev,
        pubkey_blake3: root_pk_b3,
        child_pubkey_blake3: child_pk_b3,
        message_blake3: msg_b3,
        signature_blake3: sig_b3,
        sig0_blake3: sig0_b3,
        sig1_blake3: sig1_b3,
    })
}

/// Encode the canonical 117-byte receipt signing message (`noble-lms-receipt/v1\0 || r || a || c`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == LMS_RECEIPT_MSG_BYTES,
            res@[20] == 0u8,
    )
)]
pub fn encode_receipt_signing_message_core(
    r: &[u8; 32],
    a: &[u8; 32],
    c: &[u8; 32],
) -> [u8; LMS_RECEIPT_MSG_BYTES] {
    let mut out = [0u8; LMS_RECEIPT_MSG_BYTES];
    copy_slice_into(&mut out, 0usize, &LMS_RECEIPT_DOMAIN_BYTES);
    out[20usize] = 0u8;
    copy_slice_into(&mut out, 21usize, r);
    copy_slice_into(&mut out, 53usize, a);
    copy_slice_into(&mut out, 85usize, c);
    out
}

/// Encode the canonical 155-byte spec-manifest signing message.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == LMS_SPEC_MANIFEST_MSG_BYTES,
            res@[26] == 0u8,
    )
)]
pub fn encode_spec_manifest_signing_message_core(
    m: &[u8; 32],
    s: &[u8; 32],
    c: &[u8; 32],
    a: &[u8; 32],
) -> [u8; LMS_SPEC_MANIFEST_MSG_BYTES] {
    let mut out = [0u8; LMS_SPEC_MANIFEST_MSG_BYTES];
    copy_slice_into(&mut out, 0usize, &LMS_SPEC_MANIFEST_DOMAIN_BYTES);
    out[26usize] = 0u8;
    copy_slice_into(&mut out, 27usize, m);
    copy_slice_into(&mut out, 59usize, s);
    copy_slice_into(&mut out, 91usize, c);
    copy_slice_into(&mut out, 123usize, a);
    out
}

/// Compute exact checked byte length for a canonical dossier approval signing message.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) => by_len <= u32::MAX as usize
                    && at_len <= u32::MAX as usize
                    && n as int == spec_approval_msg_len(by_len as int, at_len as int),
                Err(code) => code == E_LMS_MSG_TOO_LONG,
            },
    )
)]
pub fn approval_signing_message_len_core(
    by_len: usize,
    at_len: usize,
) -> Result<usize, &'static str> {
    if by_len > (u32::MAX as usize) || at_len > (u32::MAX as usize) {
        return Err(E_LMS_MSG_TOO_LONG);
    }
    let prefix = LMS_APPROVAL_PREFIX_BYTES + 8usize;
    let sum1 = match prefix.checked_add(by_len) {
        Some(v) => v,
        None => return Err(E_LMS_MSG_TOO_LONG),
    };
    match sum1.checked_add(at_len) {
        Some(v) => Ok(v),
        None => Err(E_LMS_MSG_TOO_LONG),
    }
}

/// Encode a canonical dossier approval signing message into `out`, returning exact written length.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(n) => n as int == spec_approval_msg_len(by@.len() as int, at@.len() as int)
                    && n <= final(out)@.len(),
                Err(code) => code == E_LMS_MSG_TOO_LONG,
            },
    )
)]
pub fn encode_approval_signing_message_into(
    d: &[u8; 32],
    s: &[u8; 32],
    c: &[u8; 32],
    a: &[u8; 32],
    by: &[u8],
    at: &[u8],
    out: &mut [u8],
) -> Result<usize, &'static str> {
    let total = match approval_signing_message_len_core(by.len(), at.len()) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if out.len() < total {
        return Err(E_LMS_MSG_TOO_LONG);
    }
    copy_slice_into(out, 0usize, &LMS_APPROVAL_DOMAIN_BYTES);
    out[21usize] = 0u8;
    copy_slice_into(out, 22usize, d);
    copy_slice_into(out, 54usize, s);
    copy_slice_into(out, 86usize, c);
    copy_slice_into(out, 118usize, a);
    let p0 = LMS_APPROVAL_PREFIX_BYTES;
    write_u32_be_into(out, p0, by.len() as u32);
    copy_slice_into(out, p0 + 4usize, by);
    let p1 = p0 + 4usize + by.len();
    write_u32_be_into(out, p1, at.len() as u32);
    copy_slice_into(out, p1 + 4usize, at);
    Ok(total)
}

// ============================================================================
// Section 5: Part C — NLD1 Binary Delta Decode, Allowlist & Witness Core
// ============================================================================

/// Compute `BLAKE3(NLD1_PAYLOAD_DIGEST_DOMAIN || 0x00 || hdr64 || pay)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res@.len() == 32)
)]
pub fn compute_nld1_payload_blake3_core(hdr64: &[u8], pay: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&NLD1_PAYLOAD_DOMAIN_BYTES);
    h.update_byte(0u8);
    h.update(hdr64);
    h.update(pay);
    h.finalize()
}

/// Extract envelope bounds, compute payload BLAKE3 inside Verus, and verify 5-table bounds
/// in a single fail-closed step.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(tw) => spec_tbl_witness_total_len(tw) == b@.len() && b@.len() <= max_b,
                Err(_) => true,
            },
    )
)]
pub fn verify_binary_delta_envelope_and_payload_core(
    b: &[u8],
    max_b: usize,
) -> Result<VerifiedNld1TableBoundsWitness, BinaryDeltaTableCoreError> {
    let (poff, tlen) = match extract_nld1_envelope_bounds(b, max_b) {
        Ok(bounds) => bounds,
        Err(e) => return Err(e),
    };
    if NLD1_HEADER_PREFIX_BYTES > b.len() || poff > tlen || tlen > b.len() {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    let calc = compute_nld1_payload_blake3_core(&b[0..NLD1_HEADER_PREFIX_BYTES], &b[poff..tlen]);
    verify_nld1_table_bounds_and_envelope(b, max_b, &calc)
}

/// Finalize a complete `NLD1` binary delta decode after verifying exact 5-section exhaustion,
/// wire-length parity, and unique declaration display names, minting
/// [`VerifiedBinaryDeltaDecodeWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_delta_witness_wire_len(w) == wire_len
                        && spec_delta_witness_wire_len(w) == section_ends@[4]
                        && spec_delta_witness_all_unique(w)
                        && spec_delta_witness_decl_count(w) == spec_tbl_witness_delta_decls(*tw),
                Err(_) => true,
            },
    )
)]
pub fn finalize_binary_delta_decode_witness(
    tw: &VerifiedNld1TableBoundsWitness,
    wire_len: usize,
    section_ends: &[usize; 5],
    all_decl_names_unique: bool,
) -> Result<VerifiedBinaryDeltaDecodeWitness, BinaryDeltaTableCoreError> {
    if let Err(e) = verify_nld1_table_section_exhaustion(tw, section_ends) {
        return Err(e);
    }
    if wire_len != section_ends[4] || wire_len != tw.total_len() {
        return Err(BinaryDeltaTableCoreError::TrailingBytes);
    }
    if !all_decl_names_unique {
        return Err(BinaryDeltaTableCoreError::DuplicateDecl);
    }
    Ok(VerifiedBinaryDeltaDecodeWitness {
        wire_bytes_len: wire_len,
        header: tw.to_header(),
        string_count: tw.string_table_len(),
        name_count: tw.name_table_len(),
        level_count: tw.level_table_len(),
        expr_count: tw.expr_table_len(),
        decl_count: tw.delta_decl_count(),
        section_ends: *section_ends,
        all_decl_names_unique: true,
    })
}

/// Decode `count` bounded `u32` wire indices into `out[0..count]`, returning the next cursor.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            count <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(nx) => nx <= b@.len() && nx >= pos,
                Err(_) => true,
            },
    )
)]
pub fn decode_nld1_idx_slice_core(
    b: &[u8],
    pos: usize,
    count: usize,
    lo: u32,
    hi: u32,
    ex: bool,
    out: &mut [u32],
) -> Result<usize, BinaryDeltaTableCoreError> {
    let mut p = pos;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= count <= out@.len(),
            out@.len() == old(out)@.len(),
            p >= pos,
            i > 0 ==> p <= b@.len(),
        decreases count - i,
    ))]
    while i < count {
        let (v, nx) = match decode_nld1_idx(b, p, lo, hi, ex) {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };
        if nx < p || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        out[i] = v;
        p = nx;
        i = i + 1usize;
    }
    if p > b.len() {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    Ok(p)
}

/// Decode the fixed-structure tail of any non-list `NLD1` declaration kind
/// (`Axiom`, `Def`, `Thm`, `Opaque`, `Quot`, `Ctor`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, nx)) => nx <= b@.len() && nx >= pos,
                Err(_) => true,
            },
    )
)]
pub fn decode_nld1_simple_decl_tail_core(
    b: &[u8],
    pos: usize,
    kind_tag: u8,
    nl: u32,
    el: u32,
) -> Result<SimpleDeclTailResult, BinaryDeltaTableCoreError> {
    if pos > b.len() {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    if kind_tag == DECL_TAG_AXIOM {
        return Ok((DecodedSimpleDeclTail::Axiom, pos));
    }
    if kind_tag == DECL_TAG_THM {
        let (v, nx) = match decode_nld1_idx(b, pos, 0u32, el, true) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if nx < pos || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        return Ok((DecodedSimpleDeclTail::Thm(v), nx));
    }
    if kind_tag == DECL_TAG_OPAQUE {
        let (v, nx) = match decode_nld1_idx(b, pos, 0u32, el, true) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if nx < pos || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        return Ok((DecodedSimpleDeclTail::Opaque(v), nx));
    }
    if kind_tag == DECL_TAG_DEF {
        let (value_expr, hint_tag, height, nx) = match decode_nld1_def_tail(b, pos, el) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if nx < pos || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        let hints = if hint_tag == HINT_TAG_OPAQUE {
            ReducibilityHint::Opaque
        } else if hint_tag == HINT_TAG_ABBREV {
            ReducibilityHint::Abbrev
        } else {
            ReducibilityHint::Regular(height)
        };
        return Ok((DecodedSimpleDeclTail::Def(value_expr, hints), nx));
    }
    if kind_tag == DECL_TAG_QUOT {
        let (quot_tag, nx) = match decode_nld1_quot_tail(b, pos) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if nx < pos || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        let quot_kind = if quot_tag == QUOT_TAG_TYPE {
            QuotKind::Type
        } else if quot_tag == QUOT_TAG_CTOR {
            QuotKind::Ctor
        } else if quot_tag == QUOT_TAG_LIFT {
            QuotKind::Lift
        } else {
            QuotKind::Ind
        };
        return Ok((DecodedSimpleDeclTail::Quot(quot_kind), nx));
    }
    if kind_tag == DECL_TAG_CTOR {
        let (induct, cidx, num_params, num_fields, nx) = match decode_nld1_ctor_tail(b, pos, nl) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        if nx < pos || nx > b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        return Ok((
            DecodedSimpleDeclTail::Ctor(induct, cidx, num_params, num_fields),
            nx,
        ));
    }
    Err(BinaryDeltaTableCoreError::InvalidTag)
}

/// Walk parent links of an `NLD1` name table entry up to `MAX_DELTA_RECURSION_DEPTH + 1` steps,
/// writing visited 0-based indices into `out[0..count]` and returning `count`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            old(out)@.len() >= MAX_DELTA_RECURSION_DEPTH + 1,
        ensures
            final(out)@.len() == old(out)@.len(),
            res <= MAX_DELTA_RECURSION_DEPTH + 1,
            forall|k: int| 0 <= k < res ==> (final(out)@[k] as int) < names@.len(),
    )
)]
pub fn decode_nld1_name_chain_core(
    names: &[DeltaNameEntry],
    start_idx: u32,
    out: &mut [u32],
) -> usize {
    let mut cur = start_idx;
    let mut cnt: usize = 0usize;
    let limit = MAX_DELTA_RECURSION_DEPTH + 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= cnt <= limit,
            limit == MAX_DELTA_RECURSION_DEPTH + 1,
            limit <= out@.len(),
            out@.len() == old(out)@.len(),
            forall|k: int| 0 <= k < cnt ==> (out@[k] as int) < names@.len(),
        decreases limit - cnt,
    ))]
    while cnt < limit {
        if cur == 0u32 {
            break;
        }
        let j = (cur - 1u32) as usize;
        if j >= names.len() {
            break;
        }
        out[cnt] = cur - 1u32;
        cnt = cnt + 1usize;
        cur = match names[j] {
            DeltaNameEntry::Str { parent, str_idx: _ } => parent,
            DeltaNameEntry::Num { parent, val: _ } => parent,
        };
    }
    cnt
}

/// Verify a `BaseProfileAllowlist` AND compute its canonical BLAKE3 table digest inside Verus.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, dig)) => spec_allowlist_witness_count(w) == entries@.len() && dig@.len() == 32,
                Err(_) => true,
            },
    )
)]
pub fn verify_and_hash_base_profile_allowlist_core(
    name_buf: &[u8],
    entries: &[BaseProfileAllowlistEntryDesc],
) -> Result<AllowlistVerifiedDigest, BinaryDeltaTableCoreError> {
    let w = match verify_base_profile_allowlist(name_buf, entries) {
        Ok(wit) => wit,
        Err(e) => return Err(e),
    };
    let mut h = Blake3CoreHasher::new();
    h.update(&NLD1_ALLOWLIST_DOMAIN_BYTES);
    h.update_byte(0u8);
    h.update_u64_le(entries.len() as u64);
    let mut i: usize = 0usize;
    let n = entries.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == entries@.len(),
        decreases n - i,
    ))]
    while i < n {
        let e = entries[i];
        let end = match e.id_off.checked_add(e.id_len) {
            Some(v) => v,
            None => return Err(BinaryDeltaTableCoreError::InvalidProfileId),
        };
        if end > name_buf.len() {
            return Err(BinaryDeltaTableCoreError::InvalidProfileId);
        }
        h.update_len_prefixed(&name_buf[e.id_off..end]);
        let mut ver_buf = [0u8; 6];
        ver_buf[0] = (e.min_major & 0xffu16) as u8;
        ver_buf[1] = ((e.min_major >> 8u16) & 0xffu16) as u8;
        ver_buf[2] = (e.min_minor & 0xffu16) as u8;
        ver_buf[3] = ((e.min_minor >> 8u16) & 0xffu16) as u8;
        ver_buf[4] = (e.min_patch & 0xffu16) as u8;
        ver_buf[5] = ((e.min_patch >> 8u16) & 0xffu16) as u8;
        h.update(&ver_buf);
        h.update(&e.base_closure_blake3);
        let mut cnt_buf = [0u8; 4];
        write_u32_le_into(&mut cnt_buf, 0usize, e.base_decl_count);
        h.update(&cnt_buf);
        i = i + 1usize;
    }
    Ok((w, h.finalize()))
}

// ============================================================================
// Section 6: Part D — `.npkg` v3 Replay, Structural Binding & Admission Core
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgExecArch {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures true)
    )]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of_id(id: Option<u8>) -> Option<Self> {
        match id {
            Some(1u8) => Some(Self::X86_64),
            Some(2u8) => Some(Self::Aarch64),
            Some(3u8) => Some(Self::Riscv64),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn native() -> Option<Self> {
        Self::of_id(npkg_v3_host_arch_id())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of_profile(p: NpkgCoreIsaProfile) -> Option<Self> {
        Self::of_id(npkg_v3_arch_id_of_isa_wire(p.wire_id()))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_arch_id(self))
    )]
    pub const fn id(self) -> u8 {
        match self {
            Self::X86_64 => NPKG_V3_ARCH_X86_64,
            Self::Aarch64 => NPKG_V3_ARCH_AARCH64,
            Self::Riscv64 => NPKG_V3_ARCH_RISCV64,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures true)
    )]
    pub const fn trap_fill_byte(self) -> u8 {
        npkg_v3_arch_machine_and_trap(self.id()).1
    }
}

/// Write a 32-byte digest followed by a single `0x00` separator byte at `out[off..off + 33]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            off + 33 <= old(out)@.len(),
            off + 33 <= usize::MAX,
        ensures
            final(out)@.len() == old(out)@.len(),
            final(out)@[off + 32] == 0u8,
            forall|i: int| 0 <= i < 32 ==> final(out)@[off + i] == dig@[i],
            forall|i: int| 0 <= i < final(out)@.len() && (i < off || i >= off + 33)
                ==> final(out)@[i] == old(out)@[i],
    )
)]
pub fn write_digest_nul_into(out: &mut [u8], off: usize, dig: &[u8; 32]) {
    copy_slice_into(out, off, dig);
    out[off + 32usize] = 0u8;
}

/// Encode the canonical 358-byte `.npkg` v3 LMS signing message (`embedded == true` substitutes
/// `BLAKE3(b"")` for `approval_blake3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res@.len() == NPKG_V3_LMS_MSG_BYTES,
            res@[17] == 0u8,
            res@[50] == 0u8,
            res@[347] == 0u8,
    )
)]
pub fn encode_npkg_lms_signing_message_v3_core(
    inp: &NpkgLmsSigningInputsV3,
    embedded: bool,
) -> [u8; NPKG_V3_LMS_MSG_BYTES] {
    let mut out = [0u8; NPKG_V3_LMS_MSG_BYTES];
    copy_slice_into(&mut out, 0usize, &NPKG_LMS_DOMAIN_V3_BYTES);
    out[17usize] = 0u8;
    let appr = if embedded {
        blake3_hash_256(&[])
    } else {
        inp.approval_blake3
    };
    write_digest_nul_into(&mut out, 18usize, &inp.spec_id);
    write_digest_nul_into(&mut out, 51usize, &inp.contract_id);
    write_digest_nul_into(&mut out, 84usize, &inp.abi_id);
    write_digest_nul_into(&mut out, 117usize, &inp.artifact_blake3);
    write_digest_nul_into(&mut out, 150usize, &inp.exec_text_blake3);
    write_digest_nul_into(&mut out, 183usize, &inp.metadata_blake3);
    write_digest_nul_into(&mut out, 216usize, &inp.symtab_blake3);
    write_digest_nul_into(&mut out, 249usize, &inp.witness_blake3);
    write_digest_nul_into(&mut out, 282usize, &appr);
    write_digest_nul_into(&mut out, 315usize, &inp.proof_table_blake3);
    out[348usize] = inp.layout.wire_byte();
    out[349usize] = inp.elf_kind.wire_byte();
    write_u32_le_into(&mut out, 350usize, inp.version);
    write_u32_le_into(&mut out, 354usize, inp.verification_depth);
    out
}

/// Verify single-container `.npkg` v3 magic for `npkg_v3_core`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> b@.len() >= 8,
            res.is_err() ==> res == Err(NpkgV3ErrorKind::StructuralInvalid),
    )
)]
pub fn verify_npkg_v3_single_container_magic_core(b: &[u8]) -> Result<(), NpkgV3ErrorKind> {
    if validate_single_executable_container_magic(b).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok(())
}

/// Extract verified executable code byte span from either an ELF64 carrier or raw ISA code.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((off, len)) => off + len <= b@.len(),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_isa_code_slice_core(
    b: &[u8],
    is_exec: bool,
    isa_wire: u32,
) -> Result<SliceSpan, NpkgV3ErrorKind> {
    if b.len() >= 4usize
        && b[0] == NPKG_ELF_MAGIC[0]
        && b[1] == NPKG_ELF_MAGIC[1]
        && b[2] == NPKG_ELF_MAGIC[2]
        && b[3] == NPKG_ELF_MAGIC[3]
    {
        let sp = match verify_npkg_v3_elf64_carrier(b, is_exec, isa_wire) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let end = match sp.off.checked_add(sp.len) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if end > b.len() {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        return Ok((sp.off, sp.len));
    }
    Ok((0usize, b.len()))
}

/// Verify single-ISA payload binds byte-for-byte to `exec_text`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> exists|off: int|
                0 <= off && off + et@.len() <= pay@.len()
                    && #[trigger] spec_slice_bytes_eq(pay@.subrange(off, off + et@.len() as int), et@),
    )
)]
pub fn verify_npkg_v3_single_isa_binding_core(
    pay: &[u8],
    et: &[u8],
    is_exec: bool,
    isa_wire: u32,
) -> Result<(), NpkgV3ErrorKind> {
    let (off, len) = match verify_npkg_v3_isa_code_slice_core(pay, is_exec, isa_wire) {
        Ok(sp) => sp,
        Err(e) => return Err(e),
    };
    let end = match off.checked_add(len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if end > pay.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if !slices_eq_bytes(&pay[off..end], et) {
        return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
    }
    Ok(())
}

/// Verify every NFAT multi-ISA slice's ELF/raw code matches its symbol-table span in `exec_text`,
/// writing each verified ISA wire ID into `ar_out[0..n]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            nfat_entries@.len() <= old(ar_out)@.len(),
        ensures
            final(ar_out)@.len() == old(ar_out)@.len(),
            match res {
                Ok(n) => n == nfat_entries@.len(),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_nfat_bindings_core(
    pay: &[u8],
    et: &[u8],
    is_exec: bool,
    spn: &[NpkgV3SymExecSpan],
    nfat_entries: &[VerifiedNfatEntryCore],
    ar_out: &mut [u32],
) -> Result<usize, NpkgV3ErrorKind> {
    let n = nfat_entries.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == nfat_entries@.len(),
            n <= ar_out@.len(),
            ar_out@.len() == old(ar_out)@.len(),
        decreases n - i,
    ))]
    while i < n {
        let r = nfat_entries[i];
        let send = match r.slice_off.checked_add(r.slice_len) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if send > pay.len() {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        let slice = &pay[r.slice_off..send];
        let isa_wire = r.isa_profile.wire_id();
        let (coff, clen) = match verify_npkg_v3_isa_code_slice_core(slice, is_exec, isa_wire) {
            Ok(sp) => sp,
            Err(e) => return Err(e),
        };
        let bnd = &slice[coff..coff + clen];
        let sp = match verify_npkg_v3_nfat_slice_span(isa_wire, bnd.len(), et.len(), spn) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let eend = match sp.off.checked_add(sp.len) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        if eend > et.len() {
            return Err(NpkgV3ErrorKind::StructuralInvalid);
        }
        if !slices_eq_bytes(bnd, &et[sp.off..eend]) {
            return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
        }
        ar_out[i] = isa_wire;
        i = i + 1usize;
    }
    Ok(n)
}

/// Verify one `NPTB` proof-table entry's bounds, UTF-8 `target_root`, `rx`/`nld1` slices,
/// digest hashes, and `NLD1` envelope+payload integrity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) =>
                    v.tr_start + v.tr_len <= pt@.len()
                        && v.rx_start + v.rx_len <= et@.len()
                        && v.nld1_start + v.nld1_len <= pt@.len(),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_proof_entry_slice_core(
    pt: &[u8],
    et: &[u8],
    entry_idx: usize,
    g: &NpkgV3ProofEntryGeom,
    tr_len: usize,
    exec_off: u32,
    size_bytes: u32,
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
) -> Result<VerifiedV3ProofEntryCore, NpkgV3ErrorKind> {
    let prod = match entry_idx.checked_mul(256usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let ent_off = match 16usize.checked_add(prod) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let ent_end = match ent_off.checked_add(256usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if ent_end > pt.len() || tr_len > 64usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let tr_start = ent_off + 192usize;
    if validate_utf8_bytes(&pt[tr_start..tr_start + tr_len]).is_err() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let rx_start = exec_off as usize;
    let rx_len = size_bytes as usize;
    let rx_end = match rx_start.checked_add(rx_len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if rx_end > et.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if g.nld1_off > (usize::MAX as u64) || g.nld1_len > (usize::MAX as u64) {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let nld1_start = g.nld1_off as usize;
    let nld1_len = g.nld1_len as usize;
    let nld1_end = match nld1_start.checked_add(nld1_len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if nld1_end > pt.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let ent = &pt[ent_off..ent_end];
    let rx = &et[rx_start..rx_end];
    let ns = &pt[nld1_start..nld1_end];
    let (spec_id, artifact_blake3, nld1_blake3) =
        match verify_npkg_v3_proof_entry_hashes(ent, contract_id, abi_id, rx, ns) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
    if verify_binary_delta_envelope_and_payload_core(ns, MAX_DELTA_WIRE_BYTES).is_err() {
        return Err(NpkgV3ErrorKind::ProofTampered);
    }
    Ok(VerifiedV3ProofEntryCore {
        tr_start,
        tr_len,
        rx_start,
        rx_len,
        nld1_start,
        nld1_len,
        spec_id,
        artifact_blake3,
        nld1_blake3,
    })
}

/// Verify keyless BLAKE3 pins for `.npkg` v3 `ProofReplayWithOptionalPins` authentication.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, cust, dev)) =>
                    cust == ReleaseKeyCustodyProfile::ProductionRelease && !dev,
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_auth_keyless_core(
    st_spec: &[u8; 32],
    st_exec: &[u8; 32],
    st_art: &[u8; 32],
    exp_spec: Option<&[u8; 32]>,
    exp_exec: Option<&[u8; 32]>,
    exp_art: Option<&[u8; 32]>,
) -> Result<V3KeylessAuthOutcome, NpkgV3ErrorKind> {
    let pinned =
        match verify_npkg_v3_auth_pins(st_spec, st_exec, st_art, exp_spec, exp_exec, exp_art) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
    Ok((pinned, ReleaseKeyCustodyProfile::ProductionRelease, false))
}

/// Verify 1-level LMS signature + dev-CI key custody firewall over `.npkg` v3 signing inputs.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, c, dev)) =>
                    spec_lms_witness_levels(w) == 1u32
                        && c == custody
                        && dev == spec_lms_witness_is_dev_ci(w)
                        && !(c == ReleaseKeyCustodyProfile::ProductionRelease && dev),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_auth_lms_core(
    pk_wire: &[u8; LMS_PUBKEY_BYTES],
    sig_wire: &[u8],
    inputs: &NpkgLmsSigningInputsV3,
    custody: ReleaseKeyCustodyProfile,
    embedded: bool,
    approval_non_empty: bool,
) -> Result<V3SignedAuthOutcome, NpkgV3ErrorKind> {
    if embedded && !approval_non_empty {
        return Err(NpkgV3ErrorKind::LmsSignatureInvalid);
    }
    let dev = is_dev_ci_lms_pubkey_core(pk_wire);
    if let Err(e) = verify_npkg_v3_custody(custody, dev) {
        return Err(e);
    }
    let msg = encode_npkg_lms_signing_message_v3_core(inputs, embedded);
    let wit = match verify_lms_envelope_core(pk_wire, sig_wire, &msg) {
        Ok(w) => w,
        Err(_) => return Err(NpkgV3ErrorKind::LmsSignatureInvalid),
    };
    if let Err(e) = verify_npkg_v3_custody(custody, wit.is_dev_ci_key()) {
        return Err(e);
    }
    let is_dev = wit.is_dev_ci_key();
    Ok((wit, custody, is_dev))
}

/// Verify 2-level HSS signature + dev-CI key custody firewall over `.npkg` v3 signing inputs.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, c, dev)) =>
                    spec_lms_witness_levels(w) == HSS_L2_LEVELS
                        && c == custody
                        && dev == spec_lms_witness_is_dev_ci(w)
                        && !(c == ReleaseKeyCustodyProfile::ProductionRelease && dev),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_auth_hss_core(
    rpk_wire: &[u8; HSS_PUBKEY_BYTES],
    sig_wire: &[u8],
    inputs: &NpkgLmsSigningInputsV3,
    custody: ReleaseKeyCustodyProfile,
) -> Result<V3SignedAuthOutcome, NpkgV3ErrorKind> {
    let dev = is_dev_ci_hss_pubkey_core(rpk_wire);
    if let Err(e) = verify_npkg_v3_custody(custody, dev) {
        return Err(e);
    }
    let msg = encode_npkg_lms_signing_message_v3_core(inputs, false);
    let wit = match verify_hss_l2_envelope_core(rpk_wire, sig_wire, &msg) {
        Ok(w) => w,
        Err(_) => return Err(NpkgV3ErrorKind::LmsSignatureInvalid),
    };
    if let Err(e) = verify_npkg_v3_custody(custody, wit.is_dev_ci_key()) {
        return Err(e);
    }
    let is_dev = wit.is_dev_ci_key();
    Ok((wit, custody, is_dev))
}

/// Verify per-symbol replay preconditions before invoking the no-std Lean kernel.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (spec_ok && !tr_in_base && (!has_binding || has_statement)),
    )
)]
pub const fn verify_npkg_v3_replay_preconditions_core(
    spec_ok: bool,
    tr_in_base: bool,
    has_statement: bool,
    has_binding: bool,
) -> Result<(), NpkgV3ErrorKind> {
    if !spec_ok {
        return Err(NpkgV3ErrorKind::SpecIdMismatch);
    }
    if tr_in_base {
        return Err(NpkgV3ErrorKind::MissingEmbeddedNld1);
    }
    if has_binding && !has_statement {
        return Err(NpkgV3ErrorKind::UnboundStatement);
    }
    Ok(())
}

/// Verify post-replay bijection: non-empty replayed receipt count equals symbol-table count.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (replayed_count == symtab_count && replayed_count > 0),
    )
)]
pub const fn verify_npkg_v3_replay_post_core(
    replayed_count: usize,
    symtab_count: usize,
) -> Result<(), NpkgV3ErrorKind> {
    if replayed_count == 0usize || replayed_count != symtab_count {
        return Err(NpkgV3ErrorKind::MissingEmbeddedNld1);
    }
    Ok(())
}

/// Verify code-binding genesis witness for one replayed `.npkg` v3 symbol.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures true)
)]
pub fn verify_npkg_v3_symbol_witness_core(
    container_bytes: &[u8],
    rx_bytes: &[u8],
    observed_meaning: &[u8; 32],
    expected_meaning: &[u8; 32],
    dev_key_allowed: bool,
) -> Result<GenesisCodeBoundWitness, NpkgV3ErrorKind> {
    match verify_genesis_delta_code_binding(
        container_bytes,
        rx_bytes,
        rx_bytes,
        true,
        observed_meaning,
        expected_meaning,
        dev_key_allowed,
    ) {
        Ok(w) => Ok(w),
        Err(e) => Err(map_ouroboros_binding_error(e)),
    }
}

/// Constant-time check that `staged_code` matches a `SealPermit`'s exact length and BLAKE3 digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> staged_code@.len() == expected_len,
    )
)]
pub fn npkg_v3_seal_permit_matches_staged_core(
    expected_len: usize,
    expected_blake3: &[u8; 32],
    staged_code: &[u8],
) -> bool {
    if staged_code.len() != expected_len {
        return false;
    }
    let actual = blake3_hash_256(staged_code);
    ct_eq_32(&actual, expected_blake3)
}

/// Unified `.npkg` v3 policy witness check selecting `authenticated` vs `admitted` by mode.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => sym_count > 0 && replayed_count == sym_count,
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_policy_bundle_core(
    version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
    is_authenticated: bool,
    is_admitted: bool,
    mode: NpkgV3PolicyMode,
    host_arch_present: bool,
    sym_count: usize,
    stmt_count: usize,
    bind_count: usize,
    replayed_count: usize,
) -> Result<VerifiedNpkgV3PolicyBindingWitness, NpkgV3ErrorKind> {
    if sym_count == 0usize || replayed_count != sym_count {
        return Err(NpkgV3ErrorKind::MissingEmbeddedNld1);
    }
    let auth_flag = match mode {
        NpkgV3PolicyMode::CodeBound => is_authenticated,
        NpkgV3PolicyMode::FullIsaAdmit | NpkgV3PolicyMode::IntegrityOnlyAdmit => is_admitted,
    };
    verify_npkg_v3_policy_mode(
        version,
        custody,
        is_dev_ci_key,
        auth_flag,
        mode,
        false,
        host_arch_present,
        sym_count,
        stmt_count,
        bind_count,
        replayed_count,
    )
}

/// Map an `NpkgV3CoreError` to `NpkgV3ErrorKind` (direct Verus re-export helper).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures true)
)]
pub const fn map_v3_core_err_helper(e: NpkgV3CoreError) -> NpkgV3ErrorKind {
    map_npkg_v3_core_error(e)
}

/// Check if an `.npkg` v3 `CoreLmsPubkey` wire parse succeeds and matches `LmsTreeHeight`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(pk) => b@.len() == LMS_PUBKEY_BYTES && pk.lmots_type == LMOTS_SHAKE_N32_W8,
                Err(_) => true,
            },
    )
)]
pub fn parse_lms_pubkey_core_checked(b: &[u8]) -> Result<CoreLmsPubkey, PqcLmsCoreError> {
    parse_lms_pubkey_wire(b)
}

/// Validate a 2-level HSS signature wire layout and return `(sig0_end, child_pk_end)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s0, cp)) => 4 <= s0 && s0 < cp && cp < b@.len(),
                Err(_) => true,
            },
    )
)]
pub fn validate_hss_sig_splits_core(b: &[u8]) -> Result<SliceSpan, PqcLmsCoreError> {
    let l = match validate_hss_l2_signature_wire(b) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if l.sig0_end < 4usize || l.sig0_end >= l.child_pk_end || l.child_pk_end >= b.len() {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    Ok((l.sig0_end, l.child_pk_end))
}

/// Check that two 32-byte digests are equal via constant-time comparison.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_bytes32_eq(*a, *b))
)]
pub fn ct_digest32_eq_core(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ct_eq_32(a, b)
}

/// Validate `u32` wire typecode and return `LmsTreeHeight` or `BadPubkeyType`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(h) => spec_lms_typecode_val(h) == t,
                Err(e) => t != LMS_SHAKE_M32_H5 && t != LMS_SHAKE_M32_H10
                    && e == PqcLmsCoreError::BadPubkeyType,
            },
    )
)]
pub const fn decode_lms_height_typecode_core(t: u32) -> Result<LmsTreeHeight, PqcLmsCoreError> {
    match t {
        LMS_SHAKE_M32_H5 => Ok(LmsTreeHeight::H5),
        LMS_SHAKE_M32_H10 => Ok(LmsTreeHeight::H10),
        _ => Err(PqcLmsCoreError::BadPubkeyType),
    }
}

/// Validate that a decoded 2-level HSS header has `levels == 2` and `nsp == 1`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (levels == HSS_L2_LEVELS && nsp == HSS_L2_NSP),
    )
)]
pub const fn verify_hss_l2_header_fields_core(
    levels: u32,
    nsp: u32,
) -> Result<(), PqcLmsCoreError> {
    if levels != HSS_L2_LEVELS {
        return Err(PqcLmsCoreError::BadHssLevels);
    }
    if nsp != HSS_L2_NSP {
        return Err(PqcLmsCoreError::BadHssNsp);
    }
    Ok(())
}

/// Read big-endian `u32` at offset `off` with exact length check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() <==> off + 4 <= buf@.len(),
    )
)]
pub fn read_be32_checked_core(buf: &[u8], off: usize) -> Option<u32> {
    read_u32_be(buf, off)
}

/// Check `ContractId256` equality via verified core helper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3))
)]
pub fn store_contract_id_eq_core(a: ContractId256, b: ContractId256) -> bool {
    contract_id256_eq(a, b)
}

/// Verify NDEP header byte-size invariants match `NPKG_DEP_RECORD_BYTES` and `NPKG_MAX_DEPS`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res)
)]
pub const fn verify_store_ndep_constants_parity() -> bool {
    STORE_DEP_RECORD_BYTES == (NPKG_DEP_RECORD_BYTES as usize)
        && STORE_MAX_DEPS == NPKG_MAX_DEPS
        && STORE_TRAMPOLINE_STRIDE == 8u32
        && STORE_MAX_ENTRIES == 4096u32
        && STORE_MAX_BASE_SLOTS == 64usize
}

// ============================================================================
// Section 7: Algebraic & Soundness Proof Lemmas (Verus SMT)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub proof fn lemma_store_ndep_constants_exact()
    ensures
        STORE_DEP_RECORD_BYTES == 64,
        NPKG_DEP_TABLE_HEADER_BYTES == 16,
        STORE_MAX_DEPS == 64,
        spec_ndep_encoded_len(0) == 16,
        spec_ndep_encoded_len(64) == 4112,
{
}

pub proof fn lemma_store_ndep_len_monotone(a: int, b: int)
    requires
        0 <= a <= b <= STORE_MAX_DEPS as int,
    ensures
        spec_ndep_encoded_len(a) <= spec_ndep_encoded_len(b),
        spec_ndep_encoded_len(b) - spec_ndep_encoded_len(a) == (b - a) * 64,
{
}

pub proof fn lemma_store_dag_from_core_total_and_injective(
    a: StoreDagCoreError,
    b: StoreDagCoreError,
)
    ensures
        spec_store_dag_from_core(a) == spec_store_dag_from_core(b) ==> a == b,
{
}

pub proof fn lemma_store_dag_error_code_secondary_unique(k: StoreDagErrorKind)
    ensures
        (k == StoreDagErrorKind::SecondaryContainerForbidden)
            <==> (spec_store_dag_error_code(k) == E_SECONDARY_CONTAINER_FORBIDDEN),
{
}

pub proof fn lemma_store_max_stack_empty()
    ensures
        spec_store_max_stack(Seq::<StoreCasEntryRecord>::empty()) == 0,
{
}

pub proof fn lemma_store_max_stack_singleton(e: StoreCasEntryRecord)
    ensures
        spec_store_max_stack(seq![e]) == e.stack_bound_bytes as nat,
{
    let s = seq![e];
    assert(s.len() == 1);
    assert(s.last() == e);
    assert(s.drop_last() =~= Seq::<StoreCasEntryRecord>::empty());
    assert(spec_store_max_stack(s.drop_last()) == 0nat);
}

pub proof fn lemma_store_subtype_match_reflexive(id: [u8; 32], old_c: [u8; 32])
    ensures
        spec_subtype_contract_match(id, id, old_c, old_c),
{
}

pub proof fn lemma_store_subtype_match_replaces_old_with_new(old_c: [u8; 32], new_c: [u8; 32])
    ensures
        spec_subtype_contract_match(old_c, new_c, old_c, new_c),
{
}

pub proof fn lemma_lms_tree_height_exact_table()
    ensures
        spec_lms_height_val(LmsTreeHeight::H5) == 5,
        spec_lms_height_val(LmsTreeHeight::H10) == 10,
        spec_lms_max_leaves_val(LmsTreeHeight::H5) == 32,
        spec_lms_max_leaves_val(LmsTreeHeight::H10) == 1024,
        spec_lms_sig_bytes_val(LmsTreeHeight::H5) == 1292,
        spec_lms_sig_bytes_val(LmsTreeHeight::H10) == 1452,
        spec_hss_sig_bytes_val(LmsTreeHeight::H5) == 2644,
        spec_hss_sig_bytes_val(LmsTreeHeight::H10) == 2964,
{
}

pub proof fn lemma_lms_hss_sig_partition_exact(h: LmsTreeHeight)
    ensures
        spec_hss_sig_bytes_val(h)
            == 4 + spec_lms_sig_bytes_val(h) + LMS_PUBKEY_BYTES + spec_lms_sig_bytes_val(h),
{
}

pub proof fn lemma_lms_typecode_injective(a: LmsTreeHeight, b: LmsTreeHeight)
    ensures
        spec_lms_typecode_val(a) == spec_lms_typecode_val(b) ==> a == b,
{
}

pub proof fn lemma_lms_sig_bytes_injective(a: LmsTreeHeight, b: LmsTreeHeight)
    ensures
        spec_lms_sig_bytes_val(a) == spec_lms_sig_bytes_val(b) ==> a == b,
{
}

pub proof fn lemma_lms_error_code_map_injective(a: PqcLmsCoreError, b: PqcLmsCoreError)
    ensures
        spec_map_pqc_lms_error_code(a) == spec_map_pqc_lms_error_code(b) ==> a == b,
{
}

pub proof fn lemma_hex_lower_nibble_always_valid(n: u8)
    requires
        n < 16u8,
    ensures
        spec_is_lower_hex_byte(spec_hex_lower_nibble(n)),
{
}

pub proof fn lemma_hex_lower_nibble_injective(a: u8, b: u8)
    requires
        a < 16u8,
        b < 16u8,
        spec_hex_lower_nibble(a) == spec_hex_lower_nibble(b),
    ensures
        a == b,
{
}

pub proof fn lemma_lms_signing_message_lengths_exact()
    ensures
        LMS_RECEIPT_MSG_BYTES == 117,
        LMS_SPEC_MANIFEST_MSG_BYTES == 155,
        LMS_APPROVAL_PREFIX_BYTES == 150,
        NPKG_V3_LMS_MSG_BYTES == 358,
{
}

pub proof fn lemma_approval_msg_len_monotone(by1: int, at1: int, by2: int, at2: int)
    requires
        0 <= by1 <= by2,
        0 <= at1 <= at2,
    ensures
        spec_approval_msg_len(by1, at1) <= spec_approval_msg_len(by2, at2),
{
}

pub proof fn lemma_npkg_exec_arch_id_bijection(a: NpkgExecArch, b: NpkgExecArch)
    ensures
        1u8 <= spec_arch_id(a) && spec_arch_id(a) <= 3u8,
        spec_arch_id(a) == spec_arch_id(b) ==> a == b,
{
}

pub proof fn lemma_slice_bytes_eq_reflexive_symmetric(a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_slice_bytes_eq(a, a),
        spec_slice_bytes_eq(a, b) <==> spec_slice_bytes_eq(b, a),
{
}

pub proof fn lemma_slice_bytes_eq_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        spec_slice_bytes_eq(a, b),
        spec_slice_bytes_eq(b, c),
    ensures
        spec_slice_bytes_eq(a, c),
{
}

pub proof fn lemma_bytes32_eq_equivalence(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    ensures
        spec_bytes32_eq(a, a),
        spec_bytes32_eq(a, b) <==> spec_bytes32_eq(b, a),
        (spec_bytes32_eq(a, b) && spec_bytes32_eq(b, c)) ==> spec_bytes32_eq(a, c),
{
}

pub open spec fn spec_store_trampoline_min_len(entry_count: int) -> int {
    entry_count * (STORE_TRAMPOLINE_STRIDE as int)
}

pub open spec fn spec_store_cap_no_escalation(new_mask: u64, old_mask: u64) -> bool {
    (new_mask & !old_mask) == 0u64
}

pub open spec fn spec_store_proof_admitted_monotone(new_adm: bool, old_adm: bool) -> bool {
    new_adm || !old_adm
}

pub open spec fn spec_nld1_sections_monotone(ends: [usize; 5], hdr_len: usize) -> bool {
    hdr_len <= ends@[0]
        && ends@[0] <= ends@[1]
        && ends@[1] <= ends@[2]
        && ends@[2] <= ends@[3]
        && ends@[3] <= ends@[4]
}

pub open spec fn spec_nld1_is_simple_decl_tag(tag: u8) -> bool {
    tag == DECL_TAG_AXIOM
        || tag == DECL_TAG_DEF
        || tag == DECL_TAG_THM
        || tag == DECL_TAG_OPAQUE
        || tag == DECL_TAG_QUOT
        || tag == DECL_TAG_CTOR
}

pub open spec fn spec_nld1_is_valid_decl_tag(tag: u8) -> bool {
    tag <= 7u8
}

pub proof fn lemma_store_trampoline_min_len_monotone(a: int, b: int)
    requires
        0 <= a <= b <= STORE_MAX_ENTRIES as int,
    ensures
        spec_store_trampoline_min_len(a) <= spec_store_trampoline_min_len(b),
        spec_store_trampoline_min_len(b) - spec_store_trampoline_min_len(a) == (b - a) * 8,
{
}

pub proof fn lemma_store_trampoline_min_len_bounds()
    ensures
        spec_store_trampoline_min_len(1) == 8,
        spec_store_trampoline_min_len(STORE_MAX_ENTRIES as int) == 32768,
{
}

pub proof fn lemma_store_cap_no_escalation_reflexive(m: u64)
    ensures
        spec_store_cap_no_escalation(m, m),
{
    assert((m & !m) == 0u64) by (bit_vector);
}

pub proof fn lemma_store_cap_no_escalation_zero(old_m: u64)
    ensures
        spec_store_cap_no_escalation(0u64, old_m),
{
    assert((0u64 & !old_m) == 0u64) by (bit_vector);
}

pub proof fn lemma_store_cap_no_escalation_transitive(a: u64, b: u64, c: u64)
    requires
        spec_store_cap_no_escalation(a, b),
        spec_store_cap_no_escalation(b, c),
    ensures
        spec_store_cap_no_escalation(a, c),
{
    assert(((a & !b) == 0u64 && (b & !c) == 0u64) ==> (a & !c) == 0u64) by (bit_vector);
}

pub proof fn lemma_store_proof_admitted_monotone_order(a: bool, b: bool, c: bool)
    ensures
        spec_store_proof_admitted_monotone(a, a),
        (spec_store_proof_admitted_monotone(a, b) && spec_store_proof_admitted_monotone(b, c))
            ==> spec_store_proof_admitted_monotone(a, c),
{
}

pub proof fn lemma_store_base_table_limits_exact()
    ensures
        STORE_MAX_BASE_SLOTS == 64,
        STORE_MAX_DEPS == 64,
        STORE_MAX_ENTRIES == 4096,
        STORE_TRAMPOLINE_STRIDE == 8,
{
}

pub proof fn lemma_store_isa_wire_bounds(w: u32)
    ensures
        spec_is_valid_store_isa_wire(w) <==> (w == 1u32 || w == 2u32 || w == 3u32 || w == 4u32
            || w == 5u32 || w == 6u32),
{
}

pub proof fn lemma_lms_h5_strictly_smaller_than_h10()
    ensures
        spec_lms_height_val(LmsTreeHeight::H5) < spec_lms_height_val(LmsTreeHeight::H10),
        spec_lms_max_leaves_val(LmsTreeHeight::H5) < spec_lms_max_leaves_val(LmsTreeHeight::H10),
        spec_lms_sig_bytes_val(LmsTreeHeight::H5) < spec_lms_sig_bytes_val(LmsTreeHeight::H10),
        spec_hss_sig_bytes_val(LmsTreeHeight::H5) < spec_hss_sig_bytes_val(LmsTreeHeight::H10),
{
}

pub proof fn lemma_lms_sig_prefix_plus_path_exact(h: LmsTreeHeight)
    ensures
        spec_lms_sig_bytes_val(h) == LMS_SIG_PREFIX_BYTES + spec_lms_height_val(h) * 32,
{
}

pub proof fn lemma_lms_pubkey_and_hss_pubkey_sizes()
    ensures
        LMS_PUBKEY_BYTES == 56,
        HSS_PUBKEY_BYTES == 60,
        HSS_PUBKEY_BYTES == 4 + LMS_PUBKEY_BYTES,
        LMS_SIG_PREFIX_BYTES == 1132,
{
}

pub proof fn lemma_lms_hex_wire_lengths_even(h: LmsTreeHeight)
    ensures
        (LMS_PUBKEY_BYTES * 2) % 2 == 0,
        (HSS_PUBKEY_BYTES * 2) % 2 == 0,
        (spec_lms_sig_bytes_val(h) * 2) % 2 == 0,
        (spec_hss_sig_bytes_val(h) * 2) % 2 == 0,
{
}

pub proof fn lemma_lms_domain_lengths_distinct()
    ensures
        LMS_RECEIPT_DOMAIN_BYTES@.len() == 20,
        LMS_APPROVAL_DOMAIN_BYTES@.len() == 21,
        LMS_SPEC_MANIFEST_DOMAIN_BYTES@.len() == 26,
        NPKG_LMS_DOMAIN_V3_BYTES@.len() == 17,
{
}

pub proof fn lemma_nld1_section_monotone_implies_end_ge_hdr(ends: [usize; 5], hdr_len: usize)
    requires
        spec_nld1_sections_monotone(ends, hdr_len),
    ensures
        hdr_len <= ends@[4],
        ends@[0] <= ends@[4],
        ends@[2] <= ends@[4],
{
}

pub proof fn lemma_nld1_simple_decl_tags_valid(tag: u8)
    requires
        spec_nld1_is_simple_decl_tag(tag),
    ensures
        spec_nld1_is_valid_decl_tag(tag),
        tag != 5u8 && tag != 7u8,
{
}

pub proof fn lemma_nld1_decl_tags_partition(tag: u8)
    requires
        spec_nld1_is_valid_decl_tag(tag),
    ensures
        spec_nld1_is_simple_decl_tag(tag) || tag == 5u8 || tag == 7u8,
{
}

pub proof fn lemma_nld1_wire_and_recursion_limits()
    ensures
        MAX_DELTA_WIRE_BYTES == 16 * 1024 * 1024,
        MAX_DELTA_RECURSION_DEPTH == 2048,
        NLD1_HEADER_PREFIX_BYTES == 64,
{
}

pub proof fn lemma_npkg_v3_lms_msg_partition_exact()
    ensures
        NPKG_V3_LMS_MSG_BYTES == 17 + 1 + 10 * 33 + 1 + 1 + 4 + 4,
{
}

pub proof fn lemma_npkg_v3_arch_ids_distinct()
    ensures
        spec_arch_id(NpkgExecArch::X86_64) != spec_arch_id(NpkgExecArch::Aarch64),
        spec_arch_id(NpkgExecArch::X86_64) != spec_arch_id(NpkgExecArch::Riscv64),
        spec_arch_id(NpkgExecArch::Aarch64) != spec_arch_id(NpkgExecArch::Riscv64),
{
}

pub proof fn lemma_npkg_v3_elf_magic_exact()
    ensures
        NPKG_ELF_MAGIC@.len() == 4,
        NPKG_ELF_MAGIC@[0] == 0x7fu8,
        NPKG_ELF_MAGIC@[1] == 0x45u8,
        NPKG_ELF_MAGIC@[2] == 0x4cu8,
        NPKG_ELF_MAGIC@[3] == 0x46u8,
{
}

pub proof fn lemma_store_domain_bytes_nul_terminated()
    ensures
        STORE_CAS_CODE_DIGEST_DOMAIN_BYTES@[23] == 0u8,
        STORE_TABLE_DIGEST_DOMAIN_BYTES@[25] == 0u8,
        STORE_CAS_NODE_DIGEST_DOMAIN_BYTES@[23] == 0u8,
{
}

pub proof fn lemma_nld1_domain_lengths_exact()
    ensures
        NLD1_PAYLOAD_DOMAIN_BYTES@.len() == 26,
        NLD1_ALLOWLIST_DOMAIN_BYTES@.len() == 36,
{
}

} // verus!

/// Verify `slot_index < entry_count` for a Store CAS entry table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (entry_count > 0 && slot_idx < entry_count))
)]
pub const fn verify_store_entry_slot_index_core(
    slot_idx: u32,
    entry_count: u32,
) -> Result<(), StoreDagErrorKind> {
    if entry_count == 0u32 {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if slot_idx >= entry_count {
        return Err(StoreDagErrorKind::InvalidEntrySlotIndex);
    }
    Ok(())
}

/// Verify `code_len >= entry_count * 8` for a Store CAS trampoline table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res.is_ok() <==> (1 <= entry_count && entry_count <= STORE_MAX_ENTRIES
            && code_len as int >= spec_store_trampoline_min_len(entry_count as int))
    )
)]
pub const fn verify_store_trampoline_span_core(
    entry_count: u32,
    code_len: u64,
) -> Result<u64, StoreDagErrorKind> {
    if entry_count == 0u32 {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if entry_count > STORE_MAX_ENTRIES {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    let min_len = (entry_count as u64) * (STORE_TRAMPOLINE_STRIDE as u64);
    if code_len < min_len {
        return Err(StoreDagErrorKind::CodeTooShortForTrampolines);
    }
    Ok(min_len)
}

/// Verify no capability escalation (`(new_mask & !old_mask) == 0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_store_cap_no_escalation(new_mask, old_mask))
)]
pub const fn verify_store_cap_no_escalation_core(
    new_mask: u64,
    old_mask: u64,
) -> Result<(), StoreDagErrorKind> {
    if (new_mask & !old_mask) != 0u64 {
        return Err(StoreDagErrorKind::HotswapCapEscalation);
    }
    Ok(())
}

/// Verify stack bound does not widen during hot-swap (`new_stack <= old_stack`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (new_stack <= old_stack))
)]
pub const fn verify_store_stack_non_widening_core(
    new_stack: u32,
    old_stack: u32,
) -> Result<(), StoreDagErrorKind> {
    if new_stack > old_stack {
        return Err(StoreDagErrorKind::HotswapStackWidened);
    }
    Ok(())
}

/// Checked monotonic generation increment (`old_gen + 1`, rejecting `u64::MAX`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        match res {
            Ok(next) => old_gen < u64::MAX && next == old_gen + 1u64,
            Err(k) => old_gen == u64::MAX && k == StoreDagErrorKind::LayoutOverflow,
        }
    )
)]
pub const fn verify_store_generation_step_core(old_gen: u64) -> Result<u64, StoreDagErrorKind> {
    if old_gen == u64::MAX {
        return Err(StoreDagErrorKind::LayoutOverflow);
    }
    Ok(old_gen + 1u64)
}

/// Verify non-null 4 KiB page-aligned base address for an `ArtifactBaseTable` slot.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (addr != 0u64 && addr % 4096u64 == 0u64))
)]
pub const fn verify_store_base_addr_aligned_core(addr: u64) -> Result<(), StoreDagErrorKind> {
    if addr == 0u64 {
        return Err(StoreDagErrorKind::NullOrEmptyBaseRegion);
    }
    if addr % 4096u64 != 0u64 {
        return Err(StoreDagErrorKind::UnalignedBaseAddress);
    }
    Ok(())
}

/// Verify `ArtifactBaseTable` has capacity for another slot (`current_len < 64`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (current_len < STORE_MAX_BASE_SLOTS))
)]
pub const fn verify_store_base_table_capacity_core(
    current_len: usize,
) -> Result<(), StoreDagErrorKind> {
    if current_len >= STORE_MAX_BASE_SLOTS {
        return Err(StoreDagErrorKind::BaseTableExceedsMax);
    }
    Ok(())
}

/// Verify Store CAS dependency count bound (`dep_count <= 64`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (dep_count <= STORE_MAX_DEPS as usize))
)]
pub const fn verify_store_dep_count_bounded_core(
    dep_count: usize,
) -> Result<(), StoreDagErrorKind> {
    if dep_count > STORE_MAX_DEPS as usize {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    Ok(())
}

/// Verify Store CAS entry count bound (`1 <= entry_count <= 4096`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res.is_ok() <==> (1 <= entry_count && entry_count <= STORE_MAX_ENTRIES as usize)
    )
)]
pub const fn verify_store_entry_count_bounded_core(
    entry_count: usize,
) -> Result<(), StoreDagErrorKind> {
    if entry_count == 0usize {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if entry_count > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    Ok(())
}

/// Verify Store CAS ISA wire ID (`1..=6`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_is_valid_store_isa_wire(isa_wire))
)]
pub const fn verify_store_isa_wire_valid_core(isa_wire: u32) -> Result<(), StoreDagErrorKind> {
    if isa_wire < 1u32 || isa_wire > 6u32 {
        return Err(StoreDagErrorKind::NpkgV3StructuralInvalid);
    }
    Ok(())
}

/// Verify proof-admission monotonicity on hot-swap (`new_admitted || !old_admitted`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res.is_ok() <==> spec_store_proof_admitted_monotone(new_admitted, old_admitted)
    )
)]
pub const fn verify_store_proof_admission_monotone_core(
    new_admitted: bool,
    old_admitted: bool,
) -> Result<(), StoreDagErrorKind> {
    if old_admitted && !new_admitted {
        return Err(StoreDagErrorKind::UnadmittedNodeForbidden);
    }
    Ok(())
}

/// Verify LMS leaf index `q < max_leaves(height)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (q < spec_lms_max_leaves_val(height)))
)]
pub const fn verify_lms_leaf_index_in_bounds_core(
    q: u32,
    height: LmsTreeHeight,
) -> Result<(), PqcLmsCoreError> {
    if q >= height.max_leaves() {
        return Err(PqcLmsCoreError::OobLeaf);
    }
    Ok(())
}

/// Verify LMS signature byte length matches `height`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (sig_len == spec_lms_sig_bytes_val(height)))
)]
pub const fn verify_lms_sig_len_matches_height_core(
    sig_len: usize,
    height: LmsTreeHeight,
) -> Result<(), PqcLmsCoreError> {
    if sig_len != height.signature_bytes() {
        return Err(PqcLmsCoreError::BadSigLen);
    }
    Ok(())
}

/// Verify 2-level HSS signature byte length matches `height`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (sig_len == spec_hss_sig_bytes_val(height)))
)]
pub const fn verify_hss_sig_len_matches_height_core(
    sig_len: usize,
    height: LmsTreeHeight,
) -> Result<(), PqcLmsCoreError> {
    if sig_len != height.hss_l2_signature_bytes() {
        return Err(PqcLmsCoreError::BadHssSigLen);
    }
    Ok(())
}

/// Verify LMS public key wire length (`56` bytes).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (len == LMS_PUBKEY_BYTES))
)]
pub const fn verify_lms_pubkey_len_core(len: usize) -> Result<(), PqcLmsCoreError> {
    if len != LMS_PUBKEY_BYTES {
        return Err(PqcLmsCoreError::BadPubkeyLen);
    }
    Ok(())
}

/// Verify 2-level HSS public key wire length (`60` bytes).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (len == HSS_PUBKEY_BYTES))
)]
pub const fn verify_hss_pubkey_len_core(len: usize) -> Result<(), PqcLmsCoreError> {
    if len != HSS_PUBKEY_BYTES {
        return Err(PqcLmsCoreError::BadHssPubkeyLen);
    }
    Ok(())
}

/// Verify LM-OTS algorithm typecode (`LMOTS_SHAKE_N32_W8`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (lmots_type == LMOTS_SHAKE_N32_W8))
)]
pub const fn verify_lms_lmots_type_core(lmots_type: u32) -> Result<(), PqcLmsCoreError> {
    if lmots_type != LMOTS_SHAKE_N32_W8 {
        return Err(PqcLmsCoreError::BadSigType);
    }
    Ok(())
}

/// Verify hex string length is even.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (hex_len % 2 == 0))
)]
pub const fn verify_lms_hex_len_even_core(hex_len: usize) -> Result<usize, &'static str> {
    if hex_len % 2usize != 0usize {
        return Err(E_LMS_BAD_HEX);
    }
    Ok(hex_len / 2usize)
}

/// Verify LMS/HSS dev-key custody firewall directly against `ReleaseKeyCustodyProfile`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res.is_ok() <==> !(custody == ReleaseKeyCustodyProfile::ProductionRelease && is_dev_ci_key)
    )
)]
pub const fn verify_lms_dev_key_firewall_core(
    custody: ReleaseKeyCustodyProfile,
    is_dev_ci_key: bool,
) -> Result<(), NpkgV3ErrorKind> {
    match custody {
        ReleaseKeyCustodyProfile::ProductionRelease => {
            if is_dev_ci_key {
                Err(NpkgV3ErrorKind::DevKeyForbidden)
            } else {
                Ok(())
            }
        }
        ReleaseKeyCustodyProfile::DevTestOnly => Ok(()),
    }
}

/// Verify `NLD1` wire length is within `[96, max_b]` and `max_b <= MAX_DELTA_WIRE_BYTES`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res.is_ok() <==> (96usize <= wire_len && wire_len <= max_b && wire_len <= MAX_DELTA_WIRE_BYTES)
    )
)]
pub const fn verify_nld1_wire_len_within_limit_core(
    wire_len: usize,
    max_b: usize,
) -> Result<(), BinaryDeltaTableCoreError> {
    if wire_len < 96usize {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    if wire_len > max_b || wire_len > MAX_DELTA_WIRE_BYTES {
        return Err(BinaryDeltaTableCoreError::LimitExceeded);
    }
    Ok(())
}

/// Verify `NLD1` 5-section end offsets are monotonically non-decreasing from `hdr_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_nld1_sections_monotone(*ends, hdr_len))
)]
pub const fn verify_nld1_section_monotone_core(
    ends: &[usize; 5],
    hdr_len: usize,
) -> Result<(), BinaryDeltaTableCoreError> {
    if hdr_len > ends[0]
        || ends[0] > ends[1]
        || ends[1] > ends[2]
        || ends[2] > ends[3]
        || ends[3] > ends[4]
    {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    Ok(())
}

/// Verify `NLD1` declaration kind tag (`0..=7`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_nld1_is_valid_decl_tag(tag))
)]
pub const fn verify_nld1_decl_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag > 7u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` simple (non-list) declaration kind tag (`Axiom|Def|Thm|Opaque|Quot|Ctor`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_nld1_is_simple_decl_tag(tag))
)]
pub const fn verify_nld1_simple_decl_tag_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag == DECL_TAG_AXIOM
        || tag == DECL_TAG_DEF
        || tag == DECL_TAG_THM
        || tag == DECL_TAG_OPAQUE
        || tag == DECL_TAG_QUOT
        || tag == DECL_TAG_CTOR
    {
        Ok(())
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Verify `NLD1` reducibility hint tag (`0..=2`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (tag <= 2u8))
)]
pub const fn verify_nld1_hint_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag > 2u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` quotient kind tag (`0..=3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (tag <= 3u8))
)]
pub const fn verify_nld1_quot_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag > 3u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` binder info tag (`0..=3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (info <= 3u8))
)]
pub const fn verify_nld1_binder_info_valid_core(info: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if info > 3u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` expression tag (`0..=9`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (tag <= 9u8))
)]
pub const fn verify_nld1_expr_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag > 9u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` universe level tag (`1..=4`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (1u8 <= tag && tag <= 4u8))
)]
pub const fn verify_nld1_level_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag < 1u8 || tag > 4u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` name segment tag (`1..=2`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (tag == 1u8 || tag == 2u8))
)]
pub const fn verify_nld1_name_tag_valid_core(tag: u8) -> Result<(), BinaryDeltaTableCoreError> {
    if tag != 1u8 && tag != 2u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok(())
}

/// Verify `NLD1` DAG recursion depth (`depth <= 2048`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (depth <= MAX_DELTA_RECURSION_DEPTH))
)]
pub const fn verify_nld1_recursion_depth_core(
    depth: usize,
) -> Result<(), BinaryDeltaTableCoreError> {
    if depth > MAX_DELTA_RECURSION_DEPTH {
        return Err(BinaryDeltaTableCoreError::DepthExceeded);
    }
    Ok(())
}

/// Verify `.npkg` v3 executable architecture ID (`1..=3`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (1u8 <= arch_id && arch_id <= 3u8))
)]
pub const fn verify_npkg_v3_arch_id_valid_core(arch_id: u8) -> Result<(), NpkgV3ErrorKind> {
    if arch_id < 1u8 || arch_id > 3u8 {
        return Err(NpkgV3ErrorKind::ExecArchAbsent);
    }
    Ok(())
}

/// Verify `.npkg` v3 `NPTB` target-root length (`<= 64`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (tr_len <= 64usize))
)]
pub const fn verify_npkg_v3_target_root_len_core(tr_len: usize) -> Result<(), NpkgV3ErrorKind> {
    if tr_len > 64usize {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok(())
}

/// Check whether optional keyless BLAKE3 pin authentication is unauthenticated.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (!has_exec_pin || !has_art_pin))
)]
pub const fn npkg_v3_keyless_pins_unauthenticated_core(
    has_exec_pin: bool,
    has_art_pin: bool,
) -> bool {
    !has_exec_pin || !has_art_pin
}

/// Verify code-bound genesis witness cardinality matches non-empty symbol table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> (wit_count == sym_count && wit_count > 0))
)]
pub const fn verify_npkg_v3_code_bound_cardinality_core(
    wit_count: usize,
    sym_count: usize,
) -> Result<(), NpkgV3ErrorKind> {
    if wit_count == 0usize || wit_count != sym_count {
        return Err(NpkgV3ErrorKind::CodeBindingMismatch);
    }
    Ok(())
}

/// Verify `NPTB` proof entry byte offset `16 + entry_idx * 256 + 256 <= pt_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        match res {
            Ok(off) => off + 256 <= pt_len,
            Err(_) => true,
        }
    )
)]
pub const fn verify_npkg_v3_proof_entry_offset_core(
    entry_idx: usize,
    pt_len: usize,
) -> Result<usize, NpkgV3ErrorKind> {
    let prod = match entry_idx.checked_mul(256usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let off = match 16usize.checked_add(prod) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let end = match off.checked_add(256usize) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if end > pt_len {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok(off)
}

/// Verify `ElfKind` wire byte conversion (`0 => Exec`, `other => Dyn`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures (wire == 0u8) <==> (res == NpkgElfKind::Exec))
)]
pub const fn decode_npkg_v3_elf_kind_wire_core(wire: u8) -> NpkgElfKind {
    if wire == 0u8 {
        NpkgElfKind::Exec
    } else {
        NpkgElfKind::Dyn
    }
}

/// Verify `b` starts with the 4-byte ELF64 magic `\x7fELF`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures
        res <==> (b@.len() >= 4 && b@[0] == 0x7fu8 && b@[1] == 0x45u8
            && b@[2] == 0x4cu8 && b@[3] == 0x46u8)
    )
)]
pub fn has_elf64_magic_prefix_core(b: &[u8]) -> bool {
    b.len() >= 4usize
        && b[0] == NPKG_ELF_MAGIC[0]
        && b[1] == NPKG_ELF_MAGIC[1]
        && b[2] == NPKG_ELF_MAGIC[2]
        && b[3] == NPKG_ELF_MAGIC[3]
}

/// Build, validate, and hash a complete Store CAS DAG node directly inside Verus,
/// writing verified [`StoreCasEntryView`] records into `entries_out` and minting
/// [`VerifiedStoreCasDagWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            inputs@.len() == old(recs_out)@.len(),
            inputs@.len() == old(entries_out)@.len(),
        ensures
            final(recs_out)@.len() == old(recs_out)@.len(),
            final(entries_out)@.len() == old(entries_out)@.len(),
            match res {
                Ok(b) =>
                    spec_store_witness_entry_count(b.witness) == inputs@.len() as u32
                        && spec_store_witness_proof_admitted(b.witness) == adm,
                Err(_) => true,
            },
    )
)]
pub fn build_store_cas_node_core(
    hdr_b3: &[u8; 32],
    pt_b3: &[u8; 32],
    img: &[u8],
    deps: &[StoreDepRecord],
    inputs: &[StoreCasEntryInput],
    caps: &[u64],
    isa_wire: u32,
    adm: bool,
    recs_out: &mut [StoreCasEntryRecord],
    entries_out: &mut [StoreCasEntryView],
) -> Result<BuiltStoreCasNodeCore, StoreDagErrorKind> {
    let n = inputs.len();
    if deps.len() > STORE_MAX_DEPS as usize {
        return Err(StoreDagErrorKind::DepCountExceedsMax);
    }
    if n == 0usize {
        return Err(StoreDagErrorKind::ZeroEntries);
    }
    if n > STORE_MAX_ENTRIES as usize {
        return Err(StoreDagErrorKind::EntryCountExceedsMax);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == inputs@.len(),
            n == recs_out@.len(),
            n == entries_out@.len(),
            n <= STORE_MAX_ENTRIES as usize,
            recs_out@.len() == old(recs_out)@.len(),
            entries_out@.len() == old(entries_out)@.len(),
        decreases n - i,
    ))]
    while i < n {
        let inp = inputs[i];
        if inp.rx_len > (u32::MAX as usize) {
            return Err(StoreDagErrorKind::LayoutOverflow);
        }
        let cap = if i < caps.len() { caps[i] } else { 0u64 };
        let rec = StoreCasEntryRecord {
            contract_id: contract_id_from_bytes32(&inp.contract_id),
            slot_index: i as u32,
            body_offset: 0u32,
            body_len: inp.rx_len as u32,
            stack_bound_bytes: inp.stack_bound_bytes,
            cap_mask: cap,
        };
        recs_out[i] = rec;
        entries_out[i] = StoreCasEntryView::from_verified_parts(inp.contract_id, rec);
        i = i + 1usize;
    }
    let witness =
        match verify_store_cas_node_dag_core(recs_out, deps.len(), img.len() as u64, isa_wire, adm)
        {
            Ok(w) => w,
            Err(e) => return Err(e),
        };
    let mut ndep = [0u8; 4112];
    let ndep_len = match encode_ndep_table_into(deps, &mut ndep) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    let artifact_blake3 =
        compute_store_cas_node_artifact_blake3_core(hdr_b3, pt_b3, &ndep[0..ndep_len]);
    let code_blake3 = compute_store_cas_code_blake3_core(img);
    Ok(BuiltStoreCasNodeCore {
        witness,
        artifact_blake3,
        code_blake3,
    })
}

/// Verify one NFAT multi-ISA slice's ELF/raw code matches its symbol-table span in `exec_text`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == Ok(isa_wire) || res.is_err())
)]
pub fn verify_npkg_v3_nfat_slice_binding_core(
    slice: &[u8],
    et: &[u8],
    is_exec: bool,
    isa_wire: u32,
    spn: &[NpkgV3SymExecSpan],
) -> Result<u32, NpkgV3ErrorKind> {
    let (off, len) = match verify_npkg_v3_isa_code_slice_core(slice, is_exec, isa_wire) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let end = match off.checked_add(len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if end > slice.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let bnd = &slice[off..end];
    let sp = match verify_npkg_v3_nfat_slice_span(isa_wire, bnd.len(), et.len(), spn) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let eend = match sp.off.checked_add(sp.len) {
        Some(v) => v,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if eend > et.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if !slices_eq_bytes(bnd, &et[sp.off..eend]) {
        return Err(NpkgV3ErrorKind::ArtifactBindingMismatch);
    }
    Ok(isa_wire)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Nld1StreamDecoder<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn open(b: &'a [u8], max_b: usize) -> Result<Self, BinaryDeltaTableCoreError> {
        let tw = match verify_binary_delta_envelope_and_payload_core(b, max_b) {
            Ok(w) => w,
            Err(e) => return Err(e),
        };
        let hlen = tw.header_len();
        Ok(Self {
            b,
            pos: hlen,
            tw,
            section_ends: [0usize; 5],
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lens(&self) -> (u32, u32, u32, u32, u32) {
        self.tw.table_lens()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pos(&self) -> usize {
        self.pos
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn cap(&self, n: u32) -> usize {
        let rem = if self.b.len() >= self.pos {
            self.b.len() - self.pos
        } else {
            0usize
        };
        let nu = n as usize;
        if nu < rem {
            nu
        } else {
            rem
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            requires idx < 5,
            ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)) && spec_dec_pos(*final(self)) == spec_dec_pos(*old(self)),
        )
    )]
    pub fn mark(&mut self, idx: usize) {
        self.section_ends[idx] = self.pos;
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)),
                match res {
                    Ok(sp) => sp.start + sp.len <= spec_dec_bytes(*old(self)).len(),
                    Err(_) => true,
                },
        )
    )]
    pub fn next_str(&mut self) -> Result<Nld1ByteSpan, BinaryDeltaTableCoreError> {
        let (sp, nx) = match decode_nld1_string_entry(self.b, self.pos) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let end = match sp.start.checked_add(sp.len) {
            Some(v) => v,
            None => return Err(BinaryDeltaTableCoreError::Truncated),
        };
        if end > self.b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        if validate_utf8_bytes(&self.b[sp.start..end]).is_err() {
            return Err(BinaryDeltaTableCoreError::InvalidUtf8);
        }
        self.pos = nx;
        Ok(sp)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)),
                match res {
                    Ok((sp, sl)) => sp.start + sp.len <= spec_dec_bytes(*old(self)).len() && sl@.len() == sp.len,
                    Err(_) => true,
                },
        )
    )]
    pub fn next_str_bytes(&mut self) -> Result<Nld1StrBytesStep<'a>, BinaryDeltaTableCoreError> {
        let sp = match self.next_str() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let end = match sp.start.checked_add(sp.len) {
            Some(v) => v,
            None => return Err(BinaryDeltaTableCoreError::Truncated),
        };
        if end > self.b.len() {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        Ok((sp, &self.b[sp.start..end]))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_name(
        &mut self,
        i: u32,
        spans: &[Nld1ByteSpan],
        ds: &[u16],
    ) -> Result<Nld1NameStep, BinaryDeltaTableCoreError> {
        let (v, d, nx) = match decode_nld1_name_entry(self.b, self.pos, i, spans, ds) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((v, d))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_level(
        &mut self,
        i: u32,
        ds: &[u16],
    ) -> Result<Nld1LevelStep, BinaryDeltaTableCoreError> {
        let nl = self.tw.name_table_len();
        let (v, d, nx) = match decode_nld1_level_entry(self.b, self.pos, i, nl, ds) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((v, d))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_expr(
        &mut self,
        i: u32,
        spans: &[Nld1ByteSpan],
        ds: &[u16],
    ) -> Result<Nld1ExprStep, BinaryDeltaTableCoreError> {
        if i == 0u32 {
            return Err(BinaryDeltaTableCoreError::InvalidIndex);
        }
        let nl = self.tw.name_table_len();
        let ll = self.tw.level_table_len();
        let (raw, d, nx) =
            match decode_nld1_expr_entry(self.b, self.pos, i - 1u32, spans, nl, ll, ds) {
                Ok(r) => r,
                Err(e) => return Err(e),
            };
        self.pos = nx;
        Ok((raw, d))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            requires count <= old(out)@.len(),
            ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)) && final(out)@.len() == old(out)@.len(),
        )
    )]
    pub fn read_idxs(
        &mut self,
        count: usize,
        lo: u32,
        hi: u32,
        ex: bool,
        out: &mut [u32],
    ) -> Result<(), BinaryDeltaTableCoreError> {
        let nx = match decode_nld1_idx_slice_core(self.b, self.pos, count, lo, hi, ex, out) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok(())
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_list_len(&mut self) -> Result<usize, BinaryDeltaTableCoreError> {
        let (n, nx) = match decode_nld1_list_len(self.b, self.pos) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok(n)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_decl_head(&mut self) -> Result<Nld1DeclHead, BinaryDeltaTableCoreError> {
        let nl = self.tw.name_table_len();
        let (kt, name, lp, nx) = match decode_nld1_decl_prefix(self.b, self.pos, nl) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        let kind = if kt == DECL_TAG_AXIOM {
            ExportDeclKind::Axiom
        } else if kt == DECL_TAG_DEF {
            ExportDeclKind::Def
        } else if kt == DECL_TAG_THM {
            ExportDeclKind::Thm
        } else if kt == DECL_TAG_OPAQUE {
            ExportDeclKind::Opaque
        } else if kt == DECL_TAG_QUOT {
            ExportDeclKind::Quot
        } else if kt == DECL_TAG_IND {
            ExportDeclKind::Ind
        } else if kt == DECL_TAG_CTOR {
            ExportDeclKind::Ctor
        } else if kt == DECL_TAG_REC {
            ExportDeclKind::Rec
        } else {
            return Err(BinaryDeltaTableCoreError::InvalidTag);
        };
        self.pos = nx;
        Ok((kt, kind, name, lp))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_type_expr(&mut self) -> Result<u32, BinaryDeltaTableCoreError> {
        let el = self.tw.expr_table_len();
        let (te, nx) = match decode_nld1_idx(self.b, self.pos, 0u32, el, true) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok(te)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_simple_tail(
        &mut self,
        kt: u8,
    ) -> Result<DecodedSimpleDeclTail, BinaryDeltaTableCoreError> {
        let nl = self.tw.name_table_len();
        let el = self.tw.expr_table_len();
        let (st, nx) = match decode_nld1_simple_decl_tail_core(self.b, self.pos, kt, nl, el) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok(st)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_ind_prefix(&mut self) -> Result<Nld1IndPrefix, BinaryDeltaTableCoreError> {
        let (np, ni, al, nx) = match decode_nld1_ind_tail_prefix(self.b, self.pos) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((np, ni, al))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_ind_suffix(&mut self) -> Result<Nld1IndSuffix, BinaryDeltaTableCoreError> {
        let (ir, iref, nn, nx) = match decode_nld1_ind_tail_suffix(self.b, self.pos) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((ir, iref, nn))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_rec_mid(&mut self) -> Result<Nld1RecMid, BinaryDeltaTableCoreError> {
        let (np, ni, nm, nmi, k, rl, nx) = match decode_nld1_rec_tail_mid(self.b, self.pos) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((np, ni, nm, nmi, k, rl))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures spec_dec_bytes(*final(self)) == spec_dec_bytes(*old(self)))
    )]
    pub fn next_rec_rule(&mut self) -> Result<Nld1RecRuleStep, BinaryDeltaTableCoreError> {
        let nl = self.tw.name_table_len();
        let el = self.tw.expr_table_len();
        let (ctor, nfields, rhs, nx) = match decode_nld1_rec_rule(self.b, self.pos, nl, el) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        self.pos = nx;
        Ok((ctor, nfields, rhs))
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                match res {
                    Ok(w) => spec_delta_witness_wire_len(w) == spec_dec_bytes(self).len()
                        && spec_delta_witness_all_unique(w),
                    Err(_) => true,
                },
        )
    )]
    pub fn finish(
        self,
        all_unique: bool,
    ) -> Result<VerifiedBinaryDeltaDecodeWitness, BinaryDeltaTableCoreError> {
        let mut ends = self.section_ends;
        ends[4] = self.pos;
        finalize_binary_delta_decode_witness(&self.tw, self.b.len(), &ends, all_unique)
    }
}

pub const ZERO_STORE_ENTRY_REC: StoreCasEntryRecord = StoreCasEntryRecord {
    contract_id: ContractId256 {
        w0: 0u64,
        w1: 0u64,
        w2: 0u64,
        w3: 0u64,
    },
    slot_index: 0u32,
    body_offset: 0u32,
    body_len: 0u32,
    stack_bound_bytes: 0u32,
    cap_mask: 0u64,
};

pub const ZERO_STORE_ENTRY_VIEW: StoreCasEntryView = StoreCasEntryView {
    contract_id: [0u8; 32],
    core_record: ZERO_STORE_ENTRY_REC,
};

pub const ZERO_STORE_DEP_REC: StoreDepRecord = StoreDepRecord {
    dep_artifact_blake3: [0u8; 32],
    dep_abi_id: [0u8; 32],
};

pub const ZERO_SYM_EXEC_SPAN: NpkgV3SymExecSpan = NpkgV3SymExecSpan {
    exec_off: 0usize,
    exec_end: 0usize,
    isa_wire_id: 0u32,
};

/// Pure `#![no_std]` POD parsed SP 800-208 LMS public key (`H5` or `H10`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LmsPkCore {
    pub height: LmsTreeHeight,
    pub lmots_type: u32,
    pub tree_i: [u8; 16],
    pub root: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsPkCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_core(p: CoreLmsPubkey) -> Self {
        Self {
            height: LmsTreeHeight::from_core(p.height),
            lmots_type: p.lmots_type,
            tree_i: p.tree_i,
            root: p.root,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.height.lms_typecode()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.height
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_i(&self) -> &[u8; 16] {
        &self.tree_i
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn root(&self) -> &[u8; 32] {
        &self.root
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_bytes(&self) -> [u8; LMS_PUBKEY_BYTES] {
        encode_lms_pubkey_wire_core(self.height, self.lmots_type, &self.tree_i, &self.root)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pubkey_blake3(&self) -> [u8; 32] {
        let w = self.to_bytes();
        blake3_hash_256(&w)
    }
}

/// Fixed-stack ASCII hex bundle for a verified LMS verdict (zero heap alloc).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LmsHexBundle {
    pub height: LmsTreeHeight,
    pub lmots_type: u32,
    pub leaf_q: u32,
    pub tree_i_hex: [u8; 32],
    pub hex4: [[u8; 64]; 4],
}

/// Fixed-stack ASCII hex bundle for a verified 2-level HSS audit (zero heap alloc).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HssHexBundle {
    pub levels: u32,
    pub height: LmsTreeHeight,
    pub q0: u32,
    pub q1: u32,
    pub hex4: [[u8; 64]; 4],
    pub lv0: LmsHexBundle,
    pub lv1: LmsHexBundle,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_lms_hex_bundle(
    pk: &LmsPkCore,
    q: u32,
    pb: &[u8; 32],
    mb: &[u8; 32],
    sb: &[u8; 32],
) -> LmsHexBundle {
    LmsHexBundle {
        height: pk.height,
        lmots_type: pk.lmots_type,
        leaf_q: q,
        tree_i_hex: encode_hex_16(&pk.tree_i),
        hex4: [
            encode_hex_32(&pk.root),
            encode_hex_32(pb),
            encode_hex_32(mb),
            encode_hex_32(sb),
        ],
    }
}

/// Format all ASCII hex digests for a verified LMS witness inside `#![no_std]` Verus core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_lms_witness_hex_core(pk: &LmsPkCore, w: &VerifiedLmsEnvelopeWitness) -> LmsHexBundle {
    build_lms_hex_bundle(
        pk,
        w.level0_q(),
        w.pubkey_blake3(),
        w.message_blake3(),
        w.signature_blake3(),
    )
}

/// Format all ASCII hex digests for a verified 2-level HSS witness inside `#![no_std]` Verus core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_hss_witness_hex_core(
    rpk: &LmsPkCore,
    cpk: &LmsPkCore,
    w: &VerifiedLmsEnvelopeWitness,
) -> HssHexBundle {
    let tb = rpk.pubkey_blake3();
    HssHexBundle {
        levels: w.levels(),
        height: w.height(),
        q0: w.level0_q(),
        q1: w.level1_q(),
        hex4: [
            encode_hex_32(w.pubkey_blake3()),
            encode_hex_32(w.child_pubkey_blake3()),
            encode_hex_32(w.message_blake3()),
            encode_hex_32(w.signature_blake3()),
        ],
        lv0: build_lms_hex_bundle(
            rpk,
            w.level0_q(),
            &tb,
            w.child_pubkey_blake3(),
            w.sig0_blake3(),
        ),
        lv1: build_lms_hex_bundle(
            cpk,
            w.level1_q(),
            w.child_pubkey_blake3(),
            w.message_blake3(),
            w.sig1_blake3(),
        ),
    }
}

/// Parse an SP 800-208 2-level HSS public key wire buffer into top [`LmsPkCore`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_hss_pk_core(b: &[u8]) -> Result<LmsPkCore, PqcLmsCoreError> {
    match parse_hss_l2_pubkey_wire(b) {
        Ok(p) => Ok(LmsPkCore::from_core(p)),
        Err(e) => Err(e),
    }
}

/// Parse an SP 800-208 2-level HSS signature wire buffer into `(sig0, child_pk, sig1)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s0, cpk, s1)) => s0.height == cpk.height && s1.height == cpk.height,
                Err(_) => true,
            },
    )
)]
pub fn parse_hss_sig_parts_core(b: &[u8]) -> Result<ParsedHssSigParts, PqcLmsCoreError> {
    let (s0_end, cp_end) = match validate_hss_sig_splits_core(b) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let s0 = match parse_lms_sig_core(&b[4usize..s0_end]) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let cp_raw = match parse_lms_pubkey_wire(&b[s0_end..cp_end]) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let cpk = LmsPkCore::from_core(cp_raw);
    let s1 = match parse_lms_sig_core(&b[cp_end..b.len()]) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if let Err(e) = verify_hss_parts_heights_core(s0.height, cpk.height, s1.height) {
        return Err(e);
    }
    Ok((s0, cpk, s1))
}

/// Encode a 2-level HSS signature into `out`, returning exact wire length (`2644` or `2964`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            s0.height == cpk.height && s1.height == cpk.height,
            old(out)@.len() >= spec_hss_sig_bytes_val(s0.height),
        ensures
            final(out)@.len() == old(out)@.len(),
            res == spec_hss_sig_bytes_val(s0.height),
    )
)]
pub fn encode_hss_sig_core_into(
    nsp: u32,
    s0: &LmsSigCore,
    cpk: &LmsPkCore,
    s1: &LmsSigCore,
    out: &mut [u8],
) -> usize {
    out[0] = ((nsp >> 24u32) & 0xffu32) as u8;
    out[1] = ((nsp >> 16u32) & 0xffu32) as u8;
    out[2] = ((nsp >> 8u32) & 0xffu32) as u8;
    out[3] = (nsp & 0xffu32) as u8;
    let mut b0 = [0u8; LMS_H10_SIGNATURE_BYTES];
    let n0 = encode_lms_sig_core_into(s0, &mut b0);
    let mut k0: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k0 <= n0 <= LMS_H10_SIGNATURE_BYTES,
            out@.len() == old(out)@.len(),
            n0 == spec_lms_sig_bytes_val(s0.height),
            4usize + n0 <= out@.len(),
        decreases n0 - k0,
    ))]
    while k0 < n0 {
        out[4usize + k0] = b0[k0];
        k0 = k0 + 1usize;
    }
    let cp_off = 4usize + n0;
    let cp_b = cpk.to_bytes();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= LMS_PUBKEY_BYTES,
            out@.len() == old(out)@.len(),
            n0 == spec_lms_sig_bytes_val(s0.height),
            cp_off == 4usize + n0,
            cp_off + LMS_PUBKEY_BYTES <= out@.len(),
        decreases LMS_PUBKEY_BYTES - i,
    ))]
    while i < LMS_PUBKEY_BYTES {
        out[cp_off + i] = cp_b[i];
        i = i + 1usize;
    }
    let s1_off = cp_off + LMS_PUBKEY_BYTES;
    let mut b1 = [0u8; LMS_H10_SIGNATURE_BYTES];
    let n1 = encode_lms_sig_core_into(s1, &mut b1);
    let mut k1: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k1 <= n1 <= LMS_H10_SIGNATURE_BYTES,
            out@.len() == old(out)@.len(),
            n0 == spec_lms_sig_bytes_val(s0.height),
            n1 == spec_lms_sig_bytes_val(s1.height),
            s1_off == 4usize + n0 + LMS_PUBKEY_BYTES,
            s1_off + n1 <= out@.len(),
        decreases n1 - k1,
    ))]
    while k1 < n1 {
        out[s1_off + k1] = b1[k1];
        k1 = k1 + 1usize;
    }
    s1_off + n1
}

/// Verify a parsed [`LmsPkCore`] + [`LmsSigCore`] over `msg` using zero heap allocation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_lms_witness_levels(w) == 1u32,
                Err(_) => true,
            },
    )
)]
pub fn verify_lms_parsed_core(
    pk: &LmsPkCore,
    sig: &LmsSigCore,
    msg: &[u8],
) -> Result<VerifiedLmsEnvelopeWitness, PqcLmsCoreError> {
    let pk_w = pk.to_bytes();
    let mut sig_buf = [0u8; LMS_H10_SIGNATURE_BYTES];
    let sig_len = encode_lms_sig_core_into(sig, &mut sig_buf);
    verify_lms_envelope_core(&pk_w, &sig_buf[0..sig_len], msg)
}

/// Verify a parsed 2-level HSS signature over `msg` using zero heap allocation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_lms_witness_levels(w) == HSS_L2_LEVELS,
                Err(_) => true,
            },
    )
)]
pub fn verify_hss_parsed_core(
    rpk: &LmsPkCore,
    s0: &LmsSigCore,
    cpk: &LmsPkCore,
    s1: &LmsSigCore,
    msg: &[u8],
) -> Result<VerifiedLmsEnvelopeWitness, PqcLmsCoreError> {
    if let Err(e) = verify_hss_parts_heights_core(s0.height, cpk.height, s1.height) {
        return Err(e);
    }
    let rpk_w = encode_hss_pubkey_wire_core(HSS_L2_LEVELS, &rpk.to_bytes());
    let mut sig_buf = [0u8; HSS_L2_H10_SIGNATURE_BYTES];
    let sig_len = encode_hss_sig_core_into(HSS_L2_NSP, s0, cpk, s1, &mut sig_buf);
    verify_hss_l2_envelope_core(&rpk_w, &sig_buf[0..sig_len], msg)
}

/// Verify `.npkg` v3 LMS authentication directly from parsed [`LmsPkCore`] + [`LmsSigCore`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, c, dev)) => spec_lms_witness_levels(w) == 1u32
                    && c == custody
                    && !(c == ReleaseKeyCustodyProfile::ProductionRelease && dev),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_auth_lms_parsed_core(
    pk: &LmsPkCore,
    sig: &LmsSigCore,
    inputs: &NpkgLmsSigningInputsV3,
    custody: ReleaseKeyCustodyProfile,
    embedded: bool,
    has_approval_slice: bool,
) -> Result<V3SignedAuthOutcome, NpkgV3ErrorKind> {
    let pk_w = pk.to_bytes();
    let mut sig_buf = [0u8; LMS_H10_SIGNATURE_BYTES];
    let sig_len = encode_lms_sig_core_into(sig, &mut sig_buf);
    verify_npkg_v3_auth_lms_core(
        &pk_w,
        &sig_buf[0..sig_len],
        inputs,
        custody,
        embedded,
        has_approval_slice,
    )
}

/// Verify `.npkg` v3 HSS authentication directly from parsed [`LmsPkCore`] + HSS parts.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, c, dev)) => spec_lms_witness_levels(w) == HSS_L2_LEVELS
                    && c == custody
                    && !(c == ReleaseKeyCustodyProfile::ProductionRelease && dev),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_v3_auth_hss_parsed_core(
    rpk: &LmsPkCore,
    s0: &LmsSigCore,
    cpk: &LmsPkCore,
    s1: &LmsSigCore,
    inputs: &NpkgLmsSigningInputsV3,
    custody: ReleaseKeyCustodyProfile,
) -> Result<V3SignedAuthOutcome, NpkgV3ErrorKind> {
    if verify_hss_parts_heights_core(s0.height, cpk.height, s1.height).is_err() {
        return Err(NpkgV3ErrorKind::LmsSignatureInvalid);
    }
    let rpk_w = encode_hss_pubkey_wire_core(HSS_L2_LEVELS, &rpk.to_bytes());
    let mut sig_buf = [0u8; HSS_L2_H10_SIGNATURE_BYTES];
    let sig_len = encode_hss_sig_core_into(HSS_L2_NSP, s0, cpk, s1, &mut sig_buf);
    verify_npkg_v3_auth_hss_core(&rpk_w, &sig_buf[0..sig_len], inputs, custody)
}

/// Pure `#![no_std]` POD per-symbol metadata input for `.npkg` v3 span construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3SymMetaInput {
    pub exec_off: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_wire_id: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3SymMetaInput {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of(
        exec_off: u32,
        size_bytes: u32,
        stack_bound_bytes: u32,
        isa_wire_id: u32,
    ) -> Self {
        Self {
            exec_off,
            size_bytes,
            stack_bound_bytes,
            isa_wire_id,
        }
    }
}

/// Build `(spn_out, sb_out, isas_out)` from `syms` and sort `spn_out` by `(exec_off, exec_end)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            syms@.len() == old(spn_out)@.len(),
            syms@.len() == old(sb_out)@.len(),
            syms@.len() == old(isas_out)@.len(),
    )
)]
pub fn build_and_sort_npkg_v3_sym_spans_core(
    syms: &[NpkgV3SymMetaInput],
    spn_out: &mut [NpkgV3SymExecSpan],
    sb_out: &mut [u32],
    isas_out: &mut [u32],
) -> Result<(), NpkgV3ErrorKind> {
    let n = syms.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == syms@.len(),
            spn_out@.len() == n,
            sb_out@.len() == n,
            isas_out@.len() == n,
        decreases n - i,
    ))]
    while i < n {
        let s = syms[i];
        let off = s.exec_off as usize;
        let end = match off.checked_add(s.size_bytes as usize) {
            Some(v) => v,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        spn_out[i] = NpkgV3SymExecSpan {
            exec_off: off,
            exec_end: end,
            isa_wire_id: s.isa_wire_id,
        };
        sb_out[i] = s.stack_bound_bytes;
        isas_out[i] = s.isa_wire_id;
        i = i + 1usize;
    }
    let mut k: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == syms@.len(),
            spn_out@.len() == n,
            sb_out@.len() == n,
            isas_out@.len() == n,
            1 <= k <= n || n == 0,
        decreases if k <= n { n - k } else { 0 },
    ))]
    while k < n {
        let cur = spn_out[k];
        let mut j: usize = k;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= k < n,
                spn_out@.len() == n,
            decreases j,
        ))]
        while j > 0usize {
            let prev = spn_out[j - 1usize];
            if prev.exec_off > cur.exec_off
                || (prev.exec_off == cur.exec_off && prev.exec_end > cur.exec_end)
            {
                spn_out[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        spn_out[j] = cur;
        k = k + 1usize;
    }
    Ok(())
}

/// Map NFAT duplicate/undersized count to the canonical `.npkg` v3 error kind.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (count < 2u8 ==> res == NpkgV3ErrorKind::StructuralInvalid)
                && (count >= 2u8 ==> res == NpkgV3ErrorKind::ProofTampered),
    )
)]
pub const fn nfat_entry_err_kind_core(count: u8) -> NpkgV3ErrorKind {
    if count < 2u8 {
        NpkgV3ErrorKind::StructuralInvalid
    } else {
        NpkgV3ErrorKind::ProofTampered
    }
}

/// Check whether an unprefixed Lean constant name ends with `"CodeNonEmpty"` (12 ASCII bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn npkg_v3_is_code_non_empty_name_core(name: &[u8], prefixed: bool) -> bool {
    if prefixed || name.len() < 12usize {
        return false;
    }
    let s = name.len() - 12usize;
    name[s] == 67u8
        && name[s + 1] == 111u8
        && name[s + 2] == 100u8
        && name[s + 3] == 101u8
        && name[s + 4] == 78u8
        && name[s + 5] == 111u8
        && name[s + 6] == 110u8
        && name[s + 7] == 69u8
        && name[s + 8] == 109u8
        && name[s + 9] == 112u8
        && name[s + 10] == 116u8
        && name[s + 11] == 121u8
}

/// Pure `#![no_std]` POD parsed SP 800-208 LMS signature (`H5` or `H10`, fixed 10-slot path).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LmsSigCore {
    pub q: u32,
    pub lmots_type: u32,
    pub c: [u8; 32],
    pub y: [[u8; 32]; LMOTS_P],
    pub height: LmsTreeHeight,
    pub path: [[u8; 32]; LMS_H10_TREE_HEIGHT],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsSigCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn q(&self) -> u32 {
        self.q
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn c(&self) -> &[u8; 32] {
        &self.c
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn y(&self) -> &[[u8; 32]; LMOTS_P] {
        &self.y
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.height
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.height.lms_typecode()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn path(&self) -> &[[u8; 32]] {
        let h = self.height.height();
        &self.path[0..h]
    }
}

/// Parse a full LMS signature (prefix + authentication path) into fixed-stack [`LmsSigCore`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => b@.len() == spec_lms_sig_bytes_val(s.height)
                    && s.q < spec_lms_max_leaves_val(s.height)
                    && s.lmots_type == LMOTS_SHAKE_N32_W8,
                Err(_) => true,
            },
    )
)]
pub fn parse_lms_sig_core(b: &[u8]) -> Result<LmsSigCore, PqcLmsCoreError> {
    let p = match decode_lms_sig_prefix_core(b) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let h = p.height.height();
    let mut path = [[0u8; 32]; LMS_H10_TREE_HEIGHT];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= h <= LMS_H10_TREE_HEIGHT,
            h == spec_lms_height_val(p.height),
            b@.len() == spec_lms_sig_bytes_val(p.height),
        decreases h - i,
    ))]
    while i < h {
        path[i] = copy_bytes32_at(b, LMS_SIG_PREFIX_BYTES + i * 32usize);
        i = i + 1usize;
    }
    Ok(LmsSigCore {
        q: p.q,
        lmots_type: p.lmots_type,
        c: p.c,
        y: p.y,
        height: p.height,
        path,
    })
}

/// Encode [`LmsSigCore`] into `out`, returning exact wire length (`1292` or `1452`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            old(out)@.len() >= spec_lms_sig_bytes_val(sig.height),
        ensures
            final(out)@.len() == old(out)@.len(),
            res == spec_lms_sig_bytes_val(sig.height),
    )
)]
pub fn encode_lms_sig_core_into(sig: &LmsSigCore, out: &mut [u8]) -> usize {
    let h = sig.height.height();
    encode_lms_sig_into(
        sig.q,
        sig.lmots_type,
        &sig.c,
        &sig.y,
        sig.height,
        &sig.path[0..h],
        out,
    )
}

/// Verify symtab arch directory + proof-table directory in one combined Verus call.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            sb@.len() == isas@.len(),
            sb@.len() == old(gs)@.len(),
            sb@.len() == old(trl)@.len(),
    )
)]
pub fn verify_npkg_v3_symtab_and_proof_dir_core(
    et: &[u8],
    spn: &[NpkgV3SymExecSpan],
    ar: &[u32],
    pt: &[u8],
    sb: &[u32],
    isas: &[u32],
    gs: &mut [NpkgV3ProofEntryGeom],
    trl: &mut [usize],
) -> Result<(), NpkgV3ErrorKind> {
    if let Err(e) = verify_npkg_v3_symtab_dep_and_arch_dir(et, spn, 0usize, ar, true) {
        return Err(e);
    }
    if let Err(e) = parse_and_verify_npkg_v3_proof_table_dir(pt, sb, isas, gs, trl) {
        return Err(e);
    }
    Ok(())
}

/// Pure `#![no_std]` POD digest/ISA summary shared by proof entries and replayed symbol receipts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3EntryDigests {
    pub isa_profile: NpkgCoreIsaProfile,
    pub spec_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub nld1_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3EntryDigests {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &[u8; 32] {
        &self.nld1_blake3
    }
}

/// Pure `#![no_std]` POD metadata bundle for a verified `.npkg` v3 proof entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntryMeta<'a> {
    pub symbol_index: usize,
    pub isa_profile: NpkgCoreIsaProfile,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub nld1_blake3: [u8; 32],
    pub stack_bound_bytes: u32,
    pub verification_depth: u32,
    pub nld1_slice: &'a [u8],
    pub rx_bytes: &'a [u8],
}

pub const ZERO_PROOF_ENTRY_META: NpkgV3ProofEntryMeta<'static> = NpkgV3ProofEntryMeta {
    symbol_index: 0usize,
    isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
    spec_id: [0u8; 32],
    contract_id: [0u8; 32],
    abi_id: [0u8; 32],
    artifact_blake3: [0u8; 32],
    nld1_blake3: [0u8; 32],
    stack_bound_bytes: 0u32,
    verification_depth: 0u32,
    nld1_slice: &[],
    rx_bytes: &[],
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3ProofEntryMeta<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &[u8; 32] {
        &self.nld1_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn digests(&self) -> NpkgV3EntryDigests {
        NpkgV3EntryDigests {
            isa_profile: self.isa_profile,
            spec_id: self.spec_id,
            artifact_blake3: self.artifact_blake3,
            nld1_blake3: self.nld1_blake3,
        }
    }
}

/// Pure `#![no_std]` POD header metadata for a verified `.npkg` v3 structural view.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgV3HeaderMetaCore {
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub verification_depth: u32,
    pub proof_table_off: u64,
    pub proof_table_len: u64,
    pub proof_table_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3HeaderMetaCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_hw(hw: &VerifiedNpkgV3HeaderLayoutWitness) -> Self {
        Self {
            layout: NpkgFatLayoutMode::from_is_fat_flag(hw.flags()),
            elf_kind: decode_npkg_v3_elf_kind_wire_core(hw.elf_kind_wire()),
            verification_depth: hw.verification_depth(),
            proof_table_off: hw.proof_table_off(),
            proof_table_len: hw.proof_table_len(),
            proof_table_blake3: hw.proof_table_blake3(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_inputs(&self, h: &RawNpkgBaseHeader) -> NpkgLmsSigningInputsV3 {
        NpkgLmsSigningInputsV3 {
            spec_id: h.spec_id,
            contract_id: h.contract_id,
            abi_id: h.abi_id,
            artifact_blake3: h.artifact_blake3,
            exec_text_blake3: h.exec_text_blake3,
            metadata_blake3: h.metadata_blake3,
            symtab_blake3: h.symtab_blake3,
            witness_blake3: h.witness_blake3,
            approval_blake3: h.approval_blake3,
            proof_table_blake3: self.proof_table_blake3,
            layout: self.layout,
            elf_kind: self.elf_kind,
            version: h.version,
            verification_depth: self.verification_depth,
        }
    }
}

pub type BuiltV3ProofEntry<'a> = (NpkgV3ProofEntryMeta<'a>, usize, usize);

/// Verify one `NPTB` entry and directly materialize [`NpkgV3ProofEntryMeta`] + target_root span.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, tr_s, tr_l)) => tr_s + tr_l <= pt@.len(),
                Err(_) => true,
            },
    )
)]
pub fn build_npkg_v3_proof_entry_core<'a>(
    pt: &'a [u8],
    et: &'a [u8],
    i: usize,
    g: &NpkgV3ProofEntryGeom,
    tl: usize,
    exec_off: u32,
    size_bytes: u32,
    isa_profile: NpkgCoreIsaProfile,
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
) -> Result<BuiltV3ProofEntry<'a>, NpkgV3ErrorKind> {
    let v = match verify_npkg_v3_proof_entry_slice_core(
        pt,
        et,
        i,
        g,
        tl,
        exec_off,
        size_bytes,
        contract_id,
        abi_id,
    ) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let rx_end = match v.rx_start.checked_add(v.rx_len) {
        Some(x) => x,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    let ns_end = match v.nld1_start.checked_add(v.nld1_len) {
        Some(x) => x,
        None => return Err(NpkgV3ErrorKind::StructuralInvalid),
    };
    if rx_end > et.len() || ns_end > pt.len() {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    Ok((
        NpkgV3ProofEntryMeta {
            symbol_index: i,
            isa_profile,
            spec_id: v.spec_id,
            contract_id: *contract_id,
            abi_id: *abi_id,
            artifact_blake3: v.artifact_blake3,
            nld1_blake3: v.nld1_blake3,
            stack_bound_bytes: g.stack_bound_bytes,
            verification_depth: g.verification_depth,
            nld1_slice: &pt[v.nld1_start..ns_end],
            rx_bytes: &et[v.rx_start..rx_end],
        },
        v.tr_start,
        v.tr_len,
    ))
}

/// Verify symtab arch dir, proof-table dir, and materialize ALL [`NpkgV3ProofEntryMeta`] + `target_root` spans.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            syms@.len() == sb@.len(),
            syms@.len() == isas@.len(),
            syms@.len() == ps@.len(),
            syms@.len() == old(gs)@.len(),
            syms@.len() == old(trl)@.len(),
            syms@.len() == old(out_meta)@.len(),
            syms@.len() == old(out_tr)@.len(),
    )
)]
pub fn verify_and_build_npkg_v3_proof_entries_core<'a>(
    et: &'a [u8],
    spn: &[NpkgV3SymExecSpan],
    ar: &[u32],
    pt: &'a [u8],
    syms: &[NpkgV3SymMetaInput],
    sb: &[u32],
    isas: &[u32],
    ps: &[NpkgCoreIsaProfile],
    h: &RawNpkgBaseHeader,
    gs: &mut [NpkgV3ProofEntryGeom],
    trl: &mut [usize],
    out_meta: &mut [NpkgV3ProofEntryMeta<'a>],
    out_tr: &mut [SliceSpan],
) -> Result<(), NpkgV3ErrorKind> {
    if let Err(e) = verify_npkg_v3_symtab_and_proof_dir_core(et, spn, ar, pt, sb, isas, gs, trl) {
        return Err(e);
    }
    let n = syms.len();
    if gs.len() != n || trl.len() != n {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == syms@.len(),
            n == ps@.len(),
            n == gs@.len(),
            n == trl@.len(),
            n == out_meta@.len(),
            n == out_tr@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (m, ts, tl) = match build_npkg_v3_proof_entry_core(
            pt,
            et,
            i,
            &gs[i],
            trl[i],
            syms[i].exec_off,
            syms[i].size_bytes,
            ps[i],
            &h.contract_id,
            &h.abi_id,
        ) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        out_meta[i] = m;
        out_tr[i] = (ts, tl);
        i = i + 1usize;
    }
    Ok(())
}

// ============================================================================
// Section 8: Targeted Re-Export Bundles (1-line imports for consumer modules)
// ============================================================================

pub mod store_pub {
    pub use super::{
        StoreCasEntryView, StoreDagErrorKind, StoreDepRecord, E_SECONDARY_CONTAINER_FORBIDDEN,
        STORE_CAS_CODE_DIGEST_DOMAIN, STORE_TABLE_DIGEST_DOMAIN,
    };
    pub use crate::store_link_core::{
        validate_store_dep_graph_acyclic, StoreDepCoreError, STORE_DEP_RECORD_BYTES,
        STORE_MAX_DEPS, STORE_MAX_ENTRIES,
    };
}

pub mod store_api {
    pub use super::{
        build_store_cas_node_core as build_node, check_hotswap_deps_survive_core as deps_survive,
        compute_store_cas_code_blake3_core as code_b3, compute_store_table_blake3_core as tbl_b3,
        decode_ndep_table_into as ndep_dec, encode_ndep_table_into as ndep_enc,
        ndep_encoded_len_core as ndep_len, verify_store_base_region_register_core as reg_slot,
        verify_store_base_region_swap_core as swap_slot, verify_store_cas_hotswap_core as hotswap,
        verify_store_cas_node_pins_core as pins,
        verify_store_cas_subtype_hotswap_core as subtype_swap,
        verify_store_single_container_magic_core as magic_ok, BuiltStoreCasNodeCore,
        StoreCasEntryInput as EntryInp, StoreTableSlotDigestInput as SlotInp,
        VerifiedStoreCasDagWitness as StoreWit, ZERO_STORE_DEP_REC as ZDEP,
        ZERO_STORE_ENTRY_REC as ZREC, ZERO_STORE_ENTRY_VIEW as ZVIEW,
    };
    pub use crate::store_link_core::{StoreBaseRegion as Reg, StoreDagCoreError as CoreErr};
}

pub mod lms_pub {
    pub use super::{
        LmsTreeHeight, E_HSS_BAD_LEVELS, E_HSS_BAD_NSP, E_HSS_BAD_PUBKEY_LEN, E_HSS_BAD_SIG_LEN,
        E_HSS_HEIGHT_MISMATCH, E_LMS_BAD_HEX, E_LMS_BAD_PUBKEY_LEN, E_LMS_BAD_PUBKEY_TYPE,
        E_LMS_BAD_SIG_LEN, E_LMS_BAD_SIG_TYPE, E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF,
        E_LMS_ROOT_MISMATCH, HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H10,
        HSS_DOSSIER_APPROVAL_SIGNATURE_KIND_H5, HSS_L2_H10_ALGORITHM_LABEL,
        HSS_L2_H5_ALGORITHM_LABEL, LMS_APPROVAL_SIGNING_DOMAIN,
        LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_H10_ALGORITHM_LABEL, LMS_RECEIPT_SIGNING_DOMAIN,
        LMS_SPEC_MANIFEST_DOMAIN,
    };
    pub use crate::pqc_lms_core::{
        keccak_f1600, sha3_384, sha3_512, shake256, shake256_32, HSS_L2_H10_SIGNATURE_BYTES,
        HSS_L2_H5_SIGNATURE_BYTES, HSS_L2_LEVELS, HSS_L2_NSP, HSS_PUBKEY_BYTES, LMOTS_N, LMOTS_P,
        LMS_H10_MAX_LEAVES, LMS_H10_SIGNATURE_BYTES, LMS_H10_TREE_HEIGHT, LMS_MAX_LEAVES,
        LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H10, LMS_SIG_PREFIX_BYTES, LMS_TREE_HEIGHT,
    };
}

pub mod lms_api {
    pub use super::{
        approval_signing_message_len_core as appr_len, decode_hex_into as hex_dec,
        encode_approval_signing_message_into as appr_msg, encode_hex_16 as hex16,
        encode_hex_32 as hex32_arr, encode_hex_into as hex_enc,
        encode_hss_pubkey_wire_core as hpk_enc, encode_hss_sig_core_into as hsig_enc,
        encode_lms_pubkey_wire_core as pk_enc, encode_lms_sig_core_into as sig_enc,
        encode_receipt_signing_message_core as rcpt_msg,
        encode_spec_manifest_signing_message_core as spec_msg,
        format_hss_witness_hex_core as hss_hex, format_lms_witness_hex_core as lms_hex,
        is_dev_ci_hss_pubkey_core as dev_hss, is_dev_ci_lms_pubkey_core as dev_lms,
        map_pqc_lms_core_error_code as err_code, parse_hss_pk_core as hpk_parse,
        parse_hss_sig_parts_core as hsig_parse, parse_lms_sig_core as sig_parse,
        validate_hss_sig_splits_core as hss_splits, verify_hss_l2_envelope_core as hss_ok,
        verify_hss_parsed_core as hss_parsed_ok, verify_hss_parts_heights_core as hss_heights,
        verify_lms_envelope_core as lms_ok, verify_lms_parsed_core as lms_parsed_ok, HssHexBundle,
        LmsHexBundle, LmsPkCore, LmsSigCore, VerifiedLmsEnvelopeWitness as LmsWit,
    };
    pub use crate::pqc_lms_core::PqcLmsCoreError as Ce;
}

pub mod delta_api {
    pub use super::{
        compute_nld1_payload_blake3_core as pay_b3, decode_nld1_name_chain_core as name_chain,
        verify_and_hash_base_profile_allowlist_core as allowlist_ok,
        DecodedSimpleDeclTail as SimpleTail, Nld1StreamDecoder as Dec,
        VerifiedBinaryDeltaDecodeWitness as DeltaWit,
    };
    pub use crate::tcb_parsers::binary_delta_table_core::{
        admit_delta_profile_index as al_admit, parse_producer_lean_version_strict as ver_parse,
        producer_version_ge as ver_ge, validate_base_profile_allowlist_len as al_len,
        validate_pinned_base_profile as prof_ok, validate_sem_profile_id as spid_ok,
        verify_producer_lean_version as ver_ok, BaseProfileAllowlistEntryDesc as Desc,
        BinaryDeltaHeader as Hdr, BinaryDeltaTableCoreError as CErr, DecodedNld1ExprEntry as De,
        DeltaLevel as Dl, DeltaNameEntry as Dn, VerifiedProducerLeanVersionWitness as VerWit,
        E_DELTA_DUPLICATE_DECL as E_DUP, E_DELTA_ENCODE_FAILED as E_ENC,
        E_DELTA_INVALID_UTF8 as E_UTF8, MAX_DELTA_RECURSION_DEPTH as MAX_DEPTH,
        MAX_DELTA_WIRE_BYTES as MAX_WIRE, MIN_PRODUCER_LEAN_MAJOR as MIN_MAJ,
        MIN_PRODUCER_LEAN_MINOR as MIN_MIN, MIN_PRODUCER_LEAN_PATCH as MIN_PAT,
        NLD1_BASE_CLOSURE_DIGEST_DOMAIN as DOM_BASE,
    };
}

pub mod npkg_v3_pub {
    pub use super::{NpkgExecArch, NpkgLmsSigningInputsV3};
}

pub mod npkg_v3_api {
    pub use super::{
        build_and_sort_npkg_v3_sym_spans_core as build_spn,
        build_npkg_v3_proof_entry_core as pe_build, decode_npkg_v3_elf_kind_wire_core as elf_kind,
        encode_npkg_lms_signing_message_v3_core as lms_v3_msg,
        nfat_entry_err_kind_core as nfat_err, npkg_v3_is_code_non_empty_name_core as is_cne,
        npkg_v3_keyless_pins_unauthenticated_core as keyless_unauth,
        npkg_v3_seal_permit_matches_staged_core as permit_match,
        verify_and_build_npkg_v3_proof_entries_core as build_pes,
        verify_npkg_v3_auth_hss_core as auth_hss,
        verify_npkg_v3_auth_hss_parsed_core as auth_hss_p,
        verify_npkg_v3_auth_keyless_core as auth_keyless, verify_npkg_v3_auth_lms_core as auth_lms,
        verify_npkg_v3_auth_lms_parsed_core as auth_lms_p,
        verify_npkg_v3_code_bound_cardinality_core as cb_card,
        verify_npkg_v3_nfat_slice_binding_core as nfat_bind,
        verify_npkg_v3_policy_bundle_core as pol_ok,
        verify_npkg_v3_proof_entry_slice_core as pe_ok,
        verify_npkg_v3_replay_post_core as rep_post,
        verify_npkg_v3_replay_preconditions_core as rep_pre,
        verify_npkg_v3_single_container_magic_core as magic_ok,
        verify_npkg_v3_single_isa_binding_core as single_bind,
        verify_npkg_v3_symbol_witness_core as sym_wit,
        verify_npkg_v3_symtab_and_proof_dir_core as sym_pt_ok, NpkgExecArch as Arch,
        NpkgV3EntryDigests as Dig, NpkgV3HeaderMetaCore as HdrMeta, NpkgV3ProofEntryMeta as PeMeta,
        NpkgV3SymMetaInput as SymInp, VerifiedV3ProofEntryCore, ZERO_PROOF_ENTRY_META as ZPE,
        ZERO_SYM_EXEC_SPAN as ZSPAN,
    };
    pub use crate::npkg_header_core::{NpkgV3CoreError as CoreErr, NPKG_V3_HEADER_SIZE as HDR_SZ};
    pub use crate::ouroboros_binding_core::{
        GenesisCodeBoundWitness as Gw, OuroborosBindingError as ObErr,
    };
    pub use crate::tcb_parsers::npkg_res_cli_core::{
        NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek, NpkgFatLayoutMode as Lay,
        RawNpkgBaseHeader as RawHdr,
    };
    pub use crate::tcb_parsers::npkg_v3_parse_core::{
        check_npkg_v3_arch_presence as arch_has, copy_npkg_v3_arch_exec_image as arch_cp,
        map_delta_replay_error_code as map_dr, map_npkg_v3_core_error as map_core,
        map_ouroboros_binding_error as map_ob, reject_legacy_v1_v2_npkg as no_v12,
        verify_default_spec_verified_mode as def_mode, verify_npkg_v3_custody as cust,
        verify_npkg_v3_header_and_sections_from_bytes as hdr_sec,
        verify_npkg_v3_host_staged_seal_plan as seal_plan,
        verify_npkg_v3_pre_admit_flags as pre_admit,
        verify_npkg_v3_replay_receipt_counts as rep_cnt, verify_seal_permit_provenance as prov_ok,
        verify_sealed_rx_len_and_digest as sealed_ok, NpkgV3ErrorKind as K, NpkgV3PolicyMode as Pm,
        NpkgV3SymExecSpan as Span, ProofSemanticsClass as SemCls, ReleaseAdmissionMode as RelMode,
        ReleaseKeyCustodyProfile as Rk, SealPermitProvenance as Pv,
        VerifiedNpkgV3PolicyBindingWitness as PolWit, NPKG_V3_PROOF_ENTRY_GEOM_ZERO as GZ,
    };
    pub use crate::wx_hotswap_core::{WxHotswapError as WxErr, WxPageSlot as WxSlot};
}
