//! Verus-verified `#![no_std]` `.npkg` v1/v2 Container Layout, Resource-Bound Arithmetic &
//! Dominance, and Standalone `noble-witness-check` CLI/Receipt Policy Core (`noble-pcc-elf-core`).
//!
//! Shifts the pure `#![no_std]` TCB logic of `noble-verify-core::npkg_core`,
//! `noble-verify-core::resource_bound`, and `noble-witness-check` left into Verus SMT proofs
//! (`--no-cheating`):
//! - `.npkg` v1/v2 512-byte fixed header parsing, format/flag/ELF-kind decoding, 6/7-section
//!   bounds + sorted non-overlap + zero inter-section/trailing gap verification, constant-time
//!   BLAKE3 header/section/artifact parity, NUL-padded UTF-8 symbol-table entry & ISA profile
//!   verification, NFAT multi-ISA directory/slice/BLAKE3/RISC-V ELF64 verification, keyless
//!   BLAKE3 pin checking, and canonical LMS v1/v2 signing-message serialization
//!   ([`verify_npkg_v1_v2_container_core`] -> [`VerifiedNpkgContainerWitness`]).
//! - Resource-bound parameter range & domain validation, placeholder sentinel refusal (`u64::MAX`),
//!   depth-bounded checked `u64` / `Affine2` arithmetic, strict JSON operator/key/u64 parsing,
//!   bound comparison preconditions & order classification, domain probe & affine crossing-point
//!   synthesis, polynomial `u128` overflow-checked arithmetic, and canonical BLAKE3 bound digesting
//!   ([`verify_proven_bound_core`] -> [`VerifiedResourceBoundWitness`]).
//! - Standalone `noble-witness-check` receipt schema classification, wrapper recheck triple-kernel
//!   8 MiB `nanoda_bin` + `con-ron` + toolchain-pin quorum enforcement, strict lowercase 64-hex
//!   decoding, permitted Lean axiom filtering, manifest source/base closure binding, CLI required
//!   flag & bounded-read gates, and self-disclosure invariant checking
//!   ([`verify_witness_receipt_and_cli_policy_core`] -> [`VerifiedWitnessCliPolicyWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or `#[cfg_attr(verus_keep_ghost, verus_verify)]`
//! — zero `assume`/`admit`/`external_body`, zero `unsafe`, zero `#[allow]`, zero `..` wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::admission_core::{checked_bound_add_u64, checked_bound_mul_u64, AdmissionCoreError};
use crate::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use crate::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le, validate_isa_code_slice, TargetIsa,
};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{spec_u32_le, spec_u64_le};
use crate::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatCoreError, NfatSliceEntry, MAX_NFAT_SLICES, NFAT_HEADER_BYTES, NFAT_RECORD_BYTES,
    NFAT_SLICE_ALIGN_8,
};
use crate::npkg_header_core::{
    validate_npkg_file_sections_disjoint, validate_npkg_header_geometry, NpkgHeaderCoreError,
};
use crate::npkg_v3_seal_core::verify_npkg_v3_symbol_in_exec_bounds;
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;
use crate::tcb_parsers::strict_json_core::{
    check_json_depth, parse_strict_u64_decimal, scan_json_int_token, scan_json_string_end,
    skip_json_ws, validate_strict_json_document,
};

// ============================================================================
// Part A Constants: `.npkg` v1/v2 Container & NFAT Format
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAGIC: [u8; 8] = [
    0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAGIC_V2: [u8; 8] = [
    0x4eu8, 0x50u8, 0x4bu8, 0x47u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_PAYLOAD_MAGIC: [u8; 8] = [
    0x4eu8, 0x46u8, 0x41u8, 0x54u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_ELF_MAGIC: [u8; 4] = [0x7fu8, 0x45u8, 0x4cu8, 0x46u8];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_VERSION: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_VERSION_V2: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_SYMBOLS: u32 = 4096u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_HAS_EXEC_TEXT: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_HAS_WITNESS: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_HAS_APPROVAL: u32 = 4u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_ELF_EXEC: u32 = 8u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_ELF_DYN: u32 = 16u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_FLAG_FAT_MULTI_ISA: u32 = 32u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_KNOWN_FLAGS_MASK: u32 = 0x3fu32;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_HEADER_SIZE: usize = 512usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_HEADER_HASH_COVERED: usize = 480usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_SYM_NAME_MAX: usize = 64usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_SYM_ISA_MAX: usize = 48usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_ISA_SLICES: usize = 16usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_PAYLOAD_HEADER_SIZE: usize = 16usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NFAT_SLICE_RECORD_SIZE: usize = 64usize;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_PAGE_SIZE: u64 = 4096u64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_METADATA_BYTES: u64 = 16u64 * 1024u64 * 1024u64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_MAX_FILE_BYTES: u64 = 256u64 * 1024u64 * 1024u64;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_SIGNING_DOMAIN: &'static str = "noble-lms-npkg/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_SIGNING_DOMAIN_V2: &'static str = "noble-lms-npkg/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_DOMAIN_V1_BYTES: [u8; 17] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x6eu8, 0x70u8,
    0x6bu8, 0x67u8, 0x2fu8, 0x76u8, 0x31u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_DOMAIN_V2_BYTES: [u8; 17] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x6eu8, 0x70u8,
    0x6bu8, 0x67u8, 0x2fu8, 0x76u8, 0x32u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_MSG_V1_LEN: usize = 283usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NPKG_LMS_MSG_V2_LEN: usize = 321usize;

// ============================================================================
// Part B Constants: Resource-Bound Arithmetic & Dominance
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROVEN_BOUND_DIGEST_DOMAIN: &'static str = "noble-proven-bound-digest/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BOUND_EXPR_DEPTH: usize = 32usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BOUND_POLY_TERMS: usize = 128usize;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_PLACEHOLDER_FORBIDDEN: &'static str = "E_BOUND_PLACEHOLDER_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_OVERFLOW: &'static str = "E_BOUND_OVERFLOW";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_UNIT_MISMATCH: &'static str = "E_BOUND_UNIT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_ACCOUNTING_UNIT_MISMATCH: &'static str = "E_BOUND_ACCOUNTING_UNIT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_UNKNOWN_VAR: &'static str = "E_BOUND_UNKNOWN_VAR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_EMPTY_DOMAIN: &'static str = "E_BOUND_EMPTY_DOMAIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_INVALID_DOMAIN: &'static str = "E_BOUND_INVALID_DOMAIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_OUT_OF_DOMAIN: &'static str = "E_BOUND_OUT_OF_DOMAIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_UNDECLARED_VAR: &'static str = "E_BOUND_UNDECLARED_VAR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_DOMAIN_MISMATCH: &'static str = "E_BOUND_DOMAIN_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_ACCOUNTING_MISMATCH: &'static str = "E_BOUND_ACCOUNTING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_MISSING_THEOREM_REF: &'static str = "E_BOUND_MISSING_THEOREM_REF";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_MAX_DEPTH: &'static str = "E_BOUND_MAX_DEPTH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOUND_JSON_INVALID: &'static str = "E_BOUND_JSON_INVALID";

// ============================================================================
// Part C Constants: Standalone Witness-Check CLI & Receipt Policy
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SELF_DISCLOSURE_SCHEMA: &'static str = "noble-witness-check-self-disclosure/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OFFLINE_STRUCTURAL_MODE: &'static str = "offline_structural_check_only";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OFFLINE_FORMAT_VALIDATED_STATUS: &'static str = "format_validated_unreplayed";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_DAG_UNREPLAYED_MODE: &'static str = "export_dag_checked_unreplayed";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TRIPLE_KERNEL_LIVE_REPLAYED_MODE: &'static str = "triple_kernel_live_replayed";

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_RELEASE_RECEIPT_SCHEMA: &'static str = "noble-pcc-release-receipt/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_LMS_ENVELOPE_SCHEMA: &'static str = "noble-pcc-lms-signed-receipt-envelope/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_WRAPPER_STORE_WORLD_SCHEMA: &'static str = "noble-pcc-store-world-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_WRAPPER_REGALLOC_SCHEMA: &'static str = "noble-pcc-store-world-regalloc-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_WRAPPER_LEAF_SCHEMA: &'static str = "noble-pcc-leaf-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_WRAPPER_LINKED_SCHEMA: &'static str = "noble-pcc-linked-verify/v1";

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: [&'static str; 4] = [
    WC_WRAPPER_STORE_WORLD_SCHEMA,
    WC_WRAPPER_REGALLOC_SCHEMA,
    WC_WRAPPER_LEAF_SCHEMA,
    WC_WRAPPER_LINKED_SCHEMA,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_CRATE_NAME: &'static str = "noble-witness-check";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_NANODA_STACK_BYTES: u64 = 8_388_608u64;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_ALLOWED_DEPENDENCIES: [&'static str; 7] = [
    "noble-pcc",
    "noble-pcc-elf-core",
    "noble-ssa-ast",
    "noble-verify-core",
    "blake3",
    "serde",
    "serde_json",
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_FORBIDDEN_DEPENDENCIES: [&'static str; 4] = [
    "noble-lower",
    "noble-research",
    "noble-pcc-legacy",
    "noble-embed",
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_VERIFY_LMS_MANIFEST_FLAGS: [&'static str; 2] = ["--manifest", "--lms-pubkey-hex"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WC_VERIFY_RECEIPT_FLAGS: [&'static str; 5] = [
    "--receipt",
    "--manifest",
    "--lms-pubkey-hex",
    "--expected-claim-id",
    "--expected-artifact-blake3",
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_DUPLICATE_JSON_KEY: &'static str = "E_WITNESS_DUPLICATE_JSON_KEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_INVALID_HEX: &'static str = "E_WITNESS_INVALID_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_INVALID_JSON: &'static str = "E_WITNESS_INVALID_JSON";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_PARSE: &'static str = "E_WITNESS_RECEIPT_PARSE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_MISSING_LMS_PUBKEY: &'static str = "E_WITNESS_MISSING_LMS_PUBKEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_STATUS: &'static str = "E_WITNESS_RECEIPT_STATUS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_KERNEL_FAILED: &'static str = "E_WITNESS_KERNEL_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_CON_RON_REQUIRED: &'static str = "E_WITNESS_CON_RON_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_MISMATCH: &'static str = "E_WITNESS_RECEIPT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_MANIFEST_CLOSURE_MISMATCH: &'static str = "E_WITNESS_MANIFEST_CLOSURE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_SCHEMA: &'static str = "E_RELEASE_RECEIPT_SCHEMA";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_TRUST_MODEL: &'static str = "E_RELEASE_RECEIPT_TRUST_MODEL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_STACK_LIMIT: &'static str = "E_RELEASE_RECEIPT_STACK_LIMIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_TOOLCHAIN_PIN: &'static str = "E_RELEASE_RECEIPT_TOOLCHAIN_PIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_RECEIPT_FORBIDDEN_AXIOM: &'static str = "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_USAGE: &'static str = "E_USAGE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WC_IO: &'static str = "E_IO";

// ============================================================================
// Part A Types: `.npkg` v1/v2 Enums, Base Header, LMS Inputs & Spans
// ============================================================================

/// Closed error-kind taxonomy for `.npkg` v1/v2 structural and pin verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgCoreErrorKind {
    TooShort,
    TooLarge,
    BadMagic,
    BadVersion,
    UnknownFlags,
    NonZeroReserved,
    FlagMismatch,
    LengthMismatch,
    HeaderHashMismatch,
    BadSymtab,
    SectionOob,
    Unaligned,
    Overlap,
    PaddingTamper,
    SectionHashMismatch,
    ArtifactHashMismatch,
    BadSymbol,
    SymbolForged,
    DuplicateSymbol,
    UnknownIsa,
    InvalidFat,
    DuplicateIsaProfile,
    SliceHashMismatch,
    SpecIdMismatch,
    ExecTextHashMismatch,
    LmsSignatureInvalid,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgCoreErrorKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code(self) -> &'static str {
        match self {
            NpkgCoreErrorKind::TooShort => "E_NPKG_CORE_TOO_SHORT",
            NpkgCoreErrorKind::TooLarge => "E_NPKG_CORE_TOO_LARGE",
            NpkgCoreErrorKind::BadMagic => "E_NPKG_CORE_BAD_MAGIC",
            NpkgCoreErrorKind::BadVersion => "E_NPKG_CORE_BAD_VERSION",
            NpkgCoreErrorKind::UnknownFlags => "E_NPKG_CORE_UNKNOWN_FLAGS",
            NpkgCoreErrorKind::NonZeroReserved => "E_NPKG_CORE_NONZERO_RESERVED",
            NpkgCoreErrorKind::FlagMismatch => "E_NPKG_CORE_FLAG_MISMATCH",
            NpkgCoreErrorKind::LengthMismatch => "E_NPKG_CORE_LENGTH_MISMATCH",
            NpkgCoreErrorKind::HeaderHashMismatch => "E_NPKG_CORE_HEADER_HASH_MISMATCH",
            NpkgCoreErrorKind::BadSymtab => "E_NPKG_CORE_BAD_SYMTAB",
            NpkgCoreErrorKind::SectionOob => "E_NPKG_CORE_SECTION_OOB",
            NpkgCoreErrorKind::Unaligned => "E_NPKG_CORE_UNALIGNED",
            NpkgCoreErrorKind::Overlap => "E_NPKG_CORE_OVERLAP",
            NpkgCoreErrorKind::PaddingTamper => "E_NPKG_CORE_PADDING_TAMPER",
            NpkgCoreErrorKind::SectionHashMismatch => "E_NPKG_CORE_SECTION_HASH_MISMATCH",
            NpkgCoreErrorKind::ArtifactHashMismatch => "E_NPKG_CORE_ARTIFACT_HASH_MISMATCH",
            NpkgCoreErrorKind::BadSymbol => "E_NPKG_CORE_BAD_SYMBOL",
            NpkgCoreErrorKind::SymbolForged => "E_NPKG_CORE_SYMBOL_FORGED",
            NpkgCoreErrorKind::DuplicateSymbol => "E_NPKG_CORE_DUPLICATE_SYMBOL",
            NpkgCoreErrorKind::UnknownIsa => "E_NPKG_CORE_UNKNOWN_ISA",
            NpkgCoreErrorKind::InvalidFat => "E_NPKG_CORE_INVALID_FAT",
            NpkgCoreErrorKind::DuplicateIsaProfile => "E_NPKG_CORE_DUPLICATE_ISA_PROFILE",
            NpkgCoreErrorKind::SliceHashMismatch => "E_NPKG_CORE_SLICE_HASH_MISMATCH",
            NpkgCoreErrorKind::SpecIdMismatch => "E_NPKG_CORE_SPEC_ID_MISMATCH",
            NpkgCoreErrorKind::ExecTextHashMismatch => "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH",
            NpkgCoreErrorKind::LmsSignatureInvalid => "E_NPKG_CORE_LMS_SIGNATURE_INVALID",
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgContainerFormat {
    SingleIsaV1,
    FatMultiIsaV1,
    FatMultiIsaV2,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgFatLayoutMode {
    SingleIsa = 0,
    FatMultiIsa = 1,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgElfKind {
    Exec = 0,
    Dyn = 1,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgContainerFormat {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures (self == NpkgContainerFormat::SingleIsaV1) <==> (res == NpkgFatLayoutMode::SingleIsa))
    )]
    pub const fn layout_mode(self) -> NpkgFatLayoutMode {
        match self {
            NpkgContainerFormat::SingleIsaV1 => NpkgFatLayoutMode::SingleIsa,
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                NpkgFatLayoutMode::FatMultiIsa
            }
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res <==> (self != NpkgContainerFormat::SingleIsaV1))
    )]
    pub const fn is_fat_multi_isa(self) -> bool {
        match self {
            NpkgContainerFormat::SingleIsaV1 => false,
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => true,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgFatLayoutMode {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (if self == NpkgFatLayoutMode::SingleIsa { 0u8 } else { 1u8 }))
    )]
    pub const fn wire_byte(self) -> u8 {
        match self {
            NpkgFatLayoutMode::SingleIsa => 0u8,
            NpkgFatLayoutMode::FatMultiIsa => 1u8,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_is_fat_flag(f: u32) -> Self {
        if (f & NPKG_FLAG_FAT_MULTI_ISA) != 0u32 {
            NpkgFatLayoutMode::FatMultiIsa
        } else {
            NpkgFatLayoutMode::SingleIsa
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgElfKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (if self == NpkgElfKind::Exec { 0u8 } else { 1u8 }))
    )]
    pub const fn wire_byte(self) -> u8 {
        match self {
            NpkgElfKind::Exec => 0u8,
            NpkgElfKind::Dyn => 1u8,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgCoreIsaProfile {
    X86_64Avx512Vl = 1,
    X86_64Avx2 = 2,
    X86_64Baseline = 3,
    Aarch64Neon = 4,
    Wasm32 = 5,
    Riscv64 = 6,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgCoreIsaProfile {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            NpkgCoreIsaProfile::X86_64Avx512Vl => "x86_64-avx512vl",
            NpkgCoreIsaProfile::X86_64Avx2 => "x86_64-avx2",
            NpkgCoreIsaProfile::X86_64Baseline => "x86_64-baseline",
            NpkgCoreIsaProfile::Aarch64Neon => "aarch64-neon",
            NpkgCoreIsaProfile::Wasm32 => "wasm32",
            NpkgCoreIsaProfile::Riscv64 => "riscv64",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures 1u32 <= res && res <= 6u32)
    )]
    pub const fn wire_id(self) -> u32 {
        match self {
            NpkgCoreIsaProfile::X86_64Avx512Vl => 1u32,
            NpkgCoreIsaProfile::X86_64Avx2 => 2u32,
            NpkgCoreIsaProfile::X86_64Baseline => 3u32,
            NpkgCoreIsaProfile::Aarch64Neon => 4u32,
            NpkgCoreIsaProfile::Wasm32 => 5u32,
            NpkgCoreIsaProfile::Riscv64 => 6u32,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_wire_id(id: u32) -> Option<Self> {
        match id {
            1u32 => Some(NpkgCoreIsaProfile::X86_64Avx512Vl),
            2u32 => Some(NpkgCoreIsaProfile::X86_64Avx2),
            3u32 => Some(NpkgCoreIsaProfile::X86_64Baseline),
            4u32 => Some(NpkgCoreIsaProfile::Aarch64Neon),
            5u32 => Some(NpkgCoreIsaProfile::Wasm32),
            6u32 => Some(NpkgCoreIsaProfile::Riscv64),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict(raw: &str) -> Option<Self> {
        parse_isa_strict_bytes(raw.as_bytes())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_relaxed(raw: &str) -> Option<Self> {
        parse_isa_relaxed_bytes(raw.as_bytes())
    }
}

/// Complete parsed 512-byte `.npkg` base header (POD, zero heap).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RawNpkgBaseHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub symtab_off: u64,
    pub symtab_count: u32,
    pub symtab_entry_size: u32,
    pub metadata_off: u64,
    pub metadata_len: u64,
    pub payload_off: u64,
    pub payload_len: u64,
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub witness_off: u64,
    pub witness_len: u64,
    pub approval_off: u64,
    pub approval_len: u64,
    pub total_file_len: u64,
    pub reserved_zero: u64,
    pub symtab_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub payload_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub slot_448: [u8; 32],
    pub header_blake3: [u8; 32],
}

/// Canonical `.npkg` v1 LMS signing message inputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
}

/// Canonical `.npkg` v2 LMS signing message inputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV2 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub version: u32,
}

/// Validated byte span `[off, off + len)` within a container buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgSectionSpan {
    pub off: usize,
    pub len: usize,
}

/// Verified `.npkg` symbol-table entry metadata (lengths indexing into entry bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedSymEntryCore {
    pub name_len: usize,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_len: usize,
    pub isa_profile: Option<NpkgCoreIsaProfile>,
}

/// Verified `NFAT` slice directory entry with verified payload span and BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedNfatEntryCore {
    pub isa_profile: NpkgCoreIsaProfile,
    pub payload_offset: u64,
    pub payload_size_bytes: u64,
    pub artifact_blake3: [u8; 32],
    pub slice_off: usize,
    pub slice_len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNfatEntryCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            payload_offset: 0u64,
            payload_size_bytes: 0u64,
            artifact_blake3: [0u8; 32],
            slice_off: 0usize,
            slice_len: 0usize,
        }
    }
}

// ============================================================================
// Part B Types: Resource-Bound Core Types
// ============================================================================

/// Closed bound-order classification enum.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundOrderKindCore {
    EqualOnDomain,
    LhsStrictlyTighter,
    RhsStrictlyTighter,
    IncomparableCrossing,
}

/// Closed `BoundExpr` canonical JSON operator discriminant.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundJsonOpCore {
    Const,
    Var,
    Linear,
    Affine2,
    Add,
    Mul,
    Max,
    Sum,
}

/// Mutable POD tracker for pairwise bound-evaluation comparisons across sample points.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundComparisonTrackerCore {
    pub has_lhs: bool,
    pub first_lhs_idx: usize,
    pub lhs_at_first: u64,
    pub rhs_at_first: u64,
    pub has_rhs: bool,
    pub first_rhs_idx: usize,
    pub lhs_at_second: u64,
    pub rhs_at_second: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BoundComparisonTrackerCore {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            has_lhs: false,
            first_lhs_idx: 0usize,
            lhs_at_first: 0u64,
            rhs_at_first: 0u64,
            has_rhs: false,
            first_rhs_idx: 0usize,
            lhs_at_second: 0u64,
            rhs_at_second: 0u64,
        }
    }
}

// ============================================================================
// Part C Types: Standalone Witness-Check CLI & Receipt Policy Types
// ============================================================================

/// Closed receipt schema classification for `noble-witness-check verify-receipt`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptSchemaKindCore {
    DirectReleaseReceipt,
    LmsSignedReceiptEnvelope,
    WrapperReceipt,
}

/// Closed standalone CLI subcommand tag verified by [`check_witness_cli_required_flags_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessCliSubcommandCore {
    VerifyLmsManifest,
    VerifyReceipt,
}

/// POD policy input for wrapper receipt `independent_kernel_recheck` verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapperRecheckPolicyInput {
    pub status_verified: bool,
    pub verified_flag: bool,
    pub trust_model_matches: bool,
    pub nanoda_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed_is_true: bool,
    pub leanexport_pin_matches: bool,
    pub nanoda_pin_matches: bool,
    pub leanchecker_pin_matches: bool,
    pub recheck_axioms_permitted: bool,
    pub export_blake3_matches: bool,
    pub axioms_match_receipt: bool,
}

/// POD policy input for receipt + manifest-closure verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptPolicyInput {
    pub schema_kind: ReceiptSchemaKindCore,
    pub receipt_axioms_permitted: bool,
    pub has_expected_artifact_pin: bool,
    pub has_expected_claim_pin: bool,
    pub has_lms_envelope: bool,
    pub has_manifest_binding: bool,
    pub manifest_source_closure_matches: bool,
    pub is_option_b_verified_export: bool,
    pub manifest_base_closure_matches: bool,
}

// ============================================================================
// 3 Non-Forgeable Private-Field Sealed Witnesses (+6 compile_fail,E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_v1_v2_container_core`].
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`, zero `Copy`,
/// and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::{
///     NpkgContainerFormat, NpkgElfKind, NpkgFatLayoutMode, NpkgSectionSpan,
///     VerifiedNpkgContainerWitness,
/// };
/// let _forged = VerifiedNpkgContainerWitness {
///     format: NpkgContainerFormat::SingleIsaV1,
///     layout: NpkgFatLayoutMode::SingleIsa,
///     elf_kind: NpkgElfKind::Dyn,
///     total_file_len: 512,
///     symtab_count: 1,
///     nfat_slice_count: 0,
///     spans: [NpkgSectionSpan { off: 0, len: 0 }; 7],
///     header_digest_verified: true,
///     zero_gaps_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::VerifiedNpkgContainerWitness;
/// fn leak(w: VerifiedNpkgContainerWitness) -> bool {
///     let VerifiedNpkgContainerWitness {
///         format: _,
///         layout: _,
///         elf_kind: _,
///         total_file_len: _,
///         symtab_count: _,
///         nfat_slice_count: _,
///         spans: _,
///         header_digest_verified,
///         zero_gaps_verified: _,
///     } = w;
///     header_digest_verified
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgContainerWitness {
    format: NpkgContainerFormat,
    layout: NpkgFatLayoutMode,
    elf_kind: NpkgElfKind,
    total_file_len: u64,
    symtab_count: u32,
    nfat_slice_count: usize,
    spans: [NpkgSectionSpan; 7],
    header_digest_verified: bool,
    zero_gaps_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgContainerWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_format(*self))
    )]
    pub const fn format(&self) -> NpkgContainerFormat {
        self.format
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_layout(*self))
    )]
    pub const fn layout(&self) -> NpkgFatLayoutMode {
        self.layout
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_elf_kind(*self))
    )]
    pub const fn elf_kind(&self) -> NpkgElfKind {
        self.elf_kind
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_total_file_len(*self))
    )]
    pub const fn total_file_len(&self) -> u64 {
        self.total_file_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_symtab_count(*self))
    )]
    pub const fn symtab_count(&self) -> u32 {
        self.symtab_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_nfat_slice_count(*self))
    )]
    pub const fn nfat_slice_count(&self) -> usize {
        self.nfat_slice_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_spans(*self))
    )]
    pub const fn section_spans(&self) -> [NpkgSectionSpan; 7] {
        self.spans
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_header_digest_verified(*self))
    )]
    pub const fn header_digest_verified(&self) -> bool {
        self.header_digest_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_npkg_wit_zero_gaps_verified(*self))
    )]
    pub const fn zero_gaps_verified(&self) -> bool {
        self.zero_gaps_verified
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_proven_bound_core`].
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`, zero `Copy`,
/// and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness;
/// let _forged = VerifiedResourceBoundWitness {
///     unit_code: 0,
///     accounting_rule_code: 0,
///     domain_param_count: 1,
///     max_expr_depth: 1,
///     theorem_ref_non_empty: true,
///     no_placeholder_verified: true,
///     vars_declared_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::VerifiedResourceBoundWitness;
/// fn leak(w: VerifiedResourceBoundWitness) -> bool {
///     let VerifiedResourceBoundWitness {
///         unit_code: _,
///         accounting_rule_code: _,
///         domain_param_count: _,
///         max_expr_depth: _,
///         theorem_ref_non_empty,
///         no_placeholder_verified: _,
///         vars_declared_verified: _,
///     } = w;
///     theorem_ref_non_empty
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedResourceBoundWitness {
    unit_code: u8,
    accounting_rule_code: u8,
    domain_param_count: usize,
    max_expr_depth: usize,
    theorem_ref_non_empty: bool,
    no_placeholder_verified: bool,
    vars_declared_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedResourceBoundWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_unit_code(*self))
    )]
    pub const fn unit_code(&self) -> u8 {
        self.unit_code
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_accounting_rule_code(*self))
    )]
    pub const fn accounting_rule_code(&self) -> u8 {
        self.accounting_rule_code
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_domain_param_count(*self))
    )]
    pub const fn domain_param_count(&self) -> usize {
        self.domain_param_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_max_expr_depth(*self))
    )]
    pub const fn max_expr_depth(&self) -> usize {
        self.max_expr_depth
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_theorem_ref_non_empty(*self))
    )]
    pub const fn theorem_ref_non_empty(&self) -> bool {
        self.theorem_ref_non_empty
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_no_placeholder_verified(*self))
    )]
    pub const fn no_placeholder_verified(&self) -> bool {
        self.no_placeholder_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_res_wit_vars_declared_verified(*self))
    )]
    pub const fn vars_declared_verified(&self) -> bool {
        self.vars_declared_verified
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_witness_receipt_and_cli_policy_core`].
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Clone`, zero `Copy`,
/// and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::{
///     ReceiptSchemaKindCore, VerifiedWitnessCliPolicyWitness,
/// };
/// let _forged = VerifiedWitnessCliPolicyWitness {
///     schema_kind: ReceiptSchemaKindCore::DirectReleaseReceipt,
///     all_expected_pins_supplied: true,
///     lms_envelope_required: false,
///     manifest_closure_bound: false,
///     wrapper_recheck_verified: false,
///     nanoda_stack_size_bytes: 8_388_608,
///     axioms_permitted: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core::VerifiedWitnessCliPolicyWitness;
/// fn leak(w: VerifiedWitnessCliPolicyWitness) -> bool {
///     let VerifiedWitnessCliPolicyWitness {
///         schema_kind: _,
///         all_expected_pins_supplied: _,
///         lms_envelope_required: _,
///         manifest_closure_bound: _,
///         wrapper_recheck_verified: _,
///         nanoda_stack_size_bytes: _,
///         axioms_permitted,
///     } = w;
///     axioms_permitted
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedWitnessCliPolicyWitness {
    schema_kind: ReceiptSchemaKindCore,
    all_expected_pins_supplied: bool,
    lms_envelope_required: bool,
    manifest_closure_bound: bool,
    wrapper_recheck_verified: bool,
    nanoda_stack_size_bytes: u64,
    axioms_permitted: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWitnessCliPolicyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_schema_kind(*self))
    )]
    pub const fn schema_kind(&self) -> ReceiptSchemaKindCore {
        self.schema_kind
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_all_expected_pins_supplied(*self))
    )]
    pub const fn all_expected_pins_supplied(&self) -> bool {
        self.all_expected_pins_supplied
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_lms_envelope_required(*self))
    )]
    pub const fn lms_envelope_required(&self) -> bool {
        self.lms_envelope_required
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_manifest_closure_bound(*self))
    )]
    pub const fn manifest_closure_bound(&self) -> bool {
        self.manifest_closure_bound
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_wrapper_recheck_verified(*self))
    )]
    pub const fn wrapper_recheck_verified(&self) -> bool {
        self.wrapper_recheck_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_nanoda_stack_size_bytes(*self))
    )]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_wc_wit_axioms_permitted(*self))
    )]
    pub const fn axioms_permitted(&self) -> bool {
        self.axioms_permitted
    }
}

// ============================================================================
// Verus Specifications & Universal Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_npkg_wit_format(w: VerifiedNpkgContainerWitness) -> NpkgContainerFormat {
    w.format
}

pub closed spec fn spec_npkg_wit_layout(w: VerifiedNpkgContainerWitness) -> NpkgFatLayoutMode {
    w.layout
}

pub closed spec fn spec_npkg_wit_elf_kind(w: VerifiedNpkgContainerWitness) -> NpkgElfKind {
    w.elf_kind
}

pub closed spec fn spec_npkg_wit_total_file_len(w: VerifiedNpkgContainerWitness) -> u64 {
    w.total_file_len
}

pub closed spec fn spec_npkg_wit_symtab_count(w: VerifiedNpkgContainerWitness) -> u32 {
    w.symtab_count
}

pub closed spec fn spec_npkg_wit_nfat_slice_count(w: VerifiedNpkgContainerWitness) -> usize {
    w.nfat_slice_count
}

pub closed spec fn spec_npkg_wit_spans(w: VerifiedNpkgContainerWitness) -> [NpkgSectionSpan; 7] {
    w.spans
}

pub closed spec fn spec_npkg_wit_header_digest_verified(w: VerifiedNpkgContainerWitness) -> bool {
    w.header_digest_verified
}

pub closed spec fn spec_npkg_wit_zero_gaps_verified(w: VerifiedNpkgContainerWitness) -> bool {
    w.zero_gaps_verified
}

pub closed spec fn spec_res_wit_unit_code(w: VerifiedResourceBoundWitness) -> u8 {
    w.unit_code
}

pub closed spec fn spec_res_wit_accounting_rule_code(w: VerifiedResourceBoundWitness) -> u8 {
    w.accounting_rule_code
}

pub closed spec fn spec_res_wit_domain_param_count(w: VerifiedResourceBoundWitness) -> usize {
    w.domain_param_count
}

pub closed spec fn spec_res_wit_max_expr_depth(w: VerifiedResourceBoundWitness) -> usize {
    w.max_expr_depth
}

pub closed spec fn spec_res_wit_theorem_ref_non_empty(w: VerifiedResourceBoundWitness) -> bool {
    w.theorem_ref_non_empty
}

pub closed spec fn spec_res_wit_no_placeholder_verified(w: VerifiedResourceBoundWitness) -> bool {
    w.no_placeholder_verified
}

pub closed spec fn spec_res_wit_vars_declared_verified(w: VerifiedResourceBoundWitness) -> bool {
    w.vars_declared_verified
}

pub closed spec fn spec_wc_wit_schema_kind(w: VerifiedWitnessCliPolicyWitness) -> ReceiptSchemaKindCore {
    w.schema_kind
}

pub closed spec fn spec_wc_wit_all_expected_pins_supplied(w: VerifiedWitnessCliPolicyWitness) -> bool {
    w.all_expected_pins_supplied
}

pub closed spec fn spec_wc_wit_lms_envelope_required(w: VerifiedWitnessCliPolicyWitness) -> bool {
    w.lms_envelope_required
}

pub closed spec fn spec_wc_wit_manifest_closure_bound(w: VerifiedWitnessCliPolicyWitness) -> bool {
    w.manifest_closure_bound
}

pub closed spec fn spec_wc_wit_wrapper_recheck_verified(w: VerifiedWitnessCliPolicyWitness) -> bool {
    w.wrapper_recheck_verified
}

pub closed spec fn spec_wc_wit_nanoda_stack_size_bytes(w: VerifiedWitnessCliPolicyWitness) -> u64 {
    w.nanoda_stack_size_bytes
}

pub closed spec fn spec_wc_wit_axioms_permitted(w: VerifiedWitnessCliPolicyWitness) -> bool {
    w.axioms_permitted
}

pub open spec fn spec_slice_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

pub open spec fn spec_slice_all_zero(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] == 0u8
}

pub open spec fn spec_range_all_zero(b: Seq<u8>, lo: int, hi: int) -> bool {
    0 <= lo <= hi <= b.len()
        && forall|i: int| lo <= i < hi ==> b[i] == 0u8
}

pub open spec fn spec_is_ascii_alnum_us_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x5au8)
        || (0x61u8 <= b && b <= 0x7au8)
        || b == 0x5fu8
}

pub open spec fn spec_is_valid_var_name(s: Seq<u8>) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_alnum_us_byte(s[i])
}

pub open spec fn spec_param_range_contains(min: u64, max: Option<u64>, v: u64) -> bool {
    v >= min && match max {
        Some(m) => v <= m,
        None => true,
    }
}

pub open spec fn spec_param_range_valid(name: Seq<u8>, min: u64, max: Option<u64>) -> bool {
    spec_is_valid_var_name(name)
        && !(min == u64::MAX && max.is_none())
        && match max {
            Some(m) => m != u64::MAX && min <= m,
            None => true,
        }
}

pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

pub open spec fn spec_is_lower_hex64(s: Seq<u8>) -> bool {
    s.len() == 64 && forall|i: int| 0 <= i < 64 ==> spec_is_lower_hex_byte(s[i])
}

pub open spec fn spec_elf_flags_exclusive(flags: u32) -> bool {
    let is_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0u32;
    let is_dyn = (flags & NPKG_FLAG_ELF_DYN) != 0u32;
    (is_exec && !is_dyn) || (!is_exec && is_dyn)
}

pub open spec fn spec_wrapper_recheck_valid(w: WrapperRecheckPolicyInput) -> bool {
    w.status_verified
        && w.verified_flag
        && w.trust_model_matches
        && w.nanoda_passed
        && w.leanchecker_paranoid_passed
        && w.nanoda_stack_size_bytes == WC_NANODA_STACK_BYTES
        && w.con_ron_passed_is_true
        && w.leanexport_pin_matches
        && w.nanoda_pin_matches
        && w.leanchecker_pin_matches
        && w.recheck_axioms_permitted
        && w.export_blake3_matches
        && w.axioms_match_receipt
}

pub open spec fn spec_manifest_closure_ok(
    source_matches: bool,
    is_option_b_verified_export: bool,
    base_matches: bool,
) -> bool {
    source_matches && (!is_option_b_verified_export || base_matches)
}

pub proof fn lemma_elf_kind_flags_mutually_exclusive(flags: u32)
    requires
        (flags & NPKG_FLAG_ELF_EXEC) != 0u32 && (flags & NPKG_FLAG_ELF_DYN) != 0u32,
    ensures
        !spec_elf_flags_exclusive(flags),
{
}

pub proof fn lemma_elf_kind_neither_flag_rejected(flags: u32)
    requires
        (flags & NPKG_FLAG_ELF_EXEC) == 0u32 && (flags & NPKG_FLAG_ELF_DYN) == 0u32,
    ensures
        !spec_elf_flags_exclusive(flags),
{
}

pub proof fn lemma_param_range_max_sentinel_rejected(name: Seq<u8>, min: u64)
    ensures
        !spec_param_range_valid(name, min, Some(u64::MAX)),
{
}

pub proof fn lemma_param_range_unbounded_max_min_rejected(name: Seq<u8>)
    ensures
        !spec_param_range_valid(name, u64::MAX, None),
{
}

pub proof fn lemma_param_range_inverted_bounds_rejected(name: Seq<u8>, min: u64, max: u64)
    requires
        min > max,
    ensures
        !spec_param_range_valid(name, min, Some(max)),
{
}

pub proof fn lemma_wrapper_recheck_requires_8mib_stack(w: WrapperRecheckPolicyInput)
    requires
        w.nanoda_stack_size_bytes != WC_NANODA_STACK_BYTES,
    ensures
        !spec_wrapper_recheck_valid(w),
{
}

pub proof fn lemma_wrapper_recheck_requires_con_ron(w: WrapperRecheckPolicyInput)
    requires
        !w.con_ron_passed_is_true,
    ensures
        !spec_wrapper_recheck_valid(w),
{
}

pub proof fn lemma_option_b_manifest_requires_base_closure(source_matches: bool)
    ensures
        !spec_manifest_closure_ok(source_matches, true, false),
{
}

pub proof fn lemma_lower_hex_rejects_uppercase(b: u8)
    requires
        0x41u8 <= b && b <= 0x46u8,
    ensures
        !spec_is_lower_hex_byte(b),
{
}

pub proof fn lemma_mid_in_range(min: u64, max: u64)
    requires
        min <= max,
    ensures
        (min as int) <= (min as int) + ((max as int) - (min as int)) / 2,
        (min as int) + ((max as int) - (min as int)) / 2 <= (max as int),
{
}

pub proof fn lemma_bound_order_exhaustive(has_lhs: bool, has_rhs: bool)
    ensures
        (!has_lhs && !has_rhs)
            || (has_lhs && !has_rhs)
            || (!has_lhs && has_rhs)
            || (has_lhs && has_rhs),
{
}

pub proof fn lemma_lms_message_lengths_exact()
    ensures
        17usize + 1usize + 8usize * 33usize + 1usize == NPKG_LMS_MSG_V1_LEN,
        17usize + 1usize + 9usize * 33usize + 2usize + 4usize == NPKG_LMS_MSG_V2_LEN,
{
}

} // verus!

// ============================================================================
// Low-Level Verified Byte & Slice Helpers
// ============================================================================

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_slice_eq(a@, b@))
)]
pub fn bytes_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (haystack@.len() >= prefix@.len()
                && forall|k: int| 0 <= k < prefix@.len() ==> haystack@[k] == prefix@[k]),
    )
)]
pub fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    if haystack.len() < prefix.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= prefix@.len(),
            prefix@.len() <= haystack@.len(),
            forall|k: int| 0 <= k < i ==> haystack@[k] == prefix@[k],
        decreases prefix@.len() - i,
    ))]
    while i < prefix.len() {
        if haystack[i] != prefix[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn bytes_contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if haystack.len() < needle.len() {
        return false;
    }
    let hlen = haystack.len();
    let nlen = needle.len();
    let limit = hlen - nlen;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= limit + 1,
            hlen == haystack@.len(),
            nlen == needle@.len(),
            nlen > 0,
            limit == hlen - nlen,
        decreases (limit + 1) - i,
    ))]
    while i <= limit {
        let mut j: usize = 0usize;
        let mut matched = true;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= nlen,
                0 <= i <= limit,
                hlen == haystack@.len(),
                nlen == needle@.len(),
                limit == hlen - nlen,
            decreases nlen - j,
        ))]
        while j < nlen {
            if haystack[i + j] != needle[j] {
                matched = false;
                break;
            }
            j = j + 1usize;
        }
        if matched {
            return true;
        }
        i = i + 1usize;
    }
    false
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_slice_all_zero(s@))
)]
pub fn slice_all_zero(s: &[u8]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= s@.len(),
            forall|k: int| 0 <= k < i ==> s@[k] == 0u8,
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if s[i] != 0u8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires lo <= hi && hi <= b@.len(),
        ensures res <==> spec_range_all_zero(b@, lo as int, hi as int),
    )
)]
pub fn range_all_zero(b: &[u8], lo: usize, hi: usize) -> bool {
    let mut i: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi,
            hi <= b@.len(),
            forall|k: int| lo <= k < i ==> b@[k] == 0u8,
        decreases hi - i,
    ))]
    while i < hi {
        if b[i] != 0u8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_slice_all_zero(a@))
)]
pub fn bytes32_all_zero(a: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> a@[k] == 0u8,
        decreases 32 - i,
    ))]
    while i < 32usize {
        if a[i] != 0u8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(arr) => off + 8 <= b@.len() && forall|k: int| 0 <= k < 8 ==> arr@[k] == b@[off + k],
                None => off + 8 > b@.len(),
            }
    )
)]
pub fn read_bytes_8(b: &[u8], off: usize) -> Option<[u8; 8]> {
    let blen = b.len();
    if off > blen || blen - off < 8usize {
        return None;
    }
    let mut out = [0u8; 8];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 8,
            blen == b@.len(),
            off + 8 <= blen,
            forall|k: int| 0 <= k < i ==> out@[k] == b@[off + k],
        decreases 8 - i,
    ))]
    while i < 8usize {
        out[i] = b[off + i];
        i = i + 1usize;
    }
    Some(out)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(arr) => off + 32 <= b@.len() && forall|k: int| 0 <= k < 32 ==> arr@[k] == b@[off + k],
                None => off + 32 > b@.len(),
            }
    )
)]
pub fn read_bytes_32(b: &[u8], off: usize) -> Option<[u8; 32]> {
    let blen = b.len();
    if off > blen || blen - off < 32usize {
        return None;
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            blen == b@.len(),
            off + 32 <= blen,
            forall|k: int| 0 <= k < i ==> out@[k] == b@[off + k],
        decreases 32 - i,
    ))]
    while i < 32usize {
        out[i] = b[off + i];
        i = i + 1usize;
    }
    Some(out)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_slice_eq(a@, b@))
)]
pub fn bytes8_eq(a: &[u8; 8], b: &[u8; 8]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 8,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases 8 - i,
    ))]
    while i < 8usize {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos + src@.len() <= dst@.len(),
        ensures res == pos + src@.len() && final(dst)@.len() == old(dst)@.len(),
    )
)]
fn copy_into_buf(dst: &mut [u8], pos: usize, src: &[u8]) -> usize {
    let dlen = dst.len();
    let slen = src.len();
    if pos > dlen || slen > dlen - pos {
        return pos;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= slen,
            dlen == dst@.len(),
            slen == src@.len(),
            pos + slen <= dlen,
        decreases slen - i,
    ))]
    while i < slen {
        dst[pos + i] = src[i];
        i = i + 1usize;
    }
    pos + slen
}

// ============================================================================
// Part A Verified Functions: `.npkg` v1/v2 Header, Sections, Symtab, NFAT, LMS
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_isa_strict_bytes(r: &[u8]) -> Option<NpkgCoreIsaProfile> {
    if bytes_eq_slice(r, "x86_64-avx512vl".as_bytes()) {
        Some(NpkgCoreIsaProfile::X86_64Avx512Vl)
    } else if bytes_eq_slice(r, "x86_64-avx2".as_bytes()) {
        Some(NpkgCoreIsaProfile::X86_64Avx2)
    } else if bytes_eq_slice(r, "x86_64-baseline".as_bytes()) {
        Some(NpkgCoreIsaProfile::X86_64Baseline)
    } else if bytes_eq_slice(r, "aarch64-neon".as_bytes()) {
        Some(NpkgCoreIsaProfile::Aarch64Neon)
    } else if bytes_eq_slice(r, "wasm32".as_bytes()) {
        Some(NpkgCoreIsaProfile::Wasm32)
    } else if bytes_eq_slice(r, "riscv64".as_bytes()) {
        Some(NpkgCoreIsaProfile::Riscv64)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn has_isa_plus_prefix(r: &[u8], prefix: &[u8]) -> bool {
    if bytes_eq_slice(r, prefix) {
        return true;
    }
    if r.len() > prefix.len() && bytes_starts_with(r, prefix) {
        r[prefix.len()] == 0x2bu8
    } else {
        false
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_isa_relaxed_bytes(r: &[u8]) -> Option<NpkgCoreIsaProfile> {
    if let Some(strict) = parse_isa_strict_bytes(r) {
        return Some(strict);
    }
    if has_isa_plus_prefix(r, "x86_64".as_bytes()) {
        if bytes_contains_subslice(r, "avx512".as_bytes()) {
            Some(NpkgCoreIsaProfile::X86_64Avx512Vl)
        } else if bytes_contains_subslice(r, "avx2".as_bytes()) {
            Some(NpkgCoreIsaProfile::X86_64Avx2)
        } else {
            Some(NpkgCoreIsaProfile::X86_64Baseline)
        }
    } else if has_isa_plus_prefix(r, "aarch64".as_bytes()) {
        Some(NpkgCoreIsaProfile::Aarch64Neon)
    } else if has_isa_plus_prefix(r, "riscv64".as_bytes())
        || bytes_starts_with(r, "riscv64-".as_bytes())
    {
        Some(NpkgCoreIsaProfile::Riscv64)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn isa_profile_code_align_target(
    prof: Option<NpkgCoreIsaProfile>,
    strict: bool,
) -> Option<TargetIsa> {
    match prof {
        Some(NpkgCoreIsaProfile::Riscv64) => Some(TargetIsa::Riscv64),
        Some(NpkgCoreIsaProfile::Aarch64Neon) => {
            if strict {
                Some(TargetIsa::Aarch64)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Parses all 30 fields of the fixed 512-byte `.npkg` base header.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(h) => b@.len() >= NPKG_HEADER_SIZE
                    && h.version == spec_u32_le(b@, 8)
                    && h.flags == spec_u32_le(b@, 12)
                    && h.total_file_len == spec_u64_le(b@, 240)
                    && h.reserved_zero == spec_u64_le(b@, 248),
                Err(e) => b@.len() < NPKG_HEADER_SIZE && e == NpkgCoreErrorKind::TooShort,
            }
    )
)]
pub fn parse_npkg_base_header_core(b: &[u8]) -> Result<RawNpkgBaseHeader, NpkgCoreErrorKind> {
    if b.len() < NPKG_HEADER_SIZE {
        return Err(NpkgCoreErrorKind::TooShort);
    }
    let magic = match read_bytes_8(b, 0usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let version = match read_u32_le(b, 8usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let flags = match read_u32_le(b, 12usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let spec_id = match read_bytes_32(b, 16usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let contract_id = match read_bytes_32(b, 48usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let abi_id = match read_bytes_32(b, 80usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let artifact_blake3 = match read_bytes_32(b, 112usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let symtab_off = match read_u64_le(b, 144usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let symtab_count = match read_u32_le(b, 152usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let symtab_entry_size = match read_u32_le(b, 156usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let metadata_off = match read_u64_le(b, 160usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let metadata_len = match read_u64_le(b, 168usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let payload_off = match read_u64_le(b, 176usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let payload_len = match read_u64_le(b, 184usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let exec_text_off = match read_u64_le(b, 192usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let exec_text_len = match read_u64_le(b, 200usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let witness_off = match read_u64_le(b, 208usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let witness_len = match read_u64_le(b, 216usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let approval_off = match read_u64_le(b, 224usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let approval_len = match read_u64_le(b, 232usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let total_file_len = match read_u64_le(b, 240usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let reserved_zero = match read_u64_le(b, 248usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let symtab_blake3 = match read_bytes_32(b, 256usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let metadata_blake3 = match read_bytes_32(b, 288usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let payload_blake3 = match read_bytes_32(b, 320usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let exec_text_blake3 = match read_bytes_32(b, 352usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let witness_blake3 = match read_bytes_32(b, 384usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let approval_blake3 = match read_bytes_32(b, 416usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let slot_448 = match read_bytes_32(b, 448usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    let header_blake3 = match read_bytes_32(b, 480usize) {
        Some(v) => v,
        None => return Err(NpkgCoreErrorKind::TooShort),
    };
    Ok(RawNpkgBaseHeader {
        magic,
        version,
        flags,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        symtab_off,
        symtab_count,
        symtab_entry_size,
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
        reserved_zero,
        symtab_blake3,
        metadata_blake3,
        payload_blake3,
        exec_text_blake3,
        witness_blake3,
        approval_blake3,
        slot_448,
        header_blake3,
    })
}

/// Decodes `.npkg` v1/v2 container format from `(magic, version, layout)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(NpkgContainerFormat::SingleIsaV1) =>
                    version == NPKG_VERSION && layout == NpkgFatLayoutMode::SingleIsa,
                Ok(NpkgContainerFormat::FatMultiIsaV1) =>
                    version == NPKG_VERSION && layout == NpkgFatLayoutMode::FatMultiIsa,
                Ok(NpkgContainerFormat::FatMultiIsaV2) =>
                    version == NPKG_VERSION_V2 && layout == NpkgFatLayoutMode::FatMultiIsa,
                Err(_) => true,
            }
    )
)]
pub fn decode_npkg_format_core(
    magic: &[u8; 8],
    version: u32,
    layout: NpkgFatLayoutMode,
) -> Result<NpkgContainerFormat, NpkgCoreErrorKind> {
    let is_v1 = bytes8_eq(magic, &NPKG_MAGIC);
    let is_v2 = bytes8_eq(magic, &NPKG_MAGIC_V2);
    if is_v1 && version == NPKG_VERSION {
        match layout {
            NpkgFatLayoutMode::SingleIsa => Ok(NpkgContainerFormat::SingleIsaV1),
            NpkgFatLayoutMode::FatMultiIsa => Ok(NpkgContainerFormat::FatMultiIsaV1),
        }
    } else if is_v2 && version == NPKG_VERSION_V2 {
        match layout {
            NpkgFatLayoutMode::FatMultiIsa => Ok(NpkgContainerFormat::FatMultiIsaV2),
            NpkgFatLayoutMode::SingleIsa => Err(NpkgCoreErrorKind::FlagMismatch),
        }
    } else if is_v1 || is_v2 {
        Err(NpkgCoreErrorKind::BadVersion)
    } else {
        Err(NpkgCoreErrorKind::BadMagic)
    }
}

/// Decodes mutually-exclusive ELF kind (`ET_EXEC` vs `ET_DYN`) from `.npkg` header flags.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_elf_flags_exclusive(flags))
)]
pub const fn decode_elf_kind_from_flags_core(flags: u32) -> Result<NpkgElfKind, NpkgCoreErrorKind> {
    let is_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0u32;
    let is_dyn = (flags & NPKG_FLAG_ELF_DYN) != 0u32;
    if is_exec && !is_dyn {
        Ok(NpkgElfKind::Exec)
    } else if !is_exec && is_dyn {
        Ok(NpkgElfKind::Dyn)
    } else {
        Err(NpkgCoreErrorKind::FlagMismatch)
    }
}

/// Validates `.npkg` header section flags, symbol-table geometry, metadata bounds, and 4 KiB
/// alignment for `payload` and `exec_text`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => h.symtab_entry_size as usize == NPKG_SYMTAB_ENTRY_SIZE
                    && h.symtab_count <= NPKG_MAX_SYMBOLS
                    && (!require_nonzero_symtab || h.symtab_count != 0u32)
                    && h.metadata_len != 0u64
                    && h.metadata_len <= NPKG_MAX_METADATA_BYTES
                    && h.payload_len != 0u64
                    && h.payload_off % NPKG_PAGE_SIZE == 0u64
                    && h.exec_text_len != 0u64
                    && h.exec_text_off % NPKG_PAGE_SIZE == 0u64,
                Err(code) => code <= 3u8,
            }
    )
)]
pub fn check_npkg_section_flags_and_sizes_core(
    h: &RawNpkgBaseHeader,
    require_nonzero_symtab: bool,
) -> Result<(), u8> {
    if (h.symtab_entry_size as usize) != NPKG_SYMTAB_ENTRY_SIZE
        || h.symtab_count > NPKG_MAX_SYMBOLS
        || (require_nonzero_symtab && h.symtab_count == 0u32)
    {
        return Err(0u8);
    }
    if h.metadata_len == 0u64 || h.metadata_len > NPKG_MAX_METADATA_BYTES {
        return Err(1u8);
    }
    if h.payload_len == 0u64
        || (h.payload_off % NPKG_PAGE_SIZE) != 0u64
        || h.exec_text_len == 0u64
        || (h.exec_text_off % NPKG_PAGE_SIZE) != 0u64
    {
        return Err(2u8);
    }
    let has_exec = (h.flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0u32;
    let has_wit = (h.flags & NPKG_FLAG_HAS_WITNESS) != 0u32;
    let has_app = (h.flags & NPKG_FLAG_HAS_APPROVAL) != 0u32;
    if has_exec != (h.exec_text_len > 0u64)
        || has_wit != (h.witness_len > 0u64)
        || has_app != (h.approval_len > 0u64)
    {
        return Err(3u8);
    }
    Ok(())
}

/// Validates a `(off, len)` section span against `buf_len` (`len == 0` requires `off == 0`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sp) => sp.off + sp.len <= buf_len
                    && (len == 0u64 ==> sp.off == 0usize && sp.len == 0usize)
                    && (len > 0u64 ==> sp.off as u64 == off && sp.len as u64 == len),
                Err(c) => c == 0u8,
            }
    )
)]
pub fn checked_section_span_core(
    buf_len: usize,
    off: u64,
    len: u64,
) -> Result<NpkgSectionSpan, u8> {
    if len == 0u64 {
        if off != 0u64 {
            return Err(0u8);
        }
        return Ok(NpkgSectionSpan {
            off: 0usize,
            len: 0usize,
        });
    }
    if off > (buf_len as u64) || len > (buf_len as u64) {
        return Err(0u8);
    }
    let s = off as usize;
    let n = len as usize;
    if n > buf_len - s {
        return Err(0u8);
    }
    Ok(NpkgSectionSpan { off: s, len: n })
}

/// Sorts up to 8 `(start, end)` intervals in-place, checks pairwise non-overlap, and verifies that
/// every inter-region and trailing gap byte in `b` is strictly `0u8`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            reg_count <= 8usize,
            forall|k: int| 0 <= k < reg_count ==> regs@[k].0 <= regs@[k].1 && regs@[k].1 <= b@.len(),
        ensures
            match res {
                Ok(()) => true,
                Err(code) => code == 1u8 || code == 2u8,
            }
    )
)]
pub fn verify_sorted_regions_zero_gaps_core(
    b: &[u8],
    regs: &mut [(usize, usize); 8],
    reg_count: usize,
) -> Result<(), u8> {
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            reg_count <= 8,
            1 <= i <= reg_count || reg_count == 0,
            forall|k: int| 0 <= k < reg_count ==> regs@[k].0 <= regs@[k].1 && regs@[k].1 <= b@.len(),
        decreases if reg_count >= i { reg_count - i } else { 0 },
    ))]
    while i < reg_count {
        let mut j: usize = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= i < reg_count <= 8,
                forall|k: int| 0 <= k < reg_count ==> regs@[k].0 <= regs@[k].1 && regs@[k].1 <= b@.len(),
            decreases j,
        ))]
        while j > 0usize {
            let prev = regs[j - 1usize];
            let curr = regs[j];
            if prev.0 > curr.0 || (prev.0 == curr.0 && prev.1 > curr.1) {
                regs[j - 1usize] = curr;
                regs[j] = prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        i = i + 1usize;
    }

    let mut cur: usize = 0usize;
    let mut idx: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= idx <= reg_count <= 8,
            0 <= cur <= b@.len(),
            forall|k: int| 0 <= k < reg_count ==> regs@[k].0 <= regs@[k].1 && regs@[k].1 <= b@.len(),
        decreases reg_count - idx,
    ))]
    while idx < reg_count {
        let s = regs[idx].0;
        let end = regs[idx].1;
        if s < cur {
            return Err(1u8);
        }
        if !range_all_zero(b, cur, s) {
            return Err(2u8);
        }
        cur = end;
        idx = idx + 1usize;
    }
    if !range_all_zero(b, cur, b.len()) {
        return Err(2u8);
    }
    Ok(())
}

/// Verifies all 6 common `.npkg` sections (plus optional 7th section): bounds, sorted non-overlap,
/// zero inter-section/trailing gaps, per-section BLAKE3 digests, and `artifact == payload` digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires hsz <= b@.len(),
        ensures
            match res {
                Ok(spans) => forall|k: int| 0 <= k < 7 ==> spans@[k].off + spans@[k].len <= b@.len(),
                Err(code) => code <= 4u8,
            }
    )
)]
pub fn verify_common_npkg_sections_core(
    b: &[u8],
    h: &RawNpkgBaseHeader,
    hsz: usize,
    has_extra: bool,
    extra_off: u64,
    extra_len: u64,
    extra_b3: &[u8; 32],
) -> Result<[NpkgSectionSpan; 7], u8> {
    let slen = match (h.symtab_count as u64).checked_mul(h.symtab_entry_size as u64) {
        Some(v) => v,
        None => return Err(0u8),
    };
    let offs: [u64; 7] = [
        h.symtab_off,
        h.metadata_off,
        h.exec_text_off,
        h.payload_off,
        h.witness_off,
        h.approval_off,
        if has_extra { extra_off } else { 0u64 },
    ];
    let lens: [u64; 7] = [
        slen,
        h.metadata_len,
        h.exec_text_len,
        h.payload_len,
        h.witness_len,
        h.approval_len,
        if has_extra { extra_len } else { 0u64 },
    ];
    let expected: [[u8; 32]; 7] = [
        h.symtab_blake3,
        h.metadata_blake3,
        h.exec_text_blake3,
        h.payload_blake3,
        h.witness_blake3,
        h.approval_blake3,
        *extra_b3,
    ];
    let count: usize = if has_extra { 7usize } else { 6usize };
    let mut spans: [NpkgSectionSpan; 7] = [NpkgSectionSpan {
        off: 0usize,
        len: 0usize,
    }; 7];
    let mut regs: [(usize, usize); 8] = [(0usize, 0usize); 8];
    regs[0] = (0usize, hsz);
    let mut reg_count: usize = 1usize;

    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= count <= 7,
            1 <= reg_count <= i + 1,
            hsz <= b@.len(),
            forall|k: int| 0 <= k < 7 ==> spans@[k].off + spans@[k].len <= b@.len(),
            forall|k: int| 0 <= k < reg_count ==> regs@[k].0 <= regs@[k].1 && regs@[k].1 <= b@.len(),
        decreases count - i,
    ))]
    while i < count {
        let sp = checked_section_span_core(b.len(), offs[i], lens[i])?;
        spans[i] = sp;
        if sp.len > 0usize {
            regs[reg_count] = (sp.off, sp.off + sp.len);
            reg_count = reg_count + 1usize;
        }
        i = i + 1usize;
    }

    verify_sorted_regions_zero_gaps_core(b, &mut regs, reg_count)?;

    let blen = b.len();
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= count <= 7,
            blen == b@.len(),
            forall|k: int| 0 <= k < 7 ==> spans@[k].off + spans@[k].len <= blen,
        decreases count - j,
    ))]
    while j < count {
        let sp = spans[j];
        if sp.off > blen || sp.len > blen - sp.off {
            return Err(0u8);
        }
        let actual = blake3_hash_256(&b[sp.off..sp.off + sp.len]);
        if !ct_eq_32(&actual, &expected[j]) {
            return Err(3u8);
        }
        j = j + 1usize;
    }
    if !ct_eq_32(&h.artifact_blake3, &h.payload_blake3) {
        return Err(4u8);
    }
    Ok(spans)
}

/// Scans a NUL-padded UTF-8 field: requires a NUL byte at index `nul > 0`, all trailing bytes
/// `sl[nul..]` strictly `0u8`, and valid UTF-8 on `sl[..nul]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(nul) => 0 < nul && nul < sl@.len() && spec_range_all_zero(sl@, nul as int, sl@.len() as int),
                None => true,
            }
    )
)]
pub fn scan_nul_padded_utf8_len_core(sl: &[u8]) -> Option<usize> {
    let mut nul: usize = sl.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= sl@.len(),
            nul == sl@.len() || (0 <= nul <= i && nul < sl@.len() && sl@[nul as int] == 0u8),
        decreases sl@.len() - i,
    ))]
    while i < sl.len() {
        if sl[i] == 0u8 {
            nul = i;
            break;
        }
        i = i + 1usize;
    }
    if nul == 0usize || nul >= sl.len() {
        return None;
    }
    if !range_all_zero(sl, nul, sl.len()) {
        return None;
    }
    match validate_utf8_bytes(&sl[0..nul]) {
        Ok(()) => Some(nul),
        Err(_) => None,
    }
}

/// Verifies a single 128-byte `.npkg` symbol-table entry (`name`, `exec_offset`, `size_bytes`,
/// `stack_bound_bytes`, `reserved == 0`, geometry, exec bounds, ISA alignment, and layout rules).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(p) => entry@.len() >= NPKG_SYMTAB_ENTRY_SIZE
                    && 0 < p.name_len && p.name_len < NPKG_SYM_NAME_MAX
                    && 0 < p.isa_len && p.isa_len < NPKG_SYM_ISA_MAX
                    && p.size_bytes != 0u32,
                Err(code) => code <= 3u8,
            }
    )
)]
pub fn verify_npkg_symtab_entry_core(
    entry: &[u8],
    total_file_len: u64,
    hlen: u64,
    exec_text_off: u64,
    exec_text_len: u64,
    lay: NpkgFatLayoutMode,
    strict: bool,
    has_first_prof: bool,
    first_prof: NpkgCoreIsaProfile,
) -> Result<ParsedSymEntryCore, u8> {
    if entry.len() < NPKG_SYMTAB_ENTRY_SIZE {
        return Err(0u8);
    }
    let name_len = match scan_nul_padded_utf8_len_core(&entry[0..NPKG_SYM_NAME_MAX]) {
        Some(n) => n,
        None => return Err(0u8),
    };
    let exec_offset = match read_u32_le(entry, 64usize) {
        Some(v) => v,
        None => return Err(0u8),
    };
    let size_bytes = match read_u32_le(entry, 68usize) {
        Some(v) => v,
        None => return Err(0u8),
    };
    let stack_bound_bytes = match read_u32_le(entry, 72usize) {
        Some(v) => v,
        None => return Err(0u8),
    };
    let reserved = match read_u32_le(entry, 76usize) {
        Some(v) => v,
        None => return Err(0u8),
    };
    if reserved != 0u32 || size_bytes == 0u32 {
        return Err(0u8);
    }
    if exec_text_len > (usize::MAX as u64) {
        return Err(1u8);
    }
    let off_u64 = exec_offset as u64;
    let sz_u64 = size_bytes as u64;
    if off_u64 > (usize::MAX as u64) || sz_u64 > (usize::MAX as u64) {
        return Err(1u8);
    }
    if validate_npkg_header_geometry(
        total_file_len,
        hlen,
        exec_text_off,
        exec_text_len,
        off_u64,
        sz_u64,
    )
    .is_err()
    {
        return Err(1u8);
    }
    if verify_npkg_v3_symbol_in_exec_bounds(
        off_u64 as usize,
        sz_u64 as usize,
        exec_text_len as usize,
    )
    .is_err()
    {
        return Err(1u8);
    }
    let isa_len = match scan_nul_padded_utf8_len_core(&entry[80usize..80usize + NPKG_SYM_ISA_MAX]) {
        Some(n) => n,
        None => return Err(0u8),
    };
    let isa_bytes = &entry[80usize..80usize + isa_len];
    let prof = parse_isa_relaxed_bytes(isa_bytes);
    if strict && prof.is_none() {
        return Err(3u8);
    }
    if let Some(ti) = isa_profile_code_align_target(prof, strict) {
        if validate_isa_code_slice(ti, off_u64, sz_u64, exec_text_len).is_err() {
            return Err(2u8);
        }
    }
    match lay {
        NpkgFatLayoutMode::FatMultiIsa => {
            if parse_isa_strict_bytes(isa_bytes).is_none() {
                return Err(3u8);
            }
        }
        NpkgFatLayoutMode::SingleIsa => {
            if strict && has_first_prof {
                match prof {
                    Some(p) => {
                        if p.wire_id() != first_prof.wire_id() {
                            return Err(3u8);
                        }
                    }
                    None => return Err(3u8),
                }
            }
        }
    }
    Ok(ParsedSymEntryCore {
        name_len,
        exec_offset,
        size_bytes,
        stack_bound_bytes,
        isa_len,
        isa_profile: prof,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_nfat_core_error_to_npkg_kind(e: NfatCoreError) -> NpkgCoreErrorKind {
    match e {
        NfatCoreError::EmptySlice
        | NfatCoreError::SliceOverflow
        | NfatCoreError::SliceExceedsPayload => NpkgCoreErrorKind::SectionOob,
        NfatCoreError::SliceOverlapsDirectory | NfatCoreError::SliceOrderOrOverlap => {
            NpkgCoreErrorKind::Overlap
        }
        NfatCoreError::SliceMisaligned => NpkgCoreErrorKind::Unaligned,
        NfatCoreError::DuplicateIsaWireId => NpkgCoreErrorKind::DuplicateIsaProfile,
        NfatCoreError::NonZeroPaddingByte => NpkgCoreErrorKind::PaddingTamper,
        NfatCoreError::TruncatedHeader
        | NfatCoreError::BadMagic
        | NfatCoreError::ZeroSlices
        | NfatCoreError::SliceCountExceedsMax
        | NfatCoreError::DirectoryExceedsPayload
        | NfatCoreError::NonZeroReserved
        | NfatCoreError::RecordOutOfBounds
        | NfatCoreError::InvalidAlignment
        | NfatCoreError::PaddingGapExceedsMax => NpkgCoreErrorKind::InvalidFat,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_npkg_header_core_error_to_npkg_kind(e: NpkgHeaderCoreError) -> NpkgCoreErrorKind {
    match e {
        NpkgHeaderCoreError::InvalidHeaderLen | NpkgHeaderCoreError::HeaderExceedsFile => {
            NpkgCoreErrorKind::TooShort
        }
        NpkgHeaderCoreError::PayloadOverlapsHeader
        | NpkgHeaderCoreError::ExecTextOverlapsHeader
        | NpkgHeaderCoreError::PayloadExecTextOverlap => NpkgCoreErrorKind::Overlap,
        NpkgHeaderCoreError::EmptyPayload
        | NpkgHeaderCoreError::PayloadOverflow
        | NpkgHeaderCoreError::PayloadExceedsFile
        | NpkgHeaderCoreError::TextOverflow
        | NpkgHeaderCoreError::TextExceedsPayload
        | NpkgHeaderCoreError::EmptyExecText
        | NpkgHeaderCoreError::ExecTextOverflow
        | NpkgHeaderCoreError::ExecTextExceedsFile
        | NpkgHeaderCoreError::EmptySlice
        | NpkgHeaderCoreError::SliceOverflow
        | NpkgHeaderCoreError::SliceExceedsPayload
        | NpkgHeaderCoreError::EntryOverflow
        | NpkgHeaderCoreError::EntryExceedsSlice => NpkgCoreErrorKind::SectionOob,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_section_flag_err_code(c: u8) -> NpkgCoreErrorKind {
    match c {
        0u8 => NpkgCoreErrorKind::BadSymtab,
        1u8 => NpkgCoreErrorKind::SectionOob,
        2u8 => NpkgCoreErrorKind::Unaligned,
        _ => NpkgCoreErrorKind::FlagMismatch,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_common_section_err_code(c: u8) -> NpkgCoreErrorKind {
    match c {
        0u8 => NpkgCoreErrorKind::SectionOob,
        1u8 => NpkgCoreErrorKind::Overlap,
        2u8 => NpkgCoreErrorKind::PaddingTamper,
        3u8 => NpkgCoreErrorKind::SectionHashMismatch,
        _ => NpkgCoreErrorKind::ArtifactHashMismatch,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_symtab_err_code(c: u8) -> NpkgCoreErrorKind {
    match c {
        0u8 => NpkgCoreErrorKind::BadSymbol,
        1u8 => NpkgCoreErrorKind::SymbolForged,
        2u8 => NpkgCoreErrorKind::Unaligned,
        3u8 => NpkgCoreErrorKind::UnknownIsa,
        _ => NpkgCoreErrorKind::DuplicateSymbol,
    }
}

/// Parses and verifies all `NFAT` slice records, directory zero-gaps, per-slice BLAKE3 hashes,
/// and optional RISC-V ELF64 header checks.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(n) => n <= NPKG_MAX_ISA_SLICES
                    && forall|k: int| 0 <= k < n ==> final(out)@[k].slice_off + final(out)@[k].slice_len <= pay@.len(),
                Err(_) => true,
            }
    )
)]
pub fn verify_nfat_entries_core(
    pay: &[u8],
    cnt: u32,
    dend: usize,
    check_riscv_elf: bool,
    out: &mut [VerifiedNfatEntryCore; NPKG_MAX_ISA_SLICES],
) -> Result<usize, NpkgCoreErrorKind> {
    if cnt == 0u32 || cnt > MAX_NFAT_SLICES {
        return Err(NpkgCoreErrorKind::InvalidFat);
    }
    let n = cnt as usize;
    let mut raw_entries: [NfatSliceEntry; 16] = [NfatSliceEntry {
        isa_wire_id: 0u32,
        offset: 0u64,
        len: 0u64,
    }; 16];
    let mut isas: [NpkgCoreIsaProfile; 16] = [NpkgCoreIsaProfile::X86_64Baseline; 16];
    let mut hashes: [[u8; 32]; 16] = [[0u8; 32]; 16];

    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n <= 16,
            n == cnt as usize,
        decreases n - i,
    ))]
    while i < n {
        let e = match parse_nfat_slice_record(pay, i, cnt) {
            Ok(v) => v,
            Err(err) => return Err(map_nfat_core_error_to_npkg_kind(err)),
        };
        let ip = match NpkgCoreIsaProfile::from_wire_id(e.isa_wire_id) {
            Some(v) => v,
            None => return Err(NpkgCoreErrorKind::UnknownIsa),
        };
        let ab = match read_bytes_32(pay, NFAT_HEADER_BYTES + i * NFAT_RECORD_BYTES + 32usize) {
            Some(v) => v,
            None => return Err(NpkgCoreErrorKind::SectionOob),
        };
        raw_entries[i] = e;
        isas[i] = ip;
        hashes[i] = ab;
        i = i + 1usize;
    }

    if let Err(err) = verify_nfat_slice_table_and_zero_gaps(
        pay,
        dend,
        &raw_entries[0..n],
        NFAT_SLICE_ALIGN_8,
        pay.len() as u64,
    ) {
        return Err(map_nfat_core_error_to_npkg_kind(err));
    }

    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= n <= 16,
            forall|k: int| 0 <= k < j ==> out@[k].slice_off + out@[k].slice_len <= pay@.len(),
        decreases n - j,
    ))]
    while j < n {
        let e = raw_entries[j];
        let sp = match checked_section_span_core(pay.len(), e.offset, e.len) {
            Ok(v) => v,
            Err(_) => return Err(NpkgCoreErrorKind::SectionOob),
        };
        let ps = &pay[sp.off..sp.off + sp.len];
        let actual = blake3_hash_256(ps);
        if !ct_eq_32(&actual, &hashes[j]) {
            return Err(NpkgCoreErrorKind::SliceHashMismatch);
        }
        if check_riscv_elf
            && matches!(isas[j], NpkgCoreIsaProfile::Riscv64)
            && bytes_starts_with(ps, &NPKG_ELF_MAGIC)
            && parse_elf64_header_for_isa(ps, TargetIsa::Riscv64).is_err()
        {
            return Err(NpkgCoreErrorKind::UnknownIsa);
        }
        out[j] = VerifiedNfatEntryCore {
            isa_profile: isas[j],
            payload_offset: e.offset,
            payload_size_bytes: e.len,
            artifact_blake3: hashes[j],
            slice_off: sp.off,
            slice_len: sp.len,
        };
        j = j + 1usize;
    }
    Ok(n)
}

/// Master `.npkg` v1/v2 structural validator. Mints [`VerifiedNpkgContainerWitness`] ONLY after
/// verifying file bounds, 512-byte base header, format/flags/reserved/ELF-kind, BLAKE3 header
/// hash, section flags/alignment/disjointness/zero-gaps/BLAKE3 digests, and NFAT directory.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((wit, _hdr)) => spec_npkg_wit_header_digest_verified(wit)
                    && spec_npkg_wit_zero_gaps_verified(wit)
                    && spec_npkg_wit_total_file_len(wit) == b@.len() as u64
                    && spec_npkg_wit_nfat_slice_count(wit) <= NPKG_MAX_ISA_SLICES
                    && forall|k: int| 0 <= k < 7 ==>
                        spec_npkg_wit_spans(wit)@[k].off + spec_npkg_wit_spans(wit)@[k].len <= b@.len(),
                Err(_) => true,
            }
    )
)]
pub fn verify_npkg_v1_v2_container_core(
    b: &[u8],
    out_nfat: &mut [VerifiedNfatEntryCore; NPKG_MAX_ISA_SLICES],
) -> Result<(VerifiedNpkgContainerWitness, RawNpkgBaseHeader), NpkgCoreErrorKind> {
    if b.len() < NPKG_HEADER_SIZE {
        return Err(NpkgCoreErrorKind::TooShort);
    }
    let flen = b.len() as u64;
    if flen > NPKG_MAX_FILE_BYTES {
        return Err(NpkgCoreErrorKind::TooLarge);
    }
    let h = parse_npkg_base_header_core(b)?;
    let lay = NpkgFatLayoutMode::from_is_fat_flag(h.flags);
    let format = decode_npkg_format_core(&h.magic, h.version, lay)?;
    if (h.flags & !NPKG_KNOWN_FLAGS_MASK) != 0u32 {
        return Err(NpkgCoreErrorKind::UnknownFlags);
    }
    if h.reserved_zero != 0u64 || !bytes32_all_zero(&h.slot_448) {
        return Err(NpkgCoreErrorKind::NonZeroReserved);
    }
    let elf_kind = decode_elf_kind_from_flags_core(h.flags)?;
    if h.total_file_len != flen {
        return Err(NpkgCoreErrorKind::LengthMismatch);
    }
    let hdr_dig = blake3_hash_256(&b[0..NPKG_HEADER_HASH_COVERED]);
    if !ct_eq_32(&hdr_dig, &h.header_blake3) {
        return Err(NpkgCoreErrorKind::HeaderHashMismatch);
    }
    if let Err(c) = check_npkg_section_flags_and_sizes_core(&h, false) {
        return Err(map_section_flag_err_code(c));
    }
    if let Err(e) = validate_npkg_file_sections_disjoint(
        flen,
        NPKG_HEADER_SIZE as u64,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
    ) {
        return Err(map_npkg_header_core_error_to_npkg_kind(e));
    }
    let zero_extra = [0u8; 32];
    let spans = match verify_common_npkg_sections_core(
        b,
        &h,
        NPKG_HEADER_SIZE,
        false,
        0u64,
        0u64,
        &zero_extra,
    ) {
        Ok(s) => s,
        Err(c) => return Err(map_common_section_err_code(c)),
    };
    let nfat_slice_count = match lay {
        NpkgFatLayoutMode::SingleIsa => 0usize,
        NpkgFatLayoutMode::FatMultiIsa => {
            let pay_sp = spans[3];
            let pay = &b[pay_sp.off..pay_sp.off + pay_sp.len];
            let nfat_hdr = match parse_nfat_header(pay) {
                Ok(v) => v,
                Err(e) => return Err(map_nfat_core_error_to_npkg_kind(e)),
            };
            verify_nfat_entries_core(pay, nfat_hdr.slice_count, nfat_hdr.dir_end, true, out_nfat)?
        }
    };
    Ok((
        VerifiedNpkgContainerWitness {
            format,
            layout: lay,
            elf_kind,
            total_file_len: flen,
            symtab_count: h.symtab_count,
            nfat_slice_count,
            spans,
            header_digest_verified: true,
            zero_gaps_verified: true,
        },
        h,
    ))
}

/// Constant-time keyless BLAKE3 pin check for `(spec_id, exec_text_blake3, artifact_blake3)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(()) => true,
                Err(idx) => idx <= 2u8,
            }
    )
)]
pub fn verify_npkg_keyless_pins_core(
    act_spec: &[u8; 32],
    act_exec: &[u8; 32],
    act_art: &[u8; 32],
    exp_spec: Option<&[u8; 32]>,
    exp_exec: Option<&[u8; 32]>,
    exp_art: Option<&[u8; 32]>,
) -> Result<(), u8> {
    if let Some(e) = exp_spec {
        if !ct_eq_32(act_spec, e) {
            return Err(0u8);
        }
    }
    if let Some(e) = exp_exec {
        if !ct_eq_32(act_exec, e) {
            return Err(1u8);
        }
    }
    if let Some(e) = exp_art {
        if !ct_eq_32(act_art, e) {
            return Err(2u8);
        }
    }
    Ok(())
}

/// Encodes the canonical 283-byte `.npkg` v1 LMS signing message into a fixed stack buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_npkg_lms_signing_message_v1_core(
    inp: &NpkgLmsSigningInputs,
) -> [u8; NPKG_LMS_MSG_V1_LEN] {
    let mut buf = [0u8; NPKG_LMS_MSG_V1_LEN];
    let mut pos = copy_into_buf(&mut buf, 0usize, &NPKG_LMS_DOMAIN_V1_BYTES);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.spec_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.contract_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.abi_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.artifact_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.exec_text_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.metadata_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.symtab_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.witness_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    buf[pos] = inp.layout.wire_byte();
    buf
}

/// Encodes the canonical 321-byte `.npkg` v2 LMS signing message into a fixed stack buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_npkg_lms_signing_message_v2_core(
    inp: &NpkgLmsSigningInputsV2,
) -> [u8; NPKG_LMS_MSG_V2_LEN] {
    let mut buf = [0u8; NPKG_LMS_MSG_V2_LEN];
    let mut pos = copy_into_buf(&mut buf, 0usize, &NPKG_LMS_DOMAIN_V2_BYTES);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.spec_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.contract_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.abi_id);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.artifact_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.exec_text_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.metadata_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.symtab_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.witness_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    pos = copy_into_buf(&mut buf, pos, &inp.approval_blake3);
    buf[pos] = 0u8;
    pos = pos + 1usize;
    buf[pos] = inp.layout.wire_byte();
    buf[pos + 1usize] = inp.elf_kind.wire_byte();
    let v = inp.version;
    buf[pos + 2usize] = (v & 0xffu32) as u8;
    buf[pos + 3usize] = ((v >> 8u32) & 0xffu32) as u8;
    buf[pos + 4usize] = ((v >> 16u32) & 0xffu32) as u8;
    buf[pos + 5usize] = ((v >> 24u32) & 0xffu32) as u8;
    buf
}

// ============================================================================
// Part B Verified Functions: Resource-Bound Validation, Math, Probes & Digest
// ============================================================================

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_ascii_alnum_us_byte(b))
)]
pub const fn is_ascii_alnum_us_byte(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8)
        || (b >= 0x41u8 && b <= 0x5au8)
        || (b >= 0x61u8 && b <= 0x7au8)
        || b == 0x5fu8
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_valid_var_name(name@))
)]
pub fn is_valid_bound_var_name_bytes(name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= name@.len(),
            forall|k: int| 0 <= k < i ==> spec_is_ascii_alnum_us_byte(name@[k]),
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        if !is_ascii_alnum_us_byte(name[i]) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> depth <= MAX_BOUND_EXPR_DEPTH)
)]
pub const fn check_bound_expr_depth_core(depth: usize) -> Result<(), &'static str> {
    if depth <= MAX_BOUND_EXPR_DEPTH {
        Ok(())
    } else {
        Err(E_BOUND_MAX_DEPTH)
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_param_range_valid(name@, min, max))
)]
pub fn validate_param_range_core(
    name: &[u8],
    min: u64,
    max: Option<u64>,
) -> Result<(), &'static str> {
    if !is_valid_bound_var_name_bytes(name) {
        return Err(E_BOUND_INVALID_DOMAIN);
    }
    if min == u64::MAX && max.is_none() {
        return Err(E_BOUND_INVALID_DOMAIN);
    }
    if let Some(m) = max {
        if m == u64::MAX {
            return Err(E_BOUND_PLACEHOLDER_FORBIDDEN);
        }
        if min > m {
            return Err(E_BOUND_INVALID_DOMAIN);
        }
    }
    Ok(())
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_param_range_contains(min, max, v))
)]
pub const fn param_range_contains_core(min: u64, max: Option<u64>, v: u64) -> bool {
    if v < min {
        return false;
    }
    match max {
        Some(m) => v <= m,
        None => true,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (offset != u64::MAX
                && (!has_a || (spec_is_valid_var_name(var_a@) && coeff_a != u64::MAX))
                && (!has_b || (spec_is_valid_var_name(var_b@) && coeff_b != u64::MAX)))
    )
)]
pub fn validate_bound_leaf_no_placeholder_core(
    offset: u64,
    has_a: bool,
    var_a: &[u8],
    coeff_a: u64,
    has_b: bool,
    var_b: &[u8],
    coeff_b: u64,
) -> Result<(), &'static str> {
    if offset == u64::MAX {
        return Err(E_BOUND_PLACEHOLDER_FORBIDDEN);
    }
    if has_a {
        if !is_valid_bound_var_name_bytes(var_a) {
            return Err(E_BOUND_UNKNOWN_VAR);
        }
        if coeff_a == u64::MAX {
            return Err(E_BOUND_PLACEHOLDER_FORBIDDEN);
        }
    }
    if has_b {
        if !is_valid_bound_var_name_bytes(var_b) {
            return Err(E_BOUND_UNKNOWN_VAR);
        }
        if coeff_b == u64::MAX {
            return Err(E_BOUND_PLACEHOLDER_FORBIDDEN);
        }
    }
    Ok(())
}

/// Evaluates `coeff_a * val_a + coeff_b * val_b + offset` with exact overflow checking.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => v as int == (coeff_a as int) * (val_a as int)
                    + (coeff_b as int) * (val_b as int) + (offset as int),
                Err(_) => true,
            }
    )
)]
pub fn eval_bound_affine2_u64_core(
    coeff_a: u64,
    val_a: u64,
    coeff_b: u64,
    val_b: u64,
    offset: u64,
) -> Result<u64, AdmissionCoreError> {
    let ta = checked_bound_mul_u64(coeff_a, val_a)?;
    let tb = checked_bound_mul_u64(coeff_b, val_b)?;
    let sum_ab = checked_bound_add_u64(ta, tb)?;
    checked_bound_add_u64(sum_ab, offset)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res >= lhs && res >= rhs && (res == lhs || res == rhs))
)]
pub const fn eval_bound_max_u64_core(lhs: u64, rhs: u64) -> u64 {
    if lhs >= rhs {
        lhs
    } else {
        rhs
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_admission_error_to_bound_code(err: AdmissionCoreError) -> &'static str {
    match err {
        AdmissionCoreError::PlaceholderSentinel | AdmissionCoreError::BoundPlaceholderForbidden => {
            E_BOUND_PLACEHOLDER_FORBIDDEN
        }
        _ => E_BOUND_OVERFLOW,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res == rule_code)
)]
pub const fn expected_unit_code_for_rule_code(rule_code: u8) -> u8 {
    rule_code
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_bound_json_op_core(op: &[u8]) -> Result<BoundJsonOpCore, &'static str> {
    if bytes_eq_slice(op, "const".as_bytes()) {
        Ok(BoundJsonOpCore::Const)
    } else if bytes_eq_slice(op, "var".as_bytes()) {
        Ok(BoundJsonOpCore::Var)
    } else if bytes_eq_slice(op, "linear".as_bytes()) {
        Ok(BoundJsonOpCore::Linear)
    } else if bytes_eq_slice(op, "affine2".as_bytes()) {
        Ok(BoundJsonOpCore::Affine2)
    } else if bytes_eq_slice(op, "add".as_bytes()) {
        Ok(BoundJsonOpCore::Add)
    } else if bytes_eq_slice(op, "mul".as_bytes()) {
        Ok(BoundJsonOpCore::Mul)
    } else if bytes_eq_slice(op, "max".as_bytes()) {
        Ok(BoundJsonOpCore::Max)
    } else if bytes_eq_slice(op, "sum".as_bytes()) {
        Ok(BoundJsonOpCore::Sum)
    } else {
        Err(E_BOUND_JSON_INVALID)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn bound_json_allowed_keys_for_op(op: BoundJsonOpCore) -> &'static [&'static str] {
    match op {
        BoundJsonOpCore::Const => &["op", "value"],
        BoundJsonOpCore::Var => &["op", "var"],
        BoundJsonOpCore::Linear => &["op", "coeff", "var", "offset"],
        BoundJsonOpCore::Affine2 => &["op", "coeff_a", "var_a", "coeff_b", "var_b", "offset"],
        BoundJsonOpCore::Add | BoundJsonOpCore::Mul | BoundJsonOpCore::Max => &["op", "lhs", "rhs"],
        BoundJsonOpCore::Sum => &["op", "terms"],
    }
}

/// Validates a strict JSON bound document (no duplicate keys, max depth <= 32, valid UTF-8/escapes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn prevalidate_bound_json_doc_core(raw: &[u8]) -> Result<(), &'static str> {
    let _ = skip_json_ws(raw, 0usize);
    match validate_strict_json_document(raw, MAX_BOUND_EXPR_DEPTH) {
        Ok(()) => Ok(()),
        Err(crate::tcb_parsers::strict_json_core::StrictJsonCoreError::DepthExceeded) => {
            Err(E_BOUND_MAX_DEPTH)
        }
        Err(crate::tcb_parsers::strict_json_core::StrictJsonCoreError::IntegerOverflow)
        | Err(crate::tcb_parsers::strict_json_core::StrictJsonCoreError::NegativeInteger) => {
            Err(E_BOUND_OVERFLOW)
        }
        Err(_) => Err(E_BOUND_JSON_INVALID),
    }
}

/// Parses a strict non-negative decimal `u64` token (from JSON string or integer bytes),
/// classifying negative integers or `> u64::MAX` as `E_BOUND_OVERFLOW`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_bound_u64_decimal_bytes(raw: &[u8]) -> Result<u64, &'static str> {
    if raw.is_empty() {
        return Err(E_BOUND_JSON_INVALID);
    }
    if raw[0] == 0x2du8 {
        let rest = &raw[1..raw.len()];
        if rest.is_empty() {
            return Err(E_BOUND_JSON_INVALID);
        }
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= rest@.len(),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            if rest[i] < 0x30u8 || rest[i] > 0x39u8 {
                return Err(E_BOUND_JSON_INVALID);
            }
            i = i + 1usize;
        }
        return Err(E_BOUND_OVERFLOW);
    }
    match parse_strict_u64_decimal(raw) {
        Ok(v) => Ok(v),
        Err(crate::tcb_parsers::strict_json_core::StrictJsonCoreError::IntegerOverflow) => {
            Err(E_BOUND_OVERFLOW)
        }
        Err(_) => Err(E_BOUND_JSON_INVALID),
    }
}

/// Validates a JSON token span inside `raw` at `pos` as a decimal `u64` (quoted or unquoted).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, end)) => pos < end && end <= raw@.len(),
                Err(_) => true,
            }
    )
)]
pub fn scan_bound_json_u64_token_core(
    raw: &[u8],
    pos: usize,
) -> Result<(u64, usize), &'static str> {
    if pos > raw.len() {
        return Err(E_BOUND_JSON_INVALID);
    }
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() {
        return Err(E_BOUND_JSON_INVALID);
    }
    if raw[p] == 0x22u8 {
        let end = match scan_json_string_end(raw, p) {
            Ok(e) => e,
            Err(_) => return Err(E_BOUND_JSON_INVALID),
        };
        if end < p + 2usize || end > raw.len() {
            return Err(E_BOUND_JSON_INVALID);
        }
        let val = parse_bound_u64_decimal_bytes(&raw[p + 1usize..end - 1usize])?;
        Ok((val, end))
    } else {
        let (end, is_neg) = match scan_json_int_token(raw, p) {
            Ok(v) => v,
            Err(_) => return Err(E_BOUND_JSON_INVALID),
        };
        if is_neg {
            return Err(E_BOUND_OVERFLOW);
        }
        if end > raw.len() || end <= p {
            return Err(E_BOUND_JSON_INVALID);
        }
        let val = parse_bound_u64_decimal_bytes(&raw[p..end])?;
        Ok((val, end))
    }
}

/// Validates depth + returns incremented depth for recursive `BoundExpr` traversal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_and_step_bound_depth_core(depth: usize) -> Result<usize, &'static str> {
    match check_json_depth(depth, MAX_BOUND_EXPR_DEPTH) {
        Ok(next) => Ok(next),
        Err(_) => Err(E_BOUND_MAX_DEPTH),
    }
}

/// Master `ProvenBound` invariant validator. Mints [`VerifiedResourceBoundWitness`] ONLY after
/// verifying non-empty `theorem_ref`, accounting-rule/unit agreement, valid domain, depth cap,
/// zero placeholder sentinels, and variable declaration closure.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(wit) => spec_res_wit_unit_code(wit) == unit_code
                    && spec_res_wit_accounting_rule_code(wit) == rule_code
                    && spec_res_wit_unit_code(wit) == spec_res_wit_accounting_rule_code(wit)
                    && spec_res_wit_domain_param_count(wit) == domain_param_count
                    && spec_res_wit_max_expr_depth(wit) <= MAX_BOUND_EXPR_DEPTH
                    && spec_res_wit_theorem_ref_non_empty(wit)
                    && spec_res_wit_no_placeholder_verified(wit)
                    && spec_res_wit_vars_declared_verified(wit),
                Err(_) => true,
            }
    )
)]
pub fn verify_proven_bound_core(
    unit_code: u8,
    rule_code: u8,
    theorem_ref_len: usize,
    domain_name_len: usize,
    domain_param_count: usize,
    domain_valid: bool,
    max_expr_depth: usize,
    no_placeholder: bool,
    vars_declared: bool,
) -> Result<VerifiedResourceBoundWitness, &'static str> {
    if theorem_ref_len == 0usize {
        return Err(E_BOUND_MISSING_THEOREM_REF);
    }
    if unit_code > 3u8
        || rule_code > 3u8
        || expected_unit_code_for_rule_code(rule_code) != unit_code
    {
        return Err(E_BOUND_ACCOUNTING_UNIT_MISMATCH);
    }
    if domain_name_len == 0usize {
        return Err(E_BOUND_OUT_OF_DOMAIN);
    }
    if !domain_valid {
        return Err(E_BOUND_INVALID_DOMAIN);
    }
    if max_expr_depth > MAX_BOUND_EXPR_DEPTH {
        return Err(E_BOUND_MAX_DEPTH);
    }
    if !no_placeholder {
        return Err(E_BOUND_PLACEHOLDER_FORBIDDEN);
    }
    if !vars_declared {
        return Err(E_BOUND_UNDECLARED_VAR);
    }
    Ok(VerifiedResourceBoundWitness {
        unit_code,
        accounting_rule_code: rule_code,
        domain_param_count,
        max_expr_depth,
        theorem_ref_non_empty: true,
        no_placeholder_verified: true,
        vars_declared_verified: true,
    })
}

/// Validates preconditions for `compare_bounds` (matching unit, accounting rule, domain, non-empty
/// witness points).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (lhs_unit == rhs_unit
                && lhs_rule == rhs_rule
                && domains_eq
                && pts_len > 0usize)
    )
)]
pub const fn verify_bound_comparison_preconditions_core(
    lhs_unit: u8,
    rhs_unit: u8,
    lhs_rule: u8,
    rhs_rule: u8,
    domains_eq: bool,
    pts_len: usize,
) -> Result<(), &'static str> {
    if lhs_unit != rhs_unit {
        return Err(E_BOUND_UNIT_MISMATCH);
    }
    if lhs_rule != rhs_rule {
        return Err(E_BOUND_ACCOUNTING_MISMATCH);
    }
    if !domains_eq {
        return Err(E_BOUND_DOMAIN_MISMATCH);
    }
    if pts_len == 0usize {
        return Err(E_BOUND_EMPTY_DOMAIN);
    }
    Ok(())
}

/// Records one `(lv, rv)` comparison sample at `idx` into `st`; returns `true` once both
/// `lhs < rhs` and `rhs < lhs` crossings have been observed.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (final(st).has_lhs && final(st).has_rhs))
)]
pub fn record_bound_comparison_sample_core(
    st: &mut BoundComparisonTrackerCore,
    idx: usize,
    lv: u64,
    rv: u64,
) -> bool {
    if lv < rv && !st.has_lhs {
        st.has_lhs = true;
        st.first_lhs_idx = idx;
        st.lhs_at_first = lv;
        st.rhs_at_first = rv;
    } else if rv < lv && !st.has_rhs {
        st.has_rhs = true;
        st.first_rhs_idx = idx;
        st.lhs_at_second = lv;
        st.rhs_at_second = rv;
    }
    st.has_lhs && st.has_rhs
}

/// Exhaustively classifies a [`BoundComparisonTrackerCore`] into [`BoundOrderKindCore`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (res == BoundOrderKindCore::EqualOnDomain) <==> (!st.has_lhs && !st.has_rhs),
            (res == BoundOrderKindCore::LhsStrictlyTighter) <==> (st.has_lhs && !st.has_rhs),
            (res == BoundOrderKindCore::RhsStrictlyTighter) <==> (!st.has_lhs && st.has_rhs),
            (res == BoundOrderKindCore::IncomparableCrossing) <==> (st.has_lhs && st.has_rhs),
    )
)]
pub const fn classify_bound_order_core(st: &BoundComparisonTrackerCore) -> BoundOrderKindCore {
    if st.has_lhs && st.has_rhs {
        BoundOrderKindCore::IncomparableCrossing
    } else if st.has_lhs {
        BoundOrderKindCore::LhsStrictlyTighter
    } else if st.has_rhs {
        BoundOrderKindCore::RhsStrictlyTighter
    } else {
        BoundOrderKindCore::EqualOnDomain
    }
}

/// Computes strictly increasing deduplicated probe points for an `InputParamRange`, proving every
/// emitted value is contained in `[min, max]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            match max {
                Some(m) => min <= m,
                None => true,
            },
        ensures
            1 <= res && res <= 5,
            forall|k: int| 0 <= k < res ==> spec_param_range_contains(min, max, final(out)@[k]),
    )
)]
pub fn compute_param_probe_vals_core(min: u64, max: Option<u64>, out: &mut [u64; 5]) -> usize {
    out[0] = min;
    let mut len: usize = 1usize;
    match max {
        Some(m) => {
            let mid = min + (m - min) / 2u64;
            if mid > out[len - 1usize] {
                out[len] = mid;
                len = len + 1usize;
            }
            if m > out[len - 1usize] {
                out[len] = m;
                len = len + 1usize;
            }
        }
        None => {
            let deltas: [u64; 4] = [1u64, 10u64, 100u64, 10_000u64];
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= i <= 4,
                    1 <= len <= i + 1,
                    forall|k: int| 0 <= k < len ==> spec_param_range_contains(min, None, out@[k]),
                decreases 4 - i,
            ))]
            while i < 4usize {
                if let Some(v) = min.checked_add(deltas[i]) {
                    if v < u64::MAX && v > out[len - 1usize] {
                        out[len] = v;
                        len = len + 1usize;
                    }
                }
                i = i + 1usize;
            }
        }
    }
    len
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> ((da > 0i128 && db >= 0i128) || (da < 0i128 && db <= 0i128)))
)]
pub const fn is_crossing_same_sign_core(da: i128, db: i128) -> bool {
    (da > 0i128 && db >= 0i128) || (da < 0i128 && db <= 0i128)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            x >= 0i128 ==> res as int == x as int,
            x < 0i128 ==> res as int == -(x as int),
    )
)]
pub const fn i128_abs_u128_core(x: i128) -> u128 {
    if x >= 0i128 {
        x as u128
    } else if x == i128::MIN {
        (i128::MAX as u128) + 1u128
    } else {
        (-x) as u128
    }
}

/// Computes up to 3 candidate integer crossing points `[x - 1, x, x + 1]` where `x = |db| / |da|`
/// filtered to `param_range_contains_core(min, max, c)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <= 3usize,
            forall|k: int| 0 <= k < res ==> spec_param_range_contains(min, max, final(out)@[k]),
    )
)]
pub fn compute_affine_crossing_candidates_core(
    da: i128,
    db: i128,
    min: u64,
    max: Option<u64>,
    out: &mut [u64; 3],
) -> usize {
    if !is_crossing_same_sign_core(da, db) {
        return 0usize;
    }
    let abs_a = i128_abs_u128_core(da);
    if abs_a == 0u128 {
        return 0usize;
    }
    let q = i128_abs_u128_core(db) / abs_a;
    if q > (u64::MAX as u128) {
        return 0usize;
    }
    let x = q as u64;
    let cands: [u64; 3] = [x.saturating_sub(1u64), x, x.saturating_add(1u64)];
    let mut len: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 3,
            0 <= len <= i,
            forall|k: int| 0 <= k < len ==> spec_param_range_contains(min, max, out@[k]),
        decreases 3 - i,
    ))]
    while i < 3usize {
        let c = cands[i];
        if param_range_contains_core(min, max, c) {
            out[len] = c;
            len = len + 1usize;
        }
        i = i + 1usize;
    }
    len
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (contains_key || cur_len < max_terms))
)]
pub const fn check_poly_term_cap_core(
    contains_key: bool,
    cur_len: usize,
    max_terms: usize,
) -> bool {
    contains_key || cur_len < max_terms
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(v) => v as int == (a as int) + (b as int),
                None => (a as int) + (b as int) > u128::MAX as int,
            }
    )
)]
pub const fn poly_checked_add_u128_core(a: u128, b: u128) -> Option<u128> {
    a.checked_add(b)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(v) => v as int == (a as int) * (b as int),
                None => (a as int) * (b as int) > u128::MAX as int,
            }
    )
)]
pub const fn poly_checked_mul_u128_core(a: u128, b: u128) -> Option<u128> {
    a.checked_mul(b)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(v) => v as int == (a as int) + (b as int),
                None => (a as int) + (b as int) > u32::MAX as int,
            }
    )
)]
pub const fn poly_degree_checked_add_u32_core(a: u32, b: u32) -> Option<u32> {
    a.checked_add(b)
}

/// Initiates the domain-framed BLAKE3 hasher for `ProvenBound::digest_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn init_proven_bound_hasher_core(
    unit_str: &str,
    rule_str: &str,
    em_digest: &[u8; 32],
    dom_name: &str,
    param_count: u64,
) -> Blake3CoreHasher {
    let mut h = Blake3CoreHasher::new();
    h.update(PROVEN_BOUND_DIGEST_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update_len_prefixed(unit_str.as_bytes());
    h.update_len_prefixed(rule_str.as_bytes());
    h.update(em_digest);
    h.update_len_prefixed(dom_name.as_bytes());
    h.update_u64_le(param_count);
    h
}

/// Feeds one `InputParamRange` entry into a `ProvenBound` BLAKE3 hasher.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn feed_proven_bound_param_core(
    h: &mut Blake3CoreHasher,
    key: &str,
    min: u64,
    max: Option<u64>,
) {
    h.update_len_prefixed(key.as_bytes());
    h.update_u64_le(min);
    match max {
        Some(m) => {
            h.update_byte(1u8);
            h.update_u64_le(m);
        }
        None => {
            h.update_byte(0u8);
        }
    }
}

/// Finalizes a `ProvenBound` BLAKE3 digest with canonical expression JSON and theorem ref.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn finish_proven_bound_hasher_core(
    h: &mut Blake3CoreHasher,
    expr_json: &str,
    theorem_ref: &str,
) -> [u8; 32] {
    h.update_len_prefixed(expr_json.as_bytes());
    h.update_len_prefixed(theorem_ref.as_bytes());
    h.finalize()
}

// ============================================================================
// Part C Verified Functions: Witness-Check CLI, Hex32, Axioms & Receipt Policy
// ============================================================================

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Some(n) => spec_is_lower_hex_byte(b) && n < 16u8,
                None => !spec_is_lower_hex_byte(b),
            }
    )
)]
pub const fn decode_lower_hex_nibble_core(b: u8) -> Option<u8> {
    if b >= 0x30u8 && b <= 0x39u8 {
        Some(b - 0x30u8)
    } else if b >= 0x61u8 && b <= 0x66u8 {
        Some(b - 0x61u8 + 10u8)
    } else {
        None
    }
}

/// Strictly decodes a 64-byte lowercase hexadecimal BLAKE3 digest into `[u8; 32]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_is_lower_hex64(hex@))
)]
pub fn decode_hex32_strict_bytes_core(hex: &[u8]) -> Result<[u8; 32], &'static str> {
    if hex.len() != 64usize {
        return Err(E_WC_INVALID_HEX);
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            hex@.len() == 64,
            forall|k: int| 0 <= k < 2 * i ==> spec_is_lower_hex_byte(hex@[k]),
        decreases 32 - i,
    ))]
    while i < 32usize {
        let hi = match decode_lower_hex_nibble_core(hex[2usize * i]) {
            Some(v) => v,
            None => return Err(E_WC_INVALID_HEX),
        };
        let lo = match decode_lower_hex_nibble_core(hex[2usize * i + 1usize]) {
            Some(v) => v,
            None => return Err(E_WC_INVALID_HEX),
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1usize;
    }
    Ok(out)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> (len <= max))
)]
pub const fn check_bounded_read_len_core(len: u64, max: u64) -> bool {
    len <= max
}

/// Checks whether a Lean axiom name belongs strictly to the permitted release set
/// `["propext", "Classical.choice", "Quot.sound"]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_permitted_release_axiom_bytes(ax_bytes: &[u8]) -> bool {
    bytes_eq_slice(ax_bytes, "propext".as_bytes())
        || bytes_eq_slice(ax_bytes, "Classical.choice".as_bytes())
        || bytes_eq_slice(ax_bytes, "Quot.sound".as_bytes())
}

/// Classifies a receipt JSON `"schema"` field into direct, LMS-signed envelope, or allowed wrapper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_receipt_schema_bytes(schema: &[u8]) -> Result<ReceiptSchemaKindCore, &'static str> {
    if bytes_eq_slice(schema, WC_RELEASE_RECEIPT_SCHEMA.as_bytes()) {
        Ok(ReceiptSchemaKindCore::DirectReleaseReceipt)
    } else if bytes_eq_slice(schema, WC_LMS_ENVELOPE_SCHEMA.as_bytes()) {
        Ok(ReceiptSchemaKindCore::LmsSignedReceiptEnvelope)
    } else if bytes_eq_slice(schema, WC_WRAPPER_STORE_WORLD_SCHEMA.as_bytes())
        || bytes_eq_slice(schema, WC_WRAPPER_REGALLOC_SCHEMA.as_bytes())
        || bytes_eq_slice(schema, WC_WRAPPER_LEAF_SCHEMA.as_bytes())
        || bytes_eq_slice(schema, WC_WRAPPER_LINKED_SCHEMA.as_bytes())
    {
        Ok(ReceiptSchemaKindCore::WrapperReceipt)
    } else {
        Err(E_WC_RECEIPT_SCHEMA)
    }
}

/// Verifies all wrapper-receipt and `independent_kernel_recheck` policy requirements
/// (status, trust model, `nanoda_bin` 8 MiB stack, `con-ron` quorum, toolchain pins, axioms,
/// and export/axiom parity).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> spec_wrapper_recheck_valid(*w))
)]
pub const fn verify_wrapper_recheck_policy_core(
    w: &WrapperRecheckPolicyInput,
) -> Result<(), &'static str> {
    if !(w.status_verified && w.verified_flag) {
        return Err(E_WC_RECEIPT_STATUS);
    }
    if !w.trust_model_matches {
        return Err(E_WC_RECEIPT_TRUST_MODEL);
    }
    if !(w.nanoda_passed && w.leanchecker_paranoid_passed) {
        return Err(E_WC_KERNEL_FAILED);
    }
    if w.nanoda_stack_size_bytes != WC_NANODA_STACK_BYTES {
        return Err(E_WC_RECEIPT_STACK_LIMIT);
    }
    if !w.con_ron_passed_is_true {
        return Err(E_WC_CON_RON_REQUIRED);
    }
    if !(w.leanexport_pin_matches && w.nanoda_pin_matches && w.leanchecker_pin_matches) {
        return Err(E_WC_RECEIPT_TOOLCHAIN_PIN);
    }
    if !w.recheck_axioms_permitted {
        return Err(E_WC_RECEIPT_FORBIDDEN_AXIOM);
    }
    if !(w.export_blake3_matches && w.axioms_match_receipt) {
        return Err(E_WC_RECEIPT_MISMATCH);
    }
    Ok(())
}

/// Verifies manifest semantics-closure binding (and base-closure parity for Option B exports).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_manifest_closure_ok(
                source_matches,
                is_option_b_verified_export,
                base_matches,
            )
    )
)]
pub const fn verify_manifest_closure_binding_core(
    source_matches: bool,
    is_option_b_verified_export: bool,
    base_matches: bool,
) -> Result<(), &'static str> {
    if source_matches && (!is_option_b_verified_export || base_matches) {
        Ok(())
    } else {
        Err(E_WC_MANIFEST_CLOSURE_MISMATCH)
    }
}

/// Verifies required CLI flags for `verify-lms-manifest` and `verify-receipt`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match cmd {
                WitnessCliSubcommandCore::VerifyLmsManifest =>
                    res.is_ok() <==> (has_primary && has_lms_pubkey),
                WitnessCliSubcommandCore::VerifyReceipt =>
                    res.is_ok() <==> has_primary,
            }
    )
)]
pub const fn check_witness_cli_required_flags_core(
    cmd: WitnessCliSubcommandCore,
    has_primary: bool,
    has_lms_pubkey: bool,
) -> Result<(), &'static str> {
    match cmd {
        WitnessCliSubcommandCore::VerifyLmsManifest => {
            if has_primary && has_lms_pubkey {
                Ok(())
            } else {
                Err(E_WC_USAGE)
            }
        }
        WitnessCliSubcommandCore::VerifyReceipt => {
            if has_primary {
                Ok(())
            } else {
                Err(E_WC_USAGE)
            }
        }
    }
}

/// Verifies `noble-witness-check` self-disclosure invariants (zero unsafe, zero compiler deps,
/// strict 8 MiB `nanoda_bin` stack, pinned dependency lists).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (forbid_unsafe
                && zero_compiler_deps
                && nanoda_stack_bytes == WC_NANODA_STACK_BYTES
                && allowed_dep_count == 7usize
                && forbidden_dep_count == 4usize)
    )
)]
pub const fn verify_self_disclosure_invariants_core(
    forbid_unsafe: bool,
    zero_compiler_deps: bool,
    nanoda_stack_bytes: u64,
    allowed_dep_count: usize,
    forbidden_dep_count: usize,
) -> bool {
    forbid_unsafe
        && zero_compiler_deps
        && nanoda_stack_bytes == WC_NANODA_STACK_BYTES
        && allowed_dep_count == 7usize
        && forbidden_dep_count == 4usize
}

/// Master `noble-witness-check` receipt & CLI policy validator. Mints
/// [`VerifiedWitnessCliPolicyWitness`] ONLY after enforcing wrapper recheck quorum, permitted
/// Lean axioms, LMS envelope presence, and manifest closure binding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(wit) => spec_wc_wit_schema_kind(wit) == inp.schema_kind
                    && spec_wc_wit_all_expected_pins_supplied(wit)
                        == (inp.has_expected_artifact_pin && inp.has_expected_claim_pin)
                    && spec_wc_wit_nanoda_stack_size_bytes(wit) == WC_NANODA_STACK_BYTES
                    && spec_wc_wit_axioms_permitted(wit)
                    && (inp.schema_kind == ReceiptSchemaKindCore::WrapperReceipt
                        ==> spec_wc_wit_wrapper_recheck_verified(wit))
                    && (inp.schema_kind == ReceiptSchemaKindCore::LmsSignedReceiptEnvelope
                        ==> spec_wc_wit_lms_envelope_required(wit))
                    && (inp.has_manifest_binding ==> spec_wc_wit_manifest_closure_bound(wit)),
                Err(_) => true,
            }
    )
)]
pub fn verify_witness_receipt_and_cli_policy_core(
    inp: &ReceiptPolicyInput,
    wrapper: Option<&WrapperRecheckPolicyInput>,
) -> Result<VerifiedWitnessCliPolicyWitness, &'static str> {
    let wrapper_recheck_verified = match inp.schema_kind {
        ReceiptSchemaKindCore::WrapperReceipt => {
            let w = match wrapper {
                Some(v) => v,
                None => return Err(E_WC_RECEIPT_PARSE),
            };
            verify_wrapper_recheck_policy_core(w)?;
            true
        }
        ReceiptSchemaKindCore::DirectReleaseReceipt
        | ReceiptSchemaKindCore::LmsSignedReceiptEnvelope => false,
    };
    let lms_envelope_required = match inp.schema_kind {
        ReceiptSchemaKindCore::LmsSignedReceiptEnvelope => {
            if !inp.has_lms_envelope {
                return Err(E_WC_MISSING_LMS_PUBKEY);
            }
            true
        }
        ReceiptSchemaKindCore::DirectReleaseReceipt | ReceiptSchemaKindCore::WrapperReceipt => {
            false
        }
    };
    if !inp.receipt_axioms_permitted {
        return Err(E_WC_RECEIPT_FORBIDDEN_AXIOM);
    }
    let manifest_closure_bound = if inp.has_manifest_binding {
        verify_manifest_closure_binding_core(
            inp.manifest_source_closure_matches,
            inp.is_option_b_verified_export,
            inp.manifest_base_closure_matches,
        )?;
        true
    } else {
        false
    };
    Ok(VerifiedWitnessCliPolicyWitness {
        schema_kind: inp.schema_kind,
        all_expected_pins_supplied: inp.has_expected_artifact_pin && inp.has_expected_claim_pin,
        lms_envelope_required,
        manifest_closure_bound,
        wrapper_recheck_verified,
        nanoda_stack_size_bytes: WC_NANODA_STACK_BYTES,
        axioms_permitted: true,
    })
}

// ============================================================================
// Part D: Pure `#![no_std]` Strict JSON BoundExpr RPN Parser, Affine Crossing
// Row Synthesizer, and Wrapper-Receipt Strict JSON Policy Parser
// ============================================================================

/// Post-order (RPN) instruction emitted by [`parse_bound_expr_json_core`] for
/// stack-safe `#![no_std]` materialization of `BoundExpr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundExprRpnOp {
    Const(u64),
    Var(usize, usize),
    Linear(u64, usize, usize, u64),
    Affine2(u64, usize, usize, u64, usize, usize, u64),
    Add,
    Mul,
    Max,
    Sum(usize),
}

/// Extracted spans from a Verus-verified wrapper receipt (`parse_and_verify_wrapper_receipt_json_core`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedWrapperReceiptSpans {
    pub release_receipt_off: usize,
    pub release_receipt_end: usize,
    pub recheck_export_off: usize,
    pub recheck_export_end: usize,
    pub recheck_axioms_off: usize,
    pub recheck_axioms_end: usize,
    pub policy_input: WrapperRecheckPolicyInput,
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos <= raw@.len(),
        ensures
            match res {
                Ok((s, e, next)) => pos < s && s <= e && e < next && next <= raw@.len(),
                Err(_) => true,
            }
    )
)]
fn parse_json_str_span(raw: &[u8], pos: usize) -> Result<(usize, usize, usize), &'static str> {
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() || raw[p] != 0x22u8 {
        return Err(E_BOUND_JSON_INVALID);
    }
    let end = match scan_json_string_end(raw, p) {
        Ok(e) => e,
        Err(_) => return Err(E_BOUND_JSON_INVALID),
    };
    if end < p + 2usize || end > raw.len() {
        return Err(E_BOUND_JSON_INVALID);
    }
    Ok((p + 1usize, end - 1usize, end))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos <= raw@.len() && depth <= MAX_BOUND_EXPR_DEPTH + 4usize,
        ensures
            match res {
                Ok(next) => pos < next && next <= raw@.len(),
                Err(_) => true,
            },
        decreases MAX_BOUND_EXPR_DEPTH + 5usize - depth, raw@.len() - pos,
    )
)]
fn skip_json_val(raw: &[u8], pos: usize, depth: usize) -> Result<usize, &'static str> {
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() {
        return Err(E_BOUND_JSON_INVALID);
    }
    let b = raw[p];
    if b == 0x22u8 {
        let (_, _, end) = parse_json_str_span(raw, p)?;
        return Ok(end);
    }
    if b == 0x7bu8 || b == 0x5bu8 {
        if depth >= MAX_BOUND_EXPR_DEPTH + 4usize {
            return Err(E_BOUND_MAX_DEPTH);
        }
        let close = if b == 0x7bu8 { 0x7du8 } else { 0x5du8 };
        let mut cur = skip_json_ws(raw, p + 1usize);
        if cur < raw.len() && raw[cur] == close {
            return Ok(cur + 1usize);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pos <= p,
                p < cur <= raw@.len(),
                depth < MAX_BOUND_EXPR_DEPTH + 4usize,
            decreases raw@.len() - cur,
        ))]
        while cur < raw.len() {
            if b == 0x7bu8 {
                let (_, _, ke) = parse_json_str_span(raw, cur)?;
                let col = skip_json_ws(raw, ke);
                if col >= raw.len() || raw[col] != 0x3au8 {
                    return Err(E_BOUND_JSON_INVALID);
                }
                cur = skip_json_val(raw, col + 1usize, depth + 1usize)?;
            } else {
                cur = skip_json_val(raw, cur, depth + 1usize)?;
            }
            let after = skip_json_ws(raw, cur);
            if after >= raw.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            if raw[after] == close {
                return Ok(after + 1usize);
            }
            if raw[after] != 0x2cu8 {
                return Err(E_BOUND_JSON_INVALID);
            }
            cur = skip_json_ws(raw, after + 1usize);
        }
        return Err(E_BOUND_JSON_INVALID);
    }
    if b == 0x74u8 {
        if raw.len() - p >= 4usize && bytes_eq_slice(&raw[p..p + 4usize], "true".as_bytes()) {
            return Ok(p + 4usize);
        }
        return Err(E_BOUND_JSON_INVALID);
    }
    if b == 0x66u8 {
        if raw.len() - p >= 5usize && bytes_eq_slice(&raw[p..p + 5usize], "false".as_bytes()) {
            return Ok(p + 5usize);
        }
        return Err(E_BOUND_JSON_INVALID);
    }
    if b == 0x6eu8 {
        if raw.len() - p >= 4usize && bytes_eq_slice(&raw[p..p + 4usize], "null".as_bytes()) {
            return Ok(p + 4usize);
        }
        return Err(E_BOUND_JSON_INVALID);
    }
    match scan_json_int_token(raw, p) {
        Ok((end, _)) => {
            if end > p && end <= raw.len() {
                Ok(end)
            } else {
                Err(E_BOUND_JSON_INVALID)
            }
        }
        Err(_) => Err(E_BOUND_JSON_INVALID),
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos <= raw@.len() && depth <= MAX_BOUND_EXPR_DEPTH + 1usize && out_len <= out@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((next, written)) => pos < next && next <= raw@.len() && written <= final(out)@.len(),
                Err(_) => true,
            },
        decreases MAX_BOUND_EXPR_DEPTH + 2usize - depth, raw@.len() - pos,
    )
)]
fn parse_bound_node_rec(
    raw: &[u8],
    pos: usize,
    depth: usize,
    out: &mut [BoundExprRpnOp],
    out_len: usize,
) -> Result<(usize, usize), &'static str> {
    if depth > MAX_BOUND_EXPR_DEPTH {
        return Err(E_BOUND_MAX_DEPTH);
    }
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() || raw[p] != 0x7bu8 {
        return Err(E_BOUND_JSON_INVALID);
    }
    let mut cur = skip_json_ws(raw, p + 1usize);
    if cur >= raw.len() || raw[cur] == 0x7du8 {
        return Err(E_BOUND_JSON_INVALID);
    }
    let mut mask: u32 = 0u32;
    let mut op_span: (usize, usize) = (0usize, 0usize);
    let mut val_u64: u64 = 0u64;
    let mut coeff_u64: u64 = 0u64;
    let mut coeff_a_u64: u64 = 0u64;
    let mut coeff_b_u64: u64 = 0u64;
    let mut offset_u64: u64 = 0u64;
    let mut var_span: (usize, usize) = (0usize, 0usize);
    let mut var_a_span: (usize, usize) = (0usize, 0usize);
    let mut var_b_span: (usize, usize) = (0usize, 0usize);
    let mut lhs_pos: usize = 0usize;
    let mut rhs_pos: usize = 0usize;
    let mut terms_pos: usize = 0usize;
    let mut obj_end: usize = 0usize;
    let mut found_end = false;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= p,
            p < cur <= raw@.len(),
            depth <= MAX_BOUND_EXPR_DEPTH,
            out@.len() == old(out)@.len(),
            op_span.0 <= op_span.1 && op_span.1 <= raw@.len(),
            var_span.0 <= var_span.1 && var_span.1 <= raw@.len(),
            var_a_span.0 <= var_a_span.1 && var_a_span.1 <= raw@.len(),
            var_b_span.0 <= var_b_span.1 && var_b_span.1 <= raw@.len(),
            lhs_pos <= raw@.len(),
            rhs_pos <= raw@.len(),
            terms_pos <= raw@.len(),
            !found_end || (pos < obj_end && obj_end <= raw@.len()),
        decreases raw@.len() - cur,
    ))]
    while cur < raw.len() {
        let (ks, ke, after_k) = parse_json_str_span(raw, cur)?;
        let col = skip_json_ws(raw, after_k);
        if col >= raw.len() || raw[col] != 0x3au8 {
            return Err(E_BOUND_JSON_INVALID);
        }
        let vpos = skip_json_ws(raw, col + 1usize);
        if vpos >= raw.len() {
            return Err(E_BOUND_JSON_INVALID);
        }
        let key = &raw[ks..ke];
        let next_pos = if bytes_eq_slice(key, "op".as_bytes()) {
            mask = mask | 1u32;
            let (s, e, np) = parse_json_str_span(raw, vpos)?;
            op_span = (s, e);
            np
        } else if bytes_eq_slice(key, "value".as_bytes()) {
            mask = mask | 2u32;
            let (v, np) = scan_bound_json_u64_token_core(raw, vpos)?;
            val_u64 = v;
            np
        } else if bytes_eq_slice(key, "var".as_bytes()) {
            mask = mask | 4u32;
            let (s, e, np) = parse_json_str_span(raw, vpos)?;
            var_span = (s, e);
            np
        } else if bytes_eq_slice(key, "coeff".as_bytes()) {
            mask = mask | 8u32;
            let (v, np) = scan_bound_json_u64_token_core(raw, vpos)?;
            coeff_u64 = v;
            np
        } else if bytes_eq_slice(key, "offset".as_bytes()) {
            mask = mask | 16u32;
            let (v, np) = scan_bound_json_u64_token_core(raw, vpos)?;
            offset_u64 = v;
            np
        } else if bytes_eq_slice(key, "coeff_a".as_bytes()) {
            mask = mask | 32u32;
            let (v, np) = scan_bound_json_u64_token_core(raw, vpos)?;
            coeff_a_u64 = v;
            np
        } else if bytes_eq_slice(key, "var_a".as_bytes()) {
            mask = mask | 64u32;
            let (s, e, np) = parse_json_str_span(raw, vpos)?;
            var_a_span = (s, e);
            np
        } else if bytes_eq_slice(key, "coeff_b".as_bytes()) {
            mask = mask | 128u32;
            let (v, np) = scan_bound_json_u64_token_core(raw, vpos)?;
            coeff_b_u64 = v;
            np
        } else if bytes_eq_slice(key, "var_b".as_bytes()) {
            mask = mask | 256u32;
            let (s, e, np) = parse_json_str_span(raw, vpos)?;
            var_b_span = (s, e);
            np
        } else if bytes_eq_slice(key, "lhs".as_bytes()) {
            mask = mask | 512u32;
            lhs_pos = vpos;
            skip_json_val(raw, vpos, depth + 1usize)?
        } else if bytes_eq_slice(key, "rhs".as_bytes()) {
            mask = mask | 1024u32;
            rhs_pos = vpos;
            skip_json_val(raw, vpos, depth + 1usize)?
        } else if bytes_eq_slice(key, "terms".as_bytes()) {
            mask = mask | 2048u32;
            terms_pos = vpos;
            skip_json_val(raw, vpos, depth + 1usize)?
        } else {
            return Err(E_BOUND_JSON_INVALID);
        };
        let sep = skip_json_ws(raw, next_pos);
        if sep >= raw.len() {
            return Err(E_BOUND_JSON_INVALID);
        }
        if raw[sep] == 0x7du8 {
            obj_end = sep + 1usize;
            found_end = true;
            break;
        }
        if raw[sep] != 0x2cu8 {
            return Err(E_BOUND_JSON_INVALID);
        }
        cur = skip_json_ws(raw, sep + 1usize);
    }
    if !found_end || (mask & 1u32) == 0u32 {
        return Err(E_BOUND_JSON_INVALID);
    }
    let op = parse_bound_json_op_core(&raw[op_span.0..op_span.1])?;
    match op {
        BoundJsonOpCore::Const => {
            if mask != 3u32 || out_len >= out.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            out[out_len] = BoundExprRpnOp::Const(val_u64);
            Ok((obj_end, out_len + 1usize))
        }
        BoundJsonOpCore::Var => {
            if mask != 5u32 || out_len >= out.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            if !is_valid_bound_var_name_bytes(&raw[var_span.0..var_span.1]) {
                return Err(E_BOUND_UNKNOWN_VAR);
            }
            out[out_len] = BoundExprRpnOp::Var(var_span.0, var_span.1 - var_span.0);
            Ok((obj_end, out_len + 1usize))
        }
        BoundJsonOpCore::Linear => {
            if mask != (1u32 | 4u32 | 8u32 | 16u32) || out_len >= out.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            if !is_valid_bound_var_name_bytes(&raw[var_span.0..var_span.1]) {
                return Err(E_BOUND_UNKNOWN_VAR);
            }
            out[out_len] =
                BoundExprRpnOp::Linear(coeff_u64, var_span.0, var_span.1 - var_span.0, offset_u64);
            Ok((obj_end, out_len + 1usize))
        }
        BoundJsonOpCore::Affine2 => {
            if mask != (1u32 | 16u32 | 32u32 | 64u32 | 128u32 | 256u32) || out_len >= out.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            if !is_valid_bound_var_name_bytes(&raw[var_a_span.0..var_a_span.1])
                || !is_valid_bound_var_name_bytes(&raw[var_b_span.0..var_b_span.1])
            {
                return Err(E_BOUND_UNKNOWN_VAR);
            }
            out[out_len] = BoundExprRpnOp::Affine2(
                coeff_a_u64,
                var_a_span.0,
                var_a_span.1 - var_a_span.0,
                coeff_b_u64,
                var_b_span.0,
                var_b_span.1 - var_b_span.0,
                offset_u64,
            );
            Ok((obj_end, out_len + 1usize))
        }
        BoundJsonOpCore::Add | BoundJsonOpCore::Mul | BoundJsonOpCore::Max => {
            if mask != (1u32 | 512u32 | 1024u32) {
                return Err(E_BOUND_JSON_INVALID);
            }
            let (_, n1) = parse_bound_node_rec(raw, lhs_pos, depth + 1usize, out, out_len)?;
            let (_, n2) = parse_bound_node_rec(raw, rhs_pos, depth + 1usize, out, n1)?;
            if n2 >= out.len() {
                return Err(E_BOUND_JSON_INVALID);
            }
            out[n2] = match op {
                BoundJsonOpCore::Add => BoundExprRpnOp::Add,
                BoundJsonOpCore::Mul => BoundExprRpnOp::Mul,
                _ => BoundExprRpnOp::Max,
            };
            Ok((obj_end, n2 + 1usize))
        }
        BoundJsonOpCore::Sum => {
            if mask != (1u32 | 2048u32) {
                return Err(E_BOUND_JSON_INVALID);
            }
            if terms_pos >= raw.len() || raw[terms_pos] != 0x5bu8 {
                return Err(E_BOUND_JSON_INVALID);
            }
            let mut acur = skip_json_ws(raw, terms_pos + 1usize);
            let mut n = out_len;
            let mut count: usize = 0usize;
            if acur < raw.len() && raw[acur] == 0x5du8 {
                if n >= out.len() {
                    return Err(E_BOUND_JSON_INVALID);
                }
                out[n] = BoundExprRpnOp::Sum(0usize);
                return Ok((obj_end, n + 1usize));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    terms_pos < acur <= raw@.len(),
                    depth <= MAX_BOUND_EXPR_DEPTH,
                    pos < obj_end && obj_end <= raw@.len(),
                    out@.len() == old(out)@.len(),
                    n <= out@.len(),
                    count <= out@.len(),
                decreases raw@.len() - acur,
            ))]
            while acur < raw.len() {
                let (next_el, n_next) = parse_bound_node_rec(raw, acur, depth + 1usize, out, n)?;
                if count >= out.len() {
                    return Err(E_BOUND_JSON_INVALID);
                }
                n = n_next;
                count = count + 1usize;
                let asep = skip_json_ws(raw, next_el);
                if asep >= raw.len() {
                    return Err(E_BOUND_JSON_INVALID);
                }
                if raw[asep] == 0x5du8 {
                    if n >= out.len() {
                        return Err(E_BOUND_JSON_INVALID);
                    }
                    out[n] = BoundExprRpnOp::Sum(count);
                    return Ok((obj_end, n + 1usize));
                }
                if raw[asep] != 0x2cu8 {
                    return Err(E_BOUND_JSON_INVALID);
                }
                acur = skip_json_ws(raw, asep + 1usize);
            }
            Err(E_BOUND_JSON_INVALID)
        }
    }
}

/// Pure `#![no_std]` strict JSON parser for canonical `BoundExpr` JSON documents.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(n) => n <= final(out)@.len(),
                Err(_) => true,
            }
    )
)]
pub fn parse_bound_expr_json_core(
    raw: &[u8],
    out: &mut [BoundExprRpnOp],
) -> Result<usize, &'static str> {
    prevalidate_bound_json_doc_core(raw)?;
    let (end, n) = parse_bound_node_rec(raw, 0usize, 0usize, out, 0usize)?;
    let tail = skip_json_ws(raw, end);
    if tail != raw.len() {
        return Err(E_BOUND_JSON_INVALID);
    }
    Ok(n)
}

/// Evaluates affine residual difference `rest(rc, ro) - rest(lc, lo)` on one anchor point for
/// axis `axis` and produces up to 3 in-range crossing candidates.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            lc@.len() == rc@.len() && rc@.len() == anc_vals@.len() && axis < lc@.len(),
        ensures
            res <= 3usize,
            forall|k: int| 0 <= k < res ==> spec_param_range_contains(min, max, final(out)@[k]),
    )
)]
pub fn eval_affine_crossing_row_core(
    lc: &[i128],
    lo: i128,
    rc: &[i128],
    ro: i128,
    anc_vals: &[u64],
    axis: usize,
    min: u64,
    max: Option<u64>,
    out: &mut [u64; 3],
) -> usize {
    let da = match lc[axis].checked_sub(rc[axis]) {
        Some(v) => v,
        None => return 0usize,
    };
    if da == 0i128 {
        return 0usize;
    }
    let mut acc_l = lo;
    let mut acc_r = ro;
    let mut i: usize = 0usize;
    let n = lc.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == lc@.len() && n == rc@.len() && n == anc_vals@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i != axis {
            let v = anc_vals[i] as i128;
            let pl = match lc[i].checked_mul(v) {
                Some(x) => x,
                None => return 0usize,
            };
            acc_l = match acc_l.checked_add(pl) {
                Some(x) => x,
                None => return 0usize,
            };
            let pr = match rc[i].checked_mul(v) {
                Some(x) => x,
                None => return 0usize,
            };
            acc_r = match acc_r.checked_add(pr) {
                Some(x) => x,
                None => return 0usize,
            };
        }
        i = i + 1usize;
    }
    let db = match acc_r.checked_sub(acc_l) {
        Some(v) => v,
        None => return 0usize,
    };
    compute_affine_crossing_candidates_core(da, db, min, max, out)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos <= raw@.len(),
        ensures
            match res {
                Ok((_, next)) => pos < next && next <= raw@.len(),
                Err(_) => true,
            }
    )
)]
fn parse_json_bool_tok(raw: &[u8], pos: usize) -> Result<(bool, usize), &'static str> {
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() {
        return Err(E_WC_RECEIPT_PARSE);
    }
    if raw.len() - p >= 4usize && bytes_eq_slice(&raw[p..p + 4usize], "true".as_bytes()) {
        Ok((true, p + 4usize))
    } else if raw.len() - p >= 5usize && bytes_eq_slice(&raw[p..p + 5usize], "false".as_bytes()) {
        Ok((false, p + 5usize))
    } else {
        Err(E_WC_RECEIPT_PARSE)
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires pos <= raw@.len(),
        ensures
            match res {
                Ok((_, next)) => pos < next && next <= raw@.len(),
                Err(_) => true,
            }
    )
)]
fn parse_json_axioms_arr_ok(raw: &[u8], pos: usize) -> Result<(bool, usize), &'static str> {
    let p = skip_json_ws(raw, pos);
    if p >= raw.len() || raw[p] != 0x5bu8 {
        return Err(E_WC_RECEIPT_PARSE);
    }
    let mut cur = skip_json_ws(raw, p + 1usize);
    if cur < raw.len() && raw[cur] == 0x5du8 {
        return Ok((true, cur + 1usize));
    }
    let mut all_ok = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= p,
            p < cur <= raw@.len(),
        decreases raw@.len() - cur,
    ))]
    while cur < raw.len() {
        let (s, e, np) = match parse_json_str_span(raw, cur) {
            Ok(v) => v,
            Err(_) => return Err(E_WC_RECEIPT_PARSE),
        };
        if !is_permitted_release_axiom_bytes(&raw[s..e]) {
            all_ok = false;
        }
        let sep = skip_json_ws(raw, np);
        if sep >= raw.len() {
            return Err(E_WC_RECEIPT_PARSE);
        }
        if raw[sep] == 0x5du8 {
            return Ok((all_ok, sep + 1usize));
        }
        if raw[sep] != 0x2cu8 {
            return Err(E_WC_RECEIPT_PARSE);
        }
        cur = skip_json_ws(raw, sep + 1usize);
    }
    Err(E_WC_RECEIPT_PARSE)
}

/// Pure `#![no_std]` strict JSON parser & policy checker for wrapper receipts
/// (`independent_kernel_recheck` with `deny_unknown_fields`, status/trust-model/toolchain-pins,
/// and `release_receipt` span extraction).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sp) => sp.release_receipt_off <= sp.release_receipt_end
                    && sp.release_receipt_end <= raw@.len()
                    && sp.recheck_export_off <= sp.recheck_export_end
                    && sp.recheck_export_end <= raw@.len()
                    && sp.recheck_axioms_off <= sp.recheck_axioms_end
                    && sp.recheck_axioms_end <= raw@.len(),
                Err(_) => true,
            }
    )
)]
pub fn parse_and_verify_wrapper_receipt_json_core(
    raw: &[u8],
    expected_trust_model: &[u8],
    expected_leanexport: &[u8],
    expected_nanoda: &[u8],
    expected_paranoid: &[u8],
) -> Result<VerifiedWrapperReceiptSpans, &'static str> {
    if validate_strict_json_document(raw, MAX_BOUND_EXPR_DEPTH).is_err() {
        return Err(E_WC_INVALID_JSON);
    }
    let p = skip_json_ws(raw, 0usize);
    if p >= raw.len() || raw[p] != 0x7bu8 {
        return Err(E_WC_RECEIPT_PARSE);
    }
    let mut cur = skip_json_ws(raw, p + 1usize);
    let mut status_verified = false;
    let mut verified_flag = false;
    let mut trust_model_matches = false;
    let mut recheck_pos: usize = 0usize;
    let mut has_recheck = false;
    let mut rel_off: usize = 0usize;
    let mut rel_end: usize = 0usize;
    let mut has_rel = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p < cur <= raw@.len(),
            recheck_pos <= raw@.len(),
            rel_off <= rel_end && rel_end <= raw@.len(),
        decreases raw@.len() - cur,
    ))]
    while cur < raw.len() {
        if raw[cur] == 0x7du8 {
            break;
        }
        let (ks, ke, ak) = match parse_json_str_span(raw, cur) {
            Ok(v) => v,
            Err(_) => return Err(E_WC_RECEIPT_PARSE),
        };
        let col = skip_json_ws(raw, ak);
        if col >= raw.len() || raw[col] != 0x3au8 {
            return Err(E_WC_RECEIPT_PARSE);
        }
        let vpos = skip_json_ws(raw, col + 1usize);
        if vpos >= raw.len() {
            return Err(E_WC_RECEIPT_PARSE);
        }
        let key = &raw[ks..ke];
        let next_pos = if bytes_eq_slice(key, "status".as_bytes()) {
            if raw[vpos] == 0x22u8 {
                let (s, e, np) = match parse_json_str_span(raw, vpos) {
                    Ok(v) => v,
                    Err(_) => return Err(E_WC_RECEIPT_PARSE),
                };
                status_verified = bytes_eq_slice(&raw[s..e], "verified".as_bytes());
                np
            } else {
                match skip_json_val(raw, vpos, 1usize) {
                    Ok(np) => np,
                    Err(_) => return Err(E_WC_RECEIPT_PARSE),
                }
            }
        } else if bytes_eq_slice(key, "verified".as_bytes()) {
            if let Ok((b, np)) = parse_json_bool_tok(raw, vpos) {
                verified_flag = b;
                np
            } else {
                match skip_json_val(raw, vpos, 1usize) {
                    Ok(np) => np,
                    Err(_) => return Err(E_WC_RECEIPT_PARSE),
                }
            }
        } else if bytes_eq_slice(key, "trust_model".as_bytes()) {
            if raw[vpos] == 0x22u8 {
                let (s, e, np) = match parse_json_str_span(raw, vpos) {
                    Ok(v) => v,
                    Err(_) => return Err(E_WC_RECEIPT_PARSE),
                };
                trust_model_matches = bytes_eq_slice(&raw[s..e], expected_trust_model);
                np
            } else {
                match skip_json_val(raw, vpos, 1usize) {
                    Ok(np) => np,
                    Err(_) => return Err(E_WC_RECEIPT_PARSE),
                }
            }
        } else if bytes_eq_slice(key, "independent_kernel_recheck".as_bytes()) {
            recheck_pos = vpos;
            has_recheck = true;
            match skip_json_val(raw, vpos, 1usize) {
                Ok(np) => np,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            }
        } else if bytes_eq_slice(key, "release_receipt".as_bytes()) {
            let np = match skip_json_val(raw, vpos, 1usize) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            rel_off = vpos;
            rel_end = np;
            has_rel = true;
            np
        } else {
            match skip_json_val(raw, vpos, 1usize) {
                Ok(np) => np,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            }
        };
        let sep = skip_json_ws(raw, next_pos);
        if sep >= raw.len() {
            return Err(E_WC_RECEIPT_PARSE);
        }
        if raw[sep] == 0x7du8 {
            break;
        }
        if raw[sep] != 0x2cu8 {
            return Err(E_WC_RECEIPT_PARSE);
        }
        cur = skip_json_ws(raw, sep + 1usize);
    }
    if !(status_verified && verified_flag) {
        return Err(E_WC_RECEIPT_STATUS);
    }
    if !trust_model_matches {
        return Err(E_WC_RECEIPT_TRUST_MODEL);
    }
    if !has_recheck || !has_rel || recheck_pos >= raw.len() || raw[recheck_pos] != 0x7bu8 {
        return Err(E_WC_RECEIPT_PARSE);
    }
    let mut rcur = skip_json_ws(raw, recheck_pos + 1usize);
    let mut rmask: u32 = 0u32;
    let mut nanoda_passed = false;
    let mut paranoid_passed = false;
    let mut stack_bytes: u64 = 0u64;
    let mut con_ron_true = false;
    let mut recheck_axioms_ok = false;
    let mut exp_off: usize = 0usize;
    let mut exp_end: usize = 0usize;
    let mut ax_off: usize = 0usize;
    let mut ax_end: usize = 0usize;
    let mut le_pin = false;
    let mut na_pin = false;
    let mut pa_pin = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            recheck_pos < rcur <= raw@.len(),
            exp_off <= exp_end && exp_end <= raw@.len(),
            ax_off <= ax_end && ax_end <= raw@.len(),
        decreases raw@.len() - rcur,
    ))]
    while rcur < raw.len() {
        if raw[rcur] == 0x7du8 {
            break;
        }
        let (ks, ke, ak) = match parse_json_str_span(raw, rcur) {
            Ok(v) => v,
            Err(_) => return Err(E_WC_RECEIPT_PARSE),
        };
        let col = skip_json_ws(raw, ak);
        if col >= raw.len() || raw[col] != 0x3au8 {
            return Err(E_WC_RECEIPT_PARSE);
        }
        let vpos = skip_json_ws(raw, col + 1usize);
        if vpos >= raw.len() {
            return Err(E_WC_RECEIPT_PARSE);
        }
        let key = &raw[ks..ke];
        let next_pos = if bytes_eq_slice(key, "nanoda_passed".as_bytes()) {
            rmask = rmask | 1u32;
            let (b, np) = parse_json_bool_tok(raw, vpos)?;
            nanoda_passed = b;
            np
        } else if bytes_eq_slice(key, "leanchecker_paranoid_passed".as_bytes()) {
            rmask = rmask | 2u32;
            let (b, np) = parse_json_bool_tok(raw, vpos)?;
            paranoid_passed = b;
            np
        } else if bytes_eq_slice(key, "nanoda_stack_size_bytes".as_bytes()) {
            rmask = rmask | 4u32;
            let (end, is_neg) = match scan_json_int_token(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            if is_neg || end <= vpos || end > raw.len() {
                return Err(E_WC_RECEIPT_PARSE);
            }
            stack_bytes = match parse_strict_u64_decimal(&raw[vpos..end]) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            end
        } else if bytes_eq_slice(key, "con_ron_passed".as_bytes()) {
            if raw.len() - vpos >= 4usize
                && bytes_eq_slice(&raw[vpos..vpos + 4usize], "null".as_bytes())
            {
                con_ron_true = false;
                vpos + 4usize
            } else {
                let (b, np) = parse_json_bool_tok(raw, vpos)?;
                con_ron_true = b;
                np
            }
        } else if bytes_eq_slice(key, "axioms".as_bytes()) {
            rmask = rmask | 8u32;
            let (ok, np) = parse_json_axioms_arr_ok(raw, vpos)?;
            recheck_axioms_ok = ok;
            ax_off = vpos;
            ax_end = np;
            np
        } else if bytes_eq_slice(key, "export_blake3".as_bytes()) {
            rmask = rmask | 16u32;
            let (s, e, np) = match parse_json_str_span(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            exp_off = s;
            exp_end = e;
            np
        } else if bytes_eq_slice(key, "leanexport_sha256".as_bytes()) {
            rmask = rmask | 32u32;
            let (s, e, np) = match parse_json_str_span(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            le_pin = bytes_eq_slice(&raw[s..e], expected_leanexport);
            np
        } else if bytes_eq_slice(key, "nanoda_sha256".as_bytes()) {
            rmask = rmask | 64u32;
            let (s, e, np) = match parse_json_str_span(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            na_pin = bytes_eq_slice(&raw[s..e], expected_nanoda);
            np
        } else if bytes_eq_slice(key, "leanchecker_paranoid_sha256".as_bytes()) {
            rmask = rmask | 128u32;
            let (s, e, np) = match parse_json_str_span(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_PARSE),
            };
            pa_pin = bytes_eq_slice(&raw[s..e], expected_paranoid);
            np
        } else {
            return Err(E_WC_RECEIPT_PARSE);
        };
        let sep = skip_json_ws(raw, next_pos);
        if sep >= raw.len() {
            return Err(E_WC_RECEIPT_PARSE);
        }
        if raw[sep] == 0x7du8 {
            break;
        }
        if raw[sep] != 0x2cu8 {
            return Err(E_WC_RECEIPT_PARSE);
        }
        rcur = skip_json_ws(raw, sep + 1usize);
    }
    if rmask != 0xffu32 {
        return Err(E_WC_RECEIPT_PARSE);
    }
    let policy_input = WrapperRecheckPolicyInput {
        status_verified,
        verified_flag,
        trust_model_matches,
        nanoda_passed,
        leanchecker_paranoid_passed: paranoid_passed,
        nanoda_stack_size_bytes: stack_bytes,
        con_ron_passed_is_true: con_ron_true,
        leanexport_pin_matches: le_pin,
        nanoda_pin_matches: na_pin,
        leanchecker_pin_matches: pa_pin,
        recheck_axioms_permitted: recheck_axioms_ok,
        export_blake3_matches: true,
        axioms_match_receipt: true,
    };
    verify_wrapper_recheck_policy_core(&policy_input)?;
    Ok(VerifiedWrapperReceiptSpans {
        release_receipt_off: rel_off,
        release_receipt_end: rel_end,
        recheck_export_off: exp_off,
        recheck_export_end: exp_end,
        recheck_axioms_off: ax_off,
        recheck_axioms_end: ax_end,
        policy_input,
    })
}

/// Validates a strict JSON receipt envelope and extracts its classified schema kind and byte span.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, s, e)) => s <= e && e <= raw@.len(),
                Err(_) => true,
            }
    )
)]
pub fn parse_receipt_envelope_header_core(
    raw: &[u8],
) -> Result<(ReceiptSchemaKindCore, usize, usize), &'static str> {
    match validate_strict_json_document(raw, MAX_BOUND_EXPR_DEPTH) {
        Ok(()) => {}
        Err(crate::tcb_parsers::strict_json_core::StrictJsonCoreError::DuplicateKey) => {
            return Err(E_WC_DUPLICATE_JSON_KEY);
        }
        Err(_) => return Err(E_WC_INVALID_JSON),
    }
    let p = skip_json_ws(raw, 0usize);
    if p >= raw.len() || raw[p] != 0x7bu8 {
        return Err(E_WC_RECEIPT_SCHEMA);
    }
    let mut cur = skip_json_ws(raw, p + 1usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p < cur <= raw@.len(),
        decreases raw@.len() - cur,
    ))]
    while cur < raw.len() {
        if raw[cur] == 0x7du8 {
            break;
        }
        let (ks, ke, ak) = match parse_json_str_span(raw, cur) {
            Ok(v) => v,
            Err(_) => return Err(E_WC_INVALID_JSON),
        };
        let col = skip_json_ws(raw, ak);
        if col >= raw.len() || raw[col] != 0x3au8 {
            return Err(E_WC_INVALID_JSON);
        }
        let vpos = skip_json_ws(raw, col + 1usize);
        if vpos >= raw.len() {
            return Err(E_WC_INVALID_JSON);
        }
        if bytes_eq_slice(&raw[ks..ke], "schema".as_bytes()) {
            let (s, e, _) = match parse_json_str_span(raw, vpos) {
                Ok(v) => v,
                Err(_) => return Err(E_WC_RECEIPT_SCHEMA),
            };
            let kind = classify_receipt_schema_bytes(&raw[s..e])?;
            return Ok((kind, s, e));
        }
        let np = match skip_json_val(raw, vpos, 1usize) {
            Ok(v) => v,
            Err(_) => return Err(E_WC_INVALID_JSON),
        };
        let sep = skip_json_ws(raw, np);
        if sep >= raw.len() || raw[sep] == 0x7du8 {
            break;
        }
        if raw[sep] != 0x2cu8 {
            return Err(E_WC_INVALID_JSON);
        }
        cur = skip_json_ws(raw, sep + 1usize);
    }
    Err(E_WC_RECEIPT_SCHEMA)
}

/// Compact witness-minting entrypoint for `noble-witness-check::verify_receipt_json`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_receipt_policy_compact_core(
    kind: ReceiptSchemaKindCore,
    ax_ok: bool,
    has_art_pin: bool,
    has_claim_pin: bool,
    has_lms: bool,
    has_mb: bool,
    src_ok: bool,
    is_optb: bool,
    base_ok: bool,
    wrapper: Option<&WrapperRecheckPolicyInput>,
) -> Result<VerifiedWitnessCliPolicyWitness, &'static str> {
    let inp = ReceiptPolicyInput {
        schema_kind: kind,
        receipt_axioms_permitted: ax_ok,
        has_expected_artifact_pin: has_art_pin,
        has_expected_claim_pin: has_claim_pin,
        has_lms_envelope: has_lms,
        has_manifest_binding: has_mb,
        manifest_source_closure_matches: src_ok,
        is_option_b_verified_export: is_optb,
        manifest_base_closure_matches: base_ok,
    };
    verify_witness_receipt_and_cli_policy_core(&inp, wrapper)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            1usize <= d && d <= 16usize && n_pts <= max_pts && max_pts <= 512usize
                && max_pts * d <= out@.len()
                && cand@.len() == d,
        ensures
            final(out)@.len() == old(out)@.len(),
            n_pts <= res && res <= max_pts,
    )
)]
fn push_unique_pt_row(
    out: &mut [u64],
    n_pts: usize,
    max_pts: usize,
    d: usize,
    cand: &[u64],
) -> usize {
    let olen = out.len();
    let mut p: usize = 0usize;
    let mut base: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= p <= n_pts <= max_pts <= 512usize,
            1usize <= d <= 16usize,
            olen == out@.len(),
            base == p * d,
            base + (n_pts - p) * d <= max_pts * d,
            max_pts * d <= olen,
            cand@.len() == d,
        decreases n_pts - p,
    ))]
    while p < n_pts {
        if d > olen - base {
            return n_pts;
        }
        let mut eq = true;
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= d,
                0 <= p < n_pts <= max_pts <= 512usize,
                1usize <= d <= 16usize,
                base + d <= olen,
                olen == out@.len(),
                cand@.len() == d,
            decreases d - j,
        ))]
        while j < d {
            if out[base + j] != cand[j] {
                eq = false;
                break;
            }
            j = j + 1usize;
        }
        if eq {
            return n_pts;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((p + 1) * d == p * d + d) by (nonlinear_arith);
            assert((base + d) + (n_pts - (p + 1)) * d == base + (n_pts - p) * d)
                by (nonlinear_arith);
        };
        base = base + d;
        p = p + 1usize;
    }
    if n_pts >= max_pts || base > olen || d > olen - base {
        return n_pts;
    }
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= d,
            base + d <= olen,
            olen == out@.len(),
            cand@.len() == d,
        decreases d - k,
    ))]
    while k < d {
        out[base + k] = cand[k];
        k = k + 1usize;
    }
    n_pts + 1usize
}

/// Pure `#![no_std]` domain point synthesizer (anchors, per-axis probes, and affine crossings)
/// for domains with up to 16 variables. Emits deduplicated rows of length `d` into `out`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            mins@.len() == maxs@.len(),
            1usize <= mins@.len() && mins@.len() <= 16usize,
            max_pts <= 512usize,
            max_pts * mins@.len() <= out@.len(),
            !has_aff || (lc@.len() == mins@.len() && rc@.len() == mins@.len()),
            forall|i: int| #![trigger maxs@[i]] 0 <= i < mins@.len() ==> match maxs@[i] {
                Some(m) => mins@[i] <= m,
                None => true,
            },
        ensures
            final(out)@.len() == old(out)@.len(),
            res <= max_pts,
    )
)]
pub fn synth_domain_points_core(
    mins: &[u64],
    maxs: &[Option<u64>],
    has_aff: bool,
    lc: &[i128],
    lo: i128,
    rc: &[i128],
    ro: i128,
    out: &mut [u64],
    max_pts: usize,
) -> usize {
    let d = mins.len();
    let mut probes: [[u64; 5]; 16] = [[0u64; 5]; 16];
    let mut plens: [usize; 16] = [1usize; 16];
    let mut anc: [[u64; 16]; 3] = [[0u64; 16]; 3];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= d <= 16,
            d == mins@.len() && d == maxs@.len(),
            forall|k: int| 0 <= k < i ==> 1usize <= plens@[k] && plens@[k] <= 5usize,
            forall|k: int| #![trigger maxs@[k]] 0 <= k < d ==> match maxs@[k] {
                Some(m) => mins@[k] <= m,
                None => true,
            },
        decreases d - i,
    ))]
    while i < d {
        let mut pbuf = [0u64; 5];
        let k = compute_param_probe_vals_core(mins[i], maxs[i], &mut pbuf);
        probes[i] = pbuf;
        plens[i] = k;
        anc[0][i] = pbuf[0];
        anc[1][i] = pbuf[k / 2usize];
        anc[2][i] = pbuf[k - 1usize];
        i = i + 1usize;
    }
    let mut n_pts: usize = 0usize;
    let mut a: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= a <= 3,
            0 <= n_pts <= max_pts <= 512,
            1 <= d <= 16,
            max_pts * d <= out@.len(),
            out@.len() == old(out)@.len(),
        decreases 3 - a,
    ))]
    while a < 3usize {
        n_pts = push_unique_pt_row(out, n_pts, max_pts, d, &anc[a][0..d]);
        a = a + 1usize;
    }
    let mut ax: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= ax <= d <= 16,
            1 <= d,
            0 <= n_pts <= max_pts <= 512,
            max_pts * d <= out@.len(),
            out@.len() == old(out)@.len(),
            forall|k: int| 0 <= k < d ==> 1usize <= plens@[k] && plens@[k] <= 5usize,
        decreases d - ax,
    ))]
    while ax < d {
        let mut ai: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= ai <= 3,
                0 <= ax < d <= 16,
                0 <= n_pts <= max_pts <= 512,
                max_pts * d <= out@.len(),
                out@.len() == old(out)@.len(),
                1usize <= plens@[ax as int] && plens@[ax as int] <= 5usize,
            decreases 3 - ai,
        ))]
        while ai < 3usize {
            let mut pi: usize = 0usize;
            let pk = plens[ax];
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= pi <= pk <= 5,
                    0 <= ai < 3,
                    0 <= ax < d <= 16,
                    0 <= n_pts <= max_pts <= 512,
                    max_pts * d <= out@.len(),
                    out@.len() == old(out)@.len(),
                decreases pk - pi,
            ))]
            while pi < pk {
                let mut row = anc[ai];
                row[ax] = probes[ax][pi];
                n_pts = push_unique_pt_row(out, n_pts, max_pts, d, &row[0..d]);
                pi = pi + 1usize;
            }
            ai = ai + 1usize;
        }
        ax = ax + 1usize;
    }
    if has_aff {
        let mut ai: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= ai <= 3,
                1 <= d <= 16,
                d == mins@.len() && d == maxs@.len() && d == lc@.len() && d == rc@.len(),
                0 <= n_pts <= max_pts <= 512,
                max_pts * d <= out@.len(),
                out@.len() == old(out)@.len(),
            decreases 3 - ai,
        ))]
        while ai < 3usize {
            let mut cax: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= cax <= d <= 16,
                    0 <= ai < 3,
                    d == mins@.len() && d == maxs@.len() && d == lc@.len() && d == rc@.len(),
                    0 <= n_pts <= max_pts <= 512,
                    max_pts * d <= out@.len(),
                    out@.len() == old(out)@.len(),
                decreases d - cax,
            ))]
            while cax < d {
                let mut cb = [0u64; 3];
                let cn = eval_affine_crossing_row_core(
                    lc,
                    lo,
                    rc,
                    ro,
                    &anc[ai][0..d],
                    cax,
                    mins[cax],
                    maxs[cax],
                    &mut cb,
                );
                let mut ci: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        0 <= ci <= cn <= 3,
                        0 <= cax < d <= 16,
                        0 <= ai < 3,
                        0 <= n_pts <= max_pts <= 512,
                        max_pts * d <= out@.len(),
                        out@.len() == old(out)@.len(),
                    decreases cn - ci,
                ))]
                while ci < cn {
                    let mut row = anc[ai];
                    row[cax] = cb[ci];
                    n_pts = push_unique_pt_row(out, n_pts, max_pts, d, &row[0..d]);
                    ci = ci + 1usize;
                }
                cax = cax + 1usize;
            }
            ai = ai + 1usize;
        }
    }
    n_pts
}

// ============================================================================
// Targeted Re-Export Bundles (1-line clean imports per consumer module)
// ============================================================================

pub mod npkg_api {
    pub use super::{
        NpkgContainerFormat, NpkgCoreErrorKind, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode,
        NpkgLmsSigningInputs, NpkgLmsSigningInputsV2, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC,
        NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_FAT_MULTI_ISA,
        NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
        NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_KNOWN_FLAGS_MASK, NPKG_LMS_SIGNING_DOMAIN,
        NPKG_LMS_SIGNING_DOMAIN_V2, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_MAX_FILE_BYTES,
        NPKG_MAX_ISA_SLICES, NPKG_MAX_METADATA_BYTES, NPKG_MAX_SYMBOLS, NPKG_PAGE_SIZE,
        NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX, NPKG_VERSION, NPKG_VERSION_V2,
    };
}

pub mod bound_api {
    pub use super::{
        E_BOUND_ACCOUNTING_MISMATCH, E_BOUND_ACCOUNTING_UNIT_MISMATCH, E_BOUND_DOMAIN_MISMATCH,
        E_BOUND_EMPTY_DOMAIN, E_BOUND_INVALID_DOMAIN, E_BOUND_JSON_INVALID, E_BOUND_MAX_DEPTH,
        E_BOUND_MISSING_THEOREM_REF, E_BOUND_OUT_OF_DOMAIN, E_BOUND_OVERFLOW,
        E_BOUND_PLACEHOLDER_FORBIDDEN, E_BOUND_UNDECLARED_VAR, E_BOUND_UNIT_MISMATCH,
        E_BOUND_UNKNOWN_VAR, MAX_BOUND_EXPR_DEPTH, PROVEN_BOUND_DIGEST_DOMAIN,
    };
}

pub mod wc_api {
    pub use super::{
        EXPORT_DAG_UNREPLAYED_MODE, OFFLINE_FORMAT_VALIDATED_STATUS, OFFLINE_STRUCTURAL_MODE,
        SELF_DISCLOSURE_SCHEMA, TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
    };
}
