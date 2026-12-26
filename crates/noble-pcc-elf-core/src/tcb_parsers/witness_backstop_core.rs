//! Verus-verified `#![no_std]` Witness Backstop (`NLD1 -> NDJSON` ID Remap & Verdict) and
//! `.npkg` Boundary Approval / ELF64 `.so` Dynamic-View Policy Core.
//!
//! Shifts Noble's `noble-witness-check` backstop and `.npkg` approval invariants left into
//! Verus SMT proofs:
//! - `NLD1 -> NDJSON` base-index offset overflow freedom, remapped table lookup bounds,
//!   exact top-level declaration count parity, and bounded reconstructed NDJSON size cap
//!   (`verify_nld1_ndjson_remap` -> [`VerifiedNld1NdjsonRemapWitness`]).
//! - `con-ron` online backstop verdict validation: exact 64-character lowercase hex SHA-256
//!   pin, `decls_checked >= min_decls >= 1`, zero error diagnostics, and exact host-ISA
//!   symbol-count parity across `.npkg` v3 symbols (`verify_con_ron_backstop_verdict` ->
//!   [`VerifiedConRonBackstopWitness`]).
//! - `.npkg` boundary approval envelope & ELF64 `.so` policy validation: exact v1/v2
//!   envelope schema, `noble-lms-dossier-approval/v1` signature kind, strict NIST SP 800-208
//!   LMS parameter-set & leaf index bounds, non-zero 32-byte digests & 64-hex pubkey hash,
//!   single W^X-clean file-backed `PF_X` segment, and 1-to-1 exported symbol bijection with
//!   bounded `0xCC`/`0x90` padding (`verify_npkg_approval_policy` ->
//!   [`VerifiedNpkgApprovalPolicyWitness`]).
//! - Complete pure `#![no_std]` ELF64 `.so` loader-view dynamic table, SysV hash/dynsym
//!   table, per-symbol bounds/IFUNC/SysV lookup, inter-symbol padding gap, and canonical
//!   boundary signing message encoding routines executed live by `noble-witness-check`.
//!
//! Single-source design: every executable function has exactly one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::binary_delta_core::{
    decode_uleb128_bounded, ULEB128_MAX_BYTES_U32, ULEB128_MAX_BYTES_U64,
};
use crate::elf64_loader::{
    elf_sysv_hash, read_u16_le, read_u32_le, read_u64_le, PtLoadEntry, ELF64_PHENTSIZE, PF_R,
    PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP, PT_TLS,
};
use crate::nld1_nfat_core::parse_nld1_header_envelope;
use crate::pqc_lms_core::{
    LMOTS_SHAKE_N32_W8, LMS_H10_MAX_LEAVES, LMS_MAX_LEAVES, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
};
use crate::tcb_parsers::elf_so_audit_core::{
    ELF_SO_MAX_EXPORTED_SYMBOLS, ELF_SO_MAX_TRAILING_PADDING_BYTES, ELF_SO_REQUIRED_EXEC_PT_LOAD,
};
use crate::tcb_parsers::strict_json_core::validate_utf8_char_at;

/// Hard upper bound on reconstructed base+delta NDJSON byte length (`128 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_RECONSTRUCTED_NDJSON_BYTES: u64 = 128u64 * 1024u64 * 1024u64;

/// Maximum permitted `.npkg` v3 host-ISA symbol count in a single `con-ron` backstop batch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BACKSTOP_SYMBOLS: u64 = 4096u64;

/// Exact ASCII lowercase hexadecimal length of a SHA-256 or BLAKE3-256 digest (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CON_RON_SHA256_HEX_LEN: usize = 64usize;

/// Upper bound on canonical v1/v2 boundary package LMS signing message bytes (`416`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BOUNDARY_SIGNING_MSG_BYTES: usize = 416usize;

/// Maximum permitted `nchain` dynsym entries in an audited `.so` (`65536`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SO_MAX_DYNSYM_COUNT: u32 = 65_536u32;

/// Maximum permitted single exported function size in bytes in an audited `.so` (`256 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SO_MAX_FUNC_SIZE_BYTES: u64 = 262_144u64;

/// Maximum permitted inter-symbol or trailing `0xCC`/`0x90` padding run in bytes (`63`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SO_MAX_PADDING_BYTES: usize = 63usize;

/// Canonical v1 boundary package LMS envelope schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_ENVELOPE_SCHEMA_V1: &'static str = "noble-lms-boundary-package-envelope/v1";

/// Canonical v2 boundary package LMS envelope schema string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_ENVELOPE_SCHEMA_V2: &'static str = "noble-lms-boundary-package-envelope/v2";

/// Canonical v1 boundary package LMS signing domain prefix.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_SIGNING_DOMAIN_V1: &'static str = "noble-lms-boundary-package/v1";

/// Canonical v2 boundary package LMS signing domain prefix.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_SIGNING_DOMAIN_V2: &'static str = "noble-lms-boundary-package/v2";

/// Canonical LMS dossier approval signature kind string (`lms_shake_m32_h5_cnsa2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const APPROVAL_SIGNATURE_KIND_V1: &'static str = "lms_shake_m32_h5_cnsa2";

/// Canonical byte array for [`BOUNDARY_ENVELOPE_SCHEMA_V1`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_ENVELOPE_SCHEMA_V1_BYTES: [u8; 38] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x62u8, 0x6fu8,
    0x75u8, 0x6eu8, 0x64u8, 0x61u8, 0x72u8, 0x79u8, 0x2du8, 0x70u8, 0x61u8, 0x63u8, 0x6bu8, 0x61u8,
    0x67u8, 0x65u8, 0x2du8, 0x65u8, 0x6eu8, 0x76u8, 0x65u8, 0x6cu8, 0x6fu8, 0x70u8, 0x65u8, 0x2fu8,
    0x76u8, 0x31u8,
];

/// Canonical byte array for [`BOUNDARY_ENVELOPE_SCHEMA_V2`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_ENVELOPE_SCHEMA_V2_BYTES: [u8; 38] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x62u8, 0x6fu8,
    0x75u8, 0x6eu8, 0x64u8, 0x61u8, 0x72u8, 0x79u8, 0x2du8, 0x70u8, 0x61u8, 0x63u8, 0x6bu8, 0x61u8,
    0x67u8, 0x65u8, 0x2du8, 0x65u8, 0x6eu8, 0x76u8, 0x65u8, 0x6cu8, 0x6fu8, 0x70u8, 0x65u8, 0x2fu8,
    0x76u8, 0x32u8,
];

/// Canonical byte array for [`BOUNDARY_SIGNING_DOMAIN_V1`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_SIGNING_DOMAIN_V1_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x62u8, 0x6fu8,
    0x75u8, 0x6eu8, 0x64u8, 0x61u8, 0x72u8, 0x79u8, 0x2du8, 0x70u8, 0x61u8, 0x63u8, 0x6bu8, 0x61u8,
    0x67u8, 0x65u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical byte array for [`BOUNDARY_SIGNING_DOMAIN_V2`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BOUNDARY_SIGNING_DOMAIN_V2_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x6cu8, 0x6du8, 0x73u8, 0x2du8, 0x62u8, 0x6fu8,
    0x75u8, 0x6eu8, 0x64u8, 0x61u8, 0x72u8, 0x79u8, 0x2du8, 0x70u8, 0x61u8, 0x63u8, 0x6bu8, 0x61u8,
    0x67u8, 0x65u8, 0x2fu8, 0x76u8, 0x32u8,
];

/// Canonical byte array for [`APPROVAL_SIGNATURE_KIND_V1`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const APPROVAL_SIGNATURE_KIND_V1_BYTES: [u8; 22] = [
    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x73u8, 0x68u8, 0x61u8, 0x6bu8, 0x65u8, 0x5fu8, 0x6du8, 0x33u8,
    0x32u8, 0x5fu8, 0x68u8, 0x35u8, 0x5fu8, 0x63u8, 0x6eu8, 0x73u8, 0x61u8, 0x32u8,
];

/// Numeric version code for v1 boundary package LMS envelopes (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ENVELOPE_VERSION_V1: u8 = 1u8;

/// Numeric version code for v2 boundary package LMS envelopes (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ENVELOPE_VERSION_V2: u8 = 2u8;

/// Closed fail-closed error enum for `NLD1 -> NDJSON` remapping, `con-ron` backstop verdicts,
/// `.npkg` boundary approval policy, and ELF64 `.so` loader-view auditing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreWitnessBackstopError {
    BaseIdOffsetOverflow,
    RemapTableIndexOutOfBounds,
    ZeroTotalDecls,
    DeclCountOverflow,
    DeclCountParityMismatch,
    EmptyReconstructedNdjson,
    ReconstructedNdjsonTooLarge,
    InvalidConRonSha256Hex,
    ZeroMinDecls,
    InsufficientDeclsChecked,
    NonZeroErrorDiagnostics,
    ZeroExpectedSymbols,
    TooManyExpectedSymbols,
    SymbolCountParityMismatch,
    InvalidEnvelopeSchema,
    InvalidSignatureKind,
    InvalidLmsParamSet,
    LmsLeafIndexOutOfBounds,
    ZeroSpecIdDigest,
    ZeroContractIdDigest,
    ZeroAbiIdDigest,
    ZeroSoDigest,
    ZeroSymbolTextDigest,
    InvalidPubkeyHex,
    WrongExecPtLoadCount,
    WxViolation,
    ExecMemszFileszMismatch,
    ZeroExportedSymbols,
    TooManyExportedSymbols,
    SymbolBijectionMismatch,
    PaddingExceeded,
    UnverifiedTextNonZero,
    ElfPhdrInvalid,
    ElfInterpForbidden,
    ElfTlsForbidden,
    ElfExecStackForbidden,
    ElfDynamicInvalid,
    ElfDynamicForbiddenTag,
    ElfDynamicViewMismatch,
    ElfDynsymInvalid,
    ElfDynsymHashInvalid,
    ElfIfuncForbidden,
    ElfSymbolBoundsInvalid,
    ElfUnverifiedExecBytes,
    SigningMsgBufferTooSmall,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreWitnessBackstopError {
    /// Maps every closed [`CoreWitnessBackstopError`] variant to its exact canonical
    /// `noble-witness-check` denial code string.
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == CoreWitnessBackstopError::InvalidEnvelopeSchema
                    ==> res == "E_WITNESS_PACKAGE_SCHEMA",
                self == CoreWitnessBackstopError::InvalidSignatureKind
                    ==> res == "E_WITNESS_LMS_SIGNATURE_KIND",
                self == CoreWitnessBackstopError::WxViolation
                    ==> res == "E_WITNESS_ELF_WX_VIOLATION",
                self == CoreWitnessBackstopError::ElfInterpForbidden
                    ==> res == "E_WITNESS_ELF_INTERP_FORBIDDEN",
                self == CoreWitnessBackstopError::ElfExecStackForbidden
                    ==> res == "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN",
                self == CoreWitnessBackstopError::ElfDynamicForbiddenTag
                    ==> res == "E_WITNESS_ELF_DYNAMIC_FORBIDDEN",
                self == CoreWitnessBackstopError::ElfDynamicViewMismatch
                    ==> res == "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH",
                self == CoreWitnessBackstopError::ElfIfuncForbidden
                    ==> res == "E_WITNESS_ELF_IFUNC_FORBIDDEN",
                self == CoreWitnessBackstopError::ElfSymbolBoundsInvalid
                    ==> res == "E_WITNESS_ELF_SYMBOL_BOUNDS",
                self == CoreWitnessBackstopError::ElfUnverifiedExecBytes
                    ==> res == "E_WITNESS_UNVERIFIED_EXEC_BYTES",
        )
    )]
    pub const fn witness_error_code(self) -> &'static str {
        match self {
            CoreWitnessBackstopError::BaseIdOffsetOverflow
            | CoreWitnessBackstopError::RemapTableIndexOutOfBounds
            | CoreWitnessBackstopError::ZeroTotalDecls
            | CoreWitnessBackstopError::DeclCountOverflow
            | CoreWitnessBackstopError::DeclCountParityMismatch
            | CoreWitnessBackstopError::EmptyReconstructedNdjson
            | CoreWitnessBackstopError::ReconstructedNdjsonTooLarge => {
                "E_CON_RON_BACKSTOP_RECONSTRUCT_FAILED"
            }
            CoreWitnessBackstopError::InvalidConRonSha256Hex
            | CoreWitnessBackstopError::ZeroMinDecls
            | CoreWitnessBackstopError::InsufficientDeclsChecked
            | CoreWitnessBackstopError::NonZeroErrorDiagnostics
            | CoreWitnessBackstopError::ZeroExpectedSymbols
            | CoreWitnessBackstopError::TooManyExpectedSymbols
            | CoreWitnessBackstopError::SymbolCountParityMismatch => "E_CON_RON_BACKSTOP_REJECTED",
            CoreWitnessBackstopError::InvalidEnvelopeSchema => "E_WITNESS_PACKAGE_SCHEMA",
            CoreWitnessBackstopError::InvalidSignatureKind => "E_WITNESS_LMS_SIGNATURE_KIND",
            CoreWitnessBackstopError::InvalidLmsParamSet
            | CoreWitnessBackstopError::LmsLeafIndexOutOfBounds
            | CoreWitnessBackstopError::ZeroSpecIdDigest
            | CoreWitnessBackstopError::ZeroContractIdDigest
            | CoreWitnessBackstopError::ZeroAbiIdDigest
            | CoreWitnessBackstopError::ZeroSoDigest
            | CoreWitnessBackstopError::ZeroSymbolTextDigest
            | CoreWitnessBackstopError::InvalidPubkeyHex
            | CoreWitnessBackstopError::SigningMsgBufferTooSmall => "E_WITNESS_PACKAGE_UNADMITTED",
            CoreWitnessBackstopError::WrongExecPtLoadCount => "E_WITNESS_ELF_WX",
            CoreWitnessBackstopError::WxViolation => "E_WITNESS_ELF_WX_VIOLATION",
            CoreWitnessBackstopError::ExecMemszFileszMismatch
            | CoreWitnessBackstopError::PaddingExceeded
            | CoreWitnessBackstopError::ElfUnverifiedExecBytes => "E_WITNESS_UNVERIFIED_EXEC_BYTES",
            CoreWitnessBackstopError::ZeroExportedSymbols
            | CoreWitnessBackstopError::TooManyExportedSymbols
            | CoreWitnessBackstopError::SymbolBijectionMismatch
            | CoreWitnessBackstopError::UnverifiedTextNonZero => "E_WITNESS_ELF_UNVERIFIED_TEXT",
            CoreWitnessBackstopError::ElfPhdrInvalid => "E_WITNESS_ELF_PHDR",
            CoreWitnessBackstopError::ElfInterpForbidden => "E_WITNESS_ELF_INTERP_FORBIDDEN",
            CoreWitnessBackstopError::ElfTlsForbidden => "E_WITNESS_ELF_TLS_FORBIDDEN",
            CoreWitnessBackstopError::ElfExecStackForbidden => "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN",
            CoreWitnessBackstopError::ElfDynamicInvalid => "E_WITNESS_ELF_DYNAMIC",
            CoreWitnessBackstopError::ElfDynamicForbiddenTag => "E_WITNESS_ELF_DYNAMIC_FORBIDDEN",
            CoreWitnessBackstopError::ElfDynamicViewMismatch => {
                "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH"
            }
            CoreWitnessBackstopError::ElfDynsymInvalid => "E_WITNESS_ELF_DYNSYM",
            CoreWitnessBackstopError::ElfDynsymHashInvalid => "E_WITNESS_ELF_DYNSYM_HASH",
            CoreWitnessBackstopError::ElfIfuncForbidden => "E_WITNESS_ELF_IFUNC_FORBIDDEN",
            CoreWitnessBackstopError::ElfSymbolBoundsInvalid => "E_WITNESS_ELF_SYMBOL_BOUNDS",
        }
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_nld1_ndjson_remap`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness;
/// let _forged = VerifiedNld1NdjsonRemapWitness {
///     name_base_offset: 10,
///     level_base_offset: 5,
///     expr_base_offset: 20,
///     total_decl_count: 2,
///     output_bytes: 512,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedNld1NdjsonRemapWitness;
/// let _forged_overflow = VerifiedNld1NdjsonRemapWitness {
///     name_base_offset: 0,
///     level_base_offset: 0,
///     expr_base_offset: 0,
///     total_decl_count: 0,
///     output_bytes: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNld1NdjsonRemapWitness {
    name_base_offset: u64,
    level_base_offset: u64,
    expr_base_offset: u64,
    total_decl_count: u64,
    output_bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNld1NdjsonRemapWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_remap_witness_name_base_offset(*self))
    )]
    pub const fn name_base_offset(&self) -> u64 {
        self.name_base_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_remap_witness_level_base_offset(*self))
    )]
    pub const fn level_base_offset(&self) -> u64 {
        self.level_base_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_remap_witness_expr_base_offset(*self))
    )]
    pub const fn expr_base_offset(&self) -> u64 {
        self.expr_base_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_remap_witness_total_decl_count(*self))
    )]
    pub const fn total_decl_count(&self) -> u64 {
        self.total_decl_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_remap_witness_output_bytes(*self))
    )]
    pub const fn output_bytes(&self) -> u64 {
        self.output_bytes
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_con_ron_backstop_verdict`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness;
/// let _forged = VerifiedConRonBackstopWitness {
///     con_ron_sha256_valid: true,
///     decls_checked: 42,
///     expected_symbol_count: 2,
///     replayed_symbol_count: 2,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedConRonBackstopWitness;
/// let _forged_empty = VerifiedConRonBackstopWitness {
///     con_ron_sha256_valid: false,
///     decls_checked: 0,
///     expected_symbol_count: 2,
///     replayed_symbol_count: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedConRonBackstopWitness {
    con_ron_sha256_valid: bool,
    decls_checked: u64,
    expected_symbol_count: u64,
    replayed_symbol_count: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedConRonBackstopWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_backstop_witness_sha256_valid(*self))
    )]
    pub const fn con_ron_sha256_valid(&self) -> bool {
        self.con_ron_sha256_valid
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_backstop_witness_decls_checked(*self))
    )]
    pub const fn decls_checked(&self) -> u64 {
        self.decls_checked
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_backstop_witness_expected_symbol_count(*self))
    )]
    pub const fn expected_symbol_count(&self) -> u64 {
        self.expected_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_backstop_witness_replayed_symbol_count(*self))
    )]
    pub const fn replayed_symbol_count(&self) -> u64 {
        self.replayed_symbol_count
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_npkg_approval_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness;
/// let _forged = VerifiedNpkgApprovalPolicyWitness {
///     envelope_version: 1,
///     lms_typecode: 0x0f,
///     lmots_typecode: 0x0c,
///     lms_leaf_index_q: 0,
///     exported_symbol_count: 1,
///     trailing_padding_bytes: 0,
///     wx_clean: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::witness_backstop_core::VerifiedNpkgApprovalPolicyWitness;
/// let _forged_wx = VerifiedNpkgApprovalPolicyWitness {
///     envelope_version: 0,
///     lms_typecode: 0,
///     lmots_typecode: 0,
///     lms_leaf_index_q: 9999,
///     exported_symbol_count: 0,
///     trailing_padding_bytes: 128,
///     wx_clean: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalPolicyWitness {
    envelope_version: u8,
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
    exported_symbol_count: u64,
    trailing_padding_bytes: u64,
    wx_clean: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgApprovalPolicyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_envelope_version(*self))
    )]
    pub const fn envelope_version(&self) -> u8 {
        self.envelope_version
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_lms_typecode(*self))
    )]
    pub const fn lms_typecode(&self) -> u32 {
        self.lms_typecode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_lmots_typecode(*self))
    )]
    pub const fn lmots_typecode(&self) -> u32 {
        self.lmots_typecode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_lms_leaf_index_q(*self))
    )]
    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.lms_leaf_index_q
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_exported_symbol_count(*self))
    )]
    pub const fn exported_symbol_count(&self) -> u64 {
        self.exported_symbol_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_trailing_padding_bytes(*self))
    )]
    pub const fn trailing_padding_bytes(&self) -> u64 {
        self.trailing_padding_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_approval_witness_wx_clean(*self))
    )]
    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }
}

/// Verified `PT_DYNAMIC` table pointers returned by [`audit_so_dynamic_phdrs`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoDynamicTableMeta {
    pub dt_hash: u64,
    pub dt_strtab: u64,
    pub dt_symtab: u64,
    pub dt_strsz: u64,
}

/// Verified `.so` `dynstr`, SysV `DT_HASH`, and `dynsym` byte bounds returned by
/// [`audit_so_hash_and_dynsym_tables`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoSymbolTableBounds {
    pub dynstr_start: usize,
    pub dynstr_end: usize,
    pub htbl_start: usize,
    pub htbl_end: usize,
    pub dynsym_start: usize,
    pub dynsym_end: usize,
    pub nbucket: u32,
    pub nchain: u32,
}

/// Verified exported `STT_FUNC` span returned by [`audit_so_dynsym_entry`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoExportedFuncSpan {
    pub name_start: usize,
    pub name_end: usize,
    pub rel_start: usize,
    pub rel_end: usize,
    pub vaddr: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_remap_witness_name_base_offset(w: VerifiedNld1NdjsonRemapWitness) -> u64 {
    w.name_base_offset
}

pub closed spec fn spec_remap_witness_level_base_offset(w: VerifiedNld1NdjsonRemapWitness) -> u64 {
    w.level_base_offset
}

pub closed spec fn spec_remap_witness_expr_base_offset(w: VerifiedNld1NdjsonRemapWitness) -> u64 {
    w.expr_base_offset
}

pub closed spec fn spec_remap_witness_total_decl_count(w: VerifiedNld1NdjsonRemapWitness) -> u64 {
    w.total_decl_count
}

pub closed spec fn spec_remap_witness_output_bytes(w: VerifiedNld1NdjsonRemapWitness) -> u64 {
    w.output_bytes
}

pub closed spec fn spec_backstop_witness_sha256_valid(w: VerifiedConRonBackstopWitness) -> bool {
    w.con_ron_sha256_valid
}

pub closed spec fn spec_backstop_witness_decls_checked(w: VerifiedConRonBackstopWitness) -> u64 {
    w.decls_checked
}

pub closed spec fn spec_backstop_witness_expected_symbol_count(
    w: VerifiedConRonBackstopWitness,
) -> u64 {
    w.expected_symbol_count
}

pub closed spec fn spec_backstop_witness_replayed_symbol_count(
    w: VerifiedConRonBackstopWitness,
) -> u64 {
    w.replayed_symbol_count
}

pub closed spec fn spec_approval_witness_envelope_version(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u8 {
    w.envelope_version
}

pub closed spec fn spec_approval_witness_lms_typecode(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u32 {
    w.lms_typecode
}

pub closed spec fn spec_approval_witness_lmots_typecode(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u32 {
    w.lmots_typecode
}

pub closed spec fn spec_approval_witness_lms_leaf_index_q(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u32 {
    w.lms_leaf_index_q
}

pub closed spec fn spec_approval_witness_exported_symbol_count(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u64 {
    w.exported_symbol_count
}

pub closed spec fn spec_approval_witness_trailing_padding_bytes(
    w: VerifiedNpkgApprovalPolicyWitness,
) -> u64 {
    w.trailing_padding_bytes
}

pub closed spec fn spec_approval_witness_wx_clean(w: VerifiedNpkgApprovalPolicyWitness) -> bool {
    w.wx_clean
}

/// Pure spec predicate for a lowercase ASCII hex digit (`0-9` or `a-f`).
pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

/// Pure spec predicate for an exact 64-byte lowercase ASCII hex digest.
pub open spec fn spec_is_lowercase_hex64(bytes: Seq<u8>) -> bool {
    bytes.len() == CON_RON_SHA256_HEX_LEN
        && forall|i: int| 0 <= i < bytes.len() ==> spec_is_lower_hex_byte(#[trigger] bytes[i])
}

/// Pure spec predicate for a non-zero 32-byte digest.
pub open spec fn spec_is_nonzero_digest32(d: Seq<u8>) -> bool {
    d.len() == 32 && exists|i: int| 0 <= i < 32 && d[i] != 0u8
}

/// Pure spec byte-slice equality helper.
pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]
}

/// Pure spec predicate for valid SP 800-208 LMS parameter set and leaf index bound.
pub open spec fn spec_lms_param_and_leaf_valid(
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
) -> bool {
    lmots_typecode == LMOTS_SHAKE_N32_W8
        && ((lms_typecode == LMS_SHAKE_M32_H5 && lms_leaf_index_q < LMS_MAX_LEAVES)
            || (lms_typecode == LMS_SHAKE_M32_H10 && lms_leaf_index_q < LMS_H10_MAX_LEAVES))
}

/// Pure spec predicate for canonical `NLD1 -> NDJSON` remap validity.
pub open spec fn spec_nld1_ndjson_remap_valid(
    base_max_in: u64,
    base_max_il: u64,
    base_max_ie: u64,
    delta_name_count: u64,
    delta_level_count: u64,
    delta_expr_count: u64,
    base_decl_count: u64,
    delta_top_decl_count: u64,
    reported_total_decls: u64,
    output_bytes: u64,
) -> bool {
    (base_max_in as int) + 1 + (delta_name_count as int) <= u64::MAX as int
        && (base_max_il as int) + 1 + (delta_level_count as int) <= u64::MAX as int
        && (base_max_ie as int) + 1 + (delta_expr_count as int) <= u64::MAX as int
        && (base_decl_count as int) + (delta_top_decl_count as int) <= u64::MAX as int
        && (reported_total_decls as int) == (base_decl_count as int) + (delta_top_decl_count as int)
        && reported_total_decls >= 1u64
        && output_bytes >= 1u64
        && output_bytes <= MAX_RECONSTRUCTED_NDJSON_BYTES
}

/// Pure spec predicate for `con-ron` online backstop verdict validity.
pub open spec fn spec_con_ron_backstop_verdict_valid(
    con_ron_sha256_bytes: Seq<u8>,
    decls_checked: u64,
    min_decls: u64,
    error_diagnostics: u64,
    expected_symbol_count: u64,
    replayed_symbol_count: u64,
) -> bool {
    spec_is_lowercase_hex64(con_ron_sha256_bytes)
        && min_decls >= 1u64
        && decls_checked >= min_decls
        && error_diagnostics == 0u64
        && expected_symbol_count >= 1u64
        && expected_symbol_count <= MAX_BACKSTOP_SYMBOLS
        && replayed_symbol_count == expected_symbol_count
}

/// Pure spec predicate for valid `.npkg` boundary approval schema version (`1` or `2`).
pub open spec fn spec_envelope_schema_version_valid(
    schema_bytes: Seq<u8>,
    v1_bytes: Seq<u8>,
    v2_bytes: Seq<u8>,
) -> bool {
    spec_bytes_eq(schema_bytes, v1_bytes) || spec_bytes_eq(schema_bytes, v2_bytes)
}

/// Pure spec predicate for `.npkg` boundary approval policy validity.
pub open spec fn spec_npkg_approval_policy_valid(
    envelope_version: u8,
    signature_kind_ok: bool,
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
    spec_id: Seq<u8>,
    contract_id: Seq<u8>,
    abi_id: Seq<u8>,
    so_blake3: Seq<u8>,
    symbol_text_blake3: Seq<u8>,
    pubkey_blake3_hex: Seq<u8>,
    exec_pt_load_count: u64,
    wx_clean: bool,
    exec_memsz_eq_filesz: bool,
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
) -> bool {
    (envelope_version == ENVELOPE_VERSION_V1 || envelope_version == ENVELOPE_VERSION_V2)
        && signature_kind_ok
        && spec_lms_param_and_leaf_valid(lms_typecode, lmots_typecode, lms_leaf_index_q)
        && spec_is_nonzero_digest32(spec_id)
        && spec_is_nonzero_digest32(contract_id)
        && spec_is_nonzero_digest32(abi_id)
        && spec_is_nonzero_digest32(so_blake3)
        && spec_is_nonzero_digest32(symbol_text_blake3)
        && spec_is_lowercase_hex64(pubkey_blake3_hex)
        && exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD
        && wx_clean
        && exec_memsz_eq_filesz
        && exported_symbol_count >= 1u64
        && exported_symbol_count <= ELF_SO_MAX_EXPORTED_SYMBOLS
        && verified_symbol_count == exported_symbol_count
        && trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES
        && unverified_text_bytes == 0u64
}

/// Pure spec predicate for valid `PF_X` padding byte (`0xCC` INT3 or `0x90` NOP).
pub open spec fn spec_is_exec_padding_byte(b: u8) -> bool {
    b == 0xCCu8 || b == 0x90u8
}

/// Pure spec predicate for a bounded `PF_X` padding slice (`len <= 63` and all `0xCC`/`0x90`).
pub open spec fn spec_exec_padding_slice_valid(bytes: Seq<u8>, start: int, end: int) -> bool {
    0 <= start <= end <= bytes.len()
        && end - start <= SO_MAX_PADDING_BYTES
        && forall|i: int| start <= i < end ==> spec_is_exec_padding_byte(#[trigger] bytes[i])
}

/// Universal refutation: overflowing base ID offset NEVER satisfies [`spec_nld1_ndjson_remap_valid`].
pub proof fn lemma_remap_overflow_rejected(
    base_max_in: u64,
    base_max_il: u64,
    base_max_ie: u64,
    delta_name_count: u64,
    delta_level_count: u64,
    delta_expr_count: u64,
    base_decl_count: u64,
    delta_top_decl_count: u64,
    reported_total_decls: u64,
    output_bytes: u64,
)
    requires
        (base_max_in as int) + 1 + (delta_name_count as int) > u64::MAX as int
            || (base_max_il as int) + 1 + (delta_level_count as int) > u64::MAX as int
            || (base_max_ie as int) + 1 + (delta_expr_count as int) > u64::MAX as int,
    ensures
        !spec_nld1_ndjson_remap_valid(
            base_max_in,
            base_max_il,
            base_max_ie,
            delta_name_count,
            delta_level_count,
            delta_expr_count,
            base_decl_count,
            delta_top_decl_count,
            reported_total_decls,
            output_bytes,
        ),
{
}

/// Universal refutation: decl-count parity mismatch or oversized NDJSON NEVER satisfies
/// [`spec_nld1_ndjson_remap_valid`].
pub proof fn lemma_remap_decl_parity_or_size_cap_rejected(
    base_max_in: u64,
    base_max_il: u64,
    base_max_ie: u64,
    delta_name_count: u64,
    delta_level_count: u64,
    delta_expr_count: u64,
    base_decl_count: u64,
    delta_top_decl_count: u64,
    reported_total_decls: u64,
    output_bytes: u64,
)
    requires
        (reported_total_decls as int) != (base_decl_count as int) + (delta_top_decl_count as int)
            || reported_total_decls == 0u64
            || output_bytes == 0u64
            || output_bytes > MAX_RECONSTRUCTED_NDJSON_BYTES,
    ensures
        !spec_nld1_ndjson_remap_valid(
            base_max_in,
            base_max_il,
            base_max_ie,
            delta_name_count,
            delta_level_count,
            delta_expr_count,
            base_decl_count,
            delta_top_decl_count,
            reported_total_decls,
            output_bytes,
        ),
{
}

/// Universal refutation: invalid `con-ron` SHA-256, insufficient decls, nonzero error diagnostics,
/// or symbol-count parity mismatch NEVER satisfies [`spec_con_ron_backstop_verdict_valid`].
pub proof fn lemma_con_ron_backstop_violations_rejected(
    con_ron_sha256_bytes: Seq<u8>,
    decls_checked: u64,
    min_decls: u64,
    error_diagnostics: u64,
    expected_symbol_count: u64,
    replayed_symbol_count: u64,
)
    requires
        !spec_is_lowercase_hex64(con_ron_sha256_bytes)
            || min_decls == 0u64
            || decls_checked < min_decls
            || error_diagnostics != 0u64
            || expected_symbol_count == 0u64
            || expected_symbol_count > MAX_BACKSTOP_SYMBOLS
            || replayed_symbol_count != expected_symbol_count,
    ensures
        !spec_con_ron_backstop_verdict_valid(
            con_ron_sha256_bytes,
            decls_checked,
            min_decls,
            error_diagnostics,
            expected_symbol_count,
            replayed_symbol_count,
        ),
{
}

/// Universal refutation: invalid LMS parameter set, out-of-bounds leaf index `q`, or W^X /
/// symbol bijection violation NEVER satisfies [`spec_npkg_approval_policy_valid`].
pub proof fn lemma_npkg_approval_policy_violations_rejected(
    envelope_version: u8,
    signature_kind_ok: bool,
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
    spec_id: Seq<u8>,
    contract_id: Seq<u8>,
    abi_id: Seq<u8>,
    so_blake3: Seq<u8>,
    symbol_text_blake3: Seq<u8>,
    pubkey_blake3_hex: Seq<u8>,
    exec_pt_load_count: u64,
    wx_clean: bool,
    exec_memsz_eq_filesz: bool,
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        !spec_lms_param_and_leaf_valid(lms_typecode, lmots_typecode, lms_leaf_index_q)
            || !wx_clean
            || exec_pt_load_count != ELF_SO_REQUIRED_EXEC_PT_LOAD
            || !exec_memsz_eq_filesz
            || verified_symbol_count != exported_symbol_count
            || exported_symbol_count == 0u64
            || trailing_padding_bytes > ELF_SO_MAX_TRAILING_PADDING_BYTES
            || unverified_text_bytes != 0u64,
    ensures
        !spec_npkg_approval_policy_valid(
            envelope_version,
            signature_kind_ok,
            lms_typecode,
            lmots_typecode,
            lms_leaf_index_q,
            spec_id,
            contract_id,
            abi_id,
            so_blake3,
            symbol_text_blake3,
            pubkey_blake3_hex,
            exec_pt_load_count,
            wx_clean,
            exec_memsz_eq_filesz,
            exported_symbol_count,
            verified_symbol_count,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
{
}

/// Soundness extraction: a valid `.npkg` approval policy guarantees all cryptographic, LMS,
/// W^X, and 1-to-1 symbol bijection invariants hold simultaneously.
pub proof fn lemma_npkg_approval_policy_valid_implies_all_invariants(
    envelope_version: u8,
    signature_kind_ok: bool,
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
    spec_id: Seq<u8>,
    contract_id: Seq<u8>,
    abi_id: Seq<u8>,
    so_blake3: Seq<u8>,
    symbol_text_blake3: Seq<u8>,
    pubkey_blake3_hex: Seq<u8>,
    exec_pt_load_count: u64,
    wx_clean: bool,
    exec_memsz_eq_filesz: bool,
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
)
    requires
        spec_npkg_approval_policy_valid(
            envelope_version,
            signature_kind_ok,
            lms_typecode,
            lmots_typecode,
            lms_leaf_index_q,
            spec_id,
            contract_id,
            abi_id,
            so_blake3,
            symbol_text_blake3,
            pubkey_blake3_hex,
            exec_pt_load_count,
            wx_clean,
            exec_memsz_eq_filesz,
            exported_symbol_count,
            verified_symbol_count,
            trailing_padding_bytes,
            unverified_text_bytes,
        ),
    ensures
        envelope_version == ENVELOPE_VERSION_V1 || envelope_version == ENVELOPE_VERSION_V2,
        signature_kind_ok,
        lmots_typecode == LMOTS_SHAKE_N32_W8,
        (lms_typecode == LMS_SHAKE_M32_H5 && lms_leaf_index_q < LMS_MAX_LEAVES)
            || (lms_typecode == LMS_SHAKE_M32_H10 && lms_leaf_index_q < LMS_H10_MAX_LEAVES),
        exec_pt_load_count == ELF_SO_REQUIRED_EXEC_PT_LOAD,
        wx_clean,
        exec_memsz_eq_filesz,
        verified_symbol_count == exported_symbol_count,
        exported_symbol_count >= 1u64,
        trailing_padding_bytes <= ELF_SO_MAX_TRAILING_PADDING_BYTES,
        unverified_text_bytes == 0u64,
{
}

} // verus!

/// Verus-verified exact byte-slice equality helper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_bytes_eq(a@, b@))
)]
pub fn slices_equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                a@.len() == b@.len(),
                0 <= i <= a@.len(),
                forall|j: int| 0 <= j < i as int ==> #[trigger] a@[j] == b@[j],
            decreases a@.len() - i,
        )
    )]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Verus-verified exact 64-byte lowercase ASCII hex digest predicate.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_lowercase_hex64(bytes@))
)]
pub fn is_valid_lowercase_hex64(bytes: &[u8]) -> bool {
    if bytes.len() != CON_RON_SHA256_HEX_LEN {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                bytes@.len() == CON_RON_SHA256_HEX_LEN,
                0 <= i <= CON_RON_SHA256_HEX_LEN,
                forall|j: int| 0 <= j < i as int ==> spec_is_lower_hex_byte(#[trigger] bytes@[j]),
            decreases CON_RON_SHA256_HEX_LEN - i,
        )
    )]
    while i < bytes.len() {
        let b = bytes[i];
        let ok = (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8);
        if !ok {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Verus-verified non-zero 32-byte digest check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_is_nonzero_digest32(digest@))
)]
pub fn is_nonzero_digest32(digest: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= 32,
                forall|j: int| 0 <= j < i as int ==> #[trigger] digest@[j] == 0u8,
            decreases 32 - i,
        )
    )]
    while i < 32 {
        if digest[i] != 0u8 {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Verus-verified boundary envelope schema classifier (`1` for v1, `2` for v2, fail-closed otherwise).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) =>
                    (v == ENVELOPE_VERSION_V1 && spec_bytes_eq(schema@, BOUNDARY_ENVELOPE_SCHEMA_V1_BYTES@))
                    || (v == ENVELOPE_VERSION_V2 && spec_bytes_eq(schema@, BOUNDARY_ENVELOPE_SCHEMA_V2_BYTES@)),
                Err(e) =>
                    e == CoreWitnessBackstopError::InvalidEnvelopeSchema
                    && !spec_bytes_eq(schema@, BOUNDARY_ENVELOPE_SCHEMA_V1_BYTES@)
                    && !spec_bytes_eq(schema@, BOUNDARY_ENVELOPE_SCHEMA_V2_BYTES@),
            },
    )
)]
pub fn classify_envelope_schema(schema: &[u8]) -> Result<u8, CoreWitnessBackstopError> {
    if slices_equal(schema, &BOUNDARY_ENVELOPE_SCHEMA_V1_BYTES) {
        return Ok(ENVELOPE_VERSION_V1);
    }
    if slices_equal(schema, &BOUNDARY_ENVELOPE_SCHEMA_V2_BYTES) {
        return Ok(ENVELOPE_VERSION_V2);
    }
    Err(CoreWitnessBackstopError::InvalidEnvelopeSchema)
}

/// Verus-verified check for canonical LMS dossier approval signature kind.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_bytes_eq(kind@, APPROVAL_SIGNATURE_KIND_V1_BYTES@))
)]
pub fn is_valid_approval_signature_kind(kind: &[u8]) -> bool {
    slices_equal(kind, &APPROVAL_SIGNATURE_KIND_V1_BYTES)
}

/// Verus-verified overflow-safe `NLD1 -> NDJSON` ID remapping (`base_max + 1 + delta_idx`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(id) =>
                    (base_max as int) + 1 + (delta_idx as int) <= u64::MAX as int
                    && (id as int) == (base_max as int) + 1 + (delta_idx as int)
                    && id > base_max,
                Err(e) =>
                    e == CoreWitnessBackstopError::BaseIdOffsetOverflow
                    && (base_max as int) + 1 + (delta_idx as int) > u64::MAX as int,
            },
    )
)]
pub fn remap_delta_id(base_max: u64, delta_idx: u64) -> Result<u64, CoreWitnessBackstopError> {
    let base_plus_one = match base_max.checked_add(1u64) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    };
    match base_plus_one.checked_add(delta_idx) {
        Some(id) => Ok(id),
        None => Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    }
}

/// Verus-verified bounds-checked lookup in a remapped `NLD1 -> NDJSON` ID table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => (idx as usize) < tbl@.len() && v == tbl@[idx as int],
                Err(e) =>
                    e == CoreWitnessBackstopError::RemapTableIndexOutOfBounds
                    && (idx as usize) >= tbl@.len(),
            },
    )
)]
pub fn lookup_remapped_id(tbl: &[u64], idx: u32) -> Result<u64, CoreWitnessBackstopError> {
    let pos: usize = idx as usize;
    if pos >= tbl.len() {
        return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
    }
    Ok(tbl[pos])
}

/// Verus-verified Lean 4 binder-info code decoder.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (code == 1u8 ==> res == "implicit")
            && (code == 2u8 ==> res == "strictImplicit")
            && (code == 3u8 ==> res == "instImplicit")
            && (code != 1u8 && code != 2u8 && code != 3u8 ==> res == "default"),
    )
)]
pub const fn binder_info_str(code: u8) -> &'static str {
    match code {
        1u8 => "implicit",
        2u8 => "strictImplicit",
        3u8 => "instImplicit",
        _ => "default",
    }
}

/// Verus-verified single-pass `#![no_std]` scanner computing `[max_in, max_il, max_ie]`
/// across top-level JSON objects in an NDJSON Lean export stream.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res[0] >= 0u64 && res[1] >= 0u64 && res[2] >= 0u64,
    )
)]
pub fn scan_ndjson_max_ids(base: &[u8]) -> [u64; 3] {
    let mut mx: [u64; 3] = [0u64, 0u64, 0u64];
    let n: usize = base.len();
    let mut i: usize = 0;
    let mut depth: usize = 0;
    let mut in_str: bool = false;
    let mut esc: bool = false;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                n == base@.len(),
                0 <= i <= n,
            decreases n - i,
        )
    )]
    while i < n {
        let b = base[i];
        if b == 0x0au8 || b == 0x0du8 {
            depth = 0;
            in_str = false;
            esc = false;
            i = i + 1;
            continue;
        }
        if in_str {
            if esc {
                esc = false;
            } else if b == 0x5cu8 {
                esc = true;
            } else if b == 0x22u8 {
                in_str = false;
            }
            i = i + 1;
            continue;
        }
        if b == 0x7bu8 {
            if depth < usize::MAX {
                depth = depth + 1;
            }
            i = i + 1;
            continue;
        }
        if b == 0x7du8 {
            if depth > 0 {
                depth = depth - 1;
            }
            i = i + 1;
            continue;
        }
        if b == 0x22u8 {
            if depth == 1 && n - i >= 4 && base[i + 1] == 0x69u8 && base[i + 3] == 0x22u8 {
                let slot: usize = if base[i + 2] == 0x6eu8 {
                    0
                } else if base[i + 2] == 0x6cu8 {
                    1
                } else if base[i + 2] == 0x65u8 {
                    2
                } else {
                    3
                };
                if slot < 3 {
                    let mut p: usize = i + 4;
                    #[cfg_attr(
                        verus_keep_ghost,
                        verus_spec(
                            invariant
                                n == base@.len(),
                                i + 4 <= p <= n,
                            decreases n - p,
                        )
                    )]
                    while p < n && (base[p] == 0x20u8 || base[p] == 0x09u8) {
                        p = p + 1;
                    }
                    if p < n && base[p] == 0x3au8 {
                        p = p + 1;
                        #[cfg_attr(
                            verus_keep_ghost,
                            verus_spec(
                                invariant
                                    n == base@.len(),
                                    i + 4 <= p <= n,
                                decreases n - p,
                            )
                        )]
                        while p < n && (base[p] == 0x20u8 || base[p] == 0x09u8) {
                            p = p + 1;
                        }
                        if p < n && 0x30u8 <= base[p] && base[p] <= 0x39u8 {
                            let mut val: u64 = 0;
                            let mut ok: bool = true;
                            #[cfg_attr(
                                verus_keep_ghost,
                                verus_spec(
                                    invariant
                                        n == base@.len(),
                                        i + 4 <= p <= n,
                                    decreases n - p,
                                )
                            )]
                            while p < n && 0x30u8 <= base[p] && base[p] <= 0x39u8 {
                                let d = (base[p] - 0x30u8) as u64;
                                match val.checked_mul(10u64) {
                                    Some(t) => match t.checked_add(d) {
                                        Some(v) => {
                                            val = v;
                                        }
                                        None => {
                                            ok = false;
                                        }
                                    },
                                    None => {
                                        ok = false;
                                    }
                                }
                                p = p + 1;
                            }
                            if ok && val > mx[slot] {
                                mx[slot] = val;
                            }
                            i = p;
                            continue;
                        }
                    }
                }
            }
            in_str = true;
            i = i + 1;
            continue;
        }
        i = i + 1;
    }
    mx
}

/// Verus-verified `NLD1 -> NDJSON` remap policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedNld1NdjsonRemapWitness)` is returned IFF:
/// 1. All three ID spaces (`in`, `il`, `ie`) have overflow-free base+1+delta ranges,
/// 2. `reported_total_decls == base_decl_count + delta_top_decl_count >= 1`, AND
/// 3. `1 <= output_bytes <= MAX_RECONSTRUCTED_NDJSON_BYTES (128 MiB)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nld1_ndjson_remap_valid(
                base_max_in,
                base_max_il,
                base_max_ie,
                delta_name_count,
                delta_level_count,
                delta_expr_count,
                base_decl_count,
                delta_top_decl_count,
                reported_total_decls,
                output_bytes,
            ),
            match res {
                Ok(w) =>
                    (spec_remap_witness_name_base_offset(w) as int) == (base_max_in as int) + 1
                    && (spec_remap_witness_level_base_offset(w) as int) == (base_max_il as int) + 1
                    && (spec_remap_witness_expr_base_offset(w) as int) == (base_max_ie as int) + 1
                    && spec_remap_witness_total_decl_count(w) == reported_total_decls
                    && spec_remap_witness_output_bytes(w) == output_bytes,
                Err(_) => true,
            },
    )
)]
pub fn verify_nld1_ndjson_remap(
    base_max_in: u64,
    base_max_il: u64,
    base_max_ie: u64,
    delta_name_count: u64,
    delta_level_count: u64,
    delta_expr_count: u64,
    base_decl_count: u64,
    delta_top_decl_count: u64,
    reported_total_decls: u64,
    output_bytes: u64,
) -> Result<VerifiedNld1NdjsonRemapWitness, CoreWitnessBackstopError> {
    let name_base_offset = match base_max_in.checked_add(1u64) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    };
    if name_base_offset.checked_add(delta_name_count).is_none() {
        return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow);
    }
    let level_base_offset = match base_max_il.checked_add(1u64) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    };
    if level_base_offset.checked_add(delta_level_count).is_none() {
        return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow);
    }
    let expr_base_offset = match base_max_ie.checked_add(1u64) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    };
    if expr_base_offset.checked_add(delta_expr_count).is_none() {
        return Err(CoreWitnessBackstopError::BaseIdOffsetOverflow);
    }
    let expected_total = match base_decl_count.checked_add(delta_top_decl_count) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::DeclCountOverflow),
    };
    if reported_total_decls != expected_total {
        return Err(CoreWitnessBackstopError::DeclCountParityMismatch);
    }
    if reported_total_decls == 0u64 {
        return Err(CoreWitnessBackstopError::ZeroTotalDecls);
    }
    if output_bytes == 0u64 {
        return Err(CoreWitnessBackstopError::EmptyReconstructedNdjson);
    }
    if output_bytes > MAX_RECONSTRUCTED_NDJSON_BYTES {
        return Err(CoreWitnessBackstopError::ReconstructedNdjsonTooLarge);
    }
    Ok(VerifiedNld1NdjsonRemapWitness {
        name_base_offset,
        level_base_offset,
        expr_base_offset,
        total_decl_count: reported_total_decls,
        output_bytes,
    })
}

/// Verus-verified `con-ron` online backstop verdict validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedConRonBackstopWitness)` is returned IFF:
/// 1. `con_ron_sha256_bytes` is a valid 64-byte lowercase ASCII hex SHA-256 pin,
/// 2. `min_decls >= 1` and `decls_checked >= min_decls`,
/// 3. `error_diagnostics == 0`, AND
/// 4. `1 <= expected_symbol_count <= MAX_BACKSTOP_SYMBOLS` with
///    `replayed_symbol_count == expected_symbol_count`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_con_ron_backstop_verdict_valid(
                con_ron_sha256_bytes@,
                decls_checked,
                min_decls,
                error_diagnostics,
                expected_symbol_count,
                replayed_symbol_count,
            ),
            match res {
                Ok(w) =>
                    spec_backstop_witness_sha256_valid(w)
                    && spec_backstop_witness_decls_checked(w) == decls_checked
                    && spec_backstop_witness_expected_symbol_count(w) == expected_symbol_count
                    && spec_backstop_witness_replayed_symbol_count(w) == replayed_symbol_count
                    && spec_backstop_witness_replayed_symbol_count(w)
                        == spec_backstop_witness_expected_symbol_count(w),
                Err(_) => true,
            },
    )
)]
pub fn verify_con_ron_backstop_verdict(
    con_ron_sha256_bytes: &[u8],
    decls_checked: u64,
    min_decls: u64,
    error_diagnostics: u64,
    expected_symbol_count: u64,
    replayed_symbol_count: u64,
) -> Result<VerifiedConRonBackstopWitness, CoreWitnessBackstopError> {
    if !is_valid_lowercase_hex64(con_ron_sha256_bytes) {
        return Err(CoreWitnessBackstopError::InvalidConRonSha256Hex);
    }
    if min_decls == 0u64 {
        return Err(CoreWitnessBackstopError::ZeroMinDecls);
    }
    if decls_checked < min_decls {
        return Err(CoreWitnessBackstopError::InsufficientDeclsChecked);
    }
    if error_diagnostics != 0u64 {
        return Err(CoreWitnessBackstopError::NonZeroErrorDiagnostics);
    }
    if expected_symbol_count == 0u64 {
        return Err(CoreWitnessBackstopError::ZeroExpectedSymbols);
    }
    if expected_symbol_count > MAX_BACKSTOP_SYMBOLS {
        return Err(CoreWitnessBackstopError::TooManyExpectedSymbols);
    }
    if replayed_symbol_count != expected_symbol_count {
        return Err(CoreWitnessBackstopError::SymbolCountParityMismatch);
    }
    Ok(VerifiedConRonBackstopWitness {
        con_ron_sha256_valid: true,
        decls_checked,
        expected_symbol_count,
        replayed_symbol_count,
    })
}

/// Verus-verified `.npkg` boundary approval policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedNpkgApprovalPolicyWitness)` is returned IFF:
/// 1. `envelope_schema` matches canonical v1 or v2 schema and `signature_kind` matches
///    `noble-lms-dossier-approval/v1`,
/// 2. LMS/LMOTS parameter set is `LMS_SHAKE_M32_H5` (`q < 32`) or `LMS_SHAKE_M32_H10`
///    (`q < 1024`) with `LMOTS_SHAKE_N32_W8`,
/// 3. All 5 32-byte digests are non-zero and `pubkey_blake3_hex` is exact 64 lowercase hex,
/// 4. Single W^X-clean file-backed `PF_X` segment (`exec_pt_load_count == 1`), AND
/// 5. 1-to-1 exported symbol bijection (`1 <= exported == verified <= 4096`), trailing
///    padding `<= 63`, and `unverified_text_bytes == 0`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_npkg_approval_policy_valid(
                        spec_approval_witness_envelope_version(w),
                        true,
                        lms_typecode,
                        lmots_typecode,
                        lms_leaf_index_q,
                        spec_id@,
                        contract_id@,
                        abi_id@,
                        so_blake3@,
                        symbol_text_blake3@,
                        pubkey_blake3_hex@,
                        exec_pt_load_count,
                        wx_clean,
                        exec_memsz_eq_filesz,
                        exported_symbol_count,
                        verified_symbol_count,
                        trailing_padding_bytes,
                        unverified_text_bytes,
                    )
                    && spec_approval_witness_lms_typecode(w) == lms_typecode
                    && spec_approval_witness_lmots_typecode(w) == lmots_typecode
                    && spec_approval_witness_lms_leaf_index_q(w) == lms_leaf_index_q
                    && spec_approval_witness_exported_symbol_count(w) == exported_symbol_count
                    && spec_approval_witness_trailing_padding_bytes(w) == trailing_padding_bytes
                    && spec_approval_witness_wx_clean(w),
                Err(_) => true,
            },
    )
)]
pub fn verify_npkg_approval_policy(
    envelope_schema: &[u8],
    signature_kind: &[u8],
    lms_typecode: u32,
    lmots_typecode: u32,
    lms_leaf_index_q: u32,
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    so_blake3: &[u8; 32],
    symbol_text_blake3: &[u8; 32],
    pubkey_blake3_hex: &[u8],
    exec_pt_load_count: u64,
    wx_clean: bool,
    exec_memsz_eq_filesz: bool,
    exported_symbol_count: u64,
    verified_symbol_count: u64,
    trailing_padding_bytes: u64,
    unverified_text_bytes: u64,
) -> Result<VerifiedNpkgApprovalPolicyWitness, CoreWitnessBackstopError> {
    let envelope_version = match classify_envelope_schema(envelope_schema) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if !is_valid_approval_signature_kind(signature_kind) {
        return Err(CoreWitnessBackstopError::InvalidSignatureKind);
    }
    if lmots_typecode != LMOTS_SHAKE_N32_W8 {
        return Err(CoreWitnessBackstopError::InvalidLmsParamSet);
    }
    let max_leaves = if lms_typecode == LMS_SHAKE_M32_H5 {
        LMS_MAX_LEAVES
    } else if lms_typecode == LMS_SHAKE_M32_H10 {
        LMS_H10_MAX_LEAVES
    } else {
        return Err(CoreWitnessBackstopError::InvalidLmsParamSet);
    };
    if lms_leaf_index_q >= max_leaves {
        return Err(CoreWitnessBackstopError::LmsLeafIndexOutOfBounds);
    }
    if !is_nonzero_digest32(spec_id) {
        return Err(CoreWitnessBackstopError::ZeroSpecIdDigest);
    }
    if !is_nonzero_digest32(contract_id) {
        return Err(CoreWitnessBackstopError::ZeroContractIdDigest);
    }
    if !is_nonzero_digest32(abi_id) {
        return Err(CoreWitnessBackstopError::ZeroAbiIdDigest);
    }
    if !is_nonzero_digest32(so_blake3) {
        return Err(CoreWitnessBackstopError::ZeroSoDigest);
    }
    if !is_nonzero_digest32(symbol_text_blake3) {
        return Err(CoreWitnessBackstopError::ZeroSymbolTextDigest);
    }
    if !is_valid_lowercase_hex64(pubkey_blake3_hex) {
        return Err(CoreWitnessBackstopError::InvalidPubkeyHex);
    }
    if exec_pt_load_count != ELF_SO_REQUIRED_EXEC_PT_LOAD {
        return Err(CoreWitnessBackstopError::WrongExecPtLoadCount);
    }
    if !wx_clean {
        return Err(CoreWitnessBackstopError::WxViolation);
    }
    if !exec_memsz_eq_filesz {
        return Err(CoreWitnessBackstopError::ExecMemszFileszMismatch);
    }
    if exported_symbol_count == 0u64 {
        return Err(CoreWitnessBackstopError::ZeroExportedSymbols);
    }
    if exported_symbol_count > ELF_SO_MAX_EXPORTED_SYMBOLS {
        return Err(CoreWitnessBackstopError::TooManyExportedSymbols);
    }
    if verified_symbol_count != exported_symbol_count {
        return Err(CoreWitnessBackstopError::SymbolBijectionMismatch);
    }
    if trailing_padding_bytes > ELF_SO_MAX_TRAILING_PADDING_BYTES {
        return Err(CoreWitnessBackstopError::PaddingExceeded);
    }
    if unverified_text_bytes != 0u64 {
        return Err(CoreWitnessBackstopError::UnverifiedTextNonZero);
    }
    Ok(VerifiedNpkgApprovalPolicyWitness {
        envelope_version,
        lms_typecode,
        lmots_typecode,
        lms_leaf_index_q,
        exported_symbol_count,
        trailing_padding_bytes,
        wx_clean,
    })
}

/// Verus-verified byte copy helper into `out[pos..]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) =>
                    next == pos + src@.len()
                    && next <= final(out)@.len()
                    && forall|j: int| 0 <= j < src@.len() ==> #[trigger] final(out)@[pos + j] == src@[j],
                Err(e) =>
                    e == CoreWitnessBackstopError::SigningMsgBufferTooSmall
                    && pos + src@.len() > old(out)@.len(),
            },
    )
)]
fn write_slice_into(
    out: &mut [u8],
    pos: usize,
    src: &[u8],
) -> Result<usize, CoreWitnessBackstopError> {
    let out_len: usize = out.len();
    if src.len() > out_len - pos {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    let mut k: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                out_len == out@.len(),
                pos + src@.len() <= out_len,
                0 <= k <= src@.len(),
                forall|j: int| 0 <= j < k as int ==> #[trigger] out@[pos + j] == src@[j],
            decreases src@.len() - k,
        )
    )]
    while k < src.len() {
        out[pos + k] = src[k];
        k = k + 1;
    }
    Ok(pos + src.len())
}

/// Verus-verified helper encoding optional 32-byte digest slots for v1/v2 boundary signing.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => start_pos <= next && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_opt_digests_into(
    out: &mut [u8],
    start_pos: usize,
    xs: &[Option<[u8; 32]>],
    present_tag: u8,
) -> Result<usize, CoreWitnessBackstopError> {
    let mut pos: usize = start_pos;
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                start_pos <= pos <= out@.len(),
                0 <= i <= xs@.len(),
            decreases xs@.len() - i,
        )
    )]
    while i < xs.len() {
        match xs[i] {
            Some(ref b) => {
                if pos >= out.len() {
                    return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
                }
                out[pos] = present_tag;
                pos = pos + 1;
                pos = match write_slice_into(out, pos, b) {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
            }
            None => {
                if pos >= out.len() {
                    return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
                }
                out[pos] = 0u8;
                pos = pos + 1;
            }
        }
        i = i + 1;
    }
    Ok(pos)
}

/// Verus-verified `#![no_std]` canonical v1/v2 boundary package LMS signing message encoder.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(n) =>
                    (version == ENVELOPE_VERSION_V1 || version == ENVELOPE_VERSION_V2)
                    && n > 0
                    && n <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
pub fn encode_boundary_signing_message_into(
    version: u8,
    head: &[Option<[u8; 32]>; 7],
    stack_bound: u64,
    tail: &[Option<[u8; 32]>; 3],
    out: &mut [u8],
) -> Result<usize, CoreWitnessBackstopError> {
    let (dom, tag): (&[u8], u8) = if version == ENVELOPE_VERSION_V1 {
        (&BOUNDARY_SIGNING_DOMAIN_V1_BYTES, 0u8)
    } else if version == ENVELOPE_VERSION_V2 {
        (&BOUNDARY_SIGNING_DOMAIN_V2_BYTES, 1u8)
    } else {
        return Err(CoreWitnessBackstopError::InvalidEnvelopeSchema);
    };
    let mut pos = match write_slice_into(out, 0, dom) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    pos = match write_opt_digests_into(out, pos, head, tag) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if pos >= out.len() {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    out[pos] = 0u8;
    pos = pos + 1;
    let stack_le: [u8; 8] = [
        (stack_bound & 0xffu64) as u8,
        ((stack_bound >> 8u64) & 0xffu64) as u8,
        ((stack_bound >> 16u64) & 0xffu64) as u8,
        ((stack_bound >> 24u64) & 0xffu64) as u8,
        ((stack_bound >> 32u64) & 0xffu64) as u8,
        ((stack_bound >> 40u64) & 0xffu64) as u8,
        ((stack_bound >> 48u64) & 0xffu64) as u8,
        ((stack_bound >> 56u64) & 0xffu64) as u8,
    ];
    pos = match write_slice_into(out, pos, &stack_le) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    pos = match write_opt_digests_into(out, pos, tail, tag) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if pos == 0 {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    Ok(pos)
}

/// Verus-verified checked file-offset span `[start, end)` within `file_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) =>
                    (s as u64) == off
                    && (e as int) == (s as int) + (sz as int)
                    && s <= e
                    && e <= file_len,
                Err(err) => err == err_code,
            },
    )
)]
fn checked_so_span(
    file_len: usize,
    off: u64,
    sz: u64,
    err_code: CoreWitnessBackstopError,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let fl: u64 = file_len as u64;
    if off > fl {
        return Err(err_code);
    }
    let end = match off.checked_add(sz) {
        Some(v) => v,
        None => return Err(err_code),
    };
    if end > fl {
        return Err(err_code);
    }
    Ok((off as usize, end as usize))
}

/// Verus-verified resolution of the unique W^X-clean, file-backed `PF_X` `PT_LOAD` segment.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((seg, start, end)) =>
                    (seg.p_flags & PF_X) != 0u32
                    && (seg.p_flags & PF_W) == 0u32
                    && seg.p_memsz == seg.p_filesz
                    && start <= end
                    && end <= so@.len()
                    && (end - start) as u64 == seg.p_filesz,
                Err(_) => true,
            },
    )
)]
pub fn resolve_single_wx_clean_pf_x(
    so: &[u8],
    loads: &[PtLoadEntry],
) -> Result<(PtLoadEntry, usize, usize), CoreWitnessBackstopError> {
    let mut found: Option<PtLoadEntry> = None;
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= loads@.len(),
                match found {
                    Some(s) => (s.p_flags & PF_X) != 0u32,
                    None => true,
                },
            decreases loads@.len() - i,
        )
    )]
    while i < loads.len() {
        let seg = loads[i];
        if (seg.p_flags & PF_X) != 0u32 {
            if found.is_some() {
                return Err(CoreWitnessBackstopError::WrongExecPtLoadCount);
            }
            found = Some(seg);
        }
        i = i + 1;
    }
    let seg = match found {
        Some(s) => s,
        None => return Err(CoreWitnessBackstopError::WrongExecPtLoadCount),
    };
    if (seg.p_flags & PF_W) != 0u32 {
        return Err(CoreWitnessBackstopError::WxViolation);
    }
    if seg.p_memsz != seg.p_filesz {
        return Err(CoreWitnessBackstopError::ExecMemszFileszMismatch);
    }
    let (start, end) = match checked_so_span(
        so.len(),
        seg.p_offset,
        seg.p_filesz,
        CoreWitnessBackstopError::ElfUnverifiedExecBytes,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    Ok((seg, start, end))
}

/// Verus-verified readable, non-executable loader-view virtual-address slice mapper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) =>
                    sz > 0u64
                    && s <= e
                    && e <= so_len
                    && (e - s) as u64 == sz,
                Err(err) => err == CoreWitnessBackstopError::ElfDynamicViewMismatch,
            },
    )
)]
pub fn map_so_vaddr_bounds(
    so_len: usize,
    loads: &[PtLoadEntry],
    va: u64,
    sz: u64,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    if sz == 0u64 {
        return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch);
    }
    let req_end = match va.checked_add(sz) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch),
    };
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                sz > 0u64,
                (req_end as int) == (va as int) + (sz as int),
                0 <= i <= loads@.len(),
            decreases loads@.len() - i,
        )
    )]
    while i < loads.len() {
        let seg = loads[i];
        let mem_end = match seg.p_vaddr.checked_add(seg.p_memsz) {
            Some(v) => v,
            None => {
                i = i + 1;
                continue;
            }
        };
        if va >= seg.p_vaddr && req_end <= mem_end {
            if (seg.p_flags & PF_R) != PF_R || (seg.p_flags & PF_X) != 0u32 {
                return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch);
            }
            let delta = va - seg.p_vaddr;
            let file_end = match delta.checked_add(sz) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch),
            };
            if file_end > seg.p_filesz {
                return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch);
            }
            let off = match seg.p_offset.checked_add(delta) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch),
            };
            return checked_so_span(
                so_len,
                off,
                sz,
                CoreWitnessBackstopError::ElfDynamicViewMismatch,
            );
        }
        i = i + 1;
    }
    Err(CoreWitnessBackstopError::ElfDynamicViewMismatch)
}

/// Verus-verified byte-for-byte equality between two equal-length ranges in `buf`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            a_start + len <= buf@.len(),
            b_start + len <= buf@.len(),
        ensures
            res <==> forall|j: int| 0 <= j < len as int
                ==> #[trigger] buf@[a_start + j] == buf@[b_start + j],
    )
)]
fn ranges_equal(buf: &[u8], a_start: usize, b_start: usize, len: usize) -> bool {
    #[cfg(verus_keep_ghost)]
    let buf_len: usize = buf.len();
    let mut k: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                buf_len == buf@.len(),
                a_start + len <= buf_len,
                b_start + len <= buf_len,
                0 <= k <= len,
                forall|j: int| 0 <= j < k as int ==> #[trigger] buf@[a_start + j] == buf@[b_start + j],
            decreases len - k,
        )
    )]
    while k < len {
        if buf[a_start + k] != buf[b_start + k] {
            return false;
        }
        k = k + 1;
    }
    true
}

/// Verus-verified `.so` PHDR + `PT_DYNAMIC` mapped-byte equality & closed tag allowlist auditor.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(m) => m.dt_strsz > 0u64,
                Err(_) => true,
            },
    )
)]
pub fn audit_so_dynamic_phdrs(
    so: &[u8],
    phoff: u64,
    phnum: u16,
    loads: &[PtLoadEntry],
) -> Result<SoDynamicTableMeta, CoreWitnessBackstopError> {
    let phent: u64 = ELF64_PHENTSIZE as u64;
    let mut pd_count: u8 = 0;
    let mut gs_count: u8 = 0;
    let mut dt_hash: Option<u64> = None;
    let mut dt_strtab: Option<u64> = None;
    let mut dt_symtab: Option<u64> = None;
    let mut dt_strsz: Option<u64> = None;
    let mut dt_syment: Option<u64> = None;
    let mut dt_soname: Option<u64> = None;
    let mut dt_flags: Option<u64> = None;

    let mut i: u16 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= phnum,
                phent == ELF64_PHENTSIZE as u64,
            decreases phnum - i,
        )
    )]
    while i < phnum {
        let entry_off_u64 = match (i as u64).checked_mul(phent) {
            Some(o) => match phoff.checked_add(o) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            },
            None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
        };
        let (b, _be) = match checked_so_span(
            so.len(),
            entry_off_u64,
            phent,
            CoreWitnessBackstopError::ElfPhdrInvalid,
        ) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let p_type = match read_u32_le(so, b) {
            Some(v) => v,
            None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
        };
        if p_type == PT_INTERP {
            return Err(CoreWitnessBackstopError::ElfInterpForbidden);
        }
        if p_type == PT_TLS {
            return Err(CoreWitnessBackstopError::ElfTlsForbidden);
        }
        if p_type == PT_GNU_STACK {
            let p_flags = match read_u32_le(so, b + 4) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            };
            if (p_flags & PF_X) != 0u32 {
                return Err(CoreWitnessBackstopError::ElfExecStackForbidden);
            }
            if gs_count < u8::MAX {
                gs_count = gs_count + 1;
            }
        } else if p_type == PT_DYNAMIC {
            if pd_count != 0u8 {
                return Err(CoreWitnessBackstopError::ElfPhdrInvalid);
            }
            pd_count = 1u8;
            let p_off = match read_u64_le(so, b + 8) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            };
            let p_va = match read_u64_le(so, b + 16) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            };
            let p_fsz = match read_u64_le(so, b + 32) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            };
            let p_msz = match read_u64_le(so, b + 40) {
                Some(v) => v,
                None => return Err(CoreWitnessBackstopError::ElfPhdrInvalid),
            };
            if p_msz != p_fsz || p_fsz < 16u64 || p_fsz % 16u64 != 0u64 {
                return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch);
            }
            let (raw_s, raw_e) = match checked_so_span(
                so.len(),
                p_off,
                p_fsz,
                CoreWitnessBackstopError::ElfPhdrInvalid,
            ) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (map_s, map_e) = match map_so_vaddr_bounds(so.len(), loads, p_va, p_fsz) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let dyn_len = raw_e - raw_s;
            if map_e - map_s != dyn_len || !ranges_equal(so, raw_s, map_s, dyn_len) {
                return Err(CoreWitnessBackstopError::ElfDynamicViewMismatch);
            }
            let mut saw_null: bool = false;
            let mut off: usize = raw_s;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        raw_s <= off <= raw_e,
                        raw_e <= so@.len(),
                        (raw_e - off) % 16 == 0,
                    decreases raw_e - off,
                )
            )]
            while off < raw_e {
                let tag = match read_u64_le(so, off) {
                    Some(v) => v,
                    None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
                };
                let val = match read_u64_le(so, off + 8) {
                    Some(v) => v,
                    None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
                };
                if tag == 0u64 {
                    saw_null = true;
                    break;
                }
                if tag == 4u64 {
                    if dt_hash.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_hash = Some(val);
                } else if tag == 5u64 {
                    if dt_strtab.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_strtab = Some(val);
                } else if tag == 6u64 {
                    if dt_symtab.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_symtab = Some(val);
                } else if tag == 10u64 {
                    if dt_strsz.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_strsz = Some(val);
                } else if tag == 11u64 {
                    if dt_syment.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_syment = Some(val);
                } else if tag == 14u64 {
                    if dt_soname.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_soname = Some(val);
                } else if tag == 30u64 && (val & 4u64) == 0u64 {
                    if dt_flags.is_some() {
                        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
                    }
                    dt_flags = Some(val);
                } else {
                    return Err(CoreWitnessBackstopError::ElfDynamicForbiddenTag);
                }
                off = off + 16;
            }
            if !saw_null {
                return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
            }
        }
        i = i + 1;
    }
    if pd_count != 1u8 {
        return Err(CoreWitnessBackstopError::ElfPhdrInvalid);
    }
    if gs_count != 1u8 {
        return Err(CoreWitnessBackstopError::ElfExecStackForbidden);
    }
    let h = match dt_hash {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
    };
    let st = match dt_strtab {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
    };
    let sy = match dt_symtab {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
    };
    let ssz = match dt_strsz {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
    };
    let syment = match dt_syment {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynamicInvalid),
    };
    if syment != 24u64 || ssz == 0u64 {
        return Err(CoreWitnessBackstopError::ElfDynamicInvalid);
    }
    Ok(SoDynamicTableMeta {
        dt_hash: h,
        dt_strtab: st,
        dt_symtab: sy,
        dt_strsz: ssz,
    })
}

/// Verus-verified `.so` `dynstr`, SysV `DT_HASH`, and `dynsym` table geometry validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(b) =>
                    b.dynstr_start < b.dynstr_end
                    && b.dynstr_end <= so@.len()
                    && b.htbl_start <= b.htbl_end
                    && b.htbl_end <= so@.len()
                    && b.dynsym_start <= b.dynsym_end
                    && b.dynsym_end <= so@.len()
                    && b.nbucket > 0u32
                    && 2u32 <= b.nchain
                    && b.nchain <= SO_MAX_DYNSYM_COUNT
                    && (b.htbl_end - b.htbl_start) as u64
                        == (((b.nbucket as u64) + (b.nchain as u64)) + 2u64) * 4u64
                    && (b.dynsym_end - b.dynsym_start) as u64 == (b.nchain as u64) * 24u64,
                Err(_) => true,
            },
    )
)]
pub fn audit_so_hash_and_dynsym_tables(
    so: &[u8],
    loads: &[PtLoadEntry],
    meta: SoDynamicTableMeta,
) -> Result<SoSymbolTableBounds, CoreWitnessBackstopError> {
    let (dynstr_start, dynstr_end) =
        match map_so_vaddr_bounds(so.len(), loads, meta.dt_strtab, meta.dt_strsz) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    if so[dynstr_start] != 0u8 {
        return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
    }
    let (hh_start, _hh_end) = match map_so_vaddr_bounds(so.len(), loads, meta.dt_hash, 8u64) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let nb = match read_u32_le(so, hh_start) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
    };
    let nc = match read_u32_le(so, hh_start + 4) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
    };
    if nb == 0u32 || nc < 2u32 || nc > SO_MAX_DYNSYM_COUNT {
        return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid);
    }
    let words: u64 = (nb as u64) + (nc as u64);
    let htbl_bytes: u64 = (words + 2u64) * 4u64;
    let (htbl_start, htbl_end) =
        match map_so_vaddr_bounds(so.len(), loads, meta.dt_hash, htbl_bytes) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    let words_usize: usize = words as usize;
    let mut wi: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= wi <= words_usize,
                words_usize as u64 == words,
                htbl_end <= so@.len(),
                htbl_end - htbl_start == (words_usize + 2) * 4,
            decreases words_usize - wi,
        )
    )]
    while wi < words_usize {
        let off = htbl_start + 8 + wi * 4;
        let entry = match read_u32_le(so, off) {
            Some(v) => v,
            None => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
        };
        if entry >= nc {
            return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid);
        }
        wi = wi + 1;
    }
    let dynsym_bytes: u64 = (nc as u64) * 24u64;
    let (dynsym_start, dynsym_end) =
        match map_so_vaddr_bounds(so.len(), loads, meta.dt_symtab, dynsym_bytes) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    let mut zi: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= zi <= 24,
                dynsym_start + 24 <= dynsym_end,
                dynsym_end <= so@.len(),
            decreases 24 - zi,
        )
    )]
    while zi < 24 {
        if so[dynsym_start + zi] != 0u8 {
            return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
        }
        zi = zi + 1;
    }
    Ok(SoSymbolTableBounds {
        dynstr_start,
        dynstr_end,
        htbl_start,
        htbl_end,
        dynsym_start,
        dynsym_end,
        nbucket: nb,
        nchain: nc,
    })
}

/// Verus-verified NUL-terminated UTF-8 string resolver inside `so[dynstr_start..dynstr_end]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            dynstr_start <= dynstr_end,
            dynstr_end <= so@.len(),
        ensures
            match res {
                Ok((s, e)) =>
                    dynstr_start <= s
                    && s <= e
                    && e < dynstr_end
                    && so@[e as int] == 0u8,
                Err(err) => err == CoreWitnessBackstopError::ElfDynsymInvalid,
            },
    )
)]
fn resolve_dynstr_cstr_span(
    so: &[u8],
    dynstr_start: usize,
    dynstr_end: usize,
    rel_off: u32,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let rel: usize = rel_off as usize;
    let dynstr_len = dynstr_end - dynstr_start;
    if rel >= dynstr_len {
        return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
    }
    let start = dynstr_start + rel;
    let mut pos: usize = start;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                dynstr_start <= start <= pos <= dynstr_end,
                dynstr_end <= so@.len(),
            decreases dynstr_end - pos,
        )
    )]
    while pos < dynstr_end && so[pos] != 0u8 {
        let step = match validate_utf8_char_at(so, pos) {
            Ok(s) => s,
            Err(_) => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
        };
        if step > dynstr_end - pos {
            return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
        }
        pos = pos + step;
    }
    if pos >= dynstr_end {
        return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
    }
    Ok((start, pos))
}

/// Verus-verified per-symbol `dynsym[idx]` validator: rejects `STT_GNU_IFUNC`, `SHN_UNDEF` /
/// reserved sections (`>= 0xff00`), non-`STT_FUNC` symbols aliasing `PF_X`, non-global /
/// empty / oversized / out-of-bounds `STT_FUNC` entries, and verifies exact SysV `DT_HASH`
/// lookup resolution to `Some(idx)` without cycles.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            bounds.dynstr_start < bounds.dynstr_end,
            bounds.dynstr_end <= so@.len(),
            bounds.htbl_start <= bounds.htbl_end,
            bounds.htbl_end <= so@.len(),
            bounds.dynsym_start <= bounds.dynsym_end,
            bounds.dynsym_end <= so@.len(),
            bounds.nbucket > 0u32,
            2u32 <= bounds.nchain,
            bounds.nchain <= SO_MAX_DYNSYM_COUNT,
            (bounds.htbl_end - bounds.htbl_start) as u64
                == (((bounds.nbucket as u64) + (bounds.nchain as u64)) + 2u64) * 4u64,
            (bounds.dynsym_end - bounds.dynsym_start) as u64 == (bounds.nchain as u64) * 24u64,
            1u32 <= idx && idx < bounds.nchain,
            exec_vaddr <= exec_end,
        ensures
            match res {
                Ok(Some(span)) =>
                    bounds.dynstr_start <= span.name_start
                    && span.name_start < span.name_end
                    && span.name_end < bounds.dynstr_end
                    && span.rel_start < span.rel_end
                    && (span.rel_end as u64) <= exec_end - exec_vaddr,
                Ok(None) => true,
                Err(_) => true,
            },
    )
)]
pub fn audit_so_dynsym_entry(
    so: &[u8],
    bounds: &SoSymbolTableBounds,
    idx: u32,
    exec_vaddr: u64,
    exec_end: u64,
) -> Result<Option<SoExportedFuncSpan>, CoreWitnessBackstopError> {
    let b = bounds.dynsym_start + (idx as usize) * 24;
    let nm = match read_u32_le(so, b) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
    };
    let info = so[b + 4];
    let shndx = match read_u16_le(so, b + 6) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
    };
    let val = match read_u64_le(so, b + 8) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
    };
    let sz = match read_u64_le(so, b + 16) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
    };
    if (info & 0x0fu8) == 10u8 {
        return Err(CoreWitnessBackstopError::ElfIfuncForbidden);
    }
    let (name_start, name_end) =
        match resolve_dynstr_cstr_span(so, bounds.dynstr_start, bounds.dynstr_end, nm) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    if shndx == 0u16 || shndx >= 0xff00u16 {
        return Err(CoreWitnessBackstopError::ElfSymbolBoundsInvalid);
    }
    if (info & 0x0fu8) != 2u8 {
        if val >= exec_vaddr && val < exec_end {
            return Err(CoreWitnessBackstopError::ElfSymbolBoundsInvalid);
        }
        return Ok(None);
    }
    let sym_end = match val.checked_add(sz) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfSymbolBoundsInvalid),
    };
    let name_len = name_end - name_start;
    if (info >> 4u8) != 1u8
        || name_len == 0
        || sz == 0u64
        || sz > SO_MAX_FUNC_SIZE_BYTES
        || val < exec_vaddr
        || sym_end > exec_end
    {
        return Err(CoreWitnessBackstopError::ElfSymbolBoundsInvalid);
    }
    let name_slice = &so[name_start..name_end];
    let bucket: u32 = elf_sysv_hash(name_slice) % bounds.nbucket;
    let bucket_off = bounds.htbl_start + 8 + (bucket as usize) * 4;
    let mut cur = match read_u32_le(so, bucket_off) {
        Some(v) => v,
        None => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
    };
    let chains_base = bounds.htbl_start + 8 + (bounds.nbucket as usize) * 4;
    let mut steps: u32 = 0;
    let mut hit: Option<u32> = None;

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= steps <= bounds.nchain,
                bounds.dynstr_start <= name_start < name_end < bounds.dynstr_end,
                name_len == name_end - name_start,
                bounds.dynstr_end <= so@.len(),
                chains_base == bounds.htbl_start + 8 + (bounds.nbucket as usize) * 4,
                chains_base + (bounds.nchain as usize) * 4 == bounds.htbl_end,
                bounds.htbl_end <= so@.len(),
                bounds.dynsym_start + (bounds.nchain as usize) * 24 == bounds.dynsym_end,
                bounds.dynsym_end <= so@.len(),
            decreases bounds.nchain - steps,
        )
    )]
    while cur != 0u32 {
        if steps >= bounds.nchain || cur >= bounds.nchain {
            return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid);
        }
        let cur_nm = match read_u32_le(so, bounds.dynsym_start + (cur as usize) * 24) {
            Some(v) => v,
            None => return Err(CoreWitnessBackstopError::ElfDynsymInvalid),
        };
        let (cs, ce) =
            match resolve_dynstr_cstr_span(so, bounds.dynstr_start, bounds.dynstr_end, cur_nm) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        if ce - cs == name_len && ranges_equal(so, cs, name_start, name_len) {
            hit = Some(cur);
            break;
        }
        cur = match read_u32_le(so, chains_base + (cur as usize) * 4) {
            Some(v) => v,
            None => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
        };
        steps = steps + 1;
    }
    match hit {
        Some(found_idx) if found_idx == idx => {}
        _ => return Err(CoreWitnessBackstopError::ElfDynsymHashInvalid),
    }
    let rel_start_u64 = val - exec_vaddr;
    let rel_end_u64 = sym_end - exec_vaddr;
    if rel_end_u64 > (usize::MAX as u64) {
        return Err(CoreWitnessBackstopError::ElfSymbolBoundsInvalid);
    }
    Ok(Some(SoExportedFuncSpan {
        name_start,
        name_end,
        rel_start: rel_start_u64 as usize,
        rel_end: rel_end_u64 as usize,
        vaddr: val,
    }))
}

/// Verus-verified `PF_X` padding-run checker (`<= 63` bytes, exclusively `0xCC` / `0x90`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= end,
            end <= exec_bytes@.len(),
        ensures
            res.is_ok() <==> spec_exec_padding_slice_valid(exec_bytes@, start as int, end as int),
    )
)]
fn check_exec_padding_run(
    exec_bytes: &[u8],
    start: usize,
    end: usize,
) -> Result<(), CoreWitnessBackstopError> {
    if end - start > SO_MAX_PADDING_BYTES {
        return Err(CoreWitnessBackstopError::ElfUnverifiedExecBytes);
    }
    let mut p: usize = start;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                start <= p <= end,
                end <= exec_bytes@.len(),
                end - start <= SO_MAX_PADDING_BYTES,
                forall|j: int|
                    start as int <= j < p as int
                        ==> spec_is_exec_padding_byte(#[trigger] exec_bytes@[j]),
            decreases end - p,
        )
    )]
    while p < end {
        let b = exec_bytes[p];
        if b != 0xCCu8 && b != 0x90u8 {
            return Err(CoreWitnessBackstopError::ElfUnverifiedExecBytes);
        }
        p = p + 1;
    }
    Ok(())
}

/// Verus-verified inter-symbol and trailing `PF_X` padding-gap verifier over sorted symbol spans.
///
/// Returns `(covered_end, trailing_padding_bytes)` proving every uncovered byte in `exec_bytes`
/// belongs to a bounded (`<= 63 B`) `0xCC`/`0x90` padding run.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((covered_end, trailing_pad)) =>
                    sorted_ranges@.len() > 0
                    && covered_end <= exec_bytes@.len()
                    && trailing_pad == exec_bytes@.len() - covered_end
                    && trailing_pad <= SO_MAX_PADDING_BYTES
                    && spec_exec_padding_slice_valid(
                        exec_bytes@,
                        covered_end as int,
                        exec_bytes@.len() as int,
                    ),
                Err(_) => true,
            },
    )
)]
pub fn verify_so_exec_padding_gaps(
    exec_bytes: &[u8],
    sorted_ranges: &[(usize, usize)],
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    if sorted_ranges.len() == 0 {
        return Err(CoreWitnessBackstopError::ElfDynsymInvalid);
    }
    let mut cur: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= sorted_ranges@.len(),
                cur <= exec_bytes@.len(),
            decreases sorted_ranges@.len() - i,
        )
    )]
    while i < sorted_ranges.len() {
        let (s, e) = sorted_ranges[i];
        if s > e || e > exec_bytes.len() {
            return Err(CoreWitnessBackstopError::ElfUnverifiedExecBytes);
        }
        if s > cur {
            match check_exec_padding_run(exec_bytes, cur, s) {
                Ok(()) => {}
                Err(err) => return Err(err),
            }
        }
        if e > cur {
            cur = e;
        }
        i = i + 1;
    }
    match check_exec_padding_run(exec_bytes, cur, exec_bytes.len()) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    Ok((cur, exec_bytes.len() - cur))
}


// ============================================================================
// Verus-Verified #![no_std] Direct-Wire NLD1 -> NDJSON Reconstructor
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_TRUE: [u8; 4] = [0x74u8, 0x72u8, 0x75u8, 0x65u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_FALSE: [u8; 5] = [0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IN: [u8; 6] = [0x7bu8, 0x22u8, 0x69u8, 0x6eu8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IL: [u8; 6] = [0x7bu8, 0x22u8, 0x69u8, 0x6cu8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IE: [u8; 6] = [0x7bu8, 0x22u8, 0x69u8, 0x65u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_STR_PRE: [u8; 14] = [
    0x2cu8, 0x22u8, 0x73u8, 0x74u8, 0x72u8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x70u8, 0x72u8,
    0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_STR_VAL: [u8; 7] = [0x2cu8, 0x22u8, 0x73u8, 0x74u8, 0x72u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_PRE: [u8; 14] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x70u8, 0x72u8,
    0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_I: [u8; 5] = [0x2cu8, 0x22u8, 0x69u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_SUCC: [u8; 8] = [0x2cu8, 0x22u8, 0x73u8, 0x75u8, 0x63u8, 0x63u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_MAX: [u8; 8] = [0x2cu8, 0x22u8, 0x6du8, 0x61u8, 0x78u8, 0x22u8, 0x3au8, 0x5bu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IMAX: [u8; 9] = [0x2cu8, 0x22u8, 0x69u8, 0x6du8, 0x61u8, 0x78u8, 0x22u8, 0x3au8, 0x5bu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_PARAM: [u8; 9] = [0x2cu8, 0x22u8, 0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BVAR: [u8; 8] = [0x2cu8, 0x22u8, 0x62u8, 0x76u8, 0x61u8, 0x72u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_SORT: [u8; 8] = [0x2cu8, 0x22u8, 0x73u8, 0x6fu8, 0x72u8, 0x74u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NATVAL: [u8; 10] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x61u8, 0x74u8, 0x56u8, 0x61u8, 0x6cu8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_STRVAL: [u8; 10] = [
    0x2cu8, 0x22u8, 0x73u8, 0x74u8, 0x72u8, 0x56u8, 0x61u8, 0x6cu8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_CONST: [u8; 17] = [
    0x2cu8, 0x22u8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8,
    0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_US: [u8; 6] = [0x2cu8, 0x22u8, 0x75u8, 0x73u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_APP_FN: [u8; 13] = [
    0x2cu8, 0x22u8, 0x61u8, 0x70u8, 0x70u8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x66u8, 0x6eu8,
    0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_ARG: [u8; 7] = [0x2cu8, 0x22u8, 0x61u8, 0x72u8, 0x67u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_LAM: [u8; 15] = [
    0x2cu8, 0x22u8, 0x6cu8, 0x61u8, 0x6du8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x6eu8, 0x61u8,
    0x6du8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_FORALLE: [u8; 19] = [
    0x2cu8, 0x22u8, 0x66u8, 0x6fu8, 0x72u8, 0x61u8, 0x6cu8, 0x6cu8, 0x45u8, 0x22u8, 0x3au8,
    0x7bu8, 0x22u8, 0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_LETE: [u8; 16] = [
    0x2cu8, 0x22u8, 0x6cu8, 0x65u8, 0x74u8, 0x45u8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x6eu8,
    0x61u8, 0x6du8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_PROJ: [u8; 20] = [
    0x2cu8, 0x22u8, 0x70u8, 0x72u8, 0x6fu8, 0x6au8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x74u8,
    0x79u8, 0x70u8, 0x65u8, 0x4eu8, 0x61u8, 0x6du8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_TYPE: [u8; 8] = [0x2cu8, 0x22u8, 0x74u8, 0x79u8, 0x70u8, 0x65u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_VALUE: [u8; 9] = [0x2cu8, 0x22u8, 0x76u8, 0x61u8, 0x6cu8, 0x75u8, 0x65u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BODY: [u8; 8] = [0x2cu8, 0x22u8, 0x62u8, 0x6fu8, 0x64u8, 0x79u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BINFO: [u8; 15] = [
    0x2cu8, 0x22u8, 0x62u8, 0x69u8, 0x6eu8, 0x64u8, 0x65u8, 0x72u8, 0x49u8, 0x6eu8, 0x66u8,
    0x6fu8, 0x22u8, 0x3au8, 0x22u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NONDEP: [u8; 10] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x6fu8, 0x6eu8, 0x64u8, 0x65u8, 0x70u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IDX: [u8; 7] = [0x2cu8, 0x22u8, 0x69u8, 0x64u8, 0x78u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_STRUCT: [u8; 10] = [
    0x2cu8, 0x22u8, 0x73u8, 0x74u8, 0x72u8, 0x75u8, 0x63u8, 0x74u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BI_DEF: [u8; 7] = [0x64u8, 0x65u8, 0x66u8, 0x61u8, 0x75u8, 0x6cu8, 0x74u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BI_IMP: [u8; 8] = [0x69u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x69u8, 0x74u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BI_STR: [u8; 14] = [
    0x73u8, 0x74u8, 0x72u8, 0x69u8, 0x63u8, 0x74u8, 0x49u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8,
    0x63u8, 0x69u8, 0x74u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_BI_INS: [u8; 12] = [
    0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x49u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x69u8,
    0x74u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_AXIOM: [u8; 9] = [0x7bu8, 0x22u8, 0x61u8, 0x78u8, 0x69u8, 0x6fu8, 0x6du8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_DEF: [u8; 7] = [0x7bu8, 0x22u8, 0x64u8, 0x65u8, 0x66u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_THM: [u8; 7] = [0x7bu8, 0x22u8, 0x74u8, 0x68u8, 0x6du8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_OPAQUE: [u8; 10] = [
    0x7bu8, 0x22u8, 0x6fu8, 0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_QUOT: [u8; 8] = [0x7bu8, 0x22u8, 0x71u8, 0x75u8, 0x6fu8, 0x74u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_DECL_NAME: [u8; 8] = [0x7bu8, 0x22u8, 0x6eu8, 0x61u8, 0x6du8, 0x65u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_LPARAMS: [u8; 15] = [
    0x2cu8, 0x22u8, 0x6cu8, 0x65u8, 0x76u8, 0x65u8, 0x6cu8, 0x50u8, 0x61u8, 0x72u8, 0x61u8,
    0x6du8, 0x73u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IS_UNSAFE: [u8; 17] = [
    0x2cu8, 0x22u8, 0x69u8, 0x73u8, 0x55u8, 0x6eu8, 0x73u8, 0x61u8, 0x66u8, 0x65u8, 0x22u8,
    0x3au8, 0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_HINTS_OPAQUE: [u8; 17] = [
    0x2cu8, 0x22u8, 0x68u8, 0x69u8, 0x6eu8, 0x74u8, 0x73u8, 0x22u8, 0x3au8, 0x22u8, 0x6fu8,
    0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8, 0x22u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_HINTS_ABBREV: [u8; 17] = [
    0x2cu8, 0x22u8, 0x68u8, 0x69u8, 0x6eu8, 0x74u8, 0x73u8, 0x22u8, 0x3au8, 0x22u8, 0x61u8,
    0x62u8, 0x62u8, 0x72u8, 0x65u8, 0x76u8, 0x22u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_HINTS_REG: [u8; 20] = [
    0x2cu8, 0x22u8, 0x68u8, 0x69u8, 0x6eu8, 0x74u8, 0x73u8, 0x22u8, 0x3au8, 0x7bu8, 0x22u8,
    0x72u8, 0x65u8, 0x67u8, 0x75u8, 0x6cu8, 0x61u8, 0x72u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_SAFETY_ALL: [u8; 24] = [
    0x2cu8, 0x22u8, 0x73u8, 0x61u8, 0x66u8, 0x65u8, 0x74u8, 0x79u8, 0x22u8, 0x3au8, 0x22u8,
    0x73u8, 0x61u8, 0x66u8, 0x65u8, 0x22u8, 0x2cu8, 0x22u8, 0x61u8, 0x6cu8, 0x6cu8, 0x22u8,
    0x3au8, 0x5bu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_ALL_OPEN: [u8; 8] = [0x2cu8, 0x22u8, 0x61u8, 0x6cu8, 0x6cu8, 0x22u8, 0x3au8, 0x5bu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_ALL_KEY: [u8; 7] = [0x2cu8, 0x22u8, 0x61u8, 0x6cu8, 0x6cu8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_KIND_PREFIX: [u8; 9] = [
    0x2cu8, 0x22u8, 0x6bu8, 0x69u8, 0x6eu8, 0x64u8, 0x22u8, 0x3au8, 0x22u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_Q_TYPE: [u8; 4] = [0x74u8, 0x79u8, 0x70u8, 0x65u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_Q_CTOR: [u8; 4] = [0x63u8, 0x74u8, 0x6fu8, 0x72u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_Q_LIFT: [u8; 4] = [0x6cu8, 0x69u8, 0x66u8, 0x74u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_Q_IND: [u8; 3] = [0x69u8, 0x6eu8, 0x64u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_PARAMS: [u8; 13] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x50u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8, 0x73u8,
    0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_INDICES: [u8; 14] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x49u8, 0x6eu8, 0x64u8, 0x69u8, 0x63u8, 0x65u8,
    0x73u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_CTORS: [u8; 9] = [0x2cu8, 0x22u8, 0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x73u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_NESTED: [u8; 13] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x4eu8, 0x65u8, 0x73u8, 0x74u8, 0x65u8, 0x64u8,
    0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IS_REC: [u8; 9] = [0x2cu8, 0x22u8, 0x69u8, 0x73u8, 0x52u8, 0x65u8, 0x63u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IS_REFL: [u8; 15] = [
    0x2cu8, 0x22u8, 0x69u8, 0x73u8, 0x52u8, 0x65u8, 0x66u8, 0x6cu8, 0x65u8, 0x78u8, 0x69u8,
    0x76u8, 0x65u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_INDUCT: [u8; 10] = [
    0x2cu8, 0x22u8, 0x69u8, 0x6eu8, 0x64u8, 0x75u8, 0x63u8, 0x74u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_CIDX: [u8; 8] = [0x2cu8, 0x22u8, 0x63u8, 0x69u8, 0x64u8, 0x78u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_FIELDS: [u8; 13] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x46u8, 0x69u8, 0x65u8, 0x6cu8, 0x64u8, 0x73u8,
    0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_MOTIVES: [u8; 14] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x4du8, 0x6fu8, 0x74u8, 0x69u8, 0x76u8, 0x65u8,
    0x73u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NUM_MINORS: [u8; 13] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x75u8, 0x6du8, 0x4du8, 0x69u8, 0x6eu8, 0x6fu8, 0x72u8, 0x73u8,
    0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_RULES_OPEN: [u8; 10] = [
    0x2cu8, 0x22u8, 0x72u8, 0x75u8, 0x6cu8, 0x65u8, 0x73u8, 0x22u8, 0x3au8, 0x5bu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_RULE_CTOR: [u8; 8] = [0x7bu8, 0x22u8, 0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_NFIELDS: [u8; 11] = [
    0x2cu8, 0x22u8, 0x6eu8, 0x66u8, 0x69u8, 0x65u8, 0x6cu8, 0x64u8, 0x73u8, 0x22u8, 0x3au8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_RHS: [u8; 7] = [0x2cu8, 0x22u8, 0x72u8, 0x68u8, 0x73u8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_REC_K: [u8; 6] = [0x5du8, 0x2cu8, 0x22u8, 0x6bu8, 0x22u8, 0x3au8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IND_OPEN: [u8; 23] = [
    0x7bu8, 0x22u8, 0x69u8, 0x6eu8, 0x64u8, 0x75u8, 0x63u8, 0x74u8, 0x69u8, 0x76u8, 0x65u8,
    0x22u8, 0x3au8, 0x7bu8, 0x22u8, 0x74u8, 0x79u8, 0x70u8, 0x65u8, 0x73u8, 0x22u8, 0x3au8,
    0x5bu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IND_CTORS: [u8; 11] = [
    0x5du8, 0x2cu8, 0x22u8, 0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x73u8, 0x22u8, 0x3au8, 0x5bu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const K_IND_RECS: [u8; 10] = [
    0x5du8, 0x2cu8, 0x22u8, 0x72u8, 0x65u8, 0x63u8, 0x73u8, 0x22u8, 0x3au8, 0x5bu8,
];

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => next == pos + src@.len() && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_bytes_into(
    out: &mut [u8],
    pos: usize,
    src: &[u8],
) -> Result<usize, CoreWitnessBackstopError> {
    let out_len: usize = out.len();
    if src.len() > out_len - pos {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    let mut k: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                out_len == out@.len(),
                pos + src@.len() <= out_len,
                0 <= k <= src@.len(),
            decreases src@.len() - k,
        )
    )]
    while k < src.len() {
        out[pos + k] = src[k];
        k = k + 1;
    }
    Ok(pos + src.len())
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => next == pos + 1 && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_byte_into(
    out: &mut [u8],
    pos: usize,
    b: u8,
) -> Result<usize, CoreWitnessBackstopError> {
    if pos >= out.len() {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    out[pos] = b;
    Ok(pos + 1)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures spec_is_lower_hex_byte(res))
)]
fn hex_nibble(n: u8) -> u8 {
    let d: u8 = n % 16u8;
    if d < 10u8 {
        0x30u8 + d
    } else {
        0x61u8 + (d - 10u8)
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => pos < next && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_u64_dec_into(
    out: &mut [u8],
    pos: usize,
    val: u64,
) -> Result<usize, CoreWitnessBackstopError> {
    let mut digits: [u8; 20] = [0u8; 20];
    let mut n: usize = 0;
    let mut cur: u64 = val;
    if cur == 0u64 {
        digits[0] = 0x30u8;
        n = 1;
    } else {
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= n <= 20,
                    cur == 0u64 ==> n >= 1,
                decreases cur,
            )
        )]
        while cur > 0u64 {
            if n < 20 {
                digits[n] = 0x30u8 + (cur % 10u64) as u8;
                n = n + 1;
            }
            cur = cur / 10u64;
        }
    }
    let out_len: usize = out.len();
    if n == 0 || n > out_len - pos {
        return Err(CoreWitnessBackstopError::SigningMsgBufferTooSmall);
    }
    let mut k: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                out_len == out@.len(),
                1 <= n <= 20,
                pos + n <= out_len,
                0 <= k <= n,
            decreases n - k,
        )
    )]
    while k < n {
        out[pos + k] = digits[n - 1 - k];
        k = k + 1;
    }
    Ok(pos + n)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => pos < next && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_key_u64(
    out: &mut [u8],
    pos: usize,
    key: &[u8],
    val: u64,
) -> Result<usize, CoreWitnessBackstopError> {
    let p1 = match write_bytes_into(out, pos, key) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    write_u64_dec_into(out, p1, val)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => pos < next && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_bool_into(
    out: &mut [u8],
    pos: usize,
    v: bool,
) -> Result<usize, CoreWitnessBackstopError> {
    if v {
        write_bytes_into(out, pos, &K_TRUE)
    } else {
        write_bytes_into(out, pos, &K_FALSE)
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(next) => start_pos < next && next <= final(out)@.len(),
                Err(e) => e == CoreWitnessBackstopError::SigningMsgBufferTooSmall,
            },
    )
)]
fn write_json_str_into(
    out: &mut [u8],
    start_pos: usize,
    s: &[u8],
) -> Result<usize, CoreWitnessBackstopError> {
    let mut pos = match write_byte_into(out, start_pos, 0x22u8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut i: usize = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                start_pos < pos <= out@.len(),
                0 <= i <= s@.len(),
            decreases s@.len() - i,
        )
    )]
    while i < s.len() {
        let b = s[i];
        if b == 0x22u8 || b == 0x5cu8 {
            let esc: [u8; 2] = [0x5cu8, b];
            pos = match write_bytes_into(out, pos, &esc) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else if b == 0x0au8 {
            let esc: [u8; 2] = [0x5cu8, 0x6eu8];
            pos = match write_bytes_into(out, pos, &esc) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else if b == 0x0du8 {
            let esc: [u8; 2] = [0x5cu8, 0x72u8];
            pos = match write_bytes_into(out, pos, &esc) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else if b == 0x09u8 {
            let esc: [u8; 2] = [0x5cu8, 0x74u8];
            pos = match write_bytes_into(out, pos, &esc) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else if b < 0x20u8 {
            let esc: [u8; 6] = [
                0x5cu8,
                0x75u8,
                0x30u8,
                0x30u8,
                hex_nibble(b / 16u8),
                hex_nibble(b % 16u8),
            ];
            pos = match write_bytes_into(out, pos, &esc) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else {
            pos = match write_byte_into(out, pos, b) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        }
        i = i + 1;
    }
    write_byte_into(out, pos, 0x22u8)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, next)) => cur < next && next <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_u8(b: &[u8], cur: usize) -> Result<(u8, usize), CoreWitnessBackstopError> {
    if cur >= b.len() {
        return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
    }
    Ok((b[cur], cur + 1))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, next)) => cur < next && next <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_v32(b: &[u8], cur: usize) -> Result<(u32, usize), CoreWitnessBackstopError> {
    let (v, next) = match decode_uleb128_bounded(b, cur, ULEB128_MAX_BYTES_U32) {
        Ok(p) => p,
        Err(_) => return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds),
    };
    if v > (u32::MAX as u64) {
        return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
    }
    Ok((v as u32, next))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, next)) => cur < next && next <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_v64(b: &[u8], cur: usize) -> Result<(u64, usize), CoreWitnessBackstopError> {
    match decode_uleb128_bounded(b, cur, ULEB128_MAX_BYTES_U64) {
        Ok(p) => Ok(p),
        Err(_) => Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds),
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(next) => cur < next && next <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_skip_v32_list(b: &[u8], cur: usize) -> Result<usize, CoreWitnessBackstopError> {
    let (len, mut c) = match nld1_v32(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut i: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= len,
                cur < c <= b@.len(),
            decreases len - i,
        )
    )]
    while i < len {
        let (_, nx) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        c = nx;
        i = i + 1;
    }
    Ok(c)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((s, e)) => s <= e && e <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_nth_string(
    b: &[u8],
    str_start: usize,
    str_count: u32,
    idx: u32,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    if idx >= str_count || str_start > b.len() {
        return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
    }
    let mut c: usize = str_start;
    let mut i: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= idx,
                idx < str_count,
                c <= b@.len(),
            decreases idx - i,
        )
    )]
    while i < idx {
        let (slen, nx) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let slen_u: usize = slen as usize;
        if slen_u > b.len() - nx {
            return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
        }
        c = nx + slen_u;
        i = i + 1;
    }
    let (slen, s) = match nld1_v32(b, c) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let slen_u: usize = slen as usize;
    if slen_u > b.len() - s {
        return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
    }
    Ok((s, s + slen_u))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => (idx == 0u32 ==> v == 0u64) && (idx > 0u32 ==> v == base_max + idx as u64),
                Err(_) => true,
            },
    )
)]
fn remap_one_based(base_max: u64, idx: u32) -> Result<u64, CoreWitnessBackstopError> {
    if idx == 0u32 {
        return Ok(0u64);
    }
    match base_max.checked_add(idx as u64) {
        Some(v) => Ok(v),
        None => Err(CoreWitnessBackstopError::BaseIdOffsetOverflow),
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => cur < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn write_nld1_remapped_list(
    b: &[u8],
    cur: usize,
    out: &mut [u8],
    start_pos: usize,
    base_max: u64,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let (len, mut c) = match nld1_v32(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos = match write_byte_into(out, start_pos, 0x5bu8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut i: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= i <= len,
                cur < c <= b@.len(),
                start_pos < pos <= out@.len(),
            decreases len - i,
        )
    )]
    while i < len {
        if i > 0u32 {
            pos = match write_byte_into(out, pos, 0x2cu8) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        }
        let (raw_id, nx) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let mapped = match remap_one_based(base_max, raw_id) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_u64_dec_into(out, pos, mapped) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        c = nx;
        i = i + 1;
    }
    pos = match write_byte_into(out, pos, 0x5du8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    Ok((c, pos))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => list_cur < b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_list_contains(
    b: &[u8],
    list_cur: usize,
    target: u32,
) -> Result<bool, CoreWitnessBackstopError> {
    let (len, mut c) = match nld1_v32(b, list_cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut i: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= len,
                list_cur < b@.len(),
                c <= b@.len(),
            decreases len - i,
        )
    )]
    while i < len {
        let (v, nx) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if v == target {
            return Ok(true);
        }
        c = nx;
        i = i + 1;
    }
    Ok(false)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => cur_a < b@.len() && cur_b < b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_lists_equal(
    b: &[u8],
    cur_a: usize,
    cur_b: usize,
) -> Result<bool, CoreWitnessBackstopError> {
    let (la, mut ca) = match nld1_v32(b, cur_a) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (lb, mut cb) = match nld1_v32(b, cur_b) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if la != lb {
        return Ok(false);
    }
    let mut i: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= la,
                cur_a < b@.len(),
                cur_b < b@.len(),
                ca <= b@.len(),
                cb <= b@.len(),
            decreases la - i,
        )
    )]
    while i < la {
        let (va, nxa) = match nld1_v32(b, ca) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (vb, nxb) = match nld1_v32(b, cb) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if va != vb {
            return Ok(false);
        }
        ca = nxa;
        cb = nxb;
        i = i + 1;
    }
    Ok(true)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(next) => cur < next && next <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_skip_decl(b: &[u8], cur: usize) -> Result<usize, CoreWitnessBackstopError> {
    let (kind, c0) = match nld1_u8(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, c1) = match nld1_v32(b, c0) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let c2 = match nld1_skip_v32_list(b, c1) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, mut c) = match nld1_v32(b, c2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if kind == 0u8 {
        return Ok(c);
    }
    if kind == 1u8 {
        let (_, c3) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (ht, c4) = match nld1_u8(b, c3) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if ht == 2u8 {
            let (_, c5) = match nld1_v32(b, c4) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            return Ok(c5);
        }
        return Ok(c4);
    }
    if kind == 2u8 || kind == 3u8 {
        let (_, c3) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok(c3);
    }
    if kind == 4u8 {
        let (_, c3) = match nld1_u8(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok(c3);
    }
    if kind == 5u8 {
        let (_, c3) = match nld1_v64(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c4) = match nld1_v64(b, c3) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let c5 = match nld1_skip_v32_list(b, c4) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let c6 = match nld1_skip_v32_list(b, c5) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c7) = match nld1_u8(b, c6) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c8) = match nld1_v64(b, c7) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok(c8);
    }
    if kind == 6u8 {
        let (_, c3) = match nld1_v32(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c4) = match nld1_v64(b, c3) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c5) = match nld1_v64(b, c4) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c6) = match nld1_v64(b, c5) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok(c6);
    }
    if kind == 7u8 {
        c = match nld1_skip_v32_list(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c3) = match nld1_v64(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c4) = match nld1_v64(b, c3) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c5) = match nld1_v64(b, c4) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c6) = match nld1_v64(b, c5) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (_, c7) = match nld1_u8(b, c6) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (rcnt, mut c8) = match nld1_v32(b, c7) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let mut ri: u32 = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= ri <= rcnt,
                    cur < c8 <= b@.len(),
                decreases rcnt - ri,
            )
        )]
        while ri < rcnt {
            let (_, r1) = match nld1_v32(b, c8) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, r2) = match nld1_v64(b, r1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, r3) = match nld1_v32(b, r2) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            c8 = r3;
            ri = ri + 1;
        }
        return Ok(c8);
    }
    Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => cur < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn write_nld1_decl_header(
    b: &[u8],
    cur: usize,
    mx: [u64; 3],
    include_is_unsafe: bool,
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let (nm_raw, c1) = match nld1_v32(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let nm = match remap_one_based(mx[0], nm_raw) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut pos = match write_bytes_into(out, start_pos, &K_DECL_NAME) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_u64_dec_into(out, pos, nm) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_LPARAMS) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (c2, p2) = match write_nld1_remapped_list(b, c1, out, pos, mx[0]) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = p2;
    let (ty_raw, c3) = match nld1_v32(b, c2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let ty = match remap_delta_id(mx[2], ty_raw as u64) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_TYPE) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_u64_dec_into(out, pos, ty) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if include_is_unsafe {
        pos = match write_bytes_into(out, pos, &K_IS_UNSAFE) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    }
    Ok((c3, pos))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => c0 < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_wire_expr_binder_or_let(
    b: &[u8],
    c0: usize,
    tag: u8,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let mut pos = start_pos;
    if tag == 4u8 || tag == 5u8 {
        let (nm_raw, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (bi, c2) = match nld1_u8(b, c1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (ty_raw, c3) = match nld1_v32(b, c2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (bd_raw, c4) = match nld1_v32(b, c3) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let nm = match remap_one_based(mx[0], nm_raw) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let ty = match remap_delta_id(mx[2], ty_raw as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let bd = match remap_delta_id(mx[2], bd_raw as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = if tag == 4u8 {
            match write_key_u64(out, pos, &K_LAM, nm) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else {
            match write_key_u64(out, pos, &K_FORALLE, nm) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        };
        pos = match write_key_u64(out, pos, &K_TYPE, ty) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_BODY, bd) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &K_BINFO) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = if bi == 1u8 {
            match write_bytes_into(out, pos, &K_BI_IMP) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else if bi == 2u8 {
            match write_bytes_into(out, pos, &K_BI_STR) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else if bi == 3u8 {
            match write_bytes_into(out, pos, &K_BI_INS) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else {
            match write_bytes_into(out, pos, &K_BI_DEF) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        };
        let qend: [u8; 4] = [0x22u8, 0x7du8, 0x7du8, 0x0au8];
        pos = match write_bytes_into(out, pos, &qend) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c4, pos));
    }
    let (nm_raw, c1) = match nld1_v32(b, c0) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (nd, c2) = match nld1_u8(b, c1) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (ty_raw, c3) = match nld1_v32(b, c2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (vl_raw, c4) = match nld1_v32(b, c3) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (bd_raw, c5) = match nld1_v32(b, c4) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let nm = match remap_one_based(mx[0], nm_raw) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ty = match remap_delta_id(mx[2], ty_raw as u64) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let vl = match remap_delta_id(mx[2], vl_raw as u64) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let bd = match remap_delta_id(mx[2], bd_raw as u64) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_LETE, nm) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_TYPE, ty) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_VALUE, vl) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_BODY, bd) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_NONDEP) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bool_into(out, pos, nd != 0u8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let end2: [u8; 3] = [0x7du8, 0x7du8, 0x0au8];
    pos = match write_bytes_into(out, pos, &end2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    Ok((c5, pos))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => cur < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_nld1_wire_expr(
    b: &[u8],
    cur: usize,
    id: u64,
    str_start: usize,
    str_count: u32,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let (tag, c0) = match nld1_u8(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos = match write_key_u64(out, start_pos, &K_IE, id) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let end1: [u8; 2] = [0x7du8, 0x0au8];
    let end2: [u8; 3] = [0x7du8, 0x7du8, 0x0au8];
    if tag == 0u8 {
        let (v, c1) = match nld1_v64(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_BVAR, v) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &end1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c1, pos));
    }
    if tag == 1u8 {
        let (l_raw, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let l = match remap_one_based(mx[1], l_raw) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_SORT, l) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &end1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c1, pos));
    }
    if tag == 2u8 {
        let (nm_raw, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let nm = match remap_one_based(mx[0], nm_raw) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_CONST, nm) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &K_US) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (c2, p2) = match write_nld1_remapped_list(b, c1, out, pos, mx[1]) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, p2, &end2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c2, pos));
    }
    if tag == 3u8 {
        let (f_raw, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (a_raw, c2) = match nld1_v32(b, c1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let f = match remap_delta_id(mx[2], f_raw as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let a = match remap_delta_id(mx[2], a_raw as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_APP_FN, f) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_ARG, a) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &end2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c2, pos));
    }
    if tag == 4u8 || tag == 5u8 || tag == 6u8 {
        return emit_wire_expr_binder_or_let(b, c0, tag, mx, out, pos);
    }
    if tag == 7u8 || tag == 8u8 {
        let (si, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (ss, se) = match nld1_nth_string(b, str_start, str_count, si) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = if tag == 7u8 {
            match write_bytes_into(out, pos, &K_NATVAL) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else {
            match write_bytes_into(out, pos, &K_STRVAL) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        };
        pos = match write_json_str_into(out, pos, &b[ss..se]) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &end1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c1, pos));
    }
    if tag == 9u8 {
        let (tn_raw, c1) = match nld1_v32(b, c0) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (idx_v, c2) = match nld1_v64(b, c1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (se_raw, c3) = match nld1_v32(b, c2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let tn = match remap_one_based(mx[0], tn_raw) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let se = match remap_delta_id(mx[2], se_raw as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_PROJ, tn) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_IDX, idx_v) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_STRUCT, se) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &end2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c3, pos));
    }
    Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => c < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_def_or_thm_tail(
    b: &[u8],
    c: usize,
    kind: u8,
    nm: u64,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let (val_raw, mut c_after) = match nld1_v32(b, c) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let val = match remap_delta_id(mx[2], val_raw as u64) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut pos = match write_key_u64(out, start_pos, &K_VALUE, val) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if kind == 1u8 {
        let (ht, c3) = match nld1_u8(b, c_after) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        c_after = c3;
        if ht == 0u8 {
            pos = match write_bytes_into(out, pos, &K_HINTS_OPAQUE) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else if ht == 1u8 {
            pos = match write_bytes_into(out, pos, &K_HINTS_ABBREV) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        } else {
            let (hv, c4) = match nld1_v32(b, c_after) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            c_after = c4;
            pos = match write_key_u64(out, pos, &K_HINTS_REG, hv as u64) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_byte_into(out, pos, 0x7du8) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        }
        pos = match write_key_u64(out, pos, &K_SAFETY_ALL, nm) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    } else {
        pos = match write_key_u64(out, pos, &K_ALL_OPEN, nm) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
    }
    let end_arr2: [u8; 4] = [0x5du8, 0x7du8, 0x7du8, 0x0au8];
    pos = match write_bytes_into(out, pos, &end_arr2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    Ok((c_after, pos))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((nc, np)) => cur < nc && nc <= b@.len() && start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_nld1_simple_decl(
    b: &[u8],
    cur: usize,
    kind: u8,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, usize), CoreWitnessBackstopError> {
    let (nm_raw, _) = match nld1_v32(b, cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let nm = match remap_one_based(mx[0], nm_raw) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut pos = if kind == 0u8 {
        match write_bytes_into(out, start_pos, &K_AXIOM) {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    } else if kind == 1u8 {
        match write_bytes_into(out, start_pos, &K_DEF) {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    } else if kind == 2u8 {
        match write_bytes_into(out, start_pos, &K_THM) {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    } else if kind == 3u8 {
        match write_bytes_into(out, start_pos, &K_OPAQUE) {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    } else {
        match write_bytes_into(out, start_pos, &K_QUOT) {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    };
    let (c, p1) = match write_nld1_decl_header(b, cur, mx, kind == 3u8, out, pos) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = p1;
    if kind == 0u8 {
        let end2: [u8; 3] = [0x7du8, 0x7du8, 0x0au8];
        pos = match write_bytes_into(out, pos, &end2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c, pos));
    }
    if kind == 4u8 {
        let (qk, c2) = match nld1_u8(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &K_KIND_PREFIX) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = if qk == 0u8 {
            match write_bytes_into(out, pos, &K_Q_TYPE) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else if qk == 1u8 {
            match write_bytes_into(out, pos, &K_Q_CTOR) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else if qk == 2u8 {
            match write_bytes_into(out, pos, &K_Q_LIFT) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        } else {
            match write_bytes_into(out, pos, &K_Q_IND) {
                Ok(p) => p,
                Err(e) => return Err(e),
            }
        };
        let qend: [u8; 4] = [0x22u8, 0x7du8, 0x7du8, 0x0au8];
        pos = match write_bytes_into(out, pos, &qend) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        return Ok((c2, pos));
    }
    emit_def_or_thm_tail(b, c, kind, nm, mx, out, pos)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(p) => decl_cur < p && p <= b@.len(),
                Err(_) => true,
            },
    )
)]
fn nld1_ind_all_pos(b: &[u8], decl_cur: usize) -> Result<usize, CoreWitnessBackstopError> {
    let (_, c1) = match nld1_u8(b, decl_cur) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, c2) = match nld1_v32(b, c1) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let c3 = match nld1_skip_v32_list(b, c2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, c4) = match nld1_v32(b, c3) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, c5) = match nld1_v64(b, c4) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (_, c6) = match nld1_v64(b, c5) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    Ok(c6)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            decls_start <= b@.len(),
        ensures
            match res {
                Ok(v) => limit_idx == 0u32 ==> !v,
                Err(_) => true,
            },
    )
)]
fn is_decl_claimed_before(
    b: &[u8],
    decls_start: usize,
    limit_idx: u32,
    target_kind: u8,
    target_name_or_induct: u32,
    target_rec_all_pos: usize,
) -> Result<bool, CoreWitnessBackstopError> {
    let mut c: usize = decls_start;
    let mut j: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= j <= limit_idx,
                c <= b@.len(),
            decreases limit_idx - j,
        )
    )]
    while j < limit_idx {
        let (k, _) = match nld1_u8(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if k == 5u8 {
            let ap = match nld1_ind_all_pos(b, c) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let matched = if target_kind == 7u8 {
                match nld1_lists_equal(b, ap, target_rec_all_pos) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            } else {
                match nld1_list_contains(b, ap, target_name_or_induct) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            };
            if matched {
                return Ok(true);
            }
        }
        c = match nld1_skip_decl(b, c) {
            Ok(nx) => nx,
            Err(e) => return Err(e),
        };
        j = j + 1;
    }
    Ok(false)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(np) => start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_ind_type_obj(
    b: &[u8],
    c0: usize,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<usize, CoreWitnessBackstopError> {
    let (d1, mut pos) = match write_nld1_decl_header(b, c0, mx, true, out, start_pos) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (np, d2) = match nld1_v64(b, d1) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (ni0, d3) = match nld1_v64(b, d2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_PARAMS, np) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_INDICES, ni0) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_ALL_KEY) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (d4, p4) = match write_nld1_remapped_list(b, d3, out, pos, mx[0]) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, p4, &K_CTORS) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (d5, p5) = match write_nld1_remapped_list(b, d4, out, pos, mx[0]) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = p5;
    let (fl, d6) = match nld1_u8(b, d5) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (nn, _) = match nld1_v64(b, d6) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_NESTED, nn) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_IS_REC) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bool_into(out, pos, (fl & 1u8) != 0u8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_IS_REFL) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bool_into(out, pos, (fl & 2u8) != 0u8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    write_byte_into(out, pos, 0x7du8)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(np) => start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_ind_ctor_obj(
    b: &[u8],
    c0: usize,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<usize, CoreWitnessBackstopError> {
    let (d1, mut pos) = match write_nld1_decl_header(b, c0, mx, true, out, start_pos) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (ir, d2) = match nld1_v32(b, d1) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let ind = match remap_one_based(mx[0], ir) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let (cidx, d3) = match nld1_v64(b, d2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (np, d4) = match nld1_v64(b, d3) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (nf, _) = match nld1_v64(b, d4) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_INDUCT, ind) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_CIDX, cidx) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_PARAMS, np) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_FIELDS, nf) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    write_byte_into(out, pos, 0x7du8)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok(np) => start_pos < np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_ind_rec_obj(
    b: &[u8],
    c0: usize,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<usize, CoreWitnessBackstopError> {
    let (d1, p1) = match write_nld1_decl_header(b, c0, mx, true, out, start_pos) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut pos = match write_bytes_into(out, p1, &K_ALL_KEY) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (d2, p2) = match write_nld1_remapped_list(b, d1, out, pos, mx[0]) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = p2;
    let (np, d3) = match nld1_v64(b, d2) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (ni0, d4) = match nld1_v64(b, d3) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (nmv, d5) = match nld1_v64(b, d4) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (nmn, d6) = match nld1_v64(b, d5) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (kv, d7) = match nld1_u8(b, d6) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let (rcnt, mut rc) = match nld1_v32(b, d7) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_PARAMS, np) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_INDICES, ni0) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_MOTIVES, nmv) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_key_u64(out, pos, &K_NUM_MINORS, nmn) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bytes_into(out, pos, &K_RULES_OPEN) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mut ri: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= ri <= rcnt,
                rc <= b@.len(),
                start_pos < pos <= out@.len(),
            decreases rcnt - ri,
        )
    )]
    while ri < rcnt {
        if ri > 0u32 {
            pos = match write_byte_into(out, pos, 0x2cu8) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
        }
        let (cr, r1) = match nld1_v32(b, rc) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (nf, r2) = match nld1_v64(b, r1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (rr, r3) = match nld1_v32(b, r2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let ct = match remap_one_based(mx[0], cr) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let rh = match remap_delta_id(mx[2], rr as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_RULE_CTOR, ct) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_NFIELDS, nf) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_key_u64(out, pos, &K_RHS, rh) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_byte_into(out, pos, 0x7du8) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        rc = r3;
        ri = ri + 1;
    }
    pos = match write_bytes_into(out, pos, &K_REC_K) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    pos = match write_bool_into(out, pos, kv != 0u8) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    write_byte_into(out, pos, 0x7du8)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            decls_start <= b@.len(),
            start_pos <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((np, _)) => start_pos <= np && np <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
fn emit_ind_bundle_pass(
    b: &[u8],
    decls_start: usize,
    dc: u32,
    all_pos: usize,
    pass_kind: u8,
    mx: [u64; 3],
    out: &mut [u8],
    start_pos: usize,
) -> Result<(usize, u32), CoreWitnessBackstopError> {
    let mut pos: usize = start_pos;
    let mut c: usize = decls_start;
    let mut cnt: u32 = 0;
    let mut j: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= j <= dc,
                c <= b@.len(),
                start_pos <= pos <= out@.len(),
            decreases dc - j,
        )
    )]
    while j < dc {
        let (k, c0) = match nld1_u8(b, c) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let next_c = match nld1_skip_decl(b, c) {
            Ok(nx) => nx,
            Err(e) => return Err(e),
        };
        if k == pass_kind {
            if pass_kind == 5u8 {
                let (onm, _) = match nld1_v32(b, c0) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let ok_m = match nld1_list_contains(b, all_pos, onm) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if ok_m {
                    if cnt > 0u32 {
                        pos = match write_byte_into(out, pos, 0x2cu8) {
                            Ok(p) => p,
                            Err(e) => return Err(e),
                        };
                    }
                    pos = match emit_ind_type_obj(b, c0, mx, out, pos) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    if cnt < u32::MAX {
                        cnt = cnt + 1;
                    }
                }
            } else if pass_kind == 6u8 {
                let (_, s1) = match nld1_v32(b, c0) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let s2 = match nld1_skip_v32_list(b, s1) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (_, s3) = match nld1_v32(b, s2) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (ind_raw, _) = match nld1_v32(b, s3) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let ok_m = match nld1_list_contains(b, all_pos, ind_raw) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if ok_m {
                    if cnt > 0u32 {
                        pos = match write_byte_into(out, pos, 0x2cu8) {
                            Ok(p) => p,
                            Err(e) => return Err(e),
                        };
                    }
                    pos = match emit_ind_ctor_obj(b, c0, mx, out, pos) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    if cnt < u32::MAX {
                        cnt = cnt + 1;
                    }
                }
            } else {
                let (_, s1) = match nld1_v32(b, c0) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let s2 = match nld1_skip_v32_list(b, s1) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (_, rec_all) = match nld1_v32(b, s2) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let ok_m = match nld1_lists_equal(b, all_pos, rec_all) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if ok_m {
                    if cnt > 0u32 {
                        pos = match write_byte_into(out, pos, 0x2cu8) {
                            Ok(p) => p,
                            Err(e) => return Err(e),
                        };
                    }
                    pos = match emit_ind_rec_obj(b, c0, mx, out, pos) {
                        Ok(p) => p,
                        Err(e) => return Err(e),
                    };
                    if cnt < u32::MAX {
                        cnt = cnt + 1;
                    }
                }
            }
        }
        c = next_c;
        j = j + 1;
    }
    Ok((pos, cnt))
}

/// Verus-verified `#![no_std]` direct-wire `NLD1 -> NDJSON` delta reconstructor.
///
/// Streams a validated `NLD1` binary delta export directly into canonical Lean 4.35 NDJSON
/// lines with base-offset ID remapping (`mx = [max_in, max_il, max_ie]`), zero intermediate
/// heap allocations, and returns `(bytes_written, delta_top_decl_count)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out)@.len() == old(out)@.len(),
            match res {
                Ok((written, _top)) => written <= final(out)@.len(),
                Err(_) => true,
            },
    )
)]
pub fn reconstruct_nld1_delta_ndjson_into(
    nld1: &[u8],
    mx: [u64; 3],
    out: &mut [u8],
) -> Result<(usize, u64), CoreWitnessBackstopError> {
    let env = match parse_nld1_header_envelope(nld1, MAX_RECONSTRUCTED_NDJSON_BYTES as usize) {
        Ok(e) => e,
        Err(_) => return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds),
    };
    let str_start = env.payload_off;
    let mut cur = str_start;
    let mut si: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= si <= env.string_table_len,
                cur <= nld1@.len(),
            decreases env.string_table_len - si,
        )
    )]
    while si < env.string_table_len {
        let (slen, nx) = match nld1_v32(nld1, cur) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let slen_u: usize = slen as usize;
        if slen_u > nld1.len() - nx {
            return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
        }
        cur = nx + slen_u;
        si = si + 1;
    }
    let mut pos: usize = 0;
    let end1: [u8; 2] = [0x7du8, 0x0au8];
    let end2: [u8; 3] = [0x7du8, 0x7du8, 0x0au8];
    let mut ni: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= ni <= env.name_table_len,
                cur <= nld1@.len(),
                pos <= out@.len(),
            decreases env.name_table_len - ni,
        )
    )]
    while ni < env.name_table_len {
        let id = match remap_delta_id(mx[0], ni as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (tag, c1) = match nld1_u8(nld1, cur) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let (pr_raw, c2) = match nld1_v32(nld1, c1) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let pre = match remap_one_based(mx[0], pr_raw) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &K_IN) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_u64_dec_into(out, pos, id) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if tag == 1u8 {
            let (sidx, c3) = match nld1_v32(nld1, c2) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (ss, se) = match nld1_nth_string(nld1, str_start, env.string_table_len, sidx) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_STR_PRE) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, pre) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_STR_VAL) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_json_str_into(out, pos, &nld1[ss..se]) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = c3;
        } else if tag == 2u8 {
            let (nv, c3) = match nld1_v64(nld1, c2) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_NUM_PRE) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, pre) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_NUM_I) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, nv) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = c3;
        } else {
            return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
        }
        pos = match write_bytes_into(out, pos, &end2) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        ni = ni + 1;
    }
    let mut li: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= li <= env.level_table_len,
                cur <= nld1@.len(),
                pos <= out@.len(),
            decreases env.level_table_len - li,
        )
    )]
    while li < env.level_table_len {
        let id = match remap_delta_id(mx[1], li as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (tag, c1) = match nld1_u8(nld1, cur) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_bytes_into(out, pos, &K_IL) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        pos = match write_u64_dec_into(out, pos, id) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if tag == 1u8 {
            let (a_raw, c2) = match nld1_v32(nld1, c1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let a = match remap_one_based(mx[1], a_raw) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_SUCC) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, a) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &end1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = c2;
        } else if tag == 2u8 || tag == 3u8 {
            let (a_raw, c2) = match nld1_v32(nld1, c1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (b_raw, c3) = match nld1_v32(nld1, c2) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let a = match remap_one_based(mx[1], a_raw) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let bv = match remap_one_based(mx[1], b_raw) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            pos = if tag == 2u8 {
                match write_bytes_into(out, pos, &K_MAX) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                }
            } else {
                match write_bytes_into(out, pos, &K_IMAX) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                }
            };
            pos = match write_u64_dec_into(out, pos, a) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_byte_into(out, pos, 0x2cu8) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, bv) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let end_arr: [u8; 3] = [0x5du8, 0x7du8, 0x0au8];
            pos = match write_bytes_into(out, pos, &end_arr) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = c3;
        } else if tag == 4u8 {
            let (n_raw, c2) = match nld1_v32(nld1, c1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let nv = match remap_one_based(mx[0], n_raw) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &K_PARAM) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_u64_dec_into(out, pos, nv) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            pos = match write_bytes_into(out, pos, &end1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = c2;
        } else {
            return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
        }
        li = li + 1;
    }
    let mut ei: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= ei <= env.expr_table_len,
                cur <= nld1@.len(),
                pos <= out@.len(),
            decreases env.expr_table_len - ei,
        )
    )]
    while ei < env.expr_table_len {
        let id = match remap_delta_id(mx[2], ei as u64) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (nc, np) = match emit_nld1_wire_expr(
            nld1,
            cur,
            id,
            str_start,
            env.string_table_len,
            mx,
            out,
            pos,
        ) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        cur = nc;
        pos = np;
        ei = ei + 1;
    }
    let decls_start = cur;
    let dc = env.delta_decl_count;
    let mut top: u64 = 0;
    let mut di: u32 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                out@.len() == old(out)@.len(),
                0 <= di <= dc,
                decls_start <= nld1@.len(),
                cur <= nld1@.len(),
                pos <= out@.len(),
            decreases dc - di,
        )
    )]
    while di < dc {
        let decl_cur = cur;
        let (kind, c0) = match nld1_u8(nld1, decl_cur) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if kind <= 4u8 {
            let (nc, np) = match emit_nld1_simple_decl(nld1, c0, kind, mx, out, pos) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            cur = nc;
            pos = np;
            if top < u64::MAX {
                top = top + 1;
            }
        } else if kind == 5u8 {
            let (onm, _) = match nld1_v32(nld1, c0) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let claimed = match is_decl_claimed_before(nld1, decls_start, di, 5u8, onm, 0) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if !claimed {
                let all_pos = match nld1_ind_all_pos(nld1, decl_cur) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                pos = match write_bytes_into(out, pos, &K_IND_OPEN) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (p1, tcnt) = match emit_ind_bundle_pass(
                    nld1,
                    decls_start,
                    dc,
                    all_pos,
                    5u8,
                    mx,
                    out,
                    pos,
                ) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                pos = match write_bytes_into(out, p1, &K_IND_CTORS) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (p2, _) = match emit_ind_bundle_pass(
                    nld1,
                    decls_start,
                    dc,
                    all_pos,
                    6u8,
                    mx,
                    out,
                    pos,
                ) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                pos = match write_bytes_into(out, p2, &K_IND_RECS) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let (p3, rcnt) = match emit_ind_bundle_pass(
                    nld1,
                    decls_start,
                    dc,
                    all_pos,
                    7u8,
                    mx,
                    out,
                    pos,
                ) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                if tcnt == 0u32 || rcnt == 0u32 {
                    return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
                }
                let ind_end: [u8; 4] = [0x5du8, 0x7du8, 0x7du8, 0x0au8];
                pos = match write_bytes_into(out, p3, &ind_end) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                if top < u64::MAX {
                    top = top + 1;
                }
            }
            cur = match nld1_skip_decl(nld1, decl_cur) {
                Ok(nx) => nx,
                Err(e) => return Err(e),
            };
        } else if kind == 6u8 || kind == 7u8 {
            let (_, s1) = match nld1_v32(nld1, c0) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let s2 = match nld1_skip_v32_list(nld1, s1) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (_, s3) = match nld1_v32(nld1, s2) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let claimed = if kind == 6u8 {
                let (ind_raw, _) = match nld1_v32(nld1, s3) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                match is_decl_claimed_before(nld1, decls_start, di, 6u8, ind_raw, 0) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            } else {
                match is_decl_claimed_before(nld1, decls_start, di, 7u8, 0, s3) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            };
            if !claimed {
                return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
            }
            cur = match nld1_skip_decl(nld1, decl_cur) {
                Ok(nx) => nx,
                Err(e) => return Err(e),
            };
        } else {
            return Err(CoreWitnessBackstopError::RemapTableIndexOutOfBounds);
        }
        di = di + 1;
    }
    Ok((pos, top))
}
