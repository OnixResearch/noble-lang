//! Verus-verified `#![no_std]` `NLD1` Binary Merkle-Delta Table-Entry Decoder,
//! DAG-Acyclicity & Depth Validator, Strict `ProducerLeanVersion` Parser,
//! `SemProfileId` Validator, and `BaseProfileAllowlist` Uniqueness/Ordering Core.
//!
//! Shifts Noble's `noble-verify-core::binary_delta_export` TCB invariants left into
//! Verus SMT proofs (`--no-cheating`):
//! - Envelope + payload-digest + 5-table bounds verification
//!   ([`verify_nld1_table_bounds_and_envelope`] -> [`VerifiedNld1TableBoundsWitness`])
//!   plus contiguous section partition & zero-trailing-bytes exhaustion
//!   ([`verify_nld1_table_section_exhaustion`]).
//! - Bounded wire decoding for string, name, level, expression, and declaration
//!   tables with proved DAG acyclicity (`parent < cur_idx`, child expr `< cur_idx`),
//!   UTF-8 validation, `SEG_STR`/`SEG_NUM` disjointness, canonical `NatLit` decimals,
//!   binder/hint/quot/flags/bool tag bounds, list-item bounds, and recursion-depth
//!   bounds (`<= 2_048`).
//! - Strict canonical decimal `major.minor.patch` Lean producer version parsing
//!   (`>= 4.35.0`, zero leading zeros)
//!   ([`parse_producer_lean_version_strict`], [`verify_producer_lean_version`] ->
//!   [`VerifiedProducerLeanVersionWitness`]).
//! - `SemProfileId` ASCII identifier & `".."` rejection, `PinnedBaseProfile` non-zero
//!   digest & version floor validation, and `BaseProfileAllowlist` bounded count,
//!   strict ascending ID order (proved to imply global pairwise ID uniqueness), and
//!   pairwise `(base_closure_blake3, base_decl_count)` uniqueness
//!   ([`verify_base_profile_allowlist`] -> [`VerifiedBaseProfileAllowlistWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/
//! `external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::binary_delta_core::{
    MAX_NLD1_WIRE_BYTES as BC_MAX_NLD1_WIRE_BYTES, NLD1_HEADER_BYTES as BC_NLD1_HEADER_BYTES,
    NLD1_VERSION as BC_NLD1_VERSION,
};
use crate::binary_delta_core::{
    decode_uleb128_bounded, verify_nld1_header_envelope, Nld1CoreError as BdCoreError,
    ULEB128_MAX_BYTES_U32, ULEB128_MAX_BYTES_U64,
};
#[cfg(verus_keep_ghost)]
use crate::dag_scc_core::spec_is_valid_delta_str_segment;
use crate::dag_scc_core::is_valid_delta_str_segment;
#[cfg(verus_keep_ghost)]
use crate::nld1_nfat_core::{
    spec_nld1_header_envelope_valid, spec_nld1_table_bounds_valid, MAX_NLD1_DECLS, MAX_NLD1_EXPRS,
    MAX_NLD1_LEVELS, MAX_NLD1_NAMES, MAX_NLD1_STRINGS, MAX_NLD1_WIRE_BYTES,
    NLD1_HEADER_BYTES as NF_HEADER_BYTES, NLD1_VERSION as NF_VERSION,
};
use crate::nld1_nfat_core::{
    parse_nld1_header_envelope, validate_nld1_contiguous_sections, validate_nld1_cursor_advance,
    validate_nld1_stream_exhaustion, validate_nld1_table_bounds,
    Nld1CoreError as Nld1NfatError, NLD1_HEADER_PREFIX_BYTES,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::export_dag_parse_core::spec_is_canonical_nat_val;
use crate::tcb_parsers::export_dag_parse_core::is_canonical_nat_val_bytes;
use crate::tcb_parsers::nssa_parser_core::validate_utf8_bytes;

/// Exact 4-byte `NLD1` wire magic (`b"NLD1"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_MAGIC: [u8; 4] = [0x4eu8, 0x4cu8, 0x44u8, 0x31u8];

/// Canonical schema identifier for `NLD1` binary Merkle-delta exports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_SCHEMA_ID: &'static str = "noble-lean-delta/v1";
/// Domain separator for `NLD1` header+payload BLAKE3 integrity digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &'static str = "noble-lean-delta-export/v1";
/// Domain separator for `NLD1` base-closure checkpoint BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &'static str = "noble-lean-delta-base-closure/v1";
/// Domain separator for `NLD1` base-profile allowlist table BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN: &'static str =
    "noble-nld1-base-profile-allowlist/v1";

/// Supported `NLD1` wire format version (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_VERSION: u16 = 1u16;
/// Minimum accepted producer Lean major version (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4u16;
/// Minimum accepted producer Lean minor version (`35`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35u16;
/// Minimum accepted producer Lean patch version (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0u16;

/// Exact fixed byte length of the `NLD1` header (`96` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NLD1_HEADER_BYTES: usize = 96usize;
/// Hard upper bound on total `NLD1` wire buffer length (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_WIRE_BYTES: usize = 16 * 1024 * 1024;
/// Hard upper bound on interned string table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_STRINGS: usize = 250_000;
/// Hard upper bound on a single interned string byte length (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_STRING_BYTES: usize = 1024 * 1024;
/// Hard upper bound on interned name table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_NAMES: usize = 250_000;
/// Hard upper bound on universe level table entries (`250_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_LEVELS: usize = 250_000;
/// Hard upper bound on expression table entries (`500_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_EXPRS: usize = 500_000;
/// Hard upper bound on delta declaration count (`50_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_DECLS: usize = 50_000;
/// Hard upper bound on list items within any single wire entry (`16_384`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_LIST_ITEMS: usize = 16_384;
/// Hard upper bound on name/level/expression DAG recursion depth (`2_048`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_DELTA_RECURSION_DEPTH: usize = 2_048;
/// Hard upper bound on entries in a `BaseProfileAllowlist` (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64;
/// Hard upper bound on byte length of a `SemProfileId` (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;

// Wire tag constants (single source of truth shared with `binary_delta_export`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NAME_TAG_STR: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NAME_TAG_NUM: u8 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEVEL_TAG_SUCC: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEVEL_TAG_MAX: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEVEL_TAG_IMAX: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEVEL_TAG_PARAM: u8 = 4;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_BVAR: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_SORT: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_CONST: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_APP: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_LAM: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_FORALL: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_LET: u8 = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_NAT_LIT: u8 = 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_STR_LIT: u8 = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPR_TAG_PROJ: u8 = 9;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_AXIOM: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_DEF: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_THM: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_OPAQUE: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_QUOT: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_IND: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_CTOR: u8 = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DECL_TAG_REC: u8 = 7;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HINT_TAG_OPAQUE: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HINT_TAG_ABBREV: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HINT_TAG_REGULAR: u8 = 2;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUOT_TAG_TYPE: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUOT_TAG_CTOR: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUOT_TAG_LIFT: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const QUOT_TAG_IND: u8 = 3;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BINDER_DEFAULT: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BINDER_IMPLICIT: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BINDER_STRICT_IMPLICIT: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BINDER_INST_IMPLICIT: u8 = 3;

// Canonical fail-closed error code constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_MAGIC: &'static str = "E_DELTA_INVALID_MAGIC";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_UNSUPPORTED_VERSION: &'static str = "E_DELTA_UNSUPPORTED_VERSION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_FLAGS: &'static str = "E_DELTA_INVALID_FLAGS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_TRUNCATED: &'static str = "E_DELTA_TRUNCATED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_TRAILING_BYTES: &'static str = "E_DELTA_TRAILING_BYTES";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_PAYLOAD_HASH_MISMATCH: &'static str = "E_DELTA_PAYLOAD_HASH_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_LIMIT_EXCEEDED: &'static str = "E_DELTA_LIMIT_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_TAG: &'static str = "E_DELTA_INVALID_TAG";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_UTF8: &'static str = "E_DELTA_INVALID_UTF8";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_INDEX: &'static str = "E_DELTA_INVALID_INDEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_INVALID_NAT_LIT: &'static str = "E_DELTA_INVALID_NAT_LIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_DUPLICATE_DECL: &'static str = "E_DELTA_DUPLICATE_DECL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_SHADOWS_BASE_DECL: &'static str = "E_DELTA_SHADOWS_BASE_DECL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_BASE_CLOSURE_MISMATCH: &'static str = "E_DELTA_BASE_CLOSURE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_FORBIDDEN_AXIOM: &'static str = "E_DELTA_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_UNPINNED_NESTED_INDUCTIVE: &'static str = "E_DELTA_UNPINNED_NESTED_INDUCTIVE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_DEPTH_EXCEEDED: &'static str = "E_DELTA_DEPTH_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_DELTA_ENCODE_FAILED: &'static str = "E_DELTA_ENCODE_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION: &'static str = "E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_INVALID_PROFILE_ID: &'static str = "E_NLD1_INVALID_PROFILE_ID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_DUPLICATE_BASE_PROFILE: &'static str = "E_NLD1_DUPLICATE_BASE_PROFILE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_UNKNOWN_BASE_PROFILE: &'static str = "E_NLD1_UNKNOWN_BASE_PROFILE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_PROFILE_TABLE_EMPTY: &'static str = "E_NLD1_PROFILE_TABLE_EMPTY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED: &'static str = "E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED";

/// Closed fail-closed error enum for `NLD1` table decoding, producer version parsing,
/// `SemProfileId`, `PinnedBaseProfile`, and `BaseProfileAllowlist` verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryDeltaTableCoreError {
    InvalidMagic,
    UnsupportedVersion,
    InvalidFlags,
    Truncated,
    TrailingBytes,
    PayloadHashMismatch,
    LimitExceeded,
    InvalidTag,
    InvalidUtf8,
    InvalidIndex,
    InvalidNatLit,
    DuplicateDecl,
    BaseClosureMismatch,
    DepthExceeded,
    UnsupportedDowngradeVersion,
    InvalidProfileId,
    DuplicateBaseProfile,
    UnknownBaseProfile,
    ProfileTableEmpty,
    ProfileTableLimitExceeded,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BinaryDeltaTableCoreError {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == BinaryDeltaTableCoreError::InvalidMagic ==> res == E_DELTA_INVALID_MAGIC,
                self == BinaryDeltaTableCoreError::UnsupportedVersion
                    ==> res == E_DELTA_UNSUPPORTED_VERSION,
                self == BinaryDeltaTableCoreError::InvalidFlags ==> res == E_DELTA_INVALID_FLAGS,
                self == BinaryDeltaTableCoreError::Truncated ==> res == E_DELTA_TRUNCATED,
                self == BinaryDeltaTableCoreError::TrailingBytes ==> res == E_DELTA_TRAILING_BYTES,
                self == BinaryDeltaTableCoreError::PayloadHashMismatch
                    ==> res == E_DELTA_PAYLOAD_HASH_MISMATCH,
                self == BinaryDeltaTableCoreError::LimitExceeded ==> res == E_DELTA_LIMIT_EXCEEDED,
                self == BinaryDeltaTableCoreError::InvalidTag ==> res == E_DELTA_INVALID_TAG,
                self == BinaryDeltaTableCoreError::InvalidUtf8 ==> res == E_DELTA_INVALID_UTF8,
                self == BinaryDeltaTableCoreError::InvalidIndex ==> res == E_DELTA_INVALID_INDEX,
                self == BinaryDeltaTableCoreError::InvalidNatLit ==> res == E_DELTA_INVALID_NAT_LIT,
                self == BinaryDeltaTableCoreError::DepthExceeded ==> res == E_DELTA_DEPTH_EXCEEDED,
                self == BinaryDeltaTableCoreError::UnsupportedDowngradeVersion
                    ==> res == E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                self == BinaryDeltaTableCoreError::InvalidProfileId
                    ==> res == E_NLD1_INVALID_PROFILE_ID,
                self == BinaryDeltaTableCoreError::DuplicateBaseProfile
                    ==> res == E_NLD1_DUPLICATE_BASE_PROFILE,
                self == BinaryDeltaTableCoreError::UnknownBaseProfile
                    ==> res == E_NLD1_UNKNOWN_BASE_PROFILE,
                self == BinaryDeltaTableCoreError::ProfileTableEmpty
                    ==> res == E_NLD1_PROFILE_TABLE_EMPTY,
                self == BinaryDeltaTableCoreError::ProfileTableLimitExceeded
                    ==> res == E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED,
        )
    )]
    pub const fn error_code(self) -> &'static str {
        match self {
            BinaryDeltaTableCoreError::InvalidMagic => E_DELTA_INVALID_MAGIC,
            BinaryDeltaTableCoreError::UnsupportedVersion => E_DELTA_UNSUPPORTED_VERSION,
            BinaryDeltaTableCoreError::InvalidFlags => E_DELTA_INVALID_FLAGS,
            BinaryDeltaTableCoreError::Truncated => E_DELTA_TRUNCATED,
            BinaryDeltaTableCoreError::TrailingBytes => E_DELTA_TRAILING_BYTES,
            BinaryDeltaTableCoreError::PayloadHashMismatch => E_DELTA_PAYLOAD_HASH_MISMATCH,
            BinaryDeltaTableCoreError::LimitExceeded => E_DELTA_LIMIT_EXCEEDED,
            BinaryDeltaTableCoreError::InvalidTag => E_DELTA_INVALID_TAG,
            BinaryDeltaTableCoreError::InvalidUtf8 => E_DELTA_INVALID_UTF8,
            BinaryDeltaTableCoreError::InvalidIndex => E_DELTA_INVALID_INDEX,
            BinaryDeltaTableCoreError::InvalidNatLit => E_DELTA_INVALID_NAT_LIT,
            BinaryDeltaTableCoreError::DuplicateDecl => E_DELTA_DUPLICATE_DECL,
            BinaryDeltaTableCoreError::BaseClosureMismatch => E_DELTA_BASE_CLOSURE_MISMATCH,
            BinaryDeltaTableCoreError::DepthExceeded => E_DELTA_DEPTH_EXCEEDED,
            BinaryDeltaTableCoreError::UnsupportedDowngradeVersion => {
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION
            }
            BinaryDeltaTableCoreError::InvalidProfileId => E_NLD1_INVALID_PROFILE_ID,
            BinaryDeltaTableCoreError::DuplicateBaseProfile => E_NLD1_DUPLICATE_BASE_PROFILE,
            BinaryDeltaTableCoreError::UnknownBaseProfile => E_NLD1_UNKNOWN_BASE_PROFILE,
            BinaryDeltaTableCoreError::ProfileTableEmpty => E_NLD1_PROFILE_TABLE_EMPTY,
            BinaryDeltaTableCoreError::ProfileTableLimitExceeded => {
                E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED
            }
        }
    }
}

/// Decoded fixed 96-byte `NLD1` wire header fields (POD representation).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinaryDeltaHeader {
    pub version: u16,
    pub flags: u16,
    pub base_closure_blake3: [u8; 32],
    pub base_decl_count: u32,
    pub delta_decl_count: u32,
    pub string_table_len: u32,
    pub name_table_len: u32,
    pub level_table_len: u32,
    pub expr_table_len: u32,
    pub delta_payload_blake3: [u8; 32],
}

/// Decoded `NLD1` interned name-table entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaNameEntry {
    Str { parent: u32, str_idx: u32 },
    Num { parent: u32, val: u64 },
}

/// Decoded `NLD1` universe-level table entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaLevel {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Decoded POD `NLD1` expression-table entry (for `ConstHeader`, the second field gives
/// the bounded universe-level argument count to read immediately next).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodedNld1ExprEntry {
    BVar(u64),
    Sort(u32),
    ConstHeader(u32, usize),
    App(u32, u32),
    Lam(u32, u8, u32, u32),
    ForallE(u32, u8, u32, u32),
    LetE(u32, u32, u32, u32, bool),
    NatLit(u32),
    StrLit(u32),
    Proj(u32, u64, u32),
}

/// Byte span `[start, start + len)` referencing an interned string within an `NLD1` wire buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Nld1ByteSpan {
    pub start: usize,
    pub len: usize,
}

/// POD descriptor for a single entry in a `BaseProfileAllowlist` audit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlistEntryDesc {
    pub id_off: usize,
    pub id_len: usize,
    pub min_major: u16,
    pub min_minor: u16,
    pub min_patch: u16,
    pub base_closure_blake3: [u8; 32],
    pub base_decl_count: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseProfileAllowlistEntryDesc {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn of(
        id_off: usize,
        id_len: usize,
        min_major: u16,
        min_minor: u16,
        min_patch: u16,
        base_closure_blake3: [u8; 32],
        base_decl_count: u32,
    ) -> Self {
        Self {
            id_off,
            id_len,
            min_major,
            min_minor,
            min_patch,
            base_closure_blake3,
            base_decl_count,
        }
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_nld1_table_bounds_and_envelope`].
///
/// Proves exact `NLD1` magic/version/flags, bounded wire length, matching payload BLAKE3
/// digest, and all five table lengths within `MAX_DELTA_*` ceilings.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness;
/// let _forged = VerifiedNld1TableBoundsWitness {
///     version: 1,
///     flags: 0,
///     header_len: 96,
///     payload_len: 0,
///     total_len: 96,
///     base_decl_count: 0,
///     delta_decl_count: 0,
///     string_table_len: 0,
///     name_table_len: 0,
///     level_table_len: 0,
///     expr_table_len: 0,
///     base_closure_blake3: [0u8; 32],
///     delta_payload_blake3: [0u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedNld1TableBoundsWitness;
/// fn steal_expr_len(w: &VerifiedNld1TableBoundsWitness) -> u32 {
///     let VerifiedNld1TableBoundsWitness { expr_table_len, .. } = *w;
///     expr_table_len
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNld1TableBoundsWitness {
    version: u16,
    flags: u16,
    header_len: usize,
    payload_len: usize,
    total_len: usize,
    base_decl_count: u32,
    delta_decl_count: u32,
    string_table_len: u32,
    name_table_len: u32,
    level_table_len: u32,
    expr_table_len: u32,
    base_closure_blake3: [u8; 32],
    delta_payload_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNld1TableBoundsWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_version(*self)))]
    pub const fn version(&self) -> u16 {
        self.version
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_flags(*self)))]
    pub const fn flags(&self) -> u16 {
        self.flags
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_header_len(*self)))]
    pub const fn header_len(&self) -> usize {
        self.header_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_payload_len(*self)))]
    pub const fn payload_len(&self) -> usize {
        self.payload_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_total_len(*self)))]
    pub const fn total_len(&self) -> usize {
        self.total_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_base_decls(*self)))]
    pub const fn base_decl_count(&self) -> u32 {
        self.base_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_delta_decls(*self)))]
    pub const fn delta_decl_count(&self) -> u32 {
        self.delta_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_strings(*self)))]
    pub const fn string_table_len(&self) -> u32 {
        self.string_table_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_names(*self)))]
    pub const fn name_table_len(&self) -> u32 {
        self.name_table_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_levels(*self)))]
    pub const fn level_table_len(&self) -> u32 {
        self.level_table_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_tbl_witness_exprs(*self)))]
    pub const fn expr_table_len(&self) -> u32 {
        self.expr_table_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.0 == spec_tbl_witness_strings(*self),
                res.1 == spec_tbl_witness_names(*self),
                res.2 == spec_tbl_witness_levels(*self),
                res.3 == spec_tbl_witness_exprs(*self),
                res.4 == spec_tbl_witness_delta_decls(*self),
        )
    )]
    pub const fn table_lens(&self) -> (u32, u32, u32, u32, u32) {
        (
            self.string_table_len,
            self.name_table_len,
            self.level_table_len,
            self.expr_table_len,
            self.delta_decl_count,
        )
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                res.version == spec_tbl_witness_version(*self),
                res.flags == spec_tbl_witness_flags(*self),
                res.base_decl_count == spec_tbl_witness_base_decls(*self),
                res.delta_decl_count == spec_tbl_witness_delta_decls(*self),
                res.string_table_len == spec_tbl_witness_strings(*self),
                res.name_table_len == spec_tbl_witness_names(*self),
                res.level_table_len == spec_tbl_witness_levels(*self),
                res.expr_table_len == spec_tbl_witness_exprs(*self),
        )
    )]
    pub const fn to_header(&self) -> BinaryDeltaHeader {
        BinaryDeltaHeader {
            version: self.version,
            flags: self.flags,
            base_closure_blake3: self.base_closure_blake3,
            base_decl_count: self.base_decl_count,
            delta_decl_count: self.delta_decl_count,
            string_table_len: self.string_table_len,
            name_table_len: self.name_table_len,
            level_table_len: self.level_table_len,
            expr_table_len: self.expr_table_len,
            delta_payload_blake3: self.delta_payload_blake3,
        }
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_producer_lean_version`]
/// or [`parse_producer_lean_version_strict`].
///
/// Proves canonical `major.minor.patch` representation with `(major, minor, patch) >= (4, 35, 0)`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedProducerLeanVersionWitness;
/// let _forged = VerifiedProducerLeanVersionWitness {
///     major: 4,
///     minor: 35,
///     patch: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedProducerLeanVersionWitness;
/// fn steal_minor(w: &VerifiedProducerLeanVersionWitness) -> u16 {
///     let VerifiedProducerLeanVersionWitness { minor, .. } = *w;
///     minor
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedProducerLeanVersionWitness {
    major: u16,
    minor: u16,
    patch: u16,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedProducerLeanVersionWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ver_witness_major(*self)))]
    pub const fn major(&self) -> u16 {
        self.major
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ver_witness_minor(*self)))]
    pub const fn minor(&self) -> u16 {
        self.minor
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ver_witness_patch(*self)))]
    pub const fn patch(&self) -> u16 {
        self.patch
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_base_profile_allowlist`].
///
/// Proves non-empty bounded entry count (`1 <= entry_count <= 64`), valid `SemProfileId`
/// bytes on every entry, strictly ascending (hence pairwise unique) profile IDs,
/// pairwise unique `(base_closure_blake3, base_decl_count)` checkpoints, non-zero digests,
/// and all minimum producer versions `>= 4.35.0`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness;
/// let _forged = VerifiedBaseProfileAllowlistWitness {
///     entry_count: 1,
///     strictly_ascending_ids: true,
///     unique_closures: true,
///     all_digests_nonzero: true,
///     all_versions_ge_min: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::VerifiedBaseProfileAllowlistWitness;
/// fn steal_entry_count(w: &VerifiedBaseProfileAllowlistWitness) -> usize {
///     let VerifiedBaseProfileAllowlistWitness { entry_count, .. } = *w;
///     entry_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBaseProfileAllowlistWitness {
    entry_count: usize,
    strictly_ascending_ids: bool,
    unique_closures: bool,
    all_digests_nonzero: bool,
    all_versions_ge_min: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBaseProfileAllowlistWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_allowlist_witness_count(*self)))]
    pub const fn entry_count(&self) -> usize {
        self.entry_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_allowlist_witness_asc(*self)))]
    pub const fn strictly_ascending_ids(&self) -> bool {
        self.strictly_ascending_ids
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_allowlist_witness_uniq(*self)))]
    pub const fn unique_closures(&self) -> bool {
        self.unique_closures
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_allowlist_witness_nz(*self)))]
    pub const fn all_digests_nonzero(&self) -> bool {
        self.all_digests_nonzero
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_allowlist_witness_ver(*self)))]
    pub const fn all_versions_ge_min(&self) -> bool {
        self.all_versions_ge_min
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_tbl_witness_version(w: VerifiedNld1TableBoundsWitness) -> u16 {
    w.version
}

pub closed spec fn spec_tbl_witness_flags(w: VerifiedNld1TableBoundsWitness) -> u16 {
    w.flags
}

pub closed spec fn spec_tbl_witness_header_len(w: VerifiedNld1TableBoundsWitness) -> usize {
    w.header_len
}

pub closed spec fn spec_tbl_witness_payload_len(w: VerifiedNld1TableBoundsWitness) -> usize {
    w.payload_len
}

pub closed spec fn spec_tbl_witness_total_len(w: VerifiedNld1TableBoundsWitness) -> usize {
    w.total_len
}

pub closed spec fn spec_tbl_witness_base_decls(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.base_decl_count
}

pub closed spec fn spec_tbl_witness_delta_decls(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.delta_decl_count
}

pub closed spec fn spec_tbl_witness_strings(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.string_table_len
}

pub closed spec fn spec_tbl_witness_names(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.name_table_len
}

pub closed spec fn spec_tbl_witness_levels(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.level_table_len
}

pub closed spec fn spec_tbl_witness_exprs(w: VerifiedNld1TableBoundsWitness) -> u32 {
    w.expr_table_len
}

pub closed spec fn spec_ver_witness_major(w: VerifiedProducerLeanVersionWitness) -> u16 {
    w.major
}

pub closed spec fn spec_ver_witness_minor(w: VerifiedProducerLeanVersionWitness) -> u16 {
    w.minor
}

pub closed spec fn spec_ver_witness_patch(w: VerifiedProducerLeanVersionWitness) -> u16 {
    w.patch
}

pub closed spec fn spec_allowlist_witness_count(w: VerifiedBaseProfileAllowlistWitness) -> usize {
    w.entry_count
}

pub closed spec fn spec_allowlist_witness_asc(w: VerifiedBaseProfileAllowlistWitness) -> bool {
    w.strictly_ascending_ids
}

pub closed spec fn spec_allowlist_witness_uniq(w: VerifiedBaseProfileAllowlistWitness) -> bool {
    w.unique_closures
}

pub closed spec fn spec_allowlist_witness_nz(w: VerifiedBaseProfileAllowlistWitness) -> bool {
    w.all_digests_nonzero
}

pub closed spec fn spec_allowlist_witness_ver(w: VerifiedBaseProfileAllowlistWitness) -> bool {
    w.all_versions_ge_min
}

/// Pure spec predicate for lexicographical `(major, minor, patch) >= (b_major, b_minor, b_patch)`.
pub open spec fn spec_version_ge(
    a_major: u16,
    a_minor: u16,
    a_patch: u16,
    b_major: u16,
    b_minor: u16,
    b_patch: u16,
) -> bool {
    a_major > b_major
        || (a_major == b_major && a_minor > b_minor)
        || (a_major == b_major && a_minor == b_minor && a_patch >= b_patch)
}

/// Pure spec predicate that `(major, minor, patch) >= (4, 35, 0)`.
pub open spec fn spec_version_ge_min_lean(major: u16, minor: u16, patch: u16) -> bool {
    spec_version_ge(
        major,
        minor,
        patch,
        MIN_PRODUCER_LEAN_MAJOR,
        MIN_PRODUCER_LEAN_MINOR,
        MIN_PRODUCER_LEAN_PATCH,
    )
}

/// Pure spec predicate for allowed `SemProfileId` ASCII bytes.
pub open spec fn spec_is_sem_profile_id_byte(b: u8) -> bool {
    (0x61u8 <= b && b <= 0x7au8)
        || (0x30u8 <= b && b <= 0x39u8)
        || b == 0x2eu8
        || b == 0x5fu8
        || b == 0x3au8
        || b == 0x2fu8
        || b == 0x2du8
}

/// Pure spec predicate for a valid `SemProfileId` byte sequence:
/// non-empty, `<= MAX_SEM_PROFILE_ID_BYTES`, zero `".."` pairs, all bytes in allowlist.
pub open spec fn spec_valid_sem_profile_id(raw: Seq<u8>) -> bool {
    1 <= raw.len()
        && raw.len() <= MAX_SEM_PROFILE_ID_BYTES as int
        && (forall|i: int| 0 <= i < raw.len() ==> spec_is_sem_profile_id_byte(#[trigger] raw[i]))
        && (forall|i: int|
            0 <= i && i + 1 < raw.len()
                ==> !((#[trigger] raw[i]) == 0x2eu8 && raw[i + 1] == 0x2eu8))
}

/// Pure spec predicate that a 32-byte digest is not all zeros.
pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == 32 && exists|k: int| 0 <= k < 32 && #[trigger] d[k] != 0u8
}

/// Pure spec predicate for equality of two 32-byte digests.
pub open spec fn spec_digest32_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == 32 && b.len() == 32 && forall|k: int| 0 <= k < 32 ==> #[trigger] a[k] == b[k]
}

/// Pure spec predicate for equality of two byte slices inside `buf`.
pub open spec fn spec_slice_bytes_eq(
    buf: Seq<u8>,
    off_a: int,
    len_a: int,
    off_b: int,
    len_b: int,
) -> bool {
    0 <= off_a
        && 0 <= len_a
        && off_a + len_a <= buf.len()
        && 0 <= off_b
        && 0 <= len_b
        && off_b + len_b <= buf.len()
        && len_a == len_b
        && forall|k: int| 0 <= k < len_a ==> #[trigger] buf[off_a + k] == buf[off_b + k]
}

/// Pure spec witness predicate that `buf[off_a..+len_a] < buf[off_b..+len_b]` at split index `k`.
pub open spec fn spec_slice_bytes_lt_at(
    buf: Seq<u8>,
    off_a: int,
    len_a: int,
    off_b: int,
    len_b: int,
    k: int,
) -> bool {
    0 <= k <= len_a
        && 0 <= k <= len_b
        && (forall|j: int| 0 <= j < k ==> #[trigger] buf[off_a + j] == buf[off_b + j])
        && ((k < len_a && k < len_b && buf[off_a + k] < buf[off_b + k])
            || (k == len_a && len_a < len_b))
}

/// Pure spec predicate for strict lexicographical ordering `buf[off_a..+len_a] < buf[off_b..+len_b]`.
pub open spec fn spec_slice_bytes_lt(
    buf: Seq<u8>,
    off_a: int,
    len_a: int,
    off_b: int,
    len_b: int,
) -> bool {
    0 <= off_a
        && 0 <= len_a
        && off_a + len_a <= buf.len()
        && 0 <= off_b
        && 0 <= len_b
        && off_b + len_b <= buf.len()
        && exists|k: int| #[trigger] spec_slice_bytes_lt_at(buf, off_a, len_a, off_b, len_b, k)
}

/// Pure spec predicate that an entry's ID slice lies in bounds and is a valid `SemProfileId`.
pub open spec fn spec_allowlist_entry_valid(
    id_buf: Seq<u8>,
    e: BaseProfileAllowlistEntryDesc,
) -> bool {
    (e.id_off as int) + (e.id_len as int) <= id_buf.len()
        && spec_valid_sem_profile_id(
            id_buf.subrange(e.id_off as int, (e.id_off as int) + (e.id_len as int)),
        )
        && spec_digest32_nonzero(e.base_closure_blake3@)
        && spec_version_ge_min_lean(e.min_major, e.min_minor, e.min_patch)
}

/// Pure spec predicate for adjacent strictly ascending profile IDs.
pub open spec fn spec_allowlist_ids_strictly_ascending(
    id_buf: Seq<u8>,
    entries: Seq<BaseProfileAllowlistEntryDesc>,
) -> bool {
    forall|i: int, j: int|
        0 <= i && j == i + 1 && j < entries.len() ==> spec_slice_bytes_lt(
            id_buf,
            (#[trigger] entries[i]).id_off as int,
            entries[i].id_len as int,
            (#[trigger] entries[j]).id_off as int,
            entries[j].id_len as int,
        )
}

/// Pure spec predicate for pairwise uniqueness of profile IDs across all `i < j`.
pub open spec fn spec_allowlist_ids_pairwise_unique(
    id_buf: Seq<u8>,
    entries: Seq<BaseProfileAllowlistEntryDesc>,
) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> !spec_slice_bytes_eq(
            id_buf,
            entries[i].id_off as int,
            entries[i].id_len as int,
            entries[j].id_off as int,
            entries[j].id_len as int,
        )
}

/// Pure spec predicate for pairwise uniqueness of `(base_closure_blake3, base_decl_count)`.
pub open spec fn spec_allowlist_closures_pairwise_unique(
    entries: Seq<BaseProfileAllowlistEntryDesc>,
) -> bool {
    forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() ==> !(spec_digest32_eq(
            entries[i].base_closure_blake3@,
            entries[j].base_closure_blake3@,
        ) && entries[i].base_decl_count == entries[j].base_decl_count)
}

/// Complete validity predicate for a `BaseProfileAllowlist`.
pub open spec fn spec_base_profile_allowlist_valid(
    id_buf: Seq<u8>,
    entries: Seq<BaseProfileAllowlistEntryDesc>,
) -> bool {
    1 <= entries.len()
        && entries.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES as int
        && (forall|i: int|
            0 <= i < entries.len() ==> spec_allowlist_entry_valid(id_buf, #[trigger] entries[i]))
        && spec_allowlist_ids_strictly_ascending(id_buf, entries)
        && spec_allowlist_closures_pairwise_unique(entries)
}

/// Mathematical decimal value of a canonical ASCII decimal byte sequence.
pub open spec fn spec_decimal_prefix_val(raw: Seq<u8>, start: int, count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0nat
    } else {
        let prev = (count - 1) as nat;
        spec_decimal_prefix_val(raw, start, prev) * 10nat
            + ((raw[start + (prev as int)] - 0x30u8) as nat)
    }
}

/// Proof lemma: exact constant parity between `binary_delta_table_core`, `nld1_nfat_core`,
/// and `binary_delta_core`.
pub proof fn lemma_nld1_table_const_parity()
    ensures
        NLD1_HEADER_BYTES == NF_HEADER_BYTES,
        NLD1_HEADER_BYTES == BC_NLD1_HEADER_BYTES as usize,
        NLD1_VERSION == NF_VERSION,
        NLD1_VERSION == BC_NLD1_VERSION,
        MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES,
        MAX_DELTA_WIRE_BYTES == BC_MAX_NLD1_WIRE_BYTES as usize,
        MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize,
        MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize,
        MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize,
        MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize,
        MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize,
{
}

/// Constructive refutation: any Lean producer version below `4.35.0` is rejected.
pub proof fn lemma_downgrade_version_rejected(major: u16, minor: u16, patch: u16)
    requires
        major < MIN_PRODUCER_LEAN_MAJOR
            || (major == MIN_PRODUCER_LEAN_MAJOR && minor < MIN_PRODUCER_LEAN_MINOR),
    ensures
        !spec_version_ge_min_lean(major, minor, patch),
{
}

/// Constructive refutation: any all-zero 32-byte digest is rejected as a base closure pin.
pub proof fn lemma_zero_digest_profile_rejected(d: Seq<u8>)
    requires
        d.len() == 32,
        forall|k: int| 0 <= k < 32 ==> #[trigger] d[k] == 0u8,
    ensures
        !spec_digest32_nonzero(d),
{
}

/// Constructive refutation: any cyclic/self-referential index `ref_idx >= cur_idx` violates
/// strict DAG acyclicity (`ref_idx < cur_idx`).
pub proof fn lemma_cyclic_backedge_rejected(cur_idx: u32, ref_idx: u32)
    requires
        ref_idx >= cur_idx,
    ensures
        !(ref_idx < cur_idx),
{
}

/// Proof lemma: strict lexicographical slice ordering is transitive.
pub proof fn lemma_slice_bytes_lt_trans(
    buf: Seq<u8>,
    off_a: int,
    len_a: int,
    off_b: int,
    len_b: int,
    off_c: int,
    len_c: int,
)
    requires
        spec_slice_bytes_lt(buf, off_a, len_a, off_b, len_b),
        spec_slice_bytes_lt(buf, off_b, len_b, off_c, len_c),
    ensures
        spec_slice_bytes_lt(buf, off_a, len_a, off_c, len_c),
{
    let k1 = choose|k: int| spec_slice_bytes_lt_at(buf, off_a, len_a, off_b, len_b, k);
    let k2 = choose|k: int| spec_slice_bytes_lt_at(buf, off_b, len_b, off_c, len_c, k);
    let k = if k1 <= k2 { k1 } else { k2 };
    assert(0 <= k <= len_a && 0 <= k <= len_c);
    assert forall|j: int| 0 <= j < k implies #[trigger] buf[off_a + j] == buf[off_c + j] by {
        assert(buf[off_a + j] == buf[off_b + j]);
        assert(buf[off_b + j] == buf[off_c + j]);
    };
    if k1 < k2 {
        if k1 < len_a && k1 < len_b && buf[off_a + k1] < buf[off_b + k1] {
            assert(buf[off_b + k1] == buf[off_c + k1]);
            assert(k1 < len_c);
            assert(buf[off_a + k1] < buf[off_c + k1]);
        } else {
            assert(k1 == len_a && len_a < len_b);
            assert(len_a < k2 && k2 <= len_c);
            assert(k == len_a && len_a < len_c);
        }
    } else if k2 < k1 {
        assert(buf[off_a + k2] == buf[off_b + k2]);
        if k2 < len_b && k2 < len_c && buf[off_b + k2] < buf[off_c + k2] {
            assert(k2 < len_a);
            assert(buf[off_a + k2] < buf[off_c + k2]);
        } else {
            assert(k2 == len_b && len_b < len_c);
            assert(false);
        }
    } else {
        assert(k1 == k2);
        if k1 < len_a && k1 < len_b && buf[off_a + k1] < buf[off_b + k1] {
            if k2 < len_b && k2 < len_c && buf[off_b + k2] < buf[off_c + k2] {
                assert(buf[off_a + k] < buf[off_c + k]);
            } else {
                assert(k2 == len_b);
                assert(false);
            }
        } else {
            assert(k1 == len_a && len_a < len_b);
            assert(k2 == len_a < len_b);
            assert(k2 < len_c);
            assert(k == len_a && len_a < len_c);
        }
    }
    assert(spec_slice_bytes_lt_at(buf, off_a, len_a, off_c, len_c, k));
}

/// Proof lemma: strict lexicographical ordering implies inequality.
pub proof fn lemma_slice_bytes_lt_implies_ne(
    buf: Seq<u8>,
    off_a: int,
    len_a: int,
    off_b: int,
    len_b: int,
)
    requires
        spec_slice_bytes_lt(buf, off_a, len_a, off_b, len_b),
    ensures
        !spec_slice_bytes_eq(buf, off_a, len_a, off_b, len_b),
{
    let k = choose|k: int| spec_slice_bytes_lt_at(buf, off_a, len_a, off_b, len_b, k);
    if spec_slice_bytes_eq(buf, off_a, len_a, off_b, len_b) {
        if k < len_a && k < len_b && buf[off_a + k] < buf[off_b + k] {
            assert(buf[off_a + k] == buf[off_b + k]);
            assert(false);
        } else {
            assert(len_a == len_b);
            assert(false);
        }
    }
}

/// Inductive lemma: adjacent strictly ascending IDs imply `entries[i].id < entries[j].id`
/// for every pair `0 <= i < j < entries.len()`.
pub proof fn lemma_allowlist_ascending_pair_lt(
    id_buf: Seq<u8>,
    entries: Seq<BaseProfileAllowlistEntryDesc>,
    i: int,
    j: int,
)
    requires
        spec_allowlist_ids_strictly_ascending(id_buf, entries),
        0 <= i < j < entries.len(),
    ensures
        spec_slice_bytes_lt(
            id_buf,
            entries[i].id_off as int,
            entries[i].id_len as int,
            entries[j].id_off as int,
            entries[j].id_len as int,
        ),
    decreases j - i,
{
    if j == i + 1 {
        assert(spec_slice_bytes_lt(
            id_buf,
            entries[i].id_off as int,
            entries[i].id_len as int,
            entries[i + 1].id_off as int,
            entries[i + 1].id_len as int,
        ));
    } else {
        lemma_allowlist_ascending_pair_lt(id_buf, entries, i, j - 1);
        assert(spec_slice_bytes_lt(
            id_buf,
            entries[j - 1].id_off as int,
            entries[j - 1].id_len as int,
            entries[j].id_off as int,
            entries[j].id_len as int,
        ));
        lemma_slice_bytes_lt_trans(
            id_buf,
            entries[i].id_off as int,
            entries[i].id_len as int,
            entries[j - 1].id_off as int,
            entries[j - 1].id_len as int,
            entries[j].id_off as int,
            entries[j].id_len as int,
        );
    }
}

/// Proof lemma: adjacent strictly ascending IDs imply global pairwise uniqueness across
/// all `0 <= i < j < entries.len()`.
pub proof fn lemma_strictly_ascending_ids_pairwise_unique(
    id_buf: Seq<u8>,
    entries: Seq<BaseProfileAllowlistEntryDesc>,
)
    requires
        spec_allowlist_ids_strictly_ascending(id_buf, entries),
    ensures
        spec_allowlist_ids_pairwise_unique(id_buf, entries),
{
    assert forall|i: int, j: int|
        #![trigger entries[i], entries[j]]
        0 <= i < j < entries.len() implies !spec_slice_bytes_eq(
        id_buf,
        entries[i].id_off as int,
        entries[i].id_len as int,
        entries[j].id_off as int,
        entries[j].id_len as int,
    ) by {
        lemma_allowlist_ascending_pair_lt(id_buf, entries, i, j);
        lemma_slice_bytes_lt_implies_ne(
            id_buf,
            entries[i].id_off as int,
            entries[i].id_len as int,
            entries[j].id_off as int,
            entries[j].id_len as int,
        );
    };
}

} // verus!

/// Map `nld1_nfat_core::Nld1CoreError` into `BinaryDeltaTableCoreError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_nld1_nfat_error(e: Nld1NfatError) -> BinaryDeltaTableCoreError {
    match e {
        Nld1NfatError::WireTooLarge
        | Nld1NfatError::DeclCountExceedsMax
        | Nld1NfatError::StringTableExceedsMax
        | Nld1NfatError::NameTableExceedsMax
        | Nld1NfatError::LevelTableExceedsMax
        | Nld1NfatError::ExprTableExceedsMax => BinaryDeltaTableCoreError::LimitExceeded,
        Nld1NfatError::TruncatedHeader
        | Nld1NfatError::SectionOverflow
        | Nld1NfatError::SectionOutOfBounds
        | Nld1NfatError::SectionNotContiguous
        | Nld1NfatError::TruncatedPayload => BinaryDeltaTableCoreError::Truncated,
        Nld1NfatError::BadMagic => BinaryDeltaTableCoreError::InvalidMagic,
        Nld1NfatError::UnsupportedVersion => BinaryDeltaTableCoreError::UnsupportedVersion,
        Nld1NfatError::NonZeroFlags => BinaryDeltaTableCoreError::InvalidFlags,
        Nld1NfatError::LengthNotExhausted | Nld1NfatError::TrailingBytes => {
            BinaryDeltaTableCoreError::TrailingBytes
        }
    }
}

/// Map `binary_delta_core::Nld1CoreError` into `BinaryDeltaTableCoreError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_binary_delta_core_error(e: BdCoreError) -> BinaryDeltaTableCoreError {
    match e {
        BdCoreError::BadMagic => BinaryDeltaTableCoreError::InvalidMagic,
        BdCoreError::UnsupportedVersion => BinaryDeltaTableCoreError::UnsupportedVersion,
        BdCoreError::NonZeroFlags => BinaryDeltaTableCoreError::InvalidFlags,
        BdCoreError::WireTooLarge
        | BdCoreError::SectionCountExceedsMax
        | BdCoreError::HeaderPayloadOverflow => BinaryDeltaTableCoreError::LimitExceeded,
        BdCoreError::TruncatedHeader
        | BdCoreError::TruncatedPayload
        | BdCoreError::OffsetOutOfBounds
        | BdCoreError::Uleb128Truncated => BinaryDeltaTableCoreError::Truncated,
        BdCoreError::TrailingBytes => BinaryDeltaTableCoreError::TrailingBytes,
        BdCoreError::ZeroSections
        | BdCoreError::InvalidMaxBytes
        | BdCoreError::Uleb128Overflow
        | BdCoreError::Uleb128NonCanonical => BinaryDeltaTableCoreError::InvalidTag,
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            (off as int) + 32 <= bytes@.len(),
        ensures
            forall|k: int| 0 <= k < 32 ==> #[trigger] res@[k] == bytes@[(off as int) + k],
    )
)]
fn read_bytes32(bytes: &[u8], off: usize) -> [u8; 32] {
    [
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
        bytes[off + 4],
        bytes[off + 5],
        bytes[off + 6],
        bytes[off + 7],
        bytes[off + 8],
        bytes[off + 9],
        bytes[off + 10],
        bytes[off + 11],
        bytes[off + 12],
        bytes[off + 13],
        bytes[off + 14],
        bytes[off + 15],
        bytes[off + 16],
        bytes[off + 17],
        bytes[off + 18],
        bytes[off + 19],
        bytes[off + 20],
        bytes[off + 21],
        bytes[off + 22],
        bytes[off + 23],
        bytes[off + 24],
        bytes[off + 25],
        bytes[off + 26],
        bytes[off + 27],
        bytes[off + 28],
        bytes[off + 29],
        bytes[off + 30],
        bytes[off + 31],
    ]
}

/// Exact byte-for-byte equality on two 32-byte digests.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_digest32_eq(a@, b@),
    )
)]
pub fn digest32_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases 32 - i,
    ))]
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Check that a 32-byte digest is not all zeros.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_digest32_nonzero(d@),
    )
)]
pub fn is_nonzero_digest32(d: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases 32 - i,
    ))]
    while i < 32 {
        if d[i] != 0u8 {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Parse the fixed 96-byte `NLD1` envelope header and return `(payload_off, total_len)`
/// so callers can compute the payload BLAKE3 digest over `&bytes[..64]` and
/// `&bytes[payload_off..total_len]` before minting [`VerifiedNld1TableBoundsWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((poff, tlen)) =>
                    poff == NLD1_HEADER_BYTES
                    && tlen == bytes@.len()
                    && NLD1_HEADER_PREFIX_BYTES <= poff
                    && poff <= tlen,
                Err(_) => true,
            }
    )
)]
pub fn extract_nld1_envelope_bounds(
    bytes: &[u8],
    max_wire_bytes: usize,
) -> Result<(usize, usize), BinaryDeltaTableCoreError> {
    let env = match parse_nld1_header_envelope(bytes, max_wire_bytes) {
        Ok(v) => v,
        Err(e) => return Err(map_nld1_nfat_error(e)),
    };
    Ok((env.payload_off, env.total_len))
}

/// Verify the `NLD1` 96-byte header envelope, payload BLAKE3 digest equality, and all five
/// table count ceilings, minting [`VerifiedNld1TableBoundsWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_nld1_header_envelope_valid(bytes@, max_wire_bytes)
                    && spec_tbl_witness_version(w) == NLD1_VERSION
                    && spec_tbl_witness_flags(w) == 0u16
                    && spec_tbl_witness_header_len(w) == NLD1_HEADER_BYTES
                    && spec_tbl_witness_total_len(w) == bytes@.len()
                    && spec_tbl_witness_header_len(w) + spec_tbl_witness_payload_len(w)
                        == spec_tbl_witness_total_len(w)
                    && spec_nld1_table_bounds_valid(
                        spec_tbl_witness_delta_decls(w),
                        spec_tbl_witness_strings(w),
                        spec_tbl_witness_names(w),
                        spec_tbl_witness_levels(w),
                        spec_tbl_witness_exprs(w),
                    ),
                Err(_) => true,
            }
    )
)]
pub fn verify_nld1_table_bounds_and_envelope(
    bytes: &[u8],
    max_wire_bytes: usize,
    computed_payload_blake3: &[u8; 32],
) -> Result<VerifiedNld1TableBoundsWitness, BinaryDeltaTableCoreError> {
    let env = match parse_nld1_header_envelope(bytes, max_wire_bytes) {
        Ok(v) => v,
        Err(e) => return Err(map_nld1_nfat_error(e)),
    };
    let magic: [u8; 4] = [bytes[0], bytes[1], bytes[2], bytes[3]];
    let hdr = match verify_nld1_header_envelope(
        &magic,
        env.version,
        env.flags,
        5u32,
        env.payload_len as u64,
        env.total_len as u64,
    ) {
        Ok(h) => h,
        Err(e) => return Err(map_binary_delta_core_error(e)),
    };
    let base_closure_blake3 = read_bytes32(bytes, 8usize);
    let delta_payload_blake3 = read_bytes32(bytes, NLD1_HEADER_PREFIX_BYTES);
    if !digest32_eq(computed_payload_blake3, &delta_payload_blake3) {
        return Err(BinaryDeltaTableCoreError::PayloadHashMismatch);
    }
    match validate_nld1_table_bounds(env) {
        Ok(()) => {}
        Err(e) => return Err(map_nld1_nfat_error(e)),
    }
    Ok(VerifiedNld1TableBoundsWitness {
        version: hdr.version(),
        flags: hdr.flags(),
        header_len: hdr.header_len() as usize,
        payload_len: hdr.payload_len() as usize,
        total_len: hdr.total_bytes() as usize,
        base_decl_count: env.base_decl_count,
        delta_decl_count: env.delta_decl_count,
        string_table_len: env.string_table_len,
        name_table_len: env.name_table_len,
        level_table_len: env.level_table_len,
        expr_table_len: env.expr_table_len,
        base_closure_blake3,
        delta_payload_blake3,
    })
}

/// Verify contiguous non-overlapping 5-table section layout and exact trailing-byte exhaustion
/// against a minted [`VerifiedNld1TableBoundsWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                spec_tbl_witness_header_len(*w) <= section_ends@[0]
                && section_ends@[0] <= section_ends@[1]
                && section_ends@[1] <= section_ends@[2]
                && section_ends@[2] <= section_ends@[3]
                && section_ends@[3] <= section_ends@[4]
                && section_ends@[4] == spec_tbl_witness_total_len(*w)
            ),
    )
)]
pub fn verify_nld1_table_section_exhaustion(
    w: &VerifiedNld1TableBoundsWitness,
    section_ends: &[usize; 5],
) -> Result<(), BinaryDeltaTableCoreError> {
    let start = w.header_len();
    let total = w.total_len();
    match validate_nld1_contiguous_sections(start, total, section_ends) {
        Ok(()) => {}
        Err(e) => return Err(map_nld1_nfat_error(e)),
    }
    match validate_nld1_stream_exhaustion(section_ends[4], total) {
        Ok(()) => Ok(()),
        Err(e) => Err(map_nld1_nfat_error(e)),
    }
}

/// Decode a single `u8` byte with Verus-proved bounds check and strict forward progress.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((val, next)) =>
                    pos < bytes@.len() && val == bytes@[pos as int] && next == pos + 1,
                Err(BinaryDeltaTableCoreError::Truncated) => pos >= bytes@.len(),
                Err(_) => false,
            }
    )
)]
pub fn decode_nld1_u8(bytes: &[u8], pos: usize) -> Result<(u8, usize), BinaryDeltaTableCoreError> {
    if pos >= bytes.len() {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    Ok((bytes[pos], pos + 1usize))
}

/// Decode a strict wire boolean (`0u8 => false`, `1u8 => true`, anything else `InvalidTag`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((val, next)) =>
                    pos < bytes@.len()
                    && next == pos + 1
                    && (val <==> bytes@[pos as int] == 1u8)
                    && (bytes@[pos as int] == 0u8 || bytes@[pos as int] == 1u8),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_bool(
    bytes: &[u8],
    pos: usize,
) -> Result<(bool, usize), BinaryDeltaTableCoreError> {
    let (b, next) = decode_nld1_u8(bytes, pos)?;
    if b == 0u8 {
        Ok((false, next))
    } else if b == 1u8 {
        Ok((true, next))
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Decode a canonical bounded `u32` ULEB128 varint (at most 5 bytes, value `<= u32::MAX`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, next)) => next > pos && next <= bytes@.len(),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_v32(
    bytes: &[u8],
    pos: usize,
) -> Result<(u32, usize), BinaryDeltaTableCoreError> {
    let (val, next) = match decode_uleb128_bounded(bytes, pos, ULEB128_MAX_BYTES_U32) {
        Ok(v) => v,
        Err(e) => return Err(map_binary_delta_core_error(e)),
    };
    if val > (u32::MAX as u64) {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok((val as u32, next))
}

/// Decode a canonical bounded `u64` ULEB128 varint (at most 10 bytes, zero overflow).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, next)) => next > pos && next <= bytes@.len(),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_v64(
    bytes: &[u8],
    pos: usize,
) -> Result<(u64, usize), BinaryDeltaTableCoreError> {
    match decode_uleb128_bounded(bytes, pos, ULEB128_MAX_BYTES_U64) {
        Ok(v) => Ok(v),
        Err(e) => Err(map_binary_delta_core_error(e)),
    }
}

/// Decode a bounded `u32` table index enforcing `min <= val` and either `val < max`
/// (`exclusive == true`) or `val <= max` (`exclusive == false`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((val, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && val >= min
                    && (if exclusive { val < max } else { val <= max }),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_idx(
    bytes: &[u8],
    pos: usize,
    min: u32,
    max: u32,
    exclusive: bool,
) -> Result<(u32, usize), BinaryDeltaTableCoreError> {
    let (val, next) = decode_nld1_v32(bytes, pos)?;
    let in_range = if exclusive {
        val >= min && val < max
    } else {
        val >= min && val <= max
    };
    if !in_range {
        return Err(BinaryDeltaTableCoreError::InvalidIndex);
    }
    Ok((val, next))
}

/// Decode a bounded list length (`<= MAX_DELTA_LIST_ITEMS`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((len, next)) =>
                    next > pos && next <= bytes@.len() && len <= MAX_DELTA_LIST_ITEMS,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_list_len(
    bytes: &[u8],
    pos: usize,
) -> Result<(usize, usize), BinaryDeltaTableCoreError> {
    let (raw, next) = decode_nld1_v32(bytes, pos)?;
    let len = raw as usize;
    if len > MAX_DELTA_LIST_ITEMS {
        return Err(BinaryDeltaTableCoreError::LimitExceeded);
    }
    Ok((len, next))
}

/// Enforce `MAX_DELTA_RECURSION_DEPTH` (`2_048`) and narrow safely to `u16`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> depth <= MAX_DELTA_RECURSION_DEPTH,
            match res {
                Ok(d) => d as usize == depth && depth <= MAX_DELTA_RECURSION_DEPTH,
                Err(BinaryDeltaTableCoreError::DepthExceeded) => depth > MAX_DELTA_RECURSION_DEPTH,
                Err(_) => false,
            }
    )
)]
pub fn check_nld1_depth(depth: usize) -> Result<u16, BinaryDeltaTableCoreError> {
    if depth > MAX_DELTA_RECURSION_DEPTH {
        return Err(BinaryDeltaTableCoreError::DepthExceeded);
    }
    Ok(depth as u16)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            (idx as usize) <= depths@.len(),
        ensures
            idx == 0u32 ==> res == 0usize,
            idx > 0u32 ==> res == depths@[(idx as int) - 1] as usize,
    )
)]
fn lookup_depth_1based(depths: &[u16], idx: u32) -> usize {
    if idx == 0u32 {
        0usize
    } else {
        depths[(idx - 1u32) as usize] as usize
    }
}

/// Decode and validate one `NLD1` string-table entry: bounded ULEB128 byte length
/// (`<= MAX_DELTA_STRING_BYTES`), bounds-checked wire slice, and full RFC 3629 UTF-8 validity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((span, next)) =>
                    span.len <= MAX_DELTA_STRING_BYTES
                    && span.start > pos
                    && span.start + span.len == next
                    && next <= bytes@.len(),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_string_entry(
    bytes: &[u8],
    pos: usize,
) -> Result<(Nld1ByteSpan, usize), BinaryDeltaTableCoreError> {
    let (raw_len, start) = decode_nld1_v32(bytes, pos)?;
    let slen = raw_len as usize;
    if slen > MAX_DELTA_STRING_BYTES {
        return Err(BinaryDeltaTableCoreError::LimitExceeded);
    }
    let end = match validate_nld1_cursor_advance(start, slen, bytes.len()) {
        Ok(e) => e,
        Err(e) => return Err(map_nld1_nfat_error(e)),
    };
    match validate_utf8_bytes(&bytes[start..end]) {
        Ok(()) => {}
        Err(_) => return Err(BinaryDeltaTableCoreError::InvalidUtf8),
    }
    Ok((Nld1ByteSpan { start, len: slen }, end))
}

/// Decode and validate one `NLD1` name-table entry at 1-based index `cur_idx_1based`,
/// proving strict DAG acyclicity (`parent < cur_idx_1based`), bounded recursion depth
/// (`<= MAX_DELTA_RECURSION_DEPTH`), valid `NAME_TAG_*`, bounded `str_idx`, and
/// `SEG_STR`/`SEG_NUM` disjointness via `is_valid_delta_str_segment`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((entry, depth, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && (depth as usize) <= MAX_DELTA_RECURSION_DEPTH
                    && match entry {
                        DeltaNameEntry::Str { parent, str_idx } =>
                            parent < cur_idx_1based && (str_idx as usize) < str_spans@.len(),
                        DeltaNameEntry::Num { parent, val: _ } =>
                            parent < cur_idx_1based,
                    },
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_name_entry(
    bytes: &[u8],
    pos: usize,
    cur_idx_1based: u32,
    str_spans: &[Nld1ByteSpan],
    depths: &[u16],
) -> Result<(DeltaNameEntry, u16, usize), BinaryDeltaTableCoreError> {
    if cur_idx_1based == 0u32 || ((cur_idx_1based - 1u32) as usize) != depths.len() {
        return Err(BinaryDeltaTableCoreError::InvalidIndex);
    }
    if str_spans.len() > (u32::MAX as usize) {
        return Err(BinaryDeltaTableCoreError::LimitExceeded);
    }
    let sl = str_spans.len() as u32;
    let (tag, p1) = decode_nld1_u8(bytes, pos)?;
    let (parent, p2) = decode_nld1_idx(bytes, p1, 0u32, cur_idx_1based, true)?;
    let parent_depth = lookup_depth_1based(depths, parent);
    let depth = check_nld1_depth(parent_depth + 1usize)?;
    if tag == NAME_TAG_STR {
        let (str_idx, p3) = decode_nld1_idx(bytes, p2, 0u32, sl, true)?;
        let sp = str_spans[str_idx as usize];
        if sp.start > bytes.len() || sp.len > bytes.len() - sp.start {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        let seg = &bytes[sp.start..sp.start + sp.len];
        if !is_valid_delta_str_segment(seg) {
            return Err(BinaryDeltaTableCoreError::InvalidUtf8);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_is_valid_delta_str_segment(seg@));
        }
        Ok((DeltaNameEntry::Str { parent, str_idx }, depth, p3))
    } else if tag == NAME_TAG_NUM {
        let (val, p3) = decode_nld1_v64(bytes, p2)?;
        Ok((DeltaNameEntry::Num { parent, val }, depth, p3))
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Decode and validate one `NLD1` universe-level table entry at 1-based index
/// `cur_idx_1based`, proving strict DAG acyclicity (`child < cur_idx_1based`),
/// bounded parameter name (`1 <= name <= name_table_len`), valid `LEVEL_TAG_*`,
/// and bounded recursion depth (`<= MAX_DELTA_RECURSION_DEPTH`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((level, depth, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && (depth as usize) <= MAX_DELTA_RECURSION_DEPTH
                    && match level {
                        DeltaLevel::Succ(a) => a < cur_idx_1based,
                        DeltaLevel::Max(a, b) => a < cur_idx_1based && b < cur_idx_1based,
                        DeltaLevel::IMax(a, b) => a < cur_idx_1based && b < cur_idx_1based,
                        DeltaLevel::Param(nm) => 1u32 <= nm && nm <= name_table_len,
                    },
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_level_entry(
    bytes: &[u8],
    pos: usize,
    cur_idx_1based: u32,
    name_table_len: u32,
    depths: &[u16],
) -> Result<(DeltaLevel, u16, usize), BinaryDeltaTableCoreError> {
    if cur_idx_1based == 0u32 || ((cur_idx_1based - 1u32) as usize) != depths.len() {
        return Err(BinaryDeltaTableCoreError::InvalidIndex);
    }
    let (tag, p1) = decode_nld1_u8(bytes, pos)?;
    if tag == LEVEL_TAG_SUCC {
        let (a, p2) = decode_nld1_idx(bytes, p1, 0u32, cur_idx_1based, true)?;
        let depth = check_nld1_depth(lookup_depth_1based(depths, a) + 1usize)?;
        Ok((DeltaLevel::Succ(a), depth, p2))
    } else if tag == LEVEL_TAG_MAX || tag == LEVEL_TAG_IMAX {
        let (a, p2) = decode_nld1_idx(bytes, p1, 0u32, cur_idx_1based, true)?;
        let (b, p3) = decode_nld1_idx(bytes, p2, 0u32, cur_idx_1based, true)?;
        let da = lookup_depth_1based(depths, a);
        let db = lookup_depth_1based(depths, b);
        let m = if da >= db { da } else { db };
        let depth = check_nld1_depth(m + 1usize)?;
        let lvl = if tag == LEVEL_TAG_MAX {
            DeltaLevel::Max(a, b)
        } else {
            DeltaLevel::IMax(a, b)
        };
        Ok((lvl, depth, p3))
    } else if tag == LEVEL_TAG_PARAM {
        let (nm, p2) = decode_nld1_idx(bytes, p1, 1u32, name_table_len, false)?;
        let depth = check_nld1_depth(1usize)?;
        Ok((DeltaLevel::Param(nm), depth, p2))
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Decode and validate one `NLD1` expression-table entry at 0-based index `cur_idx_0based`,
/// proving strict DAG acyclicity (`child < cur_idx_0based`), binder info `<= 3`,
/// boolean `nondep` tag, canonical decimal `NatLit`, bounded list lengths, and
/// bounded recursion depth (`<= MAX_DELTA_RECURSION_DEPTH`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((entry, depth, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && (depth as usize) <= MAX_DELTA_RECURSION_DEPTH
                    && match entry {
                        DecodedNld1ExprEntry::BVar(_) => true,
                        DecodedNld1ExprEntry::Sort(lvl) => lvl <= level_table_len,
                        DecodedNld1ExprEntry::ConstHeader(name, us_len) =>
                            1u32 <= name && name <= name_table_len
                                && us_len <= MAX_DELTA_LIST_ITEMS,
                        DecodedNld1ExprEntry::App(fn_expr, arg_expr) =>
                            fn_expr < cur_idx_0based && arg_expr < cur_idx_0based,
                        DecodedNld1ExprEntry::Lam(binder_name, binder_info, ty, body) =>
                            binder_name <= name_table_len
                                && binder_info <= BINDER_INST_IMPLICIT
                                && ty < cur_idx_0based
                                && body < cur_idx_0based,
                        DecodedNld1ExprEntry::ForallE(binder_name, binder_info, ty, body) =>
                            binder_name <= name_table_len
                                && binder_info <= BINDER_INST_IMPLICIT
                                && ty < cur_idx_0based
                                && body < cur_idx_0based,
                        DecodedNld1ExprEntry::LetE(decl_name, ty, val, body, _) =>
                            decl_name <= name_table_len
                                && ty < cur_idx_0based
                                && val < cur_idx_0based
                                && body < cur_idx_0based,
                        DecodedNld1ExprEntry::NatLit(si) => (si as usize) < str_spans@.len(),
                        DecodedNld1ExprEntry::StrLit(si) => (si as usize) < str_spans@.len(),
                        DecodedNld1ExprEntry::Proj(type_name, _, struct_expr) =>
                            1u32 <= type_name
                                && type_name <= name_table_len
                                && struct_expr < cur_idx_0based,
                    },
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_expr_entry(
    bytes: &[u8],
    pos: usize,
    cur_idx_0based: u32,
    str_spans: &[Nld1ByteSpan],
    name_table_len: u32,
    level_table_len: u32,
    depths: &[u16],
) -> Result<(DecodedNld1ExprEntry, u16, usize), BinaryDeltaTableCoreError> {
    if (cur_idx_0based as usize) != depths.len() {
        return Err(BinaryDeltaTableCoreError::InvalidIndex);
    }
    if str_spans.len() > (u32::MAX as usize) {
        return Err(BinaryDeltaTableCoreError::LimitExceeded);
    }
    let sl = str_spans.len() as u32;
    let (tag, p1) = decode_nld1_u8(bytes, pos)?;
    if tag == EXPR_TAG_BVAR {
        let (bv, p2) = decode_nld1_v64(bytes, p1)?;
        let depth = check_nld1_depth(1usize)?;
        Ok((DecodedNld1ExprEntry::BVar(bv), depth, p2))
    } else if tag == EXPR_TAG_SORT {
        let (lvl, p2) = decode_nld1_idx(bytes, p1, 0u32, level_table_len, false)?;
        let depth = check_nld1_depth(1usize)?;
        Ok((DecodedNld1ExprEntry::Sort(lvl), depth, p2))
    } else if tag == EXPR_TAG_CONST {
        let (name, p2) = decode_nld1_idx(bytes, p1, 1u32, name_table_len, false)?;
        let (us_len, p3) = decode_nld1_list_len(bytes, p2)?;
        let depth = check_nld1_depth(1usize)?;
        Ok((DecodedNld1ExprEntry::ConstHeader(name, us_len), depth, p3))
    } else if tag == EXPR_TAG_APP {
        let (fn_expr, p2) = decode_nld1_idx(bytes, p1, 0u32, cur_idx_0based, true)?;
        let (arg_expr, p3) = decode_nld1_idx(bytes, p2, 0u32, cur_idx_0based, true)?;
        let df = depths[fn_expr as usize] as usize;
        let da = depths[arg_expr as usize] as usize;
        let m = if df >= da { df } else { da };
        let depth = check_nld1_depth(m + 1usize)?;
        Ok((DecodedNld1ExprEntry::App(fn_expr, arg_expr), depth, p3))
    } else if tag == EXPR_TAG_LAM || tag == EXPR_TAG_FORALL {
        let (binder_name, p2) = decode_nld1_idx(bytes, p1, 0u32, name_table_len, false)?;
        let (binder_info, p3) = decode_nld1_u8(bytes, p2)?;
        if binder_info > BINDER_INST_IMPLICIT {
            return Err(BinaryDeltaTableCoreError::InvalidTag);
        }
        let (ty, p4) = decode_nld1_idx(bytes, p3, 0u32, cur_idx_0based, true)?;
        let (body, p5) = decode_nld1_idx(bytes, p4, 0u32, cur_idx_0based, true)?;
        let dt = depths[ty as usize] as usize;
        let db = depths[body as usize] as usize;
        let m = if dt >= db { dt } else { db };
        let depth = check_nld1_depth(m + 1usize)?;
        let e = if tag == EXPR_TAG_LAM {
            DecodedNld1ExprEntry::Lam(binder_name, binder_info, ty, body)
        } else {
            DecodedNld1ExprEntry::ForallE(binder_name, binder_info, ty, body)
        };
        Ok((e, depth, p5))
    } else if tag == EXPR_TAG_LET {
        let (decl_name, p2) = decode_nld1_idx(bytes, p1, 0u32, name_table_len, false)?;
        let (nondep, p3) = decode_nld1_bool(bytes, p2)?;
        let (ty, p4) = decode_nld1_idx(bytes, p3, 0u32, cur_idx_0based, true)?;
        let (val, p5) = decode_nld1_idx(bytes, p4, 0u32, cur_idx_0based, true)?;
        let (body, p6) = decode_nld1_idx(bytes, p5, 0u32, cur_idx_0based, true)?;
        let dt = depths[ty as usize] as usize;
        let dv = depths[val as usize] as usize;
        let db = depths[body as usize] as usize;
        let m0 = if dt >= dv { dt } else { dv };
        let m = if m0 >= db { m0 } else { db };
        let depth = check_nld1_depth(m + 1usize)?;
        Ok((
            DecodedNld1ExprEntry::LetE(decl_name, ty, val, body, nondep),
            depth,
            p6,
        ))
    } else if tag == EXPR_TAG_NAT_LIT {
        let (si, p2) = decode_nld1_idx(bytes, p1, 0u32, sl, true)?;
        let sp = str_spans[si as usize];
        if sp.start > bytes.len() || sp.len > bytes.len() - sp.start {
            return Err(BinaryDeltaTableCoreError::Truncated);
        }
        let lit = &bytes[sp.start..sp.start + sp.len];
        if !is_canonical_nat_val_bytes(lit) {
            return Err(BinaryDeltaTableCoreError::InvalidNatLit);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_is_canonical_nat_val(lit@));
        }
        let depth = check_nld1_depth(1usize)?;
        Ok((DecodedNld1ExprEntry::NatLit(si), depth, p2))
    } else if tag == EXPR_TAG_STR_LIT {
        let (si, p2) = decode_nld1_idx(bytes, p1, 0u32, sl, true)?;
        let depth = check_nld1_depth(1usize)?;
        Ok((DecodedNld1ExprEntry::StrLit(si), depth, p2))
    } else if tag == EXPR_TAG_PROJ {
        let (type_name, p2) = decode_nld1_idx(bytes, p1, 1u32, name_table_len, false)?;
        let (idx, p3) = decode_nld1_v64(bytes, p2)?;
        let (struct_expr, p4) = decode_nld1_idx(bytes, p3, 0u32, cur_idx_0based, true)?;
        let ds = depths[struct_expr as usize] as usize;
        let depth = check_nld1_depth(ds + 1usize)?;
        Ok((
            DecodedNld1ExprEntry::Proj(type_name, idx, struct_expr),
            depth,
            p4,
        ))
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Decode declaration header prefix: `kind_tag <= 7`, `1 <= name <= name_table_len`,
/// and `level_params_len <= MAX_DELTA_LIST_ITEMS`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((kind_tag, name, lp_len, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && kind_tag <= DECL_TAG_REC
                    && 1u32 <= name
                    && name <= name_table_len
                    && lp_len <= MAX_DELTA_LIST_ITEMS,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_decl_prefix(
    bytes: &[u8],
    pos: usize,
    name_table_len: u32,
) -> Result<(u8, u32, usize, usize), BinaryDeltaTableCoreError> {
    let (kind_tag, p1) = decode_nld1_u8(bytes, pos)?;
    if kind_tag > DECL_TAG_REC {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    let (name, p2) = decode_nld1_idx(bytes, p1, 1u32, name_table_len, false)?;
    let (lp_len, p3) = decode_nld1_list_len(bytes, p2)?;
    Ok((kind_tag, name, lp_len, p3))
}

/// Decode `Def` declaration tail: `value_expr < expr_table_len` and `hint_tag <= 2`
/// (with optional `Regular(height)` `u32`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((val_expr, hint_tag, _height, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && val_expr < expr_table_len
                    && hint_tag <= HINT_TAG_REGULAR,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_def_tail(
    bytes: &[u8],
    pos: usize,
    expr_table_len: u32,
) -> Result<(u32, u8, u32, usize), BinaryDeltaTableCoreError> {
    let (val_expr, p1) = decode_nld1_idx(bytes, pos, 0u32, expr_table_len, true)?;
    let (hint_tag, p2) = decode_nld1_u8(bytes, p1)?;
    if hint_tag == HINT_TAG_OPAQUE || hint_tag == HINT_TAG_ABBREV {
        Ok((val_expr, hint_tag, 0u32, p2))
    } else if hint_tag == HINT_TAG_REGULAR {
        let (height, p3) = decode_nld1_v32(bytes, p2)?;
        Ok((val_expr, hint_tag, height, p3))
    } else {
        Err(BinaryDeltaTableCoreError::InvalidTag)
    }
}

/// Decode `Quot` declaration tail (`quot_tag <= QUOT_TAG_IND`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((quot_tag, next)) =>
                    next > pos && next <= bytes@.len() && quot_tag <= QUOT_TAG_IND,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_quot_tail(
    bytes: &[u8],
    pos: usize,
) -> Result<(u8, usize), BinaryDeltaTableCoreError> {
    let (quot_tag, p1) = decode_nld1_u8(bytes, pos)?;
    if quot_tag > QUOT_TAG_IND {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    Ok((quot_tag, p1))
}

/// Decode `Ind` declaration tail prefix: `num_params`, `num_indices`, and bounded `all_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, _, all_len, next)) =>
                    next > pos && next <= bytes@.len() && all_len <= MAX_DELTA_LIST_ITEMS,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_ind_tail_prefix(
    bytes: &[u8],
    pos: usize,
) -> Result<(u64, u64, usize, usize), BinaryDeltaTableCoreError> {
    let (num_params, p1) = decode_nld1_v64(bytes, pos)?;
    let (num_indices, p2) = decode_nld1_v64(bytes, p1)?;
    let (all_len, p3) = decode_nld1_list_len(bytes, p2)?;
    Ok((num_params, num_indices, all_len, p3))
}

/// Decode `Ind` declaration tail suffix: strict 2-bit `flags <= 3` (`is_rec`, `is_reflexive`)
/// and `num_nested`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, _, _, next)) => next > pos && next <= bytes@.len(),
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_ind_tail_suffix(
    bytes: &[u8],
    pos: usize,
) -> Result<(bool, bool, u64, usize), BinaryDeltaTableCoreError> {
    let (flags, p1) = decode_nld1_u8(bytes, pos)?;
    if flags > 3u8 {
        return Err(BinaryDeltaTableCoreError::InvalidTag);
    }
    let (num_nested, p2) = decode_nld1_v64(bytes, p1)?;
    Ok(((flags & 1u8) != 0u8, (flags & 2u8) != 0u8, num_nested, p2))
}

/// Decode `Ctor` declaration tail: `1 <= induct <= name_table_len` and `(cidx, num_params, num_fields)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((induct, _, _, _, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && 1u32 <= induct
                    && induct <= name_table_len,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_ctor_tail(
    bytes: &[u8],
    pos: usize,
    name_table_len: u32,
) -> Result<(u32, u64, u64, u64, usize), BinaryDeltaTableCoreError> {
    let (induct, p1) = decode_nld1_idx(bytes, pos, 1u32, name_table_len, false)?;
    let (cidx, p2) = decode_nld1_v64(bytes, p1)?;
    let (num_params, p3) = decode_nld1_v64(bytes, p2)?;
    let (num_fields, p4) = decode_nld1_v64(bytes, p3)?;
    Ok((induct, cidx, num_params, num_fields, p4))
}

/// Decode `Rec` declaration middle fields: `(num_params, num_indices, num_motives, num_minors, k, rules_len)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_, _, _, _, _, rules_len, next)) =>
                    next > pos && next <= bytes@.len() && rules_len <= MAX_DELTA_LIST_ITEMS,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_rec_tail_mid(
    bytes: &[u8],
    pos: usize,
) -> Result<(u64, u64, u64, u64, bool, usize, usize), BinaryDeltaTableCoreError> {
    let (num_params, p1) = decode_nld1_v64(bytes, pos)?;
    let (num_indices, p2) = decode_nld1_v64(bytes, p1)?;
    let (num_motives, p3) = decode_nld1_v64(bytes, p2)?;
    let (num_minors, p4) = decode_nld1_v64(bytes, p3)?;
    let (k, p5) = decode_nld1_bool(bytes, p4)?;
    let (rules_len, p6) = decode_nld1_list_len(bytes, p5)?;
    Ok((
        num_params,
        num_indices,
        num_motives,
        num_minors,
        k,
        rules_len,
        p6,
    ))
}

/// Decode one `Rec` declaration reduction rule: `1 <= ctor <= name_table_len`, `nfields`,
/// and `rhs < expr_table_len`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((ctor, _, rhs, next)) =>
                    next > pos
                    && next <= bytes@.len()
                    && 1u32 <= ctor
                    && ctor <= name_table_len
                    && rhs < expr_table_len,
                Err(_) => true,
            }
    )
)]
pub fn decode_nld1_rec_rule(
    bytes: &[u8],
    pos: usize,
    name_table_len: u32,
    expr_table_len: u32,
) -> Result<(u32, u64, u32, usize), BinaryDeltaTableCoreError> {
    let (ctor, p1) = decode_nld1_idx(bytes, pos, 1u32, name_table_len, false)?;
    let (nfields, p2) = decode_nld1_v64(bytes, p1)?;
    let (rhs, p3) = decode_nld1_idx(bytes, p2, 0u32, expr_table_len, true)?;
    Ok((ctor, nfields, rhs, p3))
}

/// Lexicographical `(a_major, a_minor, a_patch) >= (b_major, b_minor, b_patch)` comparison.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_version_ge(a_major, a_minor, a_patch, b_major, b_minor, b_patch),
    )
)]
pub const fn producer_version_ge(
    a_major: u16,
    a_minor: u16,
    a_patch: u16,
    b_major: u16,
    b_minor: u16,
    b_patch: u16,
) -> bool {
    a_major > b_major
        || (a_major == b_major && a_minor > b_minor)
        || (a_major == b_major && a_minor == b_minor && a_patch >= b_patch)
}

/// Verify that `(major, minor, patch) >= (4, 35, 0)` and mint [`VerifiedProducerLeanVersionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_version_ge_min_lean(major, minor, patch),
            match res {
                Ok(w) =>
                    spec_ver_witness_major(w) == major
                    && spec_ver_witness_minor(w) == minor
                    && spec_ver_witness_patch(w) == patch
                    && spec_version_ge_min_lean(major, minor, patch),
                Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion) =>
                    !spec_version_ge_min_lean(major, minor, patch),
                Err(_) => false,
            }
    )
)]
pub fn verify_producer_lean_version(
    major: u16,
    minor: u16,
    patch: u16,
) -> Result<VerifiedProducerLeanVersionWitness, BinaryDeltaTableCoreError> {
    if !producer_version_ge(
        major,
        minor,
        patch,
        MIN_PRODUCER_LEAN_MAJOR,
        MIN_PRODUCER_LEAN_MINOR,
        MIN_PRODUCER_LEAN_PATCH,
    ) {
        return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
    }
    Ok(VerifiedProducerLeanVersionWitness {
        major,
        minor,
        patch,
    })
}

/// Parse one canonical decimal `u16` segment `raw[start..end]` (non-empty, ASCII digits only,
/// zero leading `'0'` when len > 1, value `<= u16::MAX`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            start <= end && end <= raw@.len(),
        ensures
            match res {
                Ok(v) =>
                    end > start
                    && (end - start) <= 5
                    && spec_is_canonical_nat_val(raw@.subrange(start as int, end as int))
                    && (v as nat) == spec_decimal_prefix_val(raw@, start as int, (end - start) as nat),
                Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion) => true,
                Err(_) => false,
            }
    )
)]
fn parse_canonical_decimal_u16_span(
    raw: &[u8],
    start: usize,
    end: usize,
) -> Result<u16, BinaryDeltaTableCoreError> {
    let len = end - start;
    if len == 0usize || len > 5usize {
        return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
    }
    if len > 1usize && raw[start] == 0x30u8 {
        return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
    }
    let mut acc: u32 = 0u32;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end && end <= raw@.len(),
            len == end - start,
            1usize <= len <= 5usize,
            !(len > 1usize && raw@[start as int] == 0x30u8),
            0usize <= i <= len,
            acc as nat == spec_decimal_prefix_val(raw@, start as int, i as nat),
            (i == 0usize ==> acc == 0u32),
            (i == 1usize ==> acc <= 9u32),
            (i == 2usize ==> acc <= 99u32),
            (i == 3usize ==> acc <= 999u32),
            (i == 4usize ==> acc <= 9_999u32),
            (i == 5usize ==> acc <= 99_999u32),
            forall|k: int| 0 <= k < i as int ==> (
                0x30u8 <= #[trigger] raw@[(start as int) + k] && raw@[(start as int) + k] <= 0x39u8
            ),
        decreases len - i,
    ))]
    while i < len {
        let b = raw[start + i];
        if b < 0x30u8 || b > 0x39u8 {
            return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
        }
        let digit = (b - 0x30u8) as u32;
        acc = acc * 10u32 + digit;
        i = i + 1usize;
    }
    if acc > (u16::MAX as u32) {
        return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let sub = raw@.subrange(start as int, end as int);
        assert(sub.len() == len as int);
        assert forall|k: int| 0 <= k < sub.len() implies (
            0x30u8 <= #[trigger] sub[k] && sub[k] <= 0x39u8
        ) by {
            assert(sub[k] == raw@[(start as int) + k]);
        };
        assert(spec_is_canonical_nat_val(sub));
    }
    Ok(acc as u16)
}

/// Strictly parse canonical `major.minor.patch` bytes (exact 2 ASCII dots, canonical decimal
/// `u16` components with zero leading zeros, `(major, minor, patch) >= (4, 35, 0)`), minting
/// [`VerifiedProducerLeanVersionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => spec_version_ge_min_lean(
                    spec_ver_witness_major(w),
                    spec_ver_witness_minor(w),
                    spec_ver_witness_patch(w),
                ),
                Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion) => true,
                Err(_) => false,
            }
    )
)]
pub fn parse_producer_lean_version_strict(
    raw: &[u8],
) -> Result<VerifiedProducerLeanVersionWitness, BinaryDeltaTableCoreError> {
    let n = raw.len();
    let mut dot1: usize = n;
    let mut dot2: usize = n;
    let mut dot_count: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            0usize <= i <= n,
            dot_count <= 2usize,
            dot_count == 0usize ==> (dot1 == n && dot2 == n),
            dot_count == 1usize ==> (dot1 < i && dot2 == n),
            dot_count == 2usize ==> (dot1 < dot2 && dot2 < i),
        decreases n - i,
    ))]
    while i < n {
        if raw[i] == 0x2eu8 {
            if dot_count == 0usize {
                dot1 = i;
                dot_count = 1usize;
            } else if dot_count == 1usize {
                dot2 = i;
                dot_count = 2usize;
            } else {
                return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
            }
        }
        i = i + 1usize;
    }
    if dot_count != 2usize {
        return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
    }
    let major = parse_canonical_decimal_u16_span(raw, 0usize, dot1)?;
    let minor = parse_canonical_decimal_u16_span(raw, dot1 + 1usize, dot2)?;
    let patch = parse_canonical_decimal_u16_span(raw, dot2 + 1usize, n)?;
    verify_producer_lean_version(major, minor, patch)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_sem_profile_id_byte(b),
    )
)]
const fn is_sem_profile_id_byte(b: u8) -> bool {
    (b >= 0x61u8 && b <= 0x7au8)
        || (b >= 0x30u8 && b <= 0x39u8)
        || b == 0x2eu8
        || b == 0x5fu8
        || b == 0x3au8
        || b == 0x2fu8
        || b == 0x2du8
}

/// Validate `SemProfileId` ASCII identifier syntax, length (`1..=128`), and zero `".."`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_valid_sem_profile_id(raw@),
            res.is_err() ==> res == Err(BinaryDeltaTableCoreError::InvalidProfileId),
    )
)]
pub fn validate_sem_profile_id(raw: &[u8]) -> Result<(), BinaryDeltaTableCoreError> {
    let n = raw.len();
    if n == 0usize || n > MAX_SEM_PROFILE_ID_BYTES {
        return Err(BinaryDeltaTableCoreError::InvalidProfileId);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            1usize <= n <= MAX_SEM_PROFILE_ID_BYTES,
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> spec_is_sem_profile_id_byte(#[trigger] raw@[k]),
            forall|k: int|
                0 <= k && k + 1 < i as int
                    ==> !((#[trigger] raw@[k]) == 0x2eu8 && raw@[k + 1] == 0x2eu8),
        decreases n - i,
    ))]
    while i < n {
        let b = raw[i];
        if !is_sem_profile_id_byte(b) {
            return Err(BinaryDeltaTableCoreError::InvalidProfileId);
        }
        if i > 0usize && raw[i - 1usize] == 0x2eu8 && b == 0x2eu8 {
            return Err(BinaryDeltaTableCoreError::InvalidProfileId);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Validate a `PinnedBaseProfile`'s non-zero 32-byte digest and minimum Lean producer version
/// (`>= 4.35.0`), minting [`VerifiedProducerLeanVersionWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_digest32_nonzero(base_closure_blake3@)
                    && spec_version_ge_min_lean(min_major, min_minor, min_patch)
            ),
            match res {
                Ok(w) =>
                    spec_digest32_nonzero(base_closure_blake3@)
                    && spec_ver_witness_major(w) == min_major
                    && spec_ver_witness_minor(w) == min_minor
                    && spec_ver_witness_patch(w) == min_patch
                    && spec_version_ge_min_lean(min_major, min_minor, min_patch),
                Err(BinaryDeltaTableCoreError::BaseClosureMismatch) =>
                    !spec_digest32_nonzero(base_closure_blake3@),
                Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion) =>
                    spec_digest32_nonzero(base_closure_blake3@)
                    && !spec_version_ge_min_lean(min_major, min_minor, min_patch),
                Err(_) => false,
            }
    )
)]
pub fn validate_pinned_base_profile(
    min_major: u16,
    min_minor: u16,
    min_patch: u16,
    base_closure_blake3: &[u8; 32],
    _base_decl_count: u32,
) -> Result<VerifiedProducerLeanVersionWitness, BinaryDeltaTableCoreError> {
    if !is_nonzero_digest32(base_closure_blake3) {
        return Err(BinaryDeltaTableCoreError::BaseClosureMismatch);
    }
    verify_producer_lean_version(min_major, min_minor, min_patch)
}

/// Validate `BaseProfileAllowlist` entry count bounds (`1 <= len <= 64`) before buffering.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (1usize <= len && len <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES),
            match res {
                Ok(()) => 1usize <= len && len <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
                Err(BinaryDeltaTableCoreError::ProfileTableEmpty) => len == 0usize,
                Err(BinaryDeltaTableCoreError::ProfileTableLimitExceeded) =>
                    len > MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
                Err(_) => false,
            }
    )
)]
pub fn validate_base_profile_allowlist_len(len: usize) -> Result<(), BinaryDeltaTableCoreError> {
    if len == 0usize {
        return Err(BinaryDeltaTableCoreError::ProfileTableEmpty);
    }
    if len > MAX_BASE_PROFILE_ALLOWLIST_ENTRIES {
        return Err(BinaryDeltaTableCoreError::ProfileTableLimitExceeded);
    }
    Ok(())
}

/// Strict lexicographical byte-slice comparison `buf[off_a..+len_a] < buf[off_b..+len_b]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            (off_a as int) + (len_a as int) <= buf@.len(),
            (off_b as int) + (len_b as int) <= buf@.len(),
        ensures
            res <==> spec_slice_bytes_lt(buf@, off_a as int, len_a as int, off_b as int, len_b as int),
    )
)]
fn slice_bytes_lt(
    buf: &[u8],
    off_a: usize,
    len_a: usize,
    off_b: usize,
    len_b: usize,
) -> bool {
    let _buf_len = buf.len();
    let min_len = if len_a <= len_b { len_a } else { len_b };
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            _buf_len == buf@.len(),
            (off_a as int) + (len_a as int) <= _buf_len as int,
            (off_b as int) + (len_b as int) <= _buf_len as int,
            min_len == (if len_a <= len_b { len_a } else { len_b }),
            0usize <= k <= min_len,
            forall|j: int| 0 <= j < k as int ==> #[trigger] buf@[(off_a as int) + j] == buf@[(off_b as int) + j],
        decreases min_len - k,
    ))]
    while k < min_len {
        let ba = buf[off_a + k];
        let bb = buf[off_b + k];
        if ba < bb {
            #[cfg(verus_keep_ghost)]
            proof! {
                let kk = k as int;
                assert(spec_slice_bytes_lt_at(buf@, off_a as int, len_a as int, off_b as int, len_b as int, kk));
                assert(spec_slice_bytes_lt(buf@, off_a as int, len_a as int, off_b as int, len_b as int));
            }
            return true;
        }
        if ba > bb {
            #[cfg(verus_keep_ghost)]
            proof! {
                if spec_slice_bytes_lt(buf@, off_a as int, len_a as int, off_b as int, len_b as int) {
                    let kw = choose|kw: int|
                        spec_slice_bytes_lt_at(buf@, off_a as int, len_a as int, off_b as int, len_b as int, kw);
                    if kw < k as int {
                        assert(buf@[(off_a as int) + kw] == buf@[(off_b as int) + kw]);
                        assert(false);
                    } else if kw == k as int {
                        assert(buf@[(off_a as int) + kw] > buf@[(off_b as int) + kw]);
                        assert(false);
                    } else {
                        assert(buf@[(off_a as int) + (k as int)] == buf@[(off_b as int) + (k as int)]);
                        assert(false);
                    }
                }
            }
            return false;
        }
        k = k + 1usize;
    }
    let res = len_a < len_b;
    #[cfg(verus_keep_ghost)]
    proof! {
        if res {
            let kk = len_a as int;
            assert(spec_slice_bytes_lt_at(buf@, off_a as int, len_a as int, off_b as int, len_b as int, kk));
            assert(spec_slice_bytes_lt(buf@, off_a as int, len_a as int, off_b as int, len_b as int));
        } else {
            if spec_slice_bytes_lt(buf@, off_a as int, len_a as int, off_b as int, len_b as int) {
                let kw = choose|kw: int|
                    spec_slice_bytes_lt_at(buf@, off_a as int, len_a as int, off_b as int, len_b as int, kw);
                assert(kw < min_len as int);
                assert(buf@[(off_a as int) + kw] == buf@[(off_b as int) + kw]);
                assert(false);
            }
        }
    }
    res
}

/// Verify a `BaseProfileAllowlist` table: bounded non-empty count (`1..=64`), valid
/// `SemProfileId` bytes, non-zero digests, `min_producer_version >= 4.35.0`, strict
/// lexicographically ascending profile IDs (proved to imply global pairwise ID uniqueness),
/// and pairwise unique `(base_closure_blake3, base_decl_count)` checkpoints.
/// Mints [`VerifiedBaseProfileAllowlistWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_base_profile_allowlist_valid(id_buf@, entries@),
            match res {
                Ok(w) =>
                    spec_base_profile_allowlist_valid(id_buf@, entries@)
                    && spec_allowlist_ids_pairwise_unique(id_buf@, entries@)
                    && spec_allowlist_witness_count(w) == entries@.len()
                    && spec_allowlist_witness_asc(w)
                    && spec_allowlist_witness_uniq(w)
                    && spec_allowlist_witness_nz(w)
                    && spec_allowlist_witness_ver(w),
                Err(_) => !spec_base_profile_allowlist_valid(id_buf@, entries@),
            }
    )
)]
pub fn verify_base_profile_allowlist(
    id_buf: &[u8],
    entries: &[BaseProfileAllowlistEntryDesc],
) -> Result<VerifiedBaseProfileAllowlistWitness, BinaryDeltaTableCoreError> {
    let n = entries.len();
    validate_base_profile_allowlist_len(n)?;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries@.len(),
            1usize <= n <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> spec_allowlist_entry_valid(id_buf@, #[trigger] entries@[k]),
        decreases n - i,
    ))]
    while i < n {
        let e = entries[i];
        if e.id_off > id_buf.len() || e.id_len > id_buf.len() - e.id_off {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_allowlist_entry_valid(id_buf@, entries@[i as int]));
            }
            return Err(BinaryDeltaTableCoreError::InvalidProfileId);
        }
        let id_slice = &id_buf[e.id_off..e.id_off + e.id_len];
        match validate_sem_profile_id(id_slice) {
            Ok(()) => {}
            Err(err) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(id_slice@ == id_buf@.subrange(e.id_off as int, (e.id_off as int) + (e.id_len as int)));
                    assert(!spec_allowlist_entry_valid(id_buf@, entries@[i as int]));
                }
                return Err(err);
            }
        }
        match validate_pinned_base_profile(
            e.min_major,
            e.min_minor,
            e.min_patch,
            &e.base_closure_blake3,
            e.base_decl_count,
        ) {
            Ok(_) => {}
            Err(err) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_allowlist_entry_valid(id_buf@, entries@[i as int]));
                }
                return Err(err);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(id_slice@ == id_buf@.subrange(e.id_off as int, (e.id_off as int) + (e.id_len as int)));
            assert(spec_allowlist_entry_valid(id_buf@, entries@[i as int]));
        }
        i = i + 1usize;
    }

    let mut a: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries@.len(),
            1usize <= n <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
            forall|k: int| 0 <= k < n as int ==> spec_allowlist_entry_valid(id_buf@, #[trigger] entries@[k]),
            0usize <= a <= n - 1usize,
            forall|p: int, q: int|
                0 <= p && q == p + 1 && q <= a as int ==> spec_slice_bytes_lt(
                    id_buf@,
                    (#[trigger] entries@[p]).id_off as int,
                    entries@[p].id_len as int,
                    (#[trigger] entries@[q]).id_off as int,
                    entries@[q].id_len as int,
                ),
        decreases (n - 1usize) - a,
    ))]
    while a + 1usize < n {
        let e0 = entries[a];
        let e1 = entries[a + 1usize];
        if !slice_bytes_lt(id_buf, e0.id_off, e0.id_len, e1.id_off, e1.id_len) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = a as int;
                let q = p + 1;
                assert(!spec_slice_bytes_lt(
                    id_buf@,
                    entries@[p].id_off as int,
                    entries@[p].id_len as int,
                    entries@[q].id_off as int,
                    entries@[q].id_len as int,
                ));
                assert(!spec_allowlist_ids_strictly_ascending(id_buf@, entries@));
            }
            return Err(BinaryDeltaTableCoreError::DuplicateBaseProfile);
        }
        a = a + 1usize;
    }

    let mut x: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries@.len(),
            1usize <= n <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
            forall|k: int| 0 <= k < n as int ==> spec_allowlist_entry_valid(id_buf@, #[trigger] entries@[k]),
            spec_allowlist_ids_strictly_ascending(id_buf@, entries@),
            0usize <= x <= n,
            forall|p: int, q: int|
                #![trigger entries@[p], entries@[q]]
                0 <= p < x as int && p < q < n as int ==> !(spec_digest32_eq(
                    entries@[p].base_closure_blake3@,
                    entries@[q].base_closure_blake3@,
                ) && entries@[p].base_decl_count == entries@[q].base_decl_count),
        decreases n - x,
    ))]
    while x < n {
        let mut y: usize = x + 1usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == entries@.len(),
                1usize <= n <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
                forall|k: int| 0 <= k < n as int ==> spec_allowlist_entry_valid(id_buf@, #[trigger] entries@[k]),
                spec_allowlist_ids_strictly_ascending(id_buf@, entries@),
                0usize <= x < n,
                x + 1usize <= y <= n,
                forall|p: int, q: int|
                    #![trigger entries@[p], entries@[q]]
                    0 <= p < x as int && p < q < n as int ==> !(spec_digest32_eq(
                        entries@[p].base_closure_blake3@,
                        entries@[q].base_closure_blake3@,
                    ) && entries@[p].base_decl_count == entries@[q].base_decl_count),
                forall|q: int|
                    #![trigger entries@[q]]
                    (x as int) < q < y as int ==> !(spec_digest32_eq(
                        entries@[x as int].base_closure_blake3@,
                        entries@[q].base_closure_blake3@,
                    ) && entries@[x as int].base_decl_count == entries@[q].base_decl_count),
            decreases n - y,
        ))]
        while y < n {
            if entries[x].base_decl_count == entries[y].base_decl_count
                && digest32_eq(
                    &entries[x].base_closure_blake3,
                    &entries[y].base_closure_blake3,
                )
            {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(!spec_allowlist_closures_pairwise_unique(entries@));
                }
                return Err(BinaryDeltaTableCoreError::DuplicateBaseProfile);
            }
            y = y + 1usize;
        }
        x = x + 1usize;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_strictly_ascending_ids_pairwise_unique(id_buf@, entries@);
    }
    Ok(VerifiedBaseProfileAllowlistWitness {
        entry_count: n,
        strictly_ascending_ids: true,
        unique_closures: true,
        all_digests_nonzero: true,
        all_versions_ge_min: true,
    })
}

/// Admit a delta's `(base_closure_blake3, base_decl_count)` and producer version against an
/// allowlist slice, enforcing global floor `>= 4.35.0`, exact checkpoint match, and per-profile
/// minimum version floor `>= entry.min_version`. Returns the matched entry index.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(idx) =>
                    idx < entries@.len()
                    && spec_version_ge_min_lean(prod_major, prod_minor, prod_patch)
                    && spec_digest32_eq(entries@[idx as int].base_closure_blake3@, delta_closure@)
                    && entries@[idx as int].base_decl_count == delta_base_decl_count
                    && spec_version_ge(
                        prod_major,
                        prod_minor,
                        prod_patch,
                        entries@[idx as int].min_major,
                        entries@[idx as int].min_minor,
                        entries@[idx as int].min_patch,
                    ),
                Err(_) => true,
            }
    )
)]
pub fn admit_delta_profile_index(
    entries: &[BaseProfileAllowlistEntryDesc],
    delta_closure: &[u8; 32],
    delta_base_decl_count: u32,
    prod_major: u16,
    prod_minor: u16,
    prod_patch: u16,
) -> Result<usize, BinaryDeltaTableCoreError> {
    let _vw = verify_producer_lean_version(prod_major, prod_minor, prod_patch)?;
    let n = entries.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == entries@.len(),
            0usize <= i <= n,
            spec_version_ge_min_lean(prod_major, prod_minor, prod_patch),
        decreases n - i,
    ))]
    while i < n {
        let e = entries[i];
        if e.base_decl_count == delta_base_decl_count
            && digest32_eq(&e.base_closure_blake3, delta_closure)
        {
            if !producer_version_ge(
                prod_major,
                prod_minor,
                prod_patch,
                e.min_major,
                e.min_minor,
                e.min_patch,
            ) {
                return Err(BinaryDeltaTableCoreError::UnsupportedDowngradeVersion);
            }
            return Ok(i);
        }
        i = i + 1usize;
    }
    Err(BinaryDeltaTableCoreError::UnknownBaseProfile)
}
