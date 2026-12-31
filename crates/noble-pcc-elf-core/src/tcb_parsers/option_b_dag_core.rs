//! Verus-verified Pure `#![no_std]` Zero-Dependency Option B `ExportDag` NDJSON
//! Cursor, Record/Field Classifier, Metadata & Declaration Structural Admission,
//! BLAKE3 Level/Expr Digest Primitives, Byte-List Decoder Step Classification,
//! and Pinned Base-Closure & Permitted-Axiom Audit Core.
//!
//! Shifts Noble's `noble-verify-core::option_b_dag` TCB invariants left into
//! Verus SMT proofs (`--no-cheating`):
//! - Strict `#![no_std]` JSON cursor primitives (`scan_json_expect_byte`,
//!   `scan_json_bool`, `scan_json_null`, `scan_json_u64`, `scan_json_number_any`,
//!   `scan_json_container_open`, `scan_json_container_next`, `decode_json_escape_step`)
//!   with zero-allocation bounds proofs, UTF-16 surrogate-pair Unicode scalar proofs,
//!   and container nesting depth bounds (`<= MAX_NOSTD_JSON_DEPTH = 64`).
//! - Total deterministic classification of NDJSON top-level record keys, declaration
//!   field keys, binder field keys, reducibility hints, quot kinds, binder info tags,
//!   pinned `Lean.Syntax` nested-inductive names, and byte-list / `u8` decoder ops.
//! - Export DAG metadata version (`0.2.0` or `3.x.y`) & size bound admission
//!   ([`verify_export_dag_meta_record`] -> [`VerifiedExportDagMetaWitness`]).
//! - Export DAG declaration kind, safety, value-expression policy, level-param
//!   uniqueness/monomorphism, required-field, and duplicate-declaration admission
//!   ([`verify_export_dag_decl_admission`] -> [`VerifiedExportDagDeclWitness`]).
//! - Pinned base-closure audit, 3-axiom whitelist (`propext`, `Classical.choice`,
//!   `Quot.sound`) + exact 32-byte compiled-in Merkle digest pin verification,
//!   protected-namespace guard, inductive/ctor/rec cross-declaration validation,
//!   and complete value-binding closure policy
//!   ([`verify_base_closure_audit`] -> [`VerifiedBaseClosureAuditWitness`]).
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/
//! `external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
#[cfg(verus_keep_ghost)]
use crate::lean_kernel_ind_core::{
    PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST, PINNED_AXIOM_PROPEXT_DIGEST,
    PINNED_AXIOM_QUOT_SOUND_DIGEST,
};
use crate::lean_kernel_ind_core::{
    PinnedNestedDeclKind, PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST as AX_CHOICE_B3,
    PINNED_AXIOM_PROPEXT_DIGEST as AX_PROPEXT_B3, PINNED_AXIOM_QUOT_SOUND_DIGEST as AX_QUOT_B3,
};
use crate::option_b_ndjson_core::{
    check_unique_key_not_present, scan_json_string_literal_bounded,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::export_dag_parse_core::{
    spec_export_axiom_bit, spec_export_decl_kind_binding_ok, spec_is_canonical_nat_val,
    spec_level_params_unique,
};
use crate::tcb_parsers::export_dag_parse_core::{
    check_export_dag_decl_kind_and_binding, check_export_dag_level_param_count_and_unique,
    is_canonical_nat_val_bytes,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::strict_json_core::spec_is_json_ws;
use crate::tcb_parsers::strict_json_core::{
    parse_hex4_at, parse_strict_u64_decimal, scan_json_int_token, skip_json_ws,
};

/// Domain separator for Option B base declaration transitive Merkle digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &'static str = "noble-pcc-optb-base-decl/v1";

/// Domain separator for pinned Lean 4.35 nested-inductive detail digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_DETAIL_DOMAIN: &'static str = "noble-lean435-nested-detail/v1";

/// Domain separator for Option B universe-level Merkle hashing (`NUL`-terminated).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_LEVEL_DIGEST_DOMAIN: [u8; 24] = [0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8,
    0x6fu8, 0x70u8, 0x74u8, 0x62u8, 0x2du8, 0x6cu8, 0x65u8, 0x76u8, 0x65u8, 0x6cu8, 0x2fu8, 0x76u8, 0x31u8, 0x00u8];

/// Domain separator for Option B expression Merkle hashing (`NUL`-terminated).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_EXPR_DIGEST_DOMAIN: [u8; 23] = [0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8,
    0x6fu8, 0x70u8, 0x74u8, 0x62u8, 0x2du8, 0x65u8, 0x78u8, 0x70u8, 0x72u8, 0x2fu8, 0x76u8, 0x32u8, 0x00u8];

/// Domain separator for Option B declaration cycle sentinel digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_CYCLE_DIGEST_DOMAIN: &'static str = "noble-pcc-optb-cycle/v1";

/// The ONLY three axioms permitted in canonical Noble Lean 4.35 Option B exports.
pub const NOSTD_PERMITTED_AXIOMS: [&'static str; 3] = [
    "propext",
    "Classical.choice",
    "Quot.sound",
];

/// Compiled-in `(axiom_name, expected_hex_digest)` pins for the 3 permitted Lean 4.35 axioms.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NOSTD_PINNED_PERMITTED_AXIOM_PINS: [(&'static str, &'static str); 3] = [
    (
        "propext",
        "058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a",
    ),
    (
        "Classical.choice",
        "33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52",
    ),
    (
        "Quot.sound",
        "a61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651",
    ),
];

/// Hard upper bound on NDJSON JSON container nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NOSTD_JSON_DEPTH: usize = 64usize;

/// Hard upper bound on Option B expression/level recursion depth (`2_048`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NOSTD_EXPR_DEPTH: usize = 2048usize;

/// Hard upper bound on a single NDJSON line (`16 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NOSTD_NDJSON_LINE_BYTES: usize = 16usize * 1024usize * 1024usize;

/// Hard upper bound on a decoded byte-list artifact (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_NOSTD_DECODED_ARTIFACT_BYTES: usize = 1024usize * 1024usize;

/// Maximum `MData` wrapper hops stripped during expression inspection (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_OPTB_MDATA_STRIP_HOPS: usize = 64usize;

/// Maximum work-stack steps permitted during `ByteList` evaluation (`4_000_000`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_OPTB_BYTE_LIST_STEPS: usize = 4_000_000usize;

/// Maximum unwrap steps permitted while decoding a single `UInt8` element (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_OPTB_U8_DECODE_STEPS: usize = 16usize;

/// Exact bitmask covering all three permitted Lean 4.35 axioms (`0b111 = 7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PERMITTED_AXIOM_MASK_MAX: u8 = 0x07u8;

/// Canonical fail-closed Option B `#![no_std]` error code constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_PARSE_INVALID: &'static str = "E_NOSTD_OPTB_PARSE_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_INVALID_NAT_LIT: &'static str = "E_NOSTD_OPTB_INVALID_NAT_LIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_FORBIDDEN_AXIOM: &'static str = "E_NOSTD_OPTB_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_THEOREM_MISSING: &'static str = "E_NOSTD_OPTB_THEOREM_MISSING";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_STMT_MISMATCH: &'static str = "E_NOSTD_OPTB_STMT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_UNBOUND_CONST: &'static str = "E_NOSTD_OPTB_UNBOUND_CONST";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_BASE_DIGEST_MISMATCH: &'static str = "E_NOSTD_OPTB_BASE_DIGEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_DEF_VALUE_MISMATCH: &'static str = "E_NOSTD_OPTB_DEF_VALUE_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH: &'static str =
    "E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH";

/// Canonical Lean 4 universe level node representation for `ExportDag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u32),
}

/// Canonical Lean 4 declaration kind (`0..=7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportDeclKind {
    Axiom = 0,
    Def = 1,
    Thm = 2,
    Opaque = 3,
    Quot = 4,
    Ind = 5,
    Ctor = 6,
    Rec = 7,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ExportDeclKind {
    /// Canonical lowercase ASCII string name of this declaration kind.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            ExportDeclKind::Axiom => "axiom",
            ExportDeclKind::Def => "def",
            ExportDeclKind::Thm => "thm",
            ExportDeclKind::Opaque => "opaque",
            ExportDeclKind::Quot => "quot",
            ExportDeclKind::Ind => "ind",
            ExportDeclKind::Ctor => "ctor",
            ExportDeclKind::Rec => "rec",
        }
    }

    /// Exact canonical numeric tag (`0..=7`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_export_decl_kind_tag(self) && res <= 7u8))]
    pub const fn tag(self) -> u8 {
        match self {
            ExportDeclKind::Axiom => 0u8,
            ExportDeclKind::Def => 1u8,
            ExportDeclKind::Thm => 2u8,
            ExportDeclKind::Opaque => 3u8,
            ExportDeclKind::Quot => 4u8,
            ExportDeclKind::Ind => 5u8,
            ExportDeclKind::Ctor => 6u8,
            ExportDeclKind::Rec => 7u8,
        }
    }

    /// Whether this declaration kind MUST carry a value expression (`Def | Thm | Opaque`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_export_decl_kind_requires_value(self)))]
    pub const fn requires_value_expr(self) -> bool {
        match self {
            ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque => true,
            ExportDeclKind::Axiom
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec => false,
        }
    }
}

/// Canonical Lean 4 definition reducibility hint.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReducibilityHint {
    /// Canonical `(optb_str_tag, nld1_u8_tag)` pair for Merkle hashing.
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= 2u8))]
    pub const fn hash_tags(self) -> (&'static str, u8) {
        match self {
            ReducibilityHint::Opaque => ("opaque", 0u8),
            ReducibilityHint::Abbrev => ("abbrev", 1u8),
            ReducibilityHint::Regular(_) => ("regular", 2u8),
        }
    }
}

/// Canonical Lean 4 quotient declaration kind (`0..=3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl QuotKind {
    /// Expected fully-qualified Lean 4 declaration name for this quotient kind.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn expected_name(self) -> &'static str {
        match self {
            QuotKind::Type => "Quot",
            QuotKind::Ctor => "Quot.mk",
            QuotKind::Lift => "Quot.lift",
            QuotKind::Ind => "Quot.ind",
        }
    }

    /// Canonical lowercase JSON tag string (`"type" | "ctor" | "lift" | "ind"`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tag_str(self) -> &'static str {
        match self {
            QuotKind::Type => "type",
            QuotKind::Ctor => "ctor",
            QuotKind::Lift => "lift",
            QuotKind::Ind => "ind",
        }
    }

    /// Exact canonical numeric tag (`0..=3`).
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_quot_kind_tag(self) && res <= 3u8))]
    pub const fn tag(self) -> u8 {
        match self {
            QuotKind::Type => 0u8,
            QuotKind::Ctor => 1u8,
            QuotKind::Lift => 2u8,
            QuotKind::Ind => 3u8,
        }
    }

    /// Parse a canonical `QuotKind` from a UTF-8 tag string.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_opt(raw: &str) -> Option<Self> {
        parse_quot_kind_bytes(raw.as_bytes())
    }
}

/// Expected Lean 4 byte-list encoding layout for value-bound machine-code/artifact defs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListLayout {
    FlatU8,
    ChunkedListU8,
    Blake3ByteArrayRef,
}

/// Closed fail-closed error enum for Option B `ExportDag` Verus core checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionBDagCoreError {
    ParseInvalid,
    DepthExceeded,
    DuplicateKey,
    TrailingTokens,
    InvalidEscape,
    InvalidSurrogate,
    InvalidFormatVersion,
    InvalidRecordTag,
    InvalidDeclKind,
    InvalidBinderInfo,
    InvalidReducibilityHint,
    InvalidQuotKind,
    DuplicateId,
    OutOfOrderRef,
    UnsafeDecl,
    MissingRequiredField,
    DuplicateDecl,
    InvalidInductiveBlock,
    InvalidNatLit,
    ForbiddenAxiom,
    ForgedAxiomDigest,
    BaseDigestMismatch,
    ProtectedNamespaceUnauthorized,
    TheoremMissing,
    StatementMismatch,
    DefValueMismatch,
    ArtifactHashMismatch,
    UnboundConst,
    StepLimitExceeded,
    LineTooLong,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBDagCoreError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            OptionBDagCoreError::InvalidNatLit => E_NOSTD_OPTB_INVALID_NAT_LIT,
            OptionBDagCoreError::ForbiddenAxiom => E_NOSTD_OPTB_FORBIDDEN_AXIOM,
            OptionBDagCoreError::TheoremMissing => E_NOSTD_OPTB_THEOREM_MISSING,
            OptionBDagCoreError::StatementMismatch => E_NOSTD_OPTB_STMT_MISMATCH,
            OptionBDagCoreError::UnboundConst => E_NOSTD_OPTB_UNBOUND_CONST,
            OptionBDagCoreError::ForgedAxiomDigest
            | OptionBDagCoreError::BaseDigestMismatch
            | OptionBDagCoreError::ProtectedNamespaceUnauthorized => {
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH
            }
            OptionBDagCoreError::DefValueMismatch => E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
            OptionBDagCoreError::ArtifactHashMismatch | OptionBDagCoreError::StepLimitExceeded => {
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH
            }
            OptionBDagCoreError::ParseInvalid
            | OptionBDagCoreError::LineTooLong
            | OptionBDagCoreError::DepthExceeded
            | OptionBDagCoreError::DuplicateKey
            | OptionBDagCoreError::TrailingTokens
            | OptionBDagCoreError::InvalidEscape
            | OptionBDagCoreError::InvalidSurrogate
            | OptionBDagCoreError::InvalidFormatVersion
            | OptionBDagCoreError::InvalidRecordTag
            | OptionBDagCoreError::InvalidDeclKind
            | OptionBDagCoreError::InvalidBinderInfo
            | OptionBDagCoreError::InvalidReducibilityHint
            | OptionBDagCoreError::InvalidQuotKind
            | OptionBDagCoreError::DuplicateId
            | OptionBDagCoreError::OutOfOrderRef
            | OptionBDagCoreError::UnsafeDecl
            | OptionBDagCoreError::MissingRequiredField
            | OptionBDagCoreError::DuplicateDecl
            | OptionBDagCoreError::InvalidInductiveBlock => E_NOSTD_OPTB_PARSE_INVALID,
        }
    }
}

/// Closed classification of every legal top-level NDJSON record key in Lean 4 `lean4export`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NdjsonTopKey {
    Meta,
    IdName,
    IdLevel,
    IdExpr,
    NameStr,
    NameNum,
    LevelSucc,
    LevelMax,
    LevelIMax,
    LevelParam,
    ExprBVar,
    ExprSort,
    ExprConst,
    ExprApp,
    ExprLam,
    ExprForallE,
    ExprLetE,
    ExprProj,
    ExprMData,
    ExprNatVal,
    ExprStrVal,
    Decl(ExportDeclKind),
    Inductive,
}

/// Closed classification of declaration object field keys in `lean4export`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclFieldKey {
    IdSlot(usize),
    NumSlot(usize),
    BoolSlot(usize),
    VecSlot(usize),
    Safety,
    Hints,
    Kind,
    Rules,
    Unknown,
}

/// Closed classification of `lam`/`forallE`/`letE` object field keys.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderFieldKey {
    IdSlot(usize),
    BinderInfo,
    Nondep,
    Unknown,
}

/// Closed classification of NDJSON record completion slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NdjsonRecordSlot {
    Head,
    Name,
    Level,
    Expr,
}

/// Closed classification of `ByteList` evaluation head operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListStepOp {
    Nil,
    Cons,
    Flatten,
    Append,
    HAppend,
    UnfoldMono,
    Reject,
}

/// Closed classification of `UInt8` element decoding head operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum U8DecodeStepOp {
    OfNat,
    Unwrap1,
    BitVecOfNat,
    NatZero,
    UnfoldMono,
    Reject,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_export_dag_meta_record`].
///
/// Proves that an Option B NDJSON export has a non-empty bounded raw payload
/// (`1 <= raw_export_bytes <= max_export_bytes`) and a canonical `major.minor.patch`
/// `meta.format.version` admitted by Noble (`0.2.0` or `3.x.y`).
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness;
/// let _forged = VerifiedExportDagMetaWitness {
///     version_major: 3,
///     version_minor: 1,
///     version_patch: 0,
///     raw_export_bytes: 64,
///     max_export_bytes: 1024,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::VerifiedExportDagMetaWitness;
/// fn steal_major(w: &VerifiedExportDagMetaWitness) -> u16 {
///     let VerifiedExportDagMetaWitness { version_major, .. } = *w;
///     version_major
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedExportDagMetaWitness {
    version_major: u16,
    version_minor: u16,
    version_patch: u16,
    raw_export_bytes: usize,
    max_export_bytes: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedExportDagMetaWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_meta_witness_major(*self)))]
    pub const fn version_major(&self) -> u16 {
        self.version_major
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_meta_witness_minor(*self)))]
    pub const fn version_minor(&self) -> u16 {
        self.version_minor
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_meta_witness_patch(*self)))]
    pub const fn version_patch(&self) -> u16 {
        self.version_patch
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_meta_witness_raw_bytes(*self)))]
    pub const fn raw_export_bytes(&self) -> usize {
        self.raw_export_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_meta_witness_max_bytes(*self)))]
    pub const fn max_export_bytes(&self) -> usize {
        self.max_export_bytes
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_export_dag_decl_admission`].
///
/// Proves that an `ExportDag` declaration is safe (`!is_unsafe`), carries the exact
/// value-expression presence required by its `ExportDeclKind`, has bounded pairwise-unique
/// universe level parameters (and `0` if monomorphism is required), supplies all required
/// kind-specific fields, and does not collide with an existing declaration.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::{
///     ExportDeclKind, VerifiedExportDagDeclWitness,
/// };
/// let _forged = VerifiedExportDagDeclWitness {
///     decl_kind: ExportDeclKind::Thm,
///     level_param_count: 0,
///     has_value_expr: true,
///     is_monomorphic: true,
///     safe_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::VerifiedExportDagDeclWitness;
/// fn steal_safe(w: &VerifiedExportDagDeclWitness) -> bool {
///     let VerifiedExportDagDeclWitness { safe_verified, .. } = *w;
///     safe_verified
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedExportDagDeclWitness {
    decl_kind: ExportDeclKind,
    level_param_count: usize,
    has_value_expr: bool,
    is_monomorphic: bool,
    safe_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedExportDagDeclWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_decl_witness_kind(*self)))]
    pub const fn decl_kind(&self) -> ExportDeclKind {
        self.decl_kind
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_decl_witness_lp_count(*self)))]
    pub const fn level_param_count(&self) -> usize {
        self.level_param_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_decl_witness_has_val(*self)))]
    pub const fn has_value_expr(&self) -> bool {
        self.has_value_expr
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_decl_witness_mono(*self)))]
    pub const fn is_monomorphic(&self) -> bool {
        self.is_monomorphic
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_decl_witness_safe(*self)))]
    pub const fn safe_verified(&self) -> bool {
        self.safe_verified
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_base_closure_audit`].
///
/// Proves complete Option B base-closure and value-binding audit soundness:
/// - Permitted axiom mask is a subset of `{propext, Classical.choice, Quot.sound}` (`<= 0b111`),
/// - Every observed axiom passed name + compiled-in 32-byte Merkle digest pinning,
/// - Every pinned base declaration matched its exact 32-byte transitive Merkle digest,
/// - Zero unauthorized declarations appeared inside protected namespaces,
/// - Every `Quot`/`Ind`/`Ctor`/`Rec` cross-declaration invariant passed,
/// - Target theorem is present, monomorphic, and matches the consumer statement AST,
/// - Every expected definition matched its AST or decoded byte-list BLAKE3 digest,
/// - Value-binding closure is complete (zero unbound constants),
/// - Both export and target theorem-type BLAKE3 digests are non-zero.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness;
/// let _forged = VerifiedBaseClosureAuditWitness {
///     axiom_mask: 0,
///     decl_count: 1,
///     top_level_decl_count: 1,
///     verified_base_decls: 0,
///     value_bound_defs: 0,
///     closure_complete: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::option_b_dag_core::VerifiedBaseClosureAuditWitness;
/// fn steal_mask(w: &VerifiedBaseClosureAuditWitness) -> u8 {
///     let VerifiedBaseClosureAuditWitness { axiom_mask, .. } = *w;
///     axiom_mask
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBaseClosureAuditWitness {
    axiom_mask: u8,
    decl_count: usize,
    top_level_decl_count: usize,
    verified_base_decls: usize,
    value_bound_defs: usize,
    closure_complete: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBaseClosureAuditWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_axiom_mask(*self)))]
    pub const fn axiom_mask(&self) -> u8 {
        self.axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_decl_count(*self)))]
    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_top_decls(*self)))]
    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_base_decls(*self)))]
    pub const fn verified_base_decls(&self) -> usize {
        self.verified_base_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_val_defs(*self)))]
    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_audit_witness_closure(*self)))]
    pub const fn closure_complete(&self) -> bool {
        self.closure_complete
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_meta_witness_major(w: VerifiedExportDagMetaWitness) -> u16 {
    w.version_major
}

pub closed spec fn spec_meta_witness_minor(w: VerifiedExportDagMetaWitness) -> u16 {
    w.version_minor
}

pub closed spec fn spec_meta_witness_patch(w: VerifiedExportDagMetaWitness) -> u16 {
    w.version_patch
}

pub closed spec fn spec_meta_witness_raw_bytes(w: VerifiedExportDagMetaWitness) -> usize {
    w.raw_export_bytes
}

pub closed spec fn spec_meta_witness_max_bytes(w: VerifiedExportDagMetaWitness) -> usize {
    w.max_export_bytes
}

pub closed spec fn spec_decl_witness_kind(w: VerifiedExportDagDeclWitness) -> ExportDeclKind {
    w.decl_kind
}

pub closed spec fn spec_decl_witness_lp_count(w: VerifiedExportDagDeclWitness) -> usize {
    w.level_param_count
}

pub closed spec fn spec_decl_witness_has_val(w: VerifiedExportDagDeclWitness) -> bool {
    w.has_value_expr
}

pub closed spec fn spec_decl_witness_mono(w: VerifiedExportDagDeclWitness) -> bool {
    w.is_monomorphic
}

pub closed spec fn spec_decl_witness_safe(w: VerifiedExportDagDeclWitness) -> bool {
    w.safe_verified
}

pub closed spec fn spec_audit_witness_axiom_mask(w: VerifiedBaseClosureAuditWitness) -> u8 {
    w.axiom_mask
}

pub closed spec fn spec_audit_witness_decl_count(w: VerifiedBaseClosureAuditWitness) -> usize {
    w.decl_count
}

pub closed spec fn spec_audit_witness_top_decls(w: VerifiedBaseClosureAuditWitness) -> usize {
    w.top_level_decl_count
}

pub closed spec fn spec_audit_witness_base_decls(w: VerifiedBaseClosureAuditWitness) -> usize {
    w.verified_base_decls
}

pub closed spec fn spec_audit_witness_val_defs(w: VerifiedBaseClosureAuditWitness) -> usize {
    w.value_bound_defs
}

pub closed spec fn spec_audit_witness_closure(w: VerifiedBaseClosureAuditWitness) -> bool {
    w.closure_complete
}

/// Pure spec tag for `ExportDeclKind` (`0..=7`).
pub open spec fn spec_export_decl_kind_tag(k: ExportDeclKind) -> u8 {
    match k {
        ExportDeclKind::Axiom => 0u8,
        ExportDeclKind::Def => 1u8,
        ExportDeclKind::Thm => 2u8,
        ExportDeclKind::Opaque => 3u8,
        ExportDeclKind::Quot => 4u8,
        ExportDeclKind::Ind => 5u8,
        ExportDeclKind::Ctor => 6u8,
        ExportDeclKind::Rec => 7u8,
    }
}

/// Pure spec predicate for whether `ExportDeclKind` requires a value expression.
pub open spec fn spec_export_decl_kind_requires_value(k: ExportDeclKind) -> bool {
    match k {
        ExportDeclKind::Def | ExportDeclKind::Thm | ExportDeclKind::Opaque => true,
        _ => false,
    }
}

/// Pure spec tag for `QuotKind` (`0..=3`).
pub open spec fn spec_quot_kind_tag(k: QuotKind) -> u8 {
    match k {
        QuotKind::Type => 0u8,
        QuotKind::Ctor => 1u8,
        QuotKind::Lift => 2u8,
        QuotKind::Ind => 3u8,
    }
}

/// Pure spec predicate for supported Option B `meta.format.version` (`0.2.0` or `3.x.y`).
pub open spec fn spec_meta_format_version_supported(major: u16, minor: u16, patch: u16) -> bool {
    (major == 0u16 && minor == 2u16 && patch == 0u16) || major == 3u16
}

/// Pure spec predicate for a valid Unicode scalar value (`<= 0x10FFFF` and non-surrogate).
pub open spec fn spec_is_unicode_scalar(cp: u32) -> bool {
    cp <= 0x10_ffffu32 && !(0xd800u32 <= cp && cp <= 0xdfffu32)
}

/// Pure spec predicate for non-zero 32-byte BLAKE3 digest.
pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == 32 && exists|i: int| 0 <= i < 32 && #[trigger] d[i] != 0u8
}

/// Pure spec pinned digest lookup for the 3 canonical Lean 4.35 axioms.
pub open spec fn spec_pinned_axiom_digest_matches(name: Seq<u8>, actual: Seq<u8>) -> bool {
    let bit = spec_export_axiom_bit(name);
    if bit == 1u8 {
        spec_digest_eq(actual, PINNED_AXIOM_PROPEXT_DIGEST@)
    } else if bit == 2u8 {
        spec_digest_eq(actual, PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST@)
    } else if bit == 4u8 {
        spec_digest_eq(actual, PINNED_AXIOM_QUOT_SOUND_DIGEST@)
    } else {
        false
    }
}

/// Pure spec predicate for complete Option B `ExportDag` declaration admission.
pub open spec fn spec_export_dag_decl_admitted(
    kind: ExportDeclKind,
    is_unsafe: bool,
    safety_is_safe: bool,
    has_name: bool,
    has_type_expr: bool,
    has_value_expr: bool,
    has_quot_kind: bool,
    has_induct: bool,
    already_declared: bool,
    level_params: Seq<u32>,
    require_monomorphic: bool,
) -> bool {
    has_name
        && has_type_expr
        && !already_declared
        && (kind != ExportDeclKind::Quot || has_quot_kind)
        && (kind != ExportDeclKind::Ctor || has_induct)
        && level_params.len() <= MAX_NOSTD_EXPR_DEPTH
        && spec_level_params_unique(level_params)
        && spec_export_decl_kind_binding_ok(
            spec_export_decl_kind_tag(kind),
            is_unsafe,
            safety_is_safe,
            has_value_expr,
            level_params.len() as usize,
            require_monomorphic,
        )
}

/// Pure spec predicate for complete Option B base-closure and value-binding audit soundness.
pub open spec fn spec_base_closure_audit_sound(
    axiom_mask: u8,
    observed_axioms_all_pinned: bool,
    all_pinned_base_decls_matched: bool,
    protected_ns_clean: bool,
    all_decl_cross_checks_ok: bool,
    theorem_stmt_matched: bool,
    all_expected_defs_matched: bool,
    closure_complete: bool,
    export_blake3: Seq<u8>,
    theorem_type_blake3: Seq<u8>,
    decl_count: usize,
) -> bool {
    axiom_mask <= OPTB_PERMITTED_AXIOM_MASK_MAX
        && observed_axioms_all_pinned
        && all_pinned_base_decls_matched
        && protected_ns_clean
        && all_decl_cross_checks_ok
        && theorem_stmt_matched
        && all_expected_defs_matched
        && closure_complete
        && spec_digest32_nonzero(export_blake3)
        && spec_digest32_nonzero(theorem_type_blake3)
        && decl_count > 0usize
}

/// Proves that any unsupported meta format version (e.g. `0.1.0`, `1.0.0`, `2.0.0`, `4.0.0`)
/// is unconditionally rejected.
pub proof fn lemma_unsupported_meta_version_rejected(major: u16, minor: u16, patch: u16)
    requires
        major != 3u16 && !(major == 0u16 && minor == 2u16 && patch == 0u16),
    ensures
        !spec_meta_format_version_supported(major, minor, patch),
{
}

/// Proves that any duplicate declaration or unsafe declaration is unconditionally rejected
/// by `spec_export_dag_decl_admitted`.
pub proof fn lemma_unsafe_or_duplicate_decl_rejected(
    kind: ExportDeclKind,
    is_unsafe: bool,
    safety_is_safe: bool,
    has_name: bool,
    has_type_expr: bool,
    has_value_expr: bool,
    has_quot_kind: bool,
    has_induct: bool,
    already_declared: bool,
    level_params: Seq<u32>,
    require_monomorphic: bool,
)
    requires
        is_unsafe || already_declared,
    ensures
        !spec_export_dag_decl_admitted(
            kind,
            is_unsafe,
            safety_is_safe,
            has_name,
            has_type_expr,
            has_value_expr,
            has_quot_kind,
            has_induct,
            already_declared,
            level_params,
            require_monomorphic,
        ),
{
}

/// Proves that any forbidden axiom bit (`axiom_mask > 0b111`), unpinned axiom, unbound
/// constant, or zero digest unconditionally fails `spec_base_closure_audit_sound`.
pub proof fn lemma_audit_rejects_forbidden_axiom_or_unbound_const(
    axiom_mask: u8,
    observed_axioms_all_pinned: bool,
    all_pinned_base_decls_matched: bool,
    protected_ns_clean: bool,
    all_decl_cross_checks_ok: bool,
    theorem_stmt_matched: bool,
    all_expected_defs_matched: bool,
    closure_complete: bool,
    export_blake3: Seq<u8>,
    theorem_type_blake3: Seq<u8>,
    decl_count: usize,
)
    requires
        axiom_mask > OPTB_PERMITTED_AXIOM_MASK_MAX
            || !observed_axioms_all_pinned
            || !all_pinned_base_decls_matched
            || !protected_ns_clean
            || !all_decl_cross_checks_ok
            || !theorem_stmt_matched
            || !all_expected_defs_matched
            || !closure_complete
            || !spec_digest32_nonzero(export_blake3)
            || !spec_digest32_nonzero(theorem_type_blake3)
            || decl_count == 0usize,
    ensures
        !spec_base_closure_audit_sound(
            axiom_mask,
            observed_axioms_all_pinned,
            all_pinned_base_decls_matched,
            protected_ns_clean,
            all_decl_cross_checks_ok,
            theorem_stmt_matched,
            all_expected_defs_matched,
            closure_complete,
            export_blake3,
            theorem_type_blake3,
            decl_count,
        ),
{
}

/// Proves UTF-16 surrogate-pair recombination always yields a valid Unicode scalar value
/// in `0x10000..=0x10FFFF` without `u32` overflow.
pub proof fn lemma_surrogate_pair_is_unicode_scalar(hi: u16, lo: u16)
    requires
        0xd800u16 <= hi && hi <= 0xdbffu16,
        0xdc00u16 <= lo && lo <= 0xdfffu16,
    ensures
        ((((hi - 0xd800u16) as u32) << 10u32) | ((lo - 0xdc00u16) as u32)) <= 0xfffffu32,
        spec_is_unicode_scalar(
            (0x10000u32 + ((((hi - 0xd800u16) as u32) << 10u32) | ((lo - 0xdc00u16) as u32))) as u32,
        ),
{
    let h = (hi - 0xd800u16) as u32;
    let l = (lo - 0xdc00u16) as u32;
    assert(h <= 0x3ffu32);
    assert(l <= 0x3ffu32);
    assert(((h << 10u32) | l) <= 0xfffffu32) by (bit_vector)
        requires
            h <= 0x3ffu32,
            l <= 0x3ffu32;
}

} // verus!

/// Exact constant-byte slice equality helper verified in `#![no_std]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@),
))]
pub fn optb_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            n == b@.len(),
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Return `true` iff a 32-byte digest contains at least one non-zero byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_digest32_nonzero(d@),
))]
pub fn optb_digest32_nonzero(d: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
            forall|k: int| 0 <= k < i as int ==> #[trigger] d@[k] == 0u8,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if d[i] != 0u8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

// ============================================================================
// Section 1: Strict `#![no_std]` JSON Cursor Primitives
// ============================================================================

/// Skip RFC 8259 whitespace and expect byte `exp`, returning the next cursor position.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(next) => {
                pos < next
                    && next <= bytes@.len()
                    && bytes@[(next - 1usize) as int] == exp
            },
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_expect_byte(
    bytes: &[u8],
    pos: usize,
    exp: u8,
) -> Result<usize, OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    if p >= bytes.len() || bytes[p] != exp {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(p + 1usize)
}

/// Skip whitespace and parse an exact RFC 8259 JSON boolean (`true` or `false`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_v, next)) => pos < next && next <= bytes@.len(),
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_bool(bytes: &[u8], pos: usize) -> Result<(bool, usize), OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    let rem = bytes.len() - p;
    if rem >= 4usize
        && bytes[p] == 0x74u8
        && bytes[p + 1usize] == 0x72u8
        && bytes[p + 2usize] == 0x75u8
        && bytes[p + 3usize] == 0x65u8
    {
        return Ok((true, p + 4usize));
    }
    if rem >= 5usize
        && bytes[p] == 0x66u8
        && bytes[p + 1usize] == 0x61u8
        && bytes[p + 2usize] == 0x6cu8
        && bytes[p + 3usize] == 0x73u8
        && bytes[p + 4usize] == 0x65u8
    {
        return Ok((false, p + 5usize));
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Skip whitespace and parse an exact RFC 8259 JSON `null` literal.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(next) => pos + 4usize <= next && next <= bytes@.len(),
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_null(bytes: &[u8], pos: usize) -> Result<usize, OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    if bytes.len() - p >= 4usize
        && bytes[p] == 0x6eu8
        && bytes[p + 1usize] == 0x75u8
        && bytes[p + 2usize] == 0x6cu8
        && bytes[p + 3usize] == 0x6cu8
    {
        return Ok(p + 4usize);
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Skip whitespace and parse a strict canonical unsigned 64-bit JSON integer (rejects
/// negative numbers, leading zeros, fractional/exponent parts, and `> u64::MAX`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_val, next)) => pos < next && next <= bytes@.len(),
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_u64(bytes: &[u8], pos: usize) -> Result<(u64, usize), OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    let (end, is_neg) = match scan_json_int_token(bytes, p) {
        Ok(r) => r,
        Err(_) => return Err(OptionBDagCoreError::ParseInvalid),
    };
    if is_neg {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if end < bytes.len()
        && (bytes[end] == 0x2eu8 || bytes[end] == 0x65u8 || bytes[end] == 0x45u8)
    {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let val = match parse_strict_u64_decimal(&bytes[p..end]) {
        Ok(v) => v,
        Err(_) => return Err(OptionBDagCoreError::ParseInvalid),
    };
    Ok((val, end))
}

/// Skip whitespace and scan any legal RFC 8259 JSON number (integer, fraction, exponent)
/// for `skip_value`, rejecting leading zeros and malformed exponents.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(next) => pos < next && next <= bytes@.len(),
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_number_any(bytes: &[u8], pos: usize) -> Result<usize, OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    let len = bytes.len();
    if p >= len {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut i = p;
    if bytes[i] == 0x2du8 {
        i = i + 1usize;
    }
    let dstart = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            p <= dstart <= i <= len,
        decreases len - i,
    ))]
    while i < len && bytes[i] >= 0x30u8 && bytes[i] <= 0x39u8 {
        i = i + 1usize;
    }
    if i == dstart {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if i - dstart > 1usize && bytes[dstart] == 0x30u8 {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if i < len && bytes[i] == 0x2eu8 {
        i = i + 1usize;
        let fstart = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == bytes@.len(),
                p < fstart <= i <= len,
            decreases len - i,
        ))]
        while i < len && bytes[i] >= 0x30u8 && bytes[i] <= 0x39u8 {
            i = i + 1usize;
        }
        if i == fstart {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    if i < len && (bytes[i] == 0x65u8 || bytes[i] == 0x45u8) {
        i = i + 1usize;
        if i < len && (bytes[i] == 0x2bu8 || bytes[i] == 0x2du8) {
            i = i + 1usize;
        }
        let estart = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == bytes@.len(),
                p < estart <= i <= len,
            decreases len - i,
        ))]
        while i < len && bytes[i] >= 0x30u8 && bytes[i] <= 0x39u8 {
            i = i + 1usize;
        }
        if i == estart {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    Ok(i)
}

/// Open a JSON object or array container with depth enforcement (`depth <= MAX_NOSTD_JSON_DEPTH`).
/// Returns `Ok((true, after_close))` if empty (`{}`/`[]`), or `Ok((false, first_elem_pos))` otherwise.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_empty, next)) => depth <= MAX_NOSTD_JSON_DEPTH && pos < next && next <= bytes@.len(),
            Err(OptionBDagCoreError::DepthExceeded) => depth > MAX_NOSTD_JSON_DEPTH,
            Err(OptionBDagCoreError::ParseInvalid) => depth <= MAX_NOSTD_JSON_DEPTH,
            Err(_) => false,
        }
))]
pub fn scan_json_container_open(
    bytes: &[u8],
    pos: usize,
    open_byte: u8,
    close_byte: u8,
    depth: usize,
) -> Result<(bool, usize), OptionBDagCoreError> {
    if depth > MAX_NOSTD_JSON_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let after_open = scan_json_expect_byte(bytes, pos, open_byte)?;
    let p = skip_json_ws(bytes, after_open);
    if p < bytes.len() && bytes[p] == close_byte {
        return Ok((true, p + 1usize));
    }
    Ok((false, p))
}

/// Advance after a JSON container element: returns `Ok((true, next_elem_pos))` on `','`,
/// `Ok((false, after_close))` on `close_byte`, or `Err(ParseInvalid)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_has_more, next)) => pos < next && next <= bytes@.len(),
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn scan_json_container_next(
    bytes: &[u8],
    pos: usize,
    close_byte: u8,
) -> Result<(bool, usize), OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    if p >= bytes.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let b = bytes[p];
    if b == 0x2cu8 {
        let next = skip_json_ws(bytes, p + 1usize);
        return Ok((true, next));
    }
    if b == close_byte {
        return Ok((false, p + 1usize));
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Decode one RFC 8259 JSON escape sequence starting at `bytes[pos] == b'\\'`,
/// proving the decoded codepoint is a valid Unicode scalar value (`spec_is_unicode_scalar`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < bytes@.len(),
        bytes@[pos as int] == 0x5cu8,
    ensures
        match res {
            Ok((cp, next)) => {
                spec_is_unicode_scalar(cp)
                    && pos + 2usize <= next
                    && next <= bytes@.len()
            },
            Err(_) => true,
        }
))]
pub fn decode_json_escape_step(
    bytes: &[u8],
    pos: usize,
) -> Result<(u32, usize), OptionBDagCoreError> {
    let len = bytes.len();
    if len - pos < 2usize {
        return Err(OptionBDagCoreError::InvalidEscape);
    }
    let esc = bytes[pos + 1usize];
    let simple: u32 = if esc == 0x22u8 {
        0x22u32
    } else if esc == 0x5cu8 {
        0x5cu32
    } else if esc == 0x2fu8 {
        0x2fu32
    } else if esc == 0x62u8 {
        0x08u32
    } else if esc == 0x66u8 {
        0x0cu32
    } else if esc == 0x6eu8 {
        0x0au32
    } else if esc == 0x72u8 {
        0x0du32
    } else if esc == 0x74u8 {
        0x09u32
    } else {
        0u32
    };
    if simple != 0u32 {
        return Ok((simple, pos + 2usize));
    }
    if esc != 0x75u8 {
        return Err(OptionBDagCoreError::InvalidEscape);
    }
    let u = match parse_hex4_at(bytes, pos + 2usize) {
        Ok(v) => v,
        Err(_) => return Err(OptionBDagCoreError::InvalidEscape),
    };
    let after_u = pos + 6usize;
    if u >= 0xd800u16 && u <= 0xdbffu16 {
        if len - after_u < 6usize {
            return Err(OptionBDagCoreError::InvalidSurrogate);
        }
        if bytes[after_u] != 0x5cu8 || bytes[after_u + 1usize] != 0x75u8 {
            return Err(OptionBDagCoreError::InvalidSurrogate);
        }
        let lo = match parse_hex4_at(bytes, after_u + 2usize) {
            Ok(v) => v,
            Err(_) => return Err(OptionBDagCoreError::InvalidEscape),
        };
        if lo < 0xdc00u16 || lo > 0xdfffu16 {
            return Err(OptionBDagCoreError::InvalidSurrogate);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_surrogate_pair_is_unicode_scalar(u, lo);
        }
        let hi_part: u32 = ((u - 0xd800u16) as u32) << 10u32;
        let lo_part: u32 = (lo - 0xdc00u16) as u32;
        let cp: u32 = 0x10000u32 + (hi_part | lo_part);
        return Ok((cp, after_u + 6usize));
    }
    if u >= 0xdc00u16 && u <= 0xdfffu16 {
        return Err(OptionBDagCoreError::InvalidSurrogate);
    }
    Ok((u as u32, after_u))
}

// ============================================================================
// Section 2: NDJSON Record, Field, Hint, Binder, Quot, & Meta Classification
// ============================================================================

/// Parse a canonical `BinderInfo` tag (`0=default`, `1=implicit`, `2=strictImplicit`, `3=instImplicit`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(tag) => tag <= 3u8,
            Err(OptionBDagCoreError::InvalidBinderInfo) => true,
            Err(_) => false,
        }
))]
pub fn parse_binder_info_tag(bytes: &[u8]) -> Result<u8, OptionBDagCoreError> {
    if optb_bytes_eq(bytes, &[0x64u8, 0x65u8, 0x66u8, 0x61u8, 0x75u8, 0x6cu8, 0x74u8]) {
        Ok(0u8)
    } else if optb_bytes_eq(bytes, &[0x69u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x69u8, 0x74u8]) {
        Ok(1u8)
    } else if optb_bytes_eq(bytes, &[0x73u8, 0x74u8, 0x72u8, 0x69u8, 0x63u8, 0x74u8, 0x49u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x69u8, 0x74u8]) {
        Ok(2u8)
    } else if optb_bytes_eq(bytes, &[0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x49u8, 0x6du8, 0x70u8, 0x6cu8, 0x69u8, 0x63u8, 0x69u8, 0x74u8]) {
        Ok(3u8)
    } else {
        Err(OptionBDagCoreError::InvalidBinderInfo)
    }
}

/// Parse a canonical `QuotKind` from ASCII tag bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_quot_kind_bytes(bytes: &[u8]) -> Option<QuotKind> {
    if optb_bytes_eq(bytes, &[0x74u8, 0x79u8, 0x70u8, 0x65u8]) {
        Some(QuotKind::Type)
    } else if optb_bytes_eq(bytes, &[0x63u8, 0x74u8, 0x6fu8, 0x72u8]) {
        Some(QuotKind::Ctor)
    } else if optb_bytes_eq(bytes, &[0x6cu8, 0x69u8, 0x66u8, 0x74u8]) {
        Some(QuotKind::Lift)
    } else if optb_bytes_eq(bytes, &[0x69u8, 0x6eu8, 0x64u8]) {
        Some(QuotKind::Ind)
    } else {
        None
    }
}

/// Parse string-form `ReducibilityHint` (`"abbrev"` or `"opaque"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_reducibility_hint_str(bytes: &[u8]) -> Result<ReducibilityHint, OptionBDagCoreError> {
    if optb_bytes_eq(bytes, &[0x61u8, 0x62u8, 0x62u8, 0x72u8, 0x65u8, 0x76u8]) {
        Ok(ReducibilityHint::Abbrev)
    } else if optb_bytes_eq(bytes, &[0x6fu8, 0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8]) {
        Ok(ReducibilityHint::Opaque)
    } else {
        Err(OptionBDagCoreError::InvalidReducibilityHint)
    }
}

/// Classify a top-level NDJSON record key (`meta`, `in`/`il`/`ie`, name/level/expr/decl tags).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_ndjson_top_key(key: &[u8]) -> Result<NdjsonTopKey, OptionBDagCoreError> {
    if optb_bytes_eq(key, &[0x6du8, 0x65u8, 0x74u8, 0x61u8]) {
        Ok(NdjsonTopKey::Meta)
    } else if optb_bytes_eq(key, &[0x69u8, 0x6eu8]) {
        Ok(NdjsonTopKey::IdName)
    } else if optb_bytes_eq(key, &[0x69u8, 0x6cu8]) {
        Ok(NdjsonTopKey::IdLevel)
    } else if optb_bytes_eq(key, &[0x69u8, 0x65u8]) {
        Ok(NdjsonTopKey::IdExpr)
    } else if optb_bytes_eq(key, &[0x73u8, 0x74u8, 0x72u8]) {
        Ok(NdjsonTopKey::NameStr)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8]) {
        Ok(NdjsonTopKey::NameNum)
    } else if optb_bytes_eq(key, &[0x73u8, 0x75u8, 0x63u8, 0x63u8]) {
        Ok(NdjsonTopKey::LevelSucc)
    } else if optb_bytes_eq(key, &[0x6du8, 0x61u8, 0x78u8]) {
        Ok(NdjsonTopKey::LevelMax)
    } else if optb_bytes_eq(key, &[0x69u8, 0x6du8, 0x61u8, 0x78u8]) {
        Ok(NdjsonTopKey::LevelIMax)
    } else if optb_bytes_eq(key, &[0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8]) {
        Ok(NdjsonTopKey::LevelParam)
    } else if optb_bytes_eq(key, &[0x62u8, 0x76u8, 0x61u8, 0x72u8]) {
        Ok(NdjsonTopKey::ExprBVar)
    } else if optb_bytes_eq(key, &[0x73u8, 0x6fu8, 0x72u8, 0x74u8]) {
        Ok(NdjsonTopKey::ExprSort)
    } else if optb_bytes_eq(key, &[0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        Ok(NdjsonTopKey::ExprConst)
    } else if optb_bytes_eq(key, &[0x61u8, 0x70u8, 0x70u8]) {
        Ok(NdjsonTopKey::ExprApp)
    } else if optb_bytes_eq(key, &[0x6cu8, 0x61u8, 0x6du8]) {
        Ok(NdjsonTopKey::ExprLam)
    } else if optb_bytes_eq(key, &[0x66u8, 0x6fu8, 0x72u8, 0x61u8, 0x6cu8, 0x6cu8, 0x45u8]) {
        Ok(NdjsonTopKey::ExprForallE)
    } else if optb_bytes_eq(key, &[0x6cu8, 0x65u8, 0x74u8, 0x45u8]) {
        Ok(NdjsonTopKey::ExprLetE)
    } else if optb_bytes_eq(key, &[0x70u8, 0x72u8, 0x6fu8, 0x6au8]) {
        Ok(NdjsonTopKey::ExprProj)
    } else if optb_bytes_eq(key, &[0x6du8, 0x64u8, 0x61u8, 0x74u8, 0x61u8]) {
        Ok(NdjsonTopKey::ExprMData)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x61u8, 0x74u8, 0x56u8, 0x61u8, 0x6cu8]) {
        Ok(NdjsonTopKey::ExprNatVal)
    } else if optb_bytes_eq(key, &[0x73u8, 0x74u8, 0x72u8, 0x56u8, 0x61u8, 0x6cu8]) {
        Ok(NdjsonTopKey::ExprStrVal)
    } else if optb_bytes_eq(key, &[0x61u8, 0x78u8, 0x69u8, 0x6fu8, 0x6du8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Axiom))
    } else if optb_bytes_eq(key, &[0x74u8, 0x68u8, 0x6du8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Thm))
    } else if optb_bytes_eq(key, &[0x64u8, 0x65u8, 0x66u8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Def))
    } else if optb_bytes_eq(key, &[0x6fu8, 0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Opaque))
    } else if optb_bytes_eq(key, &[0x71u8, 0x75u8, 0x6fu8, 0x74u8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Quot))
    } else if optb_bytes_eq(key, &[0x63u8, 0x74u8, 0x6fu8, 0x72u8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Ctor))
    } else if optb_bytes_eq(key, &[0x72u8, 0x65u8, 0x63u8]) {
        Ok(NdjsonTopKey::Decl(ExportDeclKind::Rec))
    } else if optb_bytes_eq(key, &[0x69u8, 0x6eu8, 0x64u8, 0x75u8, 0x63u8, 0x74u8, 0x69u8, 0x76u8, 0x65u8]) {
        Ok(NdjsonTopKey::Inductive)
    } else {
        Err(OptionBDagCoreError::InvalidRecordTag)
    }
}

/// Classify a declaration JSON object field key into its exact typed slot.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            DeclFieldKey::IdSlot(i) => i < 4usize,
            DeclFieldKey::NumSlot(i) => i < 7usize,
            DeclFieldKey::BoolSlot(i) => i < 4usize,
            DeclFieldKey::VecSlot(i) => i < 3usize,
            _ => true,
        }
))]
pub fn classify_decl_field_key(key: &[u8]) -> DeclFieldKey {
    if optb_bytes_eq(key, &[0x6eu8, 0x61u8, 0x6du8, 0x65u8]) {
        DeclFieldKey::IdSlot(0usize)
    } else if optb_bytes_eq(key, &[0x74u8, 0x79u8, 0x70u8, 0x65u8]) {
        DeclFieldKey::IdSlot(1usize)
    } else if optb_bytes_eq(key, &[0x76u8, 0x61u8, 0x6cu8, 0x75u8, 0x65u8]) {
        DeclFieldKey::IdSlot(2usize)
    } else if optb_bytes_eq(key, &[0x69u8, 0x6eu8, 0x64u8, 0x75u8, 0x63u8, 0x74u8]) {
        DeclFieldKey::IdSlot(3usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x50u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8, 0x73u8]) {
        DeclFieldKey::NumSlot(0usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x49u8, 0x6eu8, 0x64u8, 0x69u8, 0x63u8, 0x65u8, 0x73u8]) {
        DeclFieldKey::NumSlot(1usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x46u8, 0x69u8, 0x65u8, 0x6cu8, 0x64u8, 0x73u8]) {
        DeclFieldKey::NumSlot(2usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x4du8, 0x6fu8, 0x74u8, 0x69u8, 0x76u8, 0x65u8, 0x73u8]) {
        DeclFieldKey::NumSlot(3usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x4du8, 0x69u8, 0x6eu8, 0x6fu8, 0x72u8, 0x73u8]) {
        DeclFieldKey::NumSlot(4usize)
    } else if optb_bytes_eq(key, &[0x6eu8, 0x75u8, 0x6du8, 0x4eu8, 0x65u8, 0x73u8, 0x74u8, 0x65u8, 0x64u8]) {
        DeclFieldKey::NumSlot(5usize)
    } else if optb_bytes_eq(key, &[0x63u8, 0x69u8, 0x64u8, 0x78u8]) {
        DeclFieldKey::NumSlot(6usize)
    } else if optb_bytes_eq(key, &[0x69u8, 0x73u8, 0x55u8, 0x6eu8, 0x73u8, 0x61u8, 0x66u8, 0x65u8]) {
        DeclFieldKey::BoolSlot(0usize)
    } else if optb_bytes_eq(key, &[0x69u8, 0x73u8, 0x52u8, 0x65u8, 0x63u8]) {
        DeclFieldKey::BoolSlot(1usize)
    } else if optb_bytes_eq(key, &[0x69u8, 0x73u8, 0x52u8, 0x65u8, 0x66u8, 0x6cu8, 0x65u8, 0x78u8, 0x69u8, 0x76u8, 0x65u8]) {
        DeclFieldKey::BoolSlot(2usize)
    } else if optb_bytes_eq(key, &[0x6bu8]) {
        DeclFieldKey::BoolSlot(3usize)
    } else if optb_bytes_eq(key, &[0x6cu8, 0x65u8, 0x76u8, 0x65u8, 0x6cu8, 0x50u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8, 0x73u8]) {
        DeclFieldKey::VecSlot(0usize)
    } else if optb_bytes_eq(key, &[0x61u8, 0x6cu8, 0x6cu8]) {
        DeclFieldKey::VecSlot(1usize)
    } else if optb_bytes_eq(key, &[0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x73u8]) {
        DeclFieldKey::VecSlot(2usize)
    } else if optb_bytes_eq(key, &[0x73u8, 0x61u8, 0x66u8, 0x65u8, 0x74u8, 0x79u8]) {
        DeclFieldKey::Safety
    } else if optb_bytes_eq(key, &[0x68u8, 0x69u8, 0x6eu8, 0x74u8, 0x73u8]) {
        DeclFieldKey::Hints
    } else if optb_bytes_eq(key, &[0x6bu8, 0x69u8, 0x6eu8, 0x64u8]) {
        DeclFieldKey::Kind
    } else if optb_bytes_eq(key, &[0x72u8, 0x75u8, 0x6cu8, 0x65u8, 0x73u8]) {
        DeclFieldKey::Rules
    } else {
        DeclFieldKey::Unknown
    }
}

/// Classify a `lam`/`forallE`/`letE` JSON object field key.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            BinderFieldKey::IdSlot(i) => i < 4usize,
            _ => true,
        }
))]
pub fn classify_binder_field_key(key: &[u8]) -> BinderFieldKey {
    if optb_bytes_eq(key, &[0x6eu8, 0x61u8, 0x6du8, 0x65u8]) {
        BinderFieldKey::IdSlot(0usize)
    } else if optb_bytes_eq(key, &[0x74u8, 0x79u8, 0x70u8, 0x65u8]) {
        BinderFieldKey::IdSlot(1usize)
    } else if optb_bytes_eq(key, &[0x76u8, 0x61u8, 0x6cu8, 0x75u8, 0x65u8]) {
        BinderFieldKey::IdSlot(2usize)
    } else if optb_bytes_eq(key, &[0x62u8, 0x6fu8, 0x64u8, 0x79u8]) {
        BinderFieldKey::IdSlot(3usize)
    } else if optb_bytes_eq(key, &[0x62u8, 0x69u8, 0x6eu8, 0x64u8, 0x65u8, 0x72u8, 0x49u8, 0x6eu8, 0x66u8, 0x6fu8]) {
        BinderFieldKey::BinderInfo
    } else if optb_bytes_eq(key, &[0x6eu8, 0x6fu8, 0x6eu8, 0x64u8, 0x65u8, 0x70u8]) {
        BinderFieldKey::Nondep
    } else {
        BinderFieldKey::Unknown
    }
}

/// Classify an NDJSON line's `(has_head, has_in, has_il, has_ie, key_count)` tuple into
/// its exact verified target table slot, rejecting mixed or malformed records.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(NdjsonRecordSlot::Head) => has_head && !has_in && !has_il && !has_ie && key_count == 1usize,
            Ok(NdjsonRecordSlot::Name) => !has_head && has_in && !has_il && !has_ie && key_count == 2usize,
            Ok(NdjsonRecordSlot::Level) => !has_head && !has_in && has_il && !has_ie && key_count == 2usize,
            Ok(NdjsonRecordSlot::Expr) => !has_head && !has_in && !has_il && has_ie && key_count == 2usize,
            Err(OptionBDagCoreError::ParseInvalid) => true,
            Err(_) => false,
        }
))]
pub fn verify_ndjson_record_slot(
    has_head: bool,
    has_in: bool,
    has_il: bool,
    has_ie: bool,
    key_count: usize,
) -> Result<NdjsonRecordSlot, OptionBDagCoreError> {
    if has_head {
        if key_count == 1usize && !has_in && !has_il && !has_ie {
            return Ok(NdjsonRecordSlot::Head);
        }
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if key_count != 2usize {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if has_in && !has_il && !has_ie {
        return Ok(NdjsonRecordSlot::Name);
    }
    if !has_in && has_il && !has_ie {
        return Ok(NdjsonRecordSlot::Level);
    }
    if !has_in && !has_il && has_ie {
        return Ok(NdjsonRecordSlot::Expr);
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse a canonical decimal `u16` component (non-empty, digits only, no leading zero if len > 1).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> spec_is_canonical_nat_val(bytes@),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidFormatVersion),
))]
pub fn parse_canonical_u16_component(bytes: &[u8]) -> Result<u16, OptionBDagCoreError> {
    if !is_canonical_nat_val_bytes(bytes) {
        return Err(OptionBDagCoreError::InvalidFormatVersion);
    }
    let v = match parse_strict_u64_decimal(bytes) {
        Ok(x) => x,
        Err(_) => return Err(OptionBDagCoreError::InvalidFormatVersion),
    };
    if v > 65535u64 {
        return Err(OptionBDagCoreError::InvalidFormatVersion);
    }
    Ok(v as u16)
}

/// Parse a canonical `major.minor.patch` Lean export format version string (`0.2.0` or `3.x.y`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((maj, min, pat)) => spec_meta_format_version_supported(maj, min, pat),
            Err(OptionBDagCoreError::InvalidFormatVersion) => true,
            Err(_) => false,
        }
))]
pub fn parse_export_meta_format_version(
    version_bytes: &[u8],
) -> Result<(u16, u16, u16), OptionBDagCoreError> {
    let n = version_bytes.len();
    if n == 0usize || n > 24usize {
        return Err(OptionBDagCoreError::InvalidFormatVersion);
    }
    let mut dot1: usize = n;
    let mut dot2: usize = n;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == version_bytes@.len(),
            0usize <= i <= n,
            dot1 == n || dot1 < i,
            dot2 == n || (dot1 < dot2 && dot2 < i),
        decreases n - i,
    ))]
    while i < n {
        if version_bytes[i] == 0x2eu8 {
            if dot1 == n {
                dot1 = i;
            } else if dot2 == n {
                dot2 = i;
            } else {
                return Err(OptionBDagCoreError::InvalidFormatVersion);
            }
        }
        i = i + 1usize;
    }
    if dot1 == n || dot2 == n {
        return Err(OptionBDagCoreError::InvalidFormatVersion);
    }
    let maj = parse_canonical_u16_component(&version_bytes[0usize..dot1])?;
    let min = parse_canonical_u16_component(&version_bytes[dot1 + 1usize..dot2])?;
    let pat = parse_canonical_u16_component(&version_bytes[dot2 + 1usize..n])?;
    if !((maj == 0u16 && min == 2u16 && pat == 0u16) || maj == 3u16) {
        return Err(OptionBDagCoreError::InvalidFormatVersion);
    }
    Ok((maj, min, pat))
}

/// Verify Option B `ExportDag` metadata format version (`0.2.0` or `3.x.y`) and raw export
/// size bounds (`1 <= raw_export_bytes <= max_export_bytes`), minting the non-forgeable
/// [`VerifiedExportDagMetaWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_meta_format_version_supported(
                    spec_meta_witness_major(w),
                    spec_meta_witness_minor(w),
                    spec_meta_witness_patch(w),
                )
                && spec_meta_witness_raw_bytes(w) == raw_export_bytes
                && spec_meta_witness_max_bytes(w) == max_export_bytes
                && raw_export_bytes > 0usize
                && raw_export_bytes <= max_export_bytes,
            Err(_) => true,
        }
))]
pub fn verify_export_dag_meta_record(
    version_bytes: &[u8],
    raw_export_bytes: usize,
    max_export_bytes: usize,
) -> Result<VerifiedExportDagMetaWitness, OptionBDagCoreError> {
    if raw_export_bytes == 0usize || raw_export_bytes > max_export_bytes {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (version_major, version_minor, version_patch) =
        parse_export_meta_format_version(version_bytes)?;
    Ok(VerifiedExportDagMetaWitness {
        version_major,
        version_minor,
        version_patch,
        raw_export_bytes,
        max_export_bytes,
    })
}

/// Verify complete `ExportDag` declaration admission (safety, value policy, required fields,
/// bounded pairwise-unique universe level parameters, monomorphism, and non-duplication),
/// minting the non-forgeable [`VerifiedExportDagDeclWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_export_dag_decl_admitted(
            kind,
            is_unsafe,
            safety_is_safe,
            has_name,
            has_type_expr,
            has_value_expr,
            has_quot_kind,
            has_induct,
            already_declared,
            level_params@,
            require_monomorphic,
        ),
        match res {
            Ok(w) =>
                spec_decl_witness_kind(w) == kind
                && spec_decl_witness_lp_count(w) == level_params@.len()
                && spec_decl_witness_has_val(w) == has_value_expr
                && spec_decl_witness_mono(w) == (level_params@.len() == 0usize)
                && spec_decl_witness_safe(w),
            Err(_) => true,
        }
))]
pub fn verify_export_dag_decl_admission(
    kind: ExportDeclKind,
    is_unsafe: bool,
    safety_is_safe: bool,
    has_name: bool,
    has_type_expr: bool,
    has_value_expr: bool,
    has_quot_kind: bool,
    has_induct: bool,
    already_declared: bool,
    level_params: &[u32],
    require_monomorphic: bool,
) -> Result<VerifiedExportDagDeclWitness, OptionBDagCoreError> {
    if already_declared {
        return Err(OptionBDagCoreError::DuplicateDecl);
    }
    if !has_name || !has_type_expr {
        return Err(OptionBDagCoreError::MissingRequiredField);
    }
    let is_quot = match kind {
        ExportDeclKind::Quot => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Ind
        | ExportDeclKind::Ctor
        | ExportDeclKind::Rec => false,
    };
    if is_quot && !has_quot_kind {
        return Err(OptionBDagCoreError::InvalidQuotKind);
    }
    let is_ctor = match kind {
        ExportDeclKind::Ctor => true,
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ind
        | ExportDeclKind::Rec => false,
    };
    if is_ctor && !has_induct {
        return Err(OptionBDagCoreError::MissingRequiredField);
    }
    let lp_count = match check_export_dag_level_param_count_and_unique(
        level_params,
        MAX_NOSTD_EXPR_DEPTH,
    ) {
        Ok(n) => n,
        Err(_) => return Err(OptionBDagCoreError::ParseInvalid),
    };
    if check_export_dag_decl_kind_and_binding(
        kind.tag(),
        is_unsafe,
        safety_is_safe,
        has_value_expr,
        lp_count,
        require_monomorphic,
    )
    .is_err()
    {
        return Err(OptionBDagCoreError::UnsafeDecl);
    }
    Ok(VerifiedExportDagDeclWitness {
        decl_kind: kind,
        level_param_count: lp_count,
        has_value_expr,
        is_monomorphic: lp_count == 0usize,
        safe_verified: true,
    })
}

/// Fail-closed check for inductive block wrapper `isUnsafe` flag.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> !is_unsafe,
        res.is_err() ==> res == Err(OptionBDagCoreError::UnsafeDecl),
))]
pub const fn verify_ind_block_header(is_unsafe: bool) -> Result<(), OptionBDagCoreError> {
    if is_unsafe {
        return Err(OptionBDagCoreError::UnsafeDecl);
    }
    Ok(())
}

// ============================================================================
// Section 3: Pure `#![no_std]` BLAKE3 Level & Expression Digest Primitives
// ============================================================================

/// Compute canonical `OPTB_LEVEL_DIGEST_DOMAIN` BLAKE3 digest for `ExportLevel::Zero`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_level_zero() -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_LEVEL_DIGEST_DOMAIN);
    h.update(&[0x7au8, 0x65u8, 0x72u8, 0x6fu8]);
    h.finalize()
}

/// Compute canonical `OPTB_LEVEL_DIGEST_DOMAIN` BLAKE3 digest for `ExportLevel::Succ`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_level_succ(child: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_LEVEL_DIGEST_DOMAIN);
    h.update(&[0x73u8, 0x75u8, 0x63u8, 0x63u8, 0x3au8]);
    h.update(child);
    h.finalize()
}

/// Compute canonical `OPTB_LEVEL_DIGEST_DOMAIN` BLAKE3 digest for `Max` (`is_imax=false`)
/// or `IMax` (`is_imax=true`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_level_binary(is_imax: bool, a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_LEVEL_DIGEST_DOMAIN);
    if is_imax {
        h.update(&[0x69u8, 0x6du8, 0x61u8, 0x78u8, 0x3au8]);
    } else {
        h.update(&[0x6du8, 0x61u8, 0x78u8, 0x3au8]);
    }
    h.update(a);
    h.update(b);
    h.finalize()
}

/// Compute canonical `OPTB_EXPR_DIGEST_DOMAIN` BLAKE3 digest for `BVar(v)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_expr_bvar(v: u64) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_EXPR_DIGEST_DOMAIN);
    h.update(&[0x62u8, 0x76u8, 0x61u8, 0x72u8, 0x3au8]);
    h.update_u64_le(v);
    h.finalize()
}

/// Compute canonical `OPTB_EXPR_DIGEST_DOMAIN` BLAKE3 digest for `Sort(lvl_digest)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_expr_sort(lvl_digest: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_EXPR_DIGEST_DOMAIN);
    h.update(&[0x73u8, 0x6fu8, 0x72u8, 0x74u8, 0x3au8]);
    h.update(lvl_digest);
    h.finalize()
}

/// Compute canonical `OPTB_EXPR_DIGEST_DOMAIN` BLAKE3 digest for binary expr nodes:
/// `tag == 0 => app:`, `tag == 1 => lam:`, `tag == 2 => forall:`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        tag <= 2u8,
))]
pub fn optb_hash_expr_bin(tag: u8, a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_EXPR_DIGEST_DOMAIN);
    if tag == 0u8 {
        h.update(&[0x61u8, 0x70u8, 0x70u8, 0x3au8]);
    } else if tag == 1u8 {
        h.update(&[0x6cu8, 0x61u8, 0x6du8, 0x3au8]);
    } else {
        h.update(&[0x66u8, 0x6fu8, 0x72u8, 0x61u8, 0x6cu8, 0x6cu8, 0x3au8]);
    }
    h.update(a);
    h.update(b);
    h.finalize()
}

/// Compute canonical `OPTB_EXPR_DIGEST_DOMAIN` BLAKE3 digest for `LetE(ty, val, body)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_expr_let(ty: &[u8; 32], val: &[u8; 32], body: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_EXPR_DIGEST_DOMAIN);
    h.update(&[0x6cu8, 0x65u8, 0x74u8, 0x3au8]);
    h.update(ty);
    h.update(val);
    h.update(body);
    h.finalize()
}

/// Compute canonical `OPTB_EXPR_DIGEST_DOMAIN` BLAKE3 digest for `NatVal` (`is_str=false`)
/// or `StrVal` (`is_str=true`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_hash_expr_lit(is_str: bool, bytes: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_EXPR_DIGEST_DOMAIN);
    if is_str {
        h.update(&[0x73u8, 0x74u8, 0x72u8, 0x3au8]);
    } else {
        h.update(&[0x6eu8, 0x61u8, 0x74u8, 0x3au8]);
    }
    h.update_len_prefixed(bytes);
    h.finalize()
}

// ============================================================================
// Section 4: Byte-List & UInt8 Evaluation Step Classification & Bounds
// ============================================================================

/// Classify a `ByteList` evaluation head constant `(name, arity, layout, allow_lets)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_byte_list_step(
    name: &[u8],
    arity: usize,
    layout: ByteListLayout,
    allow_lets: bool,
) -> ByteListStepOp {
    let is_flat = match layout {
        ByteListLayout::FlatU8 => true,
        ByteListLayout::ChunkedListU8 => false,
        ByteListLayout::Blake3ByteArrayRef => return ByteListStepOp::Reject,
    };
    if arity == 1usize && optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x6eu8, 0x69u8, 0x6cu8]) {
        ByteListStepOp::Nil
    } else if arity == 3usize && optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8]) {
        ByteListStepOp::Cons
    } else if allow_lets
        && arity == 2usize
        && is_flat
        && optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x66u8, 0x6cu8, 0x61u8, 0x74u8, 0x74u8, 0x65u8, 0x6eu8])
    {
        ByteListStepOp::Flatten
    } else if allow_lets && arity == 3usize && optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x61u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        ByteListStepOp::Append
    } else if allow_lets && arity == 6usize && optb_bytes_eq(name, &[0x48u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8,
        0x2eu8, 0x68u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        ByteListStepOp::HAppend
    } else if allow_lets && arity == 0usize {
        ByteListStepOp::UnfoldMono
    } else {
        ByteListStepOp::Reject
    }
}

/// Classify a `UInt8` element decoding head constant `(name, arity, allow_lets)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_u8_decode_step(
    name: &[u8],
    arity: usize,
    allow_lets: bool,
) -> U8DecodeStepOp {
    if arity == 3usize && optb_bytes_eq(name, &[0x4fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8, 0x2eu8, 0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8]) {
        U8DecodeStepOp::OfNat
    } else if allow_lets
        && arity == 1usize
        && (optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8])
            || optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6du8, 0x6bu8])
            || optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6fu8, 0x66u8, 0x42u8, 0x69u8, 0x74u8, 0x56u8, 0x65u8, 0x63u8]))
    {
        U8DecodeStepOp::Unwrap1
    } else if allow_lets && arity == 2usize && optb_bytes_eq(name, &[0x42u8, 0x69u8, 0x74u8, 0x56u8, 0x65u8, 0x63u8, 0x2eu8,
        0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8]) {
        U8DecodeStepOp::BitVecOfNat
    } else if allow_lets && arity == 0usize && optb_bytes_eq(name, &[0x4eu8, 0x61u8, 0x74u8, 0x2eu8, 0x7au8, 0x65u8, 0x72u8, 0x6fu8]) {
        U8DecodeStepOp::NatZero
    } else if allow_lets && arity == 0usize {
        U8DecodeStepOp::UnfoldMono
    } else {
        U8DecodeStepOp::Reject
    }
}

/// Resolve the expected `OfNat` typeclass instance name for `"UInt8"` or `"Nat"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_ofnat_type_inst(
    type_name: &[u8],
    u8_ok: bool,
    allow_lets: bool,
) -> Option<&'static str> {
    if u8_ok && optb_bytes_eq(type_name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8]) {
        Some("UInt8.instOfNat")
    } else if allow_lets && optb_bytes_eq(type_name, &[0x4eu8, 0x61u8, 0x74u8]) {
        Some("instOfNatNat")
    } else {
        None
    }
}

/// Parse a canonical decimal byte literal (`0..=255`) in `#![no_std]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> spec_is_canonical_nat_val(bytes@),
        res.is_err() ==> res == Err(OptionBDagCoreError::ArtifactHashMismatch),
))]
pub fn parse_u8_nat_val_strict(bytes: &[u8]) -> Result<u8, OptionBDagCoreError> {
    if !is_canonical_nat_val_bytes(bytes) {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    let v = match parse_strict_u64_decimal(bytes) {
        Ok(x) => x,
        Err(_) => return Err(OptionBDagCoreError::ArtifactHashMismatch),
    };
    if v > 255u64 {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    Ok(v as u8)
}

/// Enforce the `ByteList` evaluator step ceiling (`steps < MAX_OPTB_BYTE_LIST_STEPS`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => steps < MAX_OPTB_BYTE_LIST_STEPS && next == steps + 1usize,
            Err(OptionBDagCoreError::StepLimitExceeded) => steps >= MAX_OPTB_BYTE_LIST_STEPS,
            Err(_) => false,
        }
))]
pub const fn check_byte_list_step_budget(steps: usize) -> Result<usize, OptionBDagCoreError> {
    if steps >= MAX_OPTB_BYTE_LIST_STEPS {
        return Err(OptionBDagCoreError::StepLimitExceeded);
    }
    Ok(steps + 1usize)
}

/// Enforce the decoded byte-list artifact byte ceiling (`out_len < MAX_NOSTD_DECODED_ARTIFACT_BYTES`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> out_len < MAX_NOSTD_DECODED_ARTIFACT_BYTES,
        res.is_err() ==> res == Err(OptionBDagCoreError::ArtifactHashMismatch),
))]
pub const fn check_byte_list_output_budget(out_len: usize) -> Result<(), OptionBDagCoreError> {
    if out_len >= MAX_NOSTD_DECODED_ARTIFACT_BYTES {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    Ok(())
}

/// Verify exact decoded artifact byte length and 32-byte BLAKE3 digest match.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (actual_len == expected_len && spec_digest_eq(actual_digest@, expected_digest@)),
        res.is_err() ==> res == Err(OptionBDagCoreError::ArtifactHashMismatch),
))]
pub fn verify_decoded_artifact_bytes_match(
    actual_len: usize,
    expected_len: usize,
    actual_digest: &[u8; 32],
    expected_digest: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    if actual_len != expected_len {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    if !blake3_digest_eq(actual_digest, expected_digest) {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    Ok(())
}

// ============================================================================
// Section 5: Pinned Axiom, Pinned Lean.Syntax, Cross-Decl & Base-Closure Audit
// ============================================================================

/// Classify one of the 8 compiled-in pinned Lean 4.35 `Lean.Syntax` nested-inductive names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_pinned_lean_syntax_decl(name: &[u8]) -> Option<PinnedNestedDeclKind> {
    if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8]) {
        Some(PinnedNestedDeclKind::LeanSyntax)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x6du8, 0x69u8, 0x73u8, 0x73u8, 0x69u8, 0x6eu8, 0x67u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxMissing)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x6eu8, 0x6fu8, 0x64u8, 0x65u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxNode)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x61u8, 0x74u8, 0x6fu8, 0x6du8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxAtom)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x69u8, 0x64u8, 0x65u8, 0x6eu8, 0x74u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxIdent)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8, 0x72u8, 0x65u8, 0x63u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxRec)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x72u8, 0x65u8, 0x63u8, 0x5fu8, 0x31u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxRec1)
    } else if optb_bytes_eq(name, &[0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x53u8, 0x79u8, 0x6eu8, 0x74u8, 0x61u8, 0x78u8, 0x2eu8,
        0x72u8, 0x65u8, 0x63u8, 0x5fu8, 0x32u8]) {
        Some(PinnedNestedDeclKind::LeanSyntaxRec2)
    } else {
        None
    }
}

/// Verify an observed axiom against the compiled-in 3-axiom whitelist (`propext` -> `1`,
/// `Classical.choice` -> `2`, `Quot.sound` -> `4`) AND its compiled-in 32-byte Merkle digest.
///
/// Rejects any other axiom name (including `sorryAx` and `Lean.ofReduceBool`) with
/// `ForbiddenAxiom` and any forged signature on a permitted axiom name with `ForgedAxiomDigest`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(bit) =>
                spec_export_axiom_bit(axiom_name@) != 0u8
                && bit == spec_export_axiom_bit(axiom_name@)
                && bit <= OPTB_PERMITTED_AXIOM_MASK_MAX
                && spec_pinned_axiom_digest_matches(axiom_name@, actual_digest@),
            Err(OptionBDagCoreError::ForbiddenAxiom) =>
                spec_export_axiom_bit(axiom_name@) == 0u8,
            Err(OptionBDagCoreError::ForgedAxiomDigest) =>
                spec_export_axiom_bit(axiom_name@) != 0u8
                && !spec_pinned_axiom_digest_matches(axiom_name@, actual_digest@),
            Err(_) => false,
        }
))]
pub fn verify_pinned_axiom_name_and_digest(
    axiom_name: &[u8],
    actual_digest: &[u8; 32],
) -> Result<u8, OptionBDagCoreError> {
    if optb_bytes_eq(axiom_name, &[0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name@ =~= seq![0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8]);
        }
        if !blake3_digest_eq(actual_digest, &AX_PROPEXT_B3) {
            return Err(OptionBDagCoreError::ForgedAxiomDigest);
        }
        return Ok(1u8);
    }
    if optb_bytes_eq(axiom_name, &[0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8, 0x63u8, 0x68u8,
        0x6fu8, 0x69u8, 0x63u8, 0x65u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name@ =~= seq![
                0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8,
                0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
            ]);
        }
        if !blake3_digest_eq(actual_digest, &AX_CHOICE_B3) {
            return Err(OptionBDagCoreError::ForgedAxiomDigest);
        }
        return Ok(2u8);
    }
    if optb_bytes_eq(axiom_name, &[0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(axiom_name@ =~= seq![
                0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
            ]);
        }
        if !blake3_digest_eq(actual_digest, &AX_QUOT_B3) {
            return Err(OptionBDagCoreError::ForgedAxiomDigest);
        }
        return Ok(4u8);
    }
    Err(OptionBDagCoreError::ForbiddenAxiom)
}

/// Verify a pinned base declaration's transitive Merkle digest against its expected 32-byte pin,
/// additionally enforcing the permitted-axiom whitelist whenever `is_axiom == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            spec_digest_eq(actual_digest@, expected_digest@)
                && (!is_axiom || spec_export_axiom_bit(name@) != 0u8)
        ),
))]
pub fn verify_pinned_base_decl_digest(
    is_axiom: bool,
    name: &[u8],
    actual_digest: &[u8; 32],
    expected_digest: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    if is_axiom {
        let is_propext =
            optb_bytes_eq(name, &[0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8]);
        let is_choice = optb_bytes_eq(
            name,
            &[
                0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8,
                0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
            ],
        );
        let is_quot = optb_bytes_eq(
            name,
            &[
                0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
            ],
        );
        if !is_propext && !is_choice && !is_quot {
            return Err(OptionBDagCoreError::ForbiddenAxiom);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if is_propext {
                assert(name@ =~= seq![0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8]);
            } else if is_choice {
                assert(name@ =~= seq![
                    0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8,
                    0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
                ]);
            } else {
                assert(name@ =~= seq![
                    0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
                ]);
            }
        }
        if !blake3_digest_eq(actual_digest, expected_digest) {
            return Err(OptionBDagCoreError::ForgedAxiomDigest);
        }
        return Ok(());
    }
    if !blake3_digest_eq(actual_digest, expected_digest) {
        return Err(OptionBDagCoreError::BaseDigestMismatch);
    }
    Ok(())
}

/// Fail-closed protected-namespace check: any declaration inside a protected namespace
/// MUST belong to the authorized pinned base closure.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> !(in_protected_ns && !is_authorized),
        res.is_err() ==> res == Err(OptionBDagCoreError::ProtectedNamespaceUnauthorized),
))]
pub const fn verify_protected_namespace_access(
    in_protected_ns: bool,
    is_authorized: bool,
) -> Result<(), OptionBDagCoreError> {
    if in_protected_ns && !is_authorized {
        return Err(OptionBDagCoreError::ProtectedNamespaceUnauthorized);
    }
    Ok(())
}

/// Fail-closed inductive declaration cross-check invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !has_value
                && (num_nested == 0u64 || is_pinned_nested)
                && self_in_all
                && all_sibs_ok
                && all_ctors_ok
        ),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub const fn verify_ind_cross_check_fields(
    has_value: bool,
    num_nested: u64,
    is_pinned_nested: bool,
    self_in_all: bool,
    all_sibs_ok: bool,
    all_ctors_ok: bool,
) -> Result<(), OptionBDagCoreError> {
    if has_value || (num_nested != 0u64 && !is_pinned_nested) || !self_in_all || !all_sibs_ok || !all_ctors_ok {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Fail-closed constructor declaration cross-check invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!has_value && parent_matches && cidx_points_to_self),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub const fn verify_ctor_cross_check_fields(
    has_value: bool,
    parent_matches: bool,
    cidx_points_to_self: bool,
) -> Result<(), OptionBDagCoreError> {
    if has_value || !parent_matches || !cidx_points_to_self {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Fail-closed recursor declaration cross-check invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!has_value && has_first_ind && parent_matches && nested_pin_ok && all_rules_ok),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub const fn verify_rec_cross_check_fields(
    has_value: bool,
    has_first_ind: bool,
    parent_matches: bool,
    nested_pin_ok: bool,
    all_rules_ok: bool,
) -> Result<(), OptionBDagCoreError> {
    if has_value || !has_first_ind || !parent_matches || !nested_pin_ok || !all_rules_ok {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Enforce Option B expression/level recursion depth bound (`depth <= MAX_NOSTD_EXPR_DEPTH`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(next) => depth <= MAX_NOSTD_EXPR_DEPTH && next == depth + 1usize,
            Err(OptionBDagCoreError::DepthExceeded) => depth > MAX_NOSTD_EXPR_DEPTH,
            Err(_) => false,
        }
))]
pub const fn check_export_expr_depth(depth: usize) -> Result<usize, OptionBDagCoreError> {
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    Ok(depth + 1usize)
}

/// Enforce non-empty bounded raw NDJSON export length (`1 <= raw_len <= max_bytes`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (raw_len > 0usize && raw_len <= max_bytes),
        res.is_err() ==> res == Err(OptionBDagCoreError::ParseInvalid),
))]
pub const fn check_export_raw_len(
    raw_len: usize,
    max_bytes: usize,
) -> Result<(), OptionBDagCoreError> {
    if raw_len == 0usize || raw_len > max_bytes {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(())
}

/// Enforce level-nat unrolling depth ceiling (`rem <= MAX_NOSTD_EXPR_DEPTH`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> rem <= MAX_NOSTD_EXPR_DEPTH as u64,
        res.is_err() ==> res == Err(OptionBDagCoreError::DepthExceeded),
))]
pub const fn check_level_nat_bound(rem: u64) -> Result<(), OptionBDagCoreError> {
    if rem > MAX_NOSTD_EXPR_DEPTH as u64 {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    Ok(())
}

/// Final Option B base-closure, permitted-axiom, and value-binding closure policy gate.
///
/// Proves bidirectionally that [`VerifiedBaseClosureAuditWitness`] is minted IFF all
/// 11 soundness preconditions hold (`spec_base_closure_audit_sound`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_base_closure_audit_sound(
            axiom_mask,
            observed_axioms_all_pinned,
            all_pinned_base_decls_matched,
            protected_ns_clean,
            all_decl_cross_checks_ok,
            theorem_stmt_matched,
            all_expected_defs_matched,
            closure_complete,
            export_blake3@,
            theorem_type_blake3@,
            decl_count,
        ),
        match res {
            Ok(w) =>
                spec_audit_witness_axiom_mask(w) == axiom_mask
                && spec_audit_witness_axiom_mask(w) <= OPTB_PERMITTED_AXIOM_MASK_MAX
                && spec_audit_witness_decl_count(w) == decl_count
                && spec_audit_witness_top_decls(w) == top_level_decl_count
                && spec_audit_witness_base_decls(w) == verified_base_decls
                && spec_audit_witness_val_defs(w) == value_bound_defs
                && spec_audit_witness_closure(w),
            Err(_) => true,
        }
))]
pub fn verify_base_closure_audit(
    axiom_mask: u8,
    observed_axioms_all_pinned: bool,
    all_pinned_base_decls_matched: bool,
    protected_ns_clean: bool,
    all_decl_cross_checks_ok: bool,
    theorem_stmt_matched: bool,
    all_expected_defs_matched: bool,
    closure_complete: bool,
    export_blake3: &[u8; 32],
    theorem_type_blake3: &[u8; 32],
    decl_count: usize,
    top_level_decl_count: usize,
    verified_base_decls: usize,
    value_bound_defs: usize,
) -> Result<VerifiedBaseClosureAuditWitness, OptionBDagCoreError> {
    if axiom_mask > OPTB_PERMITTED_AXIOM_MASK_MAX || !observed_axioms_all_pinned {
        return Err(OptionBDagCoreError::ForbiddenAxiom);
    }
    if !all_pinned_base_decls_matched {
        return Err(OptionBDagCoreError::BaseDigestMismatch);
    }
    if !protected_ns_clean {
        return Err(OptionBDagCoreError::ProtectedNamespaceUnauthorized);
    }
    if !all_decl_cross_checks_ok {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    if !theorem_stmt_matched {
        return Err(OptionBDagCoreError::StatementMismatch);
    }
    if !all_expected_defs_matched {
        return Err(OptionBDagCoreError::DefValueMismatch);
    }
    if !closure_complete {
        return Err(OptionBDagCoreError::UnboundConst);
    }
    if !optb_digest32_nonzero(export_blake3)
        || !optb_digest32_nonzero(theorem_type_blake3)
        || decl_count == 0usize
    {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok(VerifiedBaseClosureAuditWitness {
        axiom_mask,
        decl_count,
        top_level_decl_count,
        verified_base_decls,
        value_bound_defs,
        closure_complete: true,
    })
}

// ============================================================================
// Section 6: Full `#![no_std]` Verus NDJSON Object & Value Parsers
// ============================================================================

/// Inline key-hash pool capacity for `#![no_std]` fixed-schema NDJSON object dedup (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_INLINE_KEY_CAP: usize = 64usize;

/// Decoded POD fields for `lam`, `forallE`, and `letE` NDJSON objects.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedBinderObj {
    pub name: Option<u64>,
    pub ty: u64,
    pub val: Option<u64>,
    pub body: u64,
    pub binder_info_tag: u8,
    pub nondep: bool,
}

/// Decoded POD scalar fields for `ExportDag` declaration NDJSON objects.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedDeclScalars {
    pub bools: [bool; 4],
    pub safety_safe: bool,
    pub ids: [Option<u64>; 4],
    pub nums: [u64; 7],
    pub hints: Option<ReducibilityHint>,
    pub quot_kind: Option<QuotKind>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ParsedDeclScalars {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            bools: [false; 4],
            safety_safe: false,
            ids: [None; 4],
            nums: [0u64; 7],
            hints: None,
            quot_kind: None,
        }
    }
}

/// Result of dispatching one declaration object field key in `parse_ndjson_decl_scalar_field`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclScalarStep {
    Consumed,
    NeedVec(usize),
    NeedRules,
    NeedSkip,
}

/// Decoded POD value for the 13 scalar/fixed-object NDJSON node kinds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsedSimpleNode {
    BVar(u64),
    Sort(u64),
    App(u64, u64),
    MData(u64),
    Proj(u64, u64, u64),
    NameNum(u64, u64),
    LevelSucc(u64),
    LevelMax(u64, u64),
    LevelIMax(u64, u64),
    LevelParam(u64),
    Lam(ParsedBinderObj),
    ForallE(ParsedBinderObj),
    LetE(ParsedBinderObj),
}

/// Encode a valid Unicode scalar value (`spec_is_unicode_scalar(cp)`) into 1..=4 RFC 3629 UTF-8 bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_is_unicode_scalar(cp),
    ensures
        1usize <= res.1 && res.1 <= 4usize,
))]
pub fn encode_utf8_scalar(cp: u32) -> ([u8; 4], usize) {
    if cp <= 0x7fu32 {
        ([cp as u8, 0u8, 0u8, 0u8], 1usize)
    } else if cp <= 0x7ffu32 {
        (
            [
                (0xc0u32 | (cp >> 6u32)) as u8,
                (0x80u32 | (cp & 0x3fu32)) as u8,
                0u8,
                0u8,
            ],
            2usize,
        )
    } else if cp <= 0xffffu32 {
        (
            [
                (0xe0u32 | (cp >> 12u32)) as u8,
                (0x80u32 | ((cp >> 6u32) & 0x3fu32)) as u8,
                (0x80u32 | (cp & 0x3fu32)) as u8,
                0u8,
            ],
            3usize,
        )
    } else {
        (
            [
                (0xf0u32 | (cp >> 18u32)) as u8,
                (0x80u32 | ((cp >> 12u32) & 0x3fu32)) as u8,
                (0x80u32 | ((cp >> 6u32) & 0x3fu32)) as u8,
                (0x80u32 | (cp & 0x3fu32)) as u8,
            ],
            4usize,
        )
    }
}

/// Hash the decoded UTF-8 bytes of a JSON string body `bytes[raw_start..raw_end]` (excluding
/// outer quotes) with `Blake3CoreHasher`, validating all escape sequences & UTF-16 surrogates.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_start <= raw_end,
        raw_end <= bytes@.len(),
    ensures
        match res {
            Ok(_) => true,
            Err(_) => true,
        }
))]
pub fn hash_json_string_decoded(
    bytes: &[u8],
    raw_start: usize,
    raw_end: usize,
) -> Result<[u8; 32], OptionBDagCoreError> {
    let mut h = Blake3CoreHasher::new();
    let mut i: usize = raw_start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw_start <= i <= raw_end,
            raw_end <= bytes@.len(),
        decreases raw_end - i,
    ))]
    while i < raw_end {
        if bytes[i] == 0x5cu8 {
            let (cp, ni) = decode_json_escape_step(&bytes[0usize..raw_end], i)?;
            let (buf, blen) = encode_utf8_scalar(cp);
            h.update(&buf[0usize..blen]);
            i = ni;
        } else {
            h.update_byte(bytes[i]);
            i = i + 1usize;
        }
    }
    Ok(h.finalize())
}

/// Decode a JSON string body `bytes[raw_start..raw_end]` (excluding quotes) into a fixed
/// 32-byte ASCII/UTF-8 stack buffer for small keywords (`key`, `binderInfo`, `hints`, `kind`, `safety`).
/// Returns `Ok((buf, len, overflowed))` where `overflowed == true` iff decoded length > 32.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_start <= raw_end,
        raw_end <= bytes@.len(),
    ensures
        match res {
            Ok((_buf, len, _ov)) => len <= 32usize,
            Err(_) => true,
        }
))]
pub fn decode_json_small_str_buf(
    bytes: &[u8],
    raw_start: usize,
    raw_end: usize,
) -> Result<([u8; 32], usize, bool), OptionBDagCoreError> {
    let mut out = [0u8; 32];
    let mut olen: usize = 0usize;
    let mut overflowed: bool = false;
    let mut i: usize = raw_start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw_start <= i <= raw_end,
            raw_end <= bytes@.len(),
            olen <= 32usize,
        decreases raw_end - i,
    ))]
    while i < raw_end {
        if bytes[i] == 0x5cu8 {
            let (cp, ni) = decode_json_escape_step(&bytes[0usize..raw_end], i)?;
            let (buf, blen) = encode_utf8_scalar(cp);
            if !overflowed && 32usize - olen >= blen {
                let mut k: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        1usize <= blen <= 4usize,
                        0usize <= k <= blen,
                        olen + blen <= 32usize,
                    decreases blen - k,
                ))]
                while k < blen {
                    out[olen + k] = buf[k];
                    k = k + 1usize;
                }
                olen = olen + blen;
            } else {
                overflowed = true;
            }
            i = ni;
        } else {
            if !overflowed && olen < 32usize {
                out[olen] = bytes[i];
                olen = olen + 1usize;
            } else {
                overflowed = true;
            }
            i = i + 1usize;
        }
    }
    Ok((out, olen, overflowed))
}

/// Streaming zero-allocation canonical decimal natural literal validator over a JSON string body
/// `bytes[rs..re]` (rejecting empty strings, non-ASCII digits, and leading zeroes like `"00"`/`"01"`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        rs <= re,
        re <= bytes@.len(),
    ensures
        match res {
            Ok(()) => true,
            Err(_) => true,
        }
))]
pub fn verify_json_nat_val_string(
    bytes: &[u8],
    rs: usize,
    re: usize,
) -> Result<(), OptionBDagCoreError> {
    let mut i: usize = rs;
    let mut count: usize = 0usize;
    let mut first_zero: bool = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rs <= i <= re,
            re <= bytes@.len(),
        decreases re - i,
    ))]
    while i < re {
        let b: u8 = if bytes[i] == 0x5cu8 {
            let (cp, ni) = decode_json_escape_step(&bytes[0usize..re], i)?;
            i = ni;
            if cp < 0x30u32 || cp > 0x39u32 {
                return Err(OptionBDagCoreError::InvalidNatLit);
            }
            cp as u8
        } else {
            let ch = bytes[i];
            i = i + 1usize;
            if ch < 0x30u8 || ch > 0x39u8 {
                return Err(OptionBDagCoreError::InvalidNatLit);
            }
            ch
        };
        if count == 0usize {
            first_zero = b == 0x30u8;
            count = 1usize;
        } else {
            if first_zero {
                return Err(OptionBDagCoreError::InvalidNatLit);
            }
            count = 2usize;
        }
    }
    if count == 0usize {
        return Err(OptionBDagCoreError::InvalidNatLit);
    }
    Ok(())
}

/// Scan a bounded JSON string starting after optional whitespace, returning `(raw_start, raw_end, next_pos)`
/// where `bytes[raw_start..raw_end]` is the body inside quotes and `next_pos == raw_end + 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((rs, re, nx)) => pos < nx && rs <= re && re < nx && nx <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn scan_json_string_inner_span(
    bytes: &[u8],
    pos: usize,
) -> Result<(usize, usize, usize), OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    let nx = match scan_json_string_literal_bounded(bytes, p, MAX_NOSTD_NDJSON_LINE_BYTES) {
        Ok(end) => end,
        Err(_) => return Err(OptionBDagCoreError::ParseInvalid),
    };
    Ok((p + 1usize, nx - 1usize, nx))
}

/// Scan a JSON object key string + `':'`, check duplicate-key hash against `seen[base..count]`,
/// append its hash, and return `(small_buf, small_len, overflowed, after_colon)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
        base <= *old(count),
        *old(count) <= OPTB_INLINE_KEY_CAP,
    ensures
        match res {
            Ok((_buf, klen, _ov, next)) => {
                klen <= 32usize
                    && pos < next
                    && next <= bytes@.len()
                    && *final(count) == *old(count) + 1usize
                    && *final(count) <= OPTB_INLINE_KEY_CAP
            },
            Err(_) => true,
        }
))]
fn scan_object_key_dedup(
    bytes: &[u8],
    pos: usize,
    seen: &mut [[u8; 32]; OPTB_INLINE_KEY_CAP],
    base: usize,
    count: &mut usize,
) -> Result<([u8; 32], usize, bool, usize), OptionBDagCoreError> {
    let (rs, re, after_str) = scan_json_string_inner_span(bytes, pos)?;
    let kh = hash_json_string_decoded(bytes, rs, re)?;
    if check_unique_key_not_present(&seen[base..*count], &kh).is_err() {
        return Err(OptionBDagCoreError::DuplicateKey);
    }
    if *count >= OPTB_INLINE_KEY_CAP {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    seen[*count] = kh;
    *count = *count + 1usize;
    let (kbuf, klen, kov) = decode_json_small_str_buf(bytes, rs, re)?;
    let after_colon = scan_json_expect_byte(bytes, after_str, 0x3au8)?;
    Ok((kbuf, klen, kov, after_colon))
}

/// Iterative zero-allocation RFC 8259 JSON value skipper with depth enforcement
/// (`<= MAX_NOSTD_JSON_DEPTH`) and duplicate-key rejection on every nested object.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok(next) => pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn skip_json_value_no_dup(
    bytes: &[u8],
    pos: usize,
    depth: usize,
) -> Result<usize, OptionBDagCoreError> {
    if depth > MAX_NOSTD_JSON_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut frames_kind = [0u8; 65];
    let mut frames_key_base = [0usize; 65];
    let mut seen_keys = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut sp: usize = 0usize;
    let mut cur: usize = pos;
    let mut expect_val: bool = true;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth <= MAX_NOSTD_JSON_DEPTH,
            pos <= cur <= bytes@.len(),
            sp <= 64usize,
            seen_len <= OPTB_INLINE_KEY_CAP,
            forall|k: int| 0 <= k < sp as int ==> #[trigger] frames_key_base[k] <= seen_len,
            forall|a: int, b: int| 0 <= a < b && b < sp as int ==> #[trigger] frames_key_base[a] <= #[trigger] frames_key_base[b],
            !expect_val ==> cur > pos,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        if expect_val {
            let p = skip_json_ws(bytes, cur);
            if p >= bytes.len() {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let b = bytes[p];
            if b == 0x7bu8 {
                if depth + sp >= MAX_NOSTD_JSON_DEPTH || sp >= 64usize {
                    return Err(OptionBDagCoreError::DepthExceeded);
                }
                let q = skip_json_ws(bytes, p + 1usize);
                if q < bytes.len() && bytes[q] == 0x7du8 {
                    cur = q + 1usize;
                    expect_val = false;
                } else {
                    frames_kind[sp] = 1u8;
                    frames_key_base[sp] = seen_len;
                    sp = sp + 1usize;
                    let (_kb, _kl, _kov, after_colon) = scan_object_key_dedup(
                        bytes,
                        q,
                        &mut seen_keys,
                        frames_key_base[sp - 1usize],
                        &mut seen_len,
                    )?;
                    cur = after_colon;
                    expect_val = true;
                }
            } else if b == 0x5bu8 {
                if depth + sp >= MAX_NOSTD_JSON_DEPTH || sp >= 64usize {
                    return Err(OptionBDagCoreError::DepthExceeded);
                }
                let q = skip_json_ws(bytes, p + 1usize);
                if q < bytes.len() && bytes[q] == 0x5du8 {
                    cur = q + 1usize;
                    expect_val = false;
                } else {
                    frames_kind[sp] = 2u8;
                    frames_key_base[sp] = seen_len;
                    sp = sp + 1usize;
                    cur = q;
                    expect_val = true;
                }
            } else if b == 0x22u8 {
                let (rs, re, nx) = scan_json_string_inner_span(bytes, p)?;
                let _ = hash_json_string_decoded(bytes, rs, re)?;
                cur = nx;
                expect_val = false;
            } else if b == 0x74u8 || b == 0x66u8 {
                let (_bv, nx) = scan_json_bool(bytes, p)?;
                cur = nx;
                expect_val = false;
            } else if b == 0x6eu8 {
                let nx = scan_json_null(bytes, p)?;
                cur = nx;
                expect_val = false;
            } else if b == 0x2du8 || (b >= 0x30u8 && b <= 0x39u8) {
                let nx = scan_json_number_any(bytes, p)?;
                cur = nx;
                expect_val = false;
            } else {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
        } else {
            if sp == 0usize {
                return Ok(cur);
            }
            let top = sp - 1usize;
            let close_b: u8 = if frames_kind[top] == 1u8 { 0x7du8 } else { 0x5du8 };
            let (has_more, nx) = scan_json_container_next(bytes, cur, close_b)?;
            if has_more {
                if frames_kind[top] == 1u8 {
                    let (_kb, _kl, _kov, after_colon) = scan_object_key_dedup(
                        bytes,
                        nx,
                        &mut seen_keys,
                        frames_key_base[top],
                        &mut seen_len,
                    )?;
                    cur = after_colon;
                } else {
                    cur = nx;
                }
                expect_val = true;
            } else {
                seen_len = frames_key_base[top];
                sp = top;
                cur = nx;
                expect_val = false;
            }
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse a strict 2-element `[u64, u64]` JSON array at `bytes[pos..]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_a, _b, next)) => pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_u64_pair(
    bytes: &[u8],
    pos: usize,
    depth: usize,
) -> Result<(u64, u64, usize), OptionBDagCoreError> {
    let (empty, p0) = scan_json_container_open(bytes, pos, 0x5bu8, 0x5du8, depth)?;
    if empty {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (a, p1) = scan_json_u64(bytes, p0)?;
    let (more1, p2) = scan_json_container_next(bytes, p1, 0x5du8)?;
    if !more1 {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (b, p3) = scan_json_u64(bytes, p2)?;
    let (more2, p4) = scan_json_container_next(bytes, p3, 0x5du8)?;
    if more2 {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    Ok((a, b, p4))
}

/// Parse `{"format":{"version":"..."}}` (the value of top-level `"meta"`), rejecting
/// duplicate keys everywhere (including skipped sibling objects like `"lean"` / `"exporter"`),
/// validating the version string via `parse_export_meta_format_version`, and returning
/// `(version_raw_start, version_raw_end, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((vs, ve, next)) => pos < next && vs <= ve && ve <= bytes@.len() && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_meta_version_span(
    bytes: &[u8],
    pos: usize,
) -> Result<(usize, usize, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, 1usize)?;
    if empty {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut found_ver: bool = false;
    let mut ver_s: usize = 0usize;
    let mut ver_e: usize = 0usize;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            found_ver ==> (ver_s <= ver_e && ver_e <= bytes@.len()),
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, val_pos) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x66u8, 0x6fu8, 0x72u8, 0x6du8, 0x61u8, 0x74u8]) {
            let (fempty, mut fcur) =
                scan_json_container_open(bytes, val_pos, 0x7bu8, 0x7du8, 2usize)?;
            if fempty {
                cur = fcur;
            } else {
                let mut fseen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
                let mut fseen_len: usize = 0usize;
                let mut ffuel: usize = (bytes.len() - val_pos) + 1usize;
                let mut fdone: bool = false;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        pos < fcur <= bytes@.len(),
                        fseen_len <= OPTB_INLINE_KEY_CAP,
                        found_ver ==> (ver_s <= ver_e && ver_e <= bytes@.len()),
                    decreases ffuel,
                ))]
                while !fdone && ffuel > 0usize {
                    ffuel = ffuel - 1usize;
                    let (fkb, fkl, fkov, fvp) =
                        scan_object_key_dedup(bytes, fcur, &mut fseen, 0usize, &mut fseen_len)?;
                    let next_f = if !fkov
                        && optb_bytes_eq(
                            &fkb[0usize..fkl],
                            &[0x76u8, 0x65u8, 0x72u8, 0x73u8, 0x69u8, 0x6fu8, 0x6eu8],
                        ) {
                        let (rs, re, nx) = scan_json_string_inner_span(bytes, fvp)?;
                        let (vb, vl, vov) = decode_json_small_str_buf(bytes, rs, re)?;
                        if vov {
                            return Err(OptionBDagCoreError::InvalidFormatVersion);
                        }
                        let _ = parse_export_meta_format_version(&vb[0usize..vl])?;
                        found_ver = true;
                        ver_s = rs;
                        ver_e = re;
                        nx
                    } else {
                        skip_json_value_no_dup(bytes, fvp, 3usize)?
                    };
                    let (fmore, fnx) = scan_json_container_next(bytes, next_f, 0x7du8)?;
                    fcur = fnx;
                    if !fmore {
                        fdone = true;
                    }
                }
                if !fdone {
                    return Err(OptionBDagCoreError::ParseInvalid);
                }
                cur = fcur;
            }
        } else {
            cur = skip_json_value_no_dup(bytes, val_pos, 2usize)?;
        }
        let (more, nx) = scan_json_container_next(bytes, cur, 0x7du8)?;
        cur = nx;
        if !more {
            if !found_ver {
                return Err(OptionBDagCoreError::MissingRequiredField);
            }
            return Ok((ver_s, ver_e, cur));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse `{"pre": u64, "str": "..."}` with duplicate-key rejection, returning
/// `(pre, str_quote_start, str_after_close, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_pre, qs, qe, next)) => pos < next && qs < qe && qe <= bytes@.len() && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_name_str_obj(
    bytes: &[u8],
    pos: usize,
) -> Result<(u64, usize, usize, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, 1usize)?;
    if empty {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut pre: Option<u64> = None;
    let mut has_str: bool = false;
    let mut qs: usize = 0usize;
    let mut qe: usize = 0usize;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            has_str ==> (qs < qe && qe <= bytes@.len()),
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x70u8, 0x72u8, 0x65u8]) {
            let (v, nx) = scan_json_u64(bytes, vp)?;
            pre = Some(v);
            nx
        } else if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x73u8, 0x74u8, 0x72u8]) {
            let sp = skip_json_ws(bytes, vp);
            let (_rs, _re, nx) = scan_json_string_inner_span(bytes, sp)?;
            has_str = true;
            qs = sp;
            qe = nx;
            nx
        } else {
            skip_json_value_no_dup(bytes, vp, 2usize)?
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            if !has_str {
                return Err(OptionBDagCoreError::MissingRequiredField);
            }
            let Some(pv) = pre else {
                return Err(OptionBDagCoreError::MissingRequiredField);
            };
            return Ok((pv, qs, qe, cur));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse `{"name": u64, "us": [...]}` with duplicate-key rejection, returning
/// `(name_id, us_arr_start, us_arr_end, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_nm, us_s, us_e, next)) => pos < next && us_s < us_e && us_e <= bytes@.len() && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_const_obj_spans(
    bytes: &[u8],
    pos: usize,
) -> Result<(u64, usize, usize, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, 1usize)?;
    if empty {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut nm: Option<u64> = None;
    let mut has_us: bool = false;
    let mut us_s: usize = 0usize;
    let mut us_e: usize = 0usize;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            has_us ==> (us_s < us_e && us_e <= bytes@.len()),
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x6eu8, 0x61u8, 0x6du8, 0x65u8]) {
            let (v, nx) = scan_json_u64(bytes, vp)?;
            nm = Some(v);
            nx
        } else if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x75u8, 0x73u8]) {
            let sp = skip_json_ws(bytes, vp);
            if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let nx = skip_json_value_no_dup(bytes, sp, 2usize)?;
            has_us = true;
            us_s = sp;
            us_e = nx;
            nx
        } else {
            skip_json_value_no_dup(bytes, vp, 2usize)?
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            if !has_us {
                return Err(OptionBDagCoreError::MissingRequiredField);
            }
            let Some(nv) = nm else {
                return Err(OptionBDagCoreError::MissingRequiredField);
            };
            return Ok((nv, us_s, us_e, cur));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse an object requiring 1, 2, or 3 `u64` fields (`k1`, optional `k2`, optional `k3`)
/// with duplicate-key rejection and strict skipping of unknown fields.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
        1usize <= req_count && req_count <= 3usize,
    ensures
        match res {
            Ok((_vals, next)) => pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_req_u64s_1_to_3(
    bytes: &[u8],
    pos: usize,
    depth: usize,
    req_count: usize,
    k1: &[u8],
    k2: &[u8],
    k3: &[u8],
) -> Result<([u64; 3], usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, depth)?;
    if empty {
        return Err(OptionBDagCoreError::MissingRequiredField);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut vs: [Option<u64>; 3] = [None, None, None];
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth <= MAX_NOSTD_JSON_DEPTH,
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if !kov && optb_bytes_eq(&kb[0usize..kl], k1) {
            let (v, nx) = scan_json_u64(bytes, vp)?;
            vs[0] = Some(v);
            nx
        } else if !kov && req_count >= 2usize && optb_bytes_eq(&kb[0usize..kl], k2) {
            let (v, nx) = scan_json_u64(bytes, vp)?;
            vs[1] = Some(v);
            nx
        } else if !kov && req_count >= 3usize && optb_bytes_eq(&kb[0usize..kl], k3) {
            let (v, nx) = scan_json_u64(bytes, vp)?;
            vs[2] = Some(v);
            nx
        } else {
            skip_json_value_no_dup(bytes, vp, depth + 1usize)?
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            let Some(v0) = vs[0] else {
                return Err(OptionBDagCoreError::MissingRequiredField);
            };
            let v1 = if req_count >= 2usize {
                match vs[1] {
                    Some(v) => v,
                    None => return Err(OptionBDagCoreError::MissingRequiredField),
                }
            } else {
                0u64
            };
            let v2 = if req_count >= 3usize {
                match vs[2] {
                    Some(v) => v,
                    None => return Err(OptionBDagCoreError::MissingRequiredField),
                }
            } else {
                0u64
            };
            return Ok(([v0, v1, v2], cur));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse a `hints` field value (`"abbrev"`, `"opaque"`, or `{"regular": u32}`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_h, next)) => pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_hints_value(
    bytes: &[u8],
    pos: usize,
    depth: usize,
) -> Result<(ReducibilityHint, usize), OptionBDagCoreError> {
    let p = skip_json_ws(bytes, pos);
    if p >= bytes.len() {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if bytes[p] == 0x22u8 {
        let (rs, re, nx) = scan_json_string_inner_span(bytes, p)?;
        let (sb, sl, sov) = decode_json_small_str_buf(bytes, rs, re)?;
        if sov {
            return Err(OptionBDagCoreError::InvalidReducibilityHint);
        }
        let h = parse_reducibility_hint_str(&sb[0usize..sl])?;
        return Ok((h, nx));
    }
    if bytes[p] == 0x7bu8 {
        let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
            bytes,
            p,
            depth,
            1usize,
            &[0x72u8, 0x65u8, 0x67u8, 0x75u8, 0x6cu8, 0x61u8, 0x72u8],
            &[],
            &[],
        )?;
        if vs[0] > 0xffff_ffffu64 {
            return Err(OptionBDagCoreError::InvalidReducibilityHint);
        }
        return Ok((ReducibilityHint::Regular(vs[0] as u32), nx));
    }
    Err(OptionBDagCoreError::InvalidReducibilityHint)
}

/// Parse a `lam`, `forallE`, or `letE` JSON object with duplicate-key rejection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((b, next)) => b.binder_info_tag <= 3u8 && pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_binder_obj(
    bytes: &[u8],
    pos: usize,
    is_let: bool,
) -> Result<(ParsedBinderObj, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, 1usize)?;
    if empty {
        return Err(OptionBDagCoreError::MissingRequiredField);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut u: [Option<u64>; 4] = [None, None, None, None];
    let mut bi: u8 = 0u8;
    let mut nondep: bool = false;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            bi <= 3u8,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if kov {
            skip_json_value_no_dup(bytes, vp, 2usize)?
        } else {
            match classify_binder_field_key(&kb[0usize..kl]) {
                BinderFieldKey::IdSlot(idx) => {
                    let (v, nx) = scan_json_u64(bytes, vp)?;
                    u[idx] = Some(v);
                    nx
                }
                BinderFieldKey::BinderInfo => {
                    let (rs, re, nx) = scan_json_string_inner_span(bytes, vp)?;
                    let (sb, sl, sov) = decode_json_small_str_buf(bytes, rs, re)?;
                    if sov {
                        return Err(OptionBDagCoreError::InvalidBinderInfo);
                    }
                    bi = parse_binder_info_tag(&sb[0usize..sl])?;
                    nx
                }
                BinderFieldKey::Nondep => {
                    let (bv, nx) = scan_json_bool(bytes, vp)?;
                    nondep = bv;
                    nx
                }
                BinderFieldKey::Unknown => skip_json_value_no_dup(bytes, vp, 2usize)?,
            }
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            let Some(ty) = u[1] else {
                return Err(OptionBDagCoreError::MissingRequiredField);
            };
            let Some(body) = u[3] else {
                return Err(OptionBDagCoreError::MissingRequiredField);
            };
            if is_let && u[2].is_none() {
                return Err(OptionBDagCoreError::MissingRequiredField);
            }
            return Ok((
                ParsedBinderObj {
                    name: u[0],
                    ty,
                    val: u[2],
                    body,
                    binder_info_tag: bi,
                    nondep,
                },
                cur,
            ));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse one scalar field of a declaration JSON object into `ParsedDeclScalars`,
/// returning `DeclScalarStep::Consumed` or signalling array/rules/skip to caller.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((DeclScalarStep::Consumed, next)) => pos < next && next <= bytes@.len(),
            Ok((DeclScalarStep::NeedVec(i), next)) => i < 3usize && next == pos,
            Ok((DeclScalarStep::NeedRules, next)) => next == pos,
            Ok((DeclScalarStep::NeedSkip, next)) => next == pos,
            Err(_) => true,
        }
))]
pub fn parse_ndjson_decl_scalar_field(
    s: &mut ParsedDeclScalars,
    bytes: &[u8],
    pos: usize,
    key: &[u8],
    depth: usize,
) -> Result<(DeclScalarStep, usize), OptionBDagCoreError> {
    match classify_decl_field_key(key) {
        DeclFieldKey::IdSlot(i) => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            s.ids[i] = Some(v);
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::NumSlot(i) => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            s.nums[i] = v;
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::BoolSlot(i) => {
            let (v, nx) = scan_json_bool(bytes, pos)?;
            s.bools[i] = v;
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::VecSlot(i) => Ok((DeclScalarStep::NeedVec(i), pos)),
        DeclFieldKey::Safety => {
            let (rs, re, nx) = scan_json_string_inner_span(bytes, pos)?;
            let (sb, sl, sov) = decode_json_small_str_buf(bytes, rs, re)?;
            s.safety_safe = !sov && optb_bytes_eq(&sb[0usize..sl], &[0x73u8, 0x61u8, 0x66u8, 0x65u8]);
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::Hints => {
            if depth >= MAX_NOSTD_JSON_DEPTH {
                return Err(OptionBDagCoreError::DepthExceeded);
            }
            let (h, nx) = parse_ndjson_hints_value(bytes, pos, depth + 1usize)?;
            s.hints = Some(h);
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::Kind => {
            let (rs, re, nx) = scan_json_string_inner_span(bytes, pos)?;
            let (sb, sl, sov) = decode_json_small_str_buf(bytes, rs, re)?;
            if sov {
                return Err(OptionBDagCoreError::InvalidQuotKind);
            }
            let Some(qk) = parse_quot_kind_bytes(&sb[0usize..sl]) else {
                return Err(OptionBDagCoreError::InvalidQuotKind);
            };
            s.quot_kind = Some(qk);
            Ok((DeclScalarStep::Consumed, nx))
        }
        DeclFieldKey::Rules => Ok((DeclScalarStep::NeedRules, pos)),
        DeclFieldKey::Unknown => Ok((DeclScalarStep::NeedSkip, pos)),
    }
}

/// Parse a `rules` element `{"ctor": u64, "nfields": u64, "rhs": u64}` with duplicate-key rejection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((_c, _nf, _rhs, next)) => pos < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn parse_ndjson_rec_rule_obj(
    bytes: &[u8],
    pos: usize,
    depth: usize,
) -> Result<(u64, u64, u64, usize), OptionBDagCoreError> {
    let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
        bytes,
        pos,
        depth,
        3usize,
        &[0x63u8, 0x74u8, 0x6fu8, 0x72u8],
        &[0x6eu8, 0x66u8, 0x69u8, 0x65u8, 0x6cu8, 0x64u8, 0x73u8],
        &[0x72u8, 0x68u8, 0x73u8],
    )?;
    Ok((vs[0], vs[1], vs[2], nx))
}

/// Parse any of the 13 scalar/fixed-object NDJSON node values (`bvar`, `sort`, `app`, `mdata`,
/// `proj`, `num`, `succ`, `max`, `imax`, `param`, `lam`, `forallE`, `letE`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((node, next)) => {
                pos < next
                    && next <= bytes@.len()
                    && match node {
                        ParsedSimpleNode::Lam(b) => b.binder_info_tag <= 3u8,
                        ParsedSimpleNode::ForallE(b) => b.binder_info_tag <= 3u8,
                        ParsedSimpleNode::LetE(b) => b.binder_info_tag <= 3u8,
                        _ => true,
                    }
            },
            Err(_) => true,
        }
))]
pub fn parse_ndjson_simple_node(
    top: NdjsonTopKey,
    bytes: &[u8],
    pos: usize,
) -> Result<(ParsedSimpleNode, usize), OptionBDagCoreError> {
    match top {
        NdjsonTopKey::ExprBVar => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            Ok((ParsedSimpleNode::BVar(v), nx))
        }
        NdjsonTopKey::ExprSort => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            Ok((ParsedSimpleNode::Sort(v), nx))
        }
        NdjsonTopKey::ExprApp => {
            let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
                bytes,
                pos,
                1usize,
                2usize,
                &[0x66u8, 0x6eu8],
                &[0x61u8, 0x72u8, 0x67u8],
                &[],
            )?;
            Ok((ParsedSimpleNode::App(vs[0], vs[1]), nx))
        }
        NdjsonTopKey::ExprMData => {
            let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
                bytes,
                pos,
                1usize,
                1usize,
                &[0x65u8, 0x78u8, 0x70u8, 0x72u8],
                &[],
                &[],
            )?;
            Ok((ParsedSimpleNode::MData(vs[0]), nx))
        }
        NdjsonTopKey::ExprProj => {
            let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
                bytes,
                pos,
                1usize,
                3usize,
                &[0x74u8, 0x79u8, 0x70u8, 0x65u8, 0x4eu8, 0x61u8, 0x6du8, 0x65u8],
                &[0x69u8, 0x64u8, 0x78u8],
                &[0x73u8, 0x74u8, 0x72u8, 0x75u8, 0x63u8, 0x74u8],
            )?;
            Ok((ParsedSimpleNode::Proj(vs[0], vs[1], vs[2]), nx))
        }
        NdjsonTopKey::NameNum => {
            let (vs, nx) = parse_ndjson_req_u64s_1_to_3(
                bytes,
                pos,
                1usize,
                2usize,
                &[0x70u8, 0x72u8, 0x65u8],
                &[0x69u8],
                &[],
            )?;
            Ok((ParsedSimpleNode::NameNum(vs[0], vs[1]), nx))
        }
        NdjsonTopKey::LevelSucc => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            Ok((ParsedSimpleNode::LevelSucc(v), nx))
        }
        NdjsonTopKey::LevelMax => {
            let (a, b, nx) = parse_ndjson_u64_pair(bytes, pos, 1usize)?;
            Ok((ParsedSimpleNode::LevelMax(a, b), nx))
        }
        NdjsonTopKey::LevelIMax => {
            let (a, b, nx) = parse_ndjson_u64_pair(bytes, pos, 1usize)?;
            Ok((ParsedSimpleNode::LevelIMax(a, b), nx))
        }
        NdjsonTopKey::LevelParam => {
            let (v, nx) = scan_json_u64(bytes, pos)?;
            Ok((ParsedSimpleNode::LevelParam(v), nx))
        }
        NdjsonTopKey::ExprLam => {
            let (b, nx) = parse_ndjson_binder_obj(bytes, pos, false)?;
            Ok((ParsedSimpleNode::Lam(b), nx))
        }
        NdjsonTopKey::ExprForallE => {
            let (b, nx) = parse_ndjson_binder_obj(bytes, pos, false)?;
            Ok((ParsedSimpleNode::ForallE(b), nx))
        }
        NdjsonTopKey::ExprLetE => {
            let (b, nx) = parse_ndjson_binder_obj(bytes, pos, true)?;
            Ok((ParsedSimpleNode::LetE(b), nx))
        }
        _ => Err(OptionBDagCoreError::InvalidRecordTag),
    }
}

/// Compact POD wrapper over [`verify_export_dag_decl_admission`] for parsed declaration scalars.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_export_dag_decl_admitted(
            kind,
            s.bools[0],
            s.safety_safe,
            has_name,
            s.ids[1].is_some(),
            has_val,
            s.quot_kind.is_some(),
            s.ids[3].is_some(),
            already_declared,
            level_params@,
            false,
        ),
))]
pub fn verify_decl_scalars_admission(
    kind: ExportDeclKind,
    s: &ParsedDeclScalars,
    has_name: bool,
    has_val: bool,
    already_declared: bool,
    level_params: &[u32],
) -> Result<VerifiedExportDagDeclWitness, OptionBDagCoreError> {
    verify_export_dag_decl_admission(
        kind,
        s.bools[0],
        s.safety_safe,
        has_name,
        s.ids[1].is_some(),
        has_val,
        s.quot_kind.is_some(),
        s.ids[3].is_some(),
        already_declared,
        level_params,
        false,
    )
}

// ============================================================================
// Section 7: Full `#![no_std]` Framed NDJSON Record, Decl, Inductive & Detail Helpers
// ============================================================================

/// Decoded `#![no_std]` declaration JSON object (scalars + optional array byte spans).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedDeclObj {
    pub scalars: ParsedDeclScalars,
    pub lp_span: Option<(usize, usize)>,
    pub all_span: Option<(usize, usize)>,
    pub ctors_span: Option<(usize, usize)>,
    pub rules_span: Option<(usize, usize)>,
}

/// Decoded `#![no_std]` `"inductive"` record: either a mutual block or a flat single `Ind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsedInductiveObj {
    Block {
        is_unsafe: bool,
        types_span: Option<(usize, usize)>,
        ctors_span: Option<(usize, usize)>,
        recs_span: Option<(usize, usize)>,
    },
    Flat(ParsedDeclObj),
}

/// Decoded `#![no_std]` raw universe-level payload prior to name resolution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawParsedLevel {
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

/// Decoded `#![no_std]` raw expression payload prior to name/array resolution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawParsedExpr {
    BVar(u64),
    Sort(u64),
    Const(u64, usize, usize),
    App(u64, u64),
    MData(u64),
    Proj(u64, u64, u64),
    Binder(u8, ParsedBinderObj),
    Lit(bool, usize, usize),
}

/// Decoded `#![no_std]` top-level framed NDJSON object record (6 closed variants).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsedNdjsonRecord {
    Meta(usize, usize),
    Name(u64, u64, Option<(usize, usize)>, u64),
    Level(u64, RawParsedLevel),
    Expr(u64, RawParsedExpr),
    Decl(ExportDeclKind, ParsedDeclObj),
    IndBlock(bool, [Option<(usize, usize)>; 3]),
}

/// Parse an entire Lean 4 `lean4export` declaration JSON object `{...}` in `#![no_std]`
/// with duplicate-key rejection, returning scalars and exact byte spans of array fields.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((d, next)) => {
                pos < next
                    && next <= bytes@.len()
                    && (match d.lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match d.all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match d.ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match d.rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
            },
            Err(_) => true,
        }
))]
pub fn parse_ndjson_decl_obj(
    bytes: &[u8],
    pos: usize,
    depth: usize,
) -> Result<(ParsedDeclObj, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    if depth >= MAX_NOSTD_JSON_DEPTH {
        return Err(OptionBDagCoreError::DepthExceeded);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, depth)?;
    let mut scalars = ParsedDeclScalars::empty();
    let mut lp_span: Option<(usize, usize)> = None;
    let mut all_span: Option<(usize, usize)> = None;
    let mut ctors_span: Option<(usize, usize)> = None;
    let mut rules_span: Option<(usize, usize)> = None;
    if empty {
        return Ok((
            ParsedDeclObj {
                scalars,
                lp_span,
                all_span,
                ctors_span,
                rules_span,
            },
            cur,
        ));
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth < MAX_NOSTD_JSON_DEPTH,
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            match lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if kov {
            skip_json_value_no_dup(bytes, vp, depth + 1usize)?
        } else {
            let (step, nx) =
                parse_ndjson_decl_scalar_field(&mut scalars, bytes, vp, &kb[0usize..kl], depth)?;
            match step {
                DeclScalarStep::Consumed => nx,
                DeclScalarStep::NeedVec(slot) => {
                    let sp = skip_json_ws(bytes, vp);
                    if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let end = skip_json_value_no_dup(bytes, sp, depth + 1usize)?;
                    if slot == 0usize {
                        lp_span = Some((sp, end));
                    } else if slot == 1usize {
                        all_span = Some((sp, end));
                    } else {
                        ctors_span = Some((sp, end));
                    }
                    end
                }
                DeclScalarStep::NeedRules => {
                    let sp = skip_json_ws(bytes, vp);
                    if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let end = skip_json_value_no_dup(bytes, sp, depth + 1usize)?;
                    rules_span = Some((sp, end));
                    end
                }
                DeclScalarStep::NeedSkip => skip_json_value_no_dup(bytes, vp, depth + 1usize)?,
            }
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            return Ok((
                ParsedDeclObj {
                    scalars,
                    lp_span,
                    all_span,
                    ctors_span,
                    rules_span,
                },
                cur,
            ));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Check whether a JSON array byte slice `[...]` starts with an object `'{'` element
/// (distinguishing block `"ctors": [{...}]` from flat `"ctors": [1, 2]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        arr_start < arr_end,
        arr_end <= bytes@.len(),
        bytes@[arr_start as int] == 0x5bu8,
))]
fn json_array_first_elem_is_object(bytes: &[u8], arr_start: usize, arr_end: usize) -> bool {
    let p = skip_json_ws(&bytes[0usize..arr_end], arr_start + 1usize);
    p < arr_end && bytes[p] == 0x7bu8
}

/// Parse an `"inductive"` NDJSON object value `{...}` into either `ParsedInductiveObj::Block`
/// or `ParsedInductiveObj::Flat` with full duplicate-key rejection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= bytes@.len(),
    ensures
        match res {
            Ok((ind, next)) => {
                pos < next
                    && next <= bytes@.len()
                    && match ind {
                        ParsedInductiveObj::Block { is_unsafe: _, types_span, ctors_span, recs_span } =>
                            (match types_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                            && (match ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                            && (match recs_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
                        ParsedInductiveObj::Flat(d) =>
                            (match d.lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                            && (match d.all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                            && (match d.ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                            && (match d.rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
                    }
            },
            Err(_) => true,
        }
))]
pub fn parse_ndjson_inductive_obj(
    bytes: &[u8],
    pos: usize,
) -> Result<(ParsedInductiveObj, usize), OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, pos, 0x7bu8, 0x7du8, 1usize)?;
    if empty {
        return Err(OptionBDagCoreError::MissingRequiredField);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut scalars = ParsedDeclScalars::empty();
    let mut lp_span: Option<(usize, usize)> = None;
    let mut all_span: Option<(usize, usize)> = None;
    let mut ctors_span: Option<(usize, usize)> = None;
    let mut rules_span: Option<(usize, usize)> = None;
    let mut types_span: Option<(usize, usize)> = None;
    let mut recs_span: Option<(usize, usize)> = None;
    let mut is_block: bool = false;
    let mut fuel: usize = (bytes.len() - pos) + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            match lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match types_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
            match recs_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true },
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        let next_v = if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x74u8, 0x79u8, 0x70u8, 0x65u8, 0x73u8]) {
            let sp = skip_json_ws(bytes, vp);
            if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let end = skip_json_value_no_dup(bytes, sp, 2usize)?;
            if json_array_first_elem_is_object(bytes, sp, end) {
                is_block = true;
            }
            types_span = Some((sp, end));
            end
        } else if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x72u8, 0x65u8, 0x63u8, 0x73u8]) {
            let sp = skip_json_ws(bytes, vp);
            if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let end = skip_json_value_no_dup(bytes, sp, 2usize)?;
            if json_array_first_elem_is_object(bytes, sp, end) {
                is_block = true;
            }
            recs_span = Some((sp, end));
            end
        } else if !kov && optb_bytes_eq(&kb[0usize..kl], &[0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x73u8]) {
            let sp = skip_json_ws(bytes, vp);
            if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                return Err(OptionBDagCoreError::ParseInvalid);
            }
            let end = skip_json_value_no_dup(bytes, sp, 2usize)?;
            if json_array_first_elem_is_object(bytes, sp, end) {
                is_block = true;
            }
            ctors_span = Some((sp, end));
            end
        } else if kov {
            skip_json_value_no_dup(bytes, vp, 2usize)?
        } else {
            let (step, nx) =
                parse_ndjson_decl_scalar_field(&mut scalars, bytes, vp, &kb[0usize..kl], 1usize)?;
            match step {
                DeclScalarStep::Consumed => nx,
                DeclScalarStep::NeedVec(slot) => {
                    let sp = skip_json_ws(bytes, vp);
                    if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let end = skip_json_value_no_dup(bytes, sp, 2usize)?;
                    if slot == 0usize {
                        lp_span = Some((sp, end));
                    } else if slot == 1usize {
                        all_span = Some((sp, end));
                    } else {
                        ctors_span = Some((sp, end));
                    }
                    end
                }
                DeclScalarStep::NeedRules => {
                    let sp = skip_json_ws(bytes, vp);
                    if sp >= bytes.len() || bytes[sp] != 0x5bu8 {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    }
                    let end = skip_json_value_no_dup(bytes, sp, 2usize)?;
                    rules_span = Some((sp, end));
                    end
                }
                DeclScalarStep::NeedSkip => skip_json_value_no_dup(bytes, vp, 2usize)?,
            }
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            if is_block || types_span.is_some() || recs_span.is_some() {
                if is_block {
                    return Ok((
                        ParsedInductiveObj::Block {
                            is_unsafe: scalars.bools[0],
                            types_span,
                            ctors_span,
                            recs_span,
                        },
                        cur,
                    ));
                }
            }
            return Ok((
                ParsedInductiveObj::Flat(ParsedDeclObj {
                    scalars,
                    lp_span,
                    all_span,
                    ctors_span,
                    rules_span,
                }),
                cur,
            ));
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Parse an entire framed NDJSON top-level object `bytes` (already trimmed to `{...}`)
/// in `#![no_std]` with duplicate-key rejection, EOF check, and slot arity proof!
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(rec) => match rec {
                ParsedNdjsonRecord::Meta(ver_qs, ver_qe) => ver_qs < ver_qe && ver_qe <= bytes@.len(),
                ParsedNdjsonRecord::Name(_id, _pre, opt_sp, _val) => match opt_sp {
                    Some((qs, qe)) => qs < qe && qe <= bytes@.len(),
                    None => true,
                },
                ParsedNdjsonRecord::Level(_id, _lv) => true,
                ParsedNdjsonRecord::Expr(_id, re) => match re {
                    RawParsedExpr::Const(_name, us_s, us_e) => us_s < us_e && us_e <= bytes@.len(),
                    RawParsedExpr::Lit(_is_str, qs, qe) => qs < qe && qe <= bytes@.len(),
                    RawParsedExpr::Binder(bk, b) => bk <= 2u8 && b.binder_info_tag <= 3u8,
                    _ => true,
                },
                ParsedNdjsonRecord::Decl(_kind, obj) =>
                    (match obj.lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
                ParsedNdjsonRecord::IndBlock(_is_unsafe, spans) =>
                    (match spans[0] { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match spans[1] { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match spans[2] { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
            },
            Err(_) => true,
        }
))]
pub fn parse_ndjson_framed_object(
    bytes: &[u8],
) -> Result<ParsedNdjsonRecord, OptionBDagCoreError> {
    if bytes.len() > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let (empty, mut cur) = scan_json_container_open(bytes, 0usize, 0x7bu8, 0x7du8, 0usize)?;
    if empty {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let mut seen = [[0u8; 32]; OPTB_INLINE_KEY_CAP];
    let mut seen_len: usize = 0usize;
    let mut key_count: usize = 0usize;
    let mut has_head: bool = false;
    let mut id_in: Option<u64> = None;
    let mut id_il: Option<u64> = None;
    let mut id_ie: Option<u64> = None;
    let mut head_rec: Option<ParsedNdjsonRecord> = None;
    let mut payload_tag: u8 = 0u8;
    let mut simple_node: Option<ParsedSimpleNode> = None;
    let mut str_pre: u64 = 0u64;
    let mut str_qs: usize = 0usize;
    let mut str_qe: usize = 0usize;
    let mut const_nm: u64 = 0u64;
    let mut const_us_s: usize = 0usize;
    let mut const_us_e: usize = 0usize;
    let mut fuel: usize = bytes.len() + 1usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cur <= bytes@.len(),
            seen_len <= OPTB_INLINE_KEY_CAP,
            key_count <= seen_len,
            (payload_tag == 1u8 || payload_tag == 3u8 || payload_tag == 4u8)
                ==> (str_qs < str_qe && str_qe <= bytes@.len()),
            (payload_tag == 2u8) ==> (const_us_s < const_us_e && const_us_e <= bytes@.len()),
            match simple_node {
                Some(ParsedSimpleNode::Lam(b)) => b.binder_info_tag <= 3u8,
                Some(ParsedSimpleNode::ForallE(b)) => b.binder_info_tag <= 3u8,
                Some(ParsedSimpleNode::LetE(b)) => b.binder_info_tag <= 3u8,
                _ => true,
            },
            match head_rec {
                Some(ParsedNdjsonRecord::Meta(ver_qs, ver_qe)) => ver_qs < ver_qe && ver_qe <= bytes@.len(),
                Some(ParsedNdjsonRecord::Decl(_kind, obj)) =>
                    (match obj.lp_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.all_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.ctors_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match obj.rules_span { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
                Some(ParsedNdjsonRecord::IndBlock(_is_unsafe, spans)) =>
                    (match spans[0] { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match spans[1] { Some((s, e)) => s < e && e <= bytes@.len(), None => true })
                    && (match spans[2] { Some((s, e)) => s < e && e <= bytes@.len(), None => true }),
                Some(_) => false,
                None => true,
            },
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        let (kb, kl, kov, vp) =
            scan_object_key_dedup(bytes, cur, &mut seen, 0usize, &mut seen_len)?;
        if kov {
            return Err(OptionBDagCoreError::InvalidRecordTag);
        }
        key_count = key_count + 1usize;
        let topk = classify_ndjson_top_key(&kb[0usize..kl])?;
        let next_v = match topk {
            NdjsonTopKey::IdName => {
                let (v, nx) = scan_json_u64(bytes, vp)?;
                id_in = Some(v);
                nx
            }
            NdjsonTopKey::IdLevel => {
                let (v, nx) = scan_json_u64(bytes, vp)?;
                id_il = Some(v);
                nx
            }
            NdjsonTopKey::IdExpr => {
                let (v, nx) = scan_json_u64(bytes, vp)?;
                id_ie = Some(v);
                nx
            }
            NdjsonTopKey::Meta => {
                has_head = true;
                let (vs, ve, nx) = parse_ndjson_meta_version_span(bytes, vp)?;
                if vs == 0usize || ve >= bytes.len() {
                    return Err(OptionBDagCoreError::ParseInvalid);
                }
                head_rec = Some(ParsedNdjsonRecord::Meta(vs - 1usize, ve + 1usize));
                nx
            }
            NdjsonTopKey::Decl(dk) => {
                has_head = true;
                let (obj, nx) = parse_ndjson_decl_obj(bytes, vp, 1usize)?;
                head_rec = Some(ParsedNdjsonRecord::Decl(dk, obj));
                nx
            }
            NdjsonTopKey::Inductive => {
                has_head = true;
                let (ind, nx) = parse_ndjson_inductive_obj(bytes, vp)?;
                head_rec = Some(match ind {
                    ParsedInductiveObj::Block {
                        is_unsafe,
                        types_span,
                        ctors_span,
                        recs_span,
                    } => ParsedNdjsonRecord::IndBlock(is_unsafe, [types_span, ctors_span, recs_span]),
                    ParsedInductiveObj::Flat(obj) => {
                        ParsedNdjsonRecord::Decl(ExportDeclKind::Ind, obj)
                    }
                });
                nx
            }
            NdjsonTopKey::NameStr => {
                let (pre, qs, qe, nx) = parse_ndjson_name_str_obj(bytes, vp)?;
                str_pre = pre;
                str_qs = qs;
                str_qe = qe;
                payload_tag = 1u8;
                nx
            }
            NdjsonTopKey::ExprConst => {
                let (nm, us_s, us_e, nx) = parse_ndjson_const_obj_spans(bytes, vp)?;
                const_nm = nm;
                const_us_s = us_s;
                const_us_e = us_e;
                payload_tag = 2u8;
                nx
            }
            NdjsonTopKey::ExprNatVal => {
                let sp = skip_json_ws(bytes, vp);
                let (rs, re, nx) = scan_json_string_inner_span(bytes, sp)?;
                verify_json_nat_val_string(bytes, rs, re)?;
                str_qs = sp;
                str_qe = nx;
                payload_tag = 3u8;
                nx
            }
            NdjsonTopKey::ExprStrVal => {
                let sp = skip_json_ws(bytes, vp);
                let (_rs, _re, nx) = scan_json_string_inner_span(bytes, sp)?;
                str_qs = sp;
                str_qe = nx;
                payload_tag = 4u8;
                nx
            }
            other => {
                let (node, nx) = parse_ndjson_simple_node(other, bytes, vp)?;
                simple_node = Some(node);
                payload_tag = 5u8;
                nx
            }
        };
        let (more, nx) = scan_json_container_next(bytes, next_v, 0x7du8)?;
        cur = nx;
        if !more {
            let eof_pos = skip_json_ws(bytes, cur);
            if eof_pos != bytes.len() {
                return Err(OptionBDagCoreError::TrailingTokens);
            }
            let slot = verify_ndjson_record_slot(
                has_head,
                id_in.is_some(),
                id_il.is_some(),
                id_ie.is_some(),
                key_count,
            )?;
            return match slot {
                NdjsonRecordSlot::Head => match head_rec {
                    Some(r) => Ok(r),
                    None => Err(OptionBDagCoreError::ParseInvalid),
                },
                NdjsonRecordSlot::Name => {
                    let Some(id) = id_in else {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    };
                    if payload_tag == 1u8 {
                        Ok(ParsedNdjsonRecord::Name(id, str_pre, Some((str_qs, str_qe)), 0u64))
                    } else if let Some(ParsedSimpleNode::NameNum(pre, val)) = simple_node {
                        Ok(ParsedNdjsonRecord::Name(id, pre, None, val))
                    } else {
                        Err(OptionBDagCoreError::ParseInvalid)
                    }
                }
                NdjsonRecordSlot::Level => {
                    let Some(id) = id_il else {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    };
                    match simple_node {
                        Some(ParsedSimpleNode::LevelSucc(a)) => {
                            Ok(ParsedNdjsonRecord::Level(id, RawParsedLevel::Succ(a)))
                        }
                        Some(ParsedSimpleNode::LevelMax(a, b)) => {
                            Ok(ParsedNdjsonRecord::Level(id, RawParsedLevel::Max(a, b)))
                        }
                        Some(ParsedSimpleNode::LevelIMax(a, b)) => {
                            Ok(ParsedNdjsonRecord::Level(id, RawParsedLevel::IMax(a, b)))
                        }
                        Some(ParsedSimpleNode::LevelParam(name)) => {
                            Ok(ParsedNdjsonRecord::Level(id, RawParsedLevel::Param(name)))
                        }
                        _ => Err(OptionBDagCoreError::ParseInvalid),
                    }
                }
                NdjsonRecordSlot::Expr => {
                    let Some(id) = id_ie else {
                        return Err(OptionBDagCoreError::ParseInvalid);
                    };
                    if payload_tag == 2u8 {
                        Ok(ParsedNdjsonRecord::Expr(
                            id,
                            RawParsedExpr::Const(const_nm, const_us_s, const_us_e),
                        ))
                    } else if payload_tag == 3u8 {
                        Ok(ParsedNdjsonRecord::Expr(
                            id,
                            RawParsedExpr::Lit(false, str_qs, str_qe),
                        ))
                    } else if payload_tag == 4u8 {
                        Ok(ParsedNdjsonRecord::Expr(
                            id,
                            RawParsedExpr::Lit(true, str_qs, str_qe),
                        ))
                    } else {
                        match simple_node {
                            Some(ParsedSimpleNode::BVar(v)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::BVar(v)))
                            }
                            Some(ParsedSimpleNode::Sort(l)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::Sort(l)))
                            }
                            Some(ParsedSimpleNode::App(f, a)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::App(f, a)))
                            }
                            Some(ParsedSimpleNode::MData(inner)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::MData(inner)))
                            }
                            Some(ParsedSimpleNode::Proj(tn, idx, s)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::Proj(tn, idx, s)))
                            }
                            Some(ParsedSimpleNode::Lam(b)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::Binder(0u8, b)))
                            }
                            Some(ParsedSimpleNode::ForallE(b)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::Binder(1u8, b)))
                            }
                            Some(ParsedSimpleNode::LetE(b)) => {
                                Ok(ParsedNdjsonRecord::Expr(id, RawParsedExpr::Binder(2u8, b)))
                            }
                            _ => Err(OptionBDagCoreError::ParseInvalid),
                        }
                    }
                }
            };
        }
    }
    Err(OptionBDagCoreError::ParseInvalid)
}

/// Compact verified wrapper over [`verify_export_dag_decl_admission`] for already-parsed declarations.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_export_dag_decl_admitted(
            kind,
            false,
            true,
            true,
            true,
            has_val,
            true,
            true,
            false,
            lps@,
            require_mono,
        ),
        match res {
            Ok(w) =>
                spec_decl_witness_kind(w) == kind
                && spec_decl_witness_lp_count(w) == lps@.len()
                && spec_decl_witness_safe(w),
            Err(_) => true,
        }
))]
pub fn verify_decl_checked(
    kind: ExportDeclKind,
    lps: &[u32],
    has_val: bool,
    require_mono: bool,
) -> Result<VerifiedExportDagDeclWitness, OptionBDagCoreError> {
    verify_export_dag_decl_admission(
        kind,
        false,
        true,
        true,
        true,
        has_val,
        true,
        true,
        false,
        lps,
        require_mono,
    )
}

/// Compact verified wrapper over [`verify_base_closure_audit`] accepting a 4-count array
/// `[decl_count, top_level_decl_count, verified_base_decls, value_bound_defs]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_base_closure_audit_sound(
            axiom_mask,
            all_checks_ok,
            all_checks_ok,
            all_checks_ok,
            all_checks_ok,
            all_checks_ok,
            all_checks_ok,
            all_checks_ok,
            export_blake3@,
            theorem_type_blake3@,
            counts[0],
        ),
))]
pub fn verify_base_closure_audit_summary(
    axiom_mask: u8,
    all_checks_ok: bool,
    export_blake3: &[u8; 32],
    theorem_type_blake3: &[u8; 32],
    counts: [usize; 4],
) -> Result<VerifiedBaseClosureAuditWitness, OptionBDagCoreError> {
    verify_base_closure_audit(
        axiom_mask,
        all_checks_ok,
        all_checks_ok,
        all_checks_ok,
        all_checks_ok,
        all_checks_ok,
        all_checks_ok,
        all_checks_ok,
        export_blake3,
        theorem_type_blake3,
        counts[0],
        counts[1],
        counts[2],
        counts[3],
    )
}

/// Encode `ReducibilityHint` detail bytes into a stack buffer for `DH::detail`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= 12usize))]
pub fn optb_encode_def_hint(hints: ReducibilityHint, optb: bool) -> ([u8; 12], usize) {
    match hints {
        ReducibilityHint::Opaque => {
            if optb {
                ([0x6fu8, 0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8, 0x00u8, 0u8, 0u8, 0u8, 0u8, 0u8], 7usize)
            } else {
                ([0u8; 12], 1usize)
            }
        }
        ReducibilityHint::Abbrev => {
            if optb {
                ([0x61u8, 0x62u8, 0x62u8, 0x72u8, 0x65u8, 0x76u8, 0x00u8, 0u8, 0u8, 0u8, 0u8, 0u8], 7usize)
            } else {
                ([1u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8], 1usize)
            }
        }
        ReducibilityHint::Regular(v) => {
            let b0 = (v & 0xffu32) as u8;
            let b1 = ((v >> 8u32) & 0xffu32) as u8;
            let b2 = ((v >> 16u32) & 0xffu32) as u8;
            let b3 = ((v >> 24u32) & 0xffu32) as u8;
            if optb {
                ([0x72u8, 0x65u8, 0x67u8, 0x75u8, 0x6cu8, 0x61u8, 0x72u8, 0x00u8, b0, b1, b2, b3], 12usize)
            } else {
                ([2u8, b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8], 5usize)
            }
        }
    }
}

// ============================================================================
// Section 8: Escape Chunk Scanner, Cross-Decl Slice Verifiers & Encoding Helpers
// ============================================================================

/// Scan from `pos` in a JSON string body `raw` to the next backslash `'\\'`, returning
/// `(plain_end, Some((decoded_unicode_scalar, after_escape)))` or `(raw.len(), None)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= raw@.len(),
    ensures
        match res {
            Ok((pe, Some((cp, nx)))) => {
                pos <= pe
                    && pe < raw@.len()
                    && spec_is_unicode_scalar(cp)
                    && pe + 2usize <= nx
                    && nx <= raw@.len()
            },
            Ok((pe, None)) => pe == raw@.len(),
            Err(_) => true,
        }
))]
pub fn optb_unescape_next_chunk(
    raw: &[u8],
    pos: usize,
) -> Result<(usize, Option<(u32, usize)>), OptionBDagCoreError> {
    let n = raw.len();
    let mut i: usize = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw@.len(),
            pos <= i <= n,
        decreases n - i,
    ))]
    while i < n {
        if raw[i] == 0x5cu8 {
            let (cp, nx) = decode_json_escape_step(raw, i)?;
            return Ok((i, Some((cp, nx))));
        }
        i = i + 1usize;
    }
    Ok((n, None))
}

/// Exact slice equality over `u32` arrays verified in `#![no_std]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@),
))]
pub fn optb_u32_slice_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            n == b@.len(),
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Exact slice membership check over `u32` arrays verified in `#![no_std]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (exists|k: int| 0 <= k < hay@.len() && #[trigger] hay@[k] == needle),
))]
pub fn optb_u32_slice_contains(hay: &[u32], needle: u32) -> bool {
    let n = hay.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == hay@.len(),
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> #[trigger] hay@[k] != needle,
        decreases n - i,
    ))]
    while i < n {
        if hay[i] == needle {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Verus-verified `Ctor` vs parent `Ind` cross-declaration invariant check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !has_val
                && lps@ == plps@
                && np == pnp
                && (cidx as int) < pctors@.len()
                && pctors@[cidx as int] == dn
        ),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub fn verify_ctor_parent_cross(
    has_val: bool,
    dn: u32,
    lps: &[u32],
    np: u64,
    cidx: u64,
    plps: &[u32],
    pnp: u64,
    pctors: &[u32],
) -> Result<(), OptionBDagCoreError> {
    if has_val || !optb_u32_slice_eq(lps, plps) || np != pnp {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    if cidx >= (pctors.len() as u64) {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    let idx = cidx as usize;
    if pctors[idx] != dn {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Verus-verified `Ind` sibling consistency check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            slps@ == lps@
                && snp == np
                && sall@ == all@
                && snn == nn
                && (snn == 0u64 || spin)
        ),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub fn verify_ind_sib_cross(
    lps: &[u32],
    np: u64,
    all: &[u32],
    nn: u64,
    slps: &[u32],
    snp: u64,
    sall: &[u32],
    snn: u64,
    spin: bool,
) -> Result<(), OptionBDagCoreError> {
    if !optb_u32_slice_eq(slps, lps)
        || snp != np
        || !optb_u32_slice_eq(sall, all)
        || snn != nn
        || (snn != 0u64 && !spin)
    {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Verus-verified `Ind` constructor entry consistency check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (clps@ == lps@ && ind == dn && cidx == ci as u64 && cnp == np),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub fn verify_ind_ctor_cross(
    dn: u32,
    lps: &[u32],
    np: u64,
    ci: usize,
    clps: &[u32],
    ind: u32,
    cidx: u64,
    cnp: u64,
) -> Result<(), OptionBDagCoreError> {
    if !optb_u32_slice_eq(clps, lps) || ind != dn || cidx != (ci as u64) || cnp != np {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Verus-verified `Rec` vs first `Ind` cross-declaration check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !has_val
                && np == pnp
                && all@ == pall@
                && (pnn == 0u64 || (dpin && fpin))
                && rules_ok
        ),
        res.is_err() ==> res == Err(OptionBDagCoreError::InvalidInductiveBlock),
))]
pub fn verify_rec_parent_cross(
    has_val: bool,
    np: u64,
    all: &[u32],
    pnp: u64,
    pall: &[u32],
    pnn: u64,
    dpin: bool,
    fpin: bool,
    rules_ok: bool,
) -> Result<(), OptionBDagCoreError> {
    if has_val
        || np != pnp
        || !optb_u32_slice_eq(all, pall)
        || (pnn != 0u64 && !(dpin && fpin))
        || !rules_ok
    {
        return Err(OptionBDagCoreError::InvalidInductiveBlock);
    }
    Ok(())
}

/// Verus-verified lexicographical byte-slice comparator returning `-1i8`, `0i8`, or `1i8`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == -1i8 || res == 0i8 || res == 1i8))]
pub fn optb_cmp_bytes(a: &[u8], b: &[u8]) -> i8 {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= min_len,
            min_len <= a@.len(),
            min_len <= b@.len(),
        decreases min_len - i,
    ))]
    while i < min_len {
        if a[i] < b[i] {
            return -1i8;
        }
        if a[i] > b[i] {
            return 1i8;
        }
        i = i + 1usize;
    }
    if a.len() < b.len() {
        -1i8
    } else if a.len() > b.len() {
        1i8
    } else {
        0i8
    }
}

/// Verus-verified Lean name segment comparator returning `-1i8`, `0i8`, or `1i8`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == -1i8 || res == 0i8 || res == 1i8))]
pub fn optb_cmp_seg_elem(
    ka: u8,
    sa: &[u8],
    na: u64,
    kb: u8,
    sb: &[u8],
    nb: u64,
) -> i8 {
    if ka < kb {
        return -1i8;
    }
    if ka > kb {
        return 1i8;
    }
    if ka == 1u8 {
        optb_cmp_bytes(sa, sb)
    } else if na < nb {
        -1i8
    } else if na > nb {
        1i8
    } else {
        0i8
    }
}

/// Verus-verified `QuotKind` detail byte encoding for `DH::detail`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.1 <= 5usize))]
pub fn optb_encode_quot_detail(q: QuotKind, optb: bool) -> ([u8; 5], usize) {
    if !optb {
        return ([q.tag(), 0u8, 0u8, 0u8, 0u8], 1usize);
    }
    match q {
        QuotKind::Type => ([0x74u8, 0x79u8, 0x70u8, 0x65u8, 0x00u8], 5usize),
        QuotKind::Ctor => ([0x63u8, 0x74u8, 0x6fu8, 0x72u8, 0x00u8], 5usize),
        QuotKind::Lift => ([0x6cu8, 0x69u8, 0x66u8, 0x74u8, 0x00u8], 5usize),
        QuotKind::Ind => ([0x69u8, 0x6eu8, 0x64u8, 0x00u8, 0x00u8], 4usize),
    }
}

/// Verus-verified `BE::expect` head-arity and `List.{0}` universe-level gate.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            name_ok
                && ar_act == ar_exp
                && (!strict || !is_list || (us_len == 1usize && first_lvl_zero))
        ),
        res.is_err() ==> res == Err(OptionBDagCoreError::ArtifactHashMismatch),
))]
pub const fn optb_check_be_expect(
    name_ok: bool,
    ar_act: usize,
    ar_exp: usize,
    strict: bool,
    is_list: bool,
    us_len: usize,
    first_lvl_zero: bool,
) -> Result<(), OptionBDagCoreError> {
    if !name_ok || ar_act != ar_exp {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    if strict && is_list && !(us_len == 1usize && first_lvl_zero) {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    Ok(())
}

/// Verus-verified `BitVec.ofNat 8` width check (`bytes == b"8"`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (bytes@.len() == 1usize && bytes@[0] == 0x38u8),
        res.is_err() ==> res == Err(OptionBDagCoreError::ArtifactHashMismatch),
))]
pub fn optb_check_u8_bitvec_width(bytes: &[u8]) -> Result<(), OptionBDagCoreError> {
    if bytes.len() == 1usize && bytes[0] == 0x38u8 {
        Ok(())
    } else {
        Err(OptionBDagCoreError::ArtifactHashMismatch)
    }
}

// ============================================================================
// Section 9: Verus `#![no_std]` `JsonCursorCore` & `BeEvalCore` Byte-List Engine
// ============================================================================

/// Pure `#![no_std]` Verus-verified JSON cursor core backing `NdjsonCursor`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct JsonCursorCore<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
    pub line_no: usize,
}

impl<'a> JsonCursorCore<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(bytes: &'a [u8], line_no: usize) -> Self {
        Self { bytes, pos: 0usize, line_no }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == self.pos))]
    pub fn pos(&self) -> usize {
        self.pos
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            next <= self.bytes@.len(),
        ensures
            final(self).pos == next,
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn set_pos(&mut self, next: usize) {
        self.pos = next;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == self.line_no))]
    pub fn line_no(&self) -> usize {
        self.line_no
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res@ == self.bytes@))]
    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn peek(&self) -> Option<u8> {
        if self.pos < self.bytes.len() {
            Some(self.bytes[self.pos])
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn skip_ws(&mut self) {
        self.pos = skip_json_ws(self.bytes, self.pos);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn expect_eof(&mut self) -> Result<(), OptionBDagCoreError> {
        let end = skip_json_ws(self.bytes, self.pos);
        if end != self.bytes.len() {
            return Err(OptionBDagCoreError::TrailingTokens);
        }
        self.pos = self.bytes.len();
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn expect_byte(&mut self, exp: u8) -> Result<(), OptionBDagCoreError> {
        let nx = scan_json_expect_byte(self.bytes, self.pos, exp)?;
        self.pos = nx;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_bool(&mut self) -> Result<bool, OptionBDagCoreError> {
        let (v, nx) = scan_json_bool(self.bytes, self.pos)?;
        self.pos = nx;
        Ok(v)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_null(&mut self) -> Result<(), OptionBDagCoreError> {
        let nx = scan_json_null(self.bytes, self.pos)?;
        self.pos = nx;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_u64(&mut self) -> Result<u64, OptionBDagCoreError> {
        let (v, nx) = scan_json_u64(self.bytes, self.pos)?;
        self.pos = nx;
        Ok(v)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
            match res {
                Ok((s, e)) => s <= e && e <= final(self).bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn parse_int_span(&mut self) -> Result<(usize, usize), crate::tcb_parsers::strict_json_core::StrictJsonCoreError> {
        self.pos = skip_json_ws(self.bytes, self.pos);
        let s = self.pos;
        let (e, _) = scan_json_int_token(self.bytes, s)?;
        self.pos = e;
        Ok((s, e))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_u64_pair(&mut self, depth: usize) -> Result<(u64, u64), OptionBDagCoreError> {
        let (a, b, nx) = parse_ndjson_u64_pair(self.bytes, self.pos, depth)?;
        self.pos = nx;
        Ok((a, b))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn skip_value(&mut self, depth: usize) -> Result<(), OptionBDagCoreError> {
        let nx = skip_json_value_no_dup(self.bytes, self.pos, depth)?;
        self.pos = nx;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
            match res {
                Ok((rs, re)) => rs <= re && re <= final(self).bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn scan_string_inner(&mut self) -> Result<(usize, usize), OptionBDagCoreError> {
        let (rs, re, nx) = scan_json_string_inner_span(self.bytes, self.pos)?;
        self.pos = nx;
        Ok((rs, re))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn open_container(
        &mut self,
        open_b: u8,
        close_b: u8,
        depth: usize,
    ) -> Result<bool, OptionBDagCoreError> {
        let (empty, nx) = scan_json_container_open(self.bytes, self.pos, open_b, close_b, depth)?;
        self.pos = nx;
        Ok(empty)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn next_container(&mut self, close_b: u8) -> Result<bool, OptionBDagCoreError> {
        let (more, nx) = scan_json_container_next(self.bytes, self.pos, close_b)?;
        self.pos = nx;
        Ok(more)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_decl_obj(&mut self, depth: usize) -> Result<ParsedDeclObj, OptionBDagCoreError> {
        let (obj, nx) = parse_ndjson_decl_obj(self.bytes, self.pos, depth)?;
        self.pos = nx;
        Ok(obj)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
    ))]
    pub fn parse_rec_rule_obj(&mut self, depth: usize) -> Result<(u64, u64, u64), OptionBDagCoreError> {
        let (r1, nf, rhs, nx) = parse_ndjson_rec_rule_obj(self.bytes, self.pos, depth)?;
        self.pos = nx;
        Ok((r1, nf, rhs))
    }

    /// Scan an object key string, compute its decoded BLAKE3 digest, check against `seen`,
    /// and consume the trailing `':'`. Returns `Ok(((raw_start, raw_end), key_hash, is_dup))`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            old(self).pos <= old(self).bytes@.len(),
        ensures
            final(self).pos <= final(self).bytes@.len(),
            final(self).bytes@ == old(self).bytes@,
            match res {
                Ok(((rs, re), _, _)) => rs <= re && re <= final(self).bytes@.len(),
                Err(_) => true,
            }
    ))]
    pub fn scan_object_key_and_colon(
        &mut self,
        seen: &[[u8; 32]],
    ) -> Result<((usize, usize), [u8; 32], bool), OptionBDagCoreError> {
        let (rs, re, after_str) = scan_json_string_inner_span(self.bytes, self.pos)?;
        let kh = hash_json_string_decoded(self.bytes, rs, re)?;
        let is_dup = check_unique_key_not_present(seen, &kh).is_err();
        let after_colon = scan_json_expect_byte(self.bytes, after_str, 0x3au8)?;
        self.pos = after_colon;
        Ok(((rs, re), kh, is_dup))
    }
}

/// Closed classification of every Lean 4 constant recognized by the Option B byte-list evaluator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeConstTag {
    List,
    UInt8,
    Nat,
    ListNil,
    ListCons,
    ListFlatten,
    ListAppend,
    HAppend,
    InstHAppend,
    ListInstAppend,
    OfNat,
    UInt8InstOfNat,
    InstOfNatNat,
    UInt8Unwrap,
    BitVecOfNat,
    NatZero,
    Other,
}

/// Classify a dotted Lean 4 constant name into its exact `BeConstTag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_be_const_tag(name: &[u8]) -> BeConstTag {
    if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8]) {
        BeConstTag::List
    } else if optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8]) {
        BeConstTag::UInt8
    } else if optb_bytes_eq(name, &[0x4eu8, 0x61u8, 0x74u8]) {
        BeConstTag::Nat
    } else if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x6eu8, 0x69u8, 0x6cu8]) {
        BeConstTag::ListNil
    } else if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8]) {
        BeConstTag::ListCons
    } else if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x66u8, 0x6cu8, 0x61u8, 0x74u8, 0x74u8, 0x65u8, 0x6eu8]) {
        BeConstTag::ListFlatten
    } else if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x61u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        BeConstTag::ListAppend
    } else if optb_bytes_eq(name, &[0x48u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8, 0x2eu8, 0x68u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        BeConstTag::HAppend
    } else if optb_bytes_eq(name, &[0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x48u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8, 0x4fu8,
        0x66u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        BeConstTag::InstHAppend
    } else if optb_bytes_eq(name, &[0x4cu8, 0x69u8, 0x73u8, 0x74u8, 0x2eu8, 0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x41u8, 0x70u8, 0x70u8, 0x65u8, 0x6eu8, 0x64u8]) {
        BeConstTag::ListInstAppend
    } else if optb_bytes_eq(name, &[0x4fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8, 0x2eu8, 0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8]) {
        BeConstTag::OfNat
    } else if optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x4fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8]) {
        BeConstTag::UInt8InstOfNat
    } else if optb_bytes_eq(name, &[0x69u8, 0x6eu8, 0x73u8, 0x74u8, 0x4fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8, 0x4eu8, 0x61u8, 0x74u8]) {
        BeConstTag::InstOfNatNat
    } else if optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8])
        || optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6du8, 0x6bu8])
        || optb_bytes_eq(name, &[0x55u8, 0x49u8, 0x6eu8, 0x74u8, 0x38u8, 0x2eu8, 0x6fu8, 0x66u8, 0x42u8, 0x69u8, 0x74u8, 0x56u8, 0x65u8, 0x63u8])
    {
        BeConstTag::UInt8Unwrap
    } else if optb_bytes_eq(name, &[0x42u8, 0x69u8, 0x74u8, 0x56u8, 0x65u8, 0x63u8, 0x2eu8, 0x6fu8, 0x66u8, 0x4eu8, 0x61u8, 0x74u8]) {
        BeConstTag::BitVecOfNat
    } else if optb_bytes_eq(name, &[0x4eu8, 0x61u8, 0x74u8, 0x2eu8, 0x7au8, 0x65u8, 0x72u8, 0x6fu8]) {
        BeConstTag::NatZero
    } else {
        BeConstTag::Other
    }
}

/// Canonical BLAKE3 hash of `"0"` for `Nat.zero` parity in `OfNat`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_be_nat_hash(bytes: &[u8]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(bytes);
    h.finalize()
}

/// POD view of one expression node fed into `BeEvalMachine`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeNodeView {
    BVar(u64),
    App(u64, u64),
    Let(u64, u64, u64),
    MData(u64),
    Const {
        name: u32,
        tag: BeConstTag,
        us_len: u8,
        us0_zero: bool,
        mono_val: Option<u64>,
    },
    NatLit {
        canonical: bool,
        byte_val: Option<u8>,
        is_eight: bool,
        hash: [u8; 32],
    },
    Other,
}

/// POD let-environment node stored in caller-provided arena (`env == 0` is `None`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeLetNode {
    pub val_id: u64,
    pub parent: u32,
}

/// Closed task frame for the iterative `#![no_std]` `BeEvalMachine`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeTask {
    DecodeList { id: u64, env: u32, layout: ByteListLayout },
    DecodeU8 { id: u64, env: u32, step: u8 },
    CheckList { id: u64, env: u32, layout: ByteListLayout, lets: bool },
    CheckElem { id: u64, env: u32, layout: ByteListLayout, lets: bool },
    CheckConst { id: u64, env: u32, tag: BeConstTag, arity: u8, lets: bool },
    CheckHAppendInst { id: u64, env: u32, layout: ByteListLayout },
    CheckListInstAppend { id: u64, env: u32, layout: ByteListLayout },
    CheckOfNat {
        ty_id: u64,
        ty_env: u32,
        lit_id: u64,
        lit_env: u32,
        inst_id: u64,
        inst_env: u32,
        u8_ok: bool,
        lets: bool,
        emit_u8: bool,
        check_eq_8: bool,
    },
    CheckOfNatLit {
        lit_id: u64,
        lit_env: u32,
        inst_id: u64,
        inst_env: u32,
        inst_tag: BeConstTag,
        lets: bool,
        emit_u8: bool,
        check_eq_8: bool,
    },
    CheckOfNatInst {
        inst_id: u64,
        inst_env: u32,
        inst_tag: BeConstTag,
        expected_hash: [u8; 32],
        lets: bool,
    },
    CheckNatEq { id: u64, env: u32, expected_hash: [u8; 32], lets: bool },
    CheckBitVecWidth { id: u64, env: u32 },
}

/// Action yielded by `BeEvalMachine::step` to the caller.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BeStepAction {
    FetchExpr(u64),
    AuthConst(u32),
    EmitByte(u8),
    Done,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BePhase {
    PopTask,
    Resolve {
        id: u64,
        env: u32,
        lets: bool,
        hops: usize,
        collect_spine: bool,
        args_id: [u64; 6],
        args_env: [u32; 6],
        argc: usize,
    },
    WaitAuth {
        name: u32,
        resume_id: u64,
        resume_env: u32,
        resume_lets: bool,
        emit_after: Option<u8>,
    },
}

/// Verus-verified `#![no_std]` Option B `ByteList` & `UInt8` evaluator state machine.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct BeEvalMachine {
    strict: bool,
    steps: usize,
    out_bytes: usize,
    cur_task: BeTask,
    phase: BePhase,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn be_tag_eq(a: BeConstTag, b: BeConstTag) -> bool {
    let ta: u8 = match a {
        BeConstTag::List => 0u8,
        BeConstTag::UInt8 => 1u8,
        BeConstTag::Nat => 2u8,
        BeConstTag::ListNil => 3u8,
        BeConstTag::ListCons => 4u8,
        BeConstTag::ListFlatten => 5u8,
        BeConstTag::ListAppend => 6u8,
        BeConstTag::HAppend => 7u8,
        BeConstTag::InstHAppend => 8u8,
        BeConstTag::ListInstAppend => 9u8,
        BeConstTag::OfNat => 10u8,
        BeConstTag::UInt8InstOfNat => 11u8,
        BeConstTag::InstOfNatNat => 12u8,
        BeConstTag::UInt8Unwrap => 13u8,
        BeConstTag::BitVecOfNat => 14u8,
        BeConstTag::NatZero => 15u8,
        BeConstTag::Other => 16u8,
    };
    let tb: u8 = match b {
        BeConstTag::List => 0u8,
        BeConstTag::UInt8 => 1u8,
        BeConstTag::Nat => 2u8,
        BeConstTag::ListNil => 3u8,
        BeConstTag::ListCons => 4u8,
        BeConstTag::ListFlatten => 5u8,
        BeConstTag::ListAppend => 6u8,
        BeConstTag::HAppend => 7u8,
        BeConstTag::InstHAppend => 8u8,
        BeConstTag::ListInstAppend => 9u8,
        BeConstTag::OfNat => 10u8,
        BeConstTag::UInt8InstOfNat => 11u8,
        BeConstTag::InstOfNatNat => 12u8,
        BeConstTag::UInt8Unwrap => 13u8,
        BeConstTag::BitVecOfNat => 14u8,
        BeConstTag::NatZero => 15u8,
        BeConstTag::Other => 16u8,
    };
    ta == tb
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(tlen) <= old(tasks)@.len(),
    ensures
        *final(tlen) <= final(tasks)@.len(),
        final(tasks)@.len() == old(tasks)@.len(),
))]
fn be_push_task(
    tasks: &mut [BeTask],
    tlen: &mut usize,
    t: BeTask,
) -> Result<(), OptionBDagCoreError> {
    if *tlen >= tasks.len() {
        return Err(OptionBDagCoreError::StepLimitExceeded);
    }
    tasks[*tlen] = t;
    *tlen = *tlen + 1usize;
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(llen) <= old(lets)@.len(),
    ensures
        *final(llen) <= final(lets)@.len(),
        final(lets)@.len() == old(lets)@.len(),
))]
fn be_push_let(
    lets: &mut [BeLetNode],
    llen: &mut usize,
    val_id: u64,
    parent: u32,
) -> Result<u32, OptionBDagCoreError> {
    if *llen >= lets.len() || *llen >= 0xffff_fffeu32 as usize {
        return Err(OptionBDagCoreError::StepLimitExceeded);
    }
    lets[*llen] = BeLetNode { val_id, parent };
    *llen = *llen + 1usize;
    Ok(*llen as u32)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn be_lookup_bvar(
    lets: &[BeLetNode],
    llen: usize,
    mut env: u32,
    idx: u64,
) -> Result<(u64, u32), OptionBDagCoreError> {
    if llen > lets.len() || idx > (MAX_NOSTD_EXPR_DEPTH as u64) {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    let mut rem: u64 = idx;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            llen <= lets@.len(),
        decreases rem,
    ))]
    while rem > 0u64 {
        if env == 0u32 || (env as usize) > llen {
            return Err(OptionBDagCoreError::ArtifactHashMismatch);
        }
        env = lets[(env - 1u32) as usize].parent;
        rem = rem - 1u64;
    }
    if env == 0u32 || (env as usize) > llen {
        return Err(OptionBDagCoreError::ArtifactHashMismatch);
    }
    let n = lets[(env - 1u32) as usize];
    Ok((n.val_id, n.parent))
}

impl BeEvalMachine {
    /// Initialize a `BeEvalMachine` with an explicit initial task (`CheckList` or `DecodeList`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_with_task(
        strict: bool,
        first: BeTask,
        tasks: &mut [BeTask],
        tlen: &mut usize,
    ) -> Result<Self, OptionBDagCoreError> {
        *tlen = 0usize;
        be_push_task(tasks, tlen, first)?;
        Ok(Self {
            strict,
            steps: 0usize,
            out_bytes: 0usize,
            cur_task: first,
            phase: BePhase::PopTask,
        })
    }

    /// Initialize a `BeEvalMachine` to verify a `List` type expression.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_check_list(
        strict: bool,
        id: u64,
        layout: ByteListLayout,
        lets: bool,
        tasks: &mut [BeTask],
        tlen: &mut usize,
    ) -> Result<Self, OptionBDagCoreError> {
        Self::new_with_task(strict, BeTask::CheckList { id, env: 0u32, layout, lets }, tasks, tlen)
    }

    /// Initialize a `BeEvalMachine` to decode a `List UInt8` / `List (List UInt8)` expression.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_decode(
        strict: bool,
        root: u64,
        layout: ByteListLayout,
        tasks: &mut [BeTask],
        tlen: &mut usize,
    ) -> Result<Self, OptionBDagCoreError> {
        Self::new_with_task(strict, BeTask::DecodeList { id: root, env: 0u32, layout }, tasks, tlen)
    }

    /// Advance the `#![no_std]` evaluator by one verified transition.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            *old(tlen) <= old(tasks)@.len(),
            *old(llen) <= old(lets)@.len(),
        ensures
            *final(tlen) <= final(tasks)@.len(),
            *final(llen) <= final(lets)@.len(),
    ))]
    pub fn step(
        &mut self,
        node: Option<BeNodeView>,
        tasks: &mut [BeTask],
        tlen: &mut usize,
        lets: &mut [BeLetNode],
        llen: &mut usize,
    ) -> Result<BeStepAction, OptionBDagCoreError> {
        match self.phase {
            BePhase::WaitAuth { name: _, resume_id: _, resume_env: _, resume_lets: _, emit_after } => {
                self.phase = BePhase::PopTask;
                if let Some(b) = emit_after {
                    check_byte_list_output_budget(self.out_bytes)?;
                    self.out_bytes = self.out_bytes + 1usize;
                    return Ok(BeStepAction::EmitByte(b));
                }
                self.advance_pop(tasks, tlen)
            }
            BePhase::PopTask => self.advance_pop(tasks, tlen),
            BePhase::Resolve {
                id: _,
                env,
                lets: allow_lets,
                hops,
                collect_spine,
                mut args_id,
                mut args_env,
                mut argc,
            } => {
                let Some(nv) = node else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                match nv {
                    BeNodeView::MData(inner) => {
                        if hops >= MAX_NOSTD_EXPR_DEPTH {
                            return Err(OptionBDagCoreError::ArtifactHashMismatch);
                        }
                        self.phase = BePhase::Resolve {
                            id: inner,
                            env,
                            lets: allow_lets,
                            hops: hops + 1usize,
                            collect_spine,
                            args_id,
                            args_env,
                            argc,
                        };
                        return Ok(BeStepAction::FetchExpr(inner));
                    }
                    BeNodeView::BVar(idx) => {
                        if hops >= MAX_NOSTD_EXPR_DEPTH {
                            return Err(OptionBDagCoreError::ArtifactHashMismatch);
                        }
                        let (nid, nenv) = be_lookup_bvar(lets, *llen, env, idx)?;
                        self.phase = BePhase::Resolve {
                            id: nid,
                            env: nenv,
                            lets: allow_lets,
                            hops: hops + 1usize,
                            collect_spine,
                            args_id,
                            args_env,
                            argc,
                        };
                        return Ok(BeStepAction::FetchExpr(nid));
                    }
                    BeNodeView::Let(ty, val, body) => {
                        if allow_lets {
                            if hops >= MAX_NOSTD_EXPR_DEPTH {
                                return Err(OptionBDagCoreError::ArtifactHashMismatch);
                            }
                            let nenv = be_push_let(lets, llen, val, env)?;
                            self.phase = BePhase::Resolve {
                                id: body,
                                env: nenv,
                                lets: true,
                                hops: hops + 1usize,
                                collect_spine,
                                args_id,
                                args_env,
                                argc,
                            };
                            return Ok(BeStepAction::FetchExpr(body));
                        }
                        if let BeTask::DecodeList { id: _, env: _, layout } = self.cur_task {
                            if self.strict && argc == 0usize {
                                let nenv = be_push_let(lets, llen, val, env)?;
                                be_push_task(tasks, tlen, BeTask::DecodeList { id: body, env: nenv, layout })?;
                                be_push_task(tasks, tlen, BeTask::CheckList { id: ty, env: 0u32, layout, lets: false })?;
                                self.phase = BePhase::PopTask;
                                return self.advance_pop(tasks, tlen);
                            }
                        }
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                    BeNodeView::App(f, a) => {
                        if !collect_spine || argc >= 6usize || hops >= MAX_NOSTD_EXPR_DEPTH {
                            return Err(OptionBDagCoreError::ArtifactHashMismatch);
                        }
                        args_id[argc] = a;
                        args_env[argc] = env;
                        argc = argc + 1usize;
                        self.phase = BePhase::Resolve {
                            id: f,
                            env,
                            lets: allow_lets,
                            hops: hops + 1usize,
                            collect_spine: true,
                            args_id,
                            args_env,
                            argc,
                        };
                        return Ok(BeStepAction::FetchExpr(f));
                    }
                    _ => {}
                }
                if argc > 6usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                // Reverse collected spine args into canonical left-to-right order.
                let mut rev_id = [0u64; 6];
                let mut rev_env = [0u32; 6];
                let mut ri: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        argc <= 6usize,
                        0usize <= ri <= argc,
                    decreases argc - ri,
                ))]
                while ri < argc {
                    rev_id[ri] = args_id[argc - 1usize - ri];
                    rev_env[ri] = args_env[argc - 1usize - ri];
                    ri = ri + 1usize;
                }
                self.dispatch_resolved(nv, rev_id, rev_env, argc, tasks, tlen)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            *old(tlen) <= old(tasks)@.len(),
        ensures
            *final(tlen) <= final(tasks)@.len(),
    ))]
    fn advance_pop(
        &mut self,
        tasks: &mut [BeTask],
        tlen: &mut usize,
    ) -> Result<BeStepAction, OptionBDagCoreError> {
        if *tlen == 0usize {
            return Ok(BeStepAction::Done);
        }
        *tlen = *tlen - 1usize;
        let t = tasks[*tlen];
        self.cur_task = t;
        let (id, env, allow_lets, collect_spine) = match t {
            BeTask::DecodeList { id, env, layout: _ } => {
                self.steps = check_byte_list_step_budget(self.steps)?;
                (id, env, !self.strict, true)
            }
            BeTask::DecodeU8 { id, env, step } => {
                if step >= 16u8 {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                (id, env, !self.strict, true)
            }
            BeTask::CheckList { id, env, layout: _, lets } => (id, env, lets, true),
            BeTask::CheckElem { id, env, layout, lets } => match layout {
                ByteListLayout::FlatU8 => {
                    self.cur_task = BeTask::CheckConst {
                        id,
                        env,
                        tag: BeConstTag::UInt8,
                        arity: 0u8,
                        lets,
                    };
                    (id, env, lets, true)
                }
                ByteListLayout::ChunkedListU8 => {
                    self.cur_task = BeTask::CheckList {
                        id,
                        env,
                        layout: ByteListLayout::FlatU8,
                        lets,
                    };
                    (id, env, lets, true)
                }
                ByteListLayout::Blake3ByteArrayRef => {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
            },
            BeTask::CheckConst { id, env, tag: _, arity: _, lets } => (id, env, lets, true),
            BeTask::CheckHAppendInst { id, env, layout: _ } => (id, env, true, true),
            BeTask::CheckListInstAppend { id, env, layout: _ } => (id, env, true, true),
            BeTask::CheckOfNat {
                ty_id,
                ty_env,
                lit_id: _,
                lit_env: _,
                inst_id: _,
                inst_env: _,
                u8_ok: _,
                lets,
                emit_u8: _,
                check_eq_8: _,
            } => (ty_id, ty_env, lets, true),
            BeTask::CheckOfNatLit {
                lit_id,
                lit_env,
                inst_id: _,
                inst_env: _,
                inst_tag: _,
                lets: _,
                emit_u8: _,
                check_eq_8: _,
            } => (lit_id, lit_env, !self.strict, false),
            BeTask::CheckOfNatInst {
                inst_id,
                inst_env,
                inst_tag: _,
                expected_hash: _,
                lets: _,
            } => (inst_id, inst_env, !self.strict, true),
            BeTask::CheckNatEq { id, env, expected_hash: _, lets } => (id, env, lets, false),
            BeTask::CheckBitVecWidth { id, env } => (id, env, true, true),
        };
        self.phase = BePhase::Resolve {
            id,
            env,
            lets: allow_lets,
            hops: 0usize,
            collect_spine,
            args_id: [0u64; 6],
            args_env: [0u32; 6],
            argc: 0usize,
        };
        Ok(BeStepAction::FetchExpr(id))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires
            argc <= 6usize,
            *old(tlen) <= old(tasks)@.len(),
        ensures
            *final(tlen) <= final(tasks)@.len(),
    ))]
    fn dispatch_resolved(
        &mut self,
        nv: BeNodeView,
        ar_id: [u64; 6],
        ar_env: [u32; 6],
        argc: usize,
        tasks: &mut [BeTask],
        tlen: &mut usize,
    ) -> Result<BeStepAction, OptionBDagCoreError> {
        let lets_default = !self.strict;
        match self.cur_task {
            BeTask::CheckList { id: _, env: _, layout, lets } => {
                let BeNodeView::Const { name, tag, us_len, us0_zero, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                optb_check_be_expect(
                    be_tag_eq(tag, BeConstTag::List),
                    argc,
                    1usize,
                    self.strict,
                    true,
                    us_len as usize,
                    us0_zero,
                )?;
                be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets })?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckConst { id: _, env: _, tag: exp_tag, arity, lets: _ } => {
                let BeNodeView::Const { name, tag, us_len, us0_zero, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                optb_check_be_expect(
                    be_tag_eq(tag, exp_tag),
                    argc,
                    arity as usize,
                    self.strict,
                    be_tag_eq(exp_tag, BeConstTag::List),
                    us_len as usize,
                    us0_zero,
                )?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckHAppendInst { id: _, env: _, layout } => {
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if !be_tag_eq(tag, BeConstTag::InstHAppend) || argc != 2usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                be_push_task(tasks, tlen, BeTask::CheckListInstAppend { id: ar_id[1], env: ar_env[1], layout })?;
                be_push_task(tasks, tlen, BeTask::CheckList { id: ar_id[0], env: ar_env[0], layout, lets: true })?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckListInstAppend { id: _, env: _, layout } => {
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if !be_tag_eq(tag, BeConstTag::ListInstAppend) || argc != 1usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets: true })?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::DecodeList { id: _, env: _, layout } => {
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                let is_flat = match layout {
                    ByteListLayout::FlatU8 => true,
                    ByteListLayout::ChunkedListU8 => false,
                    ByteListLayout::Blake3ByteArrayRef => {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                };
                if be_tag_eq(tag, BeConstTag::ListNil) && argc == 1usize {
                    be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets: lets_default })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if be_tag_eq(tag, BeConstTag::ListCons) && argc == 3usize {
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[2], env: ar_env[2], layout })?;
                    if is_flat {
                        be_push_task(tasks, tlen, BeTask::DecodeU8 { id: ar_id[1], env: ar_env[1], step: 0u8 })?;
                    } else {
                        be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[1], env: ar_env[1], layout: ByteListLayout::FlatU8 })?;
                    }
                    be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets: lets_default })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && is_flat && be_tag_eq(tag, BeConstTag::ListFlatten) && argc == 2usize {
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[1], env: ar_env[1], layout: ByteListLayout::ChunkedListU8 })?;
                    be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets: true })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && be_tag_eq(tag, BeConstTag::ListAppend) && argc == 3usize {
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[2], env: ar_env[2], layout })?;
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[1], env: ar_env[1], layout })?;
                    be_push_task(tasks, tlen, BeTask::CheckElem { id: ar_id[0], env: ar_env[0], layout, lets: true })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && be_tag_eq(tag, BeConstTag::HAppend) && argc == 6usize {
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[5], env: ar_env[5], layout })?;
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: ar_id[4], env: ar_env[4], layout })?;
                    be_push_task(tasks, tlen, BeTask::CheckHAppendInst { id: ar_id[3], env: ar_env[3], layout })?;
                    be_push_task(tasks, tlen, BeTask::CheckList { id: ar_id[2], env: ar_env[2], layout, lets: true })?;
                    be_push_task(tasks, tlen, BeTask::CheckList { id: ar_id[1], env: ar_env[1], layout, lets: true })?;
                    be_push_task(tasks, tlen, BeTask::CheckList { id: ar_id[0], env: ar_env[0], layout, lets: true })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && argc == 0usize {
                    let Some(mv) = mono_val else {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    };
                    be_push_task(tasks, tlen, BeTask::DecodeList { id: mv, env: 0u32, layout })?;
                    self.phase = BePhase::PopTask;
                    return self.advance_pop(tasks, tlen);
                }
                Err(OptionBDagCoreError::ArtifactHashMismatch)
            }
            BeTask::DecodeU8 { id: _, env: _, step } => {
                if step >= 16u8 {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                if (lets_default || step > 0u8) && argc == 0usize {
                    if let BeNodeView::NatLit { canonical, byte_val, is_eight: _, hash: _ } = nv {
                        if canonical {
                            if let Some(b) = byte_val {
                                check_byte_list_output_budget(self.out_bytes)?;
                                self.out_bytes = self.out_bytes + 1usize;
                                self.phase = BePhase::PopTask;
                                return Ok(BeStepAction::EmitByte(b));
                            }
                        }
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                }
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if be_tag_eq(tag, BeConstTag::OfNat) && argc == 3usize {
                    if !self.strict {
                        be_push_task(tasks, tlen, BeTask::DecodeU8 { id: ar_id[1], env: ar_env[1], step: step + 1u8 })?;
                    }
                    be_push_task(
                        tasks,
                        tlen,
                        BeTask::CheckOfNat {
                            ty_id: ar_id[0],
                            ty_env: ar_env[0],
                            lit_id: ar_id[1],
                            lit_env: ar_env[1],
                            inst_id: ar_id[2],
                            inst_env: ar_env[2],
                            u8_ok: true,
                            lets: lets_default,
                            emit_u8: self.strict,
                            check_eq_8: false,
                        },
                    )?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && be_tag_eq(tag, BeConstTag::UInt8Unwrap) && argc == 1usize {
                    be_push_task(tasks, tlen, BeTask::DecodeU8 { id: ar_id[0], env: ar_env[0], step: step + 1u8 })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && be_tag_eq(tag, BeConstTag::BitVecOfNat) && argc == 2usize {
                    be_push_task(tasks, tlen, BeTask::DecodeU8 { id: ar_id[1], env: ar_env[1], step: step + 1u8 })?;
                    be_push_task(tasks, tlen, BeTask::CheckBitVecWidth { id: ar_id[0], env: ar_env[0] })?;
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && be_tag_eq(tag, BeConstTag::NatZero) && argc == 0usize {
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: Some(0u8) };
                    return Ok(BeStepAction::AuthConst(name));
                }
                if lets_default && argc == 0usize {
                    let Some(mv) = mono_val else {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    };
                    be_push_task(tasks, tlen, BeTask::DecodeU8 { id: mv, env: 0u32, step: step + 1u8 })?;
                    self.phase = BePhase::PopTask;
                    return self.advance_pop(tasks, tlen);
                }
                Err(OptionBDagCoreError::ArtifactHashMismatch)
            }
            BeTask::CheckOfNat {
                ty_id: _,
                ty_env: _,
                lit_id,
                lit_env,
                inst_id,
                inst_env,
                u8_ok,
                lets,
                emit_u8,
                check_eq_8,
            } => {
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if argc != 0usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                let inst_tag = if u8_ok && be_tag_eq(tag, BeConstTag::UInt8) {
                    BeConstTag::UInt8InstOfNat
                } else if lets && be_tag_eq(tag, BeConstTag::Nat) {
                    BeConstTag::InstOfNatNat
                } else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                be_push_task(
                    tasks,
                    tlen,
                    BeTask::CheckOfNatLit { lit_id, lit_env, inst_id, inst_env, inst_tag, lets, emit_u8, check_eq_8 },
                )?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckOfNatLit {
                lit_id: _,
                lit_env: _,
                inst_id,
                inst_env,
                inst_tag,
                lets,
                emit_u8,
                check_eq_8,
            } => match nv {
                BeNodeView::NatLit { canonical, byte_val, is_eight, hash } => {
                    if !canonical || (check_eq_8 && !is_eight) {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                    be_push_task(
                        tasks,
                        tlen,
                        BeTask::CheckOfNatInst { inst_id, inst_env, inst_tag, expected_hash: hash, lets },
                    )?;
                    if emit_u8 {
                        let Some(b) = byte_val else {
                            return Err(OptionBDagCoreError::ArtifactHashMismatch);
                        };
                        check_byte_list_output_budget(self.out_bytes)?;
                        self.out_bytes = self.out_bytes + 1usize;
                        self.phase = BePhase::PopTask;
                        return Ok(BeStepAction::EmitByte(b));
                    }
                    self.phase = BePhase::PopTask;
                    self.advance_pop(tasks, tlen)
                }
                BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } => {
                    if !lets_default || !be_tag_eq(tag, BeConstTag::NatZero) || check_eq_8 {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                    let zero_h = optb_be_nat_hash(&[0x30u8]);
                    be_push_task(
                        tasks,
                        tlen,
                        BeTask::CheckOfNatInst { inst_id, inst_env, inst_tag, expected_hash: zero_h, lets },
                    )?;
                    self.phase = BePhase::WaitAuth {
                        name,
                        resume_id: 0u64,
                        resume_env: 0u32,
                        resume_lets: false,
                        emit_after: if emit_u8 { Some(0u8) } else { None },
                    };
                    Ok(BeStepAction::AuthConst(name))
                }
                _ => Err(OptionBDagCoreError::ArtifactHashMismatch),
            },
            BeTask::CheckOfNatInst { inst_id: _, inst_env: _, inst_tag, expected_hash, lets: _ } => {
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if !be_tag_eq(tag, inst_tag) || argc != 1usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                be_push_task(
                    tasks,
                    tlen,
                    BeTask::CheckNatEq { id: ar_id[0], env: ar_env[0], expected_hash, lets: lets_default },
                )?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckNatEq { id: _, env: _, expected_hash, lets: _ } => match nv {
                BeNodeView::NatLit { canonical, byte_val: _, is_eight: _, hash } => {
                    if !canonical || !blake3_digest_eq(&hash, &expected_hash) {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                    self.phase = BePhase::PopTask;
                    self.advance_pop(tasks, tlen)
                }
                BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } => {
                    let zero_h = optb_be_nat_hash(&[0x30u8]);
                    if !lets_default
                        || !be_tag_eq(tag, BeConstTag::NatZero)
                        || !blake3_digest_eq(&zero_h, &expected_hash)
                    {
                        return Err(OptionBDagCoreError::ArtifactHashMismatch);
                    }
                    self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                    Ok(BeStepAction::AuthConst(name))
                }
                _ => Err(OptionBDagCoreError::ArtifactHashMismatch),
            },
            BeTask::CheckBitVecWidth { id: _, env: _ } => {
                if argc == 0usize {
                    if let BeNodeView::NatLit { canonical, byte_val: _, is_eight, hash: _ } = nv {
                        if !canonical || !is_eight {
                            return Err(OptionBDagCoreError::ArtifactHashMismatch);
                        }
                        self.phase = BePhase::PopTask;
                        return self.advance_pop(tasks, tlen);
                    }
                }
                let BeNodeView::Const { name, tag, us_len: _, us0_zero: _, mono_val: _ } = nv else {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                };
                if !be_tag_eq(tag, BeConstTag::OfNat) || argc != 3usize {
                    return Err(OptionBDagCoreError::ArtifactHashMismatch);
                }
                be_push_task(
                    tasks,
                    tlen,
                    BeTask::CheckOfNat {
                        ty_id: ar_id[0],
                        ty_env: ar_env[0],
                        lit_id: ar_id[1],
                        lit_env: ar_env[1],
                        inst_id: ar_id[2],
                        inst_env: ar_env[2],
                        u8_ok: false,
                        lets: true,
                        emit_u8: false,
                        check_eq_8: true,
                    },
                )?;
                self.phase = BePhase::WaitAuth { name, resume_id: 0u64, resume_env: 0u32, resume_lets: false, emit_after: None };
                Ok(BeStepAction::AuthConst(name))
            }
            BeTask::CheckElem { id: _, env: _, layout: _, lets: _ } => {
                Err(OptionBDagCoreError::ArtifactHashMismatch)
            }
        }
    }
}

// ============================================================================
// Section 10: Verus `#![no_std]` `BinderInfo`, `DeclHashMode`, Detail Encoders,
//             and Composite Export-DAG Insertion & Audit Gates
// ============================================================================

/// Lean 4 binder visibility annotation carried on `Lam` and `ForallE` expressions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// Top-level canonical `BinderInfo` lookup table indexed by `binder_info_tag` (`0..=3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BINDER_INFO_ALL: [BinderInfo; 4] = [
    BinderInfo::Default,
    BinderInfo::Implicit,
    BinderInfo::StrictImplicit,
    BinderInfo::InstImplicit,
];

impl BinderInfo {
    /// Total clamped decoding from binder-info tag byte (`0..=3`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag(tag: u8) -> Self {
        match tag {
            0u8 => Self::Default,
            1u8 => Self::Implicit,
            2u8 => Self::StrictImplicit,
            _ => Self::InstImplicit,
        }
    }
}

/// Canonical declaration-detail hashing mode across Option B, NLD1 base closure, and
/// meaning-closure verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclHashMode {
    OptB,
    Nld1Closure,
    MeaningClosure,
}

/// Empty placeholder `BeTask` for pre-sizing caller task buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BE_TASK_EMPTY: BeTask = BeTask::CheckBitVecWidth { id: 0u64, env: 0u32 };

/// Empty placeholder `BeLetNode` for pre-sizing caller let-environment buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BE_LET_EMPTY: BeLetNode = BeLetNode { val_id: 0u64, parent: 0u32 };

/// Construct a verified [`BeNodeView::NatLit`] from raw decimal literal bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_be_nat_view(vb: &[u8]) -> BeNodeView {
    BeNodeView::NatLit {
        canonical: crate::tcb_parsers::export_dag_parse_core::is_canonical_nat_val_bytes(vb),
        byte_val: match parse_u8_nat_val_strict(vb) {
            Ok(b) => Some(b),
            Err(_) => None,
        },
        is_eight: optb_check_u8_bitvec_width(vb).is_ok(),
        hash: optb_be_nat_hash(vb),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(dst)@.len() <= 64usize,
        off <= old(dst)@.len(),
        src@.len() <= old(dst)@.len() - off,
    ensures
        res == off + src@.len(),
        final(dst)@.len() == old(dst)@.len(),
))]
fn optb_copy_bytes_into(dst: &mut [u8], off: usize, src: &[u8]) -> usize {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            dst@.len() <= 64usize,
            0usize <= i <= src@.len(),
            off <= dst@.len(),
            src@.len() <= dst@.len() - off,
            dst@.len() == old(dst)@.len(),
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        dst[off + i] = src[i];
        i = i + 1usize;
    }
    off + src.len()
}

/// Encode the canonical `DeclDetail` tag prefix (`"detail:<tag>\0"` in `OptB`/`Nld1Closure`,
/// or raw `"<tag>"` in `MeaningClosure`) into a fixed stack buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 20usize,
))]
pub fn optb_encode_detail_tag(kind: ExportDeclKind, mode: DeclHashMode) -> ([u8; 20], usize) {
    let mut out = [0u8; 20];
    let mut n: usize = 0usize;
    let is_mc = match mode {
        DeclHashMode::MeaningClosure => true,
        DeclHashMode::OptB | DeclHashMode::Nld1Closure => false,
    };
    let is_optb = match mode {
        DeclHashMode::OptB => true,
        DeclHashMode::Nld1Closure | DeclHashMode::MeaningClosure => false,
    };
    if !is_mc {
        // "detail:"
        n = optb_copy_bytes_into(&mut out, n, &[0x64u8, 0x65u8, 0x74u8, 0x61u8, 0x69u8, 0x6cu8, 0x3au8]);
    }
    let tag: &[u8] = match kind {
        ExportDeclKind::Axiom => {
            if is_optb {
                &[0x6eu8, 0x6fu8, 0x6eu8, 0x65u8]
            } else {
                &[0x61u8, 0x78u8, 0x69u8, 0x6fu8, 0x6du8]
            }
        }
        ExportDeclKind::Thm => {
            if is_optb {
                &[0x6eu8, 0x6fu8, 0x6eu8, 0x65u8]
            } else {
                &[0x74u8, 0x68u8, 0x6du8]
            }
        }
        ExportDeclKind::Opaque => {
            if is_optb {
                &[0x6eu8, 0x6fu8, 0x6eu8, 0x65u8]
            } else {
                &[0x6fu8, 0x70u8, 0x61u8, 0x71u8, 0x75u8, 0x65u8]
            }
        }
        ExportDeclKind::Def => &[0x64u8, 0x65u8, 0x66u8],
        ExportDeclKind::Quot => &[0x71u8, 0x75u8, 0x6fu8, 0x74u8],
        ExportDeclKind::Ind => &[0x69u8, 0x6eu8, 0x64u8],
        ExportDeclKind::Ctor => &[0x63u8, 0x74u8, 0x6fu8, 0x72u8],
        ExportDeclKind::Rec => &[0x72u8, 0x65u8, 0x63u8],
    };
    n = optb_copy_bytes_into(&mut out, n, tag);
    if !is_mc {
        out[n] = 0u8;
        n = n + 1usize;
    }
    (out, n)
}

/// Encode the complete canonical `DeclDetail` byte payload for tag-only and scalar-only
/// declaration kinds (`Axiom`, `Thm`, `Opaque`, `Def`, `Quot`) into a fixed 48-byte buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 48usize,
))]
pub fn optb_encode_detail_leaf(
    kind: ExportDeclKind,
    mode: DeclHashMode,
    hints: Option<ReducibilityHint>,
    quot: Option<QuotKind>,
) -> ([u8; 48], usize) {
    let mut out = [0u8; 48];
    let (tb, tn) = optb_encode_detail_tag(kind, mode);
    let mut n = optb_copy_bytes_into(&mut out, 0usize, &tb[0usize..tn]);
    let is_optb = match mode {
        DeclHashMode::OptB => true,
        DeclHashMode::Nld1Closure | DeclHashMode::MeaningClosure => false,
    };
    if let Some(h) = hints {
        let (hb, hn) = optb_encode_def_hint(h, is_optb);
        n = optb_copy_bytes_into(&mut out, n, &hb[0usize..hn]);
    } else if let Some(q) = quot {
        let (qb, qn) = optb_encode_quot_detail(q, is_optb);
        n = optb_copy_bytes_into(&mut out, n, &qb[0usize..qn]);
    }
    (out, n)
}

/// Pure `#![no_std]` little-endian 8-byte encoding of `u64`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn optb_u64_le_bytes(v: u64) -> [u8; 8] {
    [
        (v & 0xffu64) as u8,
        ((v >> 8u64) & 0xffu64) as u8,
        ((v >> 16u64) & 0xffu64) as u8,
        ((v >> 24u64) & 0xffu64) as u8,
        ((v >> 32u64) & 0xffu64) as u8,
        ((v >> 40u64) & 0xffu64) as u8,
        ((v >> 48u64) & 0xffu64) as u8,
        ((v >> 56u64) & 0xffu64) as u8,
    ]
}

/// Encode `Ind` trailing scalars `(is_rec, is_reflexive, num_nested)` in canonical LE order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_encode_ind_tail(is_rec: bool, is_reflexive: bool, num_nested: u64) -> [u8; 10] {
    let nb = optb_u64_le_bytes(num_nested);
    [
        if is_rec { 1u8 } else { 0u8 },
        if is_reflexive { 1u8 } else { 0u8 },
        nb[0],
        nb[1],
        nb[2],
        nb[3],
        nb[4],
        nb[5],
        nb[6],
        nb[7],
    ]
}

/// Encode `Rec` scalar block `(num_params, num_indices, num_motives, num_minors, k)` in LE order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_encode_rec_scalars(
    num_params: u64,
    num_indices: u64,
    num_motives: u64,
    num_minors: u64,
    k: bool,
) -> [u8; 33] {
    let mut out = [0u8; 33];
    let p0 = optb_u64_le_bytes(num_params);
    let p1 = optb_u64_le_bytes(num_indices);
    let p2 = optb_u64_le_bytes(num_motives);
    let p3 = optb_u64_le_bytes(num_minors);
    let n1 = optb_copy_bytes_into(&mut out, 0usize, &p0);
    let n2 = optb_copy_bytes_into(&mut out, n1, &p1);
    let n3 = optb_copy_bytes_into(&mut out, n2, &p2);
    let n4 = optb_copy_bytes_into(&mut out, n3, &p3);
    out[n4] = if k { 1u8 } else { 0u8 };
    out
}

/// Composite Verus gate for inserting a name record into `ExportNameArena` (checks strict
/// prior parent ordering, string-segment syntax when `is_str`, and dense vs sparse ID insertion).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_name_record_insert(
    id: u64,
    pre: u64,
    is_str: bool,
    str_bytes: &[u8],
    parent_exists: bool,
    dense_len: usize,
    has_sparse: bool,
    id_exists: bool,
) -> Result<bool, OptionBDagCoreError> {
    if is_str {
        if crate::tcb_parsers::export_dag_parse_core::check_parent_ref_strictly_prior(
            id,
            pre,
            parent_exists,
        )
        .is_err()
        {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
        if crate::tcb_parsers::export_dag_parse_core::validate_export_str_segment(str_bytes)
            .is_err()
        {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    } else if !parent_exists {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    match crate::tcb_parsers::export_dag_parse_core::check_export_id_insert(
        id,
        dense_len,
        has_sparse,
        id_exists,
    ) {
        Ok(is_dense) => Ok(is_dense),
        Err(_) => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Composite Verus gate for acyclic prior level/expr node references during DAG ingestion.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_export_dag_ref_acyclic(
    node_id: u64,
    ref_id: u64,
    ref_exists: bool,
) -> Result<(), OptionBDagCoreError> {
    match crate::tcb_parsers::export_dag_parse_core::check_export_dag_node_acyclic_ref(
        node_id,
        ref_id,
        ref_exists,
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(OptionBDagCoreError::ParseInvalid),
    }
}

/// Composite Verus per-declaration audit gate: verifies protected-namespace authorization,
/// mints [`VerifiedExportDagDeclWitness`], enforces `Quot` header & universe-arity checks,
/// and enforces `Ind` self-containment & nested-pin preconditions when `ind_self` is `Some`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                (!in_protected_ns || is_authorized)
                && spec_decl_witness_kind(w) == kind
                && spec_decl_witness_lp_count(w) == level_params@.len()
                && spec_decl_witness_safe(w),
            Err(_) => true,
        }
))]
pub fn verify_decl_audit_header(
    in_protected_ns: bool,
    is_authorized: bool,
    kind: ExportDeclKind,
    level_params: &[u32],
    has_value: bool,
    quot_kind: Option<QuotKind>,
    quot_name_matches: bool,
    ind_self: Option<(u64, bool, bool)>,
) -> Result<VerifiedExportDagDeclWitness, OptionBDagCoreError> {
    verify_protected_namespace_access(in_protected_ns, is_authorized)?;
    let dw = verify_decl_checked(kind, level_params, has_value, false)?;
    if let Some(q) = quot_kind {
        if crate::lean_kernel_ind_core::check_quot_decl_header_and_arity(
            q.tag(),
            quot_name_matches,
            dw.level_param_count(),
            has_value,
        )
        .is_err()
        {
            return Err(OptionBDagCoreError::ParseInvalid);
        }
    }
    if let Some((num_nested, is_pinned_nested, self_in_all)) = ind_self {
        verify_ind_cross_check_fields(
            has_value,
            num_nested,
            is_pinned_nested,
            self_in_all,
            true,
            true,
        )?;
    }
    Ok(dw)
}

/// Frame a raw NDJSON line (stripping at most one trailing `\n` and `\r`), enforcing
/// `MAX_NOSTD_NDJSON_LINE_BYTES` total raw-line budget.
/// Returns `Ok(None)` on blank lines, `Ok(Some((start, end)))` with `start <= end <= raw.len()`
/// for a framed JSON object span, or `Err(OptionBDagCoreError::ParseInvalid)` on framing/limit errors.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(None) => true,
            Ok(Some((s, e))) => s <= e && e <= raw@.len(),
            Err(_) => true,
        }
))]
pub fn optb_frame_ndjson_line(raw: &[u8]) -> Result<Option<(usize, usize)>, OptionBDagCoreError> {
    let mut slen = raw.len();
    if slen > 0usize && raw[slen - 1usize] == 0x0au8 {
        slen = slen - 1usize;
    }
    if slen > 0usize && raw[slen - 1usize] == 0x0du8 {
        slen = slen - 1usize;
    }
    let stripped = raw.len() - slen;
    if stripped > MAX_NOSTD_NDJSON_LINE_BYTES {
        return Err(OptionBDagCoreError::ParseInvalid);
    }
    let max_body = MAX_NOSTD_NDJSON_LINE_BYTES - stripped;
    match crate::option_b_ndjson_core::verify_ndjson_line_frame(&raw[0usize..slen], max_body) {
        Ok(fr) => {
            let os = fr.object_start();
            let oe = fr.object_end();
            if os <= oe && oe <= slen {
                Ok(Some((os, oe)))
            } else {
                Err(OptionBDagCoreError::ParseInvalid)
            }
        }
        Err(crate::option_b_ndjson_core::NdjsonCoreError::EmptyLine) => Ok(None),
        Err(_) => Err(OptionBDagCoreError::ParseInvalid),
    }
}

// ============================================================================
// Section 11: Verus `#![no_std]` Unescape Buffer, Line Record Driver,
//             Name/Detail/Expr Encoders, and Unified Axiom & Level Gates
// ============================================================================

/// Reject duplicate JSON object keys using verified slice membership against `seen`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_check_unique_key(
    seen: &[[u8; 32]],
    key_hash: &[u8; 32],
) -> Result<(), OptionBDagCoreError> {
    if check_unique_key_not_present(seen, key_hash).is_err() {
        return Err(OptionBDagCoreError::DuplicateKey);
    }
    Ok(())
}

/// Unescape a validated JSON string body `raw` (without outer quotes) into `out` (`out.len() >= raw.len()`).
/// Proves that every JSON escape sequence produces strictly fewer UTF-8 bytes than its source span,
/// guaranteeing `out_len <= raw.len()` with zero heap allocation and zero buffer overrun.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        old(out)@.len() >= raw@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= raw@.len(),
            Err(_) => true,
        }
))]
pub fn optb_unescape_json_bytes(
    raw: &[u8],
    out: &mut [u8],
) -> Result<usize, OptionBDagCoreError> {
    let mut i: usize = 0usize;
    let mut o: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() == old(out)@.len(),
            out@.len() >= raw@.len(),
            0usize <= i <= raw@.len(),
            0usize <= o <= i,
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        if raw[i] == 0x5cu8 {
            let (cp, ni) = decode_json_escape_step(raw, i)?;
            let (buf, blen) = encode_utf8_scalar(cp);
            if ni - i < blen || o > raw.len() - blen {
                return Err(OptionBDagCoreError::InvalidEscape);
            }
            let mut k: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    out@.len() == old(out)@.len(),
                    out@.len() >= raw@.len(),
                    1usize <= blen <= 4usize,
                    0usize <= k <= blen,
                    o <= raw@.len() - blen,
                    o + blen <= ni,
                    ni <= raw@.len(),
                decreases blen - k,
            ))]
            while k < blen {
                out[o + k] = buf[k];
                k = k + 1usize;
            }
            o = o + blen;
            i = ni;
        } else {
            out[o] = raw[i];
            o = o + 1usize;
            i = i + 1usize;
        }
    }
    Ok(o)
}

/// Frame and parse one raw NDJSON line into `(obj_start, obj_end, ParsedNdjsonRecord)`,
/// returning `Ok(None)` on blank lines and `Err(OptionBDagCoreError::LineTooLong)` when
/// line framing or `MAX_NOSTD_NDJSON_LINE_BYTES` fails.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(None) => true,
            Ok(Some((s, e, _))) => s <= e && e <= raw@.len(),
            Err(_) => true,
        }
))]
pub fn optb_parse_ndjson_line_record(
    raw: &[u8],
) -> Result<Option<(usize, usize, ParsedNdjsonRecord)>, OptionBDagCoreError> {
    let span = match optb_frame_ndjson_line(raw) {
        Ok(Some(sp)) => sp,
        Ok(None) => return Ok(None),
        Err(_) => return Err(OptionBDagCoreError::LineTooLong),
    };
    let rec = parse_ndjson_framed_object(&raw[span.0..span.1])?;
    Ok(Some((span.0, span.1, rec)))
}

/// Encode `Ind` detail tag plus `(num_params, num_indices)` in canonical LE order.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 36usize,
))]
pub fn optb_encode_ind_head(
    mode: DeclHashMode,
    num_params: u64,
    num_indices: u64,
) -> ([u8; 36], usize) {
    let mut out = [0u8; 36];
    let (tb, tn) = optb_encode_detail_tag(ExportDeclKind::Ind, mode);
    let mut n = optb_copy_bytes_into(&mut out, 0usize, &tb[0usize..tn]);
    let p0 = optb_u64_le_bytes(num_params);
    let p1 = optb_u64_le_bytes(num_indices);
    n = optb_copy_bytes_into(&mut out, n, &p0);
    n = optb_copy_bytes_into(&mut out, n, &p1);
    (out, n)
}

/// Encode `Ctor` scalar triple `(cidx, num_params, num_fields)` in canonical LE order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_encode_ctor_nums(cidx: u64, num_params: u64, num_fields: u64) -> [u8; 24] {
    let mut out = [0u8; 24];
    let p0 = optb_u64_le_bytes(cidx);
    let p1 = optb_u64_le_bytes(num_params);
    let p2 = optb_u64_le_bytes(num_fields);
    let n1 = optb_copy_bytes_into(&mut out, 0usize, &p0);
    let n2 = optb_copy_bytes_into(&mut out, n1, &p1);
    let _ = optb_copy_bytes_into(&mut out, n2, &p2);
    out
}

/// Encode one `ExportNameArena` segment header `[kind_tag, len_or_num_le64]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_encode_name_seg_header(k: u8, str_len: usize, num_val: u64) -> [u8; 9] {
    let mut out = [0u8; 9];
    out[0] = k;
    let nb = optb_u64_le_bytes(if k == 1u8 { str_len as u64 } else { num_val });
    let _ = optb_copy_bytes_into(&mut out, 1usize, &nb);
    out
}

/// Encode the canonical `OPTB_LEVEL_DIGEST_DOMAIN` + `"param:"` prefix (`30` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_encode_level_param_prefix() -> [u8; 30] {
    let mut out = [0u8; 30];
    let n1 = optb_copy_bytes_into(&mut out, 0usize, &OPTB_LEVEL_DIGEST_DOMAIN);
    let _ = optb_copy_bytes_into(&mut out, n1, &[0x70u8, 0x61u8, 0x72u8, 0x61u8, 0x6du8, 0x3au8]);
    out
}

/// Encode the canonical `OPTB_EXPR_DIGEST_DOMAIN` + `"const:"` (`29` bytes) or `"proj:"` (`28` bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.1 <= 29usize,
))]
pub fn optb_encode_expr_domain_tag(is_proj: bool) -> ([u8; 29], usize) {
    let mut out = [0u8; 29];
    let n1 = optb_copy_bytes_into(&mut out, 0usize, &OPTB_EXPR_DIGEST_DOMAIN);
    let n2 = if is_proj {
        optb_copy_bytes_into(&mut out, n1, &[0x70u8, 0x72u8, 0x6fu8, 0x6au8, 0x3au8])
    } else {
        optb_copy_bytes_into(&mut out, n1, &[0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8, 0x3au8])
    };
    (out, n2)
}

/// Unified pinned-axiom name + digest verification returning `(ok_name, ok_pin, mask_bit)`.
/// When `expected_override` is `Some(exp)`, also enforces `check_export_dag_axiom_whitelist_complete`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_classify_axiom_pin(
    name: &[u8],
    actual: &[u8; 32],
    expected_override: Option<&[u8; 32]>,
) -> (bool, bool, u8) {
    if let Some(exp) = expected_override {
        return match crate::tcb_parsers::export_dag_parse_core::check_export_dag_axiom_whitelist_complete(
            name,
            actual,
            exp,
        ) {
            Ok(bit) => (true, true, bit),
            Err(
                crate::tcb_parsers::export_dag_parse_core::ExportDagParseCoreError::InvalidHexDigest,
            ) => (true, false, 0u8),
            Err(_) => (false, false, 0u8),
        };
    }
    match verify_pinned_axiom_name_and_digest(name, actual) {
        Ok(bit) => (true, true, bit),
        Err(OptionBDagCoreError::ForgedAxiomDigest) => (true, false, 0u8),
        Err(_) => (false, false, 0u8),
    }
}

/// Verus-verified single-step level-matching rule (`exp_tag`: 0=Zero, 1=Succ, 2=Max, 3=IMax, 4=Param).
/// Returns `Ok((next_depth, arity, child0, child1))` where `arity == 0` means matched leaf.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((nd, ar, _, _)) => depth <= MAX_NOSTD_EXPR_DEPTH && nd == depth + 1usize && ar <= 2u8,
            Err(_) => true,
        }
))]
pub fn optb_match_level_step(
    depth: usize,
    act: Option<ExportLevel>,
    exp_tag: u8,
    param_name_matches: bool,
) -> Result<(usize, u8, u64, u64), OptionBDagCoreError> {
    let nd = check_export_expr_depth(depth)?;
    let Some(lv) = act else {
        return Err(OptionBDagCoreError::StatementMismatch);
    };
    match lv {
        ExportLevel::Zero => {
            if exp_tag == 0u8 {
                Ok((nd, 0u8, 0u64, 0u64))
            } else {
                Err(OptionBDagCoreError::StatementMismatch)
            }
        }
        ExportLevel::Succ(a) => {
            if exp_tag == 1u8 {
                Ok((nd, 1u8, a, 0u64))
            } else {
                Err(OptionBDagCoreError::StatementMismatch)
            }
        }
        ExportLevel::Max(a1, a2) => {
            if exp_tag == 2u8 {
                Ok((nd, 2u8, a1, a2))
            } else {
                Err(OptionBDagCoreError::StatementMismatch)
            }
        }
        ExportLevel::IMax(a1, a2) => {
            if exp_tag == 3u8 {
                Ok((nd, 2u8, a1, a2))
            } else {
                Err(OptionBDagCoreError::StatementMismatch)
            }
        }
        ExportLevel::Param(_) => {
            if exp_tag == 4u8 && param_name_matches {
                Ok((nd, 0u8, 0u64, 0u64))
            } else {
                Err(OptionBDagCoreError::StatementMismatch)
            }
        }
    }
}

// ============================================================================
// Section 12: Verus `#![no_std]` Constructors, Closure-Dep Gate, and AST Leaf Helpers
// ============================================================================

/// Maximum `MData` wrapper hops stripped by `smdata` (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_OPTB_MDATA_HOPS: usize = 64usize;

/// Verified positional constructor for [`crate::dag_scc_core::IndBlockMemberDesc`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn optb_ind_member_desc(
    kind: crate::dag_scc_core::IndBlockMemberKind,
    name: u32,
    induct: u32,
    all_start: usize,
    all_len: usize,
    listed_in_parent_ctors: bool,
) -> crate::dag_scc_core::IndBlockMemberDesc {
    crate::dag_scc_core::IndBlockMemberDesc {
        kind,
        name,
        induct,
        all_start,
        all_len,
        listed_in_parent_ctors,
    }
}

impl BeTask {
    /// Verified root task constructor for `List` type validation.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn check_list(id: u64, layout: ByteListLayout, lets: bool) -> Self {
        Self::CheckList {
            id,
            env: 0u32,
            layout,
            lets,
        }
    }

    /// Verified root task constructor for `List UInt8` / `List (List UInt8)` decoding.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn decode_list(id: u64, layout: ByteListLayout) -> Self {
        Self::DecodeList {
            id,
            env: 0u32,
            layout,
        }
    }
}

impl BeNodeView {
    /// Construct a verified [`BeNodeView::Const`] classifying `name_bytes` and saturating `us_len`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn const_node(
        name: u32,
        name_bytes: &[u8],
        us_len: usize,
        us0_zero: bool,
        mono_val: Option<u64>,
    ) -> Self {
        let clamped: u8 = if us_len > 255usize { 255u8 } else { us_len as u8 };
        Self::Const {
            name,
            tag: classify_be_const_tag(name_bytes),
            us_len: clamped,
            us0_zero,
            mono_val,
        }
    }
}

/// Fail-closed closure gate: every constant dependency of the audited theorem/def must be
/// either in the pinned base-closure `authorized` set or in `value_bound_defs`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (in_authorized || in_value_bound),
        res.is_err() ==> res == Err(OptionBDagCoreError::UnboundConst),
))]
pub const fn optb_verify_dep_in_closure(
    in_authorized: bool,
    in_value_bound: bool,
) -> Result<(), OptionBDagCoreError> {
    if in_authorized || in_value_bound {
        Ok(())
    } else {
        Err(OptionBDagCoreError::UnboundConst)
    }
}

/// Canonical 4-byte transitive-digest dependency tag (`"dep:"` for local decls, `"ext:"` for external).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn optb_tdig_dep_tag(is_local: bool) -> [u8; 4] {
    if is_local {
        [0x64u8, 0x65u8, 0x70u8, 0x3au8]
    } else {
        [0x65u8, 0x78u8, 0x74u8, 0x3au8]
    }
}

/// Fail-closed `ConstLevels` AST match check (`name_ok && actual_len == expected_len && levels_ok`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (name_ok && actual_len == expected_len && levels_ok),
        res.is_err() ==> res == Err(OptionBDagCoreError::StatementMismatch),
))]
pub const fn optb_verify_const_levels_match(
    name_ok: bool,
    actual_len: usize,
    expected_len: usize,
    levels_ok: bool,
) -> Result<(), OptionBDagCoreError> {
    if name_ok && actual_len == expected_len && levels_ok {
        Ok(())
    } else {
        Err(OptionBDagCoreError::StatementMismatch)
    }
}
