//! Verus-verified `#![no_std]` Lean 4.35 `infer_type` Typing Guards (Sort/Pi/App/Let/
//! Proj/Literal), Mutual-SCC Strict Positivity over `Ind.all`, Constructor/Recursor
//! Telescope Arity Matching, `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS` Admission Guard,
//! `PINNED_LEAN435_NAT_DIGEST`/`STRING_DIGEST` Literal Pins, and Permitted-Axiom Subset
//! (`⊆ [propext, Classical.choice, Quot.sound]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::dag_scc_core::is_valid_struct_proj_target;
#[cfg(verus_keep_ghost)]
use crate::dag_scc_core::spec_is_valid_struct_proj_target;

/// End-to-end Verus-verified `#![no_std]` Lean 4.35 CIC kernel driver core (`r[KDRV-E2E-01]`).
#[path = "lean_kernel_driver_core.rs"]
pub mod driver;

/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digest for `Init.Prelude.Nat`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_DIGEST: [u8; 32] = [
    0x6d, 0x89, 0xb8, 0x85, 0xa6, 0xae, 0x3c, 0x9b, 0x7f, 0x63, 0x53, 0xf2, 0x6f, 0xfa, 0x67, 0xf6,
    0x0b, 0xdb, 0xa5, 0xa3, 0xca, 0xcd, 0x84, 0x0d, 0x24, 0x6e, 0xbf, 0xa4, 0x2b, 0x61, 0xda, 0x57,
];

/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digest for `Init.Prelude.String`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_STRING_DIGEST: [u8; 32] = [
    0xff, 0x93, 0x9c, 0xd7, 0x49, 0xf3, 0x2c, 0x89, 0xe0, 0x78, 0xbb, 0xc8, 0x2d, 0x1a, 0x52, 0x5f,
    0x75, 0x56, 0x68, 0x57, 0x63, 0xc8, 0x27, 0x9a, 0x9c, 0xcf, 0xbf, 0x74, 0x06, 0x69, 0x5b, 0xa6,
];

/// Compiled-in pinned Lean 4.35 Merkle digests for the 8 fast-path `Nat.*` operations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_ADD_DIGEST: [u8; 32] = [
    0x50, 0x89, 0x2b, 0xd3, 0x69, 0x44, 0x6b, 0xe7, 0xeb, 0xf6, 0x9b, 0x0b, 0xfa, 0x4f, 0x8c, 0xbc,
    0xab, 0xa5, 0x3f, 0x2c, 0xf0, 0xc9, 0x12, 0xf5, 0x45, 0x84, 0x38, 0x7d, 0x2d, 0x50, 0xc5, 0xbd,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_SUB_DIGEST: [u8; 32] = [
    0x1f, 0xfe, 0xc8, 0x6f, 0x3e, 0x94, 0xab, 0xa1, 0xf4, 0x7d, 0x17, 0x7b, 0xff, 0xe2, 0xe6, 0x4e,
    0xf4, 0x7c, 0xc6, 0x91, 0xfc, 0xa3, 0x2e, 0x58, 0xb5, 0x94, 0x76, 0xb5, 0xcd, 0xa4, 0x1b, 0x66,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_MUL_DIGEST: [u8; 32] = [
    0xba, 0x41, 0xd3, 0x1c, 0x81, 0x4c, 0x16, 0x77, 0x29, 0xd4, 0xa7, 0xfc, 0x06, 0xf9, 0x05, 0x29,
    0xaf, 0xab, 0x70, 0x07, 0x46, 0x28, 0x71, 0xe0, 0xb5, 0x4b, 0xa0, 0x77, 0x4e, 0x1d, 0xc0, 0x7d,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_DIV_DIGEST: [u8; 32] = [
    0xb4, 0xa1, 0xd0, 0xfd, 0x5f, 0x38, 0xd4, 0xcc, 0x3d, 0x4c, 0x36, 0x6b, 0x2c, 0xa1, 0xa2, 0xd5,
    0x1c, 0xdf, 0x67, 0x96, 0x77, 0xe4, 0x91, 0x91, 0x18, 0x30, 0x8b, 0xf2, 0xbf, 0x23, 0x1a, 0xd6,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_MOD_DIGEST: [u8; 32] = [
    0xf5, 0x40, 0xb1, 0x8d, 0x3b, 0xaa, 0xb7, 0xee, 0x3a, 0x06, 0x42, 0x48, 0x2d, 0x4d, 0xd7, 0x1a,
    0xf2, 0x0e, 0x30, 0xcc, 0x2b, 0x07, 0x29, 0x66, 0xde, 0x8d, 0xbd, 0x8d, 0xc8, 0x88, 0x38, 0x0e,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_POW_DIGEST: [u8; 32] = [
    0x89, 0x41, 0xbf, 0xbc, 0x5d, 0x82, 0xb8, 0x8e, 0x81, 0xa6, 0x05, 0x9f, 0xf3, 0x17, 0xc9, 0xfd,
    0x3f, 0xeb, 0xe7, 0x02, 0x7b, 0x71, 0x41, 0xc2, 0x17, 0x8b, 0x96, 0xe3, 0x4e, 0x46, 0x17, 0x73,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_BEQ_DIGEST: [u8; 32] = [
    0x49, 0xbc, 0x06, 0xa4, 0xca, 0x04, 0x8d, 0x8e, 0x8d, 0x52, 0x37, 0x43, 0x62, 0x25, 0x94, 0xa1,
    0x60, 0x27, 0xa1, 0x02, 0xf9, 0xbb, 0x8d, 0x8a, 0x88, 0x48, 0x3f, 0x02, 0x66, 0xa0, 0xd1, 0x3f,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_LEAN435_NAT_BLE_DIGEST: [u8; 32] = [
    0x1a, 0x10, 0x54, 0xe9, 0x2e, 0x03, 0xa2, 0x7d, 0x85, 0x05, 0xf7, 0x09, 0x7b, 0xb2, 0xaf, 0x11,
    0x2b, 0x6a, 0x44, 0xc4, 0x5d, 0xe2, 0x96, 0x88, 0xd5, 0x56, 0x64, 0xbb, 0x66, 0xf6, 0x2d, 0x6c,
];

/// Compiled-in pinned Lean 4.35 transitive Merkle digests for the 3 permitted axioms
/// (`propext`, `Classical.choice`, `Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_AXIOM_PROPEXT_DIGEST: [u8; 32] = [
    0x05, 0x8e, 0xd4, 0x2b, 0xc1, 0xc2, 0x43, 0x99, 0x45, 0x69, 0x7c, 0xae, 0xd0, 0xa1, 0xd8, 0x05,
    0x85, 0x77, 0x1f, 0x64, 0xff, 0xaf, 0x84, 0xe9, 0x3b, 0x7e, 0x97, 0x1f, 0xf3, 0x34, 0xf9, 0x7a,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST: [u8; 32] = [
    0x33, 0xf8, 0x56, 0x06, 0xa1, 0x92, 0x82, 0x4c, 0xba, 0x6f, 0xbd, 0xe9, 0x75, 0xf0, 0xd5, 0x3a,
    0x9f, 0x46, 0x41, 0xe5, 0x13, 0x31, 0xfe, 0x90, 0xd8, 0x0f, 0xb2, 0xfd, 0x37, 0xb6, 0x5b, 0x52,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_AXIOM_QUOT_SOUND_DIGEST: [u8; 32] = [
    0xa6, 0x1d, 0x69, 0x83, 0x3b, 0xaf, 0x16, 0x30, 0x8c, 0xb4, 0x65, 0x5d, 0x5e, 0xe1, 0xab, 0x26,
    0x3f, 0xfe, 0x73, 0xbd, 0x63, 0xf8, 0x50, 0xf5, 0xf3, 0x29, 0xe7, 0xb9, 0x40, 0xdd, 0xd6, 0x51,
];

/// Closed enum of the ONLY three axioms permitted in canonical Noble Lean 4.35 exports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PermittedAxiomKind {
    Propext,
    ClassicalChoice,
    QuotSound,
}

/// Closed enum of the 8 compiled-in pinned Lean 4.35 `Lean.Syntax` nested-inductive declarations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PinnedNestedDeclKind {
    LeanSyntax,
    LeanSyntaxMissing,
    LeanSyntaxNode,
    LeanSyntaxAtom,
    LeanSyntaxIdent,
    LeanSyntaxRec,
    LeanSyntaxRec1,
    LeanSyntaxRec2,
}

/// Compiled-in `(merkle_digest, detail_digest)` pins for the 8 `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_SYNTAX_MERKLE: [u8; 32] = [
    0xdf, 0x08, 0xf2, 0x3b, 0x1d, 0x5b, 0x7c, 0x72, 0xac, 0xa8, 0x8e, 0x53, 0x53, 0x29, 0x62, 0x98,
    0x00, 0xee, 0xb3, 0x57, 0x29, 0x92, 0x64, 0x2c, 0xa4, 0x3b, 0xc9, 0x44, 0x86, 0x75, 0xbe, 0x8a,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_SYNTAX_DETAIL: [u8; 32] = [
    0xf0, 0x28, 0xcf, 0x80, 0xc2, 0x59, 0x35, 0x82, 0xe1, 0xce, 0x36, 0xd6, 0x08, 0x87, 0xb0, 0x8a,
    0xdd, 0x9d, 0x73, 0x75, 0x38, 0xc4, 0xc0, 0xfe, 0x77, 0x3e, 0x9e, 0xc6, 0xcd, 0x2f, 0x76, 0x50,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_MISSING_MERKLE: [u8; 32] = [
    0xdf, 0xf9, 0xf8, 0x46, 0xf1, 0xf0, 0x14, 0x4c, 0x4b, 0x12, 0xdf, 0x1d, 0x75, 0xa2, 0x8b, 0x35,
    0x79, 0x42, 0xcd, 0x8f, 0x35, 0x6a, 0x74, 0x68, 0x65, 0x41, 0x6e, 0x6b, 0x6c, 0xa4, 0xb5, 0x44,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_MISSING_DETAIL: [u8; 32] = [
    0xb9, 0xcc, 0x87, 0x3a, 0x15, 0xf3, 0x4e, 0xa9, 0x28, 0x78, 0x8c, 0xa4, 0xf7, 0x42, 0xe5, 0x1b,
    0x89, 0xe7, 0x88, 0xb3, 0x1f, 0x5d, 0x84, 0x58, 0xc7, 0x74, 0x23, 0x60, 0xb5, 0xf7, 0x7a, 0xa6,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_NODE_MERKLE: [u8; 32] = [
    0xfa, 0xfe, 0x74, 0xdf, 0x15, 0x9d, 0x17, 0x9b, 0x93, 0x95, 0x0a, 0xd7, 0xee, 0xe3, 0xd3, 0x84,
    0xc1, 0xb6, 0x92, 0x78, 0xe3, 0xc6, 0x69, 0x97, 0x6a, 0xe2, 0x1a, 0x7c, 0x03, 0x46, 0x1f, 0xbf,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_NODE_DETAIL: [u8; 32] = [
    0x02, 0x69, 0x4a, 0xcb, 0x56, 0xd0, 0x01, 0xdb, 0x57, 0x66, 0xb1, 0xec, 0x7b, 0x44, 0x34, 0xe3,
    0xf2, 0x2a, 0x48, 0x68, 0x91, 0x2b, 0x39, 0x68, 0x33, 0xe8, 0x02, 0x7b, 0x5d, 0xcd, 0xfa, 0x46,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_ATOM_MERKLE: [u8; 32] = [
    0x21, 0x28, 0x55, 0x14, 0xb1, 0x37, 0x21, 0x91, 0x3f, 0x49, 0x28, 0x45, 0x9c, 0x9e, 0x2f, 0x34,
    0x00, 0xb7, 0x61, 0xd8, 0xdb, 0xd4, 0x9c, 0x12, 0xfb, 0xaa, 0x43, 0xfa, 0x2b, 0x78, 0xb2, 0x6e,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_ATOM_DETAIL: [u8; 32] = [
    0xb3, 0xac, 0x19, 0xfd, 0x98, 0x75, 0x6a, 0xdd, 0x6b, 0x44, 0xe1, 0xe4, 0xf2, 0xb2, 0x53, 0x3a,
    0xb6, 0x6a, 0xde, 0x1c, 0xeb, 0x5f, 0x49, 0x8f, 0x3f, 0xed, 0x71, 0x89, 0xb8, 0x18, 0x88, 0xa1,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_IDENT_MERKLE: [u8; 32] = [
    0xcd, 0xc5, 0x1d, 0xb1, 0xcd, 0x53, 0x7f, 0x99, 0x73, 0xdf, 0xf3, 0x5e, 0x20, 0x4f, 0x56, 0x9b,
    0xe7, 0x39, 0xd6, 0x28, 0x63, 0x5f, 0x09, 0x78, 0xf5, 0x20, 0x62, 0x6f, 0xe2, 0x02, 0x26, 0x9f,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_IDENT_DETAIL: [u8; 32] = [
    0xc0, 0x53, 0x56, 0x6d, 0x96, 0xb4, 0xa5, 0x76, 0x99, 0x16, 0x23, 0xb8, 0xc6, 0xe2, 0xda, 0xd1,
    0x00, 0xeb, 0x6f, 0x0a, 0x1d, 0xf7, 0xa3, 0x61, 0xb8, 0xb6, 0x9f, 0xe5, 0x4f, 0xaf, 0x79, 0x9c,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC_MERKLE: [u8; 32] = [
    0xd1, 0xff, 0xf1, 0xbb, 0x4e, 0x73, 0x56, 0xb9, 0x45, 0x75, 0xc4, 0xa0, 0xbc, 0xed, 0xed, 0xbb,
    0x84, 0x7c, 0xff, 0xba, 0x4b, 0xe4, 0xf7, 0x62, 0xeb, 0x28, 0xee, 0xd6, 0xfe, 0x65, 0xea, 0xbe,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC_DETAIL: [u8; 32] = [
    0x05, 0xc1, 0xa3, 0xcd, 0xfb, 0xab, 0x3e, 0x93, 0xd0, 0x99, 0x0d, 0xc4, 0xc2, 0xf8, 0x4f, 0x24,
    0x9c, 0xca, 0x19, 0x07, 0xa6, 0x16, 0x36, 0xdd, 0x43, 0xa0, 0x5a, 0xa4, 0xfa, 0x63, 0x6f, 0xb5,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC1_MERKLE: [u8; 32] = [
    0x16, 0x7a, 0x45, 0x7e, 0x1e, 0x1e, 0xba, 0xbe, 0x0e, 0x19, 0x4d, 0x0d, 0x6e, 0xcd, 0xd1, 0x09,
    0xac, 0xdc, 0xc2, 0x15, 0x3d, 0x2b, 0xdb, 0x2f, 0xa9, 0x71, 0x78, 0x65, 0x65, 0x73, 0x08, 0x59,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC1_DETAIL: [u8; 32] = [
    0x59, 0x66, 0x69, 0x68, 0xe2, 0x83, 0x0b, 0xb5, 0x27, 0xd2, 0x05, 0x6a, 0xff, 0x40, 0x2d, 0xef,
    0x52, 0xf8, 0x83, 0x25, 0x3b, 0x90, 0xb8, 0x1e, 0x4e, 0x7c, 0x35, 0x84, 0xcc, 0x20, 0x45, 0xa7,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC2_MERKLE: [u8; 32] = [
    0x5f, 0xa5, 0x48, 0x34, 0xc9, 0x35, 0x51, 0xac, 0x9d, 0xc7, 0x2b, 0x5e, 0x44, 0x95, 0xfa, 0x25,
    0xe2, 0x4a, 0xbf, 0xb4, 0x27, 0x87, 0x27, 0xd4, 0x4c, 0x91, 0x8b, 0x86, 0x87, 0x73, 0xc0, 0x2c,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_NESTED_REC2_DETAIL: [u8; 32] = [
    0x21, 0x6f, 0x4b, 0xe7, 0x83, 0x6e, 0x54, 0x1b, 0xdd, 0xba, 0xfd, 0x1d, 0x96, 0x98, 0xd3, 0x35,
    0xaf, 0xdf, 0xa2, 0x4d, 0xc9, 0x41, 0xe8, 0x57, 0xec, 0x09, 0x61, 0xd0, 0x73, 0x7d, 0x7a, 0xfd,
];

/// Fail-closed error codes returned by the Verus-verified typing, positivity, and pin core.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndCoreError {
    LevelArityMismatch,
    NotAType,
    NotAFunction,
    TypeMismatch,
    TheoremNotProp,
    InvalidNatLit,
    UnpinnedLiteralType,
    InvalidProj,
    IllegalPropElim,
    InvalidInd,
    InvalidCtor,
    InvalidRec,
    NonStrictlyPositive,
    UnpinnedNestedInductive,
    ForbiddenAxiom,
    ForgedAxiomDigest,
}

/// Closed enum classifying one recursive step of `check_strictly_positive` over `Ind.all`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictPosOccurrence {
    NoIndMention,
    ForallArrow {
        dom_mentions_ind: bool,
    },
    AppliedHead {
        head_is_const: bool,
        head_in_ind_all: bool,
        us_len: usize,
        ind_lps_len: usize,
        all_us_eq_params: bool,
        args_len: usize,
        target_num_params: u64,
        target_num_indices: u64,
        param_fvs_len: usize,
        all_params_def_eq: bool,
        any_index_mentions_ind: bool,
    },
}

/// POD input for `check_proj_typing_guard`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjTypingInput {
    pub ind_matches_type_name: bool,
    pub is_rec: bool,
    pub num_indices: u64,
    pub ctors_len: usize,
    pub all_len: usize,
    pub num_nested: u64,
    pub ty_args_len: usize,
    pub num_params: u64,
    pub proj_idx: u64,
    pub num_fields: u64,
    pub ind_us_len: usize,
    pub ctor_lps_len: usize,
}

/// POD input for `validate_rec_telescope_and_elim`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecTelescopeInput {
    pub has_value_expr: bool,
    pub all_len: usize,
    pub num_params: u64,
    pub ind_num_params: u64,
    pub num_indices: u64,
    pub ind_num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub total_minors: u64,
    pub rules_len: usize,
    pub target_ctors_len: usize,
    pub ind_is_prop: bool,
    pub can_large_elim: bool,
    pub k_flag: bool,
    pub k_single_ctor_zero_fields: bool,
}

/// Verified elimination universe mode returned by `validate_rec_telescope_and_elim`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecElimMode {
    /// Recursor eliminates strictly into `Prop` (`Sort 0`).
    PropOnly,
    /// Recursor carries an extra leading universe parameter (`rec_lps[0]`) for large elimination.
    LargeElimParam,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Exact 32-byte equality predicate.
pub open spec fn spec_bytes32_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == 32
        && b.len() == 32
        && forall|i: int| #![trigger a[i], b[i]] 0 <= i < 32 ==> a[i] == b[i]
}

/// Exact slice equality predicate for `u32` sequences.
pub open spec fn spec_u32_seq_eq(a: Seq<u32>, b: Seq<u32>) -> bool {
    a.len() == b.len()
        && forall|i: int| #![trigger a[i], b[i]] 0 <= i < a.len() ==> a[i] == b[i]
}

/// Exact suffix equality `a[1..] == b[..]` for polymorphic recursor `levelParams`.
pub open spec fn spec_u32_tail_eq(a: Seq<u32>, b: Seq<u32>) -> bool {
    a.len() == b.len() + 1
        && forall|i: int| #![trigger b[i]] 0 <= i < b.len() ==> a[i + 1] == b[i]
}

/// Exact pairwise distinctness predicate on a `u32` sequence.
pub open spec fn spec_all_distinct_u32(s: Seq<u32>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i] != s[j]
}

/// Exact membership predicate on a `u32` sequence.
pub open spec fn spec_mem_u32(s: Seq<u32>, x: u32) -> bool {
    exists|i: int| #![trigger s[i]] 0 <= i < s.len() && s[i] == x
}

/// Exact ASCII digit `'0'..='9'` predicate.
pub open spec fn spec_is_dec_digit(b: u8) -> bool {
    0x30u8 <= b && b <= 0x39u8
}

/// Canonical decimal natural literal predicate (`[P0-2]`):
/// non-empty, all ASCII digits, and no leading `'0'` when length > 1 (`"00"` rejected).
pub open spec fn spec_is_canonical_dec_nat(bytes: Seq<u8>) -> bool {
    bytes.len() > 0
        && (bytes.len() == 1 || bytes[0] != 0x30u8)
        && forall|i: int| #![trigger bytes[i]] 0 <= i < bytes.len() ==> spec_is_dec_digit(bytes[i])
}

/// Exact byte-sequence match for `"propext"` (`[0x70, 0x72, 0x6f, 0x70, 0x65, 0x78, 0x74]`).
pub open spec fn spec_is_propext_name(s: Seq<u8>) -> bool {
    s.len() == 7
        && s[0] == 0x70u8 && s[1] == 0x72u8 && s[2] == 0x6fu8 && s[3] == 0x70u8
        && s[4] == 0x65u8 && s[5] == 0x78u8 && s[6] == 0x74u8
}

/// Exact byte-sequence match for `"Classical.choice"`.
pub open spec fn spec_is_classical_choice_name(s: Seq<u8>) -> bool {
    s.len() == 16
        && s[0] == 0x43u8 && s[1] == 0x6cu8 && s[2] == 0x61u8 && s[3] == 0x73u8
        && s[4] == 0x73u8 && s[5] == 0x69u8 && s[6] == 0x63u8 && s[7] == 0x61u8
        && s[8] == 0x6cu8 && s[9] == 0x2eu8 && s[10] == 0x63u8 && s[11] == 0x68u8
        && s[12] == 0x6fu8 && s[13] == 0x69u8 && s[14] == 0x63u8 && s[15] == 0x65u8
}

/// Exact byte-sequence match for `"Quot.sound"`.
pub open spec fn spec_is_quot_sound_name(s: Seq<u8>) -> bool {
    s.len() == 10
        && s[0] == 0x51u8 && s[1] == 0x75u8 && s[2] == 0x6fu8 && s[3] == 0x74u8
        && s[4] == 0x2eu8 && s[5] == 0x73u8 && s[6] == 0x6fu8 && s[7] == 0x75u8
        && s[8] == 0x6eu8 && s[9] == 0x64u8
}

/// Exact permitted-axiom subset specification: ONLY `propext`, `Classical.choice`, `Quot.sound`.
pub open spec fn spec_permitted_axiom_kind(s: Seq<u8>) -> Option<PermittedAxiomKind> {
    if spec_is_propext_name(s) {
        Some(PermittedAxiomKind::Propext)
    } else if spec_is_classical_choice_name(s) {
        Some(PermittedAxiomKind::ClassicalChoice)
    } else if spec_is_quot_sound_name(s) {
        Some(PermittedAxiomKind::QuotSound)
    } else {
        None
    }
}

/// Expected compiled-in 32-byte Merkle digest for a permitted axiom.
pub open spec fn spec_permitted_axiom_digest(k: PermittedAxiomKind) -> Seq<u8> {
    match k {
        PermittedAxiomKind::Propext => PINNED_AXIOM_PROPEXT_DIGEST@,
        PermittedAxiomKind::ClassicalChoice => PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST@,
        PermittedAxiomKind::QuotSound => PINNED_AXIOM_QUOT_SOUND_DIGEST@,
    }
}

/// Expected `(merkle, detail)` digests for a pinned `Lean.Syntax` nested-inductive declaration.
pub open spec fn spec_pinned_nested_merkle(k: PinnedNestedDeclKind) -> Seq<u8> {
    match k {
        PinnedNestedDeclKind::LeanSyntax => PINNED_NESTED_SYNTAX_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxMissing => PINNED_NESTED_MISSING_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxNode => PINNED_NESTED_NODE_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxAtom => PINNED_NESTED_ATOM_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxIdent => PINNED_NESTED_IDENT_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxRec => PINNED_NESTED_REC_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxRec1 => PINNED_NESTED_REC1_MERKLE@,
        PinnedNestedDeclKind::LeanSyntaxRec2 => PINNED_NESTED_REC2_MERKLE@,
    }
}

pub open spec fn spec_pinned_nested_detail(k: PinnedNestedDeclKind) -> Seq<u8> {
    match k {
        PinnedNestedDeclKind::LeanSyntax => PINNED_NESTED_SYNTAX_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxMissing => PINNED_NESTED_MISSING_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxNode => PINNED_NESTED_NODE_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxAtom => PINNED_NESTED_ATOM_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxIdent => PINNED_NESTED_IDENT_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxRec => PINNED_NESTED_REC_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxRec1 => PINNED_NESTED_REC1_DETAIL@,
        PinnedNestedDeclKind::LeanSyntaxRec2 => PINNED_NESTED_REC2_DETAIL@,
    }
}

/// Complete strict-positivity step predicate over `Ind.all`.
pub open spec fn spec_strict_pos_step_ok(occ: StrictPosOccurrence) -> bool {
    match occ {
        StrictPosOccurrence::NoIndMention => true,
        StrictPosOccurrence::ForallArrow { dom_mentions_ind } => !dom_mentions_ind,
        StrictPosOccurrence::AppliedHead {
            head_is_const,
            head_in_ind_all,
            us_len,
            ind_lps_len,
            all_us_eq_params,
            args_len,
            target_num_params,
            target_num_indices,
            param_fvs_len,
            all_params_def_eq,
            any_index_mentions_ind,
        } => {
            head_is_const
                && head_in_ind_all
                && us_len == ind_lps_len
                && all_us_eq_params
                && (param_fvs_len as int) == (target_num_params as int)
                && (args_len as int) == (target_num_params as int) + (target_num_indices as int)
                && all_params_def_eq
                && !any_index_mentions_ind
        },
    }
}

/// Complete nested-inductive admission predicate:
/// - `num_nested == 0` requires no nested pin,
/// - `num_nested != 0` requires `!is_delta_decl && is_rec && decl_is_pinned && parent_is_pinned`.
pub open spec fn spec_nested_admission_ok(
    num_nested: u64,
    is_rec: bool,
    is_delta_decl: bool,
    decl_is_pinned_nested: bool,
    parent_is_pinned_nested: bool,
) -> bool {
    num_nested == 0u64
        || (!is_delta_decl && is_rec && decl_is_pinned_nested && parent_is_pinned_nested)
}

/// Proves that any non-pinned `num_nested != 0` inductive OR any delta `num_nested != 0`
/// inductive is strictly rejected.
pub proof fn lemma_unpinned_or_delta_nested_always_rejected(
    num_nested: u64,
    is_rec: bool,
    is_delta_decl: bool,
    decl_is_pinned_nested: bool,
    parent_is_pinned_nested: bool,
)
    requires
        num_nested != 0u64,
        is_delta_decl || !is_rec || !decl_is_pinned_nested || !parent_is_pinned_nested,
    ensures
        !spec_nested_admission_ok(
            num_nested,
            is_rec,
            is_delta_decl,
            decl_is_pinned_nested,
            parent_is_pinned_nested,
        ),
{
}

/// Proves that negative occurrence of an inductive to the left of an arrow is NEVER admitted.
pub proof fn lemma_negative_arrow_occurrence_rejected()
    ensures
        !spec_strict_pos_step_ok(StrictPosOccurrence::ForallArrow {
            dom_mentions_ind: true,
        }),
{
}

/// Exact Lean 4 recursor K-like reduction flag invariant:
/// `declared_k` MUST equal `(ind_is_prop && block_ind_count == 1 && ctor_count == 1 && single_ctor_zero_fields)`.
pub open spec fn spec_rec_k_flag_exact(
    ind_is_prop: bool,
    block_ind_count: usize,
    ctor_count: usize,
    single_ctor_zero_fields: bool,
    declared_k: bool,
) -> bool {
    declared_k
        == (ind_is_prop && block_ind_count == 1usize && ctor_count == 1usize && single_ctor_zero_fields)
}

/// Universal refutation lemma for forged recursor `k` flags:
/// (a) `k=true` on 0-ctor `Prop` (`MyFalse.rec`) is ALWAYS rejected,
/// (b) `k=false` on 1-ctor 0-field `Prop` (`MyTrue.rec`/`Eq.rec`) is ALWAYS rejected,
/// (c) `k=true` on non-`Prop` or mutual blocks (`block_ind_count != 1`) is ALWAYS rejected.
pub proof fn lemma_refutation_rec_k_flag_forgeries()
    ensures
        forall|block_ind_count: usize, single_ctor_zero_fields: bool|
            !#[trigger] spec_rec_k_flag_exact(true, block_ind_count, 0usize, single_ctor_zero_fields, true),
        !spec_rec_k_flag_exact(true, 1usize, 1usize, true, false),
        forall|ind_is_prop: bool, block_ind_count: usize, ctor_count: usize, single_ctor_zero_fields: bool|
            (!ind_is_prop || block_ind_count != 1usize)
                ==> !#[trigger] spec_rec_k_flag_exact(
                    ind_is_prop,
                    block_ind_count,
                    ctor_count,
                    single_ctor_zero_fields,
                    true,
                ),
{
}

/// Exact Lean 4 inductive `isRec` and mutual-sibling agreement predicate:
/// all siblings in `Ind.all` must agree on `isRec`, and a non-nested `isRec=true` inductive
/// MUST have at least one recursive constructor field in `Ind.all`.
pub open spec fn spec_ind_is_rec_and_siblings_exact(
    declared_is_rec: bool,
    sibling_is_rec_all_match: bool,
    is_nested: bool,
    has_recursive_ctor_field: bool,
) -> bool {
    sibling_is_rec_all_match && (!declared_is_rec || is_nested || has_recursive_ctor_field)
}

/// Universal refutation lemma for forged `isRec` flags:
/// forged `isRec=true` on non-recursive non-nested inductives AND sibling `isRec` mismatches
/// are ALWAYS rejected.
pub proof fn lemma_refutation_ind_is_rec_forgeries()
    ensures
        forall|sibling_is_rec_all_match: bool|
            !#[trigger] spec_ind_is_rec_and_siblings_exact(true, sibling_is_rec_all_match, false, false),
        forall|declared_is_rec: bool, is_nested: bool, has_recursive_ctor_field: bool|
            !#[trigger] spec_ind_is_rec_and_siblings_exact(
                declared_is_rec,
                false,
                is_nested,
                has_recursive_ctor_field,
            ),
{
}

/// Exact Lean 4 `Prop` -> `Type` large-elimination soundness predicate (subsingleton elimination):
/// large elimination out of a `Prop` (or potentially-`Prop`) inductive into non-`Prop` is
/// permitted ONLY for a single non-mutual inductive (`block_ind_count == 1`) with either
/// `0` constructors (`False`/`Empty`) or `1` constructor whose fields are all `Prop` or index-bound.
pub open spec fn spec_prop_large_elim_sound(
    ind_is_prop: bool,
    elim_into_prop: bool,
    block_ind_count: usize,
    ctor_count: usize,
    ctor_fields_all_prop_or_index_bound: bool,
) -> bool {
    !ind_is_prop
        || elim_into_prop
        || (block_ind_count == 1usize
            && (ctor_count == 0usize
                || (ctor_count == 1usize && ctor_fields_all_prop_or_index_bound)))
}

/// Universal refutation lemma for unsound `Prop -> Type` large elimination:
/// `Bool`-in-`Prop` (`ctor_count == 2`), 1-ctor `Prop` with non-`Prop`/non-index data fields,
/// and mutual `Prop` blocks (`block_ind_count != 1`) can NEVER eliminate into `Type`.
pub proof fn lemma_refutation_prop_large_elim_bool_and_data_fields()
    ensures
        forall|block_ind_count: usize, ctor_fields_all_prop_or_index_bound: bool|
            !#[trigger] spec_prop_large_elim_sound(
                true,
                false,
                block_ind_count,
                2usize,
                ctor_fields_all_prop_or_index_bound,
            ),
        forall|block_ind_count: usize|
            !#[trigger] spec_prop_large_elim_sound(true, false, block_ind_count, 1usize, false),
        forall|block_ind_count: usize, ctor_count: usize, ctor_fields_all_prop_or_index_bound: bool|
            block_ind_count != 1usize
                ==> !#[trigger] spec_prop_large_elim_sound(
                    true,
                    false,
                    block_ind_count,
                    ctor_count,
                    ctor_fields_all_prop_or_index_bound,
                ),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes32_eq(a@, b@),
))]
pub fn bytes32_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| #![trigger a@[k], b@[k]] 0 <= k < i ==> a@[k] == b@[k],
        decreases 32 - i,
    ))]
    while i < 32usize {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_u32_seq_eq(a@, b@),
))]
fn u32_slice_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            forall|k: int| #![trigger a@[k], b@[k]] 0 <= k < i ==> a@[k] == b@[k],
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

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_u32_tail_eq(a@, b@),
))]
fn u32_slice_tail_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() == 0usize || a.len() - 1usize != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len() + 1,
            0 <= i <= b@.len(),
            forall|k: int| #![trigger b@[k]] 0 <= k < i ==> a@[k + 1] == b@[k],
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        if a[i + 1usize] != b[i] {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verified canonical decimal natural literal validator (`[P0-2]`):
/// accepts `"0"` and `[1-9][0-9]*`, rejects empty strings, non-digits, and leading zeros (`"00"`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_canonical_dec_nat(bytes@),
))]
pub fn is_canonical_decimal_nat_bytes(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if bytes.len() > 1usize && bytes[0] == 0x30u8 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            forall|k: int| #![trigger bytes@[k]] 0 <= k < i ==> spec_is_dec_digit(bytes@[k]),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b < 0x30u8 || b > 0x39u8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verifies `PINNED_LEAN435_NAT_DIGEST` plus structural `Nat` shape (`levelParams=[]`,
/// `numParams=0`, `numIndices=0`, `ctors.len()==2`, `is_rec=true`, `is_reflexive=false`,
/// `num_nested=0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (structural_ok && spec_bytes32_eq(actual_digest@, PINNED_LEAN435_NAT_DIGEST@)),
))]
pub fn verify_pinned_nat_digest(structural_ok: bool, actual_digest: &[u8; 32]) -> bool {
    structural_ok && bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_DIGEST)
}

/// Verifies `PINNED_LEAN435_STRING_DIGEST` plus structural `String` shape (`levelParams=[]`,
/// `numParams=0`, `numIndices=0`, `ctors.len()==1`, `is_rec=false`, `is_reflexive=false`,
/// `num_nested=0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (structural_ok && spec_bytes32_eq(actual_digest@, PINNED_LEAN435_STRING_DIGEST@)),
))]
pub fn verify_pinned_string_digest(structural_ok: bool, actual_digest: &[u8; 32]) -> bool {
    structural_ok && bytes32_eq(actual_digest, &PINNED_LEAN435_STRING_DIGEST)
}

/// Verifies one of the 8 pinned Lean 4.35 `Nat.*` fast-path digests (requires `nat_pinned == true`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        !nat_pinned ==> !res,
        op_idx >= 8u8 ==> !res,
        res ==> nat_pinned && op_idx < 8u8,
))]
pub fn verify_pinned_nat_op_digest(
    op_idx: u8,
    nat_pinned: bool,
    actual_digest: &[u8; 32],
) -> bool {
    if !nat_pinned {
        return false;
    }
    match op_idx {
        0u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_ADD_DIGEST),
        1u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_SUB_DIGEST),
        2u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_MUL_DIGEST),
        3u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_DIV_DIGEST),
        4u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_MOD_DIGEST),
        5u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_POW_DIGEST),
        6u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_BEQ_DIGEST),
        7u8 => bytes32_eq(actual_digest, &PINNED_LEAN435_NAT_BLE_DIGEST),
        _ => false,
    }
}

/// Classifies an axiom name strictly against the permitted subset
/// `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_permitted_axiom_kind(name_bytes@),
))]
pub fn classify_permitted_axiom_name(name_bytes: &[u8]) -> Option<PermittedAxiomKind> {
    if name_bytes.len() == 7usize
        && name_bytes[0] == 0x70u8
        && name_bytes[1] == 0x72u8
        && name_bytes[2] == 0x6fu8
        && name_bytes[3] == 0x70u8
        && name_bytes[4] == 0x65u8
        && name_bytes[5] == 0x78u8
        && name_bytes[6] == 0x74u8
    {
        return Some(PermittedAxiomKind::Propext);
    }
    if name_bytes.len() == 16usize
        && name_bytes[0] == 0x43u8
        && name_bytes[1] == 0x6cu8
        && name_bytes[2] == 0x61u8
        && name_bytes[3] == 0x73u8
        && name_bytes[4] == 0x73u8
        && name_bytes[5] == 0x69u8
        && name_bytes[6] == 0x63u8
        && name_bytes[7] == 0x61u8
        && name_bytes[8] == 0x6cu8
        && name_bytes[9] == 0x2eu8
        && name_bytes[10] == 0x63u8
        && name_bytes[11] == 0x68u8
        && name_bytes[12] == 0x6fu8
        && name_bytes[13] == 0x69u8
        && name_bytes[14] == 0x63u8
        && name_bytes[15] == 0x65u8
    {
        return Some(PermittedAxiomKind::ClassicalChoice);
    }
    if name_bytes.len() == 10usize
        && name_bytes[0] == 0x51u8
        && name_bytes[1] == 0x75u8
        && name_bytes[2] == 0x6fu8
        && name_bytes[3] == 0x74u8
        && name_bytes[4] == 0x2eu8
        && name_bytes[5] == 0x73u8
        && name_bytes[6] == 0x6fu8
        && name_bytes[7] == 0x75u8
        && name_bytes[8] == 0x6eu8
        && name_bytes[9] == 0x64u8
    {
        return Some(PermittedAxiomKind::QuotSound);
    }
    None
}

/// Complete permitted-axiom admission guard (`⊆ [propext, Classical.choice, Quot.sound]`):
/// proves BOTH exact name membership AND exact 32-byte compiled-in Lean 4.35 Merkle digest match.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(kind) =>
                spec_permitted_axiom_kind(name_bytes@) == Some(kind)
                && spec_bytes32_eq(actual_digest@, spec_permitted_axiom_digest(kind)),
            Err(IndCoreError::ForbiddenAxiom) =>
                spec_permitted_axiom_kind(name_bytes@).is_none(),
            Err(IndCoreError::ForgedAxiomDigest) =>
                match spec_permitted_axiom_kind(name_bytes@) {
                    Some(k) => !spec_bytes32_eq(actual_digest@, spec_permitted_axiom_digest(k)),
                    None => false,
                },
            Err(_) => false,
        },
))]
pub fn verify_permitted_axiom_admission(
    name_bytes: &[u8],
    actual_digest: &[u8; 32],
) -> Result<PermittedAxiomKind, IndCoreError> {
    let Some(kind) = classify_permitted_axiom_name(name_bytes) else {
        return Err(IndCoreError::ForbiddenAxiom);
    };
    let ok = match kind {
        PermittedAxiomKind::Propext => bytes32_eq(actual_digest, &PINNED_AXIOM_PROPEXT_DIGEST),
        PermittedAxiomKind::ClassicalChoice => {
            bytes32_eq(actual_digest, &PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST)
        }
        PermittedAxiomKind::QuotSound => bytes32_eq(actual_digest, &PINNED_AXIOM_QUOT_SOUND_DIGEST),
    };
    if ok {
        Ok(kind)
    } else {
        Err(IndCoreError::ForgedAxiomDigest)
    }
}

/// Verifies BOTH the `OPTB_BASE_DECL_DIGEST_DOMAIN` transitive Merkle digest AND the
/// `PINNED_NESTED_DETAIL_DOMAIN` detail digest for one of the 8 pinned `Lean.Syntax` declarations.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            spec_bytes32_eq(actual_merkle@, spec_pinned_nested_merkle(kind))
                && spec_bytes32_eq(actual_detail@, spec_pinned_nested_detail(kind))
        ),
))]
pub fn verify_pinned_nested_decl_digests(
    kind: PinnedNestedDeclKind,
    actual_merkle: &[u8; 32],
    actual_detail: &[u8; 32],
) -> bool {
    match kind {
        PinnedNestedDeclKind::LeanSyntax => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_SYNTAX_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_SYNTAX_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxMissing => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_MISSING_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_MISSING_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxNode => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_NODE_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_NODE_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxAtom => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_ATOM_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_ATOM_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxIdent => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_IDENT_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_IDENT_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxRec => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_REC_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_REC_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxRec1 => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_REC1_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_REC1_DETAIL)
        }
        PinnedNestedDeclKind::LeanSyntaxRec2 => {
            bytes32_eq(actual_merkle, &PINNED_NESTED_REC2_MERKLE)
                && bytes32_eq(actual_detail, &PINNED_NESTED_REC2_DETAIL)
        }
    }
}

/// Verified `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS` admission guard for `Ind`/`Ctor`/`Rec`.
/// Returns `Ok(true)` iff `num_nested != 0` and the declaration is a pinned non-delta nested decl;
/// returns `Ok(false)` for standard `num_nested == 0` declarations; fails closed otherwise.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_nested_admission_ok(
            num_nested,
            is_rec,
            is_delta_decl,
            decl_is_pinned_nested,
            parent_is_pinned_nested,
        ),
        match res {
            Ok(is_pinned_nested_path) => is_pinned_nested_path <==> (num_nested != 0u64),
            Err(IndCoreError::InvalidInd) => num_nested != 0u64 && !is_delta_decl && !is_rec,
            Err(IndCoreError::UnpinnedNestedInductive) =>
                num_nested != 0u64
                && (is_delta_decl || !decl_is_pinned_nested || !parent_is_pinned_nested),
            Err(_) => false,
        },
))]
pub const fn verify_nested_inductive_admission(
    num_nested: u64,
    is_rec: bool,
    is_delta_decl: bool,
    decl_is_pinned_nested: bool,
    parent_is_pinned_nested: bool,
) -> Result<bool, IndCoreError> {
    if num_nested == 0u64 {
        return Ok(false);
    }
    if is_delta_decl {
        return Err(IndCoreError::UnpinnedNestedInductive);
    }
    if !is_rec {
        return Err(IndCoreError::InvalidInd);
    }
    if !decl_is_pinned_nested || !parent_is_pinned_nested {
        return Err(IndCoreError::UnpinnedNestedInductive);
    }
    Ok(true)
}

/// Verified `infer_type` guard for `Const { name, us }` universe arity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (expected_level_params == actual_us),
))]
pub const fn check_const_universe_arity(
    expected_level_params: usize,
    actual_us: usize,
) -> Result<(), IndCoreError> {
    if expected_level_params != actual_us {
        return Err(IndCoreError::LevelArityMismatch);
    }
    Ok(())
}

/// Verified `infer_type` guard for `App(f, a)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (head_ty_is_forall && (!check_mode || arg_ty_def_eq_dom)),
))]
pub const fn check_app_typing(
    head_ty_is_forall: bool,
    check_mode: bool,
    arg_ty_def_eq_dom: bool,
) -> Result<(), IndCoreError> {
    if !head_ty_is_forall {
        return Err(IndCoreError::NotAFunction);
    }
    if check_mode && !arg_ty_def_eq_dom {
        return Err(IndCoreError::TypeMismatch);
    }
    Ok(())
}

/// Verified `infer_type` guard for `ForallE` (Pi) formation (`ty : Sort u`, `body : Sort v`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (dom_is_sort && cod_is_sort),
))]
pub const fn check_pi_typing(dom_is_sort: bool, cod_is_sort: bool) -> Result<(), IndCoreError> {
    if !dom_is_sort || !cod_is_sort {
        return Err(IndCoreError::NotAType);
    }
    Ok(())
}

/// Verified `infer_type` guard for `LetE { ty, val, body }`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!check_mode || (ty_is_sort && val_ty_def_eq_ty)),
))]
pub const fn check_let_typing(
    check_mode: bool,
    ty_is_sort: bool,
    val_ty_def_eq_ty: bool,
) -> Result<(), IndCoreError> {
    if check_mode {
        if !ty_is_sort {
            return Err(IndCoreError::NotAType);
        }
        if !val_ty_def_eq_ty {
            return Err(IndCoreError::TypeMismatch);
        }
    }
    Ok(())
}

/// Verified `Thm` typing guard: `ty : Sort 0` (strict `Prop`) AND `val_ty ≡ ty`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (ty_is_sort && ty_sort_is_strict_prop && val_ty_def_eq_ty),
))]
pub const fn check_theorem_typing(
    ty_is_sort: bool,
    ty_sort_is_strict_prop: bool,
    val_ty_def_eq_ty: bool,
) -> Result<(), IndCoreError> {
    if !ty_is_sort {
        return Err(IndCoreError::NotAType);
    }
    if !ty_sort_is_strict_prop {
        return Err(IndCoreError::TheoremNotProp);
    }
    if !val_ty_def_eq_ty {
        return Err(IndCoreError::TypeMismatch);
    }
    Ok(())
}

/// Verified `infer_type` guard for `Lit(Nat(s))`: canonical decimal bytes AND pinned `Nat`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (spec_is_canonical_dec_nat(lit_bytes@) && nat_decl_present && nat_is_pinned),
))]
pub fn check_nat_literal_typing(
    lit_bytes: &[u8],
    nat_decl_present: bool,
    nat_is_pinned: bool,
) -> Result<(), IndCoreError> {
    if !is_canonical_decimal_nat_bytes(lit_bytes) {
        return Err(IndCoreError::InvalidNatLit);
    }
    if !nat_decl_present || !nat_is_pinned {
        return Err(IndCoreError::UnpinnedLiteralType);
    }
    Ok(())
}

/// Verified `infer_type` guard for `Lit(Str(_))`: requires pinned Lean 4.35 `String`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (str_decl_present && str_is_pinned),
))]
pub const fn check_string_literal_typing(
    str_decl_present: bool,
    str_is_pinned: bool,
) -> Result<(), IndCoreError> {
    if !str_decl_present || !str_is_pinned {
        return Err(IndCoreError::UnpinnedLiteralType);
    }
    Ok(())
}

/// Verified `infer_type` structural header guard for `Proj { type_name, idx, struct_expr }`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            inp.ind_matches_type_name
                && spec_is_valid_struct_proj_target(
                    inp.is_rec,
                    inp.num_indices,
                    inp.ctors_len,
                    inp.all_len,
                    inp.num_nested,
                )
                && (inp.ty_args_len as u64) == inp.num_params
                && inp.proj_idx < inp.num_fields
                && inp.ind_us_len == inp.ctor_lps_len
        ),
))]
pub fn check_proj_header_typing(inp: ProjTypingInput) -> Result<(), IndCoreError> {
    let ProjTypingInput {
        ind_matches_type_name,
        is_rec,
        num_indices,
        ctors_len,
        all_len,
        num_nested,
        ty_args_len,
        num_params,
        proj_idx,
        num_fields,
        ind_us_len,
        ctor_lps_len,
    } = inp;
    if !ind_matches_type_name {
        return Err(IndCoreError::InvalidProj);
    }
    if !is_valid_struct_proj_target(is_rec, num_indices, ctors_len, all_len, num_nested) {
        return Err(IndCoreError::InvalidProj);
    }
    if (ty_args_len as u64) != num_params {
        return Err(IndCoreError::InvalidProj);
    }
    if proj_idx >= num_fields {
        return Err(IndCoreError::InvalidProj);
    }
    if ind_us_len != ctor_lps_len {
        return Err(IndCoreError::LevelArityMismatch);
    }
    Ok(())
}

/// Verified `Prop`-structure field projection guard (`[P2-1]`):
/// forbids projecting out of a `Prop` structure if ANY prior field or the target field is non-`Prop`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!struct_is_prop || field_is_prop),
))]
pub const fn check_proj_prop_field_guard(
    struct_is_prop: bool,
    field_is_prop: bool,
) -> Result<(), IndCoreError> {
    if struct_is_prop && !field_is_prop {
        return Err(IndCoreError::IllegalPropElim);
    }
    Ok(())
}

/// Verified mutual-SCC `Ind.all` validation:
/// - rejects `has_value_expr`,
/// - validates nested-inductive admission via `verify_nested_inductive_admission`,
/// - proves `all.len() > 0`, `self_name ∈ all`, and all entries in `all` are pairwise distinct.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !has_value_expr
                && spec_nested_admission_ok(
                    num_nested,
                    is_rec,
                    is_delta_decl,
                    is_pinned_nested,
                    is_pinned_nested,
                )
                && all@.len() > 0
                && spec_mem_u32(all@, self_name)
                && spec_all_distinct_u32(all@)
        ),
))]
pub fn validate_ind_all_mutual_scc(
    self_name: u32,
    all: &[u32],
    has_value_expr: bool,
    num_nested: u64,
    is_rec: bool,
    is_delta_decl: bool,
    is_pinned_nested: bool,
) -> Result<(), IndCoreError> {
    if has_value_expr {
        return Err(IndCoreError::InvalidInd);
    }
    let _ = verify_nested_inductive_admission(
        num_nested,
        is_rec,
        is_delta_decl,
        is_pinned_nested,
        is_pinned_nested,
    )?;
    if all.is_empty() {
        return Err(IndCoreError::InvalidInd);
    }
    let mut found_self = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= all@.len(),
            found_self <==> exists|k: int| #![trigger all@[k]] 0 <= k < i && all@[k] == self_name,
            forall|p: int, q: int| #![trigger all@[p], all@[q]]
                0 <= p < q < i ==> all@[p] != all@[q],
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let cur = all[i];
        if cur == self_name {
            found_self = true;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i < all@.len(),
                0 <= j <= i,
                cur == all@[i as int],
                forall|p: int| #![trigger all@[p]] 0 <= p < j ==> all@[p] != cur,
            decreases i - j,
        ))]
        while j < i {
            if all[j] == cur {
                return Err(IndCoreError::InvalidInd);
            }
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    if !found_self {
        return Err(IndCoreError::InvalidInd);
    }
    Ok(())
}

/// Verified single-step strict-positivity checker over `Ind.all` (`check_strictly_positive`).
///
/// Returns:
/// - `Ok(false)` when no inductive from `Ind.all` is mentioned,
/// - `Ok(true)` when a `ForallE` arrow has clean domain (continue into codomain) OR an applied
///   inductive head in `Ind.all` satisfies exact universe/param/index strict positivity,
/// - `Err(NonStrictlyPositive)` on ANY negative occurrence or invalid recursive application.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_strict_pos_step_ok(occ),
        match res {
            Ok(is_positive_step) => is_positive_step <==> !matches!(occ, StrictPosOccurrence::NoIndMention),
            Err(IndCoreError::NonStrictlyPositive) => !spec_strict_pos_step_ok(occ),
            Err(_) => false,
        },
))]
pub fn check_strictly_positive_step(occ: StrictPosOccurrence) -> Result<bool, IndCoreError> {
    match occ {
        StrictPosOccurrence::NoIndMention => Ok(false),
        StrictPosOccurrence::ForallArrow { dom_mentions_ind } => {
            if dom_mentions_ind {
                Err(IndCoreError::NonStrictlyPositive)
            } else {
                Ok(true)
            }
        }
        StrictPosOccurrence::AppliedHead {
            head_is_const,
            head_in_ind_all,
            us_len,
            ind_lps_len,
            all_us_eq_params,
            args_len,
            target_num_params,
            target_num_indices,
            param_fvs_len,
            all_params_def_eq,
            any_index_mentions_ind,
        } => {
            if !head_is_const
                || !head_in_ind_all
                || us_len != ind_lps_len
                || !all_us_eq_params
                || !all_params_def_eq
                || any_index_mentions_ind
            {
                return Err(IndCoreError::NonStrictlyPositive);
            }
            if (param_fvs_len as u64) != target_num_params {
                return Err(IndCoreError::NonStrictlyPositive);
            }
            if target_num_indices > u64::MAX - target_num_params {
                return Err(IndCoreError::NonStrictlyPositive);
            }
            if (args_len as u64) != target_num_params + target_num_indices {
                return Err(IndCoreError::NonStrictlyPositive);
            }
            Ok(true)
        }
    }
}

/// Verified constructor telescope & metadata validator (`check_ctor_decl`):
/// proves `!has_value_expr`, exact `ind_ctors[cidx] == ctor_name`, `ctor_num_params == ind_num_params`,
/// `ctor_lps == ind_lps`, `ctor_num_fields <= max_depth`, and nested-inductive admission.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((nf, is_pinned_nested)) =>
                !has_value_expr
                && spec_nested_admission_ok(
                    num_nested,
                    ind_is_rec,
                    is_delta_decl,
                    ctor_pinned_nested,
                    ind_pinned_nested,
                )
                && (is_pinned_nested <==> num_nested != 0u64)
                && (cidx as int) < ind_ctors@.len()
                && ind_ctors@[cidx as int] == ctor_name
                && ctor_num_params == ind_num_params
                && spec_u32_seq_eq(ctor_lps@, ind_lps@)
                && (nf as int) == (ctor_num_fields as int)
                && nf <= max_depth,
            Err(_) => true,
        },
))]
pub fn validate_ctor_telescope_and_metadata(
    has_value_expr: bool,
    ctor_name: u32,
    cidx: u64,
    ctor_num_params: u64,
    ctor_num_fields: u64,
    ctor_lps: &[u32],
    ind_num_params: u64,
    ind_ctors: &[u32],
    ind_lps: &[u32],
    ind_is_rec: bool,
    max_depth: usize,
    num_nested: u64,
    is_delta_decl: bool,
    ctor_pinned_nested: bool,
    ind_pinned_nested: bool,
) -> Result<(usize, bool), IndCoreError> {
    if has_value_expr {
        return Err(IndCoreError::InvalidCtor);
    }
    let is_pinned_nested = verify_nested_inductive_admission(
        num_nested,
        ind_is_rec,
        is_delta_decl,
        ctor_pinned_nested,
        ind_pinned_nested,
    )?;
    if cidx >= (ind_ctors.len() as u64) {
        return Err(IndCoreError::InvalidCtor);
    }
    let cidx_usize = cidx as usize;
    if ind_ctors[cidx_usize] != ctor_name {
        return Err(IndCoreError::InvalidCtor);
    }
    if ctor_num_params != ind_num_params || !u32_slice_eq(ctor_lps, ind_lps) {
        return Err(IndCoreError::InvalidCtor);
    }
    if ctor_num_fields > (max_depth as u64) {
        return Err(IndCoreError::InvalidCtor);
    }
    Ok((ctor_num_fields as usize, is_pinned_nested))
}

/// Verified recursor telescope arity, universe parameter, large-elimination (`Prop` -> `Type`),
/// and K-like eligibility validator (`check_rec_decl`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(RecElimMode::LargeElimParam) =>
                !inp.has_value_expr
                && inp.all_len > 0usize
                && inp.num_params == inp.ind_num_params
                && inp.num_indices == inp.ind_num_indices
                && (inp.num_motives as int) == (inp.all_len as int)
                && inp.num_minors == inp.total_minors
                && inp.rules_len == inp.target_ctors_len
                && inp.can_large_elim
                && spec_u32_tail_eq(rec_lps@, ind_lps@)
                && (!inp.k_flag
                    || (inp.ind_is_prop
                        && inp.all_len == 1usize
                        && (inp.target_ctors_len == 0usize
                            || (inp.target_ctors_len == 1usize && inp.k_single_ctor_zero_fields)))),
            Ok(RecElimMode::PropOnly) =>
                !inp.has_value_expr
                && inp.all_len > 0usize
                && inp.num_params == inp.ind_num_params
                && inp.num_indices == inp.ind_num_indices
                && (inp.num_motives as int) == (inp.all_len as int)
                && inp.num_minors == inp.total_minors
                && inp.rules_len == inp.target_ctors_len
                && spec_u32_seq_eq(rec_lps@, ind_lps@)
                && (!inp.k_flag
                    || (inp.ind_is_prop
                        && inp.all_len == 1usize
                        && (inp.target_ctors_len == 0usize
                            || (inp.target_ctors_len == 1usize && inp.k_single_ctor_zero_fields)))),
            Err(IndCoreError::IllegalPropElim) =>
                rec_lps@.len() == ind_lps@.len() + 1 && !inp.can_large_elim,
            Err(_) => true,
        },
))]
pub fn validate_rec_telescope_and_elim(
    inp: RecTelescopeInput,
    rec_lps: &[u32],
    ind_lps: &[u32],
) -> Result<RecElimMode, IndCoreError> {
    let RecTelescopeInput {
        has_value_expr,
        all_len,
        num_params,
        ind_num_params,
        num_indices,
        ind_num_indices,
        num_motives,
        num_minors,
        total_minors,
        rules_len,
        target_ctors_len,
        ind_is_prop,
        can_large_elim,
        k_flag,
        k_single_ctor_zero_fields,
    } = inp;
    if has_value_expr || all_len == 0usize {
        return Err(IndCoreError::InvalidRec);
    }
    if num_params != ind_num_params
        || num_indices != ind_num_indices
        || num_motives != (all_len as u64)
        || num_minors != total_minors
        || rules_len != target_ctors_len
    {
        return Err(IndCoreError::InvalidRec);
    }
    let elim_mode = if rec_lps.len() > 0usize && rec_lps.len() - 1usize == ind_lps.len() {
        if !can_large_elim {
            return Err(IndCoreError::IllegalPropElim);
        }
        if !u32_slice_tail_eq(rec_lps, ind_lps) {
            return Err(IndCoreError::InvalidRec);
        }
        RecElimMode::LargeElimParam
    } else if rec_lps.len() == ind_lps.len() {
        if !u32_slice_eq(rec_lps, ind_lps) {
            return Err(IndCoreError::InvalidRec);
        }
        RecElimMode::PropOnly
    } else {
        return Err(IndCoreError::InvalidRec);
    };
    if k_flag {
        let k_allowed = ind_is_prop
            && all_len == 1usize
            && (target_ctors_len == 0usize
                || (target_ctors_len == 1usize && k_single_ctor_zero_fields));
        if !k_allowed {
            return Err(IndCoreError::InvalidRec);
        }
    }
    Ok(elim_mode)
}

/// Verus-verified recursor major-premise argument index bounds check (`try_reduce_rec`).
///
/// Computes `major_idx = num_params + num_motives + num_minors + num_indices` with zero
/// integer overflow and proves `major_idx < args_len`, failing closed with `InvalidRec`
/// whenever any sum overflows or the application spine lacks a major premise.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(major_idx) =>
                (major_idx as int)
                    == (num_params as int)
                        + (num_motives as int)
                        + (num_minors as int)
                        + (num_indices as int)
                && major_idx < args_len,
            Err(IndCoreError::InvalidRec) =>
                (num_params as int)
                    + (num_motives as int)
                    + (num_minors as int)
                    + (num_indices as int)
                    >= (args_len as int),
            Err(_) => false,
        },
))]
pub fn check_inductive_recursor_major_bounds(
    num_params: u64,
    num_motives: u64,
    num_minors: u64,
    num_indices: u64,
    args_len: usize,
) -> Result<usize, IndCoreError> {
    let cap: u64 = args_len as u64;
    if num_params >= cap {
        return Err(IndCoreError::InvalidRec);
    }
    let rem1: u64 = cap - num_params;
    if num_motives >= rem1 {
        return Err(IndCoreError::InvalidRec);
    }
    let rem2: u64 = rem1 - num_motives;
    if num_minors >= rem2 {
        return Err(IndCoreError::InvalidRec);
    }
    let rem3: u64 = rem2 - num_minors;
    if num_indices >= rem3 {
        return Err(IndCoreError::InvalidRec);
    }
    let major_u64: u64 = num_params + num_motives + num_minors + num_indices;
    Ok(major_u64 as usize)
}

/// Verus-verified Lean 4 `Quot` declaration header and universe-parameter arity check.
///
/// Tag encoding: `0 = Quot` (1 lp), `1 = Quot.mk` (1 lp), `2 = Quot.lift` (2 lps), `3 = Quot.ind` (1 lp).
/// Rejects any `value_expr`, unknown tag `> 3`, mismatched canonical name, or wrong `level_params_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            !has_value_expr
            && name_matches_expected
            && quot_kind_tag <= 3u8
            && (if quot_kind_tag == 2u8 { level_params_len == 2usize } else { level_params_len == 1usize })
        ),
        res.is_err() ==> (res == Err(IndCoreError::InvalidInd) || res == Err(IndCoreError::LevelArityMismatch)),
))]
pub fn check_quot_decl_header_and_arity(
    quot_kind_tag: u8,
    name_matches_expected: bool,
    level_params_len: usize,
    has_value_expr: bool,
) -> Result<(), IndCoreError> {
    if has_value_expr || !name_matches_expected || quot_kind_tag > 3u8 {
        return Err(IndCoreError::InvalidInd);
    }
    let expected_lps: usize = if quot_kind_tag == 2u8 { 2usize } else { 1usize };
    if level_params_len != expected_lps {
        return Err(IndCoreError::LevelArityMismatch);
    }
    Ok(())
}

/// Verus-verified exact recursor K-like reduction flag checker (`r[SL1-CIC-KFLAG]`).
///
/// Proves exact biconditional `res.is_ok() <==> declared_k == (ind_is_prop && block_ind_count == 1
/// && ctor_count == 1 && single_ctor_zero_fields)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_rec_k_flag_exact(
            ind_is_prop,
            block_ind_count,
            ctor_count,
            single_ctor_zero_fields,
            declared_k,
        ),
        res.is_err() ==> res == Err(IndCoreError::InvalidRec),
))]
pub const fn check_rec_k_flag_exact(
    ind_is_prop: bool,
    block_ind_count: usize,
    ctor_count: usize,
    single_ctor_zero_fields: bool,
    declared_k: bool,
) -> Result<(), IndCoreError> {
    let expected_k =
        ind_is_prop && block_ind_count == 1usize && ctor_count == 1usize && single_ctor_zero_fields;
    if declared_k != expected_k {
        return Err(IndCoreError::InvalidRec);
    }
    Ok(())
}

/// Verus-verified exact inductive `isRec` & mutual-sibling agreement checker (`r[SL1-CIC-ISREC]`).
///
/// Proves exact biconditional `res.is_ok() <==> sibling_is_rec_all_match && (!declared_is_rec ||
/// is_nested || has_recursive_ctor_field)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_ind_is_rec_and_siblings_exact(
            declared_is_rec,
            sibling_is_rec_all_match,
            is_nested,
            has_recursive_ctor_field,
        ),
        res.is_err() ==> res == Err(IndCoreError::InvalidInd),
))]
pub const fn check_ind_is_rec_and_siblings_exact(
    declared_is_rec: bool,
    sibling_is_rec_all_match: bool,
    is_nested: bool,
    has_recursive_ctor_field: bool,
) -> Result<(), IndCoreError> {
    if !sibling_is_rec_all_match {
        return Err(IndCoreError::InvalidInd);
    }
    if declared_is_rec && !is_nested && !has_recursive_ctor_field {
        return Err(IndCoreError::InvalidInd);
    }
    Ok(())
}

/// Verus-verified `Prop -> Type` large-elimination soundness checker (`r[SL1-CIC-LARGE-ELIM]`).
///
/// Proves exact biconditional `res.is_ok() <==> (!ind_is_prop || elim_into_prop ||
/// (block_ind_count == 1 && (ctor_count == 0 || (ctor_count == 1 &&
/// ctor_fields_all_prop_or_index_bound))))`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_prop_large_elim_sound(
            ind_is_prop,
            elim_into_prop,
            block_ind_count,
            ctor_count,
            ctor_fields_all_prop_or_index_bound,
        ),
        res.is_err() ==> res == Err(IndCoreError::IllegalPropElim),
))]
pub const fn check_prop_large_elim_sound(
    ind_is_prop: bool,
    elim_into_prop: bool,
    block_ind_count: usize,
    ctor_count: usize,
    ctor_fields_all_prop_or_index_bound: bool,
) -> Result<(), IndCoreError> {
    if !ind_is_prop || elim_into_prop {
        return Ok(());
    }
    if block_ind_count == 1usize
        && (ctor_count == 0usize || (ctor_count == 1usize && ctor_fields_all_prop_or_index_bound))
    {
        return Ok(());
    }
    Err(IndCoreError::IllegalPropElim)
}
