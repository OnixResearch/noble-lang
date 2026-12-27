//! Verus-verified `#![no_std]` Noble SSA AST Merkle Header, Canonical Tag/Operator
//! Decoding, De Bruijn Slot Bounds, Nesting/Statement Budget, `.nssa` Syntax Span
//! Classification, `SwImportId` v2 Role Contract Validation, and Built-In Proved
//! Kernel Registry Core.
//!
//! Shifts `noble-ssa-ast` TCB invariants left into Verus SMT proofs (`--no-cheating`):
//! - Bounded SSA Merkle v2 header validation (`verify_ssa_merkle_header` ->
//!   [`VerifiedSsaMerkleHeaderWitness`]): `1 <= arity <= 4`, `4 <= num_slots <= 16_384`,
//!   `ret_slot < num_slots`, exact 16-byte-aligned `frame_bytes <= 1 MiB`, and
//!   injective 71-byte Merkle v2 header encoding + schema/node-kind envelope check.
//! - Portable `SwImportId` v2 role contract verification (`verify_sw_import_role_contract` ->
//!   [`VerifiedSwImportRoleWitness`]): buffers-first zero-interleaving ABI, non-empty
//!   role labels, valid role version & parameter kind tags, readable/writable buffer
//!   permission compatibility against `entry_pre` extents (proving read-only extents can
//!   NEVER back writable buffers), mailbox word bounds, permit production/consumption
//!   checks, and zero-alloc `noble-sw-import/v2` BLAKE3 derivation.
//! - Built-in proved kernel call verification (`verify_ssa_builtin_call` ->
//!   [`VerifiedSsaBuiltinCallWitness`]): exact 7-kernel registry, 8..=64 ASCII hex
//!   selector validation, unambiguous case-insensitive nibble-prefix matching, and exact
//!   arity enforcement.
//! - Canonical POD AST types (`ByteOrder`, `ScalarBinOp`, `LoadWidth`, `StoreWidth`,
//!   `MemRegionClass`), protocol domain constants, `.nssa` syntax span parsers, and
//!   canonical LE encoders.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero proof bypasses,
//! zero raw pointers, zero lint suppressions, zero `..` struct wildcards, and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::nssa_merkle_core::{
    blake3_domain_hash_nostd, checked_usize_to_u32, def_init_empty, encode_merkle_v2_header,
    verify_merkle_v2_header_prefix_and_body, NssaDefInitBitset, NssaMerkleCoreError,
    NssaMerkleHeaderV2, NSSA_DEF_INIT_WORDS, NSSA_MAX_ARITY, NSSA_MAX_NESTING_DEPTH,
    NSSA_MAX_SLOTS, NSSA_MERKLE_FIXED_HEADER_BYTES, NSSA_TAG_EDGE_BUILTIN,
    NSSA_TAG_EDGE_SW_CALLEE, NSSA_TAG_EDGE_SW_IMPORT,
};
#[cfg(verus_keep_ghost)]
use crate::nssa_merkle_core::spec_header_v2_matches_bytes;
use crate::ssa_definit_core::{
    verify_ssa_branch_definit_join, verify_ssa_buffers_first_abi, verify_ssa_definit_step,
    MAX_SSA_NESTING_DEPTH,
};
#[cfg(verus_keep_ghost)]
use crate::ssa_definit_core::spec_buffers_first_abi;
use crate::tcb_parsers::nssa_parser_core::{
    find_call_parens_and_hash, is_ascii_ws, parse_nssa_u64_imm, trim_ascii_bounds,
    validate_nssa_source_envelope, validate_nssa_source_structure, NssaParserCoreError,
    NSSA_PARSER_MAX_SOURCE_BYTES,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::nssa_parser_core::spec_is_ascii_ws;
use crate::tcb_parsers::strict_json_core::decode_hex_nibble;
use crate::text_early_cutoff::Blake3HasherNoStd;

/// Canonical BLAKE3 domain and schema identifiers shared by `noble-ssa-ast`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_WORLD_SSA_DOMAIN: &'static str = "noble-pcc-store-world-ssa/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_PORTABLE_PROG_DOMAIN: &'static str = "noble-sw-portable-prog/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MERKLE_SCHEMA: &'static str = "noble-merkle-ssa/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_NODE_KIND: &'static str = "store_world_v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_V2_DOMAIN: &'static str = "noble-merkle-ssa/v1:store-world/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_ENTRY_PRE_DOMAIN: &'static str = "noble-merkle-ssa/v1:store-world-entry-pre/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_BODY_DOMAIN: &'static str = "noble-merkle-ssa/v1:store-world-body/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXPORT_ALIAS_SIDE_TABLE_SCHEMA: &'static str = "noble-export-alias-side-table/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_IMPORT_ID_DOMAIN: &'static str = "noble-sw-import/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_PORTABLE_CONTRACT_DOMAIN: &'static str = "noble-sw-portable-contract/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_OWNED_EFFECTS_DOMAIN: &'static str = "noble-sw-owned-effects/v2";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OS_INVALID_ROLE_RULE: &'static str = "E_OS_INVALID_ROLE_RULE";

/// Maximum System V ABI parameter arity (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_ARITY: usize = NSSA_MAX_ARITY;

/// Minimum StoreWorld frame slot count (`4` argument slots).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MIN_SLOTS: usize = 4;

/// Maximum StoreWorld slot count (`16_384`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_SLOTS: usize = 16_384;

/// Maximum StoreWorld stack frame bytes (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_FRAME_BYTES: usize = 1024 * 1024;

/// Maximum StoreWorld control-flow nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_NESTING_DEPTH: usize = NSSA_MAX_NESTING_DEPTH;

/// Exclusive upper bound for StoreWorld memory extents (`2^62`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_EXTENT_EXCLUSIVE: u64 = 1u64 << 62;

/// Exclusive upper bound for writable-table element stride shift (`30`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_STRIDE_SHIFT: usize = 30;

/// Maximum canonical statement budget for bounded AST processing (`1_048_576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_STMT_BUDGET: usize = 1_048_576;

/// Canonical `SwImportId` v2 role table format version tag (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_ROLE_VERSION_V2: u8 = 2;

/// Canonical statement tags (`0..=13`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_NOP: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_SET_CONST: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_COPY: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_BINOP: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_LOAD: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_LOAD_BE: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_STORE: u8 = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_STORE_BE: u8 = 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_CALL: u8 = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_IF_NZ: u8 = 9;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_FOR_LOOP: u8 = 10;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_PAIR: u8 = 11;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_CALL_SW: u8 = 12;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_TAG_BREAK_IF: u8 = 13;

/// Canonical parameter contract kind tags (`1..=5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PARAM_KIND_SCALAR: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PARAM_KIND_READABLE_BUF: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PARAM_KIND_WRITABLE_BUF: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PARAM_KIND_PROTECTED_REGION: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PARAM_KIND_AFFINE_PERMIT: u8 = 5;

/// Canonical permit production spec tags (`0..=2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMIT_PROD_NONE: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMIT_PROD_RETURN_VALUE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMIT_PROD_RETURN_AND_MAILBOX: u8 = 2;

/// Canonical success predicate tags (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUCCESS_PRED_MIN: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SUCCESS_PRED_MAX: u8 = 4;

/// Built-in proved kernel registry constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BUILTIN_LEAF_COUNT: usize = 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BUILTIN_SELECTOR_MIN_LEN: usize = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BUILTIN_SELECTOR_MAX_LEN: usize = 64;

/// Assignment RHS classification tags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_CALL_SW: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_CALL: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_LOAD: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_BINOP: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_COPY: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASGN_RHS_CONST: u8 = 6;

/// Close-brace classification tags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLOSE_BRACE_PLAIN: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLOSE_BRACE_ELSE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLOSE_BRACE_ELSE_IF: u8 = 2;

/// `@pre` directive classification tags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_READABLE_CONST: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_WRITABLE_CONST: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_READABLE_SLICE: u8 = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_WRITABLE_TABLE: u8 = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_ARG_BOUNDS: u8 = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRE_DIR_HAS_WORLD_TOKEN: u8 = 6;

/// Exact 19-byte Merkle schema `"noble-merkle-ssa/v1"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MERKLE_SCHEMA_V1_BYTES: [u8; 19] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 109u8, 101u8, 114u8, 107u8, 108u8, 101u8, 45u8,
    115u8, 115u8, 97u8, 47u8, 118u8, 49u8,
];

/// Exact 14-byte Merkle node kind `"store_world_v2"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MERKLE_NODE_KIND_V2_BYTES: [u8; 14] = [
    115u8, 116u8, 111u8, 114u8, 101u8, 95u8, 119u8, 111u8, 114u8, 108u8, 100u8, 95u8, 118u8, 50u8,
];

/// Exact 18-byte `SwImportId` domain `"noble-sw-import/v2"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_IMPORT_ID_DOMAIN_BYTES: [u8; 18] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 115u8, 119u8, 45u8, 105u8, 109u8, 112u8, 111u8, 114u8,
    116u8, 47u8, 118u8, 50u8,
];

/// Exact 38-byte Merkle body domain `"noble-merkle-ssa/v1:store-world-body/v2"` (39 bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_BODY_DOMAIN_BYTES: [u8; 39] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 109u8, 101u8, 114u8, 107u8, 108u8, 101u8, 45u8, 115u8,
    115u8, 97u8, 47u8, 118u8, 49u8, 58u8, 115u8, 116u8, 111u8, 114u8, 101u8, 45u8, 119u8, 111u8,
    114u8, 108u8, 100u8, 45u8, 98u8, 111u8, 100u8, 121u8, 47u8, 118u8, 50u8,
];

/// Exact 34-byte Merkle v2 root domain `"noble-merkle-ssa/v1:store-world/v2"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_V2_DOMAIN_BYTES: [u8; 34] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 109u8, 101u8, 114u8, 107u8, 108u8, 101u8, 45u8, 115u8,
    115u8, 97u8, 47u8, 118u8, 49u8, 58u8, 115u8, 116u8, 111u8, 114u8, 101u8, 45u8, 119u8, 111u8,
    114u8, 108u8, 100u8, 47u8, 118u8, 50u8,
];

/// Built-in proved kernel 32-byte canonical digests `[ssa, raw_text, alt]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_FNV1A_HASH_U8_SSA: [u8; 32] = [
    0x8eu8, 0x0fu8, 0x02u8, 0x3eu8, 0x72u8, 0xf4u8, 0x67u8, 0x26u8, 0xfdu8, 0x3eu8, 0x15u8, 0x3fu8,
    0x74u8, 0xf3u8, 0x83u8, 0xf6u8, 0x98u8, 0x0cu8, 0x58u8, 0x6bu8, 0x5eu8, 0xcdu8, 0xdbu8, 0xaau8,
    0xa8u8, 0x54u8, 0x46u8, 0x39u8, 0xd6u8, 0x5du8, 0xe2u8, 0xfeu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_FNV1A_HASH_U8_RAW: [u8; 32] = [
    0x4au8, 0xffu8, 0x7eu8, 0x77u8, 0xc8u8, 0x8au8, 0x4eu8, 0x97u8, 0x75u8, 0xa1u8, 0xdeu8, 0xe5u8,
    0xb0u8, 0xf4u8, 0x2fu8, 0x22u8, 0x11u8, 0xa6u8, 0xbeu8, 0xbdu8, 0xbfu8, 0x50u8, 0x2fu8, 0x66u8,
    0x8du8, 0xf1u8, 0x3cu8, 0xa2u8, 0x5cu8, 0x70u8, 0x88u8, 0x58u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_FNV1A_HASH_U8_ALT: [u8; 32] = [
    0x7fu8, 0xbcu8, 0x66u8, 0xdeu8, 0x9fu8, 0x69u8, 0xa2u8, 0x61u8, 0x87u8, 0x3cu8, 0x79u8, 0x62u8,
    0x89u8, 0xb1u8, 0x98u8, 0xd1u8, 0x30u8, 0x65u8, 0xa7u8, 0xe0u8, 0x16u8, 0xd9u8, 0x3bu8, 0x4cu8,
    0x8fu8, 0x55u8, 0x6eu8, 0xb6u8, 0x79u8, 0x2du8, 0xdfu8, 0x43u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_BYTES_EQ_AVX512_SSA: [u8; 32] = [
    0xb5u8, 0x04u8, 0x8au8, 0x4bu8, 0x71u8, 0x85u8, 0xe8u8, 0x06u8, 0xdeu8, 0x50u8, 0x0du8, 0x9du8,
    0x06u8, 0x38u8, 0x31u8, 0xb3u8, 0x85u8, 0x20u8, 0xc4u8, 0x95u8, 0x11u8, 0x4du8, 0x5fu8, 0x4eu8,
    0x05u8, 0x6cu8, 0x3fu8, 0xa2u8, 0x43u8, 0xbeu8, 0xfdu8, 0x7du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_BYTES_EQ_AVX512_RAW: [u8; 32] = [
    0x16u8, 0x86u8, 0xa3u8, 0x04u8, 0xdeu8, 0x07u8, 0xf4u8, 0x0au8, 0x0eu8, 0xc2u8, 0xe7u8, 0x36u8,
    0xd7u8, 0xf3u8, 0xaeu8, 0xb2u8, 0x64u8, 0x2cu8, 0x77u8, 0x91u8, 0x87u8, 0x5du8, 0x5eu8, 0x16u8,
    0x71u8, 0xc5u8, 0xd4u8, 0xd8u8, 0x9eu8, 0x23u8, 0xf8u8, 0xf8u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_BYTES_EQ_AVX512_ALT: [u8; 32] = [
    0xa2u8, 0x3du8, 0x4au8, 0x78u8, 0x6au8, 0xd0u8, 0x06u8, 0xb3u8, 0x6fu8, 0x0au8, 0x10u8, 0xb8u8,
    0x92u8, 0x7bu8, 0x3cu8, 0x52u8, 0xdau8, 0x07u8, 0xdeu8, 0x4fu8, 0x93u8, 0xe4u8, 0x1fu8, 0x07u8,
    0x5eu8, 0x8au8, 0xbdu8, 0xb5u8, 0x92u8, 0xacu8, 0x8du8, 0x6fu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RFC1071_CKSUM_U8_SSA: [u8; 32] = [
    0x76u8, 0x5bu8, 0xe1u8, 0x72u8, 0xe5u8, 0x66u8, 0x48u8, 0x4bu8, 0xb9u8, 0xd8u8, 0x33u8, 0xe1u8,
    0x0au8, 0x21u8, 0x45u8, 0xe7u8, 0x0du8, 0x2au8, 0xa4u8, 0xffu8, 0x32u8, 0xe9u8, 0x37u8, 0x5du8,
    0x2eu8, 0x78u8, 0xb7u8, 0xdcu8, 0x39u8, 0x76u8, 0x60u8, 0xe0u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RFC1071_CKSUM_U8_RAW: [u8; 32] = [
    0x19u8, 0xd7u8, 0xc5u8, 0x2cu8, 0x71u8, 0x9bu8, 0x4bu8, 0xbbu8, 0xb3u8, 0x5eu8, 0xffu8, 0x4fu8,
    0x45u8, 0xf5u8, 0xc3u8, 0xddu8, 0x0bu8, 0xecu8, 0xddu8, 0xecu8, 0x8eu8, 0xf5u8, 0x7au8, 0x21u8,
    0x23u8, 0x17u8, 0xe7u8, 0xdfu8, 0x04u8, 0x8fu8, 0x63u8, 0xd6u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RFC1071_CKSUM_U8_ALT: [u8; 32] = [
    0x94u8, 0x4bu8, 0xc4u8, 0x83u8, 0xb3u8, 0x48u8, 0xe1u8, 0x9cu8, 0xf2u8, 0x3cu8, 0xe8u8, 0x23u8,
    0xe7u8, 0x9au8, 0xc3u8, 0x12u8, 0x4cu8, 0xb1u8, 0x36u8, 0x8cu8, 0x4eu8, 0xe6u8, 0xa1u8, 0x1cu8,
    0x62u8, 0xa6u8, 0x9du8, 0x66u8, 0xe1u8, 0x68u8, 0xc0u8, 0xcau8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RESP_INDEX_LF_AVX512_SSA: [u8; 32] = [
    0xd2u8, 0x27u8, 0x22u8, 0x07u8, 0xceu8, 0x5bu8, 0x36u8, 0xc5u8, 0x34u8, 0x3bu8, 0x5du8, 0xfcu8,
    0xdbu8, 0x82u8, 0x45u8, 0x1au8, 0x92u8, 0x25u8, 0x33u8, 0x1bu8, 0xa3u8, 0x95u8, 0xbbu8, 0xcau8,
    0x99u8, 0x41u8, 0x67u8, 0xbfu8, 0xa8u8, 0x4bu8, 0xe8u8, 0xf3u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RESP_INDEX_LF_AVX512_RAW: [u8; 32] = [
    0x1du8, 0x82u8, 0x3bu8, 0xeau8, 0x0au8, 0xdeu8, 0x30u8, 0x06u8, 0xdfu8, 0x3du8, 0x14u8, 0x67u8,
    0x7au8, 0x16u8, 0xb5u8, 0x32u8, 0xaau8, 0xbcu8, 0x41u8, 0x5bu8, 0xcfu8, 0x57u8, 0x46u8, 0xf5u8,
    0xaeu8, 0xa1u8, 0x31u8, 0xcfu8, 0x41u8, 0x7au8, 0x13u8, 0x20u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_RESP_INDEX_LF_AVX512_ALT: [u8; 32] = [
    0xb9u8, 0x12u8, 0x1du8, 0xb4u8, 0x47u8, 0xadu8, 0x32u8, 0xafu8, 0x9bu8, 0xccu8, 0x1eu8, 0x92u8,
    0x70u8, 0xeau8, 0x30u8, 0xe7u8, 0xebu8, 0xb9u8, 0xcbu8, 0x22u8, 0x37u8, 0x95u8, 0x43u8, 0x9cu8,
    0xbeu8, 0x85u8, 0xb2u8, 0xa7u8, 0x7cu8, 0x0cu8, 0xc9u8, 0x20u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_BASE_SCALAR_SSA: [u8; 32] = [
    0x28u8, 0x79u8, 0xd2u8, 0xa9u8, 0xf1u8, 0xb8u8, 0x76u8, 0x11u8, 0x8eu8, 0x66u8, 0x1du8, 0x72u8,
    0xc4u8, 0x4eu8, 0x69u8, 0x24u8, 0x8bu8, 0x4bu8, 0x1du8, 0xf6u8, 0x17u8, 0x39u8, 0xdbu8, 0x4cu8,
    0xa2u8, 0x34u8, 0xc0u8, 0x81u8, 0xd5u8, 0x45u8, 0xdeu8, 0x44u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_BASE_SCALAR_RAW: [u8; 32] = [
    0x8eu8, 0xb4u8, 0x73u8, 0x03u8, 0xe1u8, 0x05u8, 0x58u8, 0x80u8, 0x33u8, 0xc2u8, 0x7au8, 0x89u8,
    0x59u8, 0x35u8, 0xd5u8, 0x21u8, 0xa8u8, 0x08u8, 0x3cu8, 0x89u8, 0xd9u8, 0x14u8, 0x4cu8, 0xf9u8,
    0x78u8, 0xc5u8, 0x2au8, 0x6eu8, 0xafu8, 0x5eu8, 0xd1u8, 0x78u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_BASE_SCALAR_ALT: [u8; 32] = [
    0x13u8, 0xfeu8, 0xf9u8, 0x28u8, 0xa0u8, 0x60u8, 0xabu8, 0x35u8, 0xcdu8, 0x10u8, 0x59u8, 0xbeu8,
    0xf2u8, 0x2bu8, 0x5fu8, 0x1au8, 0x9fu8, 0x28u8, 0x79u8, 0x79u8, 0x33u8, 0xfdu8, 0x25u8, 0xceu8,
    0x41u8, 0x74u8, 0xbeu8, 0x56u8, 0xd0u8, 0xd1u8, 0x57u8, 0x32u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_FAST_BITMASK_SSA: [u8; 32] = [
    0x82u8, 0x74u8, 0x18u8, 0x41u8, 0xa2u8, 0x77u8, 0xa9u8, 0x11u8, 0xc5u8, 0xb6u8, 0x96u8, 0x2au8,
    0xcfu8, 0x9bu8, 0xacu8, 0x9eu8, 0xd4u8, 0xa1u8, 0xb5u8, 0x0fu8, 0x1cu8, 0x0fu8, 0x6au8, 0x08u8,
    0x90u8, 0x64u8, 0xd2u8, 0x27u8, 0x9du8, 0x1au8, 0x1fu8, 0x2cu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_FAST_BITMASK_RAW: [u8; 32] = [
    0xc4u8, 0x17u8, 0x32u8, 0x11u8, 0xc0u8, 0xc2u8, 0x76u8, 0xf9u8, 0xdeu8, 0x62u8, 0x96u8, 0x6eu8,
    0x8bu8, 0x74u8, 0xfeu8, 0x1cu8, 0x5au8, 0xd2u8, 0x3au8, 0x4au8, 0xedu8, 0x94u8, 0x66u8, 0xdbu8,
    0xf1u8, 0xa9u8, 0x72u8, 0x88u8, 0x50u8, 0x54u8, 0x3au8, 0x50u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_FAST_BITMASK_ALT: [u8; 32] = [
    0x69u8, 0x8au8, 0xcau8, 0xecu8, 0x29u8, 0x27u8, 0x48u8, 0x07u8, 0xfeu8, 0x09u8, 0xf1u8, 0x1du8,
    0xa4u8, 0x1fu8, 0x10u8, 0xcbu8, 0x57u8, 0x21u8, 0x44u8, 0x97u8, 0x45u8, 0x18u8, 0x11u8, 0x71u8,
    0x5au8, 0x06u8, 0x8eu8, 0x4eu8, 0xd7u8, 0x2eu8, 0x9cu8, 0xe7u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_AVX2_LUT_SSA: [u8; 32] = [
    0x80u8, 0x61u8, 0x6fu8, 0x9bu8, 0x2cu8, 0xd5u8, 0x40u8, 0xfdu8, 0x0fu8, 0xddu8, 0xf6u8, 0x17u8,
    0x71u8, 0x04u8, 0xccu8, 0x88u8, 0x7bu8, 0xadu8, 0x79u8, 0x7fu8, 0x0au8, 0x7au8, 0x9du8, 0x3au8,
    0x55u8, 0x0fu8, 0x37u8, 0xc4u8, 0x7fu8, 0x52u8, 0xacu8, 0x23u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_AVX2_LUT_RAW: [u8; 32] = [
    0x67u8, 0x9bu8, 0xf3u8, 0x00u8, 0xc1u8, 0x6du8, 0xe6u8, 0x84u8, 0xfeu8, 0xc0u8, 0xafu8, 0x4eu8,
    0x39u8, 0x82u8, 0x36u8, 0x68u8, 0xb6u8, 0xb2u8, 0x64u8, 0xf2u8, 0x42u8, 0x2du8, 0xecu8, 0x88u8,
    0x0bu8, 0xc3u8, 0x7bu8, 0x35u8, 0x52u8, 0x68u8, 0x0du8, 0x50u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BUILTIN_K1_AVX2_LUT_ALT: [u8; 32] = [
    0x81u8, 0xd1u8, 0xd6u8, 0x42u8, 0x47u8, 0x71u8, 0xf6u8, 0x71u8, 0x97u8, 0x89u8, 0x13u8, 0xeeu8,
    0x7fu8, 0xf0u8, 0x12u8, 0xcau8, 0x85u8, 0x9du8, 0x96u8, 0xcdu8, 0x80u8, 0x9au8, 0xdeu8, 0x28u8,
    0x0bu8, 0xb2u8, 0xd9u8, 0x26u8, 0x99u8, 0xfbu8, 0x8fu8, 0x56u8,
];

/// Canonical `#![no_std]` POD byte order for StoreWorld memory loads/stores.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrder {
    LittleEndian,
    BigEndian,
}

/// Canonical `#![no_std]` POD scalar binary operator (`1..=14`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarBinOp {
    Add = 1,
    Sub = 2,
    Mul = 3,
    Band = 4,
    Bor = 5,
    Bxor = 6,
    Shl = 7,
    Shr = 8,
    Eq = 9,
    Ne = 10,
    Ult = 11,
    Ule = 12,
    Slt = 13,
    Sle = 14,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ScalarBinOp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            ScalarBinOp::Add => ".add",
            ScalarBinOp::Sub => ".sub",
            ScalarBinOp::Mul => ".mul",
            ScalarBinOp::Band => ".band",
            ScalarBinOp::Bor => ".bor",
            ScalarBinOp::Bxor => ".bxor",
            ScalarBinOp::Shl => ".shl",
            ScalarBinOp::Shr => ".shr",
            ScalarBinOp::Eq => ".eq",
            ScalarBinOp::Ne => ".ne",
            ScalarBinOp::Ult => ".ult",
            ScalarBinOp::Ule => ".ule",
            ScalarBinOp::Slt => ".slt",
            ScalarBinOp::Sle => ".sle",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag(tag: u8) -> Result<ScalarBinOp, SsaMerkleRolesCoreError> {
        match tag {
            1 => Ok(ScalarBinOp::Add),
            2 => Ok(ScalarBinOp::Sub),
            3 => Ok(ScalarBinOp::Mul),
            4 => Ok(ScalarBinOp::Band),
            5 => Ok(ScalarBinOp::Bor),
            6 => Ok(ScalarBinOp::Bxor),
            7 => Ok(ScalarBinOp::Shl),
            8 => Ok(ScalarBinOp::Shr),
            9 => Ok(ScalarBinOp::Eq),
            10 => Ok(ScalarBinOp::Ne),
            11 => Ok(ScalarBinOp::Ult),
            12 => Ok(ScalarBinOp::Ule),
            13 => Ok(ScalarBinOp::Slt),
            14 => Ok(ScalarBinOp::Sle),
            _ => Err(SsaMerkleRolesCoreError::InvalidBinOpToken),
        }
    }
}

/// Canonical `#![no_std]` POD memory load width (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadWidth {
    U8 = 1,
    U16 = 2,
    U32 = 3,
    U64 = 4,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LoadWidth {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            LoadWidth::U8 => ".u8",
            LoadWidth::U16 => ".u16",
            LoadWidth::U32 => ".u32",
            LoadWidth::U64 => ".u64",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(self) -> usize {
        match self {
            LoadWidth::U8 => 1,
            LoadWidth::U16 => 2,
            LoadWidth::U32 => 4,
            LoadWidth::U64 => 8,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag(tag: u8) -> Result<LoadWidth, SsaMerkleRolesCoreError> {
        match tag {
            1 => Ok(LoadWidth::U8),
            2 => Ok(LoadWidth::U16),
            3 => Ok(LoadWidth::U32),
            4 => Ok(LoadWidth::U64),
            _ => Err(SsaMerkleRolesCoreError::InvalidMemWidthToken),
        }
    }
}

/// Canonical `#![no_std]` POD memory store width (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreWidth {
    U8 = 1,
    U16 = 2,
    U32 = 3,
    U64 = 4,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StoreWidth {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            StoreWidth::U8 => ".u8",
            StoreWidth::U16 => ".u16",
            StoreWidth::U32 => ".u32",
            StoreWidth::U64 => ".u64",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(self) -> usize {
        match self {
            StoreWidth::U8 => 1,
            StoreWidth::U16 => 2,
            StoreWidth::U32 => 4,
            StoreWidth::U64 => 8,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag(tag: u8) -> Result<StoreWidth, SsaMerkleRolesCoreError> {
        match tag {
            1 => Ok(StoreWidth::U8),
            2 => Ok(StoreWidth::U16),
            3 => Ok(StoreWidth::U32),
            4 => Ok(StoreWidth::U64),
            _ => Err(SsaMerkleRolesCoreError::InvalidMemWidthToken),
        }
    }
}

/// Canonical `#![no_std]` POD memory region class (`1..=2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemRegionClass {
    Ram = 1,
    MmioVolatile = 2,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl MemRegionClass {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            MemRegionClass::Ram => ".ram",
            MemRegionClass::MmioVolatile => ".mmioVolatile",
        }
    }
}

/// Canonical `#![no_std]` POD built-in proved kernel kind (`1..=7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8 = 1,
    BytesEqAvx512 = 2,
    Rfc1071CksumU8 = 3,
    RespIndexLfAvx512 = 4,
    K1BaseScalar = 5,
    K1FastBitmask = 6,
    K1Avx2Lut = 7,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BuiltinCalleeKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag(tag: u8) -> Result<BuiltinCalleeKind, SsaMerkleRolesCoreError> {
        match tag {
            1 => Ok(BuiltinCalleeKind::Fnv1aHashU8),
            2 => Ok(BuiltinCalleeKind::BytesEqAvx512),
            3 => Ok(BuiltinCalleeKind::Rfc1071CksumU8),
            4 => Ok(BuiltinCalleeKind::RespIndexLfAvx512),
            5 => Ok(BuiltinCalleeKind::K1BaseScalar),
            6 => Ok(BuiltinCalleeKind::K1FastBitmask),
            7 => Ok(BuiltinCalleeKind::K1Avx2Lut),
            _ => Err(SsaMerkleRolesCoreError::UnknownBuiltinHash),
        }
    }
}

/// Canonical `#![no_std]` POD permit success predicate (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuccessPredicate {
    ReturnEqZero = 1,
    ReturnNonZero = 2,
    ReturnSignedNonNegative = 3,
    ReturnSignedPositive = 4,
}

/// Canonical `#![no_std]` POD mailbox word invariant.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MailboxWordInvariant {
    pub arg_idx: usize,
    pub byte_offset: u64,
    pub min_val: u64,
    pub max_val: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl MailboxWordInvariant {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exact(arg_idx: usize, byte_offset: u64, expected_val: u64) -> Self {
        Self {
            arg_idx,
            byte_offset,
            min_val: expected_val,
            max_val: expected_val,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn in_range(arg_idx: usize, byte_offset: u64, min_val: u64, max_val: u64) -> Self {
        Self {
            arg_idx,
            byte_offset,
            min_val,
            max_val,
        }
    }
}

/// Parsed `#![no_std]` POD `@pre` directive validated by Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsedPreDirective {
    ReadableConst(usize, u64),
    WritableConst(usize, u64),
    ReadableSlice(usize, usize, u64),
    WritableTable(usize, usize, u64, u64),
    ArgBounds(usize, u64, u64),
    HasWorldToken(bool),
}

/// Parsed `#![no_std]` binary operation statement spans (operands already swapped if needed).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinOpStmtSpans {
    pub op: ScalarBinOp,
    pub lhs_lo: usize,
    pub lhs_hi: usize,
    pub rhs_lo: usize,
    pub rhs_hi: usize,
}

/// Parsed `#![no_std]` memory access statement with split operand spans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemAccessFull {
    pub byte_order: ByteOrder,
    pub region: MemRegionClass,
    pub width_tag: u8,
    pub op0_lo: usize,
    pub op0_hi: usize,
    pub op1_lo: usize,
    pub op1_hi: usize,
    pub op2_lo: usize,
    pub op2_hi: usize,
}

/// Parsed `#![no_std]` call statement selector + `0..=4` split argument spans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallStmtFull {
    pub sel_lo: usize,
    pub sel_hi: usize,
    pub arg_count: usize,
    pub arg_los: [usize; 4],
    pub arg_his: [usize; 4],
}

/// Parsed `#![no_std]` function header with split `1..=4` parameter spans & buffers-first check.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnHeaderFull {
    pub name_lo: usize,
    pub name_hi: usize,
    pub trail_lo: usize,
    pub trail_hi: usize,
    pub arity: usize,
    pub param_name_los: [usize; 4],
    pub param_name_his: [usize; 4],
}

/// Closed fail-closed error enum for SSA Merkle header, canonical tags, `SwImportId` v2
/// role-table validation, `.nssa` syntax spans, and built-in proved kernel call verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SsaMerkleRolesCoreError {
    InvalidArity,
    SlotCountOutOfRange,
    RetSlotOutOfBounds,
    FrameBytesOverflow,
    EdgeCountOverflow,
    InvalidMerkleSchema,
    InvalidMerkleNodeKind,
    MerkleHeaderMismatch,
    EmptyMerkleBody,
    MerkleDigestMismatch,
    CalleeHashMismatch,
    UnknownCalleeEdge,
    InvalidStmtTag,
    InvalidBinOpToken,
    InvalidMemWidthToken,
    InvalidMemRegionTag,
    InvalidBlake3Hex,
    InvalidHexEncoding,
    InvalidPreArgIndex,
    ExtentLengthOutOfRange,
    InvalidWritableTableExtent,
    InvalidArgBounds,
    NestingDepthExceeded,
    StmtBudgetExceeded,
    DeBruijnSlotOutOfBounds,
    TrailingSource,
    UnreachableAfterRet,
    BreakOutsideLoop,
    InterleavedAbiParams,
    MissingCallHashBinding,
    SwCalleeArityMismatch,
    SwWritableExtentEscape,
    EmptyRoleLabel,
    InvalidRoleVersionTag,
    InvalidRoleParamKind,
    InterleavedRoleParams,
    RoleBufferPermissionMismatch,
    RoleMailboxAccessOutOfBounds,
    InvalidPermitSpec,
    UnknownBuiltinHash,
    AmbiguousBuiltinHash,
    BuiltinArityMismatch,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SsaMerkleRolesCoreError {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res =>
            ensures
                self == SsaMerkleRolesCoreError::InvalidMerkleSchema ==> res == "E_SW_MERKLE_SCHEMA",
                self == SsaMerkleRolesCoreError::InvalidMerkleNodeKind ==> res == "E_SW_MERKLE_KIND",
                self == SsaMerkleRolesCoreError::MerkleHeaderMismatch ==> res == "E_SW_MERKLE_HEADER_MISMATCH",
                self == SsaMerkleRolesCoreError::EmptyMerkleBody ==> res == "E_SW_MERKLE_BODY_DIGEST_MISMATCH",
                self == SsaMerkleRolesCoreError::UnknownBuiltinHash ==> res == "E_CALL_UNKNOWN_HASH",
                self == SsaMerkleRolesCoreError::AmbiguousBuiltinHash ==> res == "E_CALL_AMBIGUOUS_HASH",
                self == SsaMerkleRolesCoreError::BuiltinArityMismatch ==> res == "E_CALL_ARITY_MISMATCH",
                self == SsaMerkleRolesCoreError::SwWritableExtentEscape ==> res == "E_SW_WRITABLE_EXTENT_ESCAPE",
        )
    )]
    pub const fn error_code(self) -> &'static str {
        match self {
            SsaMerkleRolesCoreError::InvalidMerkleSchema => "E_SW_MERKLE_SCHEMA",
            SsaMerkleRolesCoreError::InvalidMerkleNodeKind => "E_SW_MERKLE_KIND",
            SsaMerkleRolesCoreError::MerkleHeaderMismatch => "E_SW_MERKLE_HEADER_MISMATCH",
            SsaMerkleRolesCoreError::EmptyMerkleBody => "E_SW_MERKLE_BODY_DIGEST_MISMATCH",
            SsaMerkleRolesCoreError::MerkleDigestMismatch => "E_SW_MERKLE_DIGEST_MISMATCH",
            SsaMerkleRolesCoreError::CalleeHashMismatch => "E_SW_MERKLE_CALLEE_HASH_MISMATCH",
            SsaMerkleRolesCoreError::UnknownCalleeEdge => "E_SW_MERKLE_UNKNOWN_CALLEE",
            SsaMerkleRolesCoreError::InvalidBlake3Hex => "E_INVALID_BLAKE3_HEX",
            SsaMerkleRolesCoreError::InvalidHexEncoding => "E_SW_MERKLE_HEX",
            SsaMerkleRolesCoreError::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
            SsaMerkleRolesCoreError::TrailingSource => "E_SW_TRAILING_SOURCE",
            SsaMerkleRolesCoreError::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
            SsaMerkleRolesCoreError::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
            SsaMerkleRolesCoreError::InterleavedAbiParams => "E_ABI_INTERLEAVED_PARAMS",
            SsaMerkleRolesCoreError::SwCalleeArityMismatch => "E_SW_CALLEE_ARITY_MISMATCH",
            SsaMerkleRolesCoreError::SwWritableExtentEscape => "E_SW_WRITABLE_EXTENT_ESCAPE",
            SsaMerkleRolesCoreError::EmptyRoleLabel
            | SsaMerkleRolesCoreError::InvalidRoleVersionTag
            | SsaMerkleRolesCoreError::InvalidRoleParamKind
            | SsaMerkleRolesCoreError::InterleavedRoleParams
            | SsaMerkleRolesCoreError::RoleBufferPermissionMismatch
            | SsaMerkleRolesCoreError::RoleMailboxAccessOutOfBounds
            | SsaMerkleRolesCoreError::InvalidPermitSpec => "E_OS_INVALID_ROLE_RULE",
            SsaMerkleRolesCoreError::UnknownBuiltinHash => "E_CALL_UNKNOWN_HASH",
            SsaMerkleRolesCoreError::AmbiguousBuiltinHash => "E_CALL_AMBIGUOUS_HASH",
            SsaMerkleRolesCoreError::BuiltinArityMismatch => "E_CALL_ARITY_MISMATCH",
            SsaMerkleRolesCoreError::InvalidArity
            | SsaMerkleRolesCoreError::SlotCountOutOfRange
            | SsaMerkleRolesCoreError::RetSlotOutOfBounds
            | SsaMerkleRolesCoreError::FrameBytesOverflow
            | SsaMerkleRolesCoreError::EdgeCountOverflow
            | SsaMerkleRolesCoreError::InvalidStmtTag
            | SsaMerkleRolesCoreError::InvalidBinOpToken
            | SsaMerkleRolesCoreError::InvalidMemWidthToken
            | SsaMerkleRolesCoreError::InvalidMemRegionTag
            | SsaMerkleRolesCoreError::InvalidPreArgIndex
            | SsaMerkleRolesCoreError::ExtentLengthOutOfRange
            | SsaMerkleRolesCoreError::InvalidWritableTableExtent
            | SsaMerkleRolesCoreError::InvalidArgBounds
            | SsaMerkleRolesCoreError::StmtBudgetExceeded
            | SsaMerkleRolesCoreError::DeBruijnSlotOutOfBounds
            | SsaMerkleRolesCoreError::MissingCallHashBinding => "E_SW_PARSE",
        }
    }
}

/// Map `NssaParserCoreError` to exact `noble-ssa-ast` parser error code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_nssa_parser_error_code(err: NssaParserCoreError) -> &'static str {
    match err {
        NssaParserCoreError::TrailingSource => "E_SW_TRAILING_SOURCE",
        NssaParserCoreError::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
        NssaParserCoreError::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
        NssaParserCoreError::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
        _ => "E_SW_PARSE",
    }
}

/// Pure `#![no_std]` POD descriptor of one `PortableSwContract` parameter role.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParamRoleSpec {
    pub kind_tag: u8,
    pub byte_len: u64,
    pub writable: bool,
}

/// Verified byte-range spans for a `.nssa` `fn <name>(<params>) -> i64 { <trail>` header line.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnHeaderSpans {
    pub name_lo: usize,
    pub name_hi: usize,
    pub params_lo: usize,
    pub params_hi: usize,
    pub trail_lo: usize,
    pub trail_hi: usize,
}

/// Verified byte-range span for a single `.nssa` function parameter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnParamSpan {
    pub is_buf: bool,
    pub name_lo: usize,
    pub name_hi: usize,
}

/// Verified classification of a `}` / `} else {` / `} else if <cond> {` line.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CloseBraceAction {
    pub kind: u8,
    pub cond_lo: usize,
    pub cond_hi: usize,
}

/// Verified header parse of `buf.load[_be].[volatile.]<width> <ops>` or `buf.store...`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemAccessHeader {
    pub byte_order: ByteOrder,
    pub region: MemRegionClass,
    pub width_tag: u8,
    pub ops_lo: usize,
    pub ops_hi: usize,
}

/// Verified spans of `<iter> in 0..<count> {`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForHeaderSpans {
    pub iter_lo: usize,
    pub iter_hi: usize,
    pub count_lo: usize,
    pub count_hi: usize,
}

/// Verified assignment LHS/RHS split and RHS classification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsgnSplit {
    pub lhs_lo: usize,
    pub lhs_hi: usize,
    pub rhs_kind: u8,
    pub rhs_lo: usize,
    pub rhs_hi: usize,
}

/// Verified call selector & argument list spans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallExprSpans {
    pub sel_lo: usize,
    pub sel_hi: usize,
    pub args_lo: usize,
    pub args_hi: usize,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ssa_merkle_header`].
///
/// Proves `1 <= arity <= 4`, `4 <= num_slots <= 16_384`, `ret_slot < num_slots`,
/// and exact 16-byte-aligned `frame_bytes <= 1 MiB`. Zero public fields, zero `Default`,
/// zero `Clone`, zero `Copy`, zero `Deserialize`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness;
/// let _forged = VerifiedSsaMerkleHeaderWitness {
///     arity: 2,
///     num_slots: 8,
///     ret_slot: 0,
///     frame_bytes: 64,
///     edge_count: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaMerkleHeaderWitness;
/// let _forged_oob = VerifiedSsaMerkleHeaderWitness {
///     arity: 0,
///     num_slots: 4,
///     ret_slot: 99,
///     frame_bytes: 0,
///     edge_count: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaMerkleHeaderWitness {
    arity: u32,
    num_slots: u32,
    ret_slot: u32,
    frame_bytes: u32,
    edge_count: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaMerkleHeaderWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_hdr_arity(*self)))]
    pub const fn arity(&self) -> u32 {
        self.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_hdr_num_slots(*self)))]
    pub const fn num_slots(&self) -> u32 {
        self.num_slots
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_hdr_ret_slot(*self)))]
    pub const fn ret_slot(&self) -> u32 {
        self.ret_slot
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_hdr_frame_bytes(*self)))]
    pub const fn frame_bytes(&self) -> u32 {
        self.frame_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_hdr_edge_count(*self)))]
    pub const fn edge_count(&self) -> u32 {
        self.edge_count
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_sw_import_role_contract`].
///
/// Proves valid `SwImportId` v2 role version tag (`2`), `1 <= arity <= 4`, buffers-first
/// zero-interleaving ABI, non-empty contract label, readable/writable extent backing, and
/// valid permit production/consumption tags. Zero public fields, zero `Default`, zero
/// `Clone`, zero `Copy`, zero `Deserialize`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness;
/// let _forged = VerifiedSwImportRoleWitness {
///     arity: 2,
///     readable_buf_count: 1,
///     writable_buf_count: 0,
///     permit_prod_tag: 0,
///     has_permit_consume: 0,
///     role_version_tag: 2,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSwImportRoleWitness;
/// let _forged_bad_ver = VerifiedSwImportRoleWitness {
///     arity: 4,
///     readable_buf_count: 0,
///     writable_buf_count: 4,
///     permit_prod_tag: 2,
///     has_permit_consume: 1,
///     role_version_tag: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSwImportRoleWitness {
    arity: u8,
    readable_buf_count: u8,
    writable_buf_count: u8,
    permit_prod_tag: u8,
    has_permit_consume: u8,
    role_version_tag: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSwImportRoleWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_arity(*self)))]
    pub const fn arity(&self) -> u8 {
        self.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_readable_count(*self)))]
    pub const fn readable_buf_count(&self) -> u8 {
        self.readable_buf_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_writable_count(*self)))]
    pub const fn writable_buf_count(&self) -> u8 {
        self.writable_buf_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_permit_prod_tag(*self)))]
    pub const fn permit_prod_tag(&self) -> u8 {
        self.permit_prod_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_has_permit_consume(*self)))]
    pub const fn has_permit_consume(&self) -> u8 {
        self.has_permit_consume
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_role_witness_version_tag(*self)))]
    pub const fn role_version_tag(&self) -> u8 {
        self.role_version_tag
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ssa_builtin_call`].
///
/// Proves that the trimmed hex selector (`8..=64` ASCII hex chars) uniquely matched exactly
/// one built-in proved kernel (`kind_tag` in `1..=7`, `leaf_idx < 7`) with exact arity
/// agreement (`expected_arity == arity`). Zero public fields, zero `Default`, zero `Clone`,
/// zero `Copy`, zero `Deserialize`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness;
/// let _forged = VerifiedSsaBuiltinCallWitness {
///     kind_tag: 1,
///     leaf_idx: 0,
///     callee_idx: 0,
///     arity: 2,
///     static_stack_bytes: 0,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_merkle_roles_core::VerifiedSsaBuiltinCallWitness;
/// let _forged_invalid = VerifiedSsaBuiltinCallWitness {
///     kind_tag: 99,
///     leaf_idx: 7,
///     callee_idx: 0,
///     arity: 9,
///     static_stack_bytes: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaBuiltinCallWitness {
    kind_tag: u8,
    leaf_idx: u8,
    callee_idx: usize,
    arity: u8,
    static_stack_bytes: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaBuiltinCallWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_builtin_witness_kind_tag(*self)))]
    pub const fn kind_tag(&self) -> u8 {
        self.kind_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_builtin_witness_leaf_idx(*self)))]
    pub const fn leaf_idx(&self) -> u8 {
        self.leaf_idx
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_builtin_witness_callee_idx(*self)))]
    pub const fn callee_idx(&self) -> usize {
        self.callee_idx
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_builtin_witness_arity(*self) as usize))]
    pub const fn arity(&self) -> usize {
        self.arity as usize
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_builtin_witness_stack_bytes(*self)))]
    pub const fn static_stack_bytes(&self) -> usize {
        self.static_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn builtin_kind(&self) -> BuiltinCalleeKind {
        match self.leaf_idx {
            0 => BuiltinCalleeKind::Fnv1aHashU8,
            1 => BuiltinCalleeKind::BytesEqAvx512,
            2 => BuiltinCalleeKind::Rfc1071CksumU8,
            3 => BuiltinCalleeKind::RespIndexLfAvx512,
            4 => BuiltinCalleeKind::K1BaseScalar,
            5 => BuiltinCalleeKind::K1FastBitmask,
            _ => BuiltinCalleeKind::K1Avx2Lut,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_name(&self) -> &'static str {
        builtin_leaf_canonical_name(self.leaf_idx)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ssa_blake3_bytes(&self) -> [u8; 32] {
        builtin_leaf_digest(self.leaf_idx, 0)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn raw_text_blake3_bytes(&self) -> [u8; 32] {
        builtin_leaf_digest(self.leaf_idx, 1)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_merkle_hdr_arity(w: VerifiedSsaMerkleHeaderWitness) -> u32 {
    w.arity
}

pub closed spec fn spec_merkle_hdr_num_slots(w: VerifiedSsaMerkleHeaderWitness) -> u32 {
    w.num_slots
}

pub closed spec fn spec_merkle_hdr_ret_slot(w: VerifiedSsaMerkleHeaderWitness) -> u32 {
    w.ret_slot
}

pub closed spec fn spec_merkle_hdr_frame_bytes(w: VerifiedSsaMerkleHeaderWitness) -> u32 {
    w.frame_bytes
}

pub closed spec fn spec_merkle_hdr_edge_count(w: VerifiedSsaMerkleHeaderWitness) -> u32 {
    w.edge_count
}

pub closed spec fn spec_role_witness_arity(w: VerifiedSwImportRoleWitness) -> u8 {
    w.arity
}

pub closed spec fn spec_role_witness_readable_count(w: VerifiedSwImportRoleWitness) -> u8 {
    w.readable_buf_count
}

pub closed spec fn spec_role_witness_writable_count(w: VerifiedSwImportRoleWitness) -> u8 {
    w.writable_buf_count
}

pub closed spec fn spec_role_witness_permit_prod_tag(w: VerifiedSwImportRoleWitness) -> u8 {
    w.permit_prod_tag
}

pub closed spec fn spec_role_witness_has_permit_consume(w: VerifiedSwImportRoleWitness) -> u8 {
    w.has_permit_consume
}

pub closed spec fn spec_role_witness_version_tag(w: VerifiedSwImportRoleWitness) -> u8 {
    w.role_version_tag
}

pub closed spec fn spec_builtin_witness_kind_tag(w: VerifiedSsaBuiltinCallWitness) -> u8 {
    w.kind_tag
}

pub closed spec fn spec_builtin_witness_leaf_idx(w: VerifiedSsaBuiltinCallWitness) -> u8 {
    w.leaf_idx
}

pub closed spec fn spec_builtin_witness_callee_idx(w: VerifiedSsaBuiltinCallWitness) -> usize {
    w.callee_idx
}

pub closed spec fn spec_builtin_witness_arity(w: VerifiedSsaBuiltinCallWitness) -> u8 {
    w.arity
}

pub closed spec fn spec_builtin_witness_stack_bytes(w: VerifiedSsaBuiltinCallWitness) -> usize {
    w.static_stack_bytes
}

/// Pure spec predicate for a valid SSA Merkle v2 header geometry.
pub open spec fn spec_ssa_merkle_header_valid(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
) -> bool {
    1usize <= arity
        && arity <= SSA_MAX_ARITY
        && SSA_MIN_SLOTS <= num_slots
        && num_slots <= SSA_MAX_SLOTS
        && ret_slot < num_slots
        && edge_count <= u32::MAX as usize
}

/// Exact 16-byte-aligned stack frame byte size for `num_slots` 8-byte slots.
pub open spec fn spec_aligned_frame_bytes(num_slots: int) -> int {
    ((num_slots * 8 + 15) / 16) * 16
}

/// Pure spec predicate for a valid lowercase hexadecimal byte (`0-9` or `a-f`).
pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

/// Pure spec predicate for a valid 64-byte lowercase BLAKE3 hex string.
pub open spec fn spec_is_blake3_hex_lower(bytes: Seq<u8>) -> bool {
    bytes.len() == 64
        && (forall|i: int| 0 <= i < 64 ==> spec_is_lower_hex_byte(#[trigger] bytes[i]))
}

/// Pure spec predicate that `bytes` has at least one non-ASCII-whitespace byte.
pub open spec fn spec_has_non_ws_byte(bytes: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < bytes.len() && !spec_is_ascii_ws(#[trigger] bytes[i])
}

/// Pure spec predicate for valid parameter contract kind tag (`1..=5`).
pub open spec fn spec_valid_param_kind_tag(tag: u8) -> bool {
    tag == PARAM_KIND_SCALAR
        || tag == PARAM_KIND_READABLE_BUF
        || tag == PARAM_KIND_WRITABLE_BUF
        || tag == PARAM_KIND_PROTECTED_REGION
        || tag == PARAM_KIND_AFFINE_PERMIT
}

/// True iff parameter kind tag represents a buffer / pointer parameter (`2`, `3`, or `4`).
pub open spec fn spec_param_kind_is_buffer(tag: u8) -> bool {
    tag == PARAM_KIND_READABLE_BUF
        || tag == PARAM_KIND_WRITABLE_BUF
        || tag == PARAM_KIND_PROTECTED_REGION
}

/// Pure spec predicate that `(arg_idx, req_len)` is backed in `pairs`.
pub open spec fn spec_pairs_back(pairs: Seq<(usize, u64)>, arg_idx: usize, req_len: u64) -> bool {
    exists|k: int|
        0 <= k < pairs.len()
            && (#[trigger] pairs[k]).0 == arg_idx
            && pairs[k].1 >= req_len
}

/// Pure spec predicate that `entry_pre` constant extents back `(arg_idx, req_len, need_write)`.
pub open spec fn spec_entry_pre_backs_role(
    readable: Seq<(usize, u64)>,
    writable: Seq<(usize, u64)>,
    arg_idx: usize,
    req_len: u64,
    need_write: bool,
) -> bool {
    spec_pairs_back(writable, arg_idx, req_len)
        || (!need_write && spec_pairs_back(readable, arg_idx, req_len))
}

/// Pure spec predicate for valid `call_sw` arity and writable-extent non-escape.
pub open spec fn spec_call_sw_write_compat(
    expected_arity: usize,
    got_arity: usize,
    callee_mutates: bool,
    caller_has_world: bool,
    caller_mutates: bool,
) -> bool {
    1usize <= got_arity
        && got_arity <= SSA_MAX_ARITY
        && expected_arity == got_arity
        && (!callee_mutates || (caller_has_world && caller_mutates))
}

/// Pure spec predicate for valid de Bruijn slot index.
pub open spec fn spec_de_bruijn_slot_valid(slot: usize, num_slots: usize) -> bool {
    num_slots <= SSA_MAX_SLOTS && slot < num_slots
}

/// Pure spec predicate for valid built-in leaf index (`0..7`).
pub open spec fn spec_builtin_arity_for_leaf(leaf_idx: u8) -> u8 {
    if leaf_idx == 0u8 {
        2u8
    } else if leaf_idx == 3u8 {
        4u8
    } else {
        3u8
    }
}

/// Constructive refutation: any arity `0` or `> 4` NEVER satisfies `spec_ssa_merkle_header_valid`.
pub proof fn lemma_ssa_merkle_header_bad_arity_rejected(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
)
    requires
        arity == 0usize || arity > SSA_MAX_ARITY,
    ensures
        !spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count),
{
}

/// Constructive refutation: any `ret_slot >= num_slots` NEVER satisfies `spec_ssa_merkle_header_valid`.
pub proof fn lemma_ssa_merkle_header_ret_slot_oob_rejected(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
)
    requires
        ret_slot >= num_slots,
    ensures
        !spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count),
{
}

/// Constructive refutation: any `num_slots < 4` or `num_slots > 16_384` NEVER satisfies
/// `spec_ssa_merkle_header_valid`.
pub proof fn lemma_ssa_merkle_header_slot_overflow_rejected(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
)
    requires
        num_slots < SSA_MIN_SLOTS || num_slots > SSA_MAX_SLOTS,
    ensures
        !spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count),
{
}

/// Constructive refutation: if `writable` has no backing entry for `(arg_idx, req_len)`,
/// NO amount of `readable` extents can EVER back a writable buffer role (`need_write == true`).
pub proof fn lemma_readonly_extent_cannot_back_writable_role(
    readable: Seq<(usize, u64)>,
    writable: Seq<(usize, u64)>,
    arg_idx: usize,
    req_len: u64,
)
    requires
        !spec_pairs_back(writable, arg_idx, req_len),
    ensures
        !spec_entry_pre_backs_role(readable, writable, arg_idx, req_len, true),
{
}

/// Constructive refutation: if a scalar role precedes a buffer role, the parameter
/// buffer-flag sequence NEVER satisfies `spec_buffers_first_abi`.
pub proof fn lemma_interleaved_role_params_rejected(
    param_is_buf: Seq<bool>,
    scalar_idx: int,
    buf_idx: int,
)
    requires
        0 <= scalar_idx < buf_idx < param_is_buf.len(),
        !param_is_buf[scalar_idx],
        param_is_buf[buf_idx],
    ensures
        !spec_buffers_first_abi(param_is_buf),
{
    if spec_buffers_first_abi(param_is_buf) {
        assert(!param_is_buf[buf_idx]);
        assert(false);
    }
}

/// Constructive refutation: a mutating `call_sw` callee invoked by a caller lacking either
/// `has_world_token` or a writable extent NEVER satisfies `spec_call_sw_write_compat`.
pub proof fn lemma_callee_mutates_without_caller_write_rejected(
    expected_arity: usize,
    got_arity: usize,
    caller_has_world: bool,
    caller_mutates: bool,
)
    requires
        !caller_has_world || !caller_mutates,
    ensures
        !spec_call_sw_write_compat(expected_arity, got_arity, true, caller_has_world, caller_mutates),
{
}

/// Constructive refutation: any de Bruijn slot index `>= num_slots` is always rejected.
pub proof fn lemma_de_bruijn_slot_oob_rejected(slot: usize, num_slots: usize)
    requires
        slot >= num_slots,
    ensures
        !spec_de_bruijn_slot_valid(slot, num_slots),
{
}

/// Proves all 14 canonical statement tags are pairwise distinct and bounded in `0..=13`.
pub proof fn lemma_stmt_tags_distinct_and_bounded()
    ensures
        STMT_TAG_NOP < STMT_TAG_SET_CONST,
        STMT_TAG_SET_CONST < STMT_TAG_COPY,
        STMT_TAG_COPY < STMT_TAG_BINOP,
        STMT_TAG_BINOP < STMT_TAG_LOAD,
        STMT_TAG_LOAD < STMT_TAG_LOAD_BE,
        STMT_TAG_LOAD_BE < STMT_TAG_STORE,
        STMT_TAG_STORE < STMT_TAG_STORE_BE,
        STMT_TAG_STORE_BE < STMT_TAG_CALL,
        STMT_TAG_CALL < STMT_TAG_IF_NZ,
        STMT_TAG_IF_NZ < STMT_TAG_FOR_LOOP,
        STMT_TAG_FOR_LOOP < STMT_TAG_PAIR,
        STMT_TAG_PAIR < STMT_TAG_CALL_SW,
        STMT_TAG_CALL_SW < STMT_TAG_BREAK_IF,
        STMT_TAG_BREAK_IF == 13u8,
{
}

/// Proves that `SwImportId` v2 role parameter kinds cleanly partition into buffers vs scalars.
pub proof fn lemma_role_param_kinds_partition()
    ensures
        !spec_param_kind_is_buffer(PARAM_KIND_SCALAR),
        spec_param_kind_is_buffer(PARAM_KIND_READABLE_BUF),
        spec_param_kind_is_buffer(PARAM_KIND_WRITABLE_BUF),
        spec_param_kind_is_buffer(PARAM_KIND_PROTECTED_REGION),
        !spec_param_kind_is_buffer(PARAM_KIND_AFFINE_PERMIT),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@.len() == b@.len() && (forall|i: int| 0 <= i < a@.len() ==> #[trigger] a@[i] == b@[i])),
))]
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        res ==> hi - lo >= pat@.len(),
))]
fn range_starts_with(bytes: &[u8], lo: usize, hi: usize, pat: &[u8]) -> bool {
    if hi - lo < pat.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi && hi <= bytes@.len(),
            hi - lo >= pat@.len(),
            0 <= i <= pat@.len(),
        decreases pat@.len() - i,
    ))]
    while i < pat.len() {
        if bytes[lo + i] != pat[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Some(pos) => lo <= pos && pos < hi && bytes@[pos as int] == needle,
            None => true,
        }
))]
fn find_byte_in_range(bytes: &[u8], lo: usize, hi: usize, needle: u8) -> Option<usize> {
    let mut i = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi && hi <= bytes@.len(),
        decreases hi - i,
    ))]
    while i < hi {
        if bytes[i] == needle {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Some(pos) => lo <= pos && pos < hi && spec_is_ascii_ws(bytes@[pos as int]),
            None => true,
        }
))]
fn find_ws_in_range(bytes: &[u8], lo: usize, hi: usize) -> Option<usize> {
    let mut i = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi && hi <= bytes@.len(),
        decreases hi - i,
    ))]
    while i < hi {
        if is_ascii_ws(bytes[i]) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_valid_param_kind_tag(tag),
))]
#[inline]
pub const fn is_valid_param_kind_tag(tag: u8) -> bool {
    tag >= PARAM_KIND_SCALAR && tag <= PARAM_KIND_AFFINE_PERMIT
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_param_kind_is_buffer(tag),
))]
#[inline]
pub const fn param_kind_is_buffer(tag: u8) -> bool {
    tag == PARAM_KIND_READABLE_BUF
        || tag == PARAM_KIND_WRITABLE_BUF
        || tag == PARAM_KIND_PROTECTED_REGION
}

/// Validate and mint [`VerifiedSsaMerkleHeaderWitness`], proving exact arity (`1..=4`),
/// slot budget (`4..=16_384`), de Bruijn `ret_slot < num_slots`, 16-byte-aligned
/// `frame_bytes <= 1 MiB`, and `u32`-representable edge count.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count),
            match res {
                Ok(w) => {
                    spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count)
                        && (spec_merkle_hdr_arity(w) as usize) == arity
                        && (spec_merkle_hdr_num_slots(w) as usize) == num_slots
                        && (spec_merkle_hdr_ret_slot(w) as usize) == ret_slot
                        && (spec_merkle_hdr_edge_count(w) as usize) == edge_count
                        && (spec_merkle_hdr_frame_bytes(w) as int) == spec_aligned_frame_bytes(num_slots as int)
                        && (spec_merkle_hdr_frame_bytes(w) as usize) <= SSA_MAX_FRAME_BYTES
                },
                Err(SsaMerkleRolesCoreError::InvalidArity) => arity == 0usize || arity > SSA_MAX_ARITY,
                Err(SsaMerkleRolesCoreError::SlotCountOutOfRange) => {
                    1usize <= arity && arity <= SSA_MAX_ARITY
                        && (num_slots < SSA_MIN_SLOTS || num_slots > SSA_MAX_SLOTS)
                },
                Err(SsaMerkleRolesCoreError::RetSlotOutOfBounds) => {
                    1usize <= arity && arity <= SSA_MAX_ARITY
                        && SSA_MIN_SLOTS <= num_slots && num_slots <= SSA_MAX_SLOTS
                        && ret_slot >= num_slots
                },
                Err(SsaMerkleRolesCoreError::EdgeCountOverflow) => {
                    1usize <= arity && arity <= SSA_MAX_ARITY
                        && SSA_MIN_SLOTS <= num_slots && num_slots <= SSA_MAX_SLOTS
                        && ret_slot < num_slots
                        && edge_count > u32::MAX as usize
                },
                Err(_) => false,
            }
    )
)]
pub fn verify_ssa_merkle_header(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
) -> Result<VerifiedSsaMerkleHeaderWitness, SsaMerkleRolesCoreError> {
    if arity == 0 || arity > SSA_MAX_ARITY {
        return Err(SsaMerkleRolesCoreError::InvalidArity);
    }
    if num_slots < SSA_MIN_SLOTS || num_slots > SSA_MAX_SLOTS {
        return Err(SsaMerkleRolesCoreError::SlotCountOutOfRange);
    }
    if ret_slot >= num_slots {
        return Err(SsaMerkleRolesCoreError::RetSlotOutOfBounds);
    }
    let edge_u32 = match checked_usize_to_u32(edge_count) {
        Ok(v) => v,
        Err(_) => return Err(SsaMerkleRolesCoreError::EdgeCountOverflow),
    };
    let raw_bytes: usize = num_slots * 8;
    let aligned_bytes: usize = ((raw_bytes + 15) / 16) * 16;
    Ok(VerifiedSsaMerkleHeaderWitness {
        arity: arity as u32,
        num_slots: num_slots as u32,
        ret_slot: ret_slot as u32,
        frame_bytes: aligned_bytes as u32,
        edge_count: edge_u32,
    })
}

/// Encode the canonical 71-byte Merkle v2 header directly from a [`VerifiedSsaMerkleHeaderWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_header_v2_matches_bytes(
                NssaMerkleHeaderV2 {
                    arity: spec_merkle_hdr_arity(*witness),
                    num_slots: spec_merkle_hdr_num_slots(*witness),
                    ret_slot: spec_merkle_hdr_ret_slot(*witness),
                    entry_pre_blake3: *entry_pre_blake3,
                    edge_count: spec_merkle_hdr_edge_count(*witness),
                },
                res@,
            ),
    )
)]
pub fn encode_verified_merkle_v2_header(
    witness: &VerifiedSsaMerkleHeaderWitness,
    entry_pre_blake3: &[u8; 32],
) -> [u8; NSSA_MERKLE_FIXED_HEADER_BYTES] {
    let hdr = NssaMerkleHeaderV2 {
        arity: witness.arity(),
        num_slots: witness.num_slots(),
        ret_slot: witness.ret_slot(),
        entry_pre_blake3: *entry_pre_blake3,
        edge_count: witness.edge_count(),
    };
    encode_merkle_v2_header(&hdr)
}

/// Validate Merkle v2 schema (`"noble-merkle-ssa/v1"`), node kind (`"store_world_v2"`),
/// header geometry, header prefix match, and non-empty body slice, returning the minted
/// [`VerifiedSsaMerkleHeaderWitness`] and body start offset.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((w, body_start)) => {
                    spec_ssa_merkle_header_valid(arity, num_slots, ret_slot, edge_count)
                        && (spec_merkle_hdr_arity(w) as usize) == arity
                        && (spec_merkle_hdr_num_slots(w) as usize) == num_slots
                        && (spec_merkle_hdr_ret_slot(w) as usize) == ret_slot
                        && (spec_merkle_hdr_edge_count(w) as usize) == edge_count
                        && body_start == expected_header_prefix@.len()
                        && body_start < raw@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn verify_ssa_merkle_node_envelope(
    schema: &[u8],
    node_kind: &[u8],
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
    raw: &[u8],
    expected_header_prefix: &[u8],
) -> Result<(VerifiedSsaMerkleHeaderWitness, usize), SsaMerkleRolesCoreError> {
    if !bytes_eq(schema, &SSA_MERKLE_SCHEMA_V1_BYTES) {
        return Err(SsaMerkleRolesCoreError::InvalidMerkleSchema);
    }
    if !bytes_eq(node_kind, &SSA_MERKLE_NODE_KIND_V2_BYTES) {
        return Err(SsaMerkleRolesCoreError::InvalidMerkleNodeKind);
    }
    let witness = match verify_ssa_merkle_header(arity, num_slots, ret_slot, edge_count) {
        Ok(w) => w,
        Err(_) => return Err(SsaMerkleRolesCoreError::MerkleHeaderMismatch),
    };
    let body_start = match verify_merkle_v2_header_prefix_and_body(raw, expected_header_prefix) {
        Ok(bs) => bs,
        Err(NssaMerkleCoreError::EmptyBodySlice) => {
            return Err(SsaMerkleRolesCoreError::EmptyMerkleBody);
        }
        Err(_) => return Err(SsaMerkleRolesCoreError::MerkleHeaderMismatch),
    };
    Ok((witness, body_start))
}

/// Validate a de Bruijn slot index (`slot < num_slots <= SSA_MAX_SLOTS`) and return its `u32`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_de_bruijn_slot_valid(slot, num_slots),
            match res {
                Ok(v) => (v as usize) == slot && slot < num_slots && num_slots <= SSA_MAX_SLOTS,
                Err(SsaMerkleRolesCoreError::DeBruijnSlotOutOfBounds) => {
                    !spec_de_bruijn_slot_valid(slot, num_slots)
                },
                Err(_) => false,
            }
    )
)]
pub fn validate_de_bruijn_slot_index(
    slot: usize,
    num_slots: usize,
) -> Result<u32, SsaMerkleRolesCoreError> {
    if num_slots > SSA_MAX_SLOTS || slot >= num_slots {
        return Err(SsaMerkleRolesCoreError::DeBruijnSlotOutOfBounds);
    }
    Ok(slot as u32)
}

/// Validate control-flow nesting depth (`<= 64`) and statement count budget (`<= max_stmts <= 1_048_576`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (nesting_depth <= SSA_MAX_NESTING_DEPTH
                && max_stmts <= SSA_MAX_STMT_BUDGET
                && stmt_count <= max_stmts),
    )
)]
pub fn validate_nesting_and_stmt_budget(
    nesting_depth: usize,
    stmt_count: usize,
    max_stmts: usize,
) -> Result<(), SsaMerkleRolesCoreError> {
    if nesting_depth > SSA_MAX_NESTING_DEPTH {
        return Err(SsaMerkleRolesCoreError::NestingDepthExceeded);
    }
    if max_stmts > SSA_MAX_STMT_BUDGET || stmt_count > max_stmts {
        return Err(SsaMerkleRolesCoreError::StmtBudgetExceeded);
    }
    Ok(())
}

/// Validate a canonical SSA statement tag (`0..=13`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> tag <= STMT_TAG_BREAK_IF,
    )
)]
pub const fn validate_stmt_tag(tag: u8) -> Result<(), SsaMerkleRolesCoreError> {
    if tag > STMT_TAG_BREAK_IF {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    Ok(())
}

/// Validate Merkle v2 call edge tag & `SwImportId` hash binding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                (!is_sw && edge_tag == NSSA_TAG_EDGE_BUILTIN)
                    || (is_sw
                        && (edge_tag == NSSA_TAG_EDGE_SW_CALLEE
                            || (edge_tag == NSSA_TAG_EDGE_SW_IMPORT && hash_matches)))
            ),
    )
)]
pub const fn validate_merkle_v2_call_edge_binding(
    is_sw: bool,
    edge_tag: u8,
    hash_matches: bool,
) -> Result<(), SsaMerkleRolesCoreError> {
    if !is_sw {
        if edge_tag == NSSA_TAG_EDGE_BUILTIN {
            Ok(())
        } else {
            Err(SsaMerkleRolesCoreError::UnknownCalleeEdge)
        }
    } else if edge_tag == NSSA_TAG_EDGE_SW_IMPORT {
        if hash_matches {
            Ok(())
        } else {
            Err(SsaMerkleRolesCoreError::CalleeHashMismatch)
        }
    } else if edge_tag == NSSA_TAG_EDGE_SW_CALLEE {
        Ok(())
    } else {
        Err(SsaMerkleRolesCoreError::UnknownCalleeEdge)
    }
}

/// Decode a `.nssa` `i64.<op>` token into `(ScalarBinOp, swap_operands)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((_op, _swap)) => true,
                Err(SsaMerkleRolesCoreError::InvalidBinOpToken) => true,
                Err(_) => false,
            }
    )
)]
pub fn parse_scalar_binop_tok(tok: &[u8]) -> Result<(ScalarBinOp, bool), SsaMerkleRolesCoreError> {
    if tok.len() == 2 {
        let a = tok[0];
        let b = tok[1];
        if a == 0x6fu8 && b == 0x72u8 {
            return Ok((ScalarBinOp::Bor, false));
        }
        if a == 0x65u8 && b == 0x71u8 {
            return Ok((ScalarBinOp::Eq, false));
        }
        if a == 0x6eu8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Ne, false));
        }
        if a == 0x6cu8 && b == 0x74u8 {
            return Ok((ScalarBinOp::Slt, false));
        }
        if a == 0x6cu8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Sle, false));
        }
        if a == 0x67u8 && b == 0x74u8 {
            return Ok((ScalarBinOp::Slt, true));
        }
        if a == 0x67u8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Sle, true));
        }
        return Err(SsaMerkleRolesCoreError::InvalidBinOpToken);
    }
    if tok.len() == 3 {
        let a = tok[0];
        let b = tok[1];
        let c = tok[2];
        if a == 0x61u8 && b == 0x64u8 && c == 0x64u8 {
            return Ok((ScalarBinOp::Add, false));
        }
        if a == 0x73u8 && b == 0x75u8 && c == 0x62u8 {
            return Ok((ScalarBinOp::Sub, false));
        }
        if a == 0x6du8 && b == 0x75u8 && c == 0x6cu8 {
            return Ok((ScalarBinOp::Mul, false));
        }
        if a == 0x61u8 && b == 0x6eu8 && c == 0x64u8 {
            return Ok((ScalarBinOp::Band, false));
        }
        if a == 0x78u8 && b == 0x6fu8 && c == 0x72u8 {
            return Ok((ScalarBinOp::Bxor, false));
        }
        if a == 0x73u8 && b == 0x68u8 && c == 0x6cu8 {
            return Ok((ScalarBinOp::Shl, false));
        }
        if a == 0x73u8 && b == 0x68u8 && c == 0x72u8 {
            return Ok((ScalarBinOp::Shr, false));
        }
        if a == 0x75u8 && b == 0x6cu8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Ult, false));
        }
        if a == 0x75u8 && b == 0x6cu8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Ule, false));
        }
        if a == 0x73u8 && b == 0x6cu8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Slt, false));
        }
        if a == 0x73u8 && b == 0x6cu8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Sle, false));
        }
        if a == 0x75u8 && b == 0x67u8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Ult, true));
        }
        if a == 0x75u8 && b == 0x67u8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Ule, true));
        }
        if a == 0x73u8 && b == 0x67u8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Slt, true));
        }
        if a == 0x73u8 && b == 0x67u8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Sle, true));
        }
    }
    Err(SsaMerkleRolesCoreError::InvalidBinOpToken)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Ok(tag) => 1u8 <= tag && tag <= 4u8,
            Err(SsaMerkleRolesCoreError::InvalidMemWidthToken) => true,
            Err(_) => false,
        }
))]
fn parse_mem_width_range(bytes: &[u8], lo: usize, hi: usize) -> Result<u8, SsaMerkleRolesCoreError> {
    let len = hi - lo;
    if len == 2 && bytes[lo] == 0x75u8 && bytes[lo + 1] == 0x38u8 {
        return Ok(1);
    }
    if len == 3 && bytes[lo] == 0x75u8 {
        if bytes[lo + 1] == 0x31u8 && bytes[lo + 2] == 0x36u8 {
            return Ok(2);
        }
        if bytes[lo + 1] == 0x33u8 && bytes[lo + 2] == 0x32u8 {
            return Ok(3);
        }
        if bytes[lo + 1] == 0x36u8 && bytes[lo + 2] == 0x34u8 {
            return Ok(4);
        }
    }
    Err(SsaMerkleRolesCoreError::InvalidMemWidthToken)
}

/// Parse memory access width token (`"u8"`..`"u64"`) into canonical tag (`1..=4`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(tag) => 1u8 <= tag && tag <= 4u8,
                Err(SsaMerkleRolesCoreError::InvalidMemWidthToken) => true,
                Err(_) => false,
            }
    )
)]
pub fn parse_mem_width_tok(tok: &[u8]) -> Result<u8, SsaMerkleRolesCoreError> {
    parse_mem_width_range(tok, 0, tok.len())
}

/// Parse `buf.load[_be].[volatile.]<width> <ops>` or `buf.store[_be].[volatile.]<width> <ops>`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(h) => {
                    1u8 <= h.width_tag && h.width_tag <= 4u8
                        && h.ops_lo <= h.ops_hi && h.ops_hi <= line@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn parse_mem_access_header(
    line: &[u8],
    is_store: bool,
) -> Result<MemAccessHeader, SsaMerkleRolesCoreError> {
    let mut pos: usize = if is_store {
        if !range_starts_with(line, 0, line.len(), &[0x62u8, 0x75u8, 0x66u8, 0x2eu8, 0x73u8, 0x74u8, 0x6fu8, 0x72u8, 0x65u8]) {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        9
    } else {
        if !range_starts_with(line, 0, line.len(), &[0x62u8, 0x75u8, 0x66u8, 0x2eu8, 0x6cu8, 0x6fu8, 0x61u8, 0x64u8]) {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        8
    };
    let byte_order = if range_starts_with(line, pos, line.len(), &[0x5fu8, 0x62u8, 0x65u8, 0x2eu8]) {
        pos = pos + 4;
        ByteOrder::BigEndian
    } else if pos < line.len() && line[pos] == 0x2eu8 {
        pos = pos + 1;
        ByteOrder::LittleEndian
    } else {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    };
    let region = if range_starts_with(
        line,
        pos,
        line.len(),
        &[0x76u8, 0x6fu8, 0x6cu8, 0x61u8, 0x74u8, 0x69u8, 0x6cu8, 0x65u8, 0x2eu8],
    ) {
        pos = pos + 9;
        MemRegionClass::MmioVolatile
    } else {
        MemRegionClass::Ram
    };
    let ws = match find_ws_in_range(line, pos, line.len()) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (w_lo, w_hi) = trim_ascii_bounds(line, pos, ws);
    let width_tag = parse_mem_width_range(line, w_lo, w_hi)?;
    Ok(MemAccessHeader {
        byte_order,
        region,
        width_tag,
        ops_lo: ws + 1,
        ops_hi: line.len(),
    })
}

/// Parse a `.nssa` `fn <name>(<params>) -> i64 { <trail>` header line into verified spans.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => {
                    s.name_lo <= s.name_hi && s.name_hi <= line@.len()
                        && s.params_lo < s.params_hi && s.params_hi <= line@.len()
                        && s.trail_lo <= s.trail_hi && s.trail_hi <= line@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn parse_fn_header_spans(line: &[u8]) -> Result<FnHeaderSpans, SsaMerkleRolesCoreError> {
    if !range_starts_with(line, 0, line.len(), &[0x66u8, 0x6eu8, 0x20u8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let op = match find_byte_in_range(line, 3, line.len(), 0x28u8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let cl = match find_byte_in_range(line, 3, line.len(), 0x29u8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    if cl < op {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (name_lo, name_hi) = trim_ascii_bounds(line, 3, op);
    let (after_lo, after_hi) = trim_ascii_bounds(line, cl + 1, line.len());
    let brace = match find_byte_in_range(line, after_lo, after_hi, 0x7bu8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (rt_lo, rt_hi) = trim_ascii_bounds(line, after_lo, brace);
    if !range_starts_with(line, rt_lo, rt_hi, &[0x2du8, 0x3eu8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (ty_lo, ty_hi) = trim_ascii_bounds(line, rt_lo + 2, rt_hi);
    if ty_hi - ty_lo != 3 || !range_starts_with(line, ty_lo, ty_hi, &[0x69u8, 0x36u8, 0x34u8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (params_lo, params_hi) = trim_ascii_bounds(line, op + 1, cl);
    if params_lo >= params_hi {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    Ok(FnHeaderSpans {
        name_lo,
        name_hi,
        params_lo,
        params_hi,
        trail_lo: brace + 1,
        trail_hi: after_hi,
    })
}

/// Parse one comma-separated `.nssa` function parameter (`buf.u8 %x`, `buf %x`, or `%x: i64`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => s.name_lo <= s.name_hi && s.name_hi <= raw@.len(),
                Err(_) => true,
            }
    )
)]
pub fn parse_fn_param_span(raw: &[u8]) -> Result<FnParamSpan, SsaMerkleRolesCoreError> {
    let (lo, hi) = trim_ascii_bounds(raw, 0, raw.len());
    if range_starts_with(raw, lo, hi, &[0x62u8, 0x75u8, 0x66u8, 0x2eu8, 0x75u8, 0x38u8, 0x20u8]) {
        let (nlo, nhi) = trim_ascii_bounds(raw, lo + 7, hi);
        return Ok(FnParamSpan {
            is_buf: true,
            name_lo: nlo,
            name_hi: nhi,
        });
    }
    if range_starts_with(raw, lo, hi, &[0x62u8, 0x75u8, 0x66u8, 0x20u8]) {
        let (nlo, nhi) = trim_ascii_bounds(raw, lo + 4, hi);
        return Ok(FnParamSpan {
            is_buf: true,
            name_lo: nlo,
            name_hi: nhi,
        });
    }
    let colon = match find_byte_in_range(raw, lo, hi, 0x3au8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (ty_lo, ty_hi) = trim_ascii_bounds(raw, colon + 1, hi);
    if ty_hi - ty_lo != 3 || !range_starts_with(raw, ty_lo, ty_hi, &[0x69u8, 0x36u8, 0x34u8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (nlo, nhi) = trim_ascii_bounds(raw, lo, colon);
    Ok(FnParamSpan {
        is_buf: false,
        name_lo: nlo,
        name_hi: nhi,
    })
}

/// Classify a `.nssa` line starting with `}` into `Plain`, `Else`, or `ElseIf(cond)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(a) => {
                    a.kind <= CLOSE_BRACE_ELSE_IF
                        && a.cond_lo <= a.cond_hi && a.cond_hi <= line@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn classify_close_brace_line(
    line: &[u8],
    is_top: bool,
    is_if: bool,
) -> Result<CloseBraceAction, SsaMerkleRolesCoreError> {
    if line.len() == 0 || line[0] != 0x7du8 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    if line.len() == 1 {
        return Ok(CloseBraceAction {
            kind: CLOSE_BRACE_PLAIN,
            cond_lo: 0,
            cond_hi: 0,
        });
    }
    if is_top {
        return Err(SsaMerkleRolesCoreError::TrailingSource);
    }
    if !is_if {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (ab_lo, ab_hi) = trim_ascii_bounds(line, 1, line.len());
    if !range_starts_with(line, ab_lo, ab_hi, &[0x65u8, 0x6cu8, 0x73u8, 0x65u8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let ae_lo = ab_lo + 4;
    let (t_lo, t_hi) = trim_ascii_bounds(line, ae_lo, ab_hi);
    if t_hi - t_lo == 1 && line[t_lo] == 0x7bu8 {
        return Ok(CloseBraceAction {
            kind: CLOSE_BRACE_ELSE,
            cond_lo: 0,
            cond_hi: 0,
        });
    }
    if ae_lo < ab_hi
        && is_ascii_ws(line[ae_lo])
        && range_starts_with(line, t_lo, t_hi, &[0x69u8, 0x66u8])
        && t_lo + 2 < t_hi
        && is_ascii_ws(line[t_lo + 2])
    {
        let (c_lo, _) = trim_ascii_bounds(line, t_lo + 2, ab_hi);
        return Ok(CloseBraceAction {
            kind: CLOSE_BRACE_ELSE_IF,
            cond_lo: c_lo,
            cond_hi: ab_hi,
        });
    }
    Err(SsaMerkleRolesCoreError::InvalidStmtTag)
}

/// Parse the remainder of a `.nssa` `for <iter> in 0..<count> {` header line.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => {
                    s.iter_lo <= s.iter_hi && s.iter_hi <= rest@.len()
                        && s.count_lo <= s.count_hi && s.count_hi <= rest@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn parse_for_header_spans(rest: &[u8]) -> Result<ForHeaderSpans, SsaMerkleRolesCoreError> {
    if rest.len() == 0 || rest[rest.len() - 1] != 0x7bu8 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (lo, hi) = trim_ascii_bounds(rest, 0, rest.len() - 1);
    if hi - lo < 4 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let limit = hi - 3;
    let mut i = lo;
    let mut found: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= limit && limit + 3 == hi && hi <= rest@.len(),
            match found {
                Some(p) => lo <= p && p + 4 <= hi,
                None => true,
            },
        decreases limit - i,
    ))]
    while i < limit {
        if rest[i] == 0x20u8
            && rest[i + 1] == 0x69u8
            && rest[i + 2] == 0x6eu8
            && rest[i + 3] == 0x20u8
            && found.is_none()
        {
            found = Some(i);
        }
        i = i + 1;
    }
    let in_pos = match found {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (iter_lo, iter_hi) = trim_ascii_bounds(rest, lo, in_pos);
    let (rr_lo, rr_hi) = trim_ascii_bounds(rest, in_pos + 4, hi);
    if !range_starts_with(rest, rr_lo, rr_hi, &[0x30u8, 0x2eu8, 0x2eu8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (count_lo, count_hi) = trim_ascii_bounds(rest, rr_lo + 3, rr_hi);
    Ok(ForHeaderSpans {
        iter_lo,
        iter_hi,
        count_lo,
        count_hi,
    })
}

/// Split and classify a `.nssa` assignment line (`[let mut | set ] <lhs> = <rhs>`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => {
                    s.lhs_lo <= s.lhs_hi && s.lhs_hi <= line@.len()
                        && s.rhs_lo <= s.rhs_hi && s.rhs_hi <= line@.len()
                        && ASGN_RHS_CALL_SW <= s.rhs_kind && s.rhs_kind <= ASGN_RHS_CONST
                },
                Err(_) => true,
            }
    )
)]
pub fn parse_asgn_rhs_split(line: &[u8]) -> Result<AsgnSplit, SsaMerkleRolesCoreError> {
    let start: usize = if range_starts_with(
        line,
        0,
        line.len(),
        &[0x6cu8, 0x65u8, 0x74u8, 0x20u8, 0x6du8, 0x75u8, 0x74u8, 0x20u8],
    ) {
        8
    } else if range_starts_with(line, 0, line.len(), &[0x73u8, 0x65u8, 0x74u8, 0x20u8]) {
        4
    } else {
        0
    };
    let eq = match find_byte_in_range(line, start, line.len(), 0x3du8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (lhs_lo, lhs_hi) = trim_ascii_bounds(line, start, eq);
    let (rlo, rhi) = trim_ascii_bounds(line, eq + 1, line.len());
    if range_starts_with(
        line,
        rlo,
        rhi,
        &[0x63u8, 0x61u8, 0x6cu8, 0x6cu8, 0x5fu8, 0x73u8, 0x77u8, 0x20u8],
    ) {
        let (a, b) = trim_ascii_bounds(line, rlo + 8, rhi);
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_CALL_SW, rhs_lo: a, rhs_hi: b });
    }
    if range_starts_with(line, rlo, rhi, &[0x63u8, 0x61u8, 0x6cu8, 0x6cu8, 0x20u8]) {
        let (a, b) = trim_ascii_bounds(line, rlo + 5, rhi);
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_CALL, rhs_lo: a, rhs_hi: b });
    }
    if range_starts_with(
        line,
        rlo,
        rhi,
        &[0x62u8, 0x75u8, 0x66u8, 0x2eu8, 0x6cu8, 0x6fu8, 0x61u8, 0x64u8],
    ) {
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_LOAD, rhs_lo: rlo, rhs_hi: rhi });
    }
    if range_starts_with(line, rlo, rhi, &[0x69u8, 0x36u8, 0x34u8, 0x2eu8]) {
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_BINOP, rhs_lo: rlo + 4, rhs_hi: rhi });
    }
    if range_starts_with(line, rlo, rhi, &[0x63u8, 0x6fu8, 0x70u8, 0x79u8, 0x20u8]) {
        let (a, b) = trim_ascii_bounds(line, rlo + 5, rhi);
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_COPY, rhs_lo: a, rhs_hi: b });
    }
    if rlo < rhi && line[rlo] == 0x25u8 {
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_COPY, rhs_lo: rlo, rhs_hi: rhi });
    }
    if range_starts_with(line, rlo, rhi, &[0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8, 0x20u8]) {
        let (a, b) = trim_ascii_bounds(line, rlo + 6, rhi);
        return Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_CONST, rhs_lo: a, rhs_hi: b });
    }
    Ok(AsgnSplit { lhs_lo, lhs_hi, rhs_kind: ASGN_RHS_CONST, rhs_lo: rlo, rhs_hi: rhi })
}

/// Classify a `@pre` directive keyword into `(directive_tag 1..=6, exact_token_count)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((tag, cnt)) => PRE_DIR_READABLE_CONST <= tag && tag <= PRE_DIR_HAS_WORLD_TOKEN && 2 <= cnt && cnt <= 5,
                Err(_) => true,
            }
    )
)]
pub fn parse_pre_directive_kind(kw: &[u8]) -> Result<(u8, usize), SsaMerkleRolesCoreError> {
    if bytes_eq(kw, &[0x72u8, 0x65u8, 0x61u8, 0x64u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        return Ok((PRE_DIR_READABLE_CONST, 3));
    }
    if bytes_eq(kw, &[0x77u8, 0x72u8, 0x69u8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        return Ok((PRE_DIR_WRITABLE_CONST, 3));
    }
    if bytes_eq(kw, &[0x72u8, 0x65u8, 0x61u8, 0x64u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x73u8, 0x6cu8, 0x69u8, 0x63u8, 0x65u8]) {
        return Ok((PRE_DIR_READABLE_SLICE, 4));
    }
    if bytes_eq(kw, &[0x77u8, 0x72u8, 0x69u8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8]) {
        return Ok((PRE_DIR_WRITABLE_TABLE, 5));
    }
    if bytes_eq(kw, &[0x61u8, 0x72u8, 0x67u8, 0x5fu8, 0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8, 0x73u8])
        || bytes_eq(kw, &[0x61u8, 0x72u8, 0x67u8, 0x5fu8, 0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8])
    {
        return Ok((PRE_DIR_ARG_BOUNDS, 4));
    }
    if bytes_eq(kw, &[0x68u8, 0x61u8, 0x73u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8, 0x5fu8, 0x74u8, 0x6fu8, 0x6bu8, 0x65u8, 0x6eu8]) {
        return Ok((PRE_DIR_HAS_WORLD_TOKEN, 2));
    }
    Err(SsaMerkleRolesCoreError::InvalidStmtTag)
}

/// Parse a `@pre` argument index token (rejecting `-`/`+` signs and values `>= 4`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(idx) => idx < SSA_MAX_ARITY,
                Err(_) => true,
            }
    )
)]
pub fn parse_pre_arg_idx_tok(tok: &[u8]) -> Result<usize, SsaMerkleRolesCoreError> {
    let (lo, hi) = trim_ascii_bounds(tok, 0, tok.len());
    let mut i = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi && hi <= tok@.len(),
        decreases hi - i,
    ))]
    while i < hi && tok[i] == 0x5fu8 {
        i = i + 1;
    }
    if i >= hi || tok[i] == 0x2du8 || tok[i] == 0x2bu8 {
        return Err(SsaMerkleRolesCoreError::InvalidPreArgIndex);
    }
    let val = match parse_nssa_u64_imm(tok) {
        Ok(v) => v,
        Err(_) => return Err(SsaMerkleRolesCoreError::InvalidPreArgIndex),
    };
    validate_pre_arg_index(val)
}

/// Extract verified selector and argument spans from a `.nssa` `call` / `call_sw` expression.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(s) => {
                    s.sel_lo <= s.sel_hi && s.sel_hi <= expr@.len()
                        && s.args_lo <= s.args_hi && s.args_hi <= expr@.len()
                },
                Err(_) => true,
            }
    )
)]
pub fn parse_call_selector_and_args_span(
    expr: &[u8],
    is_sw: bool,
) -> Result<CallExprSpans, SsaMerkleRolesCoreError> {
    let (hp, op, cl) = match find_call_parens_and_hash(expr) {
        Ok(v) => v,
        Err(NssaParserCoreError::MissingCallHashBinding) => {
            return Err(SsaMerkleRolesCoreError::MissingCallHashBinding);
        }
        Err(_) => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (sel_lo, sel_hi) = if is_sw {
        let (_, head_hi) = trim_ascii_bounds(expr, 0, op);
        if hp + 1 <= head_hi {
            (hp + 1, head_hi)
        } else {
            (hp + 1, op)
        }
    } else {
        trim_ascii_bounds(expr, hp + 1, op)
    };
    let (args_lo, args_hi) = trim_ascii_bounds(expr, op + 1, cl);
    Ok(CallExprSpans {
        sel_lo,
        sel_hi,
        args_lo,
        args_hi,
    })
}

/// Validate a 64-byte lowercase hexadecimal BLAKE3 digest string.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_is_blake3_hex_lower(bytes@),
    )
)]
pub fn validate_blake3_hex_lower(bytes: &[u8]) -> Result<(), SsaMerkleRolesCoreError> {
    if bytes.len() != 64 {
        return Err(SsaMerkleRolesCoreError::InvalidBlake3Hex);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() == 64,
            0 <= i <= 64,
            forall|k: int| 0 <= k < i as int ==> spec_is_lower_hex_byte(#[trigger] bytes@[k]),
        decreases 64 - i,
    ))]
    while i < 64 {
        let b = bytes[i];
        let is_digit = b >= 0x30u8 && b <= 0x39u8;
        let is_lower = b >= 0x61u8 && b <= 0x66u8;
        if !is_digit && !is_lower {
            return Err(SsaMerkleRolesCoreError::InvalidBlake3Hex);
        }
        i = i + 1;
    }
    Ok(())
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            n < 16u8,
        ensures
            spec_is_lower_hex_byte(res),
    )
)]
const fn nibble_to_lower_hex(n: u8) -> u8 {
    if n < 10u8 {
        0x30u8 + n
    } else {
        0x61u8 + (n - 10u8)
    }
}

/// Encode a single byte into two lowercase ASCII hexadecimal bytes `(hi, lo)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_is_lower_hex_byte(res.0),
            spec_is_lower_hex_byte(res.1),
    )
)]
pub const fn encode_hex_byte(b: u8) -> (u8, u8) {
    (nibble_to_lower_hex(b / 16u8), nibble_to_lower_hex(b % 16u8))
}

/// Decode two ASCII hexadecimal bytes `(hi, lo)` into a single `u8`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => true,
                Err(SsaMerkleRolesCoreError::InvalidHexEncoding) => true,
                Err(_) => false,
            }
    )
)]
pub fn decode_hex_pair(hi: u8, lo: u8) -> Result<u8, SsaMerkleRolesCoreError> {
    let h = match decode_hex_nibble(hi) {
        Ok(v) => v,
        Err(_) => return Err(SsaMerkleRolesCoreError::InvalidHexEncoding),
    };
    let l = match decode_hex_nibble(lo) {
        Ok(v) => v,
        Err(_) => return Err(SsaMerkleRolesCoreError::InvalidHexEncoding),
    };
    Ok((h << 4u8) | l)
}

/// Validate a `@pre` argument index (`0..4`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(idx) => idx < SSA_MAX_ARITY && (idx as u64) == val,
                Err(SsaMerkleRolesCoreError::InvalidPreArgIndex) => val >= SSA_MAX_ARITY as u64,
                Err(_) => false,
            }
    )
)]
pub const fn validate_pre_arg_index(val: u64) -> Result<usize, SsaMerkleRolesCoreError> {
    if val >= SSA_MAX_ARITY as u64 {
        return Err(SsaMerkleRolesCoreError::InvalidPreArgIndex);
    }
    Ok(val as usize)
}

/// Validate a `@pre` extent length (`< 2^62`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> len < SSA_MAX_EXTENT_EXCLUSIVE,
    )
)]
pub const fn validate_extent_len_lt62(len: u64) -> Result<(), SsaMerkleRolesCoreError> {
    if len >= SSA_MAX_EXTENT_EXCLUSIVE {
        return Err(SsaMerkleRolesCoreError::ExtentLengthOutOfRange);
    }
    Ok(())
}

/// Validate a `@pre writable_table` extent, proving `ptr_arg < 4`, `cap_arg < 4`,
/// `elem_stride == 2^shift` with `shift < 30`, and `(max_cap + 1) * elem_stride < 2^62`
/// without overflow, returning `shift`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(shift) => {
                    ptr_arg < SSA_MAX_ARITY
                        && cap_arg < SSA_MAX_ARITY
                        && shift < SSA_MAX_STRIDE_SHIFT
                        && elem_stride == (1u64 << (shift as u64))
                        && max_cap < SSA_MAX_EXTENT_EXCLUSIVE
                        && (max_cap + 1u64) < (1u64 << ((62usize - shift) as u64))
                },
                Err(SsaMerkleRolesCoreError::InvalidWritableTableExtent) => true,
                Err(_) => false,
            }
    )
)]
pub fn validate_writable_table_extent(
    ptr_arg: usize,
    cap_arg: usize,
    elem_stride: u64,
    max_cap: u64,
) -> Result<usize, SsaMerkleRolesCoreError> {
    if ptr_arg >= SSA_MAX_ARITY || cap_arg >= SSA_MAX_ARITY || max_cap >= SSA_MAX_EXTENT_EXCLUSIVE {
        return Err(SsaMerkleRolesCoreError::InvalidWritableTableExtent);
    }
    let mut shift: usize = 0;
    let mut found: bool = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= shift <= SSA_MAX_STRIDE_SHIFT,
            found ==> (shift < SSA_MAX_STRIDE_SHIFT && elem_stride == (1u64 << (shift as u64))),
        decreases SSA_MAX_STRIDE_SHIFT - shift,
    ))]
    while shift < SSA_MAX_STRIDE_SHIFT {
        if elem_stride == (1u64 << (shift as u64)) {
            found = true;
            break;
        }
        shift = shift + 1;
    }
    if !found {
        return Err(SsaMerkleRolesCoreError::InvalidWritableTableExtent);
    }
    let max_entries_excl: u64 = 1u64 << ((62usize - shift) as u64);
    if max_cap + 1u64 >= max_entries_excl {
        return Err(SsaMerkleRolesCoreError::InvalidWritableTableExtent);
    }
    Ok(shift)
}

/// Validate a `@pre arg_bounds` entry (`arg_idx < 4` and `lo <= hi`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (arg_idx < SSA_MAX_ARITY && lo <= hi),
    )
)]
pub const fn validate_arg_bounds(
    arg_idx: usize,
    lo: u64,
    hi: u64,
) -> Result<(), SsaMerkleRolesCoreError> {
    if arg_idx >= SSA_MAX_ARITY || lo > hi {
        return Err(SsaMerkleRolesCoreError::InvalidArgBounds);
    }
    Ok(())
}

/// Validate `call_sw` arity equality and writable-extent non-escape (`E_SW_WRITABLE_EXTENT_ESCAPE`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_call_sw_write_compat(
                expected_arity,
                got_arity,
                callee_mutates,
                caller_has_world,
                caller_mutates,
            ),
    )
)]
pub const fn validate_call_sw_write_compat(
    expected_arity: usize,
    got_arity: usize,
    callee_mutates: bool,
    caller_has_world: bool,
    caller_mutates: bool,
) -> Result<(), SsaMerkleRolesCoreError> {
    if got_arity == 0 || got_arity > SSA_MAX_ARITY || expected_arity != got_arity {
        return Err(SsaMerkleRolesCoreError::SwCalleeArityMismatch);
    }
    if callee_mutates && !(caller_has_world && caller_mutates) {
        return Err(SsaMerkleRolesCoreError::SwWritableExtentEscape);
    }
    Ok(())
}

/// Validate that a role label contains at least one non-ASCII-whitespace byte.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_has_non_ws_byte(bytes@),
    )
)]
pub fn validate_nonempty_role_label(bytes: &[u8]) -> Result<(), SsaMerkleRolesCoreError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            forall|k: int| 0 <= k < i as int ==> spec_is_ascii_ws(#[trigger] bytes@[k]),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        if !is_ascii_ws(bytes[i]) {
            return Ok(());
        }
        i = i + 1;
    }
    Err(SsaMerkleRolesCoreError::EmptyRoleLabel)
}

/// Validate a non-zero role buffer / protected region length (`0 < byte_len < 2^62`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (byte_len != 0u64 && byte_len < SSA_MAX_EXTENT_EXCLUSIVE),
    )
)]
pub const fn validate_role_buffer_len(byte_len: u64) -> Result<(), SsaMerkleRolesCoreError> {
    if byte_len == 0u64 || byte_len >= SSA_MAX_EXTENT_EXCLUSIVE {
        return Err(SsaMerkleRolesCoreError::ExtentLengthOutOfRange);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_pairs_back(pairs@, arg_idx, req_len),
))]
fn pairs_back_extent(pairs: &[(usize, u64)], arg_idx: usize, req_len: u64) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= pairs@.len(),
            forall|k: int| 0 <= k < i as int ==> !((#[trigger] pairs@[k]).0 == arg_idx && pairs@[k].1 >= req_len),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let p = pairs[i];
        if p.0 == arg_idx && p.1 >= req_len {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Verify that `entry_pre` constant extents back `(arg_idx, req_len, need_write)`:
/// writable extents back both reads and writes; read-only extents NEVER back writes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_entry_pre_backs_role(readable@, writable@, arg_idx, req_len, need_write),
    )
)]
pub fn validate_role_entry_pre_backing(
    readable: &[(usize, u64)],
    writable: &[(usize, u64)],
    arg_idx: usize,
    req_len: u64,
    need_write: bool,
) -> Result<(), SsaMerkleRolesCoreError> {
    if pairs_back_extent(writable, arg_idx, req_len) {
        return Ok(());
    }
    if !need_write && pairs_back_extent(readable, arg_idx, req_len) {
        return Ok(());
    }
    Err(SsaMerkleRolesCoreError::RoleBufferPermissionMismatch)
}

/// Verify a 64-bit mailbox word access `(arg_idx, byte_offset..byte_offset+8)` against
/// `params`, enforcing Readable/Writable buffer kind and zero overflow.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                arg_idx < params@.len()
                    && (params@[arg_idx as int].kind_tag == PARAM_KIND_WRITABLE_BUF
                        || (!need_write && params@[arg_idx as int].kind_tag == PARAM_KIND_READABLE_BUF))
                    && byte_offset <= u64::MAX - 8u64
                    && byte_offset + 8u64 <= params@[arg_idx as int].byte_len
            ),
    )
)]
pub fn validate_role_mailbox_word(
    params: &[CoreParamRoleSpec],
    arg_idx: usize,
    byte_offset: u64,
    need_write: bool,
) -> Result<(), SsaMerkleRolesCoreError> {
    if arg_idx >= params.len() {
        return Err(SsaMerkleRolesCoreError::RoleMailboxAccessOutOfBounds);
    }
    let p = params[arg_idx];
    let perm_ok = if need_write {
        p.kind_tag == PARAM_KIND_WRITABLE_BUF
    } else {
        p.kind_tag == PARAM_KIND_READABLE_BUF || p.kind_tag == PARAM_KIND_WRITABLE_BUF
    };
    if !perm_ok {
        return Err(SsaMerkleRolesCoreError::RoleMailboxAccessOutOfBounds);
    }
    if byte_offset > u64::MAX - 8u64 || byte_offset + 8u64 > p.byte_len {
        return Err(SsaMerkleRolesCoreError::RoleMailboxAccessOutOfBounds);
    }
    Ok(())
}

/// Verify one [`MailboxWordInvariant`] (`arg_idx < arity`, `min_val <= max_val`, readable 8-byte word).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                inv.arg_idx < params@.len()
                    && inv.min_val <= inv.max_val
                    && inv.byte_offset <= u64::MAX - 8u64
            ),
    )
)]
pub fn validate_role_mailbox_invariant(
    params: &[CoreParamRoleSpec],
    inv: &MailboxWordInvariant,
) -> Result<(), SsaMerkleRolesCoreError> {
    let MailboxWordInvariant {
        arg_idx,
        byte_offset,
        min_val,
        max_val,
    } = *inv;
    if min_val > max_val {
        return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
    }
    validate_role_mailbox_word(params, arg_idx, byte_offset, false)
}

/// Verify buffers-first ordering over role parameter descriptors (`<= 4` params), delegating
/// directly to [`verify_ssa_buffers_first_abi`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(buf_count) => params@.len() <= SSA_MAX_ARITY && buf_count <= params@.len(),
                Err(SsaMerkleRolesCoreError::InvalidArity) => params@.len() > SSA_MAX_ARITY,
                Err(SsaMerkleRolesCoreError::InterleavedRoleParams) => params@.len() <= SSA_MAX_ARITY,
                Err(_) => false,
            }
    )
)]
pub fn verify_role_params_no_interleaved_buffers(
    params: &[CoreParamRoleSpec],
) -> Result<usize, SsaMerkleRolesCoreError> {
    if params.len() > SSA_MAX_ARITY {
        return Err(SsaMerkleRolesCoreError::InvalidArity);
    }
    let mut flags = [false; SSA_MAX_ARITY];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            params@.len() <= SSA_MAX_ARITY,
            0 <= i <= params@.len(),
            forall|k: int| i as int <= k < SSA_MAX_ARITY as int ==> !#[trigger] flags@[k],
        decreases params@.len() - i,
    ))]
    while i < params.len() {
        flags[i] = param_kind_is_buffer(params[i].kind_tag);
        i = i + 1;
    }
    match verify_ssa_buffers_first_abi(&flags) {
        Ok(buf_count) => {
            if buf_count > params.len() {
                return Err(SsaMerkleRolesCoreError::InterleavedRoleParams);
            }
            Ok(buf_count)
        }
        Err(_) => Err(SsaMerkleRolesCoreError::InterleavedRoleParams),
    }
}

/// Verify a `PermitProductionSpec` against the parameter role table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                prod_tag <= PERMIT_PROD_RETURN_AND_MAILBOX
                    && (prod_tag == PERMIT_PROD_NONE
                        || (SUCCESS_PRED_MIN <= pred_tag && pred_tag <= SUCCESS_PRED_MAX))
            ),
    )
)]
pub fn validate_role_permit_production(
    params: &[CoreParamRoleSpec],
    prod_tag: u8,
    pred_tag: u8,
    io_arg: usize,
    io_off: u64,
    has_op_const: bool,
    op_arg: usize,
    mailbox_invs: &[MailboxWordInvariant],
    bound_args: &[usize],
) -> Result<(), SsaMerkleRolesCoreError> {
    if prod_tag == PERMIT_PROD_NONE {
        return Ok(());
    }
    if prod_tag != PERMIT_PROD_RETURN_VALUE && prod_tag != PERMIT_PROD_RETURN_AND_MAILBOX {
        return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
    }
    if pred_tag < SUCCESS_PRED_MIN || pred_tag > SUCCESS_PRED_MAX {
        return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
    }
    if prod_tag == PERMIT_PROD_RETURN_AND_MAILBOX {
        validate_role_mailbox_word(params, io_arg, io_off, true)?;
    }
    if has_op_const {
        if op_arg >= params.len() || params[op_arg].kind_tag != PARAM_KIND_SCALAR {
            return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
        }
    }
    let mut m: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= m <= mailbox_invs@.len(),
        decreases mailbox_invs@.len() - m,
    ))]
    while m < mailbox_invs.len() {
        validate_role_mailbox_invariant(params, &mailbox_invs[m])?;
        m = m + 1;
    }
    let mut b: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= b <= bound_args@.len(),
        decreases bound_args@.len() - b,
    ))]
    while b < bound_args.len() {
        if bound_args[b] >= params.len() {
            return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
        }
        b = b + 1;
    }
    Ok(())
}

/// Verify a `PermitConsumptionSpec` against the parameter role table.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                permit_arg < params@.len()
                    && params@[permit_arg as int].kind_tag == PARAM_KIND_AFFINE_PERMIT
                    && kind_matches
                    && (forall|k: int| 0 <= k < bound_args@.len() ==>
                        #[trigger] bound_args@[k] < params@.len() && bound_args@[k] != permit_arg)
            ),
    )
)]
pub fn validate_role_permit_consumption(
    params: &[CoreParamRoleSpec],
    permit_arg: usize,
    kind_matches: bool,
    bound_args: &[usize],
) -> Result<(), SsaMerkleRolesCoreError> {
    if permit_arg >= params.len()
        || params[permit_arg].kind_tag != PARAM_KIND_AFFINE_PERMIT
        || !kind_matches
    {
        return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bound_args@.len(),
            forall|k: int| 0 <= k < i as int ==>
                #[trigger] bound_args@[k] < params@.len() && bound_args@[k] != permit_arg,
        decreases bound_args@.len() - i,
    ))]
    while i < bound_args.len() {
        let j = bound_args[i];
        if j >= params.len() || j == permit_arg {
            return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
        }
        i = i + 1;
    }
    Ok(())
}

/// Validate a `PortableSwContract` role table against its target program and `entry_pre`
/// extents, minting [`VerifiedSwImportRoleWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => {
                    role_version_tag == SW_ROLE_VERSION_V2
                        && spec_has_non_ws_byte(contract_name@)
                        && 1usize <= arity && arity <= SSA_MAX_ARITY
                        && arity == prog_arity
                        && params@.len() == arity
                        && entry_pre_matches
                        && (spec_role_witness_arity(w) as usize) == arity
                        && spec_role_witness_version_tag(w) == SW_ROLE_VERSION_V2
                        && spec_role_witness_permit_prod_tag(w) == permit_prod_tag
                        && (spec_role_witness_readable_count(w) as usize)
                            + (spec_role_witness_writable_count(w) as usize) <= arity
                },
                Err(_) => true,
            }
    )
)]
pub fn verify_sw_import_role_contract(
    role_version_tag: u8,
    contract_name: &[u8],
    arity: usize,
    prog_arity: usize,
    entry_pre_matches: bool,
    params: &[CoreParamRoleSpec],
    readable_const: &[(usize, u64)],
    writable_const: &[(usize, u64)],
    permit_prod_tag: u8,
    has_permit_consume: bool,
) -> Result<VerifiedSwImportRoleWitness, SsaMerkleRolesCoreError> {
    if role_version_tag != SW_ROLE_VERSION_V2 {
        return Err(SsaMerkleRolesCoreError::InvalidRoleVersionTag);
    }
    validate_nonempty_role_label(contract_name)?;
    if arity == 0 || arity > SSA_MAX_ARITY || arity != prog_arity || params.len() != arity {
        return Err(SsaMerkleRolesCoreError::InvalidArity);
    }
    if !entry_pre_matches {
        return Err(SsaMerkleRolesCoreError::RoleBufferPermissionMismatch);
    }
    if permit_prod_tag > PERMIT_PROD_RETURN_AND_MAILBOX {
        return Err(SsaMerkleRolesCoreError::InvalidPermitSpec);
    }
    let _buf_count = verify_role_params_no_interleaved_buffers(params)?;
    let mut readable_count: u8 = 0;
    let mut writable_count: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            params@.len() == arity,
            1 <= arity <= SSA_MAX_ARITY,
            0 <= i <= arity,
            (readable_count as usize) + (writable_count as usize) <= i,
        decreases arity - i,
    ))]
    while i < arity {
        let p = params[i];
        if !is_valid_param_kind_tag(p.kind_tag) {
            return Err(SsaMerkleRolesCoreError::InvalidRoleParamKind);
        }
        if p.kind_tag == PARAM_KIND_READABLE_BUF {
            validate_role_buffer_len(p.byte_len)?;
            validate_role_entry_pre_backing(readable_const, writable_const, i, p.byte_len, false)?;
            readable_count = readable_count + 1u8;
        } else if p.kind_tag == PARAM_KIND_WRITABLE_BUF {
            validate_role_buffer_len(p.byte_len)?;
            validate_role_entry_pre_backing(readable_const, writable_const, i, p.byte_len, true)?;
            writable_count = writable_count + 1u8;
        } else if p.kind_tag == PARAM_KIND_PROTECTED_REGION {
            validate_role_buffer_len(p.byte_len)?;
            validate_role_entry_pre_backing(
                readable_const,
                writable_const,
                i,
                p.byte_len,
                p.writable,
            )?;
            if p.writable {
                writable_count = writable_count + 1u8;
            } else {
                readable_count = readable_count + 1u8;
            }
        }
        i = i + 1;
    }
    Ok(VerifiedSwImportRoleWitness {
        arity: arity as u8,
        readable_buf_count: readable_count,
        writable_buf_count: writable_count,
        permit_prod_tag,
        has_permit_consume: if has_permit_consume { 1u8 } else { 0u8 },
        role_version_tag,
    })
}

/// Derive the canonical 32-byte `SwImportId` (`BLAKE3("noble-sw-import/v2", prog||0||contract||0||effects||0)`)
/// in zero-allocation `#![no_std]` Verus-verified Rust.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn derive_sw_import_id_digest(
    prog_b3: &[u8; 32],
    contract_b3: &[u8; 32],
    effects_b3: &[u8; 32],
) -> [u8; 32] {
    let mut payload = [0u8; 99];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    ))]
    while i < 32 {
        payload[i] = prog_b3[i];
        payload[33 + i] = contract_b3[i];
        payload[66 + i] = effects_b3[i];
        i = i + 1;
    }
    payload[32] = 0u8;
    payload[65] = 0u8;
    payload[98] = 0u8;
    blake3_domain_hash_nostd(&SW_IMPORT_ID_DOMAIN_BYTES, &payload)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn builtin_leaf_canonical_name(leaf_idx: u8) -> &'static str {
    match leaf_idx {
        0 => "fnv1a_hash_u8",
        1 => "bytes_eq_avx512",
        2 => "rfc1071_cksum_u8",
        3 => "resp_index_lf_avx512",
        4 => "k1_base_scalar",
        5 => "k1_fast_bitmask",
        _ => "k1_avx2_lut",
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_builtin_arity_for_leaf(leaf_idx),
        2u8 <= res && res <= 4u8,
))]
const fn builtin_leaf_arity(leaf_idx: u8) -> u8 {
    match leaf_idx {
        0 => 2,
        3 => 4,
        _ => 3,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn builtin_leaf_stack_bytes(leaf_idx: u8) -> usize {
    match leaf_idx {
        4 => 8,
        _ => 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn builtin_leaf_digest(leaf_idx: u8, slot: u8) -> [u8; 32] {
    match (leaf_idx, slot) {
        (0, 0) => BUILTIN_FNV1A_HASH_U8_SSA,
        (0, 1) => BUILTIN_FNV1A_HASH_U8_RAW,
        (0, _) => BUILTIN_FNV1A_HASH_U8_ALT,
        (1, 0) => BUILTIN_BYTES_EQ_AVX512_SSA,
        (1, 1) => BUILTIN_BYTES_EQ_AVX512_RAW,
        (1, _) => BUILTIN_BYTES_EQ_AVX512_ALT,
        (2, 0) => BUILTIN_RFC1071_CKSUM_U8_SSA,
        (2, 1) => BUILTIN_RFC1071_CKSUM_U8_RAW,
        (2, _) => BUILTIN_RFC1071_CKSUM_U8_ALT,
        (3, 0) => BUILTIN_RESP_INDEX_LF_AVX512_SSA,
        (3, 1) => BUILTIN_RESP_INDEX_LF_AVX512_RAW,
        (3, _) => BUILTIN_RESP_INDEX_LF_AVX512_ALT,
        (4, 0) => BUILTIN_K1_BASE_SCALAR_SSA,
        (4, 1) => BUILTIN_K1_BASE_SCALAR_RAW,
        (4, _) => BUILTIN_K1_BASE_SCALAR_ALT,
        (5, 0) => BUILTIN_K1_FAST_BITMASK_SSA,
        (5, 1) => BUILTIN_K1_FAST_BITMASK_RAW,
        (5, _) => BUILTIN_K1_FAST_BITMASK_ALT,
        (_, 0) => BUILTIN_K1_AVX2_LUT_SSA,
        (_, 1) => BUILTIN_K1_AVX2_LUT_RAW,
        _ => BUILTIN_K1_AVX2_LUT_ALT,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        len <= 64,
        len <= nibs@.len(),
))]
fn nibbles_match_digest_prefix(nibs: &[u8; 64], len: usize, digest: &[u8; 32]) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len <= 64,
            0 <= k <= len,
        decreases len - k,
    ))]
    while k < len {
        let byte = digest[k / 2];
        let expected = if (k % 2) == 0 {
            (byte >> 4u8) & 0x0fu8
        } else {
            byte & 0x0fu8
        };
        if nibs[k] != expected {
            return false;
        }
        k = k + 1;
    }
    true
}

/// Resolve and verify a built-in proved kernel call selector (`8..=64` ASCII hex chars)
/// against the 7-kernel registry, rejecting invalid/unknown/ambiguous selectors and
/// arity mismatches, and minting [`VerifiedSsaBuiltinCallWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) => {
                    1u8 <= spec_builtin_witness_kind_tag(w)
                        && spec_builtin_witness_kind_tag(w) <= BUILTIN_LEAF_COUNT as u8
                        && (spec_builtin_witness_leaf_idx(w) as usize) < BUILTIN_LEAF_COUNT
                        && spec_builtin_witness_kind_tag(w) == spec_builtin_witness_leaf_idx(w) + 1u8
                        && spec_builtin_witness_callee_idx(w) == callee_idx
                        && (spec_builtin_witness_arity(w) as usize) == expected_arity
                        && 2u8 <= spec_builtin_witness_arity(w)
                        && spec_builtin_witness_arity(w) <= 4u8
                },
                Err(SsaMerkleRolesCoreError::UnknownBuiltinHash)
                | Err(SsaMerkleRolesCoreError::AmbiguousBuiltinHash)
                | Err(SsaMerkleRolesCoreError::BuiltinArityMismatch) => true,
                Err(_) => false,
            }
    )
)]
pub fn verify_ssa_builtin_call(
    selector: &[u8],
    expected_arity: usize,
    callee_idx: usize,
) -> Result<VerifiedSsaBuiltinCallWitness, SsaMerkleRolesCoreError> {
    let (lo, hi) = trim_ascii_bounds(selector, 0, selector.len());
    let len = hi - lo;
    if len < BUILTIN_SELECTOR_MIN_LEN || len > BUILTIN_SELECTOR_MAX_LEN {
        return Err(SsaMerkleRolesCoreError::UnknownBuiltinHash);
    }
    let mut nibs = [0u8; 64];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= selector@.len(),
            len == hi - lo,
            BUILTIN_SELECTOR_MIN_LEN <= len <= BUILTIN_SELECTOR_MAX_LEN,
            0 <= k <= len,
        decreases len - k,
    ))]
    while k < len {
        let nib = match decode_hex_nibble(selector[lo + k]) {
            Ok(v) => v,
            Err(_) => return Err(SsaMerkleRolesCoreError::UnknownBuiltinHash),
        };
        nibs[k] = nib;
        k = k + 1;
    }
    let mut matched_leaf: u8 = 0;
    let mut match_count: usize = 0;
    let mut idx: u8 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            BUILTIN_SELECTOR_MIN_LEN <= len <= BUILTIN_SELECTOR_MAX_LEN,
            0 <= idx <= BUILTIN_LEAF_COUNT as u8,
            match_count <= idx as usize,
            match_count > 0 ==> (matched_leaf as usize) < BUILTIN_LEAF_COUNT,
        decreases (BUILTIN_LEAF_COUNT as u8) - idx,
    ))]
    while idx < BUILTIN_LEAF_COUNT as u8 {
        let d0 = builtin_leaf_digest(idx, 0);
        let d1 = builtin_leaf_digest(idx, 1);
        let d2 = builtin_leaf_digest(idx, 2);
        let hit = nibbles_match_digest_prefix(&nibs, len, &d0)
            || nibbles_match_digest_prefix(&nibs, len, &d1)
            || nibbles_match_digest_prefix(&nibs, len, &d2);
        if hit {
            matched_leaf = idx;
            match_count = match_count + 1;
        }
        idx = idx + 1;
    }
    if match_count == 0 {
        return Err(SsaMerkleRolesCoreError::UnknownBuiltinHash);
    }
    if match_count > 1 {
        return Err(SsaMerkleRolesCoreError::AmbiguousBuiltinHash);
    }
    let arity = builtin_leaf_arity(matched_leaf);
    if (arity as usize) != expected_arity {
        return Err(SsaMerkleRolesCoreError::BuiltinArityMismatch);
    }
    Ok(VerifiedSsaBuiltinCallWitness {
        kind_tag: matched_leaf + 1u8,
        leaf_idx: matched_leaf,
        callee_idx,
        arity,
        static_stack_bytes: builtin_leaf_stack_bytes(matched_leaf),
    })
}

/// Range-bounded scalar binary operator token decoder.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Ok((_op, _swap)) => true,
            Err(SsaMerkleRolesCoreError::InvalidBinOpToken) => true,
            Err(_) => false,
        }
))]
fn parse_scalar_binop_range(
    bytes: &[u8],
    lo: usize,
    hi: usize,
) -> Result<(ScalarBinOp, bool), SsaMerkleRolesCoreError> {
    let len = hi - lo;
    if len == 2 {
        let a = bytes[lo];
        let b = bytes[lo + 1];
        if a == 0x6fu8 && b == 0x72u8 {
            return Ok((ScalarBinOp::Bor, false));
        }
        if a == 0x65u8 && b == 0x71u8 {
            return Ok((ScalarBinOp::Eq, false));
        }
        if a == 0x6eu8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Ne, false));
        }
        if a == 0x6cu8 && b == 0x74u8 {
            return Ok((ScalarBinOp::Slt, false));
        }
        if a == 0x6cu8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Sle, false));
        }
        if a == 0x67u8 && b == 0x74u8 {
            return Ok((ScalarBinOp::Slt, true));
        }
        if a == 0x67u8 && b == 0x65u8 {
            return Ok((ScalarBinOp::Sle, true));
        }
        return Err(SsaMerkleRolesCoreError::InvalidBinOpToken);
    }
    if len == 3 {
        let a = bytes[lo];
        let b = bytes[lo + 1];
        let c = bytes[lo + 2];
        if a == 0x61u8 && b == 0x64u8 && c == 0x64u8 {
            return Ok((ScalarBinOp::Add, false));
        }
        if a == 0x73u8 && b == 0x75u8 && c == 0x62u8 {
            return Ok((ScalarBinOp::Sub, false));
        }
        if a == 0x6du8 && b == 0x75u8 && c == 0x6cu8 {
            return Ok((ScalarBinOp::Mul, false));
        }
        if a == 0x61u8 && b == 0x6eu8 && c == 0x64u8 {
            return Ok((ScalarBinOp::Band, false));
        }
        if a == 0x78u8 && b == 0x6fu8 && c == 0x72u8 {
            return Ok((ScalarBinOp::Bxor, false));
        }
        if a == 0x73u8 && b == 0x68u8 && c == 0x6cu8 {
            return Ok((ScalarBinOp::Shl, false));
        }
        if a == 0x73u8 && b == 0x68u8 && c == 0x72u8 {
            return Ok((ScalarBinOp::Shr, false));
        }
        if a == 0x75u8 && b == 0x6cu8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Ult, false));
        }
        if a == 0x75u8 && b == 0x6cu8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Ule, false));
        }
        if a == 0x73u8 && b == 0x6cu8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Slt, false));
        }
        if a == 0x73u8 && b == 0x6cu8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Sle, false));
        }
        if a == 0x75u8 && b == 0x67u8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Ult, true));
        }
        if a == 0x75u8 && b == 0x67u8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Ule, true));
        }
        if a == 0x73u8 && b == 0x67u8 && c == 0x74u8 {
            return Ok((ScalarBinOp::Slt, true));
        }
        if a == 0x73u8 && b == 0x67u8 && c == 0x65u8 {
            return Ok((ScalarBinOp::Sle, true));
        }
    }
    Err(SsaMerkleRolesCoreError::InvalidBinOpToken)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Ok((count, los, his)) => {
                count <= 4
                    && (forall|k: int| 0 <= k < count as int ==>
                        lo <= #[trigger] los@[k] && los@[k] <= his@[k] && his@[k] <= hi)
            },
            Err(_) => true,
        }
))]
fn split_comma_spans_max4(
    bytes: &[u8],
    lo: usize,
    hi: usize,
) -> Result<(usize, [usize; 4], [usize; 4]), SsaMerkleRolesCoreError> {
    let mut los = [0usize; 4];
    let mut his = [0usize; 4];
    if lo == hi {
        return Ok((0, los, his));
    }
    let mut count: usize = 0;
    let mut seg_lo: usize = lo;
    let mut i: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= seg_lo <= i <= hi && hi <= bytes@.len(),
            count <= 4,
            forall|k: int| 0 <= k < count as int ==>
                lo <= #[trigger] los@[k] && los@[k] <= his@[k] && his@[k] <= hi,
        decreases hi - i,
    ))]
    while i < hi {
        if bytes[i] == 0x2cu8 {
            if count >= 4 {
                return Err(SsaMerkleRolesCoreError::InvalidArity);
            }
            let (tlo, thi) = trim_ascii_bounds(bytes, seg_lo, i);
            los[count] = tlo;
            his[count] = thi;
            count = count + 1;
            seg_lo = i + 1;
        }
        i = i + 1;
    }
    if count >= 4 {
        return Err(SsaMerkleRolesCoreError::InvalidArity);
    }
    let (tlo, thi) = trim_ascii_bounds(bytes, seg_lo, hi);
    los[count] = tlo;
    his[count] = thi;
    count = count + 1;
    Ok((count, los, his))
}

/// Parse `<op> <lhs>, <rhs>` into canonical [`BinOpStmtSpans`] (applying operand swap for `gt`/`ge`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(s) => {
                s.lhs_lo <= s.lhs_hi && s.lhs_hi <= rest@.len()
                    && s.rhs_lo <= s.rhs_hi && s.rhs_hi <= rest@.len()
            },
            Err(_) => true,
        }
))]
pub fn parse_binop_stmt_spans(rest: &[u8]) -> Result<BinOpStmtSpans, SsaMerkleRolesCoreError> {
    let ws = match find_ws_in_range(rest, 0, rest.len()) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidBinOpToken),
    };
    let (op_lo, op_hi) = trim_ascii_bounds(rest, 0, ws);
    let (op, swap) = parse_scalar_binop_range(rest, op_lo, op_hi)?;
    let (cnt, los, his) = split_comma_spans_max4(rest, ws + 1, rest.len())?;
    if cnt != 2 {
        return Err(SsaMerkleRolesCoreError::InvalidBinOpToken);
    }
    if swap {
        Ok(BinOpStmtSpans {
            op,
            lhs_lo: los[1],
            lhs_hi: his[1],
            rhs_lo: los[0],
            rhs_hi: his[0],
        })
    } else {
        Ok(BinOpStmtSpans {
            op,
            lhs_lo: los[0],
            lhs_hi: his[0],
            rhs_lo: los[1],
            rhs_hi: his[1],
        })
    }
}

/// Parse `buf.load/store[_be].[volatile.]<width> <op0>, <op1>[, <op2>]` with split operand spans.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(m) => {
                1u8 <= m.width_tag && m.width_tag <= 4u8
                    && m.op0_lo <= m.op0_hi && m.op0_hi <= line@.len()
                    && m.op1_lo <= m.op1_hi && m.op1_hi <= line@.len()
                    && m.op2_lo <= m.op2_hi && m.op2_hi <= line@.len()
            },
            Err(_) => true,
        }
))]
pub fn parse_mem_access_full(
    line: &[u8],
    is_store: bool,
) -> Result<MemAccessFull, SsaMerkleRolesCoreError> {
    let h = parse_mem_access_header(line, is_store)?;
    let (cnt, los, his) = split_comma_spans_max4(line, h.ops_lo, h.ops_hi)?;
    let expected: usize = if is_store { 3 } else { 2 };
    if cnt != expected {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (op2_lo, op2_hi) = if is_store { (los[2], his[2]) } else { (0, 0) };
    Ok(MemAccessFull {
        byte_order: h.byte_order,
        region: h.region,
        width_tag: h.width_tag,
        op0_lo: los[0],
        op0_hi: his[0],
        op1_lo: los[1],
        op1_hi: his[1],
        op2_lo,
        op2_hi,
    })
}

/// Parse a `.nssa` `if <cond> {` header remainder into trimmed condition span `(lo, hi)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((lo, hi)) => lo <= hi && hi <= rest@.len(),
            Err(_) => true,
        }
))]
pub fn parse_if_cond_span(rest: &[u8]) -> Result<(usize, usize), SsaMerkleRolesCoreError> {
    if rest.len() == 0 || rest[rest.len() - 1] != 0x7bu8 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    Ok(trim_ascii_bounds(rest, 0, rest.len() - 1))
}

/// Parse a `.nssa` `call` / `call_sw` expression into selector and `0..=4` argument spans.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(c) => {
                c.sel_lo <= c.sel_hi && c.sel_hi <= expr@.len()
                    && c.arg_count <= 4
                    && (!is_sw || c.arg_count >= 1)
                    && (forall|k: int| 0 <= k < c.arg_count as int ==>
                        #[trigger] c.arg_los@[k] <= c.arg_his@[k] && c.arg_his@[k] <= expr@.len())
            },
            Err(_) => true,
        }
))]
pub fn parse_call_stmt_full(
    expr: &[u8],
    is_sw: bool,
) -> Result<CallStmtFull, SsaMerkleRolesCoreError> {
    let cs = parse_call_selector_and_args_span(expr, is_sw)?;
    let (cnt, los, his) = match split_comma_spans_max4(expr, cs.args_lo, cs.args_hi) {
        Ok(v) => v,
        Err(_) => {
            return Err(if is_sw {
                SsaMerkleRolesCoreError::SwCalleeArityMismatch
            } else {
                SsaMerkleRolesCoreError::BuiltinArityMismatch
            });
        }
    };
    if is_sw && cnt == 0 {
        return Err(SsaMerkleRolesCoreError::SwCalleeArityMismatch);
    }
    Ok(CallStmtFull {
        sel_lo: cs.sel_lo,
        sel_hi: cs.sel_hi,
        arg_count: cnt,
        arg_los: los,
        arg_his: his,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= raw@.len(),
    ensures
        match res {
            Ok(s) => lo <= s.name_lo && s.name_lo <= s.name_hi && s.name_hi <= hi,
            Err(_) => true,
        }
))]
fn parse_fn_param_range(
    raw: &[u8],
    lo: usize,
    hi: usize,
) -> Result<FnParamSpan, SsaMerkleRolesCoreError> {
    let (tlo, thi) = trim_ascii_bounds(raw, lo, hi);
    if range_starts_with(raw, tlo, thi, &[0x62u8, 0x75u8, 0x66u8, 0x2eu8, 0x75u8, 0x38u8, 0x20u8]) {
        let (nlo, nhi) = trim_ascii_bounds(raw, tlo + 7, thi);
        return Ok(FnParamSpan {
            is_buf: true,
            name_lo: nlo,
            name_hi: nhi,
        });
    }
    if range_starts_with(raw, tlo, thi, &[0x62u8, 0x75u8, 0x66u8, 0x20u8]) {
        let (nlo, nhi) = trim_ascii_bounds(raw, tlo + 4, thi);
        return Ok(FnParamSpan {
            is_buf: true,
            name_lo: nlo,
            name_hi: nhi,
        });
    }
    let colon = match find_byte_in_range(raw, tlo, thi, 0x3au8) {
        Some(p) => p,
        None => return Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    };
    let (ty_lo, ty_hi) = trim_ascii_bounds(raw, colon + 1, thi);
    if ty_hi - ty_lo != 3 || !range_starts_with(raw, ty_lo, ty_hi, &[0x69u8, 0x36u8, 0x34u8]) {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let (nlo, nhi) = trim_ascii_bounds(raw, tlo, colon);
    Ok(FnParamSpan {
        is_buf: false,
        name_lo: nlo,
        name_hi: nhi,
    })
}

/// Parse a complete `.nssa` `fn <name>(<params>) -> i64 { <trail>` header, splitting
/// `1..=4` parameters and enforcing buffers-first ABI via [`verify_ssa_buffers_first_abi`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(h) => {
                h.name_lo <= h.name_hi && h.name_hi <= line@.len()
                    && h.trail_lo <= h.trail_hi && h.trail_hi <= line@.len()
                    && 1 <= h.arity && h.arity <= 4
                    && (forall|k: int| 0 <= k < h.arity as int ==>
                        #[trigger] h.param_name_los@[k] <= h.param_name_his@[k]
                            && h.param_name_his@[k] <= line@.len())
            },
            Err(_) => true,
        }
))]
pub fn parse_fn_header_full(line: &[u8]) -> Result<FnHeaderFull, SsaMerkleRolesCoreError> {
    let hs = parse_fn_header_spans(line)?;
    let (arity, plos, phis) = split_comma_spans_max4(line, hs.params_lo, hs.params_hi)?;
    if arity == 0 || arity > SSA_MAX_ARITY {
        return Err(SsaMerkleRolesCoreError::InvalidArity);
    }
    let mut is_buf = [false; 4];
    let mut name_los = [0usize; 4];
    let mut name_his = [0usize; 4];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= arity <= 4,
            0 <= i <= arity,
            forall|k: int| 0 <= k < arity as int ==>
                hs.params_lo <= #[trigger] plos@[k] && plos@[k] <= phis@[k] && phis@[k] <= hs.params_hi,
            hs.params_hi <= line@.len(),
            forall|k: int| 0 <= k < i as int ==>
                #[trigger] name_los@[k] <= name_his@[k] && name_his@[k] <= line@.len(),
            forall|k: int| i as int <= k < 4 ==> !#[trigger] is_buf@[k],
        decreases arity - i,
    ))]
    while i < arity {
        let ps = parse_fn_param_range(line, plos[i], phis[i])?;
        is_buf[i] = ps.is_buf;
        name_los[i] = ps.name_lo;
        name_his[i] = ps.name_hi;
        i = i + 1;
    }
    if verify_ssa_buffers_first_abi(&is_buf).is_err() {
        return Err(SsaMerkleRolesCoreError::InterleavedAbiParams);
    }
    Ok(FnHeaderFull {
        name_lo: hs.name_lo,
        name_hi: hs.name_hi,
        trail_lo: hs.trail_lo,
        trail_hi: hs.trail_hi,
        arity,
        param_name_los: name_los,
        param_name_his: name_his,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
))]
fn parse_u64_imm_range(bytes: &[u8], lo: usize, hi: usize) -> Result<u64, SsaMerkleRolesCoreError> {
    let mut buf = [0u8; 64];
    let len = hi - lo;
    if len == 0 || len > 64 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi && hi <= bytes@.len(),
            len == hi - lo && len <= 64,
            0 <= i <= len,
        decreases len - i,
    ))]
    while i < len {
        buf[i] = bytes[lo + i];
        i = i + 1;
    }
    // Pad remaining bytes with ASCII space so `parse_nssa_u64_imm` trims them away.
    let mut j = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len <= j <= 64,
        decreases 64 - j,
    ))]
    while j < 64 {
        buf[j] = 0x20u8;
        j = j + 1;
    }
    match parse_nssa_u64_imm(&buf) {
        Ok(v) => Ok(v),
        Err(_) => Err(SsaMerkleRolesCoreError::InvalidStmtTag),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
    ensures
        match res {
            Ok(idx) => idx < SSA_MAX_ARITY,
            Err(_) => true,
        }
))]
fn parse_pre_arg_idx_range(
    bytes: &[u8],
    lo: usize,
    hi: usize,
) -> Result<usize, SsaMerkleRolesCoreError> {
    let (tlo, thi) = trim_ascii_bounds(bytes, lo, hi);
    let mut i = tlo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            tlo <= i <= thi && thi <= bytes@.len(),
        decreases thi - i,
    ))]
    while i < thi && bytes[i] == 0x5fu8 {
        i = i + 1;
    }
    if i >= thi || bytes[i] == 0x2du8 || bytes[i] == 0x2bu8 {
        return Err(SsaMerkleRolesCoreError::InvalidPreArgIndex);
    }
    let v = parse_u64_imm_range(bytes, tlo, thi)?;
    validate_pre_arg_index(v)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        lo <= hi && hi <= bytes@.len(),
))]
fn range_eq(bytes: &[u8], lo: usize, hi: usize, pat: &[u8]) -> bool {
    (hi - lo) == pat.len() && range_starts_with(bytes, lo, hi, pat)
}

/// Parse and validate a complete `@pre <directive...>` body into [`ParsedPreDirective`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_pre_directive(rest: &[u8]) -> Result<ParsedPreDirective, SsaMerkleRolesCoreError> {
    let mut tlos = [0usize; 5];
    let mut this = [0usize; 5];
    let mut count: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= rest@.len(),
            count <= 5,
            forall|k: int| 0 <= k < count as int ==>
                #[trigger] tlos@[k] <= this@[k] && this@[k] <= rest@.len(),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        let _orig = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                _orig <= i <= rest@.len(),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() && is_ascii_ws(rest[i]) {
            i = i + 1;
        }
        if i >= rest.len() {
            break;
        }
        let start = i;
        i = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                _orig <= start && start < i <= rest@.len(),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() && !is_ascii_ws(rest[i]) {
            i = i + 1;
        }
        if count >= 5 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        tlos[count] = start;
        this[count] = i;
        count = count + 1;
    }
    if count == 0 {
        return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
    }
    let k0 = tlos[0];
    let k1 = this[0];
    if range_eq(rest, k0, k1, &[0x72u8, 0x65u8, 0x61u8, 0x64u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        if count != 3 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        let x = parse_pre_arg_idx_range(rest, tlos[1], this[1])?;
        let n = parse_u64_imm_range(rest, tlos[2], this[2])?;
        validate_extent_len_lt62(n)?;
        return Ok(ParsedPreDirective::ReadableConst(x, n));
    }
    if range_eq(rest, k0, k1, &[0x77u8, 0x72u8, 0x69u8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8]) {
        if count != 3 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        let x = parse_pre_arg_idx_range(rest, tlos[1], this[1])?;
        let n = parse_u64_imm_range(rest, tlos[2], this[2])?;
        validate_extent_len_lt62(n)?;
        return Ok(ParsedPreDirective::WritableConst(x, n));
    }
    if range_eq(rest, k0, k1, &[0x72u8, 0x65u8, 0x61u8, 0x64u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x73u8, 0x6cu8, 0x69u8, 0x63u8, 0x65u8]) {
        if count != 4 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        let p = parse_pre_arg_idx_range(rest, tlos[1], this[1])?;
        let l = parse_pre_arg_idx_range(rest, tlos[2], this[2])?;
        let m = parse_u64_imm_range(rest, tlos[3], this[3])?;
        validate_extent_len_lt62(m)?;
        return Ok(ParsedPreDirective::ReadableSlice(p, l, m));
    }
    if range_eq(rest, k0, k1, &[0x77u8, 0x72u8, 0x69u8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8, 0x5fu8, 0x74u8, 0x61u8, 0x62u8, 0x6cu8, 0x65u8]) {
        if count != 5 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        let p = parse_pre_arg_idx_range(rest, tlos[1], this[1])?;
        let c = parse_pre_arg_idx_range(rest, tlos[2], this[2])?;
        let s = parse_u64_imm_range(rest, tlos[3], this[3])?;
        let m = parse_u64_imm_range(rest, tlos[4], this[4])?;
        let _shift = validate_writable_table_extent(p, c, s, m)?;
        return Ok(ParsedPreDirective::WritableTable(p, c, s, m));
    }
    if range_eq(rest, k0, k1, &[0x61u8, 0x72u8, 0x67u8, 0x5fu8, 0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8, 0x73u8])
        || range_eq(rest, k0, k1, &[0x61u8, 0x72u8, 0x67u8, 0x5fu8, 0x62u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8])
    {
        if count != 4 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        let x = parse_pre_arg_idx_range(rest, tlos[1], this[1])?;
        let lo = parse_u64_imm_range(rest, tlos[2], this[2])?;
        let hi = parse_u64_imm_range(rest, tlos[3], this[3])?;
        validate_arg_bounds(x, lo, hi)?;
        return Ok(ParsedPreDirective::ArgBounds(x, lo, hi));
    }
    if range_eq(rest, k0, k1, &[0x68u8, 0x61u8, 0x73u8, 0x5fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6cu8, 0x64u8, 0x5fu8, 0x74u8, 0x6fu8, 0x6bu8, 0x65u8, 0x6eu8]) {
        if count != 2 {
            return Err(SsaMerkleRolesCoreError::InvalidStmtTag);
        }
        if range_eq(rest, tlos[1], this[1], &[0x74u8, 0x72u8, 0x75u8, 0x65u8]) {
            return Ok(ParsedPreDirective::HasWorldToken(true));
        }
        if range_eq(rest, tlos[1], this[1], &[0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8]) {
            return Ok(ParsedPreDirective::HasWorldToken(false));
        }
    }
    Err(SsaMerkleRolesCoreError::InvalidStmtTag)
}

/// Verus-verified 512-slot definite-assignment write step over [`NssaDefInitBitset`],
/// delegating per-word verification directly to [`verify_ssa_definit_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_bitset_define(
    mut bs: NssaDefInitBitset,
    slot: usize,
) -> Result<NssaDefInitBitset, SsaMerkleRolesCoreError> {
    if slot < NSSA_MAX_SLOTS {
        let w = slot / 64;
        let b = (slot % 64) as u8;
        match verify_ssa_definit_step(bs.words[w], 0u64, b) {
            Ok(next) => bs.words[w] = next,
            Err(_) => return Err(SsaMerkleRolesCoreError::DeBruijnSlotOutOfBounds),
        }
    }
    Ok(bs)
}

/// Verus-verified 512-slot definite-assignment read check over [`NssaDefInitBitset`],
/// delegating per-word verification directly to [`verify_ssa_definit_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_bitset_read(
    bs: NssaDefInitBitset,
    slot: usize,
) -> Result<(), SsaMerkleRolesCoreError> {
    if slot < NSSA_MAX_SLOTS {
        let w = slot / 64;
        let b = (slot % 64) as u8;
        let rmask: u64 = 1u64 << (b as u64);
        if verify_ssa_definit_step(bs.words[w], rmask, b).is_err() {
            return Err(SsaMerkleRolesCoreError::DeBruijnSlotOutOfBounds);
        }
    }
    Ok(())
}

/// Verus-verified 512-slot `if`/`else` branch definite-assignment intersection join,
/// delegating every word directly to [`verify_ssa_branch_definit_join`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_bitset_branch_join(
    then_bs: NssaDefInitBitset,
    else_bs: NssaDefInitBitset,
    nesting_depth: usize,
) -> Result<NssaDefInitBitset, SsaMerkleRolesCoreError> {
    if nesting_depth > MAX_SSA_NESTING_DEPTH as usize {
        return Err(SsaMerkleRolesCoreError::NestingDepthExceeded);
    }
    let d = nesting_depth as u8;
    let mut out = def_init_empty();
    let mut w: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= w <= NSSA_DEF_INIT_WORDS,
            d <= MAX_SSA_NESTING_DEPTH,
        decreases NSSA_DEF_INIT_WORDS - w,
    ))]
    while w < NSSA_DEF_INIT_WORDS {
        match verify_ssa_branch_definit_join(then_bs.words[w], else_bs.words[w], d, MAX_SSA_NESTING_DEPTH) {
            Ok(wit) => out.words[w] = wit.joined_mask(),
            Err(_) => return Err(SsaMerkleRolesCoreError::NestingDepthExceeded),
        }
        w = w + 1;
    }
    Ok(out)
}

/// Validate `.nssa` source envelope (`<= 1 MiB` & valid UTF-8) and bounded structural
/// state machine in one Verus-verified call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_nssa_source_full(src: &[u8]) -> Result<(), SsaMerkleRolesCoreError> {
    if let Err(err) = validate_nssa_source_envelope(src, NSSA_PARSER_MAX_SOURCE_BYTES) {
        return Err(match err {
            NssaParserCoreError::TrailingSource => SsaMerkleRolesCoreError::TrailingSource,
            NssaParserCoreError::NestingDepthExceeded => SsaMerkleRolesCoreError::NestingDepthExceeded,
            NssaParserCoreError::UnreachableAfterRet => SsaMerkleRolesCoreError::UnreachableAfterRet,
            NssaParserCoreError::BreakOutsideLoop => SsaMerkleRolesCoreError::BreakOutsideLoop,
            _ => SsaMerkleRolesCoreError::InvalidStmtTag,
        });
    }
    if let Err(err) = validate_nssa_source_structure(src) {
        return Err(match err {
            NssaParserCoreError::TrailingSource => SsaMerkleRolesCoreError::TrailingSource,
            NssaParserCoreError::NestingDepthExceeded => SsaMerkleRolesCoreError::NestingDepthExceeded,
            NssaParserCoreError::UnreachableAfterRet => SsaMerkleRolesCoreError::UnreachableAfterRet,
            NssaParserCoreError::BreakOutsideLoop => SsaMerkleRolesCoreError::BreakOutsideLoop,
            _ => SsaMerkleRolesCoreError::InvalidStmtTag,
        });
    }
    Ok(())
}

/// Domain-separated BLAKE3-256 over `bytes[start..bytes.len()]` in pure `#![no_std]` Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= bytes@.len(),
))]
fn blake3_domain_hash_range(dom: &[u8], bytes: &[u8], start: usize) -> [u8; 32] {
    let mut h = Blake3HasherNoStd::new();
    h.update(dom);
    h.update(&[0u8]);
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        h.update(&[bytes[i]]);
        i = i + 1;
    }
    h.finalize()
}

/// Verify complete Merkle v2 node envelope, body digest, and root Merkle digest in Verus,
/// minting [`VerifiedSsaMerkleHeaderWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_merkle_node_digests(
    schema: &[u8],
    node_kind: &[u8],
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
    raw: &[u8],
    expected_header_prefix: &[u8],
    expected_body_b3: &[u8; 32],
    expected_merkle_b3: &[u8; 32],
) -> Result<VerifiedSsaMerkleHeaderWitness, SsaMerkleRolesCoreError> {
    let (w, body_start) = verify_ssa_merkle_node_envelope(
        schema,
        node_kind,
        arity,
        num_slots,
        ret_slot,
        edge_count,
        raw,
        expected_header_prefix,
    )?;
    let actual_body = blake3_domain_hash_range(&SW_MERKLE_BODY_DOMAIN_BYTES, raw, body_start);
    if !bytes_eq(&actual_body, expected_body_b3) {
        return Err(SsaMerkleRolesCoreError::EmptyMerkleBody);
    }
    let actual_root = blake3_domain_hash_nostd(&SW_MERKLE_V2_DOMAIN_BYTES, raw);
    if !bytes_eq(&actual_root, expected_merkle_b3) {
        return Err(SsaMerkleRolesCoreError::MerkleDigestMismatch);
    }
    Ok(w)
}
