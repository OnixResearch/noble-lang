//! Verus-verified `#![no_std]` Consumer-Owned Option B Statement Binding,
//! Stack-Safe AST Template Emission, Linked-Callee Acyclic Binding Table,
//! and Base `.olean` Stage Manifest & Path-Traversal Verification Core.
//!
//! Shifts Never-Regress TCB Invariants #1, #2, #3, and #16 left into Verus SMT proofs:
//! - Canonical Lean identifier validation (`validate_lean_identifier`): strictly
//!   bounded (`1..=256`) ASCII `[A-Za-z0-9_.]`, no leading/trailing `.`, no `..`,
//!   zero whitespace/control/NUL characters.
//! - Consumer-owned Option B statement specification witness
//!   ([`VerifiedConsumerStmtSpecWitness`]): validates all required Lean identifiers,
//!   unconditionally refuses `is_linked && CompanionProgEq`, enforces linked SSA/image
//!   parity, stack budget (`composed_stack_bytes <= max_stack_bytes`), and non-aliasing
//!   caller/artifact definitions.
//! - Linked-callee statement binding witness ([`VerifiedLinkedCalleeStmtWitness`]) and
//!   acyclic callee graph check (`verify_linked_callee_table_acyclic`): enforces valid
//!   callee identifiers, closed supported built-in callee kind allowlist, quarantine of
//!   `RegAllocLinked`, and topological-rank acyclicity.
//! - Stack-safe `#![no_std]` Lean AST bytecode template compiler (`StmtAstOp` +
//!   `verify_ast_ops_stack_safe` + `emit_*_ops`): proves zero stack underflow, bounded
//!   depth (`<= 48`), and exact unit-result stack height (`== 1`).
//! - Base `.olean` stage manifest & path-traversal witness
//!   ([`VerifiedBaseOleanManifestWitness`]): enforces strict module-name safety (forbids
//!   `/`, `\`, `.`, `..`, NUL), schema V1/V2 parity, toolchain/closure/cache-key/manifest
//!   BLAKE3 parity, `0o500`/`0o400` private read-only modes, and strict
//!   `[out_olean, staged_base]` `LEAN_PATH` ordering.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` / `verus_verify`, verified by Verus
//! (`--no-cheating`, `0` errors) and compiled by `rustc` with zero `std`, zero `alloc`,
//! zero `unsafe`, zero proof bypasses, zero `..` struct wildcards, and zero lint
//! suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::Blake3CoreHasher;
use crate::optb_stmt_core::{
    validate_consumer_statement_binding, validate_optb_dag_acyclic, CoreProgBindingMode,
    CoreStatementBindingInput, OptBStmtCoreError,
};
pub use crate::optb_stmt_core::{validate_option_b_theorem_shape, CoreOptionBTheoremShape};
use crate::option_b_base_stage_core::{
    verify_base_stage_policy_witness, BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE,
    BASE_STAGE_LEAN_PATH_ENTRIES, BASE_STAGE_MAX_MODULES, BASE_STAGE_OUT_OLEAN_IDX,
    BASE_STAGE_STAGED_BASE_IDX,
};
pub use crate::tcb_parsers::base_olean_stage_core::{
    audit_stage_file_metadata, compute_base_olean_stage_cache_key_nostd,
};
use crate::tcb_parsers::base_olean_stage_core::{
    validate_staged_lean_path_order, BaseOleanStageCoreError, LeanPathEntryKind,
};
use crate::tcb_parsers::ssa_merkle_roles_core::{
    validate_writable_table_extent, LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth,
};
use crate::tcb_parsers::strict_json_core::{
    scan_json_string_end, skip_json_ws, validate_strict_json_document, STRICT_JSON_MAX_DEPTH,
};

// ============================================================================
// Top-level Public Constants (ALL at top-level — ZERO nested `pub mod`)
// ============================================================================

/// Error code for quarantined `RegAllocLinked` Option B theorem shape.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED: &'static str =
    "E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED";

/// Error code for unsupported linked built-in callee kind in Option B statements.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_UNSUPPORTED_CALLEE_KIND: &'static str = "E_OPTB_UNSUPPORTED_CALLEE_KIND";

/// Error code for `StoreWorldCallee` missing explicit metadata.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED: &'static str =
    "E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED";

/// Domain tag for content-addressed base `.olean` stage cache keys.
pub const BASE_OLEAN_STAGE_KEY_DOMAIN: &'static str = "noble-optb-base-olean-stage/v1";

/// Domain tag for base `.olean` stage manifest BLAKE3 digests.
pub const BASE_OLEAN_MANIFEST_DIGEST_DOMAIN: &'static str = "noble-optb-base-olean-manifest/v1";

/// Exact UTF-8 bytes of [`BASE_OLEAN_MANIFEST_DIGEST_DOMAIN`] (`33` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_MANIFEST_DIGEST_DOMAIN_BYTES: [u8; 33] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 111u8, 112u8, 116u8, 98u8, 45u8, 98u8, 97u8, 115u8,
    101u8, 45u8, 111u8, 108u8, 101u8, 97u8, 110u8, 45u8, 109u8, 97u8, 110u8, 105u8, 102u8, 101u8,
    115u8, 116u8, 47u8, 118u8, 49u8,
];

/// Manifest schema v1 (SHA-256 only).
pub const BASE_OLEAN_MANIFEST_SCHEMA: &'static str = "noble-optb-base-olean-stage-manifest/v1";

/// Manifest schema v2 (SHA-256 + BLAKE3).
pub const BASE_OLEAN_MANIFEST_SCHEMA_V2: &'static str = "noble-optb-base-olean-stage-manifest/v2";

/// Canonical manifest filename inside a base `.olean` stage directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_MANIFEST_FILE: &'static str = "base-oleans-manifest.json";

/// Environment variable pointing to a prebuilt base `.olean` stage directory.
pub const ENV_NOBLE_PCC_BASE_OLEANS_DIR: &'static str = "NOBLE_PCC_BASE_OLEANS_DIR";

/// Pinned source closure BLAKE3 hex for `BaseOleanClosure::StoreWorld`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_STAGE_SOURCE_CLOSURE_STORE_WORLD: &'static str =
    "62b8a2c29c59cee4ee9dcbdc59c2411d553e2e78dc58b461eb36ffa466197852";

/// Pinned source closure BLAKE3 hex for `BaseOleanClosure::StoreWorldRfc8439`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439: &'static str =
    "36f1a7d56d035dcf0e936ed7d1f833b848c0907ca4798482883bb31f1c8949c6";

/// Pinned source closure BLAKE3 hex for `BaseOleanClosure::NobleBaseDefs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS: &'static str =
    "778434c4bb56558fb3bdb7d8e6be140f3143f198fbf289477b71f9cfe184b952";

/// Raw 32-byte digest matching [`PINNED_STAGE_SOURCE_CLOSURE_STORE_WORLD`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_STAGE_SOURCE_CLOSURE_STORE_WORLD_BYTES: [u8; 32] = [
    98u8, 184u8, 162u8, 194u8, 156u8, 89u8, 206u8, 228u8, 238u8, 157u8, 203u8, 220u8, 89u8, 194u8,
    65u8, 29u8, 85u8, 62u8, 46u8, 120u8, 220u8, 88u8, 180u8, 97u8, 235u8, 54u8, 255u8, 164u8,
    102u8, 25u8, 120u8, 82u8,
];

/// Raw 32-byte digest matching [`PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439_BYTES: [u8; 32] = [
    54u8, 241u8, 167u8, 213u8, 109u8, 3u8, 93u8, 207u8, 14u8, 147u8, 110u8, 215u8, 209u8, 248u8,
    51u8, 184u8, 72u8, 192u8, 144u8, 124u8, 164u8, 121u8, 132u8, 130u8, 136u8, 59u8, 179u8, 31u8,
    28u8, 137u8, 73u8, 198u8,
];

/// Raw 32-byte digest matching [`PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS_BYTES: [u8; 32] = [
    119u8, 132u8, 52u8, 196u8, 187u8, 86u8, 85u8, 143u8, 179u8, 189u8, 183u8, 216u8, 230u8, 190u8,
    20u8, 15u8, 49u8, 67u8, 241u8, 152u8, 251u8, 242u8, 137u8, 71u8, 123u8, 113u8, 249u8, 207u8,
    225u8, 132u8, 185u8, 82u8,
];

/// Maximum byte length of a canonical Lean identifier (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_MAX_IDENT_LEN: usize = 256usize;

/// Exact UTF-8 bytes of `"noble-pcc-release-source-closure/v1"` (`35` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SOURCE_CLOSURE_DOMAIN_BYTES: [u8; 35] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 112u8, 99u8, 99u8, 45u8, 114u8, 101u8, 108u8, 101u8,
    97u8, 115u8, 101u8, 45u8, 115u8, 111u8, 117u8, 114u8, 99u8, 101u8, 45u8, 99u8, 108u8, 111u8,
    115u8, 117u8, 114u8, 101u8, 47u8, 118u8, 49u8,
];

/// Maximum instruction count emitted by a stack-safe AST template (`1024`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_MAX_AST_OPS: usize = 1024usize;

/// Maximum evaluation stack height for [`StmtAstOp`] templates (`48`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_MAX_AST_STACK: usize = 48usize;

/// Maximum direct linked callees per consumer Option B statement (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_MAX_DIRECT_CALLEES: usize = 64usize;

/// Built-in linked callee canonical kind tag: `Fnv1aHashU8` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_FNV1A_HASH_U8: u8 = 1u8;

/// Built-in linked callee canonical kind tag: `Rfc1071CksumU8` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_RFC1071_CKSUM_U8: u8 = 2u8;

/// Built-in linked callee canonical kind tag: `BytesEqAvx512` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_BYTES_EQ_AVX512: u8 = 3u8;

/// Built-in linked callee canonical kind tag: `MemEqU8` (`4`, unsupported in Option B).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_MEM_EQ_U8: u8 = 4u8;

/// Built-in linked callee canonical kind tag: `RespIndexLfAvx512` (`5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_RESP_INDEX_LF_AVX512: u8 = 5u8;

/// Built-in linked callee canonical kind tag: `RespCtrlScanAvx2` (`6`, requires companion sound thm).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_RESP_CTRL_SCAN_AVX2: u8 = 6u8;

/// Built-in linked callee canonical kind tag: `StoreWorldCallee` (`7`, requires explicit metadata).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_CALLEE_KIND_STORE_WORLD_CALLEE: u8 = 7u8;

/// Manifest schema version tag: V1 SHA-256 only (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MANIFEST_SCHEMA_V1_TAG: u8 = 1u8;

/// Manifest schema version tag: V2 SHA-256 + BLAKE3 (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MANIFEST_SCHEMA_V2_TAG: u8 = 2u8;

/// Maximum byte length of a base `.olean` module stem (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MAX_MODULE_NAME_LEN: usize = 128usize;

/// Maximum manifest JSON file size (`1 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MAX_MANIFEST_BYTES: u64 = 1024u64 * 1024u64;

/// Maximum single `.olean` or `.lean` file size (`256 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MAX_OLEAN_BYTES: u64 = 256u64 * 1024u64 * 1024u64;

/// Maximum number of modules allowed in a base `.olean` closure (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MAX_MODULES: usize = BASE_STAGE_MAX_MODULES;

/// Required sealed directory mode (`0o500`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_DIR_MODE_SEALED: u32 = BASE_STAGE_DIR_MODE;

/// Required sealed file mode (`0o400`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_FILE_MODE_SEALED: u32 = BASE_STAGE_FILE_MODE;

/// Required `out_olean` index on `LEAN_PATH` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_OUT_OLEAN_IDX: usize = BASE_STAGE_OUT_OLEAN_IDX;

/// Required `staged_base` index on `LEAN_PATH` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_STAGED_BASE_IDX: usize = BASE_STAGE_STAGED_BASE_IDX;

/// Required `LEAN_PATH` entry count (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_LEAN_PATH_ENTRIES: usize = BASE_STAGE_LEAN_PATH_ENTRIES;

/// Closure tag: `StoreWorld` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_CLOSURE_STORE_WORLD_TAG: u8 = 0u8;

/// Closure tag: `StoreWorldRfc8439` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_CLOSURE_STORE_WORLD_RFC8439_TAG: u8 = 1u8;

/// Closure tag: `NobleBaseDefs` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_CLOSURE_NOBLE_BASE_DEFS_TAG: u8 = 2u8;

/// Maximum closure module entries handled by inline `#![no_std]` manifest parser/encoder (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MAX_CLOSURE_MODS: usize = 16usize;

/// Recommended stack buffer size for `#![no_std]` V2 manifest JSON encoding (`8192` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MANIFEST_JSON_BUF_CAP: usize = 8192usize;

/// Exact UTF-8 bytes of [`BASE_OLEAN_MANIFEST_SCHEMA`] (`39` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_MANIFEST_SCHEMA_V1_BYTES: [u8; 39] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 111u8, 112u8, 116u8, 98u8, 45u8, 98u8, 97u8, 115u8,
    101u8, 45u8, 111u8, 108u8, 101u8, 97u8, 110u8, 45u8, 115u8, 116u8, 97u8, 103u8, 101u8, 45u8,
    109u8, 97u8, 110u8, 105u8, 102u8, 101u8, 115u8, 116u8, 47u8, 118u8, 49u8,
];

/// Exact UTF-8 bytes of [`BASE_OLEAN_MANIFEST_SCHEMA_V2`] (`39` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_MANIFEST_SCHEMA_V2_BYTES: [u8; 39] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 111u8, 112u8, 116u8, 98u8, 45u8, 98u8, 97u8, 115u8,
    101u8, 45u8, 111u8, 108u8, 101u8, 97u8, 110u8, 45u8, 115u8, 116u8, 97u8, 103u8, 101u8, 45u8,
    109u8, 97u8, 110u8, 105u8, 102u8, 101u8, 115u8, 116u8, 47u8, 118u8, 50u8,
];

/// Canonical module list for `StoreWorldRfc8439` (first 10 are `StoreWorld`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_RFC8439_MODULES: [&'static str; 11] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64CksumSem",
    "X86_64MemEqSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "NobleRfc8439Sem",
];

/// Canonical module list for `StoreWorld`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_STORE_WORLD_MODULES: [&'static str; 10] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64CksumSem",
    "X86_64MemEqSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
];

/// Canonical module list for `NobleBaseDefs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_BASE_DEFS_MODULES: [&'static str; 1] = ["NobleBaseDefs"];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_0: [&'static str; 1] = ["NobleMemSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_1: [&'static str; 1] = ["X86_64MemSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_2: [&'static str; 1] = ["X86_64LoopInv"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_3: [&'static str; 3] = ["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_4: [&'static str; 2] = ["X86_64MemEqSem", "X86_64RespIndexSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_5: [&'static str; 1] = ["X86_64CallLinkSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_6: [&'static str; 1] = ["X86_64StoreWorldSem"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_WAVE_7: [&'static str; 1] = ["NobleRfc8439Sem"];

/// Parallel compile waves for `StoreWorld`.
pub const STAGE_STORE_WORLD_WAVES: [&[&str]; 7] = [
    &STAGE_WAVE_0,
    &STAGE_WAVE_1,
    &STAGE_WAVE_2,
    &STAGE_WAVE_3,
    &STAGE_WAVE_4,
    &STAGE_WAVE_5,
    &STAGE_WAVE_6,
];

/// Parallel compile waves for `StoreWorldRfc8439`.
pub const STAGE_RFC8439_WAVES: [&[&str]; 8] = [
    &STAGE_WAVE_0,
    &STAGE_WAVE_1,
    &STAGE_WAVE_2,
    &STAGE_WAVE_3,
    &STAGE_WAVE_4,
    &STAGE_WAVE_5,
    &STAGE_WAVE_6,
    &STAGE_WAVE_7,
];

/// Parallel compile waves for `NobleBaseDefs`.
pub const STAGE_BASE_DEFS_WAVES: [&[&str]; 1] = [&STAGE_BASE_DEFS_MODULES];

// Lean AST symbol IDs (`0..=99`) for `StmtAstOp::Const(u8)`
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_NAT: u8 = 0u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BOOL: u8 = 1u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BOOL_TRUE: u8 = 2u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BOOL_FALSE: u8 = 3u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_UINT8: u8 = 4u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BITVEC: u8 = 5u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BITVEC_OF_NAT: u8 = 6u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BITVEC_TO_NAT: u8 = 7u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BITVEC_INST_ADD: u8 = 8u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_OF_NAT: u8 = 9u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INST_OF_NAT_NAT: u8 = 10u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_PROD: u8 = 11u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_PROD_MK: u8 = 12u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_PROD_FST: u8 = 13u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_PROD_SND: u8 = 14u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LIST: u8 = 15u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LIST_NIL: u8 = 16u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LIST_CONS: u8 = 17u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LIST_FLATTEN: u8 = 18u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_OPTION_NONE: u8 = 19u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_EQ: u8 = 20u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_AND: u8 = 21u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_TRUE: u8 = 22u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_EXISTS: u8 = 23u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LE: u8 = 24u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INST_LE_NAT: u8 = 25u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_HMOD: u8 = 26u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INST_HMOD: u8 = 27u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_NAT_INST_MOD: u8 = 28u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_HADD: u8 = 29u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INST_HADD: u8 = 30u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_MEM: u8 = 31u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_MEM_RANGE: u8 = 32u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_MEM_FRAME_PRESERVED: u8 = 33u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_STATE: u8 = 34u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RSP0: u8 = 35u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_READABLE: u8 = 36u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_MEM0: u8 = 37u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RDI: u8 = 38u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RSI: u8 = 39u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RDX: u8 = 40u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RCX: u8 = 41u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RBX0: u8 = 42u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RBP0: u8 = 43u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_R12_0: u8 = 44u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_R13_0: u8 = 45u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_R14_0: u8 = 46u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_R15_0: u8 = 47u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_RET_ADDR: u8 = 48u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_STATE: u8 = 49u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_MEM: u8 = 50u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_HALTED: u8 = 51u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_RAX: u8 = 52u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_RBX: u8 = 53u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_RBP: u8 = 54u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_R12: u8 = 55u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_R13: u8 = 56u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_R14: u8 = 57u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_R15: u8 = 58u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_RSP: u8 = 59u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_RET_PC: u8 = 60u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALL_MAX_STACK: u8 = 61u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_STACK_MEM_DISJOINT: u8 = 62u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_INIT_CALL_LINK_STATE: u8 = 63u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALLER_SAVED_HAVOC: u8 = 64u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LINKED_CALLEE: u8 = 65u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LINKED_CALLEE_MK: u8 = 66u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LINKED_CALLEE_TO_ENTRY: u8 = 67u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_LINK_ENTRY: u8 = 68u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CALLEE_SOUND: u8 = 69u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_TABLE_EXTENT_SPEC: u8 = 70u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_TABLE_EXTENT_SPEC_MK: u8 = 71u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_SW_ENTRY_PRE_SAT: u8 = 72u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_EVAL_SW_PROG: u8 = 73u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_SW_STEP_BOUND: u8 = 74u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_SW_INCLUSIVE_STEP_BOUND: u8 = 75u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_EXEC_SW_LINKED: u8 = 76u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_EXEC_SW_LINKED_WITH_RES: u8 = 77u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_VALIDATE_SW_LINKED: u8 = 78u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_SW_PROG_MK: u8 = 79u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_SW_ENTRY_PRE_MK: u8 = 80u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_FNV1A_CONTRACT: u8 = 81u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_FNV1A_EXEC: u8 = 82u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_FNV1A_PEAK: u8 = 83u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_FNV1A_SOUND: u8 = 84u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CKSUM_CONTRACT: u8 = 85u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CKSUM_EXEC: u8 = 86u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CKSUM_PEAK: u8 = 87u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_CKSUM_SOUND: u8 = 88u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BYTESEQ_CONTRACT: u8 = 89u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BYTESEQ_EXEC: u8 = 90u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BYTESEQ_PEAK: u8 = 91u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_BYTESEQ_SOUND: u8 = 92u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_RESPINDEX_CONTRACT: u8 = 93u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_RESPINDEX_EXEC: u8 = 94u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_RESPINDEX_PEAK: u8 = 95u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_RESPINDEX_SOUND: u8 = 96u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_K1_CONTRACT: u8 = 97u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_K1_EXEC: u8 = 98u8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SYM_K1_PEAK: u8 = 99u8;

// ============================================================================
// Closed Error & POD Input Types
// ============================================================================

/// Bind opcode tag for `ForallE` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AST_BIND_FORALL: u8 = 0u8;

/// Bind opcode tag for `LetE` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AST_BIND_LET: u8 = 1u8;

/// Bind opcode tag for `Exists` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AST_BIND_EXISTS: u8 = 2u8;

/// Closed fail-closed error enum for Option B statement building and base `.olean` staging.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StmtStageCoreError {
    InvalidIdentifier,
    LinkedCompanionForbidden,
    LinkedContractMismatch,
    LinkedCalleeSubstitution,
    LinkedStackBudgetExceeded,
    RegAllocLinkedQuarantined,
    UnsupportedCalleeKind,
    StoreWorldCalleeMetadataRequired,
    TooManyDirectCallees,
    CalleeGraphCycle,
    AstBufferTooSmall,
    AstStackUnderflow,
    AstStackOverflow,
    AstFinalStackInvalid,
    InvalidModuleName,
    InvalidManifestSchema,
    ModuleCountMismatch,
    ToolchainMismatch,
    ClosureMismatch,
    CacheKeyMismatch,
    ManifestDigestMismatch,
    InvalidStageDirMode,
    InvalidStageFileMode,
    InvalidLeanPathOrder,
    RawOleanDirLeaked,
    ZeroClosureDigest,
    SymlinkForbidden,
    StageIo,
    ExtraFileForbidden,
    MissingRequiredFile,
    UnsupportedBreakIf,
    SourceClosureMismatch,
    InvalidEntryPre,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StmtStageCoreError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            StmtStageCoreError::InvalidIdentifier => "E_OPTB_INVALID_IDENTIFIER",
            StmtStageCoreError::LinkedCompanionForbidden => "E_OPTB_LINKED_COMPANION_FORBIDDEN",
            StmtStageCoreError::LinkedContractMismatch => "E_LINKED_CONTRACT_MISMATCH",
            StmtStageCoreError::LinkedCalleeSubstitution => "E_LINKED_CALLEE_SUBSTITUTION",
            StmtStageCoreError::LinkedStackBudgetExceeded => "E_LINKED_STACK_BUDGET_EXCEEDED",
            StmtStageCoreError::RegAllocLinkedQuarantined => {
                E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED
            }
            StmtStageCoreError::UnsupportedCalleeKind => E_OPTB_UNSUPPORTED_CALLEE_KIND,
            StmtStageCoreError::StoreWorldCalleeMetadataRequired => {
                E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED
            }
            StmtStageCoreError::TooManyDirectCallees => "E_OPTB_TOO_MANY_DIRECT_CALLEES",
            StmtStageCoreError::CalleeGraphCycle => "E_OPTB_CALLEE_GRAPH_CYCLE",
            StmtStageCoreError::AstBufferTooSmall => "E_OPTB_AST_BUFFER_TOO_SMALL",
            StmtStageCoreError::AstStackUnderflow => "E_OPTB_AST_STACK_UNDERFLOW",
            StmtStageCoreError::AstStackOverflow => "E_OPTB_AST_STACK_OVERFLOW",
            StmtStageCoreError::AstFinalStackInvalid => "E_OPTB_AST_FINAL_STACK_INVALID",
            StmtStageCoreError::InvalidModuleName => "E_OPTB_BASE_STAGE_INVALID_ENTRY",
            StmtStageCoreError::InvalidManifestSchema => "E_OPTB_BASE_STAGE_MANIFEST_INVALID",
            StmtStageCoreError::ModuleCountMismatch => "E_OPTB_BASE_STAGE_MANIFEST_INVALID",
            StmtStageCoreError::ToolchainMismatch => "E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH",
            StmtStageCoreError::ClosureMismatch => "E_OPTB_BASE_STAGE_CLOSURE_MISMATCH",
            StmtStageCoreError::CacheKeyMismatch => "E_OPTB_BASE_STAGE_KEY_MISMATCH",
            StmtStageCoreError::ManifestDigestMismatch => "E_OPTB_BASE_STAGE_MANIFEST_MISMATCH",
            StmtStageCoreError::InvalidStageDirMode => "E_OPTB_BASE_STAGE_POLICY_INVALID",
            StmtStageCoreError::InvalidStageFileMode => "E_OPTB_BASE_STAGE_POLICY_INVALID",
            StmtStageCoreError::InvalidLeanPathOrder => "E_OPTB_BASE_STAGE_POLICY_INVALID",
            StmtStageCoreError::RawOleanDirLeaked => "E_OPTB_BASE_STAGE_POLICY_INVALID",
            StmtStageCoreError::ZeroClosureDigest => "E_OPTB_BASE_STAGE_POLICY_INVALID",
            StmtStageCoreError::SymlinkForbidden => "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN",
            StmtStageCoreError::StageIo => "E_OPTB_BASE_STAGE_IO",
            StmtStageCoreError::ExtraFileForbidden => "E_OPTB_BASE_STAGE_EXTRA_FILE",
            StmtStageCoreError::MissingRequiredFile => "E_OPTB_BASE_STAGE_MISSING_FILE",
            StmtStageCoreError::UnsupportedBreakIf => "E_OPTB_UNSUPPORTED_BREAK_IF_IN_BASE_SW",
            StmtStageCoreError::SourceClosureMismatch => {
                "E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH"
            }
            StmtStageCoreError::InvalidEntryPre => "E_OPTB_INVALID_ENTRY_PRE",
        }
    }
}

/// Complete POD flags for consumer-owned Option B statement validation (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerStmtSpecFlags {
    pub artifact_len: usize,
    pub max_stack_bytes: u64,
    pub is_chunked: bool,
    pub prog_binding_mode: CoreProgBindingMode,
    pub is_linked: bool,
    pub caller_equals_artifact_def: bool,
    pub direct_callee_count: usize,
    pub caller_ssa_matches: bool,
    pub linked_image_matches: bool,
    pub caller_code_matches_artifact: bool,
    pub composed_stack_bytes: u64,
    pub has_behavioral_spec: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerStmtSpecFlags {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_raw(
        artifact_len: usize,
        max_stack_bytes: u64,
        is_chunked: bool,
        prog_binding_mode: CoreProgBindingMode,
        is_linked: bool,
        caller_equals_artifact_def: bool,
        direct_callee_count: usize,
        caller_ssa_matches: bool,
        linked_image_matches: bool,
        caller_code_matches_artifact: bool,
        composed_stack_bytes: u64,
        has_behavioral_spec: bool,
    ) -> Self {
        Self {
            artifact_len,
            max_stack_bytes,
            is_chunked,
            prog_binding_mode,
            is_linked,
            caller_equals_artifact_def,
            direct_callee_count,
            caller_ssa_matches,
            linked_image_matches,
            caller_code_matches_artifact,
            composed_stack_bytes,
            has_behavioral_spec,
        }
    }
}

/// Complete POD input for verifying a base `.olean` stage manifest and staging policy
/// (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseOleanManifestWitnessInput {
    pub is_schema_v1: bool,
    pub is_schema_v2: bool,
    pub has_blake3_map: bool,
    pub expected_module_count: usize,
    pub sha256_map_len: usize,
    pub blake3_map_len: usize,
    pub lean_sha256_matches: bool,
    pub libleanshared_sha256_matches: bool,
    pub base_closure_matches: bool,
    pub cache_key_matches: bool,
    pub manifest_blake3_matches: bool,
    pub dir_mode: u32,
    pub file_mode: u32,
    pub out_idx: usize,
    pub staged_idx: usize,
    pub lean_path_entry_count: usize,
    pub raw_dir_leaked: bool,
    pub closure_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseOleanManifestWitnessInput {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_sealed(
        is_schema_v1: bool,
        is_schema_v2: bool,
        has_blake3_map: bool,
        expected_module_count: usize,
        sha256_map_len: usize,
        blake3_map_len: usize,
        lean_sha256_matches: bool,
        libleanshared_sha256_matches: bool,
        base_closure_matches: bool,
        cache_key_matches: bool,
        manifest_blake3_matches: bool,
        closure_blake3: [u8; 32],
    ) -> Self {
        Self {
            is_schema_v1,
            is_schema_v2,
            has_blake3_map,
            expected_module_count,
            sha256_map_len,
            blake3_map_len,
            lean_sha256_matches,
            libleanshared_sha256_matches,
            base_closure_matches,
            cache_key_matches,
            manifest_blake3_matches,
            dir_mode: STAGE_DIR_MODE_SEALED,
            file_mode: STAGE_FILE_MODE_SEALED,
            out_idx: STAGE_OUT_OLEAN_IDX,
            staged_idx: STAGE_STAGED_BASE_IDX,
            lean_path_entry_count: STAGE_LEAN_PATH_ENTRIES,
            raw_dir_leaked: false,
            closure_blake3,
        }
    }
}

/// Pure `#![no_std]` stack-machine opcode for consumer-owned Lean 4.35 theorem AST construction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StmtAstOp {
    Nop,
    Sym(u8),
    DynConst(u8),
    DynStr(u8),
    Slot(u8),
    BVar(u64),
    Nat(u64),
    App(u8),
    Bind(u8),
    AndN(u8),
}

// ============================================================================
// 3 Private-Field Non-Forgeable Witness Types (+6 compile_fail,E0451 proofs)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by [`verify_consumer_stmt_spec_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness;
/// let _forged = VerifiedConsumerStmtSpecWitness {
///     artifact_len: 64,
///     max_stack_bytes: 128,
///     is_chunked: false,
///     is_linked: false,
///     uses_companion_prog_eq: false,
///     is_spec_verified: false,
///     requires_caller_def: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedConsumerStmtSpecWitness;
/// let _forged_linked_companion = VerifiedConsumerStmtSpecWitness {
///     artifact_len: 0,
///     max_stack_bytes: 0,
///     is_chunked: true,
///     is_linked: true,
///     uses_companion_prog_eq: true,
///     is_spec_verified: true,
///     requires_caller_def: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedConsumerStmtSpecWitness {
    artifact_len: usize,
    max_stack_bytes: u64,
    is_chunked: bool,
    is_linked: bool,
    uses_companion_prog_eq: bool,
    is_spec_verified: bool,
    requires_caller_def: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedConsumerStmtSpecWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_artifact_len(*self))
    )]
    pub const fn artifact_len(&self) -> usize {
        self.artifact_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_max_stack_bytes(*self))
    )]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_is_chunked(*self))
    )]
    pub const fn is_chunked(&self) -> bool {
        self.is_chunked
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_is_linked(*self))
    )]
    pub const fn is_linked(&self) -> bool {
        self.is_linked
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_uses_companion_prog_eq(*self))
    )]
    pub const fn uses_companion_prog_eq(&self) -> bool {
        self.uses_companion_prog_eq
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_is_spec_verified(*self))
    )]
    pub const fn is_spec_verified(&self) -> bool {
        self.is_spec_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stmt_spec_witness_requires_caller_def(*self))
    )]
    pub const fn requires_caller_def(&self) -> bool {
        self.requires_caller_def
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_linked_callee_stmt_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness;
/// let _forged = VerifiedLinkedCalleeStmtWitness {
///     callee_kind_tag: 1,
///     target_offset: 64,
///     placed_bytes_len: 47,
///     needs_sound_companion: false,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedLinkedCalleeStmtWitness;
/// let _forged_unsupported = VerifiedLinkedCalleeStmtWitness {
///     callee_kind_tag: 4,
///     target_offset: 0,
///     placed_bytes_len: 0,
///     needs_sound_companion: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLinkedCalleeStmtWitness {
    callee_kind_tag: u8,
    target_offset: u64,
    placed_bytes_len: usize,
    needs_sound_companion: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLinkedCalleeStmtWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_kind_tag(*self))
    )]
    pub const fn callee_kind_tag(&self) -> u8 {
        self.callee_kind_tag
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_target_offset(*self))
    )]
    pub const fn target_offset(&self) -> u64 {
        self.target_offset
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_placed_bytes_len(*self))
    )]
    pub const fn placed_bytes_len(&self) -> usize {
        self.placed_bytes_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_linked_callee_witness_needs_sound_companion(*self))
    )]
    pub const fn needs_sound_companion(&self) -> bool {
        self.needs_sound_companion
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_base_olean_manifest_witness`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness;
/// let _forged = VerifiedBaseOleanManifestWitness {
///     schema_version_tag: 2,
///     module_count: 10,
///     dir_mode: 0o500,
///     file_mode: 0o400,
///     lean_path_verified: true,
///     manifest_digest_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::VerifiedBaseOleanManifestWitness;
/// let _forged_writable = VerifiedBaseOleanManifestWitness {
///     schema_version_tag: 0,
///     module_count: 0,
///     dir_mode: 0o777,
///     file_mode: 0o666,
///     lean_path_verified: false,
///     manifest_digest_verified: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBaseOleanManifestWitness {
    schema_version_tag: u8,
    module_count: usize,
    dir_mode: u32,
    file_mode: u32,
    lean_path_verified: bool,
    manifest_digest_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBaseOleanManifestWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_schema_version_tag(*self))
    )]
    pub const fn schema_version_tag(&self) -> u8 {
        self.schema_version_tag
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_module_count(*self))
    )]
    pub const fn module_count(&self) -> usize {
        self.module_count
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_dir_mode(*self))
    )]
    pub const fn dir_mode(&self) -> u32 {
        self.dir_mode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_file_mode(*self))
    )]
    pub const fn file_mode(&self) -> u32 {
        self.file_mode
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_lean_path_verified(*self))
    )]
    pub const fn lean_path_verified(&self) -> bool {
        self.lean_path_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_manifest_witness_manifest_digest_verified(*self))
    )]
    pub const fn manifest_digest_verified(&self) -> bool {
        self.manifest_digest_verified
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == (spec_manifest_witness_schema_version_tag(*self) == STAGE_MANIFEST_SCHEMA_V2_TAG))
    )]
    pub const fn is_v2(&self) -> bool {
        self.schema_version_tag == STAGE_MANIFEST_SCHEMA_V2_TAG
    }
}

// ============================================================================
// Pure `#![no_std]` Manifest BLAKE3 Digest Builder
// ============================================================================

/// Pure `#![no_std]` incremental BLAKE3 hasher for `base-oleans-manifest.json` digests
/// under [`BASE_OLEAN_MANIFEST_DIGEST_DOMAIN`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BaseOleanManifestDigestHasher {
    hasher: Blake3CoreHasher,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseOleanManifestDigestHasher {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        let mut hasher = Blake3CoreHasher::new();
        hasher.update(&BASE_OLEAN_MANIFEST_DIGEST_DOMAIN_BYTES);
        hasher.update_byte(0u8);
        Self { hasher }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_cstr(&mut self, bytes: &[u8]) {
        self.hasher.update(bytes);
        self.hasher.update_byte(0u8);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_kv(&mut self, key: &[u8], val: &[u8]) {
        self.hasher.update(key);
        self.hasher.update_byte(0u8);
        self.hasher.update(val);
        self.hasher.update_byte(0u8);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize(self) -> [u8; 32] {
        self.hasher.finalize()
    }
}

/// Pure `#![no_std]` incremental BLAKE3 hasher for base `.olean` source closure verification
/// under `"noble-pcc-release-source-closure/v1"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BaseOleanSourceClosureHasher {
    hasher: Blake3CoreHasher,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseOleanSourceClosureHasher {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        let mut hasher = Blake3CoreHasher::new();
        hasher.update(&SOURCE_CLOSURE_DOMAIN_BYTES);
        hasher.update_byte(0u8);
        Self { hasher }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_file(&mut self, file_name: &[u8], file_len: u64, file_blake3: &[u8; 32]) {
        self.hasher.update(file_name);
        self.hasher.update_byte(0u8);
        let le: [u8; 8] = [
            (file_len & 0xffu64) as u8,
            ((file_len >> 8u64) & 0xffu64) as u8,
            ((file_len >> 16u64) & 0xffu64) as u8,
            ((file_len >> 24u64) & 0xffu64) as u8,
            ((file_len >> 32u64) & 0xffu64) as u8,
            ((file_len >> 40u64) & 0xffu64) as u8,
            ((file_len >> 48u64) & 0xffu64) as u8,
            ((file_len >> 56u64) & 0xffu64) as u8,
        ];
        self.hasher.update(&le);
        self.hasher.update(file_blake3);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize(self) -> [u8; 32] {
        self.hasher.finalize()
    }
}

// ============================================================================
// Verus Formal Specifications & Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_stmt_spec_witness_artifact_len(
    w: VerifiedConsumerStmtSpecWitness,
) -> usize {
    w.artifact_len
}

pub closed spec fn spec_stmt_spec_witness_max_stack_bytes(
    w: VerifiedConsumerStmtSpecWitness,
) -> u64 {
    w.max_stack_bytes
}

pub closed spec fn spec_stmt_spec_witness_is_chunked(
    w: VerifiedConsumerStmtSpecWitness,
) -> bool {
    w.is_chunked
}

pub closed spec fn spec_stmt_spec_witness_is_linked(
    w: VerifiedConsumerStmtSpecWitness,
) -> bool {
    w.is_linked
}

pub closed spec fn spec_stmt_spec_witness_uses_companion_prog_eq(
    w: VerifiedConsumerStmtSpecWitness,
) -> bool {
    w.uses_companion_prog_eq
}

pub closed spec fn spec_stmt_spec_witness_is_spec_verified(
    w: VerifiedConsumerStmtSpecWitness,
) -> bool {
    w.is_spec_verified
}

pub closed spec fn spec_stmt_spec_witness_requires_caller_def(
    w: VerifiedConsumerStmtSpecWitness,
) -> bool {
    w.requires_caller_def
}

pub closed spec fn spec_linked_callee_witness_kind_tag(
    w: VerifiedLinkedCalleeStmtWitness,
) -> u8 {
    w.callee_kind_tag
}

pub closed spec fn spec_linked_callee_witness_target_offset(
    w: VerifiedLinkedCalleeStmtWitness,
) -> u64 {
    w.target_offset
}

pub closed spec fn spec_linked_callee_witness_placed_bytes_len(
    w: VerifiedLinkedCalleeStmtWitness,
) -> usize {
    w.placed_bytes_len
}

pub closed spec fn spec_linked_callee_witness_needs_sound_companion(
    w: VerifiedLinkedCalleeStmtWitness,
) -> bool {
    w.needs_sound_companion
}

pub closed spec fn spec_manifest_witness_schema_version_tag(
    w: VerifiedBaseOleanManifestWitness,
) -> u8 {
    w.schema_version_tag
}

pub closed spec fn spec_manifest_witness_module_count(
    w: VerifiedBaseOleanManifestWitness,
) -> usize {
    w.module_count
}

pub closed spec fn spec_manifest_witness_dir_mode(
    w: VerifiedBaseOleanManifestWitness,
) -> u32 {
    w.dir_mode
}

pub closed spec fn spec_manifest_witness_file_mode(
    w: VerifiedBaseOleanManifestWitness,
) -> u32 {
    w.file_mode
}

pub closed spec fn spec_manifest_witness_lean_path_verified(
    w: VerifiedBaseOleanManifestWitness,
) -> bool {
    w.lean_path_verified
}

pub closed spec fn spec_manifest_witness_manifest_digest_verified(
    w: VerifiedBaseOleanManifestWitness,
) -> bool {
    w.manifest_digest_verified
}

/// ASCII letter or `_`.
pub open spec fn spec_is_ascii_ident_start(b: u8) -> bool {
    (b >= 65u8 && b <= 90u8) || (b >= 97u8 && b <= 122u8) || b == 95u8
}

/// ASCII alphanumeric or `_`.
pub open spec fn spec_is_ascii_ident_body(b: u8) -> bool {
    spec_is_ascii_ident_start(b) || (b >= 48u8 && b <= 57u8)
}

/// Valid byte inside a canonical qualified Lean identifier: `[A-Za-z0-9_.]`.
pub open spec fn spec_valid_lean_ident_byte(b: u8) -> bool {
    spec_is_ascii_ident_body(b) || b == 46u8
}

/// Canonical Lean identifier specification:
/// - `1 <= len <= STMT_MAX_IDENT_LEN (256)`
/// - every byte is in `[A-Za-z0-9_.]`
/// - does not begin or end with `.`
/// - contains no consecutive `..`.
pub open spec fn spec_valid_lean_ident(s: Seq<u8>) -> bool {
    s.len() >= 1
        && s.len() <= STMT_MAX_IDENT_LEN as int
        && s[0] != 46u8
        && s[s.len() - 1] != 46u8
        && (forall|i: int| 0 <= i < s.len() ==> #[trigger] spec_valid_lean_ident_byte(s[i]))
        && (forall|i: int|
            #![trigger s[i]]
            0 <= i < s.len() - 1 ==> !(s[i] == 46u8 && s[i + 1] == 46u8))
}

/// Path-traversal-safe base `.olean` module stem specification:
/// - `1 <= len <= STAGE_MAX_MODULE_NAME_LEN (128)`
/// - starts with `[A-Za-z_]`
/// - every byte is in `[A-Za-z0-9_]` (strictly rejects `/`, `\`, `.`, `..`, NUL, whitespace).
pub open spec fn spec_valid_module_name(s: Seq<u8>) -> bool {
    s.len() >= 1
        && s.len() <= STAGE_MAX_MODULE_NAME_LEN as int
        && spec_is_ascii_ident_start(s[0])
        && (forall|i: int| 0 <= i < s.len() ==> #[trigger] spec_is_ascii_ident_body(s[i]))
}

/// Closed allowlist of Option B supported built-in linked callee kinds.
pub open spec fn spec_supported_builtin_callee_kind(tag: u8) -> bool {
    tag == STMT_CALLEE_KIND_FNV1A_HASH_U8
        || tag == STMT_CALLEE_KIND_RFC1071_CKSUM_U8
        || tag == STMT_CALLEE_KIND_BYTES_EQ_AVX512
        || tag == STMT_CALLEE_KIND_RESP_INDEX_LF_AVX512
        || tag == STMT_CALLEE_KIND_RESP_CTRL_SCAN_AVX2
}

/// Exact specification of whether a linked callee requires a companion `CalleeSound` theorem.
pub open spec fn spec_callee_needs_sound_companion(tag: u8) -> bool {
    tag == STMT_CALLEE_KIND_RESP_CTRL_SCAN_AVX2
}

/// Complete specification of consumer-owned Option B statement validity.
pub open spec fn spec_consumer_stmt_spec_valid(
    theorem_name: Seq<u8>,
    artifact_def_name: Seq<u8>,
    prog_def_name: Seq<u8>,
    entry_pre_def_name: Seq<u8>,
    nonvacuous_theorem_name: Seq<u8>,
    companion_theorem_name: Seq<u8>,
    caller_def_name: Seq<u8>,
    flags: ConsumerStmtSpecFlags,
) -> bool {
    let base_ids_ok = spec_valid_lean_ident(theorem_name)
        && spec_valid_lean_ident(artifact_def_name)
        && spec_valid_lean_ident(prog_def_name)
        && spec_valid_lean_ident(entry_pre_def_name)
        && spec_valid_lean_ident(nonvacuous_theorem_name);
    let mode_ok = match flags.prog_binding_mode {
        CoreProgBindingMode::DirectExactDef => true,
        CoreProgBindingMode::CompanionProgEq => {
            !flags.is_linked && spec_valid_lean_ident(companion_theorem_name)
        },
    };
    let linked_ok = if flags.is_linked {
        spec_valid_lean_ident(caller_def_name)
            && flags.direct_callee_count <= STMT_MAX_DIRECT_CALLEES
            && flags.caller_ssa_matches
            && flags.linked_image_matches
            && flags.composed_stack_bytes <= flags.max_stack_bytes
            && (!flags.caller_equals_artifact_def
                || (flags.direct_callee_count == 0usize && flags.caller_code_matches_artifact))
    } else {
        true
    };
    base_ids_ok && mode_ok && linked_ok
}

/// Complete specification of a valid linked-callee Option B statement binding.
pub open spec fn spec_linked_callee_stmt_valid(
    callee_ident: Seq<u8>,
    callee_kind_tag: u8,
) -> bool {
    spec_valid_lean_ident(callee_ident) && spec_supported_builtin_callee_kind(callee_kind_tag)
}

/// Complete specification of a valid base `.olean` manifest and staging policy.
pub open spec fn spec_base_olean_manifest_witness_valid(
    inp: BaseOleanManifestWitnessInput,
) -> bool {
    let schema_ok = (inp.is_schema_v2
        && !inp.is_schema_v1
        && inp.has_blake3_map
        && inp.blake3_map_len == inp.expected_module_count)
        || (inp.is_schema_v1 && !inp.is_schema_v2 && !inp.has_blake3_map);
    schema_ok
        && inp.sha256_map_len == inp.expected_module_count
        && inp.lean_sha256_matches
        && inp.libleanshared_sha256_matches
        && inp.base_closure_matches
        && inp.cache_key_matches
        && inp.manifest_blake3_matches
        && crate::option_b_base_stage_core::spec_base_stage_policy_witness_valid(
            inp.dir_mode,
            inp.file_mode,
            inp.out_idx,
            inp.staged_idx,
            inp.lean_path_entry_count,
            inp.raw_dir_leaked,
            inp.expected_module_count,
            inp.closure_blake3,
        )
}

/// Exact number of stack operands popped by `op`.
pub open spec fn spec_ast_op_pop(op: StmtAstOp) -> int {
    match op {
        StmtAstOp::Nop => 0,
        StmtAstOp::Sym(_) => 0,
        StmtAstOp::DynConst(_) => 0,
        StmtAstOp::DynStr(_) => 0,
        StmtAstOp::Slot(_) => 0,
        StmtAstOp::BVar(_) => 0,
        StmtAstOp::Nat(_) => 0,
        StmtAstOp::App(argc) => (argc as int) + 1,
        StmtAstOp::Bind(tag) => if tag == AST_BIND_LET { 3 } else { 2 },
        StmtAstOp::AndN(n) => n as int,
    }
}

/// Exact number of stack operands pushed by `op`.
pub open spec fn spec_ast_op_push(op: StmtAstOp) -> int {
    match op {
        StmtAstOp::Nop => 0,
        _ => 1,
    }
}

/// Single-step stack height transition for [`StmtAstOp`] (returns `None` on underflow/overflow).
pub open spec fn spec_ast_stack_step(depth: int, op: StmtAstOp) -> Option<int> {
    let pop = spec_ast_op_pop(op);
    let push = spec_ast_op_push(op);
    if depth < pop {
        None
    } else {
        let next = depth - pop + push;
        if next > STMT_MAX_AST_STACK as int {
            None
        } else {
            Some(next)
        }
    }
}

/// Recursive evaluation of stack height across `ops[0..len]`.
pub open spec fn spec_ast_ops_stack_height(ops: Seq<StmtAstOp>) -> Option<int>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Some(0)
    } else {
        match spec_ast_ops_stack_height(ops.subrange(0, ops.len() - 1)) {
            None => None,
            Some(d) => spec_ast_stack_step(d, ops[ops.len() - 1]),
        }
    }
}

/// Universal refutation: any empty or oversized (`> 256`) Lean identifier is rejected.
pub proof fn lemma_empty_or_oversized_lean_ident_rejected(s: Seq<u8>)
    requires
        s.len() == 0 || s.len() > STMT_MAX_IDENT_LEN as int,
    ensures
        !spec_valid_lean_ident(s),
{
}

/// Universal refutation: leading `.`, trailing `.`, or consecutive `..` in a Lean identifier is rejected.
pub proof fn lemma_dot_edge_or_double_dot_lean_ident_rejected(s: Seq<u8>)
    requires
        s.len() >= 1
            && (s[0] == 46u8
                || s[s.len() - 1] == 46u8
                || exists|i: int|
                    0 <= i < s.len() - 1 && #[trigger] s[i] == 46u8 && s[i + 1] == 46u8),
    ensures
        !spec_valid_lean_ident(s),
{
}

/// Universal refutation: any path separator (`/`, `\`), dot (`.`), or NUL byte in a module name
/// can NEVER pass [`spec_valid_module_name`].
pub proof fn lemma_path_traversal_module_name_rejected(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
        s[k] == 47u8 || s[k] == 92u8 || s[k] == 46u8 || s[k] == 0u8,
    ensures
        !spec_valid_module_name(s),
{
    if spec_valid_module_name(s) {
        assert(spec_is_ascii_ident_body(s[k]));
        assert(false);
    }
}

/// Universal refutation: `is_linked && CompanionProgEq` NEVER satisfies
/// [`spec_consumer_stmt_spec_valid`] and can NEVER mint [`VerifiedConsumerStmtSpecWitness`].
pub proof fn lemma_linked_companion_prog_eq_rejected(
    theorem_name: Seq<u8>,
    artifact_def_name: Seq<u8>,
    prog_def_name: Seq<u8>,
    entry_pre_def_name: Seq<u8>,
    nonvacuous_theorem_name: Seq<u8>,
    companion_theorem_name: Seq<u8>,
    caller_def_name: Seq<u8>,
    flags: ConsumerStmtSpecFlags,
)
    requires
        flags.is_linked && flags.prog_binding_mode == CoreProgBindingMode::CompanionProgEq,
    ensures
        !spec_consumer_stmt_spec_valid(
            theorem_name,
            artifact_def_name,
            prog_def_name,
            entry_pre_def_name,
            nonvacuous_theorem_name,
            companion_theorem_name,
            caller_def_name,
            flags,
        ),
{
}

/// Universal refutation: any linked consumer statement whose composed stack exceeds
/// `max_stack_bytes` NEVER satisfies [`spec_consumer_stmt_spec_valid`].
pub proof fn lemma_linked_stack_budget_exceeded_rejected(
    theorem_name: Seq<u8>,
    artifact_def_name: Seq<u8>,
    prog_def_name: Seq<u8>,
    entry_pre_def_name: Seq<u8>,
    nonvacuous_theorem_name: Seq<u8>,
    companion_theorem_name: Seq<u8>,
    caller_def_name: Seq<u8>,
    flags: ConsumerStmtSpecFlags,
)
    requires
        flags.is_linked && flags.composed_stack_bytes > flags.max_stack_bytes,
    ensures
        !spec_consumer_stmt_spec_valid(
            theorem_name,
            artifact_def_name,
            prog_def_name,
            entry_pre_def_name,
            nonvacuous_theorem_name,
            companion_theorem_name,
            caller_def_name,
            flags,
        ),
{
}

/// Universal refutation: `MemEqU8 (4)`, `StoreWorldCallee (7)`, and any unknown tag NEVER
/// satisfy [`spec_linked_callee_stmt_valid`] and can NEVER mint [`VerifiedLinkedCalleeStmtWitness`].
pub proof fn lemma_unsupported_callee_kind_rejected(callee_ident: Seq<u8>, tag: u8)
    requires
        tag == STMT_CALLEE_KIND_MEM_EQ_U8
            || tag == STMT_CALLEE_KIND_STORE_WORLD_CALLEE
            || !spec_supported_builtin_callee_kind(tag),
    ensures
        !spec_linked_callee_stmt_valid(callee_ident, tag),
{
}

/// Universal refutation: any manifest failing schema V1/V2 parity, toolchain/closure/cache-key/digest
/// pins, `0o500`/`0o400` permissions, or strict `[out_olean, staged_base]` `LEAN_PATH` order NEVER
/// satisfies [`spec_base_olean_manifest_witness_valid`].
pub proof fn lemma_manifest_policy_or_pin_violation_rejected(inp: BaseOleanManifestWitnessInput)
    requires
        !inp.lean_sha256_matches
            || !inp.libleanshared_sha256_matches
            || !inp.base_closure_matches
            || !inp.cache_key_matches
            || !inp.manifest_blake3_matches
            || inp.dir_mode != STAGE_DIR_MODE_SEALED
            || inp.file_mode != STAGE_FILE_MODE_SEALED
            || inp.out_idx != STAGE_OUT_OLEAN_IDX
            || inp.staged_idx != STAGE_STAGED_BASE_IDX
            || inp.lean_path_entry_count != STAGE_LEAN_PATH_ENTRIES
            || inp.raw_dir_leaked,
    ensures
        !spec_base_olean_manifest_witness_valid(inp),
{
}

/// Soundness extraction: a valid base `.olean` manifest witness guarantees all schema, pin,
/// digest, permission (`0o500`/`0o400`), and strict `LEAN_PATH` invariants simultaneously.
pub proof fn lemma_manifest_valid_implies_all_invariants(inp: BaseOleanManifestWitnessInput)
    requires
        spec_base_olean_manifest_witness_valid(inp),
    ensures
        inp.sha256_map_len == inp.expected_module_count,
        inp.expected_module_count >= 1usize,
        inp.expected_module_count <= BASE_STAGE_MAX_MODULES,
        inp.lean_sha256_matches,
        inp.libleanshared_sha256_matches,
        inp.base_closure_matches,
        inp.cache_key_matches,
        inp.manifest_blake3_matches,
        inp.dir_mode == STAGE_DIR_MODE_SEALED,
        inp.file_mode == STAGE_FILE_MODE_SEALED,
        inp.out_idx == STAGE_OUT_OLEAN_IDX,
        inp.staged_idx == STAGE_STAGED_BASE_IDX,
        inp.lean_path_entry_count == STAGE_LEAN_PATH_ENTRIES,
        !inp.raw_dir_leaked,
{
}

} // verus!

// ============================================================================
// Verus-Verified Executable Validators & Witness Minters
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_is_ascii_ident_start(b),
))]
#[inline]
const fn is_ascii_ident_start(b: u8) -> bool {
    (b >= 65u8 && b <= 90u8) || (b >= 97u8 && b <= 122u8) || b == 95u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_is_ascii_ident_body(b),
))]
#[inline]
const fn is_ascii_ident_body(b: u8) -> bool {
    is_ascii_ident_start(b) || (b >= 48u8 && b <= 57u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_valid_lean_ident_byte(b),
))]
#[inline]
const fn is_valid_lean_ident_byte(b: u8) -> bool {
    is_ascii_ident_body(b) || b == 46u8
}

/// Verus-verified canonical Lean identifier validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF `bytes` is a non-empty bounded
/// (`1..=256`) ASCII `[A-Za-z0-9_.]` identifier with no leading `.`, no trailing `.`, and
/// no consecutive `..`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_valid_lean_ident(bytes@),
        match res {
            Ok(()) => spec_valid_lean_ident(bytes@),
            Err(e) => e == StmtStageCoreError::InvalidIdentifier && !spec_valid_lean_ident(bytes@),
        },
))]
pub fn validate_lean_identifier(bytes: &[u8]) -> Result<(), StmtStageCoreError> {
    let n = bytes.len();
    if n == 0usize || n > STMT_MAX_IDENT_LEN {
        return Err(StmtStageCoreError::InvalidIdentifier);
    }
    if bytes[0] == 46u8 || bytes[n - 1usize] == 46u8 {
        return Err(StmtStageCoreError::InvalidIdentifier);
    }
    let mut i: usize = 0usize;
    let mut prev_dot: bool = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bytes@.len(),
            1usize <= n <= STMT_MAX_IDENT_LEN,
            bytes@[0] != 46u8,
            bytes@[n - 1] != 46u8,
            0usize <= i <= n,
            prev_dot <==> (i > 0usize && bytes@[i as int - 1] == 46u8),
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_valid_lean_ident_byte(bytes@[k]),
            forall|k: int|
                #![trigger bytes@[k]]
                0 <= k < (i as int) - 1 ==> !(bytes@[k] == 46u8 && bytes@[k + 1] == 46u8),
        decreases n - i,
    ))]
    while i < n {
        let b = bytes[i];
        if !is_valid_lean_ident_byte(b) {
            return Err(StmtStageCoreError::InvalidIdentifier);
        }
        let is_dot = b == 46u8;
        if prev_dot && is_dot {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p: int = (i as int) - 1;
                assert(0 <= p < (bytes@.len() - 1) && bytes@[p] == 46u8 && bytes@[p + 1] == 46u8);
            }
            return Err(StmtStageCoreError::InvalidIdentifier);
        }
        prev_dot = is_dot;
        i = i + 1usize;
    }
    Ok(())
}

/// Verus-verified base `.olean` module-name path-traversal validator.
///
/// Proves bidirectionally that `Ok(())` is returned IFF `bytes` is a non-empty bounded
/// (`1..=128`) ASCII `[A-Za-z_][A-Za-z0-9_]*` module stem (rejecting `/`, `\`, `.`, `..`, NUL).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_valid_module_name(bytes@),
        match res {
            Ok(()) => spec_valid_module_name(bytes@),
            Err(e) => e == StmtStageCoreError::InvalidModuleName && !spec_valid_module_name(bytes@),
        },
))]
pub fn validate_base_olean_module_name(bytes: &[u8]) -> Result<(), StmtStageCoreError> {
    let n = bytes.len();
    if n == 0usize || n > STAGE_MAX_MODULE_NAME_LEN {
        return Err(StmtStageCoreError::InvalidModuleName);
    }
    if !is_ascii_ident_start(bytes[0]) {
        return Err(StmtStageCoreError::InvalidModuleName);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bytes@.len(),
            1usize <= n <= STAGE_MAX_MODULE_NAME_LEN,
            spec_is_ascii_ident_start(bytes@[0]),
            0usize <= i <= n,
            forall|k: int| 0 <= k < i as int ==> #[trigger] spec_is_ascii_ident_body(bytes@[k]),
        decreases n - i,
    ))]
    while i < n {
        if !is_ascii_ident_body(bytes[i]) {
            return Err(StmtStageCoreError::InvalidModuleName);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Map `OptBStmtCoreError` into `StmtStageCoreError`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (err == OptBStmtCoreError::RegAllocLinkedQuarantined)
            ==> res == StmtStageCoreError::RegAllocLinkedQuarantined,
        (err == OptBStmtCoreError::LinkedCompanionForbidden)
            ==> res == StmtStageCoreError::LinkedCompanionForbidden,
        (err == OptBStmtCoreError::LinkedContractMismatch)
            ==> res == StmtStageCoreError::LinkedContractMismatch,
        (err == OptBStmtCoreError::LinkedCalleeSubstitution)
            ==> res == StmtStageCoreError::LinkedCalleeSubstitution,
        (err == OptBStmtCoreError::LinkedStackBudgetExceeded)
            ==> res == StmtStageCoreError::LinkedStackBudgetExceeded,
))]
pub const fn map_optb_stmt_core_error(err: OptBStmtCoreError) -> StmtStageCoreError {
    match err {
        OptBStmtCoreError::LinkedCompanionForbidden => StmtStageCoreError::LinkedCompanionForbidden,
        OptBStmtCoreError::LinkedContractMismatch => StmtStageCoreError::LinkedContractMismatch,
        OptBStmtCoreError::LinkedCalleeSubstitution => StmtStageCoreError::LinkedCalleeSubstitution,
        OptBStmtCoreError::LinkedStackBudgetExceeded => {
            StmtStageCoreError::LinkedStackBudgetExceeded
        }
        OptBStmtCoreError::RegAllocLinkedQuarantined => {
            StmtStageCoreError::RegAllocLinkedQuarantined
        }
        OptBStmtCoreError::DagCycleDetected => StmtStageCoreError::CalleeGraphCycle,
        _ => StmtStageCoreError::InvalidIdentifier,
    }
}

/// Map `BaseOleanStageCoreError` into `StmtStageCoreError`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_base_olean_stage_core_error(err: BaseOleanStageCoreError) -> StmtStageCoreError {
    match err {
        BaseOleanStageCoreError::InvalidManifestSchema => StmtStageCoreError::InvalidManifestSchema,
        BaseOleanStageCoreError::ModuleCountMismatch => StmtStageCoreError::ModuleCountMismatch,
        BaseOleanStageCoreError::ToolchainMismatch => StmtStageCoreError::ToolchainMismatch,
        BaseOleanStageCoreError::ClosureMismatch => StmtStageCoreError::ClosureMismatch,
        BaseOleanStageCoreError::CacheKeyMismatch => StmtStageCoreError::CacheKeyMismatch,
        BaseOleanStageCoreError::ManifestDigestMismatch => {
            StmtStageCoreError::ManifestDigestMismatch
        }
        BaseOleanStageCoreError::RawOleanDirForbidden => StmtStageCoreError::RawOleanDirLeaked,
        BaseOleanStageCoreError::EmptyLeanPath | BaseOleanStageCoreError::InvalidLeanPathOrder => {
            StmtStageCoreError::InvalidLeanPathOrder
        }
        _ => StmtStageCoreError::InvalidModuleName,
    }
}

/// Unconditional fail-closed guard quarantining `RegAllocLinked` Option B statements.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == Err(StmtStageCoreError::RegAllocLinkedQuarantined),
))]
pub const fn verify_regalloc_linked_quarantined() -> Result<(), StmtStageCoreError> {
    match validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked) {
        Ok(()) => Err(StmtStageCoreError::RegAllocLinkedQuarantined),
        Err(e) => Err(map_optb_stmt_core_error(e)),
    }
}

/// Verus-verified consumer-owned Option B statement specification witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedConsumerStmtSpecWitness)` is returned IFF
/// [`spec_consumer_stmt_spec_valid`] holds across all required Lean identifiers,
/// progression mode (`is_linked && CompanionProgEq` strictly refused), linked SSA/image
/// parity, stack budget (`composed_stack_bytes <= max_stack_bytes`), and caller/artifact
/// aliasing rules.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_consumer_stmt_spec_valid(
            theorem_name@,
            artifact_def_name@,
            prog_def_name@,
            entry_pre_def_name@,
            nonvacuous_theorem_name@,
            companion_theorem_name@,
            caller_def_name@,
            *flags,
        ),
        match res {
            Ok(w) => {
                spec_stmt_spec_witness_artifact_len(w) == flags.artifact_len
                    && spec_stmt_spec_witness_max_stack_bytes(w) == flags.max_stack_bytes
                    && spec_stmt_spec_witness_is_chunked(w) == flags.is_chunked
                    && spec_stmt_spec_witness_is_linked(w) == flags.is_linked
                    && spec_stmt_spec_witness_uses_companion_prog_eq(w)
                        == (flags.prog_binding_mode == CoreProgBindingMode::CompanionProgEq)
                    && spec_stmt_spec_witness_is_spec_verified(w) == flags.has_behavioral_spec
                    && spec_stmt_spec_witness_requires_caller_def(w)
                        == (flags.is_linked && !flags.caller_equals_artifact_def)
            },
            Err(_) => !spec_consumer_stmt_spec_valid(
                theorem_name@,
                artifact_def_name@,
                prog_def_name@,
                entry_pre_def_name@,
                nonvacuous_theorem_name@,
                companion_theorem_name@,
                caller_def_name@,
                *flags,
            ),
        },
))]
pub fn verify_consumer_stmt_spec_witness(
    theorem_name: &[u8],
    artifact_def_name: &[u8],
    prog_def_name: &[u8],
    entry_pre_def_name: &[u8],
    nonvacuous_theorem_name: &[u8],
    companion_theorem_name: &[u8],
    caller_def_name: &[u8],
    flags: &ConsumerStmtSpecFlags,
) -> Result<VerifiedConsumerStmtSpecWitness, StmtStageCoreError> {
    let ConsumerStmtSpecFlags {
        artifact_len,
        max_stack_bytes,
        is_chunked,
        prog_binding_mode,
        is_linked,
        caller_equals_artifact_def,
        direct_callee_count,
        caller_ssa_matches,
        linked_image_matches,
        caller_code_matches_artifact,
        composed_stack_bytes,
        has_behavioral_spec,
    } = *flags;

    let thm_ok = validate_lean_identifier(theorem_name).is_ok();
    let art_ok = validate_lean_identifier(artifact_def_name).is_ok();
    let prog_ok = validate_lean_identifier(prog_def_name).is_ok();
    let pre_ok = validate_lean_identifier(entry_pre_def_name).is_ok();
    let nv_ok = validate_lean_identifier(nonvacuous_theorem_name).is_ok();
    let comp_ok = validate_lean_identifier(companion_theorem_name).is_ok();
    let caller_ok = validate_lean_identifier(caller_def_name).is_ok();

    let core_in = CoreStatementBindingInput {
        theorem_name_nonempty: thm_ok,
        artifact_def_name_nonempty: art_ok,
        prog_def_name_nonempty: prog_ok,
        entry_pre_def_name_nonempty: pre_ok,
        nonvacuous_theorem_name_nonempty: nv_ok,
        prog_binding_mode,
        companion_theorem_name_nonempty: comp_ok,
        is_linked,
        caller_def_name_nonempty: caller_ok,
        caller_equals_artifact_def,
        direct_callees_empty: direct_callee_count == 0usize,
        caller_ssa_matches,
        linked_image_matches,
        caller_code_matches_artifact,
        composed_stack_bytes,
        max_stack_bytes,
        has_behavioral_spec,
    };

    let verdict = match validate_consumer_statement_binding(&core_in) {
        Ok(v) => v,
        Err(e) => return Err(map_optb_stmt_core_error(e)),
    };

    if is_linked && direct_callee_count > STMT_MAX_DIRECT_CALLEES {
        return Err(StmtStageCoreError::TooManyDirectCallees);
    }

    Ok(VerifiedConsumerStmtSpecWitness {
        artifact_len,
        max_stack_bytes,
        is_chunked,
        is_linked,
        uses_companion_prog_eq: verdict.uses_companion_prog_eq,
        is_spec_verified: verdict.is_spec_verified,
        requires_caller_def: verdict.requires_caller_def,
    })
}

/// Verus-verified linked-callee statement witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedLinkedCalleeStmtWitness)` is returned IFF
/// `callee_ident` is a valid canonical Lean identifier AND `callee_kind_tag` is one of the
/// 5 supported Option B built-in callee kinds (`{1, 2, 3, 5, 6}`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_linked_callee_stmt_valid(callee_ident@, callee_kind_tag),
        match res {
            Ok(w) => {
                spec_linked_callee_witness_kind_tag(w) == callee_kind_tag
                    && spec_linked_callee_witness_target_offset(w) == target_offset
                    && spec_linked_callee_witness_placed_bytes_len(w) == placed_bytes_len
                    && spec_linked_callee_witness_needs_sound_companion(w)
                        == spec_callee_needs_sound_companion(callee_kind_tag)
            },
            Err(e) => {
                !spec_linked_callee_stmt_valid(callee_ident@, callee_kind_tag)
                    && (callee_kind_tag == STMT_CALLEE_KIND_STORE_WORLD_CALLEE
                        && spec_valid_lean_ident(callee_ident@)
                        ==> e == StmtStageCoreError::StoreWorldCalleeMetadataRequired)
                    && (callee_kind_tag == STMT_CALLEE_KIND_MEM_EQ_U8
                        && spec_valid_lean_ident(callee_ident@)
                        ==> e == StmtStageCoreError::UnsupportedCalleeKind)
            },
        },
))]
pub fn verify_linked_callee_stmt_witness(
    callee_ident: &[u8],
    callee_kind_tag: u8,
    target_offset: u64,
    placed_bytes_len: usize,
) -> Result<VerifiedLinkedCalleeStmtWitness, StmtStageCoreError> {
    if let Err(e) = validate_lean_identifier(callee_ident) {
        return Err(e);
    }
    let needs_sound_companion = if callee_kind_tag == STMT_CALLEE_KIND_FNV1A_HASH_U8
        || callee_kind_tag == STMT_CALLEE_KIND_RFC1071_CKSUM_U8
        || callee_kind_tag == STMT_CALLEE_KIND_BYTES_EQ_AVX512
        || callee_kind_tag == STMT_CALLEE_KIND_RESP_INDEX_LF_AVX512
    {
        false
    } else if callee_kind_tag == STMT_CALLEE_KIND_RESP_CTRL_SCAN_AVX2 {
        true
    } else if callee_kind_tag == STMT_CALLEE_KIND_STORE_WORLD_CALLEE {
        return Err(StmtStageCoreError::StoreWorldCalleeMetadataRequired);
    } else {
        return Err(StmtStageCoreError::UnsupportedCalleeKind);
    };

    Ok(VerifiedLinkedCalleeStmtWitness {
        callee_kind_tag,
        target_offset,
        placed_bytes_len,
        needs_sound_companion,
    })
}

/// Verus-verified acyclic linked-callee binding table check (delegates to topological-rank
/// proof in [`crate::optb_stmt_core::validate_optb_dag_acyclic`]).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(rank_buf)@.len() == old(rank_buf)@.len(),
        res.is_ok() ==> crate::optb_stmt_core::spec_optb_topological_rank_valid(
            num_nodes as int,
            edge_from@,
            edge_to@,
            final(rank_buf)@,
        ),
))]
pub fn verify_linked_callee_table_acyclic(
    num_nodes: usize,
    edge_from: &[usize],
    edge_to: &[usize],
    rank_buf: &mut [usize],
) -> Result<(), StmtStageCoreError> {
    match validate_optb_dag_acyclic(num_nodes, edge_from, edge_to, rank_buf) {
        Ok(()) => Ok(()),
        Err(e) => Err(map_optb_stmt_core_error(e)),
    }
}

/// Verus-verified base `.olean` stage manifest & staging policy witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedBaseOleanManifestWitness)` is minted IFF
/// [`spec_base_olean_manifest_witness_valid`] holds across schema V1/V2, module count,
/// toolchain SHA-256 pins, closure BLAKE3 pin, cache key, manifest BLAKE3 digest,
/// `0o500`/`0o400` permissions, strict `[out_olean, staged_base]` `LEAN_PATH`, and
/// non-zero 32-byte closure digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_base_olean_manifest_witness_valid(*inp),
        match res {
            Ok(w) => {
                spec_base_olean_manifest_witness_valid(*inp)
                    && spec_manifest_witness_module_count(w) == inp.expected_module_count
                    && spec_manifest_witness_dir_mode(w) == STAGE_DIR_MODE_SEALED
                    && spec_manifest_witness_file_mode(w) == STAGE_FILE_MODE_SEALED
                    && spec_manifest_witness_lean_path_verified(w)
                    && spec_manifest_witness_manifest_digest_verified(w)
                    && (spec_manifest_witness_schema_version_tag(w) == STAGE_MANIFEST_SCHEMA_V2_TAG
                        <==> inp.is_schema_v2)
            },
            Err(_) => !spec_base_olean_manifest_witness_valid(*inp),
        },
))]
pub fn verify_base_olean_manifest_witness(
    inp: &BaseOleanManifestWitnessInput,
) -> Result<VerifiedBaseOleanManifestWitness, StmtStageCoreError> {
    let BaseOleanManifestWitnessInput {
        is_schema_v1,
        is_schema_v2,
        has_blake3_map,
        expected_module_count,
        sha256_map_len,
        blake3_map_len,
        lean_sha256_matches,
        libleanshared_sha256_matches,
        base_closure_matches,
        cache_key_matches,
        manifest_blake3_matches,
        dir_mode,
        file_mode,
        out_idx,
        staged_idx,
        lean_path_entry_count,
        raw_dir_leaked,
        closure_blake3,
    } = *inp;

    let schema_version_tag = if is_schema_v2
        && !is_schema_v1
        && has_blake3_map
        && blake3_map_len == expected_module_count
    {
        STAGE_MANIFEST_SCHEMA_V2_TAG
    } else if is_schema_v1 && !is_schema_v2 && !has_blake3_map {
        STAGE_MANIFEST_SCHEMA_V1_TAG
    } else {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    };

    if sha256_map_len != expected_module_count {
        return Err(StmtStageCoreError::ModuleCountMismatch);
    }
    if !lean_sha256_matches || !libleanshared_sha256_matches {
        return Err(StmtStageCoreError::ToolchainMismatch);
    }
    if !base_closure_matches {
        return Err(StmtStageCoreError::ClosureMismatch);
    }
    if !cache_key_matches {
        return Err(StmtStageCoreError::CacheKeyMismatch);
    }
    if !manifest_blake3_matches {
        return Err(StmtStageCoreError::ManifestDigestMismatch);
    }

    let policy = match verify_base_stage_policy_witness(
        dir_mode,
        file_mode,
        out_idx,
        staged_idx,
        lean_path_entry_count,
        raw_dir_leaked,
        expected_module_count,
        closure_blake3,
    ) {
        Ok(w) => w,
        Err(code) => {
            if code == crate::option_b_base_stage_core::ERR_BASE_STAGE_BAD_DIR_MODE {
                return Err(StmtStageCoreError::InvalidStageDirMode);
            }
            if code == crate::option_b_base_stage_core::ERR_BASE_STAGE_BAD_FILE_MODE {
                return Err(StmtStageCoreError::InvalidStageFileMode);
            }
            if code == crate::option_b_base_stage_core::ERR_BASE_STAGE_RAW_DIR_LEAKED {
                return Err(StmtStageCoreError::RawOleanDirLeaked);
            }
            if code == crate::option_b_base_stage_core::ERR_BASE_STAGE_ZERO_CLOSURE_DIGEST {
                return Err(StmtStageCoreError::ZeroClosureDigest);
            }
            if code == crate::option_b_base_stage_core::ERR_BASE_STAGE_ZERO_MODULES
                || code == crate::option_b_base_stage_core::ERR_BASE_STAGE_TOO_MANY_MODULES
            {
                return Err(StmtStageCoreError::ModuleCountMismatch);
            }
            return Err(StmtStageCoreError::InvalidLeanPathOrder);
        }
    };

    Ok(VerifiedBaseOleanManifestWitness {
        schema_version_tag,
        module_count: policy.module_count(),
        dir_mode: policy.dir_mode(),
        file_mode: policy.file_mode(),
        lean_path_verified: true,
        manifest_digest_verified: true,
    })
}

/// Map [`BaseOleanStageCoreError`] onto [`StmtStageCoreError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_stage_meta_err(err: BaseOleanStageCoreError) -> StmtStageCoreError {
    match err {
        BaseOleanStageCoreError::SymlinkForbidden => StmtStageCoreError::SymlinkForbidden,
        _ => StmtStageCoreError::StageIo,
    }
}

/// Verus-verified file metadata audit for a staged `.olean` file, mapping directly to
/// [`StmtStageCoreError`] (`SymlinkForbidden` vs `StageIo`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hardlink_ok) => {
                !is_symlink
                    && is_regular_file
                    && file_len <= STAGE_MAX_OLEAN_BYTES
                    && (hardlink_ok <==> (mode_bits & 0o777u32) == STAGE_FILE_MODE_SEALED)
            },
            Err(StmtStageCoreError::SymlinkForbidden) => is_symlink,
            Err(StmtStageCoreError::StageIo) => !is_symlink && (!is_regular_file || file_len > STAGE_MAX_OLEAN_BYTES),
            Err(_) => false,
        },
))]
pub fn audit_stage_file_meta_checked(
    is_symlink: bool,
    is_regular_file: bool,
    mode_bits: u32,
    file_len: u64,
) -> Result<bool, StmtStageCoreError> {
    match audit_stage_file_metadata(
        is_symlink,
        is_regular_file,
        mode_bits,
        file_len,
        STAGE_MAX_OLEAN_BYTES,
    ) {
        Ok(hl) => Ok(hl),
        Err(BaseOleanStageCoreError::SymlinkForbidden) => Err(StmtStageCoreError::SymlinkForbidden),
        Err(_) => Err(StmtStageCoreError::StageIo),
    }
}

/// Resolve raw 32-byte pinned source closure digest by closed closure tag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn closure_pinned_bytes_by_tag(tag: u8) -> [u8; 32] {
    match tag {
        STAGE_CLOSURE_STORE_WORLD_TAG => PINNED_STAGE_SOURCE_CLOSURE_STORE_WORLD_BYTES,
        STAGE_CLOSURE_STORE_WORLD_RFC8439_TAG => {
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439_BYTES
        }
        _ => PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS_BYTES,
    }
}

/// Verus-verified cold-build source-closure parity, policy & `LEAN_PATH` check,
/// returning the verified `0o500` dir mode.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(dm) => dm == STAGE_DIR_MODE_SEALED,
            Err(_) => true,
        },
))]
pub fn verify_stage_cold_build_policy(
    closure_tag: u8,
    actual_closure_blake3: [u8; 32],
) -> Result<u32, StmtStageCoreError> {
    let expected = closure_pinned_bytes_by_tag(closure_tag);
    if !bytes_eq_slice(&actual_closure_blake3, &expected) {
        return Err(StmtStageCoreError::SourceClosureMismatch);
    }
    let module_count = closure_mod_count(closure_tag);
    let w = match verify_base_stage_policy_witness(
        STAGE_DIR_MODE_SEALED,
        STAGE_FILE_MODE_SEALED,
        STAGE_OUT_OLEAN_IDX,
        STAGE_STAGED_BASE_IDX,
        STAGE_LEAN_PATH_ENTRIES,
        false,
        module_count,
        actual_closure_blake3,
    ) {
        Ok(w) => w,
        Err(_) => return Err(StmtStageCoreError::InvalidStageDirMode),
    };
    let lp = [LeanPathEntryKind::OutOleanDir];
    if let Err(_) = validate_staged_lean_path_order(&lp) {
        return Err(StmtStageCoreError::InvalidLeanPathOrder);
    }
    Ok(w.dir_mode())
}

// ============================================================================
// Stack-Safe Lean AST Bytecode Verifier & Template Emitters
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res as int == spec_ast_op_pop(op),
))]
#[inline]
const fn ast_op_pop(op: StmtAstOp) -> usize {
    match op {
        StmtAstOp::Nop => 0usize,
        StmtAstOp::Sym(_) => 0usize,
        StmtAstOp::DynConst(_) => 0usize,
        StmtAstOp::DynStr(_) => 0usize,
        StmtAstOp::Slot(_) => 0usize,
        StmtAstOp::BVar(_) => 0usize,
        StmtAstOp::Nat(_) => 0usize,
        StmtAstOp::App(argc) => (argc as usize) + 1usize,
        StmtAstOp::Bind(tag) => {
            if tag == AST_BIND_LET {
                3usize
            } else {
                2usize
            }
        }
        StmtAstOp::AndN(n) => n as usize,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res as int == spec_ast_op_push(op),
))]
#[inline]
const fn ast_op_push(op: StmtAstOp) -> usize {
    match op {
        StmtAstOp::Nop => 0usize,
        _ => 1usize,
    }
}

/// Verus-verified stack safety verifier for a [`StmtAstOp`] instruction slice.
///
/// Proves that executing `ops` from an empty stack never underflows, never exceeds
/// `STMT_MAX_AST_STACK (48)`, and terminates with exact final stack height `== 1`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_ast_ops_stack_height(ops@) == Some(1int),
        match res {
            Ok(peak) => peak <= STMT_MAX_AST_STACK && spec_ast_ops_stack_height(ops@) == Some(1int),
            Err(_) => spec_ast_ops_stack_height(ops@) != Some(1int),
        },
))]
pub fn verify_ast_ops_stack_safe(ops: &[StmtAstOp]) -> Result<usize, StmtStageCoreError> {
    let n = ops.len();
    let mut depth: usize = 0usize;
    let mut peak: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == ops@.len(),
            0usize <= i <= n,
            depth <= peak,
            peak <= STMT_MAX_AST_STACK,
            spec_ast_ops_stack_height(ops@.subrange(0, i as int)) == Some(depth as int),
        decreases n - i,
    ))]
    while i < n {
        let op = ops[i];
        let pop = ast_op_pop(op);
        let push = ast_op_push(op);
        #[cfg(verus_keep_ghost)]
        proof! {
            let next_pref = ops@.subrange(0, (i as int) + 1);
            assert(next_pref.subrange(0, i as int) =~= ops@.subrange(0, i as int));
            assert(next_pref[i as int] == op);
        }
        if depth < pop {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_none_propagates(ops@, (i as int) + 1);
            }
            return Err(StmtStageCoreError::AstStackUnderflow);
        }
        let next = (depth - pop) + push;
        if next > STMT_MAX_AST_STACK {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_none_propagates(ops@, (i as int) + 1);
            }
            return Err(StmtStageCoreError::AstStackOverflow);
        }
        depth = next;
        if depth > peak {
            peak = depth;
        }
        i = i + 1usize;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ops@.subrange(0, n as int) =~= ops@);
    }
    if depth != 1usize {
        return Err(StmtStageCoreError::AstFinalStackInvalid);
    }
    Ok(peak)
}

#[cfg(verus_keep_ghost)]
verus! {

proof fn lemma_none_propagates(ops: Seq<StmtAstOp>, k: int)
    requires
        0 <= k <= ops.len(),
        spec_ast_ops_stack_height(ops.subrange(0, k)).is_none(),
    ensures
        spec_ast_ops_stack_height(ops).is_none(),
    decreases ops.len() - k,
{
    if k == ops.len() {
        assert(ops.subrange(0, k) =~= ops);
    } else {
        let next_pref = ops.subrange(0, k + 1);
        assert(next_pref.subrange(0, k) =~= ops.subrange(0, k));
        assert(spec_ast_ops_stack_height(next_pref).is_none());
        lemma_none_propagates(ops, k + 1);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_op(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    op: StmtAstOp,
) -> Result<(), StmtStageCoreError> {
    if *pos >= out.len() {
        return Err(StmtStageCoreError::AstBufferTooSmall);
    }
    out[*pos] = op;
    *pos = *pos + 1usize;
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_slice(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    ops: &[StmtAstOp],
) -> Result<(), StmtStageCoreError> {
    let n = ops.len();
    let rem = out.len() - *pos;
    if n > rem {
        return Err(StmtStageCoreError::AstBufferTooSmall);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == ops@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
            n - i <= out@.len() - *pos,
        decreases n - i,
    ))]
    while i < n {
        out[*pos] = ops[i];
        *pos = *pos + 1usize;
        i = i + 1usize;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ec0(out: &mut [StmtAstOp], pos: &mut usize, ri: u64) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_HMOD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_INST_HMOD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT_INST_MOD),
            StmtAstOp::App(2u8),
            StmtAstOp::Sym(SYM_BITVEC_TO_NAT),
            StmtAstOp::Nat(64u64),
            StmtAstOp::Sym(SYM_INIT_RSP0),
            StmtAstOp::BVar(ri),
            StmtAstOp::App(1u8),
            StmtAstOp::App(2u8),
            StmtAstOp::Nat(16u64),
            StmtAstOp::App(6u8),
            StmtAstOp::Nat(8u64),
            StmtAstOp::App(3u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ec1(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    si: u64,
    st_op: StmtAstOp,
    m: u64,
) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_STACK_MEM_DISJOINT),
            StmtAstOp::Sym(SYM_INIT_RSP0),
            StmtAstOp::BVar(si),
            StmtAstOp::App(1u8),
            st_op,
            StmtAstOp::Sym(SYM_INIT_READABLE),
            StmtAstOp::BVar(si),
            StmtAstOp::App(1u8),
            StmtAstOp::BVar(m),
            StmtAstOp::App(4u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ec2(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    pre_dyn_idx: u8,
    ei: u64,
    em: u64,
) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_SW_ENTRY_PRE_SAT),
            StmtAstOp::DynConst(pre_dyn_idx),
            StmtAstOp::BVar(ei),
            StmtAstOp::BVar(em),
            StmtAstOp::App(3u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ret_ty(out: &mut [StmtAstOp], pos: &mut usize) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_MEM),
            StmtAstOp::App(2u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_mr_list(out: &mut [StmtAstOp], pos: &mut usize) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST),
            StmtAstOp::Sym(SYM_MEM_RANGE),
            StmtAstOp::App(1u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_chunk_arg(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    is_chunked: bool,
    dyn_idx: u8,
) -> Result<(), StmtStageCoreError> {
    if is_chunked {
        push_op(out, pos, StmtAstOp::DynConst(dyn_idx))
    } else {
        push_slice(
            out,
            pos,
            &[
                StmtAstOp::Sym(SYM_LIST_CONS),
                StmtAstOp::Sym(SYM_LIST),
                StmtAstOp::Sym(SYM_UINT8),
                StmtAstOp::App(1u8),
                StmtAstOp::DynConst(dyn_idx),
                StmtAstOp::Sym(SYM_LIST_NIL),
                StmtAstOp::Sym(SYM_LIST),
                StmtAstOp::Sym(SYM_UINT8),
                StmtAstOp::App(1u8),
                StmtAstOp::App(1u8),
                StmtAstOp::App(3u8),
            ],
        )
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_bnd(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    bnd_sym: u8,
    step_bv: u64,
    id_bv: u64,
) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LE),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_INST_LE_NAT),
            StmtAstOp::BVar(step_bv),
            StmtAstOp::Sym(bnd_sym),
            StmtAstOp::DynConst(0u8),
            StmtAstOp::Slot(1u8),
            StmtAstOp::BVar(id_bv),
            StmtAstOp::App(3u8),
            StmtAstOp::App(4u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_callee_reg_eq(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    call_sym: u8,
    init_sym: u8,
    id_bv: u64,
) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(call_sym),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(init_sym),
            StmtAstOp::BVar(id_bv),
            StmtAstOp::App(1u8),
            StmtAstOp::App(3u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn emit_sw_header_part1(
    is_chunked: bool,
    max_stack: u64,
    out: &mut [StmtAstOp],
    pos: &mut usize,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_BOOL),
            StmtAstOp::Sym(SYM_VALIDATE_SW_LINKED),
            StmtAstOp::DynConst(0u8),
            StmtAstOp::Slot(0u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_chunk_arg(out, pos, is_chunked, 2u8) {
        return Err(e);
    }
    if let Err(e) = push_chunk_arg(out, pos, is_chunked, 3u8) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::App(4u8),
            StmtAstOp::Sym(SYM_BOOL_TRUE),
            StmtAstOp::App(3u8),
            StmtAstOp::Sym(SYM_INIT_STATE),
            StmtAstOp::Sym(SYM_LIST),
            StmtAstOp::Sym(SYM_MEM_RANGE),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_MEM),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_ec0(out, pos, 3u64) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LE),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_INST_LE_NAT),
            StmtAstOp::Nat(max_stack),
            StmtAstOp::BVar(2u64),
            StmtAstOp::App(4u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_ec1(out, pos, 5u64, StmtAstOp::BVar(3u64), 4u64) {
        return Err(e);
    }
    push_ec2(out, pos, 1u8, 6u64, 5u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn emit_sw_header_part2(
    is_linked: bool,
    out: &mut [StmtAstOp],
    pos: &mut usize,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = push_ret_ty(out, pos) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EVAL_SW_PROG),
            StmtAstOp::DynConst(0u8),
            StmtAstOp::Slot(1u8),
            StmtAstOp::Sym(SYM_INIT_RDI),
            StmtAstOp::BVar(7u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_INIT_RSI),
            StmtAstOp::BVar(7u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_INIT_RDX),
            StmtAstOp::BVar(7u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_INIT_RCX),
            StmtAstOp::BVar(7u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_INIT_MEM0),
            StmtAstOp::BVar(7u64),
            StmtAstOp::App(1u8),
            StmtAstOp::App(7u8),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_CALLER_SAVED_HAVOC),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Sym(SYM_NAT),
        ],
    ) {
        return Err(e);
    }
    if is_linked {
        if let Err(e) = push_op(out, pos, StmtAstOp::Sym(SYM_NAT)) {
            return Err(e);
        }
    }
    push_op(out, pos, StmtAstOp::Sym(SYM_CALL_STATE))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn emit_sw_header_ops(
    is_chunked: bool,
    is_linked: bool,
    max_stack: u64,
    out: &mut [StmtAstOp],
    pos: &mut usize,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = emit_sw_header_part1(is_chunked, max_stack, out, pos) {
        return Err(e);
    }
    emit_sw_header_part2(is_linked, out, pos)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
        d <= 1u64,
        id == 11u64 + d,
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn emit_sw_exec_and_mem_ops(
    is_chunked: bool,
    is_linked: bool,
    d: u64,
    id: u64,
    out: &mut [StmtAstOp],
    pos: &mut usize,
) -> Result<(), StmtStageCoreError> {
    let exec_sym = if is_linked {
        SYM_EXEC_SW_LINKED_WITH_RES
    } else {
        SYM_EXEC_SW_LINKED
    };
    if let Err(e) = push_op(out, pos, StmtAstOp::Sym(exec_sym)) {
        return Err(e);
    }
    if is_chunked {
        if let Err(e) = push_slice(
            out,
            pos,
            &[
                StmtAstOp::Sym(SYM_LIST_FLATTEN),
                StmtAstOp::Sym(SYM_UINT8),
                StmtAstOp::DynConst(3u8),
                StmtAstOp::App(2u8),
            ],
        ) {
            return Err(e);
        }
    } else if let Err(e) = push_op(out, pos, StmtAstOp::DynConst(3u8)) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Slot(0u8),
            StmtAstOp::BVar(2u64 + d),
            StmtAstOp::BVar(1u64 + d),
        ],
    ) {
        return Err(e);
    }
    if is_linked {
        if let Err(e) = push_op(out, pos, StmtAstOp::BVar(1u64)) {
            return Err(e);
        }
    }
    let exec_argc = if is_linked { 7u8 } else { 6u8 };
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_INIT_CALL_LINK_STATE),
            StmtAstOp::BVar(id),
            StmtAstOp::BVar(10u64 + d),
            StmtAstOp::BVar(9u64 + d),
            StmtAstOp::BVar(8u64 + d),
            StmtAstOp::App(4u8),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(exec_argc),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_bnd(out, pos, SYM_SW_STEP_BOUND, 1u64 + d, id) {
        return Err(e);
    }
    if is_linked {
        if let Err(e) = push_bnd(out, pos, SYM_SW_INCLUSIVE_STEP_BOUND, 1u64, id) {
            return Err(e);
        }
    }
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_BOOL),
            StmtAstOp::Sym(SYM_CALL_HALTED),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BOOL_TRUE),
            StmtAstOp::App(3u8),
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_CALL_RAX),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_PROD_FST),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_MEM),
            StmtAstOp::BVar(3u64 + d),
            StmtAstOp::App(3u8),
            StmtAstOp::App(3u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_UINT8),
            StmtAstOp::Sym(SYM_CALL_MEM),
            StmtAstOp::BVar(1u64),
            StmtAstOp::App(1u8),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_PROD_SND),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_MEM),
            StmtAstOp::BVar(4u64 + d),
            StmtAstOp::App(3u8),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::App(3u8),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Sym(SYM_MEM_FRAME_PRESERVED),
            StmtAstOp::Sym(SYM_INIT_MEM0),
            StmtAstOp::BVar(id),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_CALL_MEM),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::BVar(10u64 + d),
            StmtAstOp::App(3u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
        id <= 16u64,
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn emit_sw_regs_and_close_ops(
    is_linked: bool,
    max_stack: u64,
    id: u64,
    out: &mut [StmtAstOp],
    pos: &mut usize,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_RBX, SYM_INIT_RBX0, id) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_RBP, SYM_INIT_RBP0, id) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_R12, SYM_INIT_R12_0, id) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_R13, SYM_INIT_R13_0, id) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_R14, SYM_INIT_R14_0, id) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_R15, SYM_INIT_R15_0, id) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_CALL_RSP),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_HADD),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_INST_HADD),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC_INST_ADD),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::App(2u8),
            StmtAstOp::Sym(SYM_INIT_RSP0),
            StmtAstOp::BVar(id),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC_OF_NAT),
            StmtAstOp::Nat(64u64),
            StmtAstOp::Nat(8u64),
            StmtAstOp::App(2u8),
            StmtAstOp::App(6u8),
            StmtAstOp::App(3u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_callee_reg_eq(out, pos, SYM_CALL_RET_PC, SYM_INIT_RET_ADDR, id) {
        return Err(e);
    }
    let conj_n = if is_linked { 16u8 } else { 15u8 };
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LE),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_INST_LE_NAT),
            StmtAstOp::Sym(SYM_CALL_MAX_STACK),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Nat(max_stack),
            StmtAstOp::App(4u8),
            StmtAstOp::AndN(conj_n),
            StmtAstOp::Bind(AST_BIND_EXISTS),
        ],
    ) {
        return Err(e);
    }
    if is_linked {
        if let Err(e) = push_op(out, pos, StmtAstOp::Bind(AST_BIND_EXISTS)) {
            return Err(e);
        }
    }
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Bind(AST_BIND_EXISTS),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_LET),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::AndN(2u8),
        ],
    )
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `build_store_world[_linked]_pcc_sound_stmt_ast`,
/// optionally conjoined with behavioral-spec equivalence (`has_spec`).
///
/// Dynamic strings: `[prog_def, entry_pre_def, caller_art_def, art_def(, spec_def)]` (`0..=4`).
/// Dynamic AST slots: `[callees_list, links_list]` (`0..=1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_pcc_sound_stmt_ops(
    is_chunked: bool,
    is_linked: bool,
    has_spec: bool,
    max_stack: u64,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    let d: u64 = if is_linked { 1u64 } else { 0u64 };
    let id: u64 = 11u64 + d;
    if let Err(e) = emit_sw_header_ops(is_chunked, is_linked, max_stack, out, &mut pos) {
        return Err(e);
    }
    if let Err(e) = emit_sw_exec_and_mem_ops(is_chunked, is_linked, d, id, out, &mut pos) {
        return Err(e);
    }
    if let Err(e) = emit_sw_regs_and_close_ops(is_linked, max_stack, id, out, &mut pos) {
        return Err(e);
    }
    if has_spec {
        if let Err(e) = push_ueq(out, &mut pos, false, true, 4u8) {
            return Err(e);
        }
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::AndN(2u8)) {
            return Err(e);
        }
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ueq(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    rhs_is_eval_slot0: bool,
    links_is_slot1: bool,
    spec_dyn_idx: u8,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_MEM),
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_BITVEC),
            StmtAstOp::Nat(64u64),
            StmtAstOp::App(1u8),
            StmtAstOp::Sym(SYM_MEM),
            StmtAstOp::App(2u8),
            StmtAstOp::Sym(SYM_EVAL_SW_PROG),
            StmtAstOp::DynConst(0u8),
        ],
    ) {
        return Err(e);
    }
    if links_is_slot1 {
        if let Err(e) = push_op(out, pos, StmtAstOp::Slot(1u8)) {
            return Err(e);
        }
    } else if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_LINK_ENTRY),
            StmtAstOp::App(1u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::BVar(4u64),
            StmtAstOp::BVar(3u64),
            StmtAstOp::BVar(2u64),
            StmtAstOp::BVar(1u64),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(7u8),
        ],
    ) {
        return Err(e);
    }
    if rhs_is_eval_slot0 {
        if let Err(e) = push_slice(
            out,
            pos,
            &[
                StmtAstOp::Sym(SYM_EVAL_SW_PROG),
                StmtAstOp::Slot(0u8),
                StmtAstOp::Sym(SYM_LIST_NIL),
                StmtAstOp::Sym(SYM_LINK_ENTRY),
                StmtAstOp::App(1u8),
                StmtAstOp::BVar(4u64),
                StmtAstOp::BVar(3u64),
                StmtAstOp::BVar(2u64),
                StmtAstOp::BVar(1u64),
                StmtAstOp::BVar(0u64),
                StmtAstOp::App(7u8),
            ],
        ) {
            return Err(e);
        }
    } else if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::DynConst(spec_dyn_idx),
            StmtAstOp::BVar(4u64),
            StmtAstOp::BVar(3u64),
            StmtAstOp::BVar(2u64),
            StmtAstOp::BVar(1u64),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(5u8),
        ],
    ) {
        return Err(e);
    }
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::App(3u8),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::Bind(AST_BIND_FORALL),
        ],
    )
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `build_store_world_prog_eq_companion_ast`.
///
/// Dynamic strings: `[prog_def]` (`0`). Dynamic AST slots: `[parsed_prog_ast]` (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_prog_eq_companion_ops(out: &mut [StmtAstOp]) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_ueq(out, &mut pos, true, false, 1u8) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(SYM_INIT_STATE),
            StmtAstOp::Sym(SYM_EQ),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_SW_STEP_BOUND),
            StmtAstOp::DynConst(0u8),
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_LINK_ENTRY),
            StmtAstOp::App(1u8),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(3u8),
            StmtAstOp::Sym(SYM_SW_STEP_BOUND),
            StmtAstOp::Slot(0u8),
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_LINK_ENTRY),
            StmtAstOp::App(1u8),
            StmtAstOp::BVar(0u64),
            StmtAstOp::App(3u8),
            StmtAstOp::App(3u8),
            StmtAstOp::Bind(AST_BIND_FORALL),
            StmtAstOp::AndN(2u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `build_store_world_nonvacuous_companion_ast`.
///
/// Dynamic strings: `[entry_pre_def]` (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_nonvacuous_companion_ops(
    max_stack: u64,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_INIT_STATE)) {
        return Err(e);
    }
    if let Err(e) = push_mr_list(out, &mut pos) {
        return Err(e);
    }
    if let Err(e) = push_ec0(out, &mut pos, 1u64) {
        return Err(e);
    }
    if let Err(e) = push_ec1(out, &mut pos, 1u64, StmtAstOp::Nat(max_stack), 0u64) {
        return Err(e);
    }
    if let Err(e) = push_ec2(out, &mut pos, 0u8, 1u64, 0u64) {
        return Err(e);
    }
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::AndN(3u8),
            StmtAstOp::Bind(AST_BIND_EXISTS),
            StmtAstOp::Bind(AST_BIND_EXISTS),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for behavioral-spec equivalence (`ueq`).
///
/// Dynamic strings: `[prog_def, spec_def]` (`0..=1`). Dynamic AST slots: `[_, links_list]` (`1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_spec_eq_ops(out: &mut [StmtAstOp]) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_ueq(out, &mut pos, false, true, 1u8) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for a built-in linked callee definition
/// gated by [`VerifiedLinkedCalleeStmtWitness`].
///
/// Dynamic strings: `[placed_hash_hex, bytes_def_name, sound_companion_name]` (`0..=2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_builtin_callee_ops(
    witness: &VerifiedLinkedCalleeStmtWitness,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let tag = witness.callee_kind_tag();
    let (ct, ex, pk, sd, is_k1) = if tag == STMT_CALLEE_KIND_FNV1A_HASH_U8 {
        (
            SYM_FNV1A_CONTRACT,
            SYM_FNV1A_EXEC,
            SYM_FNV1A_PEAK,
            SYM_FNV1A_SOUND,
            false,
        )
    } else if tag == STMT_CALLEE_KIND_RFC1071_CKSUM_U8 {
        (
            SYM_CKSUM_CONTRACT,
            SYM_CKSUM_EXEC,
            SYM_CKSUM_PEAK,
            SYM_CKSUM_SOUND,
            false,
        )
    } else if tag == STMT_CALLEE_KIND_BYTES_EQ_AVX512 {
        (
            SYM_BYTESEQ_CONTRACT,
            SYM_BYTESEQ_EXEC,
            SYM_BYTESEQ_PEAK,
            SYM_BYTESEQ_SOUND,
            false,
        )
    } else if tag == STMT_CALLEE_KIND_RESP_INDEX_LF_AVX512 {
        (
            SYM_RESPINDEX_CONTRACT,
            SYM_RESPINDEX_EXEC,
            SYM_RESPINDEX_PEAK,
            SYM_RESPINDEX_SOUND,
            false,
        )
    } else if tag == STMT_CALLEE_KIND_RESP_CTRL_SCAN_AVX2 {
        (SYM_K1_CONTRACT, SYM_K1_EXEC, SYM_K1_PEAK, 0u8, true)
    } else {
        return Err(StmtStageCoreError::UnsupportedCalleeKind);
    };

    let mut pos: usize = 0usize;
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_LINKED_CALLEE_MK)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Nat(witness.target_offset())) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(ct)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynStr(0u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(1u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynConst(1u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(ex)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(pk)) {
        return Err(e);
    }
    if is_k1 {
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynConst(2u8)) {
            return Err(e);
        }
    } else {
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(sd)) {
            return Err(e);
        }
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynStr(0u8)) {
            return Err(e);
        }
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(1u8)) {
            return Err(e);
        }
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(6u8)) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `RespCtrlScanAvx2`'s companion
/// `CalleeSound` theorem.
///
/// Dynamic strings: `[placed_hash_hex, bytes_def_name]` (`0..=1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_k1_sound_companion_ops(out: &mut [StmtAstOp]) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_CALLEE_SOUND)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_K1_EXEC)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynConst(1u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_K1_CONTRACT)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::DynStr(0u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(1u8)) {
        return Err(e);
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(3u8)) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Resolve a Lean AST constant symbol ID (`0..=99`) to its exact qualified constant name.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn stmt_sym_str(id: u8) -> &'static str {
    match id {
        SYM_NAT => "Nat",
        SYM_BOOL => "Bool",
        SYM_BOOL_TRUE => "Bool.true",
        SYM_BOOL_FALSE => "Bool.false",
        SYM_UINT8 => "UInt8",
        SYM_BITVEC => "BitVec",
        SYM_BITVEC_OF_NAT => "BitVec.ofNat",
        SYM_BITVEC_TO_NAT => "BitVec.toNat",
        SYM_BITVEC_INST_ADD => "BitVec.instAdd",
        SYM_OF_NAT => "OfNat.ofNat",
        SYM_INST_OF_NAT_NAT => "instOfNatNat",
        SYM_PROD => "Prod",
        SYM_PROD_MK => "Prod.mk",
        SYM_PROD_FST => "Prod.fst",
        SYM_PROD_SND => "Prod.snd",
        SYM_LIST => "List",
        SYM_LIST_NIL => "List.nil",
        SYM_LIST_CONS => "List.cons",
        SYM_LIST_FLATTEN => "List.flatten",
        SYM_OPTION_NONE => "Option.none",
        SYM_EQ => "Eq",
        SYM_AND => "And",
        SYM_TRUE => "True",
        SYM_EXISTS => "Exists",
        SYM_LE => "LE.le",
        SYM_INST_LE_NAT => "instLENat",
        SYM_HMOD => "HMod.hMod",
        SYM_INST_HMOD => "instHMod",
        SYM_NAT_INST_MOD => "Nat.instMod",
        SYM_HADD => "HAdd.hAdd",
        SYM_INST_HADD => "instHAdd",
        SYM_MEM => "NobleMemSem.Mem",
        SYM_MEM_RANGE => "NobleMemSem.MemRange",
        SYM_MEM_FRAME_PRESERVED => "NobleMemSem.memFramePreserved",
        SYM_INIT_STATE => "X86_64MemSem.MemAbiInitState",
        SYM_INIT_RSP0 => "X86_64MemSem.MemAbiInitState.rsp0",
        SYM_INIT_READABLE => "X86_64MemSem.MemAbiInitState.readable",
        SYM_INIT_MEM0 => "X86_64MemSem.MemAbiInitState.mem0",
        SYM_INIT_RDI => "X86_64MemSem.MemAbiInitState.rdi",
        SYM_INIT_RSI => "X86_64MemSem.MemAbiInitState.rsi",
        SYM_INIT_RDX => "X86_64MemSem.MemAbiInitState.rdx",
        SYM_INIT_RCX => "X86_64MemSem.MemAbiInitState.rcx",
        SYM_INIT_RBX0 => "X86_64MemSem.MemAbiInitState.rbx0",
        SYM_INIT_RBP0 => "X86_64MemSem.MemAbiInitState.rbp0",
        SYM_INIT_R12_0 => "X86_64MemSem.MemAbiInitState.r12_0",
        SYM_INIT_R13_0 => "X86_64MemSem.MemAbiInitState.r13_0",
        SYM_INIT_R14_0 => "X86_64MemSem.MemAbiInitState.r14_0",
        SYM_INIT_R15_0 => "X86_64MemSem.MemAbiInitState.r15_0",
        SYM_INIT_RET_ADDR => "X86_64MemSem.MemAbiInitState.retAddr",
        SYM_CALL_STATE => "X86_64CallLinkSem.CallLinkState",
        SYM_CALL_MEM => "X86_64CallLinkSem.CallLinkState.mem",
        SYM_CALL_HALTED => "X86_64CallLinkSem.CallLinkState.halted",
        SYM_CALL_RAX => "X86_64CallLinkSem.CallLinkState.rax",
        SYM_CALL_RBX => "X86_64CallLinkSem.CallLinkState.rbx",
        SYM_CALL_RBP => "X86_64CallLinkSem.CallLinkState.rbp",
        SYM_CALL_R12 => "X86_64CallLinkSem.CallLinkState.r12",
        SYM_CALL_R13 => "X86_64CallLinkSem.CallLinkState.r13",
        SYM_CALL_R14 => "X86_64CallLinkSem.CallLinkState.r14",
        SYM_CALL_R15 => "X86_64CallLinkSem.CallLinkState.r15",
        SYM_CALL_RSP => "X86_64CallLinkSem.CallLinkState.rsp",
        SYM_CALL_RET_PC => "X86_64CallLinkSem.CallLinkState.retPc",
        SYM_CALL_MAX_STACK => "X86_64CallLinkSem.CallLinkState.maxStackUsed",
        SYM_STACK_MEM_DISJOINT => "X86_64CallLinkSem.StackMemDisjoint",
        SYM_INIT_CALL_LINK_STATE => "X86_64CallLinkSem.initCallLinkState",
        SYM_CALLER_SAVED_HAVOC => "X86_64CallLinkSem.CallerSavedHavoc",
        SYM_LINKED_CALLEE => "X86_64CallLinkSem.LinkedCallee",
        SYM_LINKED_CALLEE_MK => "X86_64CallLinkSem.LinkedCallee.mk",
        SYM_LINKED_CALLEE_TO_ENTRY => "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
        SYM_LINK_ENTRY => "X86_64CallLinkSem.LinkEntry",
        SYM_CALLEE_SOUND => "X86_64CallLinkSem.CalleeSound",
        SYM_TABLE_EXTENT_SPEC => "X86_64CallLinkSem.TableExtentSpec",
        SYM_TABLE_EXTENT_SPEC_MK => "X86_64CallLinkSem.TableExtentSpec.mk",
        SYM_SW_ENTRY_PRE_SAT => "X86_64StoreWorldSem.SWEntryPreSat",
        SYM_EVAL_SW_PROG => "X86_64StoreWorldSem.evalStoreWorldProg",
        SYM_SW_STEP_BOUND => "X86_64StoreWorldSem.swStepBound",
        SYM_SW_INCLUSIVE_STEP_BOUND => "X86_64StoreWorldSem.swInclusiveStepBound",
        SYM_EXEC_SW_LINKED => "X86_64StoreWorldSem.ExecStoreWorldLinked",
        SYM_EXEC_SW_LINKED_WITH_RES => "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes",
        SYM_VALIDATE_SW_LINKED => "X86_64StoreWorldSem.validateStoreWorldLinked",
        SYM_SW_PROG_MK => "X86_64StoreWorldSem.StoreWorldProg.mk",
        SYM_SW_ENTRY_PRE_MK => "X86_64StoreWorldSem.StoreWorldEntryPre.mk",
        SYM_FNV1A_CONTRACT => "X86_64CallLinkSem.fnv1aHashU8Contract",
        SYM_FNV1A_EXEC => "X86_64CallLinkSem.execFnv1aCallee",
        SYM_FNV1A_PEAK => "X86_64CallLinkSem.execFnv1aPeakStack",
        SYM_FNV1A_SOUND => "X86_64CallLinkSem.fnv1a_hash_u8_callee_sound",
        SYM_CKSUM_CONTRACT => "X86_64CallLinkSem.rfc1071CksumU8Contract",
        SYM_CKSUM_EXEC => "X86_64CallLinkSem.execCksumCallee",
        SYM_CKSUM_PEAK => "X86_64CallLinkSem.execCksumPeakStack",
        SYM_CKSUM_SOUND => "X86_64CallLinkSem.rfc1071_cksum_u8_callee_sound",
        SYM_BYTESEQ_CONTRACT => "X86_64CallLinkSem.bytesEqAvx512Contract",
        SYM_BYTESEQ_EXEC => "X86_64CallLinkSem.execBytesEqCallee",
        SYM_BYTESEQ_PEAK => "X86_64CallLinkSem.execBytesEqPeakStack",
        SYM_BYTESEQ_SOUND => "X86_64CallLinkSem.bytes_eq_avx512_callee_sound",
        SYM_RESPINDEX_CONTRACT => "X86_64CallLinkSem.respIndexLfAvx512Contract",
        SYM_RESPINDEX_EXEC => "X86_64CallLinkSem.execRespIndexCallee",
        SYM_RESPINDEX_PEAK => "X86_64CallLinkSem.execRespIndexPeakStack",
        SYM_RESPINDEX_SOUND => "X86_64CallLinkSem.resp_index_lf_avx512_callee_sound",
        SYM_K1_CONTRACT => "X86_64ContractSwapSem.byteClassScannerContract",
        SYM_K1_EXEC => "X86_64ContractSwapSem.execK1Avx2Callee",
        SYM_K1_PEAK => "X86_64ContractSwapSem.execK1Avx2PeakStack",
        100u8 => "X86_64StoreWorldSem.StoreWorldStmt.nop",
        101u8 => "X86_64StoreWorldSem.StoreWorldStmt.copy",
        102u8 => "X86_64StoreWorldSem.StoreWorldStmt.setConst",
        103u8 => "X86_64StoreWorldSem.StoreWorldStmt.binOp",
        104u8 => "X86_64StoreWorldSem.StoreWorldStmt.load",
        105u8 => "X86_64StoreWorldSem.StoreWorldStmt.loadBE",
        106u8 => "X86_64StoreWorldSem.StoreWorldStmt.store",
        107u8 => "X86_64StoreWorldSem.StoreWorldStmt.storeBE",
        108u8 => "X86_64StoreWorldSem.StoreWorldStmt.call",
        109u8 => "X86_64StoreWorldSem.StoreWorldStmt.callSW",
        110u8 => "X86_64StoreWorldSem.StoreWorldStmt.ifNz",
        111u8 => "X86_64StoreWorldSem.StoreWorldStmt.forLoop",
        112u8 => "X86_64StoreWorldSem.StoreWorldStmt.pair",
        113u8 => "X86_64StoreWorldSem.MemRegionClass.ram",
        114u8 => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
        115u8 => "X86_64CallLinkSem.LoadWidth.u8",
        116u8 => "X86_64CallLinkSem.LoadWidth.u16",
        117u8 => "X86_64CallLinkSem.LoadWidth.u32",
        118u8 => "X86_64CallLinkSem.LoadWidth.u64",
        119u8 => "X86_64StoreWorldSem.StoreWidth.u8",
        120u8 => "X86_64StoreWorldSem.StoreWidth.u16",
        121u8 => "X86_64StoreWorldSem.StoreWidth.u32",
        122u8 => "X86_64StoreWorldSem.StoreWidth.u64",
        123u8 => "X86_64CallLinkSem.ScalarBinOp.add",
        124u8 => "X86_64CallLinkSem.ScalarBinOp.sub",
        125u8 => "X86_64CallLinkSem.ScalarBinOp.mul",
        126u8 => "X86_64CallLinkSem.ScalarBinOp.band",
        127u8 => "X86_64CallLinkSem.ScalarBinOp.bor",
        128u8 => "X86_64CallLinkSem.ScalarBinOp.bxor",
        129u8 => "X86_64CallLinkSem.ScalarBinOp.shl",
        130u8 => "X86_64CallLinkSem.ScalarBinOp.shr",
        131u8 => "X86_64CallLinkSem.ScalarBinOp.eq",
        132u8 => "X86_64CallLinkSem.ScalarBinOp.ne",
        133u8 => "X86_64CallLinkSem.ScalarBinOp.ult",
        134u8 => "X86_64CallLinkSem.ScalarBinOp.ule",
        135u8 => "X86_64CallLinkSem.ScalarBinOp.slt",
        _ => "X86_64CallLinkSem.ScalarBinOp.sle",
    }
}

/// Resolve pinned source closure BLAKE3 hex string by closed closure tag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn closure_pinned_source_blake3_by_tag(tag: u8) -> &'static str {
    match tag {
        STAGE_CLOSURE_STORE_WORLD_TAG => PINNED_STAGE_SOURCE_CLOSURE_STORE_WORLD,
        STAGE_CLOSURE_STORE_WORLD_RFC8439_TAG => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
        _ => PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
    }
}

/// Resolve fully-qualified Lean constant for a `StoreWorldStmt` constructor tag (`0..=12`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn sw_stmt_ctor_sym(tag: u8) -> &'static str {
    match tag {
        0u8 => "X86_64StoreWorldSem.StoreWorldStmt.nop",
        1u8 => "X86_64StoreWorldSem.StoreWorldStmt.copy",
        2u8 => "X86_64StoreWorldSem.StoreWorldStmt.setConst",
        3u8 => "X86_64StoreWorldSem.StoreWorldStmt.binOp",
        4u8 => "X86_64StoreWorldSem.StoreWorldStmt.load",
        5u8 => "X86_64StoreWorldSem.StoreWorldStmt.loadBE",
        6u8 => "X86_64StoreWorldSem.StoreWorldStmt.store",
        7u8 => "X86_64StoreWorldSem.StoreWorldStmt.storeBE",
        8u8 => "X86_64StoreWorldSem.StoreWorldStmt.call",
        9u8 => "X86_64StoreWorldSem.StoreWorldStmt.callSW",
        10u8 => "X86_64StoreWorldSem.StoreWorldStmt.ifNz",
        11u8 => "X86_64StoreWorldSem.StoreWorldStmt.forLoop",
        _ => "X86_64StoreWorldSem.StoreWorldStmt.pair",
    }
}

/// Resolve fully-qualified Lean constant for [`MemRegionClass`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn mem_region_full_sym(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram",
        MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
    }
}

/// Resolve fully-qualified Lean constant for [`LoadWidth`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn load_width_full_sym(w: LoadWidth) -> &'static str {
    match w {
        LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8",
        LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16",
        LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32",
        LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64",
    }
}

/// Resolve fully-qualified Lean constant for [`StoreWidth`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn store_width_full_sym(w: StoreWidth) -> &'static str {
    match w {
        StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8",
        StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16",
        StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32",
        StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64",
    }
}

/// Resolve fully-qualified Lean constant for [`ScalarBinOp`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn scalar_binop_full_sym(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => "X86_64CallLinkSem.ScalarBinOp.add",
        ScalarBinOp::Sub => "X86_64CallLinkSem.ScalarBinOp.sub",
        ScalarBinOp::Mul => "X86_64CallLinkSem.ScalarBinOp.mul",
        ScalarBinOp::Band => "X86_64CallLinkSem.ScalarBinOp.band",
        ScalarBinOp::Bor => "X86_64CallLinkSem.ScalarBinOp.bor",
        ScalarBinOp::Bxor => "X86_64CallLinkSem.ScalarBinOp.bxor",
        ScalarBinOp::Shl => "X86_64CallLinkSem.ScalarBinOp.shl",
        ScalarBinOp::Shr => "X86_64CallLinkSem.ScalarBinOp.shr",
        ScalarBinOp::Eq => "X86_64CallLinkSem.ScalarBinOp.eq",
        ScalarBinOp::Ne => "X86_64CallLinkSem.ScalarBinOp.ne",
        ScalarBinOp::Ult => "X86_64CallLinkSem.ScalarBinOp.ult",
        ScalarBinOp::Ule => "X86_64CallLinkSem.ScalarBinOp.ule",
        ScalarBinOp::Slt => "X86_64CallLinkSem.ScalarBinOp.slt",
        ScalarBinOp::Sle => "X86_64CallLinkSem.ScalarBinOp.sle",
    }
}

// ============================================================================
// Pure `#![no_std]` Base `.olean` Manifest JSON Parser, Verifier & V2 Encoder
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_SCHEMA: [u8; 6] = [115u8, 99u8, 104u8, 101u8, 109u8, 97u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_CACHE_KEY: [u8; 9] = [99u8, 97u8, 99u8, 104u8, 101u8, 95u8, 107u8, 101u8, 121u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_LEAN_SHA: [u8; 18] = [
    108u8, 101u8, 97u8, 110u8, 95u8, 98u8, 105u8, 110u8, 97u8, 114u8, 121u8, 95u8, 115u8, 104u8,
    97u8, 50u8, 53u8, 54u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_LIBLEAN_SHA: [u8; 20] = [
    108u8, 105u8, 98u8, 108u8, 101u8, 97u8, 110u8, 115u8, 104u8, 97u8, 114u8, 101u8, 100u8, 95u8,
    115u8, 104u8, 97u8, 50u8, 53u8, 54u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_BASE_CLOSURE: [u8; 19] = [
    98u8, 97u8, 115u8, 101u8, 95u8, 99u8, 108u8, 111u8, 115u8, 117u8, 114u8, 101u8, 95u8, 98u8,
    108u8, 97u8, 107u8, 101u8, 51u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_OLEAN_SHA: [u8; 12] = [
    111u8, 108u8, 101u8, 97u8, 110u8, 95u8, 115u8, 104u8, 97u8, 50u8, 53u8, 54u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_OLEAN_B3: [u8; 12] = [
    111u8, 108u8, 101u8, 97u8, 110u8, 95u8, 98u8, 108u8, 97u8, 107u8, 101u8, 51u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MKEY_MANIFEST_B3: [u8; 15] = [
    109u8, 97u8, 110u8, 105u8, 102u8, 101u8, 115u8, 116u8, 95u8, 98u8, 108u8, 97u8, 107u8, 101u8,
    51u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MTAG_BLAKE3: [u8; 6] = [98u8, 108u8, 97u8, 107u8, 101u8, 51u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HEX_LOWER: [u8; 16] = [
    48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8, 97u8, 98u8, 99u8, 100u8, 101u8,
    102u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_NOBLE_MEM: [u8; 17] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 77u8, 101u8, 109u8, 83u8, 101u8, 109u8, 46u8, 111u8, 108u8,
    101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_MEM: [u8; 18] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 77u8, 101u8, 109u8, 83u8, 101u8, 109u8, 46u8, 111u8, 108u8,
    101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_LOOP: [u8; 19] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 76u8, 111u8, 111u8, 112u8, 73u8, 110u8, 118u8, 46u8, 111u8,
    108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_AVX2: [u8; 19] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 65u8, 118u8, 120u8, 50u8, 83u8, 101u8, 109u8, 46u8, 111u8,
    108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_FNV1A: [u8; 20] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 70u8, 110u8, 118u8, 49u8, 97u8, 83u8, 101u8, 109u8, 46u8,
    111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_CKSUM: [u8; 20] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 67u8, 107u8, 115u8, 117u8, 109u8, 83u8, 101u8, 109u8, 46u8,
    111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_MEMEQ: [u8; 20] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 77u8, 101u8, 109u8, 69u8, 113u8, 83u8, 101u8, 109u8, 46u8,
    111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_RESP: [u8; 24] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 82u8, 101u8, 115u8, 112u8, 73u8, 110u8, 100u8, 101u8,
    120u8, 83u8, 101u8, 109u8, 46u8, 111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_CALL: [u8; 23] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 67u8, 97u8, 108u8, 108u8, 76u8, 105u8, 110u8, 107u8, 83u8,
    101u8, 109u8, 46u8, 111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_X86_SW: [u8; 25] = [
    88u8, 56u8, 54u8, 95u8, 54u8, 52u8, 83u8, 116u8, 111u8, 114u8, 101u8, 87u8, 111u8, 114u8,
    108u8, 100u8, 83u8, 101u8, 109u8, 46u8, 111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_RFC8439: [u8; 21] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 82u8, 102u8, 99u8, 56u8, 52u8, 51u8, 57u8, 83u8, 101u8, 109u8,
    46u8, 111u8, 108u8, 101u8, 97u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOD_BASE_DEFS: [u8; 19] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 66u8, 97u8, 115u8, 101u8, 68u8, 101u8, 102u8, 115u8, 46u8,
    111u8, 108u8, 101u8, 97u8, 110u8,
];

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures 1usize <= res && res <= 11usize))]
const fn closure_mod_count(tag: u8) -> usize {
    if tag == STAGE_CLOSURE_STORE_WORLD_TAG {
        10usize
    } else if tag == STAGE_CLOSURE_STORE_WORLD_RFC8439_TAG {
        11usize
    } else {
        1usize
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn closure_olean_bytes(tag: u8, idx: usize) -> &'static [u8] {
    if tag == STAGE_CLOSURE_NOBLE_BASE_DEFS_TAG {
        &MOD_BASE_DEFS
    } else {
        match idx {
            0usize => &MOD_NOBLE_MEM,
            1usize => &MOD_X86_MEM,
            2usize => &MOD_X86_LOOP,
            3usize => &MOD_X86_AVX2,
            4usize => &MOD_X86_FNV1A,
            5usize => &MOD_X86_CKSUM,
            6usize => &MOD_X86_MEMEQ,
            7usize => &MOD_X86_RESP,
            8usize => &MOD_X86_CALL,
            9usize => &MOD_X86_SW,
            _ => &MOD_RFC8439,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn closure_sorted_mod_idx(tag: u8, rank: usize) -> usize {
    if tag == STAGE_CLOSURE_NOBLE_BASE_DEFS_TAG {
        0usize
    } else if tag == STAGE_CLOSURE_STORE_WORLD_TAG {
        match rank {
            0usize => 0usize,
            1usize => 3usize,
            2usize => 8usize,
            3usize => 5usize,
            4usize => 4usize,
            5usize => 2usize,
            6usize => 6usize,
            7usize => 1usize,
            8usize => 7usize,
            _ => 9usize,
        }
    } else {
        match rank {
            0usize => 0usize,
            1usize => 10usize,
            2usize => 3usize,
            3usize => 8usize,
            4usize => 5usize,
            5usize => 4usize,
            6usize => 2usize,
            7usize => 6usize,
            8usize => 1usize,
            9usize => 7usize,
            _ => 9usize,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bytes_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            b@.len() == n,
            0usize <= i <= n,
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn span_has_backslash(bytes: &[u8], s: usize, e: usize) -> bool {
    if s > e || e > bytes.len() {
        return true;
    }
    let mut i = s;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= i <= e,
            e <= bytes@.len(),
        decreases e - i,
    ))]
    while i < e {
        if bytes[i] == 92u8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e, next)) => s <= e && e < next && next <= bytes@.len(),
            Err(_) => true,
        },
))]
fn parse_plain_json_str(
    bytes: &[u8],
    pos: usize,
) -> Result<(usize, usize, usize), StmtStageCoreError> {
    if pos > bytes.len() {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    let p = skip_json_ws(bytes, pos);
    let end = match scan_json_string_end(bytes, p) {
        Ok(e) => e,
        Err(_) => return Err(StmtStageCoreError::InvalidManifestSchema),
    };
    let s = p + 1usize;
    let e = end - 1usize;
    if span_has_backslash(bytes, s, e) {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    Ok((s, e, end))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((cnt, next)) => cnt <= STAGE_MAX_CLOSURE_MODS && next <= bytes@.len(),
            Err(_) => true,
        },
))]
fn parse_str_map_obj(
    bytes: &[u8],
    pos: usize,
    k_spans: &mut [(usize, usize); 16],
    v_spans: &mut [(usize, usize); 16],
) -> Result<(usize, usize), StmtStageCoreError> {
    if pos > bytes.len() {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    let mut p = skip_json_ws(bytes, pos);
    if p >= bytes.len() || bytes[p] != 123u8 {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    p = skip_json_ws(bytes, p + 1usize);
    if p < bytes.len() && bytes[p] == 125u8 {
        return Ok((0usize, p + 1usize));
    }
    let mut count: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= bytes@.len(),
            count <= STAGE_MAX_CLOSURE_MODS,
        decreases bytes@.len() - p,
    ))]
    while p < bytes.len() {
        if count >= STAGE_MAX_CLOSURE_MODS {
            return Err(StmtStageCoreError::ModuleCountMismatch);
        }
        let (ks, ke, p1) = match parse_plain_json_str(bytes, p) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let p2 = skip_json_ws(bytes, p1);
        if p2 >= bytes.len() || bytes[p2] != 58u8 {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        let (vs, ve, p3) = match parse_plain_json_str(bytes, p2 + 1usize) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        k_spans[count] = (ks, ke);
        v_spans[count] = (vs, ve);
        count = count + 1usize;
        let p4 = skip_json_ws(bytes, p3);
        if p4 >= bytes.len() {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        if bytes[p4] == 125u8 {
            return Ok((count, p4 + 1usize));
        }
        if bytes[p4] != 44u8 {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        let next_p = skip_json_ws(bytes, p4 + 1usize);
        if next_p <= p {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        p = next_p;
    }
    Err(StmtStageCoreError::InvalidManifestSchema)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn span_lt(bytes: &[u8], a: (usize, usize), b: (usize, usize)) -> bool {
    if a.0 > a.1 || a.1 > bytes.len() || b.0 > b.1 || b.1 > bytes.len() {
        return false;
    }
    let la = a.1 - a.0;
    let lb = b.1 - b.0;
    let lim = if la < lb { la } else { lb };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a.0 <= a.1 <= bytes@.len(),
            b.0 <= b.1 <= bytes@.len(),
            la == a.1 - a.0,
            lb == b.1 - b.0,
            lim <= la && lim <= lb,
            0usize <= i <= lim,
        decreases lim - i,
    ))]
    while i < lim {
        let ba = bytes[a.0 + i];
        let bb = bytes[b.0 + i];
        if ba != bb {
            return ba < bb;
        }
        i = i + 1usize;
    }
    la < lb
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sort_span_map(
    bytes: &[u8],
    count: usize,
    ks: &mut [(usize, usize); 16],
    vs: &mut [(usize, usize); 16],
) {
    let lim = if count <= 16usize { count } else { 16usize };
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lim <= 16usize,
            1usize <= i <= lim || lim == 0usize,
        decreases if lim > i { lim - i } else { 0int },
    ))]
    while i < lim {
        let cur_k = ks[i];
        let cur_v = vs[i];
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lim <= 16usize,
                i < lim,
                0usize <= j <= i,
            decreases j,
        ))]
        while j > 0usize && span_lt(bytes, cur_k, ks[j - 1usize]) {
            ks[j] = ks[j - 1usize];
            vs[j] = vs[j - 1usize];
            j = j - 1usize;
        }
        ks[j] = cur_k;
        vs[j] = cur_v;
        i = i + 1usize;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn encode_hex32_lower(digest: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= i <= 32usize,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        let b = digest[i];
        out[2usize * i] = HEX_LOWER[(b / 16u8) as usize];
        out[2usize * i + 1usize] = HEX_LOWER[(b % 16u8) as usize];
        i = i + 1usize;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn find_span_for_key(
    bytes: &[u8],
    count: usize,
    ks: &[(usize, usize); 16],
    vs: &[(usize, usize); 16],
    target: &[u8],
) -> Option<(usize, usize)> {
    let lim = if count <= 16usize { count } else { 16usize };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lim <= 16usize,
            0usize <= i <= lim,
        decreases lim - i,
    ))]
    while i < lim {
        let (s, e) = ks[i];
        if s <= e && e <= bytes.len() && bytes_eq_slice(&bytes[s..e], target) {
            return Some(vs[i]);
        }
        i = i + 1usize;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_span_map(
    h: &mut BaseOleanManifestDigestHasher,
    bytes: &[u8],
    count: usize,
    ks: &[(usize, usize); 16],
    vs: &[(usize, usize); 16],
) {
    let lim = if count <= 16usize { count } else { 16usize };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lim <= 16usize,
            0usize <= i <= lim,
        decreases lim - i,
    ))]
    while i < lim {
        let (ks0, ke0) = ks[i];
        let (vs0, ve0) = vs[i];
        if ks0 <= ke0 && ke0 <= bytes.len() && vs0 <= ve0 && ve0 <= bytes.len() {
            h.update_kv(&bytes[ks0..ke0], &bytes[vs0..ve0]);
        }
        i = i + 1usize;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn scan_manifest_top_fields(
    json: &[u8],
    str_spans: &mut [(usize, usize); 6],
    seen_mask: &mut u8,
    sha_ks: &mut [(usize, usize); 16],
    sha_vs: &mut [(usize, usize); 16],
    sha_cnt: &mut usize,
    b3_ks: &mut [(usize, usize); 16],
    b3_vs: &mut [(usize, usize); 16],
    b3_cnt: &mut usize,
    has_b3: &mut bool,
) -> Result<(), StmtStageCoreError> {
    let mut p = skip_json_ws(json, 0usize);
    if p >= json.len() || json[p] != 123u8 {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    p = skip_json_ws(json, p + 1usize);
    if p >= json.len() || json[p] == 125u8 {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= json@.len(),
        decreases json@.len() - p,
    ))]
    while p < json.len() {
        let (ks, ke, p1) = match parse_plain_json_str(json, p) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let p2 = skip_json_ws(json, p1);
        if p2 >= json.len() || json[p2] != 58u8 {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        let vp = skip_json_ws(json, p2 + 1usize);
        let key = &json[ks..ke];
        let p3 = if bytes_eq_slice(key, &MKEY_OLEAN_SHA) {
            let (c, nx) = match parse_str_map_obj(json, vp, sha_ks, sha_vs) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            *sha_cnt = c;
            *seen_mask = *seen_mask | 64u8;
            nx
        } else if bytes_eq_slice(key, &MKEY_OLEAN_B3) {
            if json.len() - vp >= 4usize
                && json[vp] == 110u8
                && json[vp + 1usize] == 117u8
                && json[vp + 2usize] == 108u8
                && json[vp + 3usize] == 108u8
            {
                *has_b3 = false;
                vp + 4usize
            } else {
                let (c, nx) = match parse_str_map_obj(json, vp, b3_ks, b3_vs) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                *b3_cnt = c;
                *has_b3 = true;
                nx
            }
        } else {
            let slot: usize = if bytes_eq_slice(key, &MKEY_SCHEMA) {
                0usize
            } else if bytes_eq_slice(key, &MKEY_CACHE_KEY) {
                1usize
            } else if bytes_eq_slice(key, &MKEY_LEAN_SHA) {
                2usize
            } else if bytes_eq_slice(key, &MKEY_LIBLEAN_SHA) {
                3usize
            } else if bytes_eq_slice(key, &MKEY_BASE_CLOSURE) {
                4usize
            } else if bytes_eq_slice(key, &MKEY_MANIFEST_B3) {
                5usize
            } else {
                return Err(StmtStageCoreError::InvalidManifestSchema);
            };
            let (vs, ve, nx) = match parse_plain_json_str(json, vp) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            str_spans[slot] = (vs, ve);
            *seen_mask = *seen_mask | (1u8 << (slot as u8));
            nx
        };
        let p4 = skip_json_ws(json, p3);
        if p4 >= json.len() {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        if json[p4] == 125u8 {
            return Ok(());
        }
        if json[p4] != 44u8 {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        let next_p = skip_json_ws(json, p4 + 1usize);
        if next_p <= p {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        p = next_p;
    }
    Err(StmtStageCoreError::InvalidManifestSchema)
}

/// Pure `#![no_std]` Verus-verified `base-oleans-manifest.json` parser, integrity auditor,
/// per-module hash resolver, and [`VerifiedBaseOleanManifestWitness`] minter.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_and_verify_base_olean_manifest_json(
    json: &[u8],
    closure_tag: u8,
    expected_lean_sha: &[u8],
    expected_liblean_sha: &[u8],
) -> Result<
    (
        VerifiedBaseOleanManifestWitness,
        [(usize, usize); 16],
        [(usize, usize); 16],
    ),
    StmtStageCoreError,
> {
    let expected_closure_bytes = closure_pinned_bytes_by_tag(closure_tag);
    let expected_closure_hex = encode_hex32_lower(&expected_closure_bytes);
    let expected_cache_key_raw = compute_base_olean_stage_cache_key_nostd(
        expected_lean_sha,
        expected_liblean_sha,
        &expected_closure_hex,
    );
    let expected_cache_key = encode_hex32_lower(&expected_cache_key_raw);
    if let Err(_) = validate_strict_json_document(json, STRICT_JSON_MAX_DEPTH) {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    let mut str_spans = [(0usize, 0usize); 6];
    let mut seen_mask: u8 = 0u8;
    let mut sha_ks = [(0usize, 0usize); 16];
    let mut sha_vs = [(0usize, 0usize); 16];
    let mut sha_cnt: usize = 0usize;
    let mut b3_ks = [(0usize, 0usize); 16];
    let mut b3_vs = [(0usize, 0usize); 16];
    let mut b3_cnt: usize = 0usize;
    let mut has_b3 = false;
    if let Err(e) = scan_manifest_top_fields(
        json,
        &mut str_spans,
        &mut seen_mask,
        &mut sha_ks,
        &mut sha_vs,
        &mut sha_cnt,
        &mut b3_ks,
        &mut b3_vs,
        &mut b3_cnt,
        &mut has_b3,
    ) {
        return Err(e);
    }
    if seen_mask != 127u8 {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    sort_span_map(json, sha_cnt, &mut sha_ks, &mut sha_vs);
    if has_b3 {
        sort_span_map(json, b3_cnt, &mut b3_ks, &mut b3_vs);
    }
    let (s0, e0) = str_spans[0];
    let (s1, e1) = str_spans[1];
    let (s2, e2) = str_spans[2];
    let (s3, e3) = str_spans[3];
    let (s4, e4) = str_spans[4];
    let (s5, e5) = str_spans[5];
    if s0 > e0
        || e0 > json.len()
        || s1 > e1
        || e1 > json.len()
        || s2 > e2
        || e2 > json.len()
        || s3 > e3
        || e3 > json.len()
        || s4 > e4
        || e4 > json.len()
        || s5 > e5
        || e5 > json.len()
    {
        return Err(StmtStageCoreError::InvalidManifestSchema);
    }
    let mut h = BaseOleanManifestDigestHasher::new();
    h.update_cstr(&json[s0..e0]);
    h.update_cstr(&json[s1..e1]);
    h.update_cstr(&json[s2..e2]);
    h.update_cstr(&json[s3..e3]);
    h.update_cstr(&json[s4..e4]);
    hash_span_map(&mut h, json, sha_cnt, &sha_ks, &sha_vs);
    if has_b3 {
        h.update_cstr(&MTAG_BLAKE3);
        hash_span_map(&mut h, json, b3_cnt, &b3_ks, &b3_vs);
    }
    let digest_hex = encode_hex32_lower(&h.finalize());
    let mod_cnt = closure_mod_count(closure_tag);
    let mi = BaseOleanManifestWitnessInput::new_sealed(
        bytes_eq_slice(&json[s0..e0], &BASE_OLEAN_MANIFEST_SCHEMA_V1_BYTES),
        bytes_eq_slice(&json[s0..e0], &BASE_OLEAN_MANIFEST_SCHEMA_V2_BYTES),
        has_b3,
        mod_cnt,
        sha_cnt,
        if has_b3 { b3_cnt } else { 0usize },
        bytes_eq_slice(&json[s2..e2], expected_lean_sha),
        bytes_eq_slice(&json[s3..e3], expected_liblean_sha),
        bytes_eq_slice(&json[s4..e4], &expected_closure_hex),
        bytes_eq_slice(&json[s1..e1], &expected_cache_key),
        bytes_eq_slice(&json[s5..e5], &digest_hex),
        expected_closure_bytes,
    );
    let witness = match verify_base_olean_manifest_witness(&mi) {
        Ok(w) => w,
        Err(e) => return Err(e),
    };
    let mut mod_sha = [(0usize, 0usize); 16];
    let mut mod_b3 = [(0usize, 0usize); 16];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mod_cnt <= 16usize,
            0usize <= i <= mod_cnt,
        decreases mod_cnt - i,
    ))]
    while i < mod_cnt {
        let target = closure_olean_bytes(closure_tag, i);
        match find_span_for_key(json, sha_cnt, &sha_ks, &sha_vs, target) {
            Some(sp) => mod_sha[i] = sp,
            None => return Err(StmtStageCoreError::InvalidManifestSchema),
        }
        if has_b3 {
            match find_span_for_key(json, b3_cnt, &b3_ks, &b3_vs, target) {
                Some(sp) => mod_b3[i] = sp,
                None => return Err(StmtStageCoreError::InvalidManifestSchema),
            }
        }
        i = i + 1usize;
    }
    Ok((witness, mod_sha, mod_b3))
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(_) => true,
        },
))]
fn put_bytes(out: &mut [u8], pos: &mut usize, src: &[u8]) -> Result<(), StmtStageCoreError> {
    let n = src.len();
    if n > out.len() - *pos {
        return Err(StmtStageCoreError::StageIo);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
            n - i <= out@.len() - *pos,
        decreases n - i,
    ))]
    while i < n {
        out[*pos] = src[i];
        *pos = *pos + 1usize;
        i = i + 1usize;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(_) => true,
        },
))]
fn put_json_kv_str(
    out: &mut [u8],
    pos: &mut usize,
    key: &[u8],
    val: &[u8],
    trailing_comma: bool,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = put_bytes(out, pos, &[34u8]) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, pos, key) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, pos, &[34u8, 58u8, 34u8]) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, pos, val) {
        return Err(e);
    }
    if trailing_comma {
        put_bytes(out, pos, &[34u8, 44u8])
    } else {
        put_bytes(out, pos, &[34u8])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(_) => true,
        },
))]
fn put_mod_map_json(
    out: &mut [u8],
    pos: &mut usize,
    key: &[u8],
    closure_tag: u8,
    mod_cnt: usize,
    hex_vals: &[&[u8]],
) -> Result<(), StmtStageCoreError> {
    if hex_vals.len() < mod_cnt {
        return Err(StmtStageCoreError::ModuleCountMismatch);
    }
    if let Err(e) = put_bytes(out, pos, &[34u8]) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, pos, key) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, pos, &[34u8, 58u8, 123u8]) {
        return Err(e);
    }
    let mut r: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= r <= mod_cnt,
            mod_cnt <= hex_vals@.len(),
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases mod_cnt - r,
    ))]
    while r < mod_cnt {
        let idx = closure_sorted_mod_idx(closure_tag, r);
        if idx >= hex_vals.len() {
            return Err(StmtStageCoreError::ModuleCountMismatch);
        }
        if hex_vals[idx].len() != 64usize {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        let mk = closure_olean_bytes(closure_tag, idx);
        if let Err(e) = put_json_kv_str(out, pos, mk, hex_vals[idx], r + 1usize < mod_cnt) {
            return Err(e);
        }
        r = r + 1usize;
    }
    put_bytes(out, pos, &[125u8, 44u8])
}

/// Pure `#![no_std]` Verus-verified V2 `base-oleans-manifest.json` encoder (derives pinned
/// closure digest & cache key and computes exact sorted-key `manifest_blake3` under
/// [`BASE_OLEAN_MANIFEST_DIGEST_DOMAIN`]).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len(),
            Err(_) => true,
        },
))]
pub fn encode_base_olean_manifest_v2_json(
    lean_sha: &[u8],
    liblean_sha: &[u8],
    closure_tag: u8,
    mod_sha_hex: &[&[u8]],
    mod_b3_hex: &[&[u8]],
    out: &mut [u8],
) -> Result<usize, StmtStageCoreError> {
    let mod_cnt = closure_mod_count(closure_tag);
    if mod_sha_hex.len() != mod_cnt || mod_b3_hex.len() != mod_cnt {
        return Err(StmtStageCoreError::ModuleCountMismatch);
    }
    let closure_hex = encode_hex32_lower(&closure_pinned_bytes_by_tag(closure_tag));
    let cache_key_raw =
        compute_base_olean_stage_cache_key_nostd(lean_sha, liblean_sha, &closure_hex);
    let cache_key = encode_hex32_lower(&cache_key_raw);
    let mut h = BaseOleanManifestDigestHasher::new();
    h.update_cstr(&BASE_OLEAN_MANIFEST_SCHEMA_V2_BYTES);
    h.update_cstr(&cache_key);
    h.update_cstr(lean_sha);
    h.update_cstr(liblean_sha);
    h.update_cstr(&closure_hex);
    let mut r: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= r <= mod_cnt,
            mod_cnt == mod_sha_hex@.len(),
            mod_cnt == mod_b3_hex@.len(),
        decreases mod_cnt - r,
    ))]
    while r < mod_cnt {
        let idx = closure_sorted_mod_idx(closure_tag, r);
        if idx >= mod_cnt {
            return Err(StmtStageCoreError::ModuleCountMismatch);
        }
        if mod_sha_hex[idx].len() != 64usize {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        h.update_kv(closure_olean_bytes(closure_tag, idx), mod_sha_hex[idx]);
        r = r + 1usize;
    }
    h.update_cstr(&MTAG_BLAKE3);
    r = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= r <= mod_cnt,
            mod_cnt == mod_sha_hex@.len(),
            mod_cnt == mod_b3_hex@.len(),
        decreases mod_cnt - r,
    ))]
    while r < mod_cnt {
        let idx = closure_sorted_mod_idx(closure_tag, r);
        if idx >= mod_cnt {
            return Err(StmtStageCoreError::ModuleCountMismatch);
        }
        if mod_b3_hex[idx].len() != 64usize {
            return Err(StmtStageCoreError::InvalidManifestSchema);
        }
        h.update_kv(closure_olean_bytes(closure_tag, idx), mod_b3_hex[idx]);
        r = r + 1usize;
    }
    let m_hex = encode_hex32_lower(&h.finalize());
    let mut pos: usize = 0usize;
    if let Err(e) = put_bytes(out, &mut pos, &[123u8]) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(
        out,
        &mut pos,
        &MKEY_SCHEMA,
        &BASE_OLEAN_MANIFEST_SCHEMA_V2_BYTES,
        true,
    ) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(out, &mut pos, &MKEY_CACHE_KEY, &cache_key, true) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(out, &mut pos, &MKEY_LEAN_SHA, lean_sha, true) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(out, &mut pos, &MKEY_LIBLEAN_SHA, liblean_sha, true) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(out, &mut pos, &MKEY_BASE_CLOSURE, &closure_hex, true) {
        return Err(e);
    }
    if let Err(e) = put_mod_map_json(
        out,
        &mut pos,
        &MKEY_OLEAN_SHA,
        closure_tag,
        mod_cnt,
        mod_sha_hex,
    ) {
        return Err(e);
    }
    if let Err(e) = put_mod_map_json(
        out,
        &mut pos,
        &MKEY_OLEAN_B3,
        closure_tag,
        mod_cnt,
        mod_b3_hex,
    ) {
        return Err(e);
    }
    if let Err(e) = put_json_kv_str(out, &mut pos, &MKEY_MANIFEST_B3, &m_hex, false) {
        return Err(e);
    }
    if let Err(e) = put_bytes(out, &mut pos, &[125u8]) {
        return Err(e);
    }
    Ok(pos)
}

/// Exact UTF-8 bytes of `"base-oleans-manifest.json"` (`25` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MF_FILE_BYTES: [u8; 25] = [
    98u8, 97u8, 115u8, 101u8, 45u8, 111u8, 108u8, 101u8, 97u8, 110u8, 115u8, 45u8, 109u8, 97u8,
    110u8, 105u8, 102u8, 101u8, 115u8, 116u8, 46u8, 106u8, 115u8, 111u8, 110u8,
];

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res >= 1u16))]
const fn pow2_u16(k: usize) -> u16 {
    match k {
        0usize => 1u16,
        1usize => 2u16,
        2usize => 4u16,
        3usize => 8u16,
        4usize => 16u16,
        5usize => 32u16,
        6usize => 64u16,
        7usize => 128u16,
        8usize => 256u16,
        9usize => 512u16,
        10usize => 1024u16,
        11usize => 2048u16,
        _ => 4096u16,
    }
}

/// Verus-verified classifier mapping an enumerated stage directory filename to its unique
/// bit (`1 << i`) inside the closed closure set `{<Mod_0>.olean, ..., base-oleans-manifest.json}`.
/// Any unlisted file fails closed with [`StmtStageCoreError::ExtraFileForbidden`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(bit) => bit != 0u16,
            Err(e) => e == StmtStageCoreError::ExtraFileForbidden,
        },
))]
pub fn classify_stage_dir_entry_bit(
    file_name: &[u8],
    closure_tag: u8,
) -> Result<u16, StmtStageCoreError> {
    let mod_cnt = closure_mod_count(closure_tag);
    if bytes_eq_slice(file_name, &MF_FILE_BYTES) {
        return Ok(pow2_u16(mod_cnt));
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mod_cnt <= 11usize,
            0usize <= i <= mod_cnt,
        decreases mod_cnt - i,
    ))]
    while i < mod_cnt {
        if bytes_eq_slice(file_name, closure_olean_bytes(closure_tag, i)) {
            return Ok(pow2_u16(i));
        }
        i = i + 1usize;
    }
    Err(StmtStageCoreError::ExtraFileForbidden)
}

/// Verus-verified completeness guard asserting that EVERY enumerated file in `closure_tag`
/// (all `<Mod>.olean` plus `base-oleans-manifest.json`) was observed in the stage directory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => true,
            Err(e) => e == StmtStageCoreError::MissingRequiredFile,
        },
))]
pub fn validate_stage_dir_entry_mask(
    seen_mask: u16,
    closure_tag: u8,
) -> Result<(), StmtStageCoreError> {
    let mod_cnt = closure_mod_count(closure_tag);
    let expected: u16 = pow2_u16(mod_cnt + 1usize) - 1u16;
    if seen_mask == expected {
        Ok(())
    } else {
        Err(StmtStageCoreError::MissingRequiredFile)
    }
}

/// Verus-verified validation of every module stem inside `closure_tag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_closure_module_names(closure_tag: u8) -> Result<(), StmtStageCoreError> {
    let mod_cnt = closure_mod_count(closure_tag);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mod_cnt <= 11usize,
            0usize <= i <= mod_cnt,
        decreases mod_cnt - i,
    ))]
    while i < mod_cnt {
        let f = closure_olean_bytes(closure_tag, i);
        if f.len() <= 6usize {
            return Err(StmtStageCoreError::InvalidModuleName);
        }
        if let Err(e) = validate_base_olean_module_name(&f[0..(f.len() - 6usize)]) {
            return Err(e);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Array-convenience wrapper around [`verify_consumer_stmt_spec_witness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_consumer_stmt_spec_witness_arr(
    ids: &[&[u8]; 7],
    flags: &ConsumerStmtSpecFlags,
) -> Result<VerifiedConsumerStmtSpecWitness, StmtStageCoreError> {
    verify_consumer_stmt_spec_witness(
        ids[0], ids[1], ids[2], ids[3], ids[4], ids[5], ids[6], flags,
    )
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `StoreWorldProg.mk`.
/// Dynamic AST slots: `[body_ast]` (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_prog_ops(
    num_slots: u64,
    frame_bytes: u64,
    ret_slot: u64,
    has_world_token: bool,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    let bs = if has_world_token {
        SYM_BOOL_TRUE
    } else {
        SYM_BOOL_FALSE
    };
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(SYM_SW_PROG_MK),
            StmtAstOp::Nat(num_slots),
            StmtAstOp::Nat(frame_bytes),
            StmtAstOp::Slot(0u8),
            StmtAstOp::Nat(ret_slot),
            StmtAstOp::Sym(bs),
            StmtAstOp::App(5u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_pair_list(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    xs: &[(usize, u64)],
) -> Result<(), StmtStageCoreError> {
    let n = xs.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == xs@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (a, b) = xs[i];
        if let Err(e) = push_slice(
            out,
            pos,
            &[
                StmtAstOp::Sym(SYM_LIST_CONS),
                StmtAstOp::Sym(SYM_PROD),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::App(2u8),
                StmtAstOp::Sym(SYM_PROD_MK),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::Nat(a as u64),
                StmtAstOp::Nat(b),
                StmtAstOp::App(4u8),
            ],
        ) {
            return Err(e);
        }
        i = i + 1usize;
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::App(2u8),
            StmtAstOp::App(1u8),
        ],
    ) {
        return Err(e);
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == xs@.len(),
            0usize <= j <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - j,
    ))]
    while j < n {
        if let Err(e) = push_op(out, pos, StmtAstOp::App(3u8)) {
            return Err(e);
        }
        j = j + 1usize;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_u3_list(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    xs: &[(usize, usize, u64)],
) -> Result<(), StmtStageCoreError> {
    let n = xs.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == xs@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (a, b, d) = xs[i];
        if let Err(e) = push_triple_elem(out, pos, a as u64, b as u64, d) {
            return Err(e);
        }
        i = i + 1usize;
    }
    push_triple_tail(out, pos, n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_ab_list(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    xs: &[(usize, u64, u64)],
) -> Result<(), StmtStageCoreError> {
    let n = xs.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == xs@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (a, b, d) = xs[i];
        if let Err(e) = push_triple_elem(out, pos, a as u64, b, d) {
            return Err(e);
        }
        i = i + 1usize;
    }
    push_triple_tail(out, pos, n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_triple_elem(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    a: u64,
    b: u64,
    d: u64,
) -> Result<(), StmtStageCoreError> {
    push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST_CONS),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::App(2u8),
            StmtAstOp::App(2u8),
            StmtAstOp::Sym(SYM_PROD_MK),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::App(2u8),
            StmtAstOp::Nat(a),
            StmtAstOp::Sym(SYM_PROD_MK),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Nat(b),
            StmtAstOp::Nat(d),
            StmtAstOp::App(4u8),
            StmtAstOp::App(4u8),
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(e) => e == StmtStageCoreError::AstBufferTooSmall,
        },
))]
fn push_triple_tail(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    n: usize,
) -> Result<(), StmtStageCoreError> {
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_PROD),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::App(2u8),
            StmtAstOp::App(2u8),
            StmtAstOp::App(1u8),
        ],
    ) {
        return Err(e);
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0usize <= j <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - j,
    ))]
    while j < n {
        if let Err(e) = push_op(out, pos, StmtAstOp::App(3u8)) {
            return Err(e);
        }
        j = j + 1usize;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(()) => *final(pos) <= final(out)@.len(),
            Err(_) => true,
        },
))]
fn push_table_list(
    out: &mut [StmtAstOp],
    pos: &mut usize,
    wt: &[(usize, usize, u64, u64)],
) -> Result<(), StmtStageCoreError> {
    let n = wt.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == wt@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        let (ptr, cap, stride, mc) = wt[i];
        let sh = match validate_writable_table_extent(ptr, cap, stride, mc) {
            Ok(v) => v,
            Err(_) => return Err(StmtStageCoreError::InvalidEntryPre),
        };
        if let Err(e) = push_slice(
            out,
            pos,
            &[
                StmtAstOp::Sym(SYM_LIST_CONS),
                StmtAstOp::Sym(SYM_TABLE_EXTENT_SPEC),
                StmtAstOp::Sym(SYM_TABLE_EXTENT_SPEC_MK),
                StmtAstOp::Nat(ptr as u64),
                StmtAstOp::Nat(cap as u64),
                StmtAstOp::Nat(sh as u64),
                StmtAstOp::Nat(mc),
                StmtAstOp::Sym(SYM_OPTION_NONE),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::App(1u8),
                StmtAstOp::Sym(SYM_OPTION_NONE),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::App(1u8),
                StmtAstOp::App(6u8),
            ],
        ) {
            return Err(e);
        }
        i = i + 1usize;
    }
    if let Err(e) = push_slice(
        out,
        pos,
        &[
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_TABLE_EXTENT_SPEC),
            StmtAstOp::App(1u8),
        ],
    ) {
        return Err(e);
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == wt@.len(),
            0usize <= j <= n,
            out@.len() == old(out)@.len(),
            *pos <= out@.len(),
        decreases n - j,
    ))]
    while j < n {
        if let Err(e) = push_op(out, pos, StmtAstOp::App(3u8)) {
            return Err(e);
        }
        j = j + 1usize;
    }
    Ok(())
}

/// Emit the exact Verus-verified [`StmtAstOp`] sequence for `StoreWorldEntryPre.mk`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_entry_pre_ops(
    rc: &[(usize, u64)],
    wc: &[(usize, u64)],
    rs: &[(usize, usize, u64)],
    wt: &[(usize, usize, u64, u64)],
    ab: &[(usize, u64, u64)],
    has_world_token: bool,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::Sym(SYM_SW_ENTRY_PRE_MK)) {
        return Err(e);
    }
    if let Err(e) = push_pair_list(out, &mut pos, rc) {
        return Err(e);
    }
    if let Err(e) = push_pair_list(out, &mut pos, wc) {
        return Err(e);
    }
    if let Err(e) = push_u3_list(out, &mut pos, rs) {
        return Err(e);
    }
    if let Err(e) = push_table_list(out, &mut pos, wt) {
        return Err(e);
    }
    if let Err(e) = push_ab_list(out, &mut pos, ab) {
        return Err(e);
    }
    let bs = if has_world_token {
        SYM_BOOL_TRUE
    } else {
        SYM_BOOL_FALSE
    };
    if let Err(e) = push_slice(out, &mut pos, &[StmtAstOp::Sym(bs), StmtAstOp::App(6u8)]) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn mem_region_sym_id(rc: MemRegionClass) -> u8 {
    match rc {
        MemRegionClass::Ram => 113u8,
        MemRegionClass::MmioVolatile => 114u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn load_width_sym_id(w: LoadWidth) -> u8 {
    match w {
        LoadWidth::U8 => 115u8,
        LoadWidth::U16 => 116u8,
        LoadWidth::U32 => 117u8,
        LoadWidth::U64 => 118u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn store_width_sym_id(w: StoreWidth) -> u8 {
    match w {
        StoreWidth::U8 => 119u8,
        StoreWidth::U16 => 120u8,
        StoreWidth::U32 => 121u8,
        StoreWidth::U64 => 122u8,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
const fn scalar_binop_sym_id(op: ScalarBinOp) -> u8 {
    match op {
        ScalarBinOp::Add => 123u8,
        ScalarBinOp::Sub => 124u8,
        ScalarBinOp::Mul => 125u8,
        ScalarBinOp::Band => 126u8,
        ScalarBinOp::Bor => 127u8,
        ScalarBinOp::Bxor => 128u8,
        ScalarBinOp::Shl => 129u8,
        ScalarBinOp::Shr => 130u8,
        ScalarBinOp::Eq => 131u8,
        ScalarBinOp::Ne => 132u8,
        ScalarBinOp::Ult => 133u8,
        ScalarBinOp::Ule => 134u8,
        ScalarBinOp::Slt => 135u8,
        ScalarBinOp::Sle => 136u8,
    }
}

/// Emit Verus-verified [`StmtAstOp`] sequence for `Nop`(0), `Copy`(1), `SetConst`(2),
/// `IfNz`(10), `ForLoop`(11), `Pair`(12); fails closed on `BreakIf` / unknown tag.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_stmt_ctrl_ops(
    tag: u8,
    a: u64,
    b: u64,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    let r = if tag == 0u8 {
        push_op(out, &mut pos, StmtAstOp::Sym(100u8))
    } else if tag == 1u8 {
        push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(101u8),
                StmtAstOp::Nat(a),
                StmtAstOp::Nat(b),
                StmtAstOp::App(2u8),
            ],
        )
    } else if tag == 2u8 {
        push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(102u8),
                StmtAstOp::Nat(a),
                StmtAstOp::Sym(SYM_BITVEC_OF_NAT),
                StmtAstOp::Nat(64u64),
                StmtAstOp::Nat(b),
                StmtAstOp::App(2u8),
                StmtAstOp::App(2u8),
            ],
        )
    } else if tag == 10u8 {
        push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(110u8),
                StmtAstOp::Nat(a),
                StmtAstOp::Slot(0u8),
                StmtAstOp::Slot(1u8),
                StmtAstOp::App(3u8),
            ],
        )
    } else if tag == 11u8 {
        push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(111u8),
                StmtAstOp::Nat(a),
                StmtAstOp::Nat(b),
                StmtAstOp::Slot(0u8),
                StmtAstOp::App(3u8),
            ],
        )
    } else if tag == 12u8 {
        push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(112u8),
                StmtAstOp::Slot(0u8),
                StmtAstOp::Slot(1u8),
                StmtAstOp::App(2u8),
            ],
        )
    } else {
        return Err(StmtStageCoreError::UnsupportedBreakIf);
    };
    if let Err(e) = r {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit Verus-verified [`StmtAstOp`] sequence for `StoreWorldStmt.binOp`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_stmt_binop_ops(
    op: ScalarBinOp,
    dst: usize,
    lhs: usize,
    rhs: usize,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(103u8),
            StmtAstOp::Sym(scalar_binop_sym_id(op)),
            StmtAstOp::Nat(dst as u64),
            StmtAstOp::Nat(lhs as u64),
            StmtAstOp::Nat(rhs as u64),
            StmtAstOp::App(4u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit Verus-verified [`StmtAstOp`] sequence for `StoreWorldStmt.load` / `loadBE`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_stmt_load_ops(
    be: bool,
    rc: MemRegionClass,
    width: LoadWidth,
    dst: usize,
    base: usize,
    idx: usize,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(if be { 105u8 } else { 104u8 }),
            StmtAstOp::Sym(mem_region_sym_id(rc)),
            StmtAstOp::Sym(load_width_sym_id(width)),
            StmtAstOp::Nat(dst as u64),
            StmtAstOp::Nat(base as u64),
            StmtAstOp::Nat(idx as u64),
            StmtAstOp::App(5u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit Verus-verified [`StmtAstOp`] sequence for `StoreWorldStmt.store` / `storeBE`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_stmt_store_ops(
    be: bool,
    rc: MemRegionClass,
    width: StoreWidth,
    base: usize,
    idx: usize,
    val: usize,
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(if be { 107u8 } else { 106u8 }),
            StmtAstOp::Sym(mem_region_sym_id(rc)),
            StmtAstOp::Sym(store_width_sym_id(width)),
            StmtAstOp::Nat(base as u64),
            StmtAstOp::Nat(idx as u64),
            StmtAstOp::Nat(val as u64),
            StmtAstOp::App(5u8),
        ],
    ) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}

/// Emit Verus-verified [`StmtAstOp`] sequence for `StoreWorldStmt.call` / `callSW`.
/// Dynamic strings: `[callee_hash_str]` (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len() && spec_ast_ops_stack_height(final(out)@.subrange(0, n as int)) == Some(1int),
            Err(_) => true,
        },
))]
pub fn emit_sw_stmt_call_ops(
    is_sw: bool,
    dst: usize,
    callee_idx: usize,
    args: &[usize],
    out: &mut [StmtAstOp],
) -> Result<usize, StmtStageCoreError> {
    let mut pos: usize = 0usize;
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(if is_sw { 109u8 } else { 108u8 }),
            StmtAstOp::Nat(dst as u64),
            StmtAstOp::Nat(callee_idx as u64),
            StmtAstOp::DynStr(0u8),
        ],
    ) {
        return Err(e);
    }
    let n = args.len();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == args@.len(),
            0usize <= i <= n,
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        if let Err(e) = push_slice(
            out,
            &mut pos,
            &[
                StmtAstOp::Sym(SYM_LIST_CONS),
                StmtAstOp::Sym(SYM_NAT),
                StmtAstOp::Nat(args[i] as u64),
            ],
        ) {
            return Err(e);
        }
        i = i + 1usize;
    }
    if let Err(e) = push_slice(
        out,
        &mut pos,
        &[
            StmtAstOp::Sym(SYM_LIST_NIL),
            StmtAstOp::Sym(SYM_NAT),
            StmtAstOp::App(1u8),
        ],
    ) {
        return Err(e);
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == args@.len(),
            0usize <= j <= n,
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases n - j,
    ))]
    while j < n {
        if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(3u8)) {
            return Err(e);
        }
        j = j + 1usize;
    }
    if let Err(e) = push_op(out, &mut pos, StmtAstOp::App(4u8)) {
        return Err(e);
    }
    if let Err(e) = verify_ast_ops_stack_safe(&out[0..pos]) {
        return Err(e);
    }
    Ok(pos)
}
