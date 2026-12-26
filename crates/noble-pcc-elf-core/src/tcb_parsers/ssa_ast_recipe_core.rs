//! Verus-verified Pure `#![no_std]` Zero-Dependency Noble SSA `.nssa` Flat-IR Parser,
//! Alpha-Normalized Canonical Merkle Encoding & Verification, Recipe Layer Identity &
//! Compatibility, and `T2_PORTABLE_BYTECODE` WASM Receipt/Disclosure/Execution Core
//! (`ssa_ast_recipe_core`).
//!
//! Shifts pure TCB invariants from `noble-ssa-ast::{parser, merkle}` and
//! `noble-verify-core::{recipe, wasm_t2}` left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (+6 `compile_fail,E0451` doctests):
//!   - [`VerifiedSsaParseWitness`] (minted ONLY by [`parse_nssa_program_core`])
//!   - [`VerifiedSsaMerkleWitness`] (minted ONLY by [`verify_ssa_merkle_v2_witness_core`],
//!     [`finalize_ssa_merkle_v2_node_core`], and [`finalize_ssa_program_digest_core`])
//!   - [`VerifiedRecipePlanWitness`] (minted ONLY by [`verify_recipe_layer_identity_core`],
//!     [`verify_recipe_caller_compat_core`], [`verify_wasm_t2_untrusted_receipt_core`], and
//!     [`verify_wasm_t2_live_token_admission_core`])
//! - Complete zero-alloc `#![no_std]` `.nssa` StoreWorld source scanner, 16,384-slot
//!   definite-assignment bitset with `if`/`else`/`else if`/`for` branch intersection and
//!   512-slot `NssaDefInitBitset` parity, bounded nesting depth (`<= 64`), whole-input
//!   exhaustion, and flat `CoreStmtEvent` emission.
//! - Canonical little-endian SSA statement/precondition encoders, hex byte codecs, streaming
//!   domain-separated `CoreDomainHasher` (backed by verified `Blake3CoreHasher`), and
//!   witness-gated Merkle v2 verification.
//! - Pure recipe 64-char lowercase BLAKE3 hex validation, 3-layer identity verification,
//!   caller import contract compatibility, and complete WASM T2 disclosure normalization,
//!   artifact/statement/receipt/LMS digesting, untrusted receipt auditing, live replay
//!   token admission, and verified interpreter execution precondition checks.
//!
//! Single-source design: every executable item is annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]` or
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use crate::nssa_merkle_core::{
    blake3_domain_hash_nostd, checked_usize_to_u32, def_init_after_for_loop, def_init_from_arity,
    encode_merkle_edge_builtin, encode_merkle_edge_sw, NssaDefInitBitset, NSSA_TAG_EDGE_SW_CALLEE,
    NSSA_TAG_EDGE_SW_IMPORT,
};
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::nssa_parser_core::{
    check_nssa_block_param_bounds, check_nssa_ident_and_nesting_depth, parse_nssa_u64_imm,
    strip_comment_end, trim_ascii_bounds, validate_nssa_var_name,
};
use crate::tcb_parsers::ssa_merkle_roles_core::{
    classify_close_brace_line, decode_hex_pair, encode_hex_byte, encode_verified_merkle_v2_header,
    map_nssa_parser_error_code, parse_asgn_rhs_split, parse_binop_stmt_spans, parse_call_stmt_full,
    parse_fn_header_full, parse_for_header_spans, parse_if_cond_span, parse_mem_access_full,
    parse_pre_directive, validate_merkle_v2_call_edge_binding, validate_nesting_and_stmt_budget,
    validate_nssa_source_full, verify_ssa_bitset_branch_join, verify_ssa_bitset_define,
    verify_ssa_bitset_read, verify_ssa_merkle_header, verify_ssa_merkle_node_digests, ByteOrder,
    LoadWidth, MemRegionClass, ParsedPreDirective, ScalarBinOp, SsaMerkleRolesCoreError,
    StoreWidth, ASGN_RHS_BINOP, ASGN_RHS_CALL, ASGN_RHS_CALL_SW, ASGN_RHS_COPY, ASGN_RHS_LOAD,
    CLOSE_BRACE_ELSE, CLOSE_BRACE_PLAIN, SSA_MAX_ARITY, SSA_MAX_FRAME_BYTES, SSA_MAX_NESTING_DEPTH,
    SSA_MAX_SLOTS, SSA_MAX_STMT_BUDGET, SSA_MERKLE_NODE_KIND_V2_BYTES, SSA_MERKLE_SCHEMA_V1_BYTES,
    SSA_MIN_SLOTS, STMT_TAG_BINOP, STMT_TAG_BREAK_IF, STMT_TAG_CALL, STMT_TAG_CALL_SW,
    STMT_TAG_COPY, STMT_TAG_FOR_LOOP, STMT_TAG_IF_NZ, STMT_TAG_LOAD, STMT_TAG_LOAD_BE,
    STMT_TAG_NOP, STMT_TAG_PAIR, STMT_TAG_SET_CONST, STMT_TAG_STORE, STMT_TAG_STORE_BE,
    SW_MERKLE_BODY_DOMAIN_BYTES, SW_MERKLE_V2_DOMAIN_BYTES,
};
use crate::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_wasm_body_ops, exec_wasm_ops_bounded,
    find_exported_func_core, init_func_locals_from_body, lookup_code_body_span_core,
    skip_code_body_locals_prefix, validate_wasm_module_core, WasmCoreOp, WasmCoreVal,
    WasmCoreValType, WasmCtrlFrame, WasmCtrlKind, WasmCtrlTarget, WasmExecOutcome,
    WasmImportAllowlistPolicy, WasmInterpError, WasmModuleSummary, WASM_CORE_PAGE_SIZE,
};
use crate::tcb_parsers::wasm_t2_admit_core::{
    verify_wasm_t2_admission, verify_wasm_t2_custody, verify_wasm_t2_disclosures,
    verify_wasm_t2_header, RESIDUAL_BROWSER_WASM_JIT, RESIDUAL_PHYSICAL_CPU_SILICON,
    RESIDUAL_PINNED_VERIFIER_BINARIES, WASM_T2_TIER_HOST_JIT, WASM_T2_TIER_VERIFIED_INTERP,
};

// ============================================================================
// Section 1: Constants, Error Codes, & Closed Error Types
// ============================================================================

/// Number of `u64` words in [`CoreFullDefInit`] (`256 * 64 == 16_384 == SSA_MAX_SLOTS`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_FULL_DEF_INIT_WORDS: usize = 256usize;

/// Maximum parse frame stack depth (`SSA_MAX_NESTING_DEPTH + 2 == 66`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_MAX_PARSE_FRAMES: usize = 66usize;

/// Frame kind tag for top-level function body.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_FRAME_TOP: u8 = 0u8;

/// Frame kind tag for `if` `then` branch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_FRAME_IF_THEN: u8 = 1u8;

/// Frame kind tag for `if` `else` branch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_FRAME_IF_ELSE: u8 = 2u8;

/// Frame kind tag for `for` loop body.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SSA_FRAME_FOR: u8 = 3u8;

/// Required lowercase hexadecimal length for BLAKE3-256 digests (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RECIPE_HEX64_LEN: usize = 64usize;

/// Maximum WASM T2 export identifier length in bytes (`128`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_MAX_EXPORT_IDENT_LEN: usize = 128usize;

/// Exact byte length of canonical WASM T2 LMS signing message (`70 + 7 * 32 == 294`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_LMS_MSG_LEN: usize = 294usize;

/// Total count of `ResidualAssumption` variants (`5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RESIDUAL_VARIANT_COUNT: usize = 5usize;

/// Residual tag: `PhysicalCpuSilicon` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_PHYSICAL_CPU: u8 = 0u8;

/// Residual tag: `MicroarchitecturalSideChannels` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_SIDE_CHANNELS: u8 = 1u8;

/// Residual tag: `PinnedExternalVerifierBinaries` (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_PINNED_VERIFIERS: u8 = 2u8;

/// Residual tag: `WasmHostJit` (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_HOST_JIT: u8 = 3u8;

/// Residual tag: `WasmVerifiedInterpreter` (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_VERIFIED_INTERP: u8 = 4u8;

/// Bitmask of the 3 baseline `ResidualAssumption` tags (`(1<<0) | (1<<1) | (1<<2) == 0x07`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_BASELINE_BITS: u8 = 0x07u8;

/// Bit for `WasmHostJit` in the 5-bit residual set mask (`1 << 3 == 0x08`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_HOST_JIT_BIT: u8 = 0x08u8;

/// Bit for `WasmVerifiedInterpreter` in the 5-bit residual set mask (`1 << 4 == 0x10`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_VERIFIED_INTERP_BIT: u8 = 0x10u8;

/// Execution mode tag for `HostWasmJit` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_MODE_TAG_HOST_JIT: u8 = 0u8;

/// Execution mode tag for `VerifiedWasmInterpCore` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_MODE_TAG_VERIFIED_INTERP: u8 = 1u8;

/// Recipe error code: invalid 64-char lowercase BLAKE3 hex digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECIPE_INVALID_DIGEST: &'static str = "E_RECIPE_INVALID_DIGEST";

/// Recipe error code: stale caller contract mismatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RECIPE_STALE_CALLER_CONTRACT: &'static str = "E_RECIPE_STALE_CALLER_CONTRACT";

/// Canonical SSA parser error codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_PARSE: &'static str = "E_SW_PARSE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_NESTING_TOO_DEEP: &'static str = "E_SW_NESTING_TOO_DEEP";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_UNINIT_VAR: &'static str = "E_SW_UNINIT_VAR";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_TRAILING_SOURCE: &'static str = "E_SW_TRAILING_SOURCE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_UNREACHABLE_AFTER_RET: &'static str = "E_SW_UNREACHABLE_AFTER_RET";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_BREAK_OUTSIDE_LOOP: &'static str = "E_SW_BREAK_OUTSIDE_LOOP";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CALL_UNKNOWN_HASH: &'static str = "E_CALL_UNKNOWN_HASH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_CALLEE_UNKNOWN_HASH: &'static str = "E_SW_CALLEE_UNKNOWN_HASH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_MERKLE_HEX: &'static str = "E_SW_MERKLE_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_MERKLE_HEADER_MISMATCH: &'static str = "E_SW_MERKLE_HEADER_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_MERKLE_UNKNOWN_CALLEE: &'static str = "E_SW_MERKLE_UNKNOWN_CALLEE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_SW_MERKLE_DUPLICATE_CALLEE_IDX: &'static str = "E_SW_MERKLE_DUPLICATE_CALLEE_IDX";

/// Canonical `T2_PORTABLE_BYTECODE` WASM string constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_TIER_CANONICAL: &'static str = "T2_PORTABLE_BYTECODE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_SEMANTICS_MODULE: &'static str = "NobleCoreWasmModuleSem";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_VALIDATOR_FN: &'static str = "NobleCoreWasmModuleSem.validateWasmModule";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_SOUNDNESS_THEOREM: &'static str =
    "NobleCoreWasmModuleSem.validateWasmModule_sound";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_BOUNDARY_CONST: &'static str = "NobleCoreWasmModuleSem.canonicalWasmT2Boundary";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_ARTIFACT_DOMAIN: &'static str = "noble-wasm-module-artifact/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_STATEMENT_DOMAIN: &'static str = "noble-wasm-t2-statement/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RECEIPT_DOMAIN: &'static str = "noble-wasm-t2-receipt/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RECEIPT_SCHEMA: &'static str = "noble-wasm-t2-receipt/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_STRUCTURAL_ONLY_MODE: &'static str = "structural_only_unverified";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_LIVE_REPLAYED_MODE: &'static str = "triple_kernel_live_replayed";
pub const WASM_T2_LMS_SIGN_DOMAIN: &'static [u8] = &WASM_T2_LMS_DOM_BYTES;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_NANODA_STACK_BYTES: u64 = 8_388_608u64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_PERMITTED_AXIOMS: [&'static str; 3] =
    ["propext", "Classical.choice", "Quot.sound"];

/// Canonical `T2_PORTABLE_BYTECODE` WASM error code constants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_TIER_FORBIDDEN: &'static str = "E_WASM_T2_TIER_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_MISSING_HOST_JIT_RESIDUAL: &'static str = "E_WASM_T2_MISSING_HOST_JIT_RESIDUAL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL: &'static str =
    "E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_MISSING_BASELINE_RESIDUAL: &'static str = "E_WASM_T2_MISSING_BASELINE_RESIDUAL";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_RESIDUAL_MISMATCH: &'static str = "E_WASM_T2_RESIDUAL_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_ROGUE_IMPORT: &'static str = "E_WASM_T2_ROGUE_IMPORT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_ULEB128_OVERFLOW: &'static str = "E_WASM_T2_ULEB128_OVERFLOW";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_UNGUARDED_WRAP: &'static str = "E_WASM_T2_UNGUARDED_WRAP";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_INVALID_MODULE: &'static str = "E_WASM_T2_INVALID_MODULE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_EXPORT_NOT_FOUND: &'static str = "E_WASM_T2_EXPORT_NOT_FOUND";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_INVALID_EXPORT_NAME: &'static str = "E_WASM_T2_INVALID_EXPORT_NAME";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_SEMANTICS_MISMATCH: &'static str = "E_WASM_T2_SEMANTICS_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_BINDING_MISMATCH: &'static str = "E_WASM_T2_BINDING_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_FORBIDDEN_AXIOM: &'static str = "E_WASM_T2_FORBIDDEN_AXIOM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_KERNEL_GATE_FAILED: &'static str = "E_WASM_T2_KERNEL_GATE_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_RECEIPT_DIGEST_MISMATCH: &'static str = "E_WASM_T2_RECEIPT_DIGEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_LMS_AUTH_FAILED: &'static str = "E_WASM_T2_LMS_AUTH_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN: &'static str = "E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_UNSUPPORTED_EXEC_MODE: &'static str = "E_WASM_T2_UNSUPPORTED_EXEC_MODE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_WASM_T2_EXECUTION_FAILED: &'static str = "E_WASM_T2_EXECUTION_FAILED";

/// Exact byte-array constants for Verus-verified comparisons and domain framing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_TIER_BYTES: [u8; 20] = [
    84u8, 50u8, 95u8, 80u8, 79u8, 82u8, 84u8, 65u8, 66u8, 76u8, 69u8, 95u8, 66u8, 89u8, 84u8, 69u8,
    67u8, 79u8, 68u8, 69u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_SEM_BYTES: [u8; 22] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 67u8, 111u8, 114u8, 101u8, 87u8, 97u8, 115u8, 109u8, 77u8,
    111u8, 100u8, 117u8, 108u8, 101u8, 83u8, 101u8, 109u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_THM_BYTES: [u8; 47] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 67u8, 111u8, 114u8, 101u8, 87u8, 97u8, 115u8, 109u8, 77u8,
    111u8, 100u8, 117u8, 108u8, 101u8, 83u8, 101u8, 109u8, 46u8, 118u8, 97u8, 108u8, 105u8, 100u8,
    97u8, 116u8, 101u8, 87u8, 97u8, 115u8, 109u8, 77u8, 111u8, 100u8, 117u8, 108u8, 101u8, 95u8,
    115u8, 111u8, 117u8, 110u8, 100u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_BND_BYTES: [u8; 46] = [
    78u8, 111u8, 98u8, 108u8, 101u8, 67u8, 111u8, 114u8, 101u8, 87u8, 97u8, 115u8, 109u8, 77u8,
    111u8, 100u8, 117u8, 108u8, 101u8, 83u8, 101u8, 109u8, 46u8, 99u8, 97u8, 110u8, 111u8, 110u8,
    105u8, 99u8, 97u8, 108u8, 87u8, 97u8, 115u8, 109u8, 84u8, 50u8, 66u8, 111u8, 117u8, 110u8,
    100u8, 97u8, 114u8, 121u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_ART_DOM_BYTES: [u8; 29] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 119u8, 97u8, 115u8, 109u8, 45u8, 109u8, 111u8, 100u8,
    117u8, 108u8, 101u8, 45u8, 97u8, 114u8, 116u8, 105u8, 102u8, 97u8, 99u8, 116u8, 47u8, 118u8,
    49u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_STM_DOM_BYTES: [u8; 26] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 119u8, 97u8, 115u8, 109u8, 45u8, 116u8, 50u8, 45u8,
    115u8, 116u8, 97u8, 116u8, 101u8, 109u8, 101u8, 110u8, 116u8, 47u8, 118u8, 49u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RCP_DOM_BYTES: [u8; 24] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 119u8, 97u8, 115u8, 109u8, 45u8, 116u8, 50u8, 45u8,
    114u8, 101u8, 99u8, 101u8, 105u8, 112u8, 116u8, 47u8, 118u8, 49u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_LMS_DOM_BYTES: [u8; 26] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 119u8, 97u8, 115u8, 109u8, 45u8, 116u8, 50u8, 45u8,
    108u8, 109u8, 115u8, 45u8, 97u8, 117u8, 116u8, 104u8, 47u8, 118u8, 49u8, 0u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_AXIOM_PROPEXT: [u8; 7] = [112u8, 114u8, 111u8, 112u8, 101u8, 120u8, 116u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_AXIOM_CHOICE: [u8; 16] = [
    67u8, 108u8, 97u8, 115u8, 115u8, 105u8, 99u8, 97u8, 108u8, 46u8, 99u8, 104u8, 111u8, 105u8,
    99u8, 101u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_AXIOM_QUOT: [u8; 10] = [
    81u8, 117u8, 111u8, 116u8, 46u8, 115u8, 111u8, 117u8, 110u8, 100u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_POL_DENY_BYTES: [u8; 18] = [
    112u8, 117u8, 114u8, 101u8, 78u8, 111u8, 73u8, 109u8, 112u8, 111u8, 114u8, 116u8, 80u8, 111u8,
    108u8, 105u8, 99u8, 121u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_POL_ENVMEM_BYTES: [u8; 19] = [
    101u8, 110u8, 118u8, 77u8, 101u8, 109u8, 111u8, 114u8, 121u8, 79u8, 110u8, 108u8, 121u8, 80u8,
    111u8, 108u8, 105u8, 99u8, 121u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_MODE_JIT_BYTES: [u8; 13] = [
    104u8, 111u8, 115u8, 116u8, 95u8, 119u8, 97u8, 115u8, 109u8, 95u8, 106u8, 105u8, 116u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_MODE_INTERP_BYTES: [u8; 25] = [
    118u8, 101u8, 114u8, 105u8, 102u8, 105u8, 101u8, 100u8, 95u8, 119u8, 97u8, 115u8, 109u8, 95u8,
    105u8, 110u8, 116u8, 101u8, 114u8, 112u8, 95u8, 99u8, 111u8, 114u8, 101u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_0_BYTES: [u8; 20] = [
    112u8, 104u8, 121u8, 115u8, 105u8, 99u8, 97u8, 108u8, 95u8, 99u8, 112u8, 117u8, 95u8, 115u8,
    105u8, 108u8, 105u8, 99u8, 111u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_1_BYTES: [u8; 32] = [
    109u8, 105u8, 99u8, 114u8, 111u8, 97u8, 114u8, 99u8, 104u8, 105u8, 116u8, 101u8, 99u8, 116u8,
    117u8, 114u8, 97u8, 108u8, 95u8, 115u8, 105u8, 100u8, 101u8, 95u8, 99u8, 104u8, 97u8, 110u8,
    110u8, 101u8, 108u8, 115u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_2_BYTES: [u8; 33] = [
    112u8, 105u8, 110u8, 110u8, 101u8, 100u8, 95u8, 101u8, 120u8, 116u8, 101u8, 114u8, 110u8, 97u8,
    108u8, 95u8, 118u8, 101u8, 114u8, 105u8, 102u8, 105u8, 101u8, 114u8, 95u8, 98u8, 105u8, 110u8,
    97u8, 114u8, 105u8, 101u8, 115u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_3_BYTES: [u8; 30] = [
    104u8, 111u8, 115u8, 116u8, 95u8, 119u8, 97u8, 115u8, 109u8, 95u8, 106u8, 105u8, 116u8, 95u8,
    111u8, 117u8, 116u8, 115u8, 105u8, 100u8, 101u8, 95u8, 108u8, 101u8, 97u8, 110u8, 95u8, 116u8,
    99u8, 98u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_4_BYTES: [u8; 25] = [
    119u8, 97u8, 115u8, 109u8, 95u8, 118u8, 101u8, 114u8, 105u8, 102u8, 105u8, 101u8, 100u8, 95u8,
    119u8, 105u8, 110u8, 116u8, 101u8, 114u8, 112u8, 114u8, 101u8, 116u8, 101u8,
];
/// Exact 25-byte `wasm_verified_interpreter` residual bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_RES_VERIFIED_INTERP_BYTES: [u8; 25] = [
    119u8, 97u8, 115u8, 109u8, 95u8, 118u8, 101u8, 114u8, 105u8, 102u8, 105u8, 101u8, 100u8, 95u8,
    105u8, 110u8, 116u8, 101u8, 114u8, 112u8, 114u8, 101u8, 116u8, 101u8, 114u8,
];

/// Exact `.nssa` keyword byte prefixes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_PRE_SPACE: [u8; 5] = [64u8, 112u8, 114u8, 101u8, 32u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_PRE_BARE: [u8; 4] = [64u8, 112u8, 114u8, 101u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_FOR_SPACE: [u8; 4] = [102u8, 111u8, 114u8, 32u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_IF_SPACE: [u8; 3] = [105u8, 102u8, 32u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_BREAK_IF_SPACE: [u8; 9] =
    [98u8, 114u8, 101u8, 97u8, 107u8, 95u8, 105u8, 102u8, 32u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_BUF_STORE: [u8; 9] =
    [98u8, 117u8, 102u8, 46u8, 115u8, 116u8, 111u8, 114u8, 101u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const NSSA_KW_RET_SPACE: [u8; 4] = [114u8, 101u8, 116u8, 32u8];

/// Closed fail-closed error enum for `ssa_ast_recipe_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SsaAstRecipeError {
    ParseError,
    NestingTooDeep,
    UninitVar,
    TrailingSource,
    UnreachableAfterRet,
    BreakOutsideLoop,
    CallUnknownHash,
    SwCalleeUnknownHash,
    CapacityExceeded,
    InvalidHex,
    MerkleHeaderMismatch,
    MerkleDigestMismatch,
    EmptyMerkleBody,
    MerkleSchemaInvalid,
    MerkleNodeKindInvalid,
    UnknownCalleeEdge,
    CalleeHashMismatch,
    DuplicateCalleeIdx,
    RecipeInvalidDigest,
    RecipeStaleCallerContract,
    WasmTierForbidden,
    WasmMissingHostJitResidual,
    WasmMissingVerifiedInterpResidual,
    WasmMissingBaselineResidual,
    WasmResidualMismatch,
    WasmRogueImport,
    WasmUleb128Overflow,
    WasmUnguardedWrap,
    WasmInvalidModule,
    WasmExportNotFound,
    WasmInvalidExportName,
    WasmSemanticsMismatch,
    WasmBindingMismatch,
    WasmForbiddenAxiom,
    WasmKernelGateFailed,
    WasmReceiptDigestMismatch,
    WasmLmsAuthFailed,
    WasmUnverifiedExecForbidden,
    WasmUnsupportedExecMode,
    WasmExecutionFailed,
    InvalidResidualTag,
    InvalidExecModeTag,
    U32Overflow,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SsaAstRecipeError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            SsaAstRecipeError::ParseError => E_SW_PARSE,
            SsaAstRecipeError::NestingTooDeep => E_SW_NESTING_TOO_DEEP,
            SsaAstRecipeError::UninitVar => E_SW_UNINIT_VAR,
            SsaAstRecipeError::TrailingSource => E_SW_TRAILING_SOURCE,
            SsaAstRecipeError::UnreachableAfterRet => E_SW_UNREACHABLE_AFTER_RET,
            SsaAstRecipeError::BreakOutsideLoop => E_SW_BREAK_OUTSIDE_LOOP,
            SsaAstRecipeError::CallUnknownHash => E_CALL_UNKNOWN_HASH,
            SsaAstRecipeError::SwCalleeUnknownHash => E_SW_CALLEE_UNKNOWN_HASH,
            SsaAstRecipeError::CapacityExceeded => E_SW_PARSE,
            SsaAstRecipeError::InvalidHex => E_SW_MERKLE_HEX,
            SsaAstRecipeError::MerkleHeaderMismatch => E_SW_MERKLE_HEADER_MISMATCH,
            SsaAstRecipeError::MerkleDigestMismatch => "E_SW_MERKLE_DIGEST_MISMATCH",
            SsaAstRecipeError::EmptyMerkleBody => "E_SW_MERKLE_EMPTY_BODY",
            SsaAstRecipeError::MerkleSchemaInvalid => "E_SW_MERKLE_SCHEMA",
            SsaAstRecipeError::MerkleNodeKindInvalid => "E_SW_MERKLE_NODE_KIND",
            SsaAstRecipeError::UnknownCalleeEdge => E_SW_MERKLE_UNKNOWN_CALLEE,
            SsaAstRecipeError::CalleeHashMismatch => "E_SW_MERKLE_CALLEE_HASH_MISMATCH",
            SsaAstRecipeError::DuplicateCalleeIdx => E_SW_MERKLE_DUPLICATE_CALLEE_IDX,
            SsaAstRecipeError::RecipeInvalidDigest => E_RECIPE_INVALID_DIGEST,
            SsaAstRecipeError::RecipeStaleCallerContract => E_RECIPE_STALE_CALLER_CONTRACT,
            SsaAstRecipeError::WasmTierForbidden => E_WASM_T2_TIER_FORBIDDEN,
            SsaAstRecipeError::WasmMissingHostJitResidual => E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
            SsaAstRecipeError::WasmMissingVerifiedInterpResidual => {
                E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL
            }
            SsaAstRecipeError::WasmMissingBaselineResidual => E_WASM_T2_MISSING_BASELINE_RESIDUAL,
            SsaAstRecipeError::WasmResidualMismatch => E_WASM_T2_RESIDUAL_MISMATCH,
            SsaAstRecipeError::WasmRogueImport => E_WASM_T2_ROGUE_IMPORT,
            SsaAstRecipeError::WasmUleb128Overflow => E_WASM_T2_ULEB128_OVERFLOW,
            SsaAstRecipeError::WasmUnguardedWrap => E_WASM_T2_UNGUARDED_WRAP,
            SsaAstRecipeError::WasmInvalidModule => E_WASM_T2_INVALID_MODULE,
            SsaAstRecipeError::WasmExportNotFound => E_WASM_T2_EXPORT_NOT_FOUND,
            SsaAstRecipeError::WasmInvalidExportName => E_WASM_T2_INVALID_EXPORT_NAME,
            SsaAstRecipeError::WasmSemanticsMismatch => E_WASM_T2_SEMANTICS_MISMATCH,
            SsaAstRecipeError::WasmBindingMismatch => E_WASM_T2_BINDING_MISMATCH,
            SsaAstRecipeError::WasmForbiddenAxiom => E_WASM_T2_FORBIDDEN_AXIOM,
            SsaAstRecipeError::WasmKernelGateFailed => E_WASM_T2_KERNEL_GATE_FAILED,
            SsaAstRecipeError::WasmReceiptDigestMismatch => E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
            SsaAstRecipeError::WasmLmsAuthFailed => E_WASM_T2_LMS_AUTH_FAILED,
            SsaAstRecipeError::WasmUnverifiedExecForbidden => E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
            SsaAstRecipeError::WasmUnsupportedExecMode => E_WASM_T2_UNSUPPORTED_EXEC_MODE,
            SsaAstRecipeError::WasmExecutionFailed => E_WASM_T2_EXECUTION_FAILED,
            SsaAstRecipeError::InvalidResidualTag => E_WASM_T2_RESIDUAL_MISMATCH,
            SsaAstRecipeError::InvalidExecModeTag => E_WASM_T2_UNSUPPORTED_EXEC_MODE,
            SsaAstRecipeError::U32Overflow => E_SW_PARSE,
        }
    }
}

/// Line-annotated parse error returned by [`parse_nssa_program_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParseError {
    pub error: SsaAstRecipeError,
    pub line_no: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreParseError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        self.error.error_code()
    }
}

/// Single-line result aliases for `pub fn` signatures.
pub type SsaParseResult = Result<VerifiedSsaParseWitness, CoreParseError>;
pub type SsaMerkleResult = Result<VerifiedSsaMerkleWitness, SsaAstRecipeError>;
pub type RecipePlanResult = Result<VerifiedRecipePlanWitness, SsaAstRecipeError>;
pub type CoreUnitResult = Result<(), SsaAstRecipeError>;
pub type CoreUsizeResult = Result<usize, SsaAstRecipeError>;
pub type CoreWasmSummaryResult = Result<WasmModuleSummary, SsaAstRecipeError>;
pub type CoreResidualsResult = Result<CoreCanonicalResidualSet, SsaAstRecipeError>;
pub type CoreBytes5Result = Result<[u8; 5], SsaAstRecipeError>;
pub type CoreBytes9Result = Result<[u8; 9], SsaAstRecipeError>;
pub type CoreBytes12Result = Result<[u8; 12], SsaAstRecipeError>;
pub type CoreBytes13Result = Result<[u8; 13], SsaAstRecipeError>;
pub type CoreBytes14Result = Result<[u8; 14], SsaAstRecipeError>;
pub type CoreBytes15Result = Result<[u8; 15], SsaAstRecipeError>;
pub type CoreBytes16Result = Result<[u8; 16], SsaAstRecipeError>;
pub type CoreBytes20Result = Result<[u8; 20], SsaAstRecipeError>;
pub type CoreBytes24Result = Result<[u8; 24], SsaAstRecipeError>;

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by [`parse_nssa_program_core`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness;
/// let _forged = VerifiedSsaParseWitness {
///     fn_name_lo: 0,
///     fn_name_hi: 1,
///     arity: 1,
///     num_slots: 4,
///     ret_slot: 0,
///     frame_bytes: 32,
///     pre_count: 0,
///     event_count: 0,
///     stmt_count: 0,
///     max_nesting_depth: 0,
///     line_count: 1,
///     last_line_idx: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaParseWitness;
/// let _forged_arity = VerifiedSsaParseWitness {
///     fn_name_lo: 0,
///     fn_name_hi: 0,
///     arity: 0,
///     num_slots: 0,
///     ret_slot: 99,
///     frame_bytes: 0,
///     pre_count: 0,
///     event_count: 0,
///     stmt_count: 0,
///     max_nesting_depth: 99,
///     line_count: 0,
///     last_line_idx: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaParseWitness {
    fn_name_lo: usize,
    fn_name_hi: usize,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    frame_bytes: usize,
    pre_count: usize,
    event_count: usize,
    stmt_count: usize,
    max_nesting_depth: usize,
    line_count: usize,
    last_line_idx: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaParseWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_fn_name_lo(*self)))]
    pub const fn fn_name_lo(&self) -> usize {
        self.fn_name_lo
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_fn_name_hi(*self)))]
    pub const fn fn_name_hi(&self) -> usize {
        self.fn_name_hi
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_arity(*self)))]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_num_slots(*self)))]
    pub const fn num_slots(&self) -> usize {
        self.num_slots
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_ret_slot(*self)))]
    pub const fn ret_slot(&self) -> usize {
        self.ret_slot
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_frame_bytes(*self)))]
    pub const fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_pre_count(*self)))]
    pub const fn pre_count(&self) -> usize {
        self.pre_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_event_count(*self)))]
    pub const fn event_count(&self) -> usize {
        self.event_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_stmt_count(*self)))]
    pub const fn stmt_count(&self) -> usize {
        self.stmt_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_max_nesting(*self)))]
    pub const fn max_nesting_depth(&self) -> usize {
        self.max_nesting_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_line_count(*self)))]
    pub const fn line_count(&self) -> usize {
        self.line_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_parse_last_line_idx(*self)))]
    pub const fn last_line_idx(&self) -> usize {
        self.last_line_idx
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn header(&self) -> (usize, usize, usize, usize) {
        (self.arity, self.num_slots, self.frame_bytes, self.ret_slot)
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ssa_merkle_v2_witness_core`],
/// [`finalize_ssa_merkle_v2_node_core`], and [`finalize_ssa_program_digest_core`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness;
/// let _forged = VerifiedSsaMerkleWitness {
///     arity: 1,
///     num_slots: 4,
///     ret_slot: 0,
///     edge_count: 0,
///     entry_pre_digest: [0u8; 32],
///     body_digest: [0u8; 32],
///     root_digest: [0u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedSsaMerkleWitness;
/// let _forged_root = VerifiedSsaMerkleWitness {
///     arity: 4,
///     num_slots: 16,
///     ret_slot: 1,
///     edge_count: 2,
///     entry_pre_digest: [0x11u8; 32],
///     body_digest: [0x22u8; 32],
///     root_digest: [0x33u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSsaMerkleWitness {
    arity: u32,
    num_slots: u32,
    ret_slot: u32,
    edge_count: u32,
    entry_pre_digest: [u8; 32],
    body_digest: [u8; 32],
    root_digest: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSsaMerkleWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_arity(*self)))]
    pub const fn arity(&self) -> u32 {
        self.arity
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_num_slots(*self)))]
    pub const fn num_slots(&self) -> u32 {
        self.num_slots
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_ret_slot(*self)))]
    pub const fn ret_slot(&self) -> u32 {
        self.ret_slot
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_merkle_edge_count(*self)))]
    pub const fn edge_count(&self) -> u32 {
        self.edge_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn entry_pre_digest(&self) -> [u8; 32] {
        self.entry_pre_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn body_digest(&self) -> [u8; 32] {
        self.body_digest
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn root_digest(&self) -> [u8; 32] {
        self.root_digest
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_recipe_layer_identity_core`],
/// [`verify_recipe_caller_compat_core`], [`verify_wasm_t2_untrusted_receipt_core`], and
/// [`verify_wasm_t2_live_token_admission_core`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness;
/// let _forged = VerifiedRecipePlanWitness {
///     layer_digests_valid: true,
///     contract_match: true,
///     wasm_t2_checked: true,
///     wasm_t2_live: true,
///     receipt_digest: [0u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::VerifiedRecipePlanWitness;
/// let _forged_live = VerifiedRecipePlanWitness {
///     layer_digests_valid: false,
///     contract_match: false,
///     wasm_t2_checked: true,
///     wasm_t2_live: true,
///     receipt_digest: [0xffu8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedRecipePlanWitness {
    layer_digests_valid: bool,
    contract_match: bool,
    wasm_t2_checked: bool,
    wasm_t2_live: bool,
    receipt_digest: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedRecipePlanWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_recipe_layer_valid(*self)))]
    pub const fn layer_digests_valid(&self) -> bool {
        self.layer_digests_valid
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_recipe_contract_match(*self)))]
    pub const fn contract_match(&self) -> bool {
        self.contract_match
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_recipe_wasm_checked(*self)))]
    pub const fn wasm_t2_checked(&self) -> bool {
        self.wasm_t2_checked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_recipe_wasm_live(*self)))]
    pub const fn wasm_t2_live(&self) -> bool {
        self.wasm_t2_live
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn receipt_digest(&self) -> [u8; 32] {
        self.receipt_digest
    }
}

// ============================================================================
// Section 3: POD Data Structures for Parser, Hasher & WASM T2
// ============================================================================

/// Byte span and 1-based line number of a non-empty, comment-stripped `.nssa` source line.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreNssaLineSpan {
    pub lo: usize,
    pub hi: usize,
    pub line_no: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreNssaLineSpan {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            lo: 0,
            hi: 0,
            line_no: 0,
        }
    }
}

/// Variable name byte span mapped to its de Bruijn slot index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreVarSlot {
    pub lo: usize,
    pub hi: usize,
    pub slot: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreVarSlot {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            lo: 0,
            hi: 0,
            slot: 0,
        }
    }
}

/// Full 16,384-slot (`256 * 64 == SSA_MAX_SLOTS`) definite-assignment bitset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreFullDefInit {
    pub words: [u64; SSA_FULL_DEF_INIT_WORDS],
}

/// Explicit control-flow frame for iterative Verus `.nssa` parsing (`depth <= 64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreParseFrame {
    pub kind: u8,
    pub auto_close_parent: bool,
    pub saved_dib: NssaDefInitBitset,
    pub saved_full: CoreFullDefInit,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreParseFrame {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn empty() -> Self {
        Self {
            kind: SSA_FRAME_TOP,
            auto_close_parent: false,
            saved_dib: NssaDefInitBitset { words: [0u64; 8] },
            saved_full: CoreFullDefInit {
                words: [0u64; SSA_FULL_DEF_INIT_WORDS],
            },
        }
    }
}

/// Flat `#![no_std]` POD statement/control-flow event emitted in exact source order by
/// [`parse_nssa_program_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreStmtEvent {
    Nop,
    SetConst(usize, u64),
    Copy(usize, usize),
    BinOp(ScalarBinOp, usize, usize, usize),
    Load(ByteOrder, MemRegionClass, LoadWidth, usize, usize, usize),
    Store(ByteOrder, MemRegionClass, StoreWidth, usize, usize, usize),
    Call(bool, usize, usize, usize, usize, [usize; 4], usize),
    BreakIf(usize),
    BeginIf(usize),
    BeginElse,
    EndIf,
    BeginFor(usize, usize),
    EndFor,
}

/// Deduplicated sorted canonical set of `ResidualAssumption` variant tags (`0..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreCanonicalResidualSet {
    pub tags: [u8; WASM_T2_RESIDUAL_VARIANT_COUNT],
    pub len: usize,
    pub bitmask: u8,
    pub disclosure_mask: u32,
}

/// POD view of untrusted WASM T2 receipt fields passed to [`verify_wasm_t2_untrusted_receipt_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreWasmT2ReceiptCheck<'a> {
    pub schema: &'a [u8],
    pub verification_tier: &'a [u8],
    pub semantics_module: &'a [u8],
    pub soundness_theorem: &'a [u8],
    pub claimed_digests: [[u8; 32]; 7],
    pub stmt_digests: [[u8; 32]; 7],
    pub recheck_raw: [u8; 32],
    pub recheck_artifact: [u8; 32],
    pub claimed_export: &'a [u8],
    pub stmt_export: &'a [u8],
    pub mode_tag: u8,
    pub claimed_residual_tags: &'a [u8],
    pub stmt_residual_tags: &'a [u8],
    pub axioms_ok: bool,
    pub nanoda_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub live_replayed: bool,
    pub has_claimed_receipt_blake3: bool,
    pub claimed_receipt_blake3: [u8; 32],
}

/// Pure Verus-verified domain-separated BLAKE3 streaming hasher (`#![no_std]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct CoreDomainHasher {
    inner: Blake3CoreHasher,
}

// ============================================================================
// Section 4: Spec Predicates & Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_parse_fn_name_lo(w: VerifiedSsaParseWitness) -> usize {
    w.fn_name_lo
}

pub closed spec fn spec_parse_fn_name_hi(w: VerifiedSsaParseWitness) -> usize {
    w.fn_name_hi
}

pub closed spec fn spec_parse_arity(w: VerifiedSsaParseWitness) -> usize {
    w.arity
}

pub closed spec fn spec_parse_num_slots(w: VerifiedSsaParseWitness) -> usize {
    w.num_slots
}

pub closed spec fn spec_parse_ret_slot(w: VerifiedSsaParseWitness) -> usize {
    w.ret_slot
}

pub closed spec fn spec_parse_frame_bytes(w: VerifiedSsaParseWitness) -> usize {
    w.frame_bytes
}

pub closed spec fn spec_parse_pre_count(w: VerifiedSsaParseWitness) -> usize {
    w.pre_count
}

pub closed spec fn spec_parse_event_count(w: VerifiedSsaParseWitness) -> usize {
    w.event_count
}

pub closed spec fn spec_parse_stmt_count(w: VerifiedSsaParseWitness) -> usize {
    w.stmt_count
}

pub closed spec fn spec_parse_max_nesting(w: VerifiedSsaParseWitness) -> usize {
    w.max_nesting_depth
}

pub closed spec fn spec_parse_line_count(w: VerifiedSsaParseWitness) -> usize {
    w.line_count
}

pub closed spec fn spec_parse_last_line_idx(w: VerifiedSsaParseWitness) -> usize {
    w.last_line_idx
}

pub open spec fn spec_parse_witness_wf(w: VerifiedSsaParseWitness) -> bool {
    1usize <= spec_parse_arity(w)
        && spec_parse_arity(w) <= SSA_MAX_ARITY
        && SSA_MIN_SLOTS <= spec_parse_num_slots(w)
        && spec_parse_num_slots(w) <= SSA_MAX_SLOTS
        && spec_parse_ret_slot(w) < spec_parse_num_slots(w)
        && spec_parse_frame_bytes(w) <= SSA_MAX_FRAME_BYTES
        && spec_parse_max_nesting(w) <= SSA_MAX_NESTING_DEPTH
        && spec_parse_stmt_count(w) <= SSA_MAX_STMT_BUDGET
        && spec_parse_last_line_idx(w) == spec_parse_line_count(w)
}

pub closed spec fn spec_merkle_arity(w: VerifiedSsaMerkleWitness) -> u32 {
    w.arity
}

pub closed spec fn spec_merkle_num_slots(w: VerifiedSsaMerkleWitness) -> u32 {
    w.num_slots
}

pub closed spec fn spec_merkle_ret_slot(w: VerifiedSsaMerkleWitness) -> u32 {
    w.ret_slot
}

pub closed spec fn spec_merkle_edge_count(w: VerifiedSsaMerkleWitness) -> u32 {
    w.edge_count
}

pub open spec fn spec_merkle_witness_wf(w: VerifiedSsaMerkleWitness) -> bool {
    1u32 <= spec_merkle_arity(w)
        && spec_merkle_arity(w) <= SSA_MAX_ARITY as u32
        && SSA_MIN_SLOTS as u32 <= spec_merkle_num_slots(w)
        && spec_merkle_num_slots(w) <= SSA_MAX_SLOTS as u32
        && spec_merkle_ret_slot(w) < spec_merkle_num_slots(w)
}

pub closed spec fn spec_recipe_layer_valid(w: VerifiedRecipePlanWitness) -> bool {
    w.layer_digests_valid
}

pub closed spec fn spec_recipe_contract_match(w: VerifiedRecipePlanWitness) -> bool {
    w.contract_match
}

pub closed spec fn spec_recipe_wasm_checked(w: VerifiedRecipePlanWitness) -> bool {
    w.wasm_t2_checked
}

pub closed spec fn spec_recipe_wasm_live(w: VerifiedRecipePlanWitness) -> bool {
    w.wasm_t2_live
}

pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

pub open spec fn spec_is_valid_hex64(s: Seq<u8>) -> bool {
    s.len() == RECIPE_HEX64_LEN
        && forall|i: int| 0 <= i < s.len() ==> spec_is_lower_hex_byte(#[trigger] s[i])
}

pub open spec fn spec_is_ascii_alnum_us_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x5au8)
        || (0x61u8 <= b && b <= 0x7au8)
        || b == 0x5fu8
}

pub open spec fn spec_is_ascii_alnum_us(s: Seq<u8>) -> bool {
    s.len() > 0
        && forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_alnum_us_byte(#[trigger] s[i])
}

pub open spec fn spec_is_valid_wasm_export_ident(s: Seq<u8>) -> bool {
    0 < s.len() && s.len() <= WASM_T2_MAX_EXPORT_IDENT_LEN && spec_is_ascii_alnum_us(s)
}

pub open spec fn spec_full_slot_defined(bs: CoreFullDefInit, slot: int) -> bool {
    0 <= slot < SSA_MAX_SLOTS as int
        && (((bs.words[slot / 64] >> ((slot % 64) as u64)) & 1u64) == 1u64)
}

pub open spec fn spec_full_subset(a: CoreFullDefInit, b: CoreFullDefInit) -> bool {
    forall|s: int| 0 <= s < SSA_MAX_SLOTS as int && spec_full_slot_defined(a, s)
        ==> spec_full_slot_defined(b, s)
}

pub open spec fn spec_residual_tag_valid(tag: u8) -> bool {
    tag < WASM_T2_RESIDUAL_VARIANT_COUNT as u8
}

pub open spec fn spec_mode_tag_valid(mode_tag: u8) -> bool {
    mode_tag == WASM_T2_MODE_TAG_HOST_JIT || mode_tag == WASM_T2_MODE_TAG_VERIFIED_INTERP
}

pub open spec fn spec_residual_set_has_mode_reqs(mode_tag: u8, bits: u8) -> bool {
    ((bits & WASM_T2_RES_BASELINE_BITS) == WASM_T2_RES_BASELINE_BITS)
        && if mode_tag == WASM_T2_MODE_TAG_HOST_JIT {
            (bits & WASM_T2_RES_HOST_JIT_BIT) != 0u8
        } else {
            mode_tag == WASM_T2_MODE_TAG_VERIFIED_INTERP
                && (bits & WASM_T2_RES_VERIFIED_INTERP_BIT) != 0u8
        }
}

pub open spec fn spec_digest32_eq(a: [u8; 32], b: [u8; 32]) -> bool {
    forall|i: int| 0 <= i < 32 ==> a[i] == b[i]
}

pub open spec fn spec_digest32_nonzero(d: [u8; 32]) -> bool {
    exists|i: int| 0 <= i < 32 && d[i] != 0u8
}

pub proof fn lemma_parse_witness_bounds(w: VerifiedSsaParseWitness)
    requires
        spec_parse_witness_wf(w),
    ensures
        spec_parse_arity(w) >= 1usize,
        spec_parse_arity(w) <= 4usize,
        spec_parse_num_slots(w) >= 4usize,
        spec_parse_num_slots(w) <= 16_384usize,
        spec_parse_ret_slot(w) < spec_parse_num_slots(w),
        spec_parse_max_nesting(w) <= 64usize,
        spec_parse_last_line_idx(w) == spec_parse_line_count(w),
{
}

pub proof fn lemma_merkle_witness_bounds(w: VerifiedSsaMerkleWitness)
    requires
        spec_merkle_witness_wf(w),
    ensures
        spec_merkle_arity(w) >= 1u32,
        spec_merkle_arity(w) <= 4u32,
        spec_merkle_num_slots(w) >= 4u32,
        spec_merkle_ret_slot(w) < spec_merkle_num_slots(w),
{
}

pub proof fn lemma_recipe_layer_witness_sound(w: VerifiedRecipePlanWitness)
    requires
        spec_recipe_layer_valid(w),
    ensures
        spec_recipe_layer_valid(w),
{
}

pub proof fn lemma_recipe_contract_match_implies_valid(w: VerifiedRecipePlanWitness)
    requires
        spec_recipe_layer_valid(w) && spec_recipe_contract_match(w),
    ensures
        spec_recipe_layer_valid(w) && spec_recipe_contract_match(w),
{
}

pub proof fn lemma_wasm_t2_live_requires_checked(w: VerifiedRecipePlanWitness)
    requires
        spec_recipe_wasm_live(w) ==> spec_recipe_wasm_checked(w),
        spec_recipe_wasm_live(w),
    ensures
        spec_recipe_wasm_checked(w),
{
}

pub proof fn lemma_lower_hex_is_alnum_us(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        spec_is_ascii_alnum_us_byte(b),
{
}

pub proof fn lemma_hex64_is_alnum_us(s: Seq<u8>)
    requires
        spec_is_valid_hex64(s),
    ensures
        spec_is_ascii_alnum_us(s),
{
    assert forall|i: int| 0 <= i < s.len() implies spec_is_ascii_alnum_us_byte(s[i]) by {
        lemma_lower_hex_is_alnum_us(s[i]);
    };
}

pub proof fn lemma_hex64_is_valid_export_ident(s: Seq<u8>)
    requires
        spec_is_valid_hex64(s),
    ensures
        spec_is_valid_wasm_export_ident(s),
{
    lemma_hex64_is_alnum_us(s);
}

pub proof fn lemma_empty_bytes_not_hex64(s: Seq<u8>)
    requires
        s.len() == 0,
    ensures
        !spec_is_valid_hex64(s),
{
}

pub proof fn lemma_empty_bytes_not_export_ident(s: Seq<u8>)
    requires
        s.len() == 0,
    ensures
        !spec_is_valid_wasm_export_ident(s),
{
}

pub proof fn lemma_oversized_export_ident_rejected(s: Seq<u8>)
    requires
        s.len() > WASM_T2_MAX_EXPORT_IDENT_LEN,
    ensures
        !spec_is_valid_wasm_export_ident(s),
{
}

pub proof fn lemma_uppercase_hex_rejected(b: u8)
    requires
        0x41u8 <= b && b <= 0x46u8,
    ensures
        !spec_is_lower_hex_byte(b),
{
}

pub proof fn lemma_host_jit_residuals_require_jit_bit(bits: u8)
    requires
        spec_residual_set_has_mode_reqs(WASM_T2_MODE_TAG_HOST_JIT, bits),
    ensures
        (bits & WASM_T2_RES_HOST_JIT_BIT) != 0u8,
        (bits & WASM_T2_RES_BASELINE_BITS) == WASM_T2_RES_BASELINE_BITS,
{
}

pub proof fn lemma_verified_interp_residuals_require_interp_bit(bits: u8)
    requires
        spec_residual_set_has_mode_reqs(WASM_T2_MODE_TAG_VERIFIED_INTERP, bits),
    ensures
        (bits & WASM_T2_RES_VERIFIED_INTERP_BIT) != 0u8,
        (bits & WASM_T2_RES_BASELINE_BITS) == WASM_T2_RES_BASELINE_BITS,
{
}

pub proof fn lemma_invalid_mode_tag_never_satisfies_reqs(mode_tag: u8, bits: u8)
    requires
        !spec_mode_tag_valid(mode_tag),
    ensures
        !spec_residual_set_has_mode_reqs(mode_tag, bits),
{
}

pub proof fn lemma_host_jit_missing_jit_rejected(bits: u8)
    requires
        (bits & WASM_T2_RES_HOST_JIT_BIT) == 0u8,
    ensures
        !spec_residual_set_has_mode_reqs(WASM_T2_MODE_TAG_HOST_JIT, bits),
{
}

pub proof fn lemma_verified_interp_missing_interp_rejected(bits: u8)
    requires
        (bits & WASM_T2_RES_VERIFIED_INTERP_BIT) == 0u8,
    ensures
        !spec_residual_set_has_mode_reqs(WASM_T2_MODE_TAG_VERIFIED_INTERP, bits),
{
}

pub proof fn lemma_baseline_omission_rejected(mode_tag: u8, bits: u8)
    requires
        (bits & WASM_T2_RES_BASELINE_BITS) != WASM_T2_RES_BASELINE_BITS,
    ensures
        !spec_residual_set_has_mode_reqs(mode_tag, bits),
{
}

pub proof fn lemma_full_subset_reflexive(a: CoreFullDefInit)
    ensures
        spec_full_subset(a, a),
{
}

pub proof fn lemma_full_subset_transitive(
    a: CoreFullDefInit,
    b: CoreFullDefInit,
    c: CoreFullDefInit,
)
    requires
        spec_full_subset(a, b),
        spec_full_subset(b, c),
    ensures
        spec_full_subset(a, c),
{
}

pub proof fn lemma_bit_set_preserves_and_sets(w: u64, b: u64)
    requires
        b < 64u64,
    ensures
        (((w | (1u64 << b)) >> b) & 1u64) == 1u64,
        forall|k: u64| k < 64u64 && (((w >> k) & 1u64) == 1u64)
            ==> ((((w | (1u64 << b)) >> k) & 1u64) == 1u64),
{
    assert((((w | (1u64 << b)) >> b) & 1u64) == 1u64) by (bit_vector)
        requires
            b < 64u64;
    assert forall|k: u64| k < 64u64 && (((w >> k) & 1u64) == 1u64) implies (
        (((w | (1u64 << b)) >> k) & 1u64) == 1u64
    ) by {
        assert((((w | (1u64 << b)) >> k) & 1u64) == 1u64) by (bit_vector)
            requires
                b < 64u64,
                k < 64u64,
                ((w >> k) & 1u64) == 1u64;
    };
}

pub proof fn lemma_bit_and_characterization(a: u64, b: u64, k: u64)
    requires
        k < 64u64,
    ensures
        ((((a & b) >> k) & 1u64) == 1u64) <==> ((((a >> k) & 1u64) == 1u64)
            && (((b >> k) & 1u64) == 1u64)),
{
    assert(((((a & b) >> k) & 1u64) == 1u64) <==> ((((a >> k) & 1u64) == 1u64)
        && (((b >> k) & 1u64) == 1u64))) by (bit_vector)
        requires
            k < 64u64;
}

pub proof fn lemma_zero_word_no_bits(k: u64)
    requires
        k < 64u64,
    ensures
        ((0u64 >> k) & 1u64) == 0u64,
{
    assert(((0u64 >> k) & 1u64) == 0u64) by (bit_vector)
        requires
            k < 64u64;
}

pub proof fn lemma_digest32_eq_reflexive(a: [u8; 32])
    ensures
        spec_digest32_eq(a, a),
{
}

pub proof fn lemma_digest32_eq_symmetric(a: [u8; 32], b: [u8; 32])
    requires
        spec_digest32_eq(a, b),
    ensures
        spec_digest32_eq(b, a),
{
}

pub proof fn lemma_digest32_eq_transitive(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    requires
        spec_digest32_eq(a, b),
        spec_digest32_eq(b, c),
    ensures
        spec_digest32_eq(a, c),
{
}

pub proof fn lemma_zero_digest_is_not_nonzero(d: [u8; 32])
    requires
        forall|i: int| 0 <= i < 32 ==> d[i] == 0u8,
    ensures
        !spec_digest32_nonzero(d),
{
}

pub proof fn lemma_lms_msg_len_exact()
    ensures
        WASM_T2_LMS_DOM_BYTES.len() + WASM_T2_TIER_BYTES.len() + 1usize
            + WASM_T2_SEM_BYTES.len() + 1usize + 7usize * 32usize == WASM_T2_LMS_MSG_LEN,
{
}

pub proof fn lemma_full_def_init_words_capacity()
    ensures
        SSA_FULL_DEF_INIT_WORDS * 64usize == SSA_MAX_SLOTS,
{
}

pub proof fn lemma_parse_frames_capacity()
    ensures
        SSA_MAX_PARSE_FRAMES == SSA_MAX_NESTING_DEPTH + 2usize,
{
}

pub proof fn lemma_residual_tags_cover_five()
    ensures
        spec_residual_tag_valid(WASM_T2_RES_PHYSICAL_CPU),
        spec_residual_tag_valid(WASM_T2_RES_SIDE_CHANNELS),
        spec_residual_tag_valid(WASM_T2_RES_PINNED_VERIFIERS),
        spec_residual_tag_valid(WASM_T2_RES_HOST_JIT),
        spec_residual_tag_valid(WASM_T2_RES_VERIFIED_INTERP),
        !spec_residual_tag_valid(5u8),
{
}

pub proof fn lemma_mode_tags_cover_two()
    ensures
        spec_mode_tag_valid(WASM_T2_MODE_TAG_HOST_JIT),
        spec_mode_tag_valid(WASM_T2_MODE_TAG_VERIFIED_INTERP),
        !spec_mode_tag_valid(2u8),
{
}

} // verus!

// ============================================================================
// Section 5: Core Byte Helpers, Hex Codecs, & Streaming CoreDomainHasher
// ============================================================================

/// Exact byte-slice equality in Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> (a@ == b@)
))]
pub fn core_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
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
        i = i + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Exact byte-slice prefix check in Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> (hay@.len() >= pfx@.len() && hay@.subrange(0, pfx@.len() as int) == pfx@)
))]
pub fn core_bytes_starts_with(hay: &[u8], pfx: &[u8]) -> bool {
    if hay.len() < pfx.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= pfx@.len(),
            pfx@.len() <= hay@.len(),
            forall|k: int| 0 <= k < i ==> hay@[k] == pfx@[k],
        decreases pfx@.len() - i,
    ))]
    while i < pfx.len() {
        if hay[i] != pfx[i] {
            return false;
        }
        i = i + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(hay@.subrange(0, pfx@.len() as int) =~= pfx@);
    }
    true
}

/// Compare two subranges `src[a_lo..a_hi]` and `src[b_lo..b_hi]` for byte equality.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        a_lo <= a_hi <= src@.len(),
        b_lo <= b_hi <= src@.len(),
    ensures
        res <==> (src@.subrange(a_lo as int, a_hi as int)
            == src@.subrange(b_lo as int, b_hi as int)),
))]
pub fn core_subranges_eq(src: &[u8], a_lo: usize, a_hi: usize, b_lo: usize, b_hi: usize) -> bool {
    let alen = a_hi - a_lo;
    let blen = b_hi - b_lo;
    if alen != blen {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(src@.subrange(a_lo as int, a_hi as int).len()
                != src@.subrange(b_lo as int, b_hi as int).len());
        }
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= alen,
            alen == blen,
            a_lo + alen == a_hi <= src@.len(),
            b_lo + blen == b_hi <= src@.len(),
            forall|k: int|
                0 <= k < i ==> #[trigger] src@[a_lo as int + k] == src@[b_lo as int + k],
        decreases alen - i,
    ))]
    while i < alen {
        if src[a_lo + i] != src[b_lo + i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(src@.subrange(a_lo as int, a_hi as int)[i as int]
                    != src@.subrange(b_lo as int, b_hi as int)[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < alen implies (
            src@.subrange(a_lo as int, a_hi as int)[k]
                == src@.subrange(b_lo as int, b_hi as int)[k]
        ) by {
            assert(src@[a_lo as int + k] == src@[b_lo as int + k]);
        };
        assert(src@.subrange(a_lo as int, a_hi as int)
            =~= src@.subrange(b_lo as int, b_hi as int));
    }
    true
}

/// Check whether a 32-byte digest is non-zero.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_digest32_nonzero(*d)
))]
pub fn is_nonzero_digest32(d: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> d[k] == 0u8,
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

/// Check exact equality of two 32-byte digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_digest32_eq(*a, *b)
))]
pub fn digest32_eq_core(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> a[k] == b[k],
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

/// Check whether a byte is ASCII alphanumeric or underscore (`[0-9A-Za-z_]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_is_ascii_alnum_us_byte(b)
))]
pub const fn is_ascii_alnum_us_byte(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8)
        || (b >= 0x41u8 && b <= 0x5au8)
        || (b >= 0x61u8 && b <= 0x7au8)
        || b == 0x5fu8
}

/// Check whether a non-empty byte slice consists solely of `[0-9A-Za-z_]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_is_ascii_alnum_us(bs@)
))]
pub fn is_ascii_alnum_us_bytes(bs: &[u8]) -> bool {
    if bs.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bs@.len(),
            forall|k: int| 0 <= k < i ==> spec_is_ascii_alnum_us_byte(bs@[k]),
        decreases bs@.len() - i,
    ))]
    while i < bs.len() {
        if !is_ascii_alnum_us_byte(bs[i]) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Encode `bs` into lowercase ASCII hex bytes inside `out` (requires `out.len() >= bs.len() * 2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n == bs@.len() * 2 && n <= final(out)@.len(),
            Err(_) => true,
        }
))]
pub fn encode_hex_bytes_into(bs: &[u8], out: &mut [u8]) -> CoreUsizeResult {
    let out_len = out.len();
    if bs.len() > out_len / 2 {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bs@.len(),
            out@.len() == old(out)@.len(),
            out_len == out@.len(),
            bs@.len() * 2 <= out_len,
        decreases bs@.len() - i,
    ))]
    while i < bs.len() {
        let (hi, lo) = encode_hex_byte(bs[i]);
        let pos = i + i;
        out[pos] = hi;
        out[pos + 1] = lo;
        i = i + 1;
    }
    Ok(bs.len() + bs.len())
}

/// Encode a 32-byte digest into exact 64 lowercase ASCII hex bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_digest32_hex_bytes(d: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    ))]
    while i < 32 {
        let (hi, lo) = encode_hex_byte(d[i]);
        out[i * 2] = hi;
        out[i * 2 + 1] = lo;
        i = i + 1;
    }
    out
}

/// Decode an even-length ASCII hex byte slice into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n * 2 == hex@.len() && n <= final(out)@.len(),
            Err(_) => true,
        }
))]
pub fn decode_hex_bytes_into(hex: &[u8], out: &mut [u8]) -> CoreUsizeResult {
    let hex_len = hex.len();
    if hex_len % 2 != 0 {
        return Err(SsaAstRecipeError::InvalidHex);
    }
    let n = hex_len / 2;
    if n > out.len() {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            out@.len() == old(out)@.len(),
            hex_len == hex@.len(),
            n * 2 == hex_len,
            n <= out@.len(),
        decreases n - i,
    ))]
    while i < n {
        let pos = i + i;
        let b = match decode_hex_pair(hex[pos], hex[pos + 1]) {
            Ok(v) => v,
            Err(_) => return Err(SsaAstRecipeError::InvalidHex),
        };
        out[i] = b;
        i = i + 1;
    }
    Ok(n)
}

/// Encode `u32` as 4 little-endian bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_u32_to_le_bytes(v: u32) -> [u8; 4] {
    [
        (v & 0xffu32) as u8,
        ((v >> 8u32) & 0xffu32) as u8,
        ((v >> 16u32) & 0xffu32) as u8,
        ((v >> 24u32) & 0xffu32) as u8,
    ]
}

/// Encode `u16` as 2 little-endian bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_u16_to_le_bytes(v: u16) -> [u8; 2] {
    [(v & 0xffu16) as u8, ((v >> 8u16) & 0xffu16) as u8]
}

/// Encode `u64` as 8 little-endian bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_u64_to_le_bytes(v: u64) -> [u8; 8] {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreDomainHasher {
    /// Construct a raw BLAKE3 streaming hasher initialized with `prefix`.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_raw(prefix: &[u8]) -> Self {
        let mut inner = Blake3CoreHasher::new();
        inner.update(prefix);
        Self { inner }
    }

    /// Construct a domain-separated BLAKE3 streaming hasher (`domain || 0x00`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new_domain(domain: &[u8]) -> Self {
        let mut inner = Blake3CoreHasher::new();
        inner.update(domain);
        inner.update_byte(0u8);
        Self { inner }
    }

    /// Feed raw bytes.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_bytes(&mut self, bs: &[u8]) {
        self.inner.update(bs);
    }

    /// Feed a single byte.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_byte(&mut self, b: u8) {
        self.inner.update_byte(b);
    }

    /// Feed a boolean byte (`0` or `1`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_bool(&mut self, v: bool) {
        self.inner.update_byte(if v { 1u8 } else { 0u8 });
    }

    /// Feed a `u16` in little-endian byte order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_u16_le(&mut self, v: u16) {
        let b = core_u16_to_le_bytes(v);
        self.inner.update(&b);
    }

    /// Feed a `u32` in little-endian byte order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_u32_le(&mut self, v: u32) {
        let b = core_u32_to_le_bytes(v);
        self.inner.update(&b);
    }

    /// Feed a `u64` in little-endian byte order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_u64_le(&mut self, v: u64) {
        self.inner.update_u64_le(v);
    }

    /// Feed a NUL-terminated byte slice (`bs || 0x00`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_cstr(&mut self, bs: &[u8]) {
        self.inner.update(bs);
        self.inner.update_byte(0u8);
    }

    /// Feed a length-prefixed byte slice (`u64_le(bs.len()) || bs`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_len_prefixed(&mut self, bs: &[u8]) {
        self.inner.update_len_prefixed(bs);
    }

    /// Feed a length-prefixed NUL-terminated byte slice (`u64_le(bs.len()) || bs || 0x00`).
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_len_prefixed_cstr(&mut self, bs: &[u8]) {
        self.inner.update_len_prefixed(bs);
        self.inner.update_byte(0u8);
    }

    /// Feed a slice of byte slices sequentially.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_slices(&mut self, ps: &[&[u8]]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= ps@.len(),
            decreases ps@.len() - i,
        ))]
        while i < ps.len() {
            self.inner.update(ps[i]);
            i = i + 1;
        }
    }

    /// Feed a slice of 32-byte digests sequentially.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_digests(&mut self, ds: &[[u8; 32]]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= ds@.len(),
            decreases ds@.len() - i,
        ))]
        while i < ds.len() {
            self.inner.update(&ds[i]);
            i = i + 1;
        }
    }

    /// Feed a slice of `u64` values in little-endian order.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_u64_slice(&mut self, vs: &[u64]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= vs@.len(),
            decreases vs@.len() - i,
        ))]
        while i < vs.len() {
            self.inner.update_u64_le(vs[i]);
            i = i + 1;
        }
    }

    /// Feed a slice of `&str` values as length-prefixed byte strings.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_str_lp_slice(&mut self, xs: &[&str]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= xs@.len(),
            decreases xs@.len() - i,
        ))]
        while i < xs.len() {
            self.update_len_prefixed(xs[i].as_bytes());
            i = i + 1;
        }
    }

    /// Feed a slice of `&str` values as length-prefixed NUL-terminated byte strings.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn update_str_lpc_slice(&mut self, xs: &[&str]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= xs@.len(),
            decreases xs@.len() - i,
        ))]
        while i < xs.len() {
            self.update_len_prefixed_cstr(xs[i].as_bytes());
            i = i + 1;
        }
    }

    /// Finalize and return the 32-byte BLAKE3-256 digest.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize(&self) -> [u8; 32] {
        self.inner.finalize()
    }
}

/// Compute BLAKE3-256 over a sequence of byte slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn blake3_slices_core(ps: &[&[u8]]) -> [u8; 32] {
    let mut h = CoreDomainHasher::new_raw(&[]);
    h.update_slices(ps);
    h.finalize()
}

// ============================================================================
// Section 6: Verus-Verified Recipe Layer Identity & Compatibility
// ============================================================================

/// Validate an exact 64-byte lowercase hexadecimal BLAKE3-256 digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> spec_is_valid_hex64(bs@)
))]
pub fn validate_recipe_blake3_hex64(bs: &[u8]) -> CoreUnitResult {
    if bs.len() != RECIPE_HEX64_LEN {
        return Err(SsaAstRecipeError::RecipeInvalidDigest);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bs@.len(),
            bs@.len() == RECIPE_HEX64_LEN,
            forall|k: int| 0 <= k < i ==> spec_is_lower_hex_byte(bs@[k]),
        decreases bs@.len() - i,
    ))]
    while i < bs.len() {
        let b = bs[i];
        let ok = (b >= 0x30u8 && b <= 0x39u8) || (b >= 0x61u8 && b <= 0x66u8);
        if !ok {
            return Err(SsaAstRecipeError::RecipeInvalidDigest);
        }
        i = i + 1;
    }
    Ok(())
}

/// Verify a 3-layer `RecipeLayerIdentity` (`canonical_ssa_blake3`, `contract_id`, `abi_id`)
/// and mint [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_is_valid_hex64(ssa_hex@)
                && spec_is_valid_hex64(contract_hex@)
                && spec_is_valid_hex64(abi_hex@)
                && spec_recipe_layer_valid(w),
            Err(_) => !spec_is_valid_hex64(ssa_hex@)
                || !spec_is_valid_hex64(contract_hex@)
                || !spec_is_valid_hex64(abi_hex@),
        }
))]
pub fn verify_recipe_layer_identity_core(
    ssa_hex: &[u8],
    contract_hex: &[u8],
    abi_hex: &[u8],
) -> RecipePlanResult {
    validate_recipe_blake3_hex64(ssa_hex)?;
    validate_recipe_blake3_hex64(contract_hex)?;
    validate_recipe_blake3_hex64(abi_hex)?;
    Ok(VerifiedRecipePlanWitness {
        layer_digests_valid: true,
        contract_match: false,
        wasm_t2_checked: false,
        wasm_t2_live: false,
        receipt_digest: [0u8; 32],
    })
}

/// Verify caller import compatibility (`expected_contract == contract_hex`) across valid
/// 64-hex layer digests and mint [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_is_valid_hex64(expected_contract@)
                && spec_is_valid_hex64(ssa_hex@)
                && spec_is_valid_hex64(contract_hex@)
                && spec_is_valid_hex64(abi_hex@)
                && expected_contract@ == contract_hex@
                && spec_recipe_layer_valid(w)
                && spec_recipe_contract_match(w),
            Err(_) => !spec_is_valid_hex64(expected_contract@)
                || !spec_is_valid_hex64(ssa_hex@)
                || !spec_is_valid_hex64(contract_hex@)
                || !spec_is_valid_hex64(abi_hex@)
                || expected_contract@ != contract_hex@,
        }
))]
pub fn verify_recipe_caller_compat_core(
    expected_contract: &[u8],
    ssa_hex: &[u8],
    contract_hex: &[u8],
    abi_hex: &[u8],
) -> RecipePlanResult {
    validate_recipe_blake3_hex64(expected_contract)?;
    let _id = verify_recipe_layer_identity_core(ssa_hex, contract_hex, abi_hex)?;
    if !core_bytes_eq(expected_contract, contract_hex) {
        return Err(SsaAstRecipeError::RecipeStaleCallerContract);
    }
    Ok(VerifiedRecipePlanWitness {
        layer_digests_valid: true,
        contract_match: true,
        wasm_t2_checked: false,
        wasm_t2_live: false,
        receipt_digest: [0u8; 32],
    })
}

// ============================================================================
// Section 7: Verus-Verified `.nssa` Full Flat-IR Parser
// ============================================================================

/// Create an empty 16,384-slot definite-assignment bitset.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|s: int| 0 <= s < SSA_MAX_SLOTS as int ==> !spec_full_slot_defined(res, s)
))]
pub fn full_def_init_empty() -> CoreFullDefInit {
    let res = CoreFullDefInit {
        words: [0u64; SSA_FULL_DEF_INIT_WORDS],
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: int| 0 <= s < SSA_MAX_SLOTS as int implies !spec_full_slot_defined(
            res, s
        ) by {
            lemma_zero_word_no_bits((s % 64) as u64);
        };
    }
    res
}

/// Mark `slot` as defined in the 16,384-slot bitset.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => slot < SSA_MAX_SLOTS
                && spec_full_slot_defined(out, slot as int)
                && spec_full_subset(bs, out),
            Err(_) => slot >= SSA_MAX_SLOTS,
        }
))]
pub fn full_def_init_define(
    mut bs: CoreFullDefInit,
    slot: usize,
) -> Result<CoreFullDefInit, SsaAstRecipeError> {
    if slot >= SSA_MAX_SLOTS {
        return Err(SsaAstRecipeError::ParseError);
    }
    let w = slot / 64;
    let b = (slot % 64) as u64;
    let old_word = bs.words[w];
    let new_word = old_word | (1u64 << b);
    bs.words[w] = new_word;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_bit_set_preserves_and_sets(old_word, b);
    }
    Ok(bs)
}

/// Initialize the 16,384-slot bitset for parameter slots `0..arity`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => 1usize <= arity && arity <= SSA_MAX_ARITY
                && (forall|s: int| 0 <= s < arity as int ==> spec_full_slot_defined(out, s)),
            Err(_) => arity == 0usize || arity > SSA_MAX_ARITY,
        }
))]
pub fn full_def_init_from_arity(arity: usize) -> Result<CoreFullDefInit, SsaAstRecipeError> {
    if arity == 0 || arity > SSA_MAX_ARITY {
        return Err(SsaAstRecipeError::ParseError);
    }
    let mut bs = full_def_init_empty();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= arity,
            arity <= SSA_MAX_ARITY,
            forall|s: int| 0 <= s < i ==> spec_full_slot_defined(bs, s),
        decreases arity - i,
    ))]
    while i < arity {
        bs = full_def_init_define(bs, i)?;
        i = i + 1;
    }
    Ok(bs)
}

/// Check whether `slot` is defined in the 16,384-slot bitset.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> spec_full_slot_defined(bs, slot as int)
))]
pub fn full_def_init_is_defined(bs: CoreFullDefInit, slot: usize) -> bool {
    if slot >= SSA_MAX_SLOTS {
        return false;
    }
    let w = slot / 64;
    let b = (slot % 64) as u64;
    ((bs.words[w] >> b) & 1u64) == 1u64
}

/// Compute the intersection of two 16,384-slot definite-assignment bitsets.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|s: int| 0 <= s < SSA_MAX_SLOTS as int ==> (
            spec_full_slot_defined(res, s) <==> (spec_full_slot_defined(a, s)
                && spec_full_slot_defined(b, s))
        ),
        spec_full_subset(res, a),
        spec_full_subset(res, b),
))]
pub fn full_def_init_intersect(a: CoreFullDefInit, b: CoreFullDefInit) -> CoreFullDefInit {
    let mut out = full_def_init_empty();
    let mut w: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= w <= SSA_FULL_DEF_INIT_WORDS,
            forall|j: int| 0 <= j < w ==> out.words[j] == (a.words[j] & b.words[j]),
        decreases SSA_FULL_DEF_INIT_WORDS - w,
    ))]
    while w < SSA_FULL_DEF_INIT_WORDS {
        out.words[w] = a.words[w] & b.words[w];
        w = w + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|s: int| 0 <= s < SSA_MAX_SLOTS as int implies (
            spec_full_slot_defined(out, s) <==> (spec_full_slot_defined(a, s)
                && spec_full_slot_defined(b, s))
        ) by {
            lemma_bit_and_characterization(a.words[s / 64], b.words[s / 64], (s % 64) as u64);
        };
    }
    out
}

/// Count non-empty, comment-stripped lines in `.nssa` source bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn count_nssa_nonempty_lines(src: &[u8]) -> usize {
    let mut pos: usize = 0;
    let mut count: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= pos <= src@.len(),
            count <= pos,
        decreases src@.len() - pos,
    ))]
    while pos < src.len() {
        let start = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                start <= pos <= src@.len(),
            decreases src@.len() - pos,
        ))]
        while pos < src.len() && src[pos] != 0x0au8 {
            pos = pos + 1;
        }
        let mut end = pos;
        if end > start && src[end - 1] == 0x0du8 {
            end = end - 1;
        }
        if pos < src.len() {
            pos = pos + 1;
        }
        let raw_line = &src[start..end];
        let c_end = strip_comment_end(raw_line);
        let (tlo, thi) = trim_ascii_bounds(raw_line, 0, c_end);
        if tlo < thi {
            count = count + 1;
        }
    }
    count
}

/// Collect all non-empty, comment-stripped `.nssa` line spans into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len()
                && (forall|k: int| 0 <= k < n ==> final(out)@[k].lo < final(out)@[k].hi
                    && final(out)@[k].hi <= src@.len()),
            Err(_) => true,
        }
))]
pub fn collect_nssa_lines(src: &[u8], out: &mut [CoreNssaLineSpan]) -> CoreUsizeResult {
    let mut pos: usize = 0;
    let mut line_no: usize = 0;
    let mut count: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= pos <= src@.len(),
            out@.len() == old(out)@.len(),
            0 <= count <= out@.len(),
            line_no <= pos,
            forall|k: int| 0 <= k < count ==> out@[k].lo < out@[k].hi && out@[k].hi <= src@.len(),
        decreases src@.len() - pos,
    ))]
    while pos < src.len() {
        let start = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                start <= pos <= src@.len(),
            decreases src@.len() - pos,
        ))]
        while pos < src.len() && src[pos] != 0x0au8 {
            pos = pos + 1;
        }
        let mut end = pos;
        if end > start && src[end - 1] == 0x0du8 {
            end = end - 1;
        }
        if pos < src.len() {
            pos = pos + 1;
        }
        line_no = line_no + 1;
        let raw_line = &src[start..end];
        let c_end = strip_comment_end(raw_line);
        let (tlo, thi) = trim_ascii_bounds(raw_line, 0, c_end);
        if tlo < thi {
            if count >= out.len() {
                return Err(SsaAstRecipeError::CapacityExceeded);
            }
            out[count] = CoreNssaLineSpan {
                lo: start + tlo,
                hi: start + thi,
                line_no,
            };
            count = count + 1;
        }
    }
    Ok(count)
}

/// Map [`SsaMerkleRolesCoreError`] into [`SsaAstRecipeError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_smr_err_to_core(err: SsaMerkleRolesCoreError) -> SsaAstRecipeError {
    match err {
        SsaMerkleRolesCoreError::NestingDepthExceeded => SsaAstRecipeError::NestingTooDeep,
        SsaMerkleRolesCoreError::TrailingSource => SsaAstRecipeError::TrailingSource,
        SsaMerkleRolesCoreError::UnreachableAfterRet => SsaAstRecipeError::UnreachableAfterRet,
        SsaMerkleRolesCoreError::BreakOutsideLoop => SsaAstRecipeError::BreakOutsideLoop,
        SsaMerkleRolesCoreError::MerkleHeaderMismatch => SsaAstRecipeError::MerkleHeaderMismatch,
        SsaMerkleRolesCoreError::MerkleDigestMismatch => SsaAstRecipeError::MerkleDigestMismatch,
        SsaMerkleRolesCoreError::EmptyMerkleBody => SsaAstRecipeError::EmptyMerkleBody,
        SsaMerkleRolesCoreError::InvalidMerkleSchema => SsaAstRecipeError::MerkleSchemaInvalid,
        SsaMerkleRolesCoreError::InvalidMerkleNodeKind => SsaAstRecipeError::MerkleNodeKindInvalid,
        SsaMerkleRolesCoreError::UnknownCalleeEdge => SsaAstRecipeError::UnknownCalleeEdge,
        SsaMerkleRolesCoreError::CalleeHashMismatch => SsaAstRecipeError::CalleeHashMismatch,
        _ => SsaAstRecipeError::ParseError,
    }
}

/// Map `NssaParserCoreError` code string check for header error mapping.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_nssa_hdr_err(
    err: crate::tcb_parsers::nssa_parser_core::NssaParserCoreError,
) -> SsaAstRecipeError {
    let _code = map_nssa_parser_error_code(err);
    match err {
        crate::tcb_parsers::nssa_parser_core::NssaParserCoreError::NestingDepthExceeded => {
            SsaAstRecipeError::NestingTooDeep
        }
        crate::tcb_parsers::nssa_parser_core::NssaParserCoreError::TrailingSource => {
            SsaAstRecipeError::TrailingSource
        }
        crate::tcb_parsers::nssa_parser_core::NssaParserCoreError::UnreachableAfterRet => {
            SsaAstRecipeError::UnreachableAfterRet
        }
        crate::tcb_parsers::nssa_parser_core::NssaParserCoreError::BreakOutsideLoop => {
            SsaAstRecipeError::BreakOutsideLoop
        }
        _ => SsaAstRecipeError::ParseError,
    }
}

/// Look up an already-interned variable by byte span `src[tok_lo..tok_hi]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        tok_lo <= tok_hi <= src@.len(),
        var_count <= vars@.len(),
        forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
            && vars@[k].hi <= src@.len(),
))]
fn find_var_slot(
    src: &[u8],
    vars: &[CoreVarSlot],
    var_count: usize,
    tok_lo: usize,
    tok_hi: usize,
) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= var_count,
            var_count <= vars@.len(),
            tok_lo <= tok_hi <= src@.len(),
            forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
                && vars@[k].hi <= src@.len(),
        decreases var_count - i,
    ))]
    while i < var_count {
        let v = vars[i];
        if core_subranges_eq(src, v.lo, v.hi, tok_lo, tok_hi) {
            return Some(v.slot);
        }
        i = i + 1;
    }
    None
}

/// Validate a variable name span `src[raw_lo..raw_hi]` and return its trimmed span `(lo, hi)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_lo <= raw_hi <= src@.len(),
    ensures
        match res {
            Ok((lo, hi)) => lo <= hi && hi <= src@.len(),
            Err(_) => true,
        }
))]
fn validate_var_span(
    src: &[u8],
    raw_lo: usize,
    raw_hi: usize,
    line_no: usize,
) -> Result<(usize, usize), CoreParseError> {
    let (tlo, thi) = trim_ascii_bounds(src, raw_lo, raw_hi);
    if validate_nssa_var_name(&src[tlo..thi]).is_err() {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no,
        });
    }
    Ok((tlo, thi))
}

/// Define a variable in the symbol table and both definite-assignment bitsets.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_lo <= raw_hi <= src@.len(),
        *old(var_count) <= old(vars)@.len(),
        4 <= *old(next_slot) <= SSA_MAX_SLOTS,
        forall|k: int| 0 <= k < *old(var_count) ==> old(vars)@[k].lo <= old(vars)@[k].hi
            && old(vars)@[k].hi <= src@.len(),
    ensures
        final(vars)@.len() == old(vars)@.len(),
        *final(var_count) <= final(vars)@.len(),
        4 <= *final(next_slot) <= SSA_MAX_SLOTS,
        forall|k: int| 0 <= k < *final(var_count) ==> final(vars)@[k].lo <= final(vars)@[k].hi
            && final(vars)@[k].hi <= src@.len(),
))]
fn define_var_core(
    src: &[u8],
    raw_lo: usize,
    raw_hi: usize,
    line_no: usize,
    vars: &mut [CoreVarSlot],
    var_count: &mut usize,
    next_slot: &mut usize,
    dib: &mut NssaDefInitBitset,
    full_def: &mut CoreFullDefInit,
) -> Result<usize, CoreParseError> {
    let (tlo, thi) = validate_var_span(src, raw_lo, raw_hi, line_no)?;
    let slot = match find_var_slot(src, vars, *var_count, tlo, thi) {
        Some(s) => s,
        None => {
            if *var_count >= vars.len() || *next_slot >= SSA_MAX_SLOTS {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
            let s = *next_slot;
            *next_slot = s + 1;
            let idx = *var_count;
            vars[idx] = CoreVarSlot {
                lo: tlo,
                hi: thi,
                slot: s,
            };
            *var_count = idx + 1;
            s
        }
    };
    *dib = match verify_ssa_bitset_define(*dib, slot) {
        Ok(b) => b,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
    };
    *full_def = match full_def_init_define(*full_def, slot) {
        Ok(b) => b,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
    };
    Ok(slot)
}

/// Look up a variable and verify definite assignment in both bitsets.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_lo <= raw_hi <= src@.len(),
        var_count <= vars@.len(),
        forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
            && vars@[k].hi <= src@.len(),
))]
fn lookup_var_core(
    src: &[u8],
    raw_lo: usize,
    raw_hi: usize,
    line_no: usize,
    vars: &[CoreVarSlot],
    var_count: usize,
    dib: NssaDefInitBitset,
    full_def: CoreFullDefInit,
) -> Result<usize, CoreParseError> {
    let (tlo, thi) = validate_var_span(src, raw_lo, raw_hi, line_no)?;
    let slot = match find_var_slot(src, vars, var_count, tlo, thi) {
        Some(s) => s,
        None => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::UninitVar,
                line_no,
            });
        }
    };
    if !full_def_init_is_defined(full_def, slot) {
        return Err(CoreParseError {
            error: SsaAstRecipeError::UninitVar,
            line_no,
        });
    }
    if verify_ssa_bitset_read(dib, slot).is_err() {
        return Err(CoreParseError {
            error: SsaAstRecipeError::UninitVar,
            line_no,
        });
    }
    Ok(slot)
}

/// Push a single [`CoreStmtEvent`] into `events`, incrementing `stmt_count` when non-delimiter.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(event_count) <= old(events)@.len(),
        *old(stmt_count) <= SSA_MAX_STMT_BUDGET,
    ensures
        final(events)@.len() == old(events)@.len(),
        *final(event_count) <= final(events)@.len(),
        *final(stmt_count) <= SSA_MAX_STMT_BUDGET,
))]
fn push_event_core(
    events: &mut [CoreStmtEvent],
    event_count: &mut usize,
    stmt_count: &mut usize,
    is_stmt: bool,
    ev: CoreStmtEvent,
    line_no: usize,
) -> Result<(), CoreParseError> {
    if *event_count >= events.len() {
        return Err(CoreParseError {
            error: SsaAstRecipeError::CapacityExceeded,
            line_no,
        });
    }
    events[*event_count] = ev;
    *event_count = *event_count + 1;
    if is_stmt {
        if *stmt_count >= SSA_MAX_STMT_BUDGET {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
        *stmt_count = *stmt_count + 1;
    }
    Ok(())
}

/// Parse an operand (`%var` or `u64` immediate), emitting `CoreStmtEvent::SetConst` for immediates.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        raw_lo <= raw_hi <= src@.len(),
        var_count <= vars@.len(),
        *old(event_count) <= old(events)@.len(),
        4 <= *old(next_slot) <= SSA_MAX_SLOTS,
        *old(stmt_count) <= SSA_MAX_STMT_BUDGET,
        forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
            && vars@[k].hi <= src@.len(),
    ensures
        final(events)@.len() == old(events)@.len(),
        *final(event_count) <= final(events)@.len(),
        4 <= *final(next_slot) <= SSA_MAX_SLOTS,
        *final(stmt_count) <= SSA_MAX_STMT_BUDGET,
))]
fn parse_operand_core(
    src: &[u8],
    raw_lo: usize,
    raw_hi: usize,
    line_no: usize,
    vars: &[CoreVarSlot],
    var_count: usize,
    dib: NssaDefInitBitset,
    full_def: CoreFullDefInit,
    next_slot: &mut usize,
    events: &mut [CoreStmtEvent],
    event_count: &mut usize,
    stmt_count: &mut usize,
) -> Result<usize, CoreParseError> {
    let (tlo, thi) = trim_ascii_bounds(src, raw_lo, raw_hi);
    if tlo < thi && src[tlo] == 0x25u8 {
        return lookup_var_core(src, tlo, thi, line_no, vars, var_count, dib, full_def);
    }
    let imm = match parse_nssa_u64_imm(&src[tlo..thi]) {
        Ok(v) => v,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
    };
    if *next_slot >= SSA_MAX_SLOTS {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no,
        });
    }
    let dst = *next_slot;
    *next_slot = dst + 1;
    push_event_core(
        events,
        event_count,
        stmt_count,
        true,
        CoreStmtEvent::SetConst(dst, imm),
        line_no,
    )?;
    Ok(dst)
}

/// Parse a memory load or store statement into [`CoreStmtEvent::Load`] or [`CoreStmtEvent::Store`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        line_lo <= line_hi <= src@.len(),
        lhs_lo <= lhs_hi <= src@.len(),
        *old(var_count) <= old(vars)@.len(),
        *old(event_count) <= old(events)@.len(),
        4 <= *old(next_slot) <= SSA_MAX_SLOTS,
        *old(stmt_count) <= SSA_MAX_STMT_BUDGET,
        forall|k: int| 0 <= k < *old(var_count) ==> old(vars)@[k].lo <= old(vars)@[k].hi
            && old(vars)@[k].hi <= src@.len(),
    ensures
        final(vars)@.len() == old(vars)@.len(),
        final(events)@.len() == old(events)@.len(),
        *final(var_count) <= final(vars)@.len(),
        *final(event_count) <= final(events)@.len(),
        4 <= *final(next_slot) <= SSA_MAX_SLOTS,
        *final(stmt_count) <= SSA_MAX_STMT_BUDGET,
        forall|k: int| 0 <= k < *final(var_count) ==> final(vars)@[k].lo <= final(vars)@[k].hi
            && final(vars)@[k].hi <= src@.len(),
))]
fn parse_mem_stmt_core(
    src: &[u8],
    is_store: bool,
    lhs_lo: usize,
    lhs_hi: usize,
    line_lo: usize,
    line_hi: usize,
    line_no: usize,
    vars: &mut [CoreVarSlot],
    var_count: &mut usize,
    next_slot: &mut usize,
    dib: &mut NssaDefInitBitset,
    full_def: &mut CoreFullDefInit,
    events: &mut [CoreStmtEvent],
    event_count: &mut usize,
    stmt_count: &mut usize,
) -> Result<(), CoreParseError> {
    let m = match parse_mem_access_full(&src[line_lo..line_hi], is_store) {
        Ok(v) => v,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
    };
    if m.op0_lo > m.op0_hi
        || m.op0_hi > line_hi - line_lo
        || m.op1_lo > m.op1_hi
        || m.op1_hi > line_hi - line_lo
    {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no,
        });
    }
    let base = parse_operand_core(
        src,
        line_lo + m.op0_lo,
        line_lo + m.op0_hi,
        line_no,
        vars,
        *var_count,
        *dib,
        *full_def,
        next_slot,
        events,
        event_count,
        stmt_count,
    )?;
    let idx = parse_operand_core(
        src,
        line_lo + m.op1_lo,
        line_lo + m.op1_hi,
        line_no,
        vars,
        *var_count,
        *dib,
        *full_def,
        next_slot,
        events,
        event_count,
        stmt_count,
    )?;
    if is_store {
        if m.op2_lo > m.op2_hi || m.op2_hi > line_hi - line_lo {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
        let width = match StoreWidth::from_tag(m.width_tag) {
            Ok(w) => w,
            Err(_) => {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
        };
        let val = parse_operand_core(
            src,
            line_lo + m.op2_lo,
            line_lo + m.op2_hi,
            line_no,
            vars,
            *var_count,
            *dib,
            *full_def,
            next_slot,
            events,
            event_count,
            stmt_count,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::Store(m.byte_order, m.region, width, base, idx, val),
            line_no,
        )
    } else {
        let width = match LoadWidth::from_tag(m.width_tag) {
            Ok(w) => w,
            Err(_) => {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
        };
        let dst = define_var_core(
            src, lhs_lo, lhs_hi, line_no, vars, var_count, next_slot, dib, full_def,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::Load(m.byte_order, m.region, width, dst, base, idx),
            line_no,
        )
    }
}

/// Parse an assignment statement (`%dst = call_sw / call / buf.load / binop / copy / const`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        line_lo <= line_hi <= src@.len(),
        *old(var_count) <= old(vars)@.len(),
        *old(event_count) <= old(events)@.len(),
        4 <= *old(next_slot) <= SSA_MAX_SLOTS,
        *old(stmt_count) <= SSA_MAX_STMT_BUDGET,
        forall|k: int| 0 <= k < *old(var_count) ==> old(vars)@[k].lo <= old(vars)@[k].hi
            && old(vars)@[k].hi <= src@.len(),
    ensures
        final(vars)@.len() == old(vars)@.len(),
        final(events)@.len() == old(events)@.len(),
        *final(var_count) <= final(vars)@.len(),
        *final(event_count) <= final(events)@.len(),
        4 <= *final(next_slot) <= SSA_MAX_SLOTS,
        *final(stmt_count) <= SSA_MAX_STMT_BUDGET,
        forall|k: int| 0 <= k < *final(var_count) ==> final(vars)@[k].lo <= final(vars)@[k].hi
            && final(vars)@[k].hi <= src@.len(),
))]
fn parse_asgn_stmt_core(
    src: &[u8],
    line_lo: usize,
    line_hi: usize,
    line_no: usize,
    vars: &mut [CoreVarSlot],
    var_count: &mut usize,
    next_slot: &mut usize,
    dib: &mut NssaDefInitBitset,
    full_def: &mut CoreFullDefInit,
    events: &mut [CoreStmtEvent],
    event_count: &mut usize,
    stmt_count: &mut usize,
) -> Result<(), CoreParseError> {
    let line_len = line_hi - line_lo;
    let a = match parse_asgn_rhs_split(&src[line_lo..line_hi]) {
        Ok(v) => v,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
    };
    if a.lhs_lo > a.lhs_hi || a.lhs_hi > line_len || a.rhs_lo > a.rhs_hi || a.rhs_hi > line_len {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no,
        });
    }
    let lhs_lo = line_lo + a.lhs_lo;
    let lhs_hi = line_lo + a.lhs_hi;
    let rhs_lo = line_lo + a.rhs_lo;
    let rhs_hi = line_lo + a.rhs_hi;
    if a.rhs_kind == ASGN_RHS_CALL_SW || a.rhs_kind == ASGN_RHS_CALL {
        let is_sw = a.rhs_kind == ASGN_RHS_CALL_SW;
        let cs = match parse_call_stmt_full(&src[rhs_lo..rhs_hi], is_sw) {
            Ok(v) => v,
            Err(e) => {
                let err = match e {
                    SsaMerkleRolesCoreError::MissingCallHashBinding => {
                        if is_sw {
                            SsaAstRecipeError::SwCalleeUnknownHash
                        } else {
                            SsaAstRecipeError::CallUnknownHash
                        }
                    }
                    _ => map_smr_err_to_core(e),
                };
                return Err(CoreParseError {
                    error: err,
                    line_no,
                });
            }
        };
        let rhs_len = rhs_hi - rhs_lo;
        if cs.sel_lo > cs.sel_hi || cs.sel_hi > rhs_len || cs.arg_count > 4 {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
        let mut args = [0usize; 4];
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= cs.arg_count,
                cs.arg_count <= 4,
                rhs_lo + rhs_len == rhs_hi <= src@.len(),
                vars@.len() == old(vars)@.len(),
                events@.len() == old(events)@.len(),
                *var_count <= vars@.len(),
                *event_count <= events@.len(),
                4 <= *next_slot <= SSA_MAX_SLOTS,
                *stmt_count <= SSA_MAX_STMT_BUDGET,
                forall|k: int| 0 <= k < *var_count ==> vars@[k].lo <= vars@[k].hi
                    && vars@[k].hi <= src@.len(),
            decreases cs.arg_count - i,
        ))]
        while i < cs.arg_count {
            let alo = cs.arg_los[i];
            let ahi = cs.arg_his[i];
            if alo > ahi || ahi > rhs_len {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
            args[i] = parse_operand_core(
                src,
                rhs_lo + alo,
                rhs_lo + ahi,
                line_no,
                vars,
                *var_count,
                *dib,
                *full_def,
                next_slot,
                events,
                event_count,
                stmt_count,
            )?;
            i = i + 1;
        }
        let dst = define_var_core(
            src, lhs_lo, lhs_hi, line_no, vars, var_count, next_slot, dib, full_def,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::Call(
                is_sw,
                dst,
                rhs_lo + cs.sel_lo,
                rhs_lo + cs.sel_hi,
                cs.arg_count,
                args,
                line_no,
            ),
            line_no,
        )
    } else if a.rhs_kind == ASGN_RHS_LOAD {
        parse_mem_stmt_core(
            src,
            false,
            lhs_lo,
            lhs_hi,
            rhs_lo,
            rhs_hi,
            line_no,
            vars,
            var_count,
            next_slot,
            dib,
            full_def,
            events,
            event_count,
            stmt_count,
        )
    } else if a.rhs_kind == ASGN_RHS_BINOP {
        let b = match parse_binop_stmt_spans(&src[rhs_lo..rhs_hi]) {
            Ok(v) => v,
            Err(_) => {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
        };
        let rhs_len = rhs_hi - rhs_lo;
        if b.lhs_lo > b.lhs_hi || b.lhs_hi > rhs_len || b.rhs_lo > b.rhs_hi || b.rhs_hi > rhs_len {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no,
            });
        }
        let l = parse_operand_core(
            src,
            rhs_lo + b.lhs_lo,
            rhs_lo + b.lhs_hi,
            line_no,
            vars,
            *var_count,
            *dib,
            *full_def,
            next_slot,
            events,
            event_count,
            stmt_count,
        )?;
        let r = parse_operand_core(
            src,
            rhs_lo + b.rhs_lo,
            rhs_lo + b.rhs_hi,
            line_no,
            vars,
            *var_count,
            *dib,
            *full_def,
            next_slot,
            events,
            event_count,
            stmt_count,
        )?;
        let dst = define_var_core(
            src, lhs_lo, lhs_hi, line_no, vars, var_count, next_slot, dib, full_def,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::BinOp(b.op, dst, l, r),
            line_no,
        )
    } else if a.rhs_kind == ASGN_RHS_COPY {
        let s = lookup_var_core(
            src, rhs_lo, rhs_hi, line_no, vars, *var_count, *dib, *full_def,
        )?;
        let dst = define_var_core(
            src, lhs_lo, lhs_hi, line_no, vars, var_count, next_slot, dib, full_def,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::Copy(dst, s),
            line_no,
        )
    } else {
        let imm = match parse_nssa_u64_imm(&src[rhs_lo..rhs_hi]) {
            Ok(v) => v,
            Err(_) => {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no,
                });
            }
        };
        let dst = define_var_core(
            src, lhs_lo, lhs_hi, line_no, vars, var_count, next_slot, dib, full_def,
        )?;
        push_event_core(
            events,
            event_count,
            stmt_count,
            true,
            CoreStmtEvent::SetConst(dst, imm),
            line_no,
        )
    }
}

/// Complete Verus-verified `#![no_std]` `.nssa` StoreWorld program parser.
///
/// Validates full source envelope and structure, parses all `@pre` directives and the `fn`
/// header, verifies 16,384-slot and 512-slot definite-assignment across all `if`/`else`/`else if`
/// branches and `for` loops, enforces nesting depth (`<= 64`), `break_if` loop containment,
/// terminal top-level `ret`, statement budget, and whole-input exhaustion, emits flat
/// [`CoreStmtEvent`]s in exact source order, and mints [`VerifiedSsaParseWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(pre_out)@.len() == old(pre_out)@.len(),
        final(events)@.len() == old(events)@.len(),
        match res {
            Ok(w) => spec_parse_witness_wf(w)
                && spec_parse_fn_name_lo(w) <= spec_parse_fn_name_hi(w)
                && spec_parse_fn_name_hi(w) <= src@.len()
                && spec_parse_pre_count(w) <= final(pre_out)@.len()
                && spec_parse_event_count(w) <= final(events)@.len(),
            Err(_) => true,
        }
))]
pub fn parse_nssa_program_core(
    src: &[u8],
    lines: &mut [CoreNssaLineSpan],
    pre_out: &mut [ParsedPreDirective],
    vars: &mut [CoreVarSlot],
    frames: &mut [CoreParseFrame],
    events: &mut [CoreStmtEvent],
) -> SsaParseResult {
    if frames.len() < SSA_MAX_PARSE_FRAMES {
        return Err(CoreParseError {
            error: SsaAstRecipeError::CapacityExceeded,
            line_no: 0,
        });
    }
    if let Err(e) = validate_nssa_source_full(src) {
        return Err(CoreParseError {
            error: map_smr_err_to_core(e),
            line_no: 0,
        });
    }
    let line_count = match collect_nssa_lines(src, lines) {
        Ok(n) => n,
        Err(e) => {
            return Err(CoreParseError {
                error: e,
                line_no: 0,
            });
        }
    };
    let mut p: usize = 0;
    let mut pre_count: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= p <= line_count,
            line_count <= lines@.len(),
            pre_out@.len() == old(pre_out)@.len(),
            0 <= pre_count <= pre_out@.len(),
            forall|k: int| 0 <= k < line_count ==> lines@[k].lo < lines@[k].hi
                && lines@[k].hi <= src@.len(),
        decreases line_count - p,
    ))]
    while p < line_count {
        let ln_span = lines[p];
        let line_bs = &src[ln_span.lo..ln_span.hi];
        if core_bytes_starts_with(line_bs, &NSSA_KW_PRE_SPACE) {
            if pre_count >= pre_out.len() {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::CapacityExceeded,
                    line_no: ln_span.line_no,
                });
            }
            let (tlo, thi) = trim_ascii_bounds(src, ln_span.lo + 5, ln_span.hi);
            let dir = match parse_pre_directive(&src[tlo..thi]) {
                Ok(d) => d,
                Err(_) => {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::ParseError,
                        line_no: ln_span.line_no,
                    });
                }
            };
            pre_out[pre_count] = dir;
            pre_count = pre_count + 1;
            p = p + 1;
        } else if core_bytes_eq(line_bs, &NSSA_KW_PRE_BARE) {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no: ln_span.line_no,
            });
        } else {
            break;
        }
    }
    if p >= line_count {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: 0,
        });
    }
    let hdr_span = lines[p];
    let hdr_len = hdr_span.hi - hdr_span.lo;
    p = p + 1;
    let h = match parse_fn_header_full(&src[hdr_span.lo..hdr_span.hi]) {
        Ok(v) => v,
        Err(e) => {
            return Err(CoreParseError {
                error: map_smr_err_to_core(e),
                line_no: hdr_span.line_no,
            });
        }
    };
    if h.name_lo > h.name_hi
        || h.name_hi > hdr_len
        || h.trail_lo > h.trail_hi
        || h.trail_hi > hdr_len
        || h.arity == 0
        || h.arity > SSA_MAX_ARITY
    {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: hdr_span.line_no,
        });
    }
    let fn_name_lo = hdr_span.lo + h.name_lo;
    let fn_name_hi = hdr_span.lo + h.name_hi;
    if let Err(e) = check_nssa_ident_and_nesting_depth(
        &src[fn_name_lo..fn_name_hi],
        0,
        &src[hdr_span.lo + h.trail_lo..hdr_span.lo + h.trail_hi],
    ) {
        return Err(CoreParseError {
            error: map_nssa_hdr_err(e),
            line_no: hdr_span.line_no,
        });
    }
    let mut var_count: usize = 0;
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= pi <= h.arity,
            h.arity <= SSA_MAX_ARITY,
            hdr_span.lo + hdr_len == hdr_span.hi <= src@.len(),
            pre_out@.len() == old(pre_out)@.len(),
            vars@.len() == old(vars)@.len(),
            0 <= var_count <= vars@.len(),
            forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
                && vars@[k].hi <= src@.len(),
        decreases h.arity - pi,
    ))]
    while pi < h.arity {
        let plo = h.param_name_los[pi];
        let phi = h.param_name_his[pi];
        if plo > phi || phi > hdr_len {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no: hdr_span.line_no,
            });
        }
        let (tlo, thi) =
            validate_var_span(src, hdr_span.lo + plo, hdr_span.lo + phi, hdr_span.line_no)?;
        if find_var_slot(src, vars, var_count, tlo, thi).is_some() {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no: hdr_span.line_no,
            });
        }
        if var_count >= vars.len() {
            return Err(CoreParseError {
                error: SsaAstRecipeError::CapacityExceeded,
                line_no: hdr_span.line_no,
            });
        }
        vars[var_count] = CoreVarSlot {
            lo: tlo,
            hi: thi,
            slot: pi,
        };
        var_count = var_count + 1;
        pi = pi + 1;
    }
    if check_nssa_block_param_bounds(h.arity, 0).is_err() {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: hdr_span.line_no,
        });
    }
    let mut dib = match def_init_from_arity(h.arity) {
        Ok(b) => b,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no: hdr_span.line_no,
            });
        }
    };
    let mut full_def = match full_def_init_from_arity(h.arity) {
        Ok(b) => b,
        Err(_) => {
            return Err(CoreParseError {
                error: SsaAstRecipeError::ParseError,
                line_no: hdr_span.line_no,
            });
        }
    };
    frames[0] = CoreParseFrame {
        kind: SSA_FRAME_TOP,
        auto_close_parent: false,
        saved_dib: dib,
        saved_full: full_def,
    };
    let mut fsp: usize = 1;
    let mut nd: usize = 0;
    let mut max_nd: usize = 0;
    let mut ld: usize = 0;
    let mut next_slot: usize = 4;
    let mut has_ret = false;
    let mut ret_slot: usize = 0;
    let mut event_count: usize = 0;
    let mut stmt_count: usize = 0;
    let mut top_closed = false;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= p <= line_count,
            line_count <= lines@.len(),
            pre_out@.len() == old(pre_out)@.len(),
            events@.len() == old(events)@.len(),
            vars@.len() == old(vars)@.len(),
            frames@.len() == old(frames)@.len(),
            frames@.len() >= SSA_MAX_PARSE_FRAMES,
            1 <= fsp <= SSA_MAX_PARSE_FRAMES,
            fsp <= frames@.len(),
            nd <= SSA_MAX_NESTING_DEPTH,
            max_nd <= SSA_MAX_NESTING_DEPTH,
            fsp == nd + 1,
            ld <= SSA_MAX_NESTING_DEPTH,
            next_slot >= 4,
            next_slot <= SSA_MAX_SLOTS,
            0 <= var_count <= vars@.len(),
            0 <= event_count <= events@.len(),
            stmt_count <= SSA_MAX_STMT_BUDGET,
            forall|k: int| 0 <= k < line_count ==> lines@[k].lo < lines@[k].hi
                && lines@[k].hi <= src@.len(),
            forall|k: int| 0 <= k < var_count ==> vars@[k].lo <= vars@[k].hi
                && vars@[k].hi <= src@.len(),
        decreases line_count - p,
    ))]
    while p < line_count {
        let ln_span = lines[p];
        let ln = ln_span.line_no;
        let line_lo = ln_span.lo;
        let line_hi = ln_span.hi;
        let line_bs = &src[line_lo..line_hi];
        p = p + 1;
        let top_kind = frames[fsp - 1].kind;
        let is_top = top_kind == SSA_FRAME_TOP;
        if line_bs[0] == 0x7du8 {
            let allow_else = top_kind == SSA_FRAME_IF_THEN;
            let a = match classify_close_brace_line(line_bs, is_top, allow_else) {
                Ok(v) => v,
                Err(e) => {
                    return Err(CoreParseError {
                        error: map_smr_err_to_core(e),
                        line_no: ln,
                    });
                }
            };
            if is_top {
                top_closed = true;
                break;
            }
            if a.kind == CLOSE_BRACE_PLAIN {
                let top_frame = frames[fsp - 1];
                if top_frame.kind == SSA_FRAME_FOR {
                    let obits = dib;
                    let after_for = def_init_after_for_loop(top_frame.saved_dib, obits);
                    dib = match verify_ssa_bitset_branch_join(obits, after_for, nd) {
                        Ok(b) => b,
                        Err(_) => {
                            return Err(CoreParseError {
                                error: SsaAstRecipeError::NestingTooDeep,
                                line_no: ln,
                            });
                        }
                    };
                    full_def = top_frame.saved_full;
                    if ld > 0 {
                        ld = ld - 1;
                    }
                    if fsp <= 1 || nd == 0 {
                        return Err(CoreParseError {
                            error: SsaAstRecipeError::ParseError,
                            line_no: ln,
                        });
                    }
                    fsp = fsp - 1;
                    nd = nd - 1;
                    push_event_core(
                        events,
                        &mut event_count,
                        &mut stmt_count,
                        false,
                        CoreStmtEvent::EndFor,
                        ln,
                    )?;
                } else {
                    dib = match verify_ssa_bitset_branch_join(top_frame.saved_dib, dib, nd) {
                        Ok(b) => b,
                        Err(_) => {
                            return Err(CoreParseError {
                                error: SsaAstRecipeError::NestingTooDeep,
                                line_no: ln,
                            });
                        }
                    };
                    full_def = full_def_init_intersect(top_frame.saved_full, full_def);
                    let mut auto_close = top_frame.auto_close_parent;
                    if fsp <= 1 || nd == 0 {
                        return Err(CoreParseError {
                            error: SsaAstRecipeError::ParseError,
                            line_no: ln,
                        });
                    }
                    fsp = fsp - 1;
                    nd = nd - 1;
                    push_event_core(
                        events,
                        &mut event_count,
                        &mut stmt_count,
                        false,
                        CoreStmtEvent::EndIf,
                        ln,
                    )?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            1 <= fsp <= SSA_MAX_PARSE_FRAMES,
                            fsp <= frames@.len(),
                            pre_out@.len() == old(pre_out)@.len(),
                            events@.len() == old(events)@.len(),
                            nd <= SSA_MAX_NESTING_DEPTH,
                            fsp == nd + 1,
                            ld <= SSA_MAX_NESTING_DEPTH,
                            0 <= event_count <= events@.len(),
                            stmt_count <= SSA_MAX_STMT_BUDGET,
                        decreases fsp,
                    ))]
                    while auto_close && fsp > 1 {
                        let parent = frames[fsp - 1];
                        dib = match verify_ssa_bitset_branch_join(parent.saved_dib, dib, nd) {
                            Ok(b) => b,
                            Err(_) => {
                                return Err(CoreParseError {
                                    error: SsaAstRecipeError::NestingTooDeep,
                                    line_no: ln,
                                });
                            }
                        };
                        full_def = full_def_init_intersect(parent.saved_full, full_def);
                        auto_close = parent.auto_close_parent;
                        fsp = fsp - 1;
                        nd = nd - 1;
                        push_event_core(
                            events,
                            &mut event_count,
                            &mut stmt_count,
                            false,
                            CoreStmtEvent::EndIf,
                            ln,
                        )?;
                    }
                }
            } else if a.kind == CLOSE_BRACE_ELSE {
                let prev = frames[fsp - 1];
                frames[fsp - 1] = CoreParseFrame {
                    kind: SSA_FRAME_IF_ELSE,
                    auto_close_parent: prev.auto_close_parent,
                    saved_dib: dib,
                    saved_full: full_def,
                };
                dib = prev.saved_dib;
                full_def = prev.saved_full;
                push_event_core(
                    events,
                    &mut event_count,
                    &mut stmt_count,
                    false,
                    CoreStmtEvent::BeginElse,
                    ln,
                )?;
            } else {
                let prev = frames[fsp - 1];
                frames[fsp - 1] = CoreParseFrame {
                    kind: SSA_FRAME_IF_ELSE,
                    auto_close_parent: prev.auto_close_parent,
                    saved_dib: dib,
                    saved_full: full_def,
                };
                dib = prev.saved_dib;
                full_def = prev.saved_full;
                push_event_core(
                    events,
                    &mut event_count,
                    &mut stmt_count,
                    false,
                    CoreStmtEvent::BeginElse,
                    ln,
                )?;
                let line_len = line_hi - line_lo;
                if a.cond_lo > a.cond_hi || a.cond_hi > line_len {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::ParseError,
                        line_no: ln,
                    });
                }
                let cond_rest_lo = line_lo + a.cond_lo;
                let cond_rest_hi = line_lo + a.cond_hi;
                let (clo, chi) = match parse_if_cond_span(&src[cond_rest_lo..cond_rest_hi]) {
                    Ok(v) => v,
                    Err(_) => {
                        return Err(CoreParseError {
                            error: SsaAstRecipeError::ParseError,
                            line_no: ln,
                        });
                    }
                };
                if clo > chi || chi > cond_rest_hi - cond_rest_lo {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::ParseError,
                        line_no: ln,
                    });
                }
                let cond = parse_operand_core(
                    src,
                    cond_rest_lo + clo,
                    cond_rest_lo + chi,
                    ln,
                    vars,
                    var_count,
                    dib,
                    full_def,
                    &mut next_slot,
                    events,
                    &mut event_count,
                    &mut stmt_count,
                )?;
                if nd >= SSA_MAX_NESTING_DEPTH {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::NestingTooDeep,
                        line_no: ln,
                    });
                }
                nd = nd + 1;
                if nd > max_nd {
                    max_nd = nd;
                }
                frames[fsp] = CoreParseFrame {
                    kind: SSA_FRAME_IF_THEN,
                    auto_close_parent: true,
                    saved_dib: dib,
                    saved_full: full_def,
                };
                fsp = fsp + 1;
                push_event_core(
                    events,
                    &mut event_count,
                    &mut stmt_count,
                    true,
                    CoreStmtEvent::BeginIf(cond),
                    ln,
                )?;
            }
            continue;
        }
        if is_top && has_ret {
            return Err(CoreParseError {
                error: SsaAstRecipeError::UnreachableAfterRet,
                line_no: ln,
            });
        }
        if core_bytes_starts_with(line_bs, &NSSA_KW_RET_SPACE) {
            if !is_top {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no: ln,
                });
            }
            let rslot = parse_operand_core(
                src,
                line_lo + 4,
                line_hi,
                ln,
                vars,
                var_count,
                dib,
                full_def,
                &mut next_slot,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
            has_ret = true;
            ret_slot = rslot;
            continue;
        }
        if core_bytes_starts_with(line_bs, &NSSA_KW_FOR_SPACE) {
            let rest_lo = line_lo + 4;
            let rest_len = line_hi - rest_lo;
            let fh = match parse_for_header_spans(&src[rest_lo..line_hi]) {
                Ok(v) => v,
                Err(_) => {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::ParseError,
                        line_no: ln,
                    });
                }
            };
            if fh.count_lo > fh.count_hi
                || fh.count_hi > rest_len
                || fh.iter_lo > fh.iter_hi
                || fh.iter_hi > rest_len
            {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no: ln,
                });
            }
            let count_slot = parse_operand_core(
                src,
                rest_lo + fh.count_lo,
                rest_lo + fh.count_hi,
                ln,
                vars,
                var_count,
                dib,
                full_def,
                &mut next_slot,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
            let pre_dib = dib;
            let pre_full = full_def;
            let iter_slot = define_var_core(
                src,
                rest_lo + fh.iter_lo,
                rest_lo + fh.iter_hi,
                ln,
                vars,
                &mut var_count,
                &mut next_slot,
                &mut dib,
                &mut full_def,
            )?;
            if iter_slot == count_slot {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no: ln,
                });
            }
            if nd >= SSA_MAX_NESTING_DEPTH || ld >= SSA_MAX_NESTING_DEPTH {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::NestingTooDeep,
                    line_no: ln,
                });
            }
            nd = nd + 1;
            ld = ld + 1;
            if nd > max_nd {
                max_nd = nd;
            }
            frames[fsp] = CoreParseFrame {
                kind: SSA_FRAME_FOR,
                auto_close_parent: false,
                saved_dib: pre_dib,
                saved_full: pre_full,
            };
            fsp = fsp + 1;
            push_event_core(
                events,
                &mut event_count,
                &mut stmt_count,
                true,
                CoreStmtEvent::BeginFor(count_slot, iter_slot),
                ln,
            )?;
        } else if core_bytes_starts_with(line_bs, &NSSA_KW_IF_SPACE) {
            let rest_lo = line_lo + 3;
            let rest_len = line_hi - rest_lo;
            let (clo, chi) = match parse_if_cond_span(&src[rest_lo..line_hi]) {
                Ok(v) => v,
                Err(_) => {
                    return Err(CoreParseError {
                        error: SsaAstRecipeError::ParseError,
                        line_no: ln,
                    });
                }
            };
            if clo > chi || chi > rest_len {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::ParseError,
                    line_no: ln,
                });
            }
            let cond = parse_operand_core(
                src,
                rest_lo + clo,
                rest_lo + chi,
                ln,
                vars,
                var_count,
                dib,
                full_def,
                &mut next_slot,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
            if nd >= SSA_MAX_NESTING_DEPTH || ld >= SSA_MAX_NESTING_DEPTH {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::NestingTooDeep,
                    line_no: ln,
                });
            }
            nd = nd + 1;
            if nd > max_nd {
                max_nd = nd;
            }
            frames[fsp] = CoreParseFrame {
                kind: SSA_FRAME_IF_THEN,
                auto_close_parent: false,
                saved_dib: dib,
                saved_full: full_def,
            };
            fsp = fsp + 1;
            push_event_core(
                events,
                &mut event_count,
                &mut stmt_count,
                true,
                CoreStmtEvent::BeginIf(cond),
                ln,
            )?;
        } else if core_bytes_starts_with(line_bs, &NSSA_KW_BREAK_IF_SPACE) {
            if ld == 0 {
                return Err(CoreParseError {
                    error: SsaAstRecipeError::BreakOutsideLoop,
                    line_no: ln,
                });
            }
            let cond_slot = parse_operand_core(
                src,
                line_lo + 9,
                line_hi,
                ln,
                vars,
                var_count,
                dib,
                full_def,
                &mut next_slot,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
            push_event_core(
                events,
                &mut event_count,
                &mut stmt_count,
                true,
                CoreStmtEvent::BreakIf(cond_slot),
                ln,
            )?;
        } else if core_bytes_starts_with(line_bs, &NSSA_KW_BUF_STORE) {
            parse_mem_stmt_core(
                src,
                true,
                line_lo,
                line_lo,
                line_lo,
                line_hi,
                ln,
                vars,
                &mut var_count,
                &mut next_slot,
                &mut dib,
                &mut full_def,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
        } else {
            parse_asgn_stmt_core(
                src,
                line_lo,
                line_hi,
                ln,
                vars,
                &mut var_count,
                &mut next_slot,
                &mut dib,
                &mut full_def,
                events,
                &mut event_count,
                &mut stmt_count,
            )?;
        }
    }

    if !top_closed {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: 0,
        });
    }
    if p != line_count {
        let trail_ln = lines[p].line_no;
        return Err(CoreParseError {
            error: SsaAstRecipeError::TrailingSource,
            line_no: trail_ln,
        });
    }
    if !has_ret {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: 0,
        });
    }
    let num_slots = if next_slot < SSA_MIN_SLOTS {
        SSA_MIN_SLOTS
    } else {
        next_slot
    };
    let hdr_w = match verify_ssa_merkle_header(h.arity, num_slots, ret_slot, 0) {
        Ok(w) => w,
        Err(e) => {
            return Err(CoreParseError {
                error: map_smr_err_to_core(e),
                line_no: 0,
            });
        }
    };
    let frame_bytes = hdr_w.frame_bytes() as usize;
    if frame_bytes > SSA_MAX_FRAME_BYTES || ret_slot >= num_slots {
        return Err(CoreParseError {
            error: SsaAstRecipeError::ParseError,
            line_no: 0,
        });
    }
    if let Err(e) = validate_nesting_and_stmt_budget(max_nd, stmt_count, SSA_MAX_STMT_BUDGET) {
        return Err(CoreParseError {
            error: map_smr_err_to_core(e),
            line_no: 0,
        });
    }
    Ok(VerifiedSsaParseWitness {
        fn_name_lo,
        fn_name_hi,
        arity: h.arity,
        num_slots,
        ret_slot,
        frame_bytes,
        pre_count,
        event_count,
        stmt_count,
        max_nesting_depth: max_nd,
        line_count,
        last_line_idx: p,
    })
}

// ============================================================================
// Section 8: Verus-Verified Canonical SSA Merkle Encoders & Witness Verifiers
// ============================================================================

/// Checked `usize` to `u32` little-endian conversion returning [`SsaAstRecipeError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn core_usize_to_u32_le(v: usize) -> Result<[u8; 4], SsaAstRecipeError> {
    let x = match checked_usize_to_u32(v) {
        Ok(n) => n,
        Err(_) => return Err(SsaAstRecipeError::U32Overflow),
    };
    Ok(core_u32_to_le_bytes(x))
}

/// Encode `(u32, u64)` canonical entry-pre record (`12` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_u32_u64_pair(a: usize, x: u64) -> CoreBytes12Result {
    let ab = core_usize_to_u32_le(a)?;
    let xb = core_u64_to_le_bytes(x);
    Ok([
        ab[0], ab[1], ab[2], ab[3], xb[0], xb[1], xb[2], xb[3], xb[4], xb[5], xb[6], xb[7],
    ])
}

/// Encode `(u32, u32, u64)` canonical entry-pre record (`16` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_u32_u32_u64(a: usize, b: usize, x: u64) -> CoreBytes16Result {
    let ab = core_usize_to_u32_le(a)?;
    let bb = core_usize_to_u32_le(b)?;
    let xb = core_u64_to_le_bytes(x);
    Ok([
        ab[0], ab[1], ab[2], ab[3], bb[0], bb[1], bb[2], bb[3], xb[0], xb[1], xb[2], xb[3], xb[4],
        xb[5], xb[6], xb[7],
    ])
}

/// Encode `(u32, u32, u64, u64)` canonical writable-table record (`24` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_u32_u32_u64_u64(a: usize, b: usize, x: u64, y: u64) -> CoreBytes24Result {
    let ab = core_usize_to_u32_le(a)?;
    let bb = core_usize_to_u32_le(b)?;
    let xb = core_u64_to_le_bytes(x);
    let yb = core_u64_to_le_bytes(y);
    Ok([
        ab[0], ab[1], ab[2], ab[3], bb[0], bb[1], bb[2], bb[3], xb[0], xb[1], xb[2], xb[3], xb[4],
        xb[5], xb[6], xb[7], yb[0], yb[1], yb[2], yb[3], yb[4], yb[5], yb[6], yb[7],
    ])
}

/// Encode `(u32, u64, u64)` canonical arg-bounds record (`20` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_u32_u64_u64(a: usize, x: u64, y: u64) -> CoreBytes20Result {
    let ab = core_usize_to_u32_le(a)?;
    let xb = core_u64_to_le_bytes(x);
    let yb = core_u64_to_le_bytes(y);
    Ok([
        ab[0], ab[1], ab[2], ab[3], xb[0], xb[1], xb[2], xb[3], xb[4], xb[5], xb[6], xb[7], yb[0],
        yb[1], yb[2], yb[3], yb[4], yb[5], yb[6], yb[7],
    ])
}

/// Encode `SetConst { dst, imm }` canonical record (`13` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_set_const(dst: usize, imm: u64) -> CoreBytes13Result {
    let db = core_usize_to_u32_le(dst)?;
    let ib = core_u64_to_le_bytes(imm);
    Ok([
        STMT_TAG_SET_CONST,
        db[0],
        db[1],
        db[2],
        db[3],
        ib[0],
        ib[1],
        ib[2],
        ib[3],
        ib[4],
        ib[5],
        ib[6],
        ib[7],
    ])
}

/// Encode `Copy { dst, src }` canonical record (`9` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_copy(dst: usize, src: usize) -> CoreBytes9Result {
    let db = core_usize_to_u32_le(dst)?;
    let sb = core_usize_to_u32_le(src)?;
    Ok([
        STMT_TAG_COPY,
        db[0],
        db[1],
        db[2],
        db[3],
        sb[0],
        sb[1],
        sb[2],
        sb[3],
    ])
}

/// Encode `BinOp { op, dst, lhs, rhs }` canonical record (`14` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_binop(op: ScalarBinOp, dst: usize, lhs: usize, rhs: usize) -> CoreBytes14Result {
    let db = core_usize_to_u32_le(dst)?;
    let lb = core_usize_to_u32_le(lhs)?;
    let rb = core_usize_to_u32_le(rhs)?;
    Ok([
        STMT_TAG_BINOP,
        op.canonical_tag(),
        db[0],
        db[1],
        db[2],
        db[3],
        lb[0],
        lb[1],
        lb[2],
        lb[3],
        rb[0],
        rb[1],
        rb[2],
        rb[3],
    ])
}

/// Encode `Load`/`LoadBE`/`Store`/`StoreBE` canonical record (`15` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_mem(
    tag: u8,
    rc: MemRegionClass,
    width_tag: u8,
    a: usize,
    b: usize,
    c: usize,
) -> CoreBytes15Result {
    if tag != STMT_TAG_LOAD
        && tag != STMT_TAG_LOAD_BE
        && tag != STMT_TAG_STORE
        && tag != STMT_TAG_STORE_BE
    {
        return Err(SsaAstRecipeError::ParseError);
    }
    let ab = core_usize_to_u32_le(a)?;
    let bb = core_usize_to_u32_le(b)?;
    let cb = core_usize_to_u32_le(c)?;
    Ok([
        tag,
        rc.canonical_tag(),
        width_tag,
        ab[0],
        ab[1],
        ab[2],
        ab[3],
        bb[0],
        bb[1],
        bb[2],
        bb[3],
        cb[0],
        cb[1],
        cb[2],
        cb[3],
    ])
}

/// Encode `IfNz` or `BreakIf` unary slot header (`5` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_unary(tag: u8, slot: usize) -> CoreBytes5Result {
    if tag != STMT_TAG_IF_NZ && tag != STMT_TAG_BREAK_IF {
        return Err(SsaAstRecipeError::ParseError);
    }
    let sb = core_usize_to_u32_le(slot)?;
    Ok([tag, sb[0], sb[1], sb[2], sb[3]])
}

/// Encode `ForLoop` header (`9` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_for_head(count_slot: usize, iter_slot: usize) -> CoreBytes9Result {
    let cb = core_usize_to_u32_le(count_slot)?;
    let ib = core_usize_to_u32_le(iter_slot)?;
    Ok([
        STMT_TAG_FOR_LOOP,
        cb[0],
        cb[1],
        cb[2],
        cb[3],
        ib[0],
        ib[1],
        ib[2],
        ib[3],
    ])
}

/// Encode `Call` or `CallSW` header (`9` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_stmt_call_head(is_sw: bool, dst: usize, callee_idx: usize) -> CoreBytes9Result {
    let db = core_usize_to_u32_le(dst)?;
    let ib = core_usize_to_u32_le(callee_idx)?;
    Ok([
        if is_sw {
            STMT_TAG_CALL_SW
        } else {
            STMT_TAG_CALL
        },
        db[0],
        db[1],
        db[2],
        db[3],
        ib[0],
        ib[1],
        ib[2],
        ib[3],
    ])
}

/// Verify a `StoreWorldMerkleNode` envelope, body digest, and root Merkle v2 digest and mint
/// [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_merkle_witness_wf(w),
            Err(_) => true,
        }
))]
pub fn verify_ssa_merkle_v2_witness_core(
    schema: &[u8],
    node_kind: &[u8],
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
    entry_pre_b3: &[u8; 32],
    raw: &[u8],
    expected_header_prefix: &[u8],
    expected_body_b3: &[u8; 32],
    expected_merkle_b3: &[u8; 32],
) -> SsaMerkleResult {
    let hw = match verify_ssa_merkle_node_digests(
        schema,
        node_kind,
        arity,
        num_slots,
        ret_slot,
        edge_count,
        raw,
        expected_header_prefix,
        expected_body_b3,
        expected_merkle_b3,
    ) {
        Ok(w) => w,
        Err(e) => return Err(map_smr_err_to_core(e)),
    };
    let ar = hw.arity();
    let ns = hw.num_slots();
    let rs = hw.ret_slot();
    let ec = hw.edge_count();
    if ar < 1
        || ar > SSA_MAX_ARITY as u32
        || ns < SSA_MIN_SLOTS as u32
        || ns > SSA_MAX_SLOTS as u32
        || rs >= ns
    {
        return Err(SsaAstRecipeError::MerkleHeaderMismatch);
    }
    Ok(VerifiedSsaMerkleWitness {
        arity: ar,
        num_slots: ns,
        ret_slot: rs,
        edge_count: ec,
        entry_pre_digest: *entry_pre_b3,
        body_digest: *expected_body_b3,
        root_digest: *expected_merkle_b3,
    })
}

/// Finalize a canonical Merkle v2 node from assembled canonical bytes (`header_prefix || body`),
/// verify full envelope + digests, and mint [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_merkle_witness_wf(w),
            Err(_) => true,
        }
))]
pub fn finalize_ssa_merkle_v2_node_core(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
    entry_pre_b3: &[u8; 32],
    expected_header_prefix: &[u8],
    body_bytes: &[u8],
    canonical_bytes: &[u8],
) -> SsaMerkleResult {
    let body_b3 = blake3_domain_hash_nostd(&SW_MERKLE_BODY_DOMAIN_BYTES, body_bytes);
    let root_b3 = blake3_domain_hash_nostd(&SW_MERKLE_V2_DOMAIN_BYTES, canonical_bytes);
    verify_ssa_merkle_v2_witness_core(
        &SSA_MERKLE_SCHEMA_V1_BYTES,
        &SSA_MERKLE_NODE_KIND_V2_BYTES,
        arity,
        num_slots,
        ret_slot,
        edge_count,
        entry_pre_b3,
        canonical_bytes,
        expected_header_prefix,
        &body_b3,
        &root_b3,
    )
}

/// Finalize a domain-separated SSA program digest (`compute_store_world_ssa_blake3` or
/// `compute_portable_store_world_prog_blake3`), verify header bounds, and mint
/// [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_merkle_witness_wf(w),
            Err(_) => true,
        }
))]
pub fn finalize_ssa_program_digest_core(
    domain: &[u8],
    payload: &[u8],
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    edge_count: usize,
) -> SsaMerkleResult {
    let hw = match verify_ssa_merkle_header(arity, num_slots, ret_slot, edge_count) {
        Ok(w) => w,
        Err(e) => return Err(map_smr_err_to_core(e)),
    };
    let ar = hw.arity();
    let ns = hw.num_slots();
    let rs = hw.ret_slot();
    let ec = hw.edge_count();
    if ar < 1
        || ar > SSA_MAX_ARITY as u32
        || ns < SSA_MIN_SLOTS as u32
        || ns > SSA_MAX_SLOTS as u32
        || rs >= ns
    {
        return Err(SsaAstRecipeError::MerkleHeaderMismatch);
    }
    let digest = blake3_domain_hash_nostd(domain, payload);
    Ok(VerifiedSsaMerkleWitness {
        arity: ar,
        num_slots: ns,
        ret_slot: rs,
        edge_count: ec,
        entry_pre_digest: [0u8; 32],
        body_digest: [0u8; 32],
        root_digest: digest,
    })
}

// ============================================================================
// Section 9: Verus-Verified `T2_PORTABLE_BYTECODE` WASM Admission & Execution
// ============================================================================

/// Map a [`WasmImportAllowlistPolicy`] to its canonical Lean policy identifier string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wasm_t2_import_policy_tag(pol: WasmImportAllowlistPolicy) -> &'static str {
    match pol {
        WasmImportAllowlistPolicy::DenyAll => "pureNoImportPolicy",
        WasmImportAllowlistPolicy::EnvMemoryOnly => "envMemoryOnlyPolicy",
    }
}

/// Map a [`WasmImportAllowlistPolicy`] to its canonical Lean policy byte slice.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wasm_t2_import_policy_bytes(pol: WasmImportAllowlistPolicy) -> &'static [u8] {
    match pol {
        WasmImportAllowlistPolicy::DenyAll => &WASM_T2_POL_DENY_BYTES,
        WasmImportAllowlistPolicy::EnvMemoryOnly => &WASM_T2_POL_ENVMEM_BYTES,
    }
}

/// Map a [`WasmInterpError`] to its canonical `E_WASM_T2_*` error code string.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_wasm_interp_err_code(e: WasmInterpError) -> &'static str {
    match e {
        WasmInterpError::UnauthorizedImport => E_WASM_T2_ROGUE_IMPORT,
        WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => {
            E_WASM_T2_ULEB128_OVERFLOW
        }
        WasmInterpError::UnguardedI32WrapI64 => E_WASM_T2_UNGUARDED_WRAP,
        WasmInterpError::ExportNotFound => E_WASM_T2_EXPORT_NOT_FOUND,
        _ => E_WASM_T2_INVALID_MODULE,
    }
}

/// Map a [`WasmInterpError`] to [`SsaAstRecipeError`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn map_wasm_interp_err_core(e: WasmInterpError) -> SsaAstRecipeError {
    match e {
        WasmInterpError::UnauthorizedImport => SsaAstRecipeError::WasmRogueImport,
        WasmInterpError::Uleb128Overflow | WasmInterpError::Sleb128Overflow => {
            SsaAstRecipeError::WasmUleb128Overflow
        }
        WasmInterpError::UnguardedI32WrapI64 => SsaAstRecipeError::WasmUnguardedWrap,
        WasmInterpError::ExportNotFound => SsaAstRecipeError::WasmExportNotFound,
        _ => SsaAstRecipeError::WasmInvalidModule,
    }
}

/// Return the canonical string bytes for residual tag `0..=4`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wasm_t2_residual_tag_bytes(tag: u8) -> &'static [u8] {
    if tag == WASM_T2_RES_PHYSICAL_CPU {
        &WASM_T2_RES_0_BYTES
    } else if tag == WASM_T2_RES_SIDE_CHANNELS {
        &WASM_T2_RES_1_BYTES
    } else if tag == WASM_T2_RES_PINNED_VERIFIERS {
        &WASM_T2_RES_2_BYTES
    } else if tag == WASM_T2_RES_HOST_JIT {
        &WASM_T2_RES_3_BYTES
    } else {
        &WASM_T2_RES_VERIFIED_INTERP_BYTES
    }
}

/// Map residual tag `0..=4` to its `wasm_t2_admit_core` disclosure bitmask flag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wasm_t2_residual_disclosure_flag(tag: u8) -> u32 {
    if tag == WASM_T2_RES_PHYSICAL_CPU {
        RESIDUAL_PHYSICAL_CPU_SILICON
    } else if tag == WASM_T2_RES_PINNED_VERIFIERS {
        RESIDUAL_PINNED_VERIFIER_BINARIES
    } else if tag == WASM_T2_RES_HOST_JIT {
        RESIDUAL_BROWSER_WASM_JIT
    } else {
        0u32
    }
}

/// Map execution mode tag (`0` HostJit, `1` VerifiedInterp) to `wasm_t2_admit_core` tier byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> spec_mode_tag_valid(mode_tag)
))]
pub const fn wasm_t2_mode_tier_code(mode_tag: u8) -> Result<u8, SsaAstRecipeError> {
    if mode_tag == WASM_T2_MODE_TAG_HOST_JIT {
        Ok(WASM_T2_TIER_HOST_JIT)
    } else if mode_tag == WASM_T2_MODE_TAG_VERIFIED_INTERP {
        Ok(WASM_T2_TIER_VERIFIED_INTERP)
    } else {
        Err(SsaAstRecipeError::InvalidExecModeTag)
    }
}

/// Map execution mode tag (`0` HostJit, `1` VerifiedInterp) to canonical mode bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wasm_t2_mode_tag_bytes(mode_tag: u8) -> &'static [u8] {
    if mode_tag == WASM_T2_MODE_TAG_HOST_JIT {
        &WASM_T2_MODE_JIT_BYTES
    } else {
        &WASM_T2_MODE_INTERP_BYTES
    }
}

/// Validate a WASM T2 export identifier (`1..=128` ASCII `[0-9A-Za-z_]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> spec_is_valid_wasm_export_ident(en@)
))]
pub fn validate_wasm_t2_export_ident_core(en: &[u8]) -> CoreUnitResult {
    if en.len() == 0 {
        return Err(SsaAstRecipeError::WasmExportNotFound);
    }
    if en.len() > WASM_T2_MAX_EXPORT_IDENT_LEN || !is_ascii_alnum_us_bytes(en) {
        return Err(SsaAstRecipeError::WasmInvalidExportName);
    }
    Ok(())
}

/// Deduplicate, sort, and verify completeness of declared `ResidualAssumption` tags (`0..=4`)
/// against `mode_tag` and [`verify_wasm_t2_disclosures`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(set) => spec_mode_tag_valid(mode_tag)
                && spec_residual_set_has_mode_reqs(mode_tag, set.bitmask)
                && set.len <= WASM_T2_RESIDUAL_VARIANT_COUNT,
            Err(_) => true,
        }
))]
pub fn normalize_and_verify_wasm_t2_residuals_core(
    mode_tag: u8,
    tags: &[u8],
) -> CoreResidualsResult {
    let tier = wasm_t2_mode_tier_code(mode_tag)?;
    let mut bits: u8 = 0u8;
    let mut dmask: u32 = 0u32;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= tags@.len(),
        decreases tags@.len() - i,
    ))]
    while i < tags.len() {
        let t = tags[i];
        if t >= WASM_T2_RESIDUAL_VARIANT_COUNT as u8 {
            return Err(SsaAstRecipeError::InvalidResidualTag);
        }
        bits = bits | (1u8 << t);
        dmask = dmask | wasm_t2_residual_disclosure_flag(t);
        i = i + 1;
    }
    if (bits & WASM_T2_RES_BASELINE_BITS) != WASM_T2_RES_BASELINE_BITS {
        return Err(SsaAstRecipeError::WasmMissingBaselineResidual);
    }
    if mode_tag == WASM_T2_MODE_TAG_HOST_JIT {
        if (bits & WASM_T2_RES_HOST_JIT_BIT) == 0u8 {
            return Err(SsaAstRecipeError::WasmMissingHostJitResidual);
        }
        if verify_wasm_t2_disclosures(tier, dmask).is_err() {
            return Err(SsaAstRecipeError::WasmMissingHostJitResidual);
        }
    } else {
        if (bits & WASM_T2_RES_VERIFIED_INTERP_BIT) == 0u8 {
            return Err(SsaAstRecipeError::WasmMissingVerifiedInterpResidual);
        }
        if verify_wasm_t2_disclosures(tier, dmask).is_err() {
            return Err(SsaAstRecipeError::WasmMissingVerifiedInterpResidual);
        }
    }
    let mut out = [0u8; WASM_T2_RESIDUAL_VARIANT_COUNT];
    let mut len: usize = 0;
    let mut t: u8 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= t <= WASM_T2_RESIDUAL_VARIANT_COUNT as u8,
            0 <= len <= t as usize,
        decreases WASM_T2_RESIDUAL_VARIANT_COUNT - t as usize,
    ))]
    while t < WASM_T2_RESIDUAL_VARIANT_COUNT as u8 {
        if (bits & (1u8 << t)) != 0u8 {
            out[len] = t;
            len = len + 1;
        }
        t = t + 1;
    }
    Ok(CoreCanonicalResidualSet {
        tags: out,
        len,
        bitmask: bits,
        disclosure_mask: dmask,
    })
}

/// Compute canonical `T2_PORTABLE_BYTECODE` WASM artifact digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_wasm_t2_artifact_digest_core(ssa: &[u8; 32], wb: &[u8]) -> [u8; 32] {
    let ssa_hex = encode_digest32_hex_bytes(ssa);
    let mut h = CoreDomainHasher::new_domain(&WASM_T2_ART_DOM_BYTES);
    h.update_cstr(&WASM_T2_TIER_BYTES);
    h.update_cstr(&ssa_hex);
    h.update_u64_le(wb.len() as u64);
    h.update_bytes(wb);
    h.finalize()
}

/// Compute canonical `T2_PORTABLE_BYTECODE` consumer statement digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_wasm_t2_statement_digest_core(
    digs6: &[[u8; 32]; 6],
    export_name: &[u8],
    pol: WasmImportAllowlistPolicy,
    mode_tag: u8,
    residual_tags: &[u8],
) -> [u8; 32] {
    let mut h = CoreDomainHasher::new_domain(&WASM_T2_STM_DOM_BYTES);
    h.update_cstr(&WASM_T2_TIER_BYTES);
    h.update_cstr(&WASM_T2_SEM_BYTES);
    h.update_cstr(&WASM_T2_THM_BYTES);
    h.update_cstr(&WASM_T2_BND_BYTES);
    h.update_digests(digs6);
    h.update_len_prefixed_cstr(export_name);
    h.update_cstr(wasm_t2_import_policy_bytes(pol));
    h.update_cstr(wasm_t2_mode_tag_bytes(mode_tag));
    h.update_u64_le(residual_tags.len() as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= residual_tags@.len(),
        decreases residual_tags@.len() - i,
    ))]
    while i < residual_tags.len() {
        h.update_len_prefixed_cstr(wasm_t2_residual_tag_bytes(residual_tags[i]));
        i = i + 1;
    }
    h.finalize()
}

/// Compute canonical `T2_PORTABLE_BYTECODE` receipt digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_wasm_t2_receipt_digest_core(
    digs7: &[[u8; 32]; 7],
    export_name: &[u8],
    live: bool,
) -> [u8; 32] {
    let mut h = CoreDomainHasher::new_domain(&WASM_T2_RCP_DOM_BYTES);
    h.update_cstr(&WASM_T2_RCP_DOM_BYTES);
    h.update_cstr(&WASM_T2_TIER_BYTES);
    h.update_cstr(&WASM_T2_SEM_BYTES);
    h.update_cstr(&WASM_T2_THM_BYTES);
    h.update_digests(digs7);
    h.update_len_prefixed_cstr(export_name);
    h.update_bool(live);
    h.update_u64_le(WASM_T2_NANODA_STACK_BYTES);
    h.finalize()
}

/// Serialize exact 294-byte `T2_PORTABLE_BYTECODE` LMS signing message.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_wasm_t2_lms_signing_msg_core(digs7: &[[u8; 32]; 7]) -> [u8; WASM_T2_LMS_MSG_LEN] {
    let mut out = [0u8; WASM_T2_LMS_MSG_LEN];
    let mut pos: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 26,
            pos == i,
        decreases 26 - i,
    ))]
    while i < 26 {
        out[pos] = WASM_T2_LMS_DOM_BYTES[i];
        pos = pos + 1;
        i = i + 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 20,
            pos == 26 + i,
        decreases 20 - i,
    ))]
    while i < 20 {
        out[pos] = WASM_T2_TIER_BYTES[i];
        pos = pos + 1;
        i = i + 1;
    }
    out[pos] = 0u8;
    pos = pos + 1;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 22,
            pos == 47 + i,
        decreases 22 - i,
    ))]
    while i < 22 {
        out[pos] = WASM_T2_SEM_BYTES[i];
        pos = pos + 1;
        i = i + 1;
    }
    out[pos] = 0u8;
    pos = pos + 1;
    let mut d: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= d <= 7,
            pos == 70 + d * 32,
        decreases 7 - d,
    ))]
    while d < 7 {
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= 32,
                0 <= d < 7,
                pos == 70 + d * 32 + j,
            decreases 32 - j,
        ))]
        while j < 32 {
            out[pos] = digs7[d][j];
            pos = pos + 1;
            j = j + 1;
        }
        d = d + 1;
    }
    out
}

/// Check whether a single Lean axiom name is in `["propext", "Classical.choice", "Quot.sound"]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_permitted_wasm_t2_axiom_bytes(ax: &[u8]) -> bool {
    core_bytes_eq(ax, &WASM_T2_AXIOM_PROPEXT)
        || core_bytes_eq(ax, &WASM_T2_AXIOM_CHOICE)
        || core_bytes_eq(ax, &WASM_T2_AXIOM_QUOT)
}

/// Verify non-dev-key LMS custody for a `T2_PORTABLE_BYTECODE` live replay token.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_pubkey_custody_core(
    wasm_raw: &[u8; 32],
    spec_id: &[u8; 32],
    pk_hex: &[u8],
    dev_ci_pk: &[u8; 32],
) -> CoreUnitResult {
    let dev_hex = encode_digest32_hex_bytes(dev_ci_pk);
    let pk_nz = pk_hex.len() > 0;
    let is_dev = core_bytes_eq(pk_hex, &dev_hex);
    if verify_wasm_t2_custody(
        is_nonzero_digest32(wasm_raw),
        is_nonzero_digest32(spec_id),
        pk_nz,
        is_dev,
        true,
    )
    .is_err()
    {
        return Err(SsaAstRecipeError::WasmLmsAuthFailed);
    }
    Ok(())
}

/// Validate a `T2_PORTABLE_BYTECODE` WebAssembly binary, export identifier, header, import
/// policy, every function body's guarded `i32.wrap_i64` invariant, and exported entry symbol.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_wasm_t2_module_and_guards_core(
    wb: &[u8],
    pol: WasmImportAllowlistPolicy,
    export_name: &[u8],
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> CoreWasmSummaryResult {
    if ops_buf.len() != ctrl_buf.len() {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    validate_wasm_t2_export_ident_core(export_name)?;
    if verify_wasm_t2_header(wb).is_err() {
        return Err(SsaAstRecipeError::WasmInvalidModule);
    }
    let sum = match validate_wasm_module_core(wb, pol) {
        Ok(s) => s,
        Err(e) => return Err(map_wasm_interp_err_core(e)),
    };
    let count = sum.code_count as usize;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= count,
            ops_buf@.len() == ctrl_buf@.len(),
        decreases count - i,
    ))]
    while i < count {
        let (cs, ce) = match lookup_code_body_span_core(wb, pol, i) {
            Ok(v) => v,
            Err(e) => return Err(map_wasm_interp_err_core(e)),
        };
        if cs > ce || ce > wb.len() {
            return Err(SsaAstRecipeError::WasmInvalidModule);
        }
        let body = &wb[cs..ce];
        let loc_off = match skip_code_body_locals_prefix(body) {
            Ok(o) => o,
            Err(e) => return Err(map_wasm_interp_err_core(e)),
        };
        if loc_off > body.len() {
            return Err(SsaAstRecipeError::WasmInvalidModule);
        }
        let expr = &body[loc_off..body.len()];
        let n = match decode_wasm_body_ops(expr, ops_buf, ctrl_buf) {
            Ok(k) => k,
            Err(e) => return Err(map_wasm_interp_err_core(e)),
        };
        if let Err(e) = check_guarded_i32_wrap_i64_ops(ops_buf, n) {
            return Err(map_wasm_interp_err_core(e));
        }
        i = i + 1;
    }
    if let Err(e) = find_exported_func_core(wb, pol, export_name) {
        return Err(map_wasm_interp_err_core(e));
    }
    Ok(sum)
}

/// Audit all untrusted `T2_PORTABLE_BYTECODE` receipt fields against the consumer statement and
/// re-checked module digests, minting [`VerifiedRecipePlanWitness`] with `wasm_t2_live == false`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_recipe_wasm_checked(w) && !spec_recipe_wasm_live(w),
            Err(_) => true,
        }
))]
pub fn verify_wasm_t2_untrusted_receipt_core(c: &CoreWasmT2ReceiptCheck<'_>) -> RecipePlanResult {
    if !core_bytes_eq(c.schema, &WASM_T2_RCP_DOM_BYTES) {
        return Err(SsaAstRecipeError::WasmBindingMismatch);
    }
    if !core_bytes_eq(c.verification_tier, &WASM_T2_TIER_BYTES) {
        return Err(SsaAstRecipeError::WasmTierForbidden);
    }
    if !core_bytes_eq(c.semantics_module, &WASM_T2_SEM_BYTES)
        || !core_bytes_eq(c.soundness_theorem, &WASM_T2_THM_BYTES)
    {
        return Err(SsaAstRecipeError::WasmSemanticsMismatch);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 7,
        decreases 7 - i,
    ))]
    while i < 7 {
        if !digest32_eq_core(&c.claimed_digests[i], &c.stmt_digests[i]) {
            return Err(SsaAstRecipeError::WasmBindingMismatch);
        }
        i = i + 1;
    }
    if !digest32_eq_core(&c.claimed_digests[4], &c.recheck_raw)
        || !digest32_eq_core(&c.claimed_digests[5], &c.recheck_artifact)
        || !core_bytes_eq(c.claimed_export, c.stmt_export)
    {
        return Err(SsaAstRecipeError::WasmBindingMismatch);
    }
    let claimed_ras =
        normalize_and_verify_wasm_t2_residuals_core(c.mode_tag, c.claimed_residual_tags)?;
    let stmt_ras = normalize_and_verify_wasm_t2_residuals_core(c.mode_tag, c.stmt_residual_tags)?;
    if claimed_ras.bitmask != stmt_ras.bitmask {
        return Err(SsaAstRecipeError::WasmResidualMismatch);
    }
    if !c.axioms_ok {
        return Err(SsaAstRecipeError::WasmForbiddenAxiom);
    }
    if c.nanoda_stack_size_bytes != WASM_T2_NANODA_STACK_BYTES
        || !c.nanoda_passed
        || !c.con_ron_passed
        || !c.leanchecker_paranoid_passed
    {
        return Err(SsaAstRecipeError::WasmKernelGateFailed);
    }
    if c.has_claimed_receipt_blake3 {
        let exp =
            compute_wasm_t2_receipt_digest_core(&c.stmt_digests, c.stmt_export, c.live_replayed);
        if !digest32_eq_core(&c.claimed_receipt_blake3, &exp) {
            return Err(SsaAstRecipeError::WasmReceiptDigestMismatch);
        }
    }
    let receipt_digest = compute_wasm_t2_receipt_digest_core(&c.stmt_digests, c.stmt_export, false);
    Ok(VerifiedRecipePlanWitness {
        layer_digests_valid: false,
        contract_match: false,
        wasm_t2_checked: true,
        wasm_t2_live: false,
        receipt_digest,
    })
}

/// Verify constant-time digest binding, header, residual disclosure, and non-dev-key LMS custody
/// for live-replayed `T2_PORTABLE_BYTECODE` admission, minting [`VerifiedRecipePlanWitness`] with
/// `wasm_t2_live == true`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) => spec_recipe_wasm_checked(w) && spec_recipe_wasm_live(w),
            Err(_) => true,
        }
))]
pub fn verify_wasm_t2_live_token_admission_core(
    wb: &[u8],
    stmt_digests: &[[u8; 32]; 7],
    stmt_export: &[u8],
    mode_tag: u8,
    stmt_residual_tags: &[u8],
    recheck_raw: &[u8; 32],
    recheck_artifact: &[u8; 32],
    tok_stmt: &[u8; 32],
    tok_art: &[u8; 32],
    tok_raw: &[u8; 32],
    tok_pk_hex: &[u8],
    dev_ci_pk: &[u8; 32],
) -> RecipePlanResult {
    if !ct_eq_32(recheck_raw, &stmt_digests[4])
        || !ct_eq_32(recheck_artifact, &stmt_digests[5])
        || !ct_eq_32(tok_stmt, &stmt_digests[6])
        || !ct_eq_32(tok_art, &stmt_digests[5])
        || !ct_eq_32(tok_raw, &stmt_digests[4])
    {
        return Err(SsaAstRecipeError::WasmBindingMismatch);
    }
    let tier = wasm_t2_mode_tier_code(mode_tag)?;
    let ras = normalize_and_verify_wasm_t2_residuals_core(mode_tag, stmt_residual_tags)?;
    let dev_hex = encode_digest32_hex_bytes(dev_ci_pk);
    let pk_nz = tok_pk_hex.len() > 0;
    let is_dev = core_bytes_eq(tok_pk_hex, &dev_hex);
    if verify_wasm_t2_admission(
        wb,
        tier,
        ras.disclosure_mask,
        is_nonzero_digest32(recheck_raw),
        is_nonzero_digest32(&stmt_digests[0]),
        pk_nz,
        is_dev,
        true,
    )
    .is_err()
    {
        return Err(SsaAstRecipeError::WasmBindingMismatch);
    }
    let receipt_digest = compute_wasm_t2_receipt_digest_core(stmt_digests, stmt_export, true);
    Ok(VerifiedRecipePlanWitness {
        layer_digests_valid: false,
        contract_match: false,
        wasm_t2_checked: true,
        wasm_t2_live: true,
        receipt_digest,
    })
}

/// Verify all preconditions for executing an admitted `T2_PORTABLE_BYTECODE` WASM module in the
/// verified interpreter (`live_replayed`, `VerifiedWasmInterpCore`, exact module BLAKE3, and
/// exact `pages * 65536 == mem_len` linear memory geometry).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() ==> (live_replayed
            && mode_tag == WASM_T2_MODE_TAG_VERIFIED_INTERP
            && (pages as u64) * WASM_CORE_PAGE_SIZE == mem_len as u64)
))]
pub fn verify_wasm_t2_exec_preconditions_core(
    live_replayed: bool,
    mode_tag: u8,
    wb: &[u8],
    expected_wasm_raw: &[u8; 32],
    pages: u32,
    mem_len: usize,
) -> CoreUnitResult {
    if !live_replayed {
        return Err(SsaAstRecipeError::WasmUnverifiedExecForbidden);
    }
    if mode_tag != WASM_T2_MODE_TAG_VERIFIED_INTERP {
        return Err(SsaAstRecipeError::WasmUnsupportedExecMode);
    }
    let actual = blake3_hash_256(wb);
    if !digest32_eq_core(&actual, expected_wasm_raw) {
        return Err(SsaAstRecipeError::WasmBindingMismatch);
    }
    let expected_mem = match (pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) {
        Some(v) => v,
        None => return Err(SsaAstRecipeError::WasmExecutionFailed),
    };
    if expected_mem != mem_len as u64 {
        return Err(SsaAstRecipeError::WasmExecutionFailed);
    }
    Ok(())
}

// ============================================================================
// Section 10: POD WASM T2 Public Types, Re-Export Facade, & Batch Merkle Encoders
// ============================================================================

/// Canonical `#![no_std]` residual assumption taxonomy for `T2_PORTABLE_BYTECODE` WASM.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    PinnedExternalVerifierBinaries,
    WasmHostJit,
    WasmVerifiedInterpreter,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ResidualAssumption {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_str(self) -> &'static str {
        match self {
            ResidualAssumption::PhysicalCpuSilicon => "physical_cpu_silicon",
            ResidualAssumption::MicroarchitecturalSideChannels => {
                "microarchitectural_side_channels"
            }
            ResidualAssumption::PinnedExternalVerifierBinaries => {
                "pinned_external_verifier_binaries"
            }
            ResidualAssumption::WasmHostJit => "host_wasm_jit_outside_lean_tcb",
            ResidualAssumption::WasmVerifiedInterpreter => "wasm_verified_interpreter",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tag(self) -> u8 {
        match self {
            ResidualAssumption::PhysicalCpuSilicon => WASM_T2_RES_PHYSICAL_CPU,
            ResidualAssumption::MicroarchitecturalSideChannels => WASM_T2_RES_SIDE_CHANNELS,
            ResidualAssumption::PinnedExternalVerifierBinaries => WASM_T2_RES_PINNED_VERIFIERS,
            ResidualAssumption::WasmHostJit => WASM_T2_RES_HOST_JIT,
            ResidualAssumption::WasmVerifiedInterpreter => WASM_T2_RES_VERIFIED_INTERP,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_tag_checked(t: u8) -> Self {
        if t == WASM_T2_RES_PHYSICAL_CPU {
            ResidualAssumption::PhysicalCpuSilicon
        } else if t == WASM_T2_RES_SIDE_CHANNELS {
            ResidualAssumption::MicroarchitecturalSideChannels
        } else if t == WASM_T2_RES_PINNED_VERIFIERS {
            ResidualAssumption::PinnedExternalVerifierBinaries
        } else if t == WASM_T2_RES_HOST_JIT {
            ResidualAssumption::WasmHostJit
        } else {
            ResidualAssumption::WasmVerifiedInterpreter
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mandatory_for_host_jit() -> [Self; 4] {
        [
            ResidualAssumption::PhysicalCpuSilicon,
            ResidualAssumption::MicroarchitecturalSideChannels,
            ResidualAssumption::PinnedExternalVerifierBinaries,
            ResidualAssumption::WasmHostJit,
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mandatory_for_verified_interp() -> [Self; 4] {
        [
            ResidualAssumption::PhysicalCpuSilicon,
            ResidualAssumption::MicroarchitecturalSideChannels,
            ResidualAssumption::PinnedExternalVerifierBinaries,
            ResidualAssumption::WasmVerifiedInterpreter,
        ]
    }
}

/// Canonical `#![no_std]` execution mode for `T2_PORTABLE_BYTECODE` WebAssembly modules.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmT2ExecutionMode {
    HostWasmJit,
    VerifiedWasmInterpCore,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WasmT2ExecutionMode {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            WasmT2ExecutionMode::HostWasmJit => "host_wasm_jit",
            WasmT2ExecutionMode::VerifiedWasmInterpCore => "verified_wasm_interp_core",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tag(self) -> u8 {
        match self {
            WasmT2ExecutionMode::HostWasmJit => WASM_T2_MODE_TAG_HOST_JIT,
            WasmT2ExecutionMode::VerifiedWasmInterpCore => WASM_T2_MODE_TAG_VERIFIED_INTERP,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool {
        matches!(self, WasmT2ExecutionMode::HostWasmJit)
    }
}

/// Pure `#![no_std]` consumer-owned specification for `T2_PORTABLE_BYTECODE` WASM statement
/// generation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerWasmT2Spec<'a> {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub export_name: &'a str,
    pub wasm_bytes: &'a [u8],
    pub import_policy: WasmImportAllowlistPolicy,
    pub execution_mode: WasmT2ExecutionMode,
    pub declared_residuals: &'a [ResidualAssumption],
}

/// Pure `#![no_std]` untrusted receipt input audited by `admit_wasm_t2_receipt`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UntrustedWasmT2ReceiptInput<'a> {
    pub schema: &'a str,
    pub verification_tier: &'a str,
    pub semantics_module: &'a str,
    pub soundness_theorem: &'a str,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub wasm_raw_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub statement_blake3: [u8; 32],
    pub export_name: &'a str,
    pub residual_assumptions: &'a [ResidualAssumption],
    pub axioms: &'a [&'a str],
    pub nanoda_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub live_replayed: bool,
    pub receipt_blake3: Option<[u8; 32]>,
}

/// Verified build output of [`build_wasm_t2_statement_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreWasmT2StatementBuild {
    pub digests: [[u8; 32]; 7],
    pub residuals: CoreCanonicalResidualSet,
    pub summary: WasmModuleSummary,
}

/// Single-line result alias for [`build_wasm_t2_statement_core`].
pub type CoreWasmStmtBuildResult = Result<CoreWasmT2StatementBuild, SsaAstRecipeError>;

/// Normalize a slice of [`ResidualAssumption`] values in Verus without heap allocation.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(set) => set.len <= WASM_T2_RESIDUAL_VARIANT_COUNT,
            Err(_) => true,
        }
))]
pub fn normalize_residual_slice_core(
    mode: WasmT2ExecutionMode,
    dec: &[ResidualAssumption],
) -> CoreResidualsResult {
    let mut mask: u8 = 0u8;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= dec@.len(),
        decreases dec@.len() - i,
    ))]
    while i < dec.len() {
        let t = dec[i].tag();
        if t < WASM_T2_RESIDUAL_VARIANT_COUNT as u8 {
            mask = mask | (1u8 << t);
        }
        i = i + 1;
    }
    let mut buf = [0u8; WASM_T2_RESIDUAL_VARIANT_COUNT];
    let mut len: usize = 0;
    let mut t: u8 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= t <= WASM_T2_RESIDUAL_VARIANT_COUNT as u8,
            0 <= len <= t as usize,
        decreases WASM_T2_RESIDUAL_VARIANT_COUNT - t as usize,
    ))]
    while t < WASM_T2_RESIDUAL_VARIANT_COUNT as u8 {
        if (mask & (1u8 << t)) != 0u8 {
            buf[len] = t;
            len = len + 1;
        }
        t = t + 1;
    }
    normalize_and_verify_wasm_t2_residuals_core(mode.tag(), &buf[0..len])
}

/// Build verified 7-digest bundle, normalized residual set, and [`WasmModuleSummary`] from
/// [`ConsumerWasmT2Spec`] in one Verus-verified `#![no_std]` call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_wasm_t2_statement_core(
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    ssa_blake3: &[u8; 32],
    export_name: &[u8],
    wasm_bytes: &[u8],
    pol: WasmImportAllowlistPolicy,
    mode: WasmT2ExecutionMode,
    declared_residuals: &[ResidualAssumption],
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> CoreWasmStmtBuildResult {
    let residuals = normalize_residual_slice_core(mode, declared_residuals)?;
    let summary =
        validate_wasm_t2_module_and_guards_core(wasm_bytes, pol, export_name, ops_buf, ctrl_buf)?;
    let raw_b3 = blake3_hash_256(wasm_bytes);
    let art_b3 = compute_wasm_t2_artifact_digest_core(ssa_blake3, wasm_bytes);
    let d6 = [*spec_id, *contract_id, *abi_id, *ssa_blake3, raw_b3, art_b3];
    let rlen = residuals.len;
    let sb = compute_wasm_t2_statement_digest_core(
        &d6,
        export_name,
        pol,
        mode.tag(),
        &residuals.tags[0..rlen],
    );
    Ok(CoreWasmT2StatementBuild {
        digests: [d6[0], d6[1], d6[2], d6[3], d6[4], d6[5], sb],
        residuals,
        summary,
    })
}

/// Verify an untrusted WASM T2 receipt against a consumer statement using direct
/// [`ResidualAssumption`] slices, minting [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_untrusted_direct_core(
    schema: &[u8],
    verification_tier: &[u8],
    semantics_module: &[u8],
    soundness_theorem: &[u8],
    claimed_digests: &[[u8; 32]; 7],
    stmt_digests: &[[u8; 32]; 7],
    recheck_raw: &[u8; 32],
    recheck_artifact: &[u8; 32],
    claimed_export: &[u8],
    stmt_export: &[u8],
    mode: WasmT2ExecutionMode,
    claimed_residuals: &[ResidualAssumption],
    stmt_residuals: &[ResidualAssumption],
    axioms_ok: bool,
    nanoda_passed: bool,
    nanoda_stack_size_bytes: u64,
    con_ron_passed: bool,
    leanchecker_paranoid_passed: bool,
    live_replayed: bool,
    claimed_receipt_blake3: Option<[u8; 32]>,
) -> RecipePlanResult {
    let cr = normalize_residual_slice_core(mode, claimed_residuals)?;
    let sr = normalize_residual_slice_core(mode, stmt_residuals)?;
    let (has_rb, rb_val) = match claimed_receipt_blake3 {
        Some(v) => (true, v),
        None => (false, [0u8; 32]),
    };
    let chk = CoreWasmT2ReceiptCheck {
        schema,
        verification_tier,
        semantics_module,
        soundness_theorem,
        claimed_digests: *claimed_digests,
        stmt_digests: *stmt_digests,
        recheck_raw: *recheck_raw,
        recheck_artifact: *recheck_artifact,
        claimed_export,
        stmt_export,
        mode_tag: mode.tag(),
        claimed_residual_tags: &cr.tags[0..cr.len],
        stmt_residual_tags: &sr.tags[0..sr.len],
        axioms_ok,
        nanoda_passed,
        nanoda_stack_size_bytes,
        con_ron_passed,
        leanchecker_paranoid_passed,
        live_replayed,
        has_claimed_receipt_blake3: has_rb,
        claimed_receipt_blake3: rb_val,
    };
    verify_wasm_t2_untrusted_receipt_core(&chk)
}

/// Verify live replay token admission using direct [`ResidualAssumption`] slice, minting
/// [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_live_token_direct_core(
    wb: &[u8],
    stmt_digests: &[[u8; 32]; 7],
    stmt_export: &[u8],
    mode: WasmT2ExecutionMode,
    stmt_residuals: &[ResidualAssumption],
    recheck_raw: &[u8; 32],
    recheck_artifact: &[u8; 32],
    tok_stmt: &[u8; 32],
    tok_art: &[u8; 32],
    tok_raw: &[u8; 32],
    tok_pk_hex: &[u8],
    dev_ci_pk: &[u8; 32],
) -> RecipePlanResult {
    let sr = normalize_residual_slice_core(mode, stmt_residuals)?;
    verify_wasm_t2_live_token_admission_core(
        wb,
        stmt_digests,
        stmt_export,
        mode.tag(),
        &sr.tags[0..sr.len],
        recheck_raw,
        recheck_artifact,
        tok_stmt,
        tok_art,
        tok_raw,
        tok_pk_hex,
        dev_ci_pk,
    )
}

/// Public re-export facade for `noble-verify-core::wasm_t2`.
pub mod wasm_t2_exports {
    pub use super::{
        ConsumerWasmT2Spec, ResidualAssumption, UntrustedWasmT2ReceiptInput, WasmT2ExecutionMode,
        E_WASM_T2_BINDING_MISMATCH, E_WASM_T2_EXECUTION_FAILED, E_WASM_T2_EXPORT_NOT_FOUND,
        E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_INVALID_EXPORT_NAME, E_WASM_T2_INVALID_MODULE,
        E_WASM_T2_KERNEL_GATE_FAILED, E_WASM_T2_LMS_AUTH_FAILED,
        E_WASM_T2_MISSING_BASELINE_RESIDUAL, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
        E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
        E_WASM_T2_RESIDUAL_MISMATCH, E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_SEMANTICS_MISMATCH,
        E_WASM_T2_TIER_FORBIDDEN, E_WASM_T2_ULEB128_OVERFLOW, E_WASM_T2_UNGUARDED_WRAP,
        E_WASM_T2_UNSUPPORTED_EXEC_MODE, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
        WASM_T2_ARTIFACT_DOMAIN, WASM_T2_BOUNDARY_CONST, WASM_T2_LIVE_REPLAYED_MODE,
        WASM_T2_LMS_SIGN_DOMAIN, WASM_T2_NANODA_STACK_BYTES, WASM_T2_PERMITTED_AXIOMS,
        WASM_T2_RECEIPT_DOMAIN, WASM_T2_RECEIPT_SCHEMA, WASM_T2_SEMANTICS_MODULE,
        WASM_T2_SOUNDNESS_THEOREM, WASM_T2_STATEMENT_DOMAIN, WASM_T2_STRUCTURAL_ONLY_MODE,
        WASM_T2_TIER_CANONICAL, WASM_T2_VALIDATOR_FN,
    };
}

// ============================================================================
// Section 11: Verus-Verified Batch Canonical SSA Entry-Pre, Stmt & Edge Encoders
// ============================================================================

/// Append bytes `src` into `out` at cursor `*pos`, checking capacity.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        *final(pos) <= final(out)@.len(),
))]
fn append_bytes_core(out: &mut [u8], pos: &mut usize, src: &[u8]) -> CoreUnitResult {
    let cur = *pos;
    let out_len = out.len();
    if src.len() > out_len - cur {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= src@.len(),
            out@.len() == old(out)@.len(),
            out_len == out@.len(),
            cur + src@.len() <= out_len,
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        out[cur + i] = src[i];
        i = i + 1;
    }
    *pos = cur + src.len();
    Ok(())
}

/// Append a single byte `b` into `out` at `*pos`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        *final(pos) <= final(out)@.len(),
))]
fn append_byte_core(out: &mut [u8], pos: &mut usize, b: u8) -> CoreUnitResult {
    let cur = *pos;
    if cur >= out.len() {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    out[cur] = b;
    *pos = cur + 1;
    Ok(())
}

/// Append a `usize` encoded as `u32` LE into `out` at `*pos`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(pos) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        *final(pos) <= final(out)@.len(),
))]
fn append_u32_core(out: &mut [u8], pos: &mut usize, v: usize) -> CoreUnitResult {
    let b = core_usize_to_u32_le(v)?;
    append_bytes_core(out, pos, &b)
}

/// Encode a complete `StoreWorldEntryPre` canonically into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len(),
            Err(_) => true,
        }
))]
pub fn encode_entry_pre_into_core(
    has_world_token: bool,
    readable_const: &[(usize, u64)],
    writable_const: &[(usize, u64)],
    readable_slices: &[(usize, usize, u64)],
    writable_tables: &[(usize, usize, u64, u64)],
    arg_bounds: &[(usize, u64, u64)],
    out: &mut [u8],
) -> CoreUsizeResult {
    let mut pos: usize = 0;
    append_byte_core(out, &mut pos, if has_world_token { 1u8 } else { 0u8 })?;
    append_u32_core(out, &mut pos, readable_const.len())?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= readable_const@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases readable_const@.len() - i,
    ))]
    while i < readable_const.len() {
        let (x, n) = readable_const[i];
        let rec = encode_u32_u64_pair(x, n)?;
        append_bytes_core(out, &mut pos, &rec)?;
        i = i + 1;
    }
    append_u32_core(out, &mut pos, writable_const.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= writable_const@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases writable_const@.len() - i,
    ))]
    while i < writable_const.len() {
        let (x, n) = writable_const[i];
        let rec = encode_u32_u64_pair(x, n)?;
        append_bytes_core(out, &mut pos, &rec)?;
        i = i + 1;
    }
    append_u32_core(out, &mut pos, readable_slices.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= readable_slices@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases readable_slices@.len() - i,
    ))]
    while i < readable_slices.len() {
        let (p, l, m) = readable_slices[i];
        let rec = encode_u32_u32_u64(p, l, m)?;
        append_bytes_core(out, &mut pos, &rec)?;
        i = i + 1;
    }
    append_u32_core(out, &mut pos, writable_tables.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= writable_tables@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases writable_tables@.len() - i,
    ))]
    while i < writable_tables.len() {
        let (p, c, s, m) = writable_tables[i];
        let rec = encode_u32_u32_u64_u64(p, c, s, m)?;
        append_bytes_core(out, &mut pos, &rec)?;
        i = i + 1;
    }
    append_u32_core(out, &mut pos, arg_bounds.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= arg_bounds@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases arg_bounds@.len() - i,
    ))]
    while i < arg_bounds.len() {
        let (x, lo, hi) = arg_bounds[i];
        let rec = encode_u32_u64_u64(x, lo, hi)?;
        append_bytes_core(out, &mut pos, &rec)?;
        i = i + 1;
    }
    Ok(pos)
}

/// Exact domain byte arrays for SSA v1, portable program, and Merkle v2 entry-pre hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STORE_WORLD_SSA_DOMAIN_BYTES: [u8; 28] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 112u8, 99u8, 99u8, 45u8, 115u8, 116u8, 111u8, 114u8,
    101u8, 45u8, 119u8, 111u8, 114u8, 108u8, 100u8, 45u8, 115u8, 115u8, 97u8, 47u8, 118u8, 49u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_PORTABLE_PROG_DOMAIN_BYTES: [u8; 25] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 115u8, 119u8, 45u8, 112u8, 111u8, 114u8, 116u8, 97u8,
    98u8, 108u8, 101u8, 45u8, 112u8, 114u8, 111u8, 103u8, 47u8, 118u8, 50u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SW_MERKLE_ENTRY_PRE_DOMAIN_BYTES: [u8; 44] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 109u8, 101u8, 114u8, 107u8, 108u8, 101u8, 45u8, 115u8,
    115u8, 97u8, 47u8, 118u8, 49u8, 58u8, 115u8, 116u8, 111u8, 114u8, 101u8, 45u8, 119u8, 111u8,
    114u8, 108u8, 100u8, 45u8, 101u8, 110u8, 116u8, 114u8, 121u8, 45u8, 112u8, 114u8, 101u8, 47u8,
    118u8, 50u8,
];

/// Unified POD callee descriptor (`kind`: `0` Builtin, `1` SwCallee, `2` SwImport).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreCalleePod {
    pub kind: u8,
    pub callee_idx: usize,
    pub depth: usize,
    pub arity: usize,
    pub builtin_kind_tag: u8,
    pub primary_b3: [u8; 32],
    pub raw_b3: [u8; 32],
    pub ep_off: usize,
    pub ep_len: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreCalleePod {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bi(ci: usize, kt: u8, ssa: [u8; 32], raw: [u8; 32]) -> Self {
        Self {
            kind: 0,
            callee_idx: ci,
            depth: 0,
            arity: 0,
            builtin_kind_tag: kt,
            primary_b3: ssa,
            raw_b3: raw,
            ep_off: 0,
            ep_len: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn swc(
        ci: usize,
        dp: usize,
        ar: usize,
        ssa: [u8; 32],
        raw: [u8; 32],
        ep_off: usize,
        ep_len: usize,
    ) -> Self {
        Self {
            kind: 1,
            callee_idx: ci,
            depth: dp,
            arity: ar,
            builtin_kind_tag: 0,
            primary_b3: ssa,
            raw_b3: raw,
            ep_off,
            ep_len,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn swi(
        ci: usize,
        dp: usize,
        ar: usize,
        imp: [u8; 32],
        ep_off: usize,
        ep_len: usize,
    ) -> Self {
        Self {
            kind: 2,
            callee_idx: ci,
            depth: dp,
            arity: ar,
            builtin_kind_tag: 0,
            primary_b3: imp,
            raw_b3: [0u8; 32],
            ep_off,
            ep_len,
        }
    }
}

/// Pre-order flat POD statement node carrying raw 32-byte call hashes directly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreFlatStmt {
    Nop,
    SetConst(usize, u64),
    Copy(usize, usize),
    BinOp(ScalarBinOp, usize, usize, usize),
    Mem(u8, MemRegionClass, u8, usize, usize, usize),
    Call(bool, usize, usize, [u8; 32], usize, usize),
    IfNz(usize),
    ForLoop(usize, usize),
    BreakIf(usize),
    Pair,
}

/// Verified build result of [`build_ssa_merkle_v2_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct CoreMerkleV2Build {
    pub witness: VerifiedSsaMerkleWitness,
    pub edge_count: usize,
    pub canon_len: usize,
}

/// Single-line result alias for [`build_ssa_merkle_v2_core`].
pub type CoreMerkleV2BuildResult = Result<CoreMerkleV2Build, SsaAstRecipeError>;

/// Feed a `usize` as `u32` LE into [`CoreDomainHasher`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_u32_usize(h: &mut CoreDomainHasher, v: usize) -> CoreUnitResult {
    let b = core_usize_to_u32_le(v)?;
    h.update_bytes(&b);
    Ok(())
}

/// Feed a 32-byte digest as NUL-terminated 64-byte lowercase ASCII hex into [`CoreDomainHasher`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_b3_hex_cstr(h: &mut CoreDomainHasher, d: &[u8; 32]) {
    let hex = encode_digest32_hex_bytes(d);
    h.update_cstr(&hex);
}

/// Feed canonical `u32` list (`len || elems`) into [`CoreDomainHasher`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_u32_args(
    h: &mut CoreDomainHasher,
    call_args: &[usize],
    off: usize,
    len: usize,
) -> CoreUnitResult {
    let ca_len = call_args.len();
    if off > ca_len || len > ca_len - off {
        return Err(SsaAstRecipeError::ParseError);
    }
    hash_u32_usize(h, len)?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= len,
            ca_len == call_args@.len(),
            off + len <= ca_len,
        decreases len - i,
    ))]
    while i < len {
        hash_u32_usize(h, call_args[off + i])?;
        i = i + 1;
    }
    Ok(())
}

/// Feed a single non-call [`CoreFlatStmt`] into [`CoreDomainHasher`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_non_call_stmt(h: &mut CoreDomainHasher, st: CoreFlatStmt) -> CoreUnitResult {
    match st {
        CoreFlatStmt::Nop => h.update_byte(STMT_TAG_NOP),
        CoreFlatStmt::SetConst(d, x) => h.update_bytes(&encode_stmt_set_const(d, x)?),
        CoreFlatStmt::Copy(d, s) => h.update_bytes(&encode_stmt_copy(d, s)?),
        CoreFlatStmt::BinOp(op, d, l, r) => h.update_bytes(&encode_stmt_binop(op, d, l, r)?),
        CoreFlatStmt::Mem(t, rc, w, a, b, c) => {
            h.update_bytes(&encode_stmt_mem(t, rc, w, a, b, c)?)
        }
        CoreFlatStmt::IfNz(c) => h.update_bytes(&encode_stmt_unary(STMT_TAG_IF_NZ, c)?),
        CoreFlatStmt::ForLoop(c, it) => h.update_bytes(&encode_stmt_for_head(c, it)?),
        CoreFlatStmt::BreakIf(c) => h.update_bytes(&encode_stmt_unary(STMT_TAG_BREAK_IF, c)?),
        CoreFlatStmt::Pair => h.update_byte(STMT_TAG_PAIR),
        CoreFlatStmt::Call(_, _, _, _, _, _) => {}
    }
    Ok(())
}

/// Stream-hash canonical StoreWorld SSA v1 program (`STORE_WORLD_SSA_DOMAIN`) and mint
/// [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_ssa_v1_core(
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    ep_bytes: &[u8],
    builtins: &[CoreCalleePod],
    sw_callees: &[CoreCalleePod],
    sw_imports: &[CoreCalleePod],
    stmts: &[CoreFlatStmt],
    call_args: &[usize],
) -> SsaMerkleResult {
    let mut h = CoreDomainHasher::new_domain(&STORE_WORLD_SSA_DOMAIN_BYTES);
    hash_u32_usize(&mut h, arity)?;
    hash_u32_usize(&mut h, num_slots)?;
    hash_u32_usize(&mut h, frame_bytes)?;
    hash_u32_usize(&mut h, ret_slot)?;
    h.update_bytes(ep_bytes);
    hash_u32_usize(&mut h, builtins.len())?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= builtins@.len(),
        decreases builtins@.len() - i,
    ))]
    while i < builtins.len() {
        let x = builtins[i];
        h.update_byte(x.builtin_kind_tag);
        hash_b3_hex_cstr(&mut h, &x.primary_b3);
        hash_b3_hex_cstr(&mut h, &x.raw_b3);
        i = i + 1;
    }
    if sw_callees.len() > 0 {
        h.update_byte(0xfeu8);
        hash_u32_usize(&mut h, sw_callees.len())?;
        i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= sw_callees@.len(),
            decreases sw_callees@.len() - i,
        ))]
        while i < sw_callees.len() {
            let x = sw_callees[i];
            hash_u32_usize(&mut h, x.callee_idx)?;
            hash_b3_hex_cstr(&mut h, &x.primary_b3);
            hash_b3_hex_cstr(&mut h, &x.raw_b3);
            i = i + 1;
        }
    }
    if sw_imports.len() > 0 {
        h.update_byte(0xfdu8);
        hash_u32_usize(&mut h, sw_imports.len())?;
        i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= sw_imports@.len(),
            decreases sw_imports@.len() - i,
        ))]
        while i < sw_imports.len() {
            let x = sw_imports[i];
            hash_u32_usize(&mut h, x.callee_idx)?;
            hash_u32_usize(&mut h, x.arity)?;
            hash_b3_hex_cstr(&mut h, &x.primary_b3);
            i = i + 1;
        }
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= stmts@.len(),
        decreases stmts@.len() - i,
    ))]
    while i < stmts.len() {
        match stmts[i] {
            CoreFlatStmt::Call(is_sw, dst, ci, hb3, ao, al) => {
                h.update_bytes(&encode_stmt_call_head(is_sw, dst, ci)?);
                hash_b3_hex_cstr(&mut h, &hb3);
                hash_u32_args(&mut h, call_args, ao, al)?;
            }
            other => hash_non_call_stmt(&mut h, other)?,
        }
        i = i + 1;
    }
    let edge_count = builtins
        .len()
        .saturating_add(sw_callees.len())
        .saturating_add(sw_imports.len());
    let hw = match verify_ssa_merkle_header(arity, num_slots, ret_slot, edge_count) {
        Ok(w) => w,
        Err(e) => return Err(map_smr_err_to_core(e)),
    };
    Ok(VerifiedSsaMerkleWitness {
        arity: hw.arity(),
        num_slots: hw.num_slots(),
        ret_slot: hw.ret_slot(),
        edge_count: hw.edge_count(),
        entry_pre_digest: [0u8; 32],
        body_digest: [0u8; 32],
        root_digest: h.finalize(),
    })
}

/// Find a callee by `callee_idx` in `slice`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn find_callee_pod(slice: &[CoreCalleePod], idx: usize) -> Option<CoreCalleePod> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= slice@.len(),
        decreases slice@.len() - i,
    ))]
    while i < slice.len() {
        if slice[i].callee_idx == idx {
            return Some(slice[i]);
        }
        i = i + 1;
    }
    None
}

/// Stream-hash portable StoreWorld program (`SW_PORTABLE_PROG_DOMAIN`) and mint
/// [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_ssa_portable_core(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    ep_bytes: &[u8],
    builtins: &[CoreCalleePod],
    sw_imports: &[CoreCalleePod],
    sw_callees: &[CoreCalleePod],
    ep_buf: &[u8],
    stmts: &[CoreFlatStmt],
    call_args: &[usize],
) -> SsaMerkleResult {
    let mut h = CoreDomainHasher::new_domain(&SW_PORTABLE_PROG_DOMAIN_BYTES);
    hash_u32_usize(&mut h, arity)?;
    hash_u32_usize(&mut h, num_slots)?;
    hash_u32_usize(&mut h, ret_slot)?;
    h.update_bytes(ep_bytes);
    hash_u32_usize(&mut h, builtins.len())?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= builtins@.len(),
        decreases builtins@.len() - i,
    ))]
    while i < builtins.len() {
        let x = builtins[i];
        hash_u32_usize(&mut h, x.callee_idx)?;
        h.update_byte(x.builtin_kind_tag);
        hash_b3_hex_cstr(&mut h, &x.primary_b3);
        i = i + 1;
    }
    hash_u32_usize(&mut h, sw_imports.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= sw_imports@.len(),
        decreases sw_imports@.len() - i,
    ))]
    while i < sw_imports.len() {
        let x = sw_imports[i];
        if x.ep_off > ep_buf.len() || x.ep_len > ep_buf.len() - x.ep_off {
            return Err(SsaAstRecipeError::ParseError);
        }
        hash_u32_usize(&mut h, x.callee_idx)?;
        hash_u32_usize(&mut h, x.depth)?;
        hash_u32_usize(&mut h, x.arity)?;
        hash_b3_hex_cstr(&mut h, &x.primary_b3);
        h.update_bytes(&ep_buf[x.ep_off..x.ep_off + x.ep_len]);
        i = i + 1;
    }
    hash_u32_usize(&mut h, sw_callees.len())?;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= sw_callees@.len(),
        decreases sw_callees@.len() - i,
    ))]
    while i < sw_callees.len() {
        let x = sw_callees[i];
        if x.ep_off > ep_buf.len() || x.ep_len > ep_buf.len() - x.ep_off {
            return Err(SsaAstRecipeError::ParseError);
        }
        hash_u32_usize(&mut h, x.callee_idx)?;
        hash_u32_usize(&mut h, x.depth)?;
        hash_u32_usize(&mut h, x.arity)?;
        hash_b3_hex_cstr(&mut h, &x.primary_b3);
        h.update_bytes(&ep_buf[x.ep_off..x.ep_off + x.ep_len]);
        i = i + 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= stmts@.len(),
        decreases stmts@.len() - i,
    ))]
    while i < stmts.len() {
        match stmts[i] {
            CoreFlatStmt::Call(is_sw, dst, ci, _, ao, al) => {
                h.update_bytes(&encode_stmt_call_head(is_sw, dst, ci)?);
                let (tag_b, id_b3) = if is_sw {
                    match find_callee_pod(sw_imports, ci) {
                        Some(x) => (2u8, x.primary_b3),
                        None => match find_callee_pod(sw_callees, ci) {
                            Some(x) => (1u8, x.primary_b3),
                            None => return Err(SsaAstRecipeError::ParseError),
                        },
                    }
                } else {
                    match find_callee_pod(builtins, ci) {
                        Some(x) => (x.builtin_kind_tag, x.primary_b3),
                        None => return Err(SsaAstRecipeError::ParseError),
                    }
                };
                h.update_byte(tag_b);
                hash_b3_hex_cstr(&mut h, &id_b3);
                hash_u32_args(&mut h, call_args, ao, al)?;
            }
            other => hash_non_call_stmt(&mut h, other)?,
        }
        i = i + 1;
    }
    let edge_count = builtins
        .len()
        .saturating_add(sw_callees.len())
        .saturating_add(sw_imports.len());
    let hw = match verify_ssa_merkle_header(arity, num_slots, ret_slot, edge_count) {
        Ok(w) => w,
        Err(e) => return Err(map_smr_err_to_core(e)),
    };
    Ok(VerifiedSsaMerkleWitness {
        arity: hw.arity(),
        num_slots: hw.num_slots(),
        ret_slot: hw.ret_slot(),
        edge_count: hw.edge_count(),
        entry_pre_digest: [0u8; 32],
        body_digest: [0u8; 32],
        root_digest: h.finalize(),
    })
}

/// Insert a [`CoreMerkleEdgeDesc`] into `edges[0..*count]` in ascending `callee_idx` order,
/// rejecting duplicate `callee_idx` fail-closed.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        *old(count) <= old(edges)@.len(),
    ensures
        final(edges)@.len() == old(edges)@.len(),
        *final(count) <= final(edges)@.len(),
))]
fn insert_sorted_edge(
    edges: &mut [CoreMerkleEdgeDesc],
    count: &mut usize,
    item: CoreMerkleEdgeDesc,
) -> CoreUnitResult {
    let n = *count;
    if n >= edges.len() {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= pos <= n,
            n < edges@.len(),
            edges@.len() == old(edges)@.len(),
            *count == n,
        decreases n - pos,
    ))]
    while pos < n {
        if edges[pos].callee_idx == item.callee_idx {
            return Err(SsaAstRecipeError::DuplicateCalleeIdx);
        }
        if edges[pos].callee_idx > item.callee_idx {
            break;
        }
        pos = pos + 1;
    }
    let mut k = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= k <= n,
            n < edges@.len(),
            edges@.len() == old(edges)@.len(),
        decreases k - pos,
    ))]
    while k > pos {
        edges[k] = edges[k - 1];
        k = k - 1;
    }
    edges[pos] = item;
    *count = n + 1;
    Ok(())
}

/// Look up an edge by `callee_idx` in `edges[0..count]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires count <= edges@.len(),
))]
fn find_edge_desc(
    edges: &[CoreMerkleEdgeDesc],
    count: usize,
    idx: usize,
) -> Option<CoreMerkleEdgeDesc> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= count,
            count <= edges@.len(),
        decreases count - i,
    ))]
    while i < count {
        if edges[i].callee_idx == idx {
            return Some(edges[i]);
        }
        i = i + 1;
    }
    None
}

/// Build sorted Merkle v2 edges, V2 body bytes, canonical bytes (`header || body`), verify all
/// Merkle v2 digests, and mint [`VerifiedSsaMerkleWitness`] in one Verus-verified call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_ssa_merkle_v2_core(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    ep_bytes: &[u8],
    builtins: &[CoreCalleePod],
    sw_imports: &[CoreCalleePod],
    sw_callees: &[CoreCalleePod],
    ep_buf: &[u8],
    stmts: &[CoreFlatStmt],
    call_args: &[usize],
    edges_out: &mut [CoreMerkleEdgeDesc],
    body_out: &mut [u8],
    canon_out: &mut [u8],
) -> CoreMerkleV2BuildResult {
    let ep_b3 = blake3_domain_hash_nostd(&SW_MERKLE_ENTRY_PRE_DOMAIN_BYTES, ep_bytes);
    let mut edge_count: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= builtins@.len(),
            edge_count <= edges_out@.len(),
        decreases builtins@.len() - i,
    ))]
    while i < builtins.len() {
        let x = builtins[i];
        insert_sorted_edge(
            edges_out,
            &mut edge_count,
            CoreMerkleEdgeDesc::bi(x.callee_idx, x.builtin_kind_tag, x.primary_b3),
        )?;
        i = i + 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= sw_imports@.len(),
            edge_count <= edges_out@.len(),
        decreases sw_imports@.len() - i,
    ))]
    while i < sw_imports.len() {
        let x = sw_imports[i];
        if x.ep_off > ep_buf.len() || x.ep_len > ep_buf.len() - x.ep_off {
            return Err(SsaAstRecipeError::ParseError);
        }
        let cep = blake3_domain_hash_nostd(
            &SW_MERKLE_ENTRY_PRE_DOMAIN_BYTES,
            &ep_buf[x.ep_off..x.ep_off + x.ep_len],
        );
        insert_sorted_edge(
            edges_out,
            &mut edge_count,
            CoreMerkleEdgeDesc::sw(
                NSSA_TAG_EDGE_SW_IMPORT,
                x.callee_idx,
                x.depth,
                x.arity,
                x.primary_b3,
                cep,
            ),
        )?;
        i = i + 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= sw_callees@.len(),
            edge_count <= edges_out@.len(),
        decreases sw_callees@.len() - i,
    ))]
    while i < sw_callees.len() {
        let x = sw_callees[i];
        if x.ep_off > ep_buf.len() || x.ep_len > ep_buf.len() - x.ep_off {
            return Err(SsaAstRecipeError::ParseError);
        }
        let cep = blake3_domain_hash_nostd(
            &SW_MERKLE_ENTRY_PRE_DOMAIN_BYTES,
            &ep_buf[x.ep_off..x.ep_off + x.ep_len],
        );
        insert_sorted_edge(
            edges_out,
            &mut edge_count,
            CoreMerkleEdgeDesc::sw(
                NSSA_TAG_EDGE_SW_CALLEE,
                x.callee_idx,
                x.depth,
                x.arity,
                x.primary_b3,
                cep,
            ),
        )?;
        i = i + 1;
    }
    let mut bpos: usize = 0;
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= stmts@.len(),
            edge_count <= edges_out@.len(),
            bpos <= body_out@.len(),
        decreases stmts@.len() - i,
    ))]
    while i < stmts.len() {
        match stmts[i] {
            CoreFlatStmt::Nop => append_byte_core(body_out, &mut bpos, STMT_TAG_NOP)?,
            CoreFlatStmt::SetConst(d, x) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_set_const(d, x)?)?;
            }
            CoreFlatStmt::Copy(d, s) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_copy(d, s)?)?;
            }
            CoreFlatStmt::BinOp(op, d, l, r) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_binop(op, d, l, r)?)?;
            }
            CoreFlatStmt::Mem(t, rc, w, a, b, c) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_mem(t, rc, w, a, b, c)?)?;
            }
            CoreFlatStmt::Call(is_sw, dst, ci, hb3, ao, al) => {
                let ca_len = call_args.len();
                if ao > ca_len || al > ca_len - ao {
                    return Err(SsaAstRecipeError::ParseError);
                }
                append_bytes_core(body_out, &mut bpos, &encode_stmt_call_head(is_sw, dst, ci)?)?;
                let edge = match find_edge_desc(edges_out, edge_count, ci) {
                    Some(e) => e,
                    None => return Err(SsaAstRecipeError::UnknownCalleeEdge),
                };
                let (t_byte, id_b3) = if !is_sw && edge.is_builtin {
                    (edge.builtin_kind_tag, edge.primary_b3)
                } else if is_sw && !edge.is_builtin {
                    (edge.tag, edge.primary_b3)
                } else {
                    return Err(SsaAstRecipeError::UnknownCalleeEdge);
                };
                let hash_eq = digest32_eq_core(&hb3, &id_b3);
                if let Err(e) = validate_merkle_v2_call_edge_binding(is_sw, edge.tag, hash_eq) {
                    return Err(map_smr_err_to_core(e));
                }
                append_byte_core(body_out, &mut bpos, t_byte)?;
                append_bytes_core(body_out, &mut bpos, &id_b3)?;
                append_u32_core(body_out, &mut bpos, al)?;
                let mut ai: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        0 <= ai <= al,
                        ca_len == call_args@.len(),
                        ao + al <= ca_len,
                        bpos <= body_out@.len(),
                    decreases al - ai,
                ))]
                while ai < al {
                    append_u32_core(body_out, &mut bpos, call_args[ao + ai])?;
                    ai = ai + 1;
                }
            }
            CoreFlatStmt::IfNz(c) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_unary(STMT_TAG_IF_NZ, c)?)?;
            }
            CoreFlatStmt::ForLoop(c, it) => {
                append_bytes_core(body_out, &mut bpos, &encode_stmt_for_head(c, it)?)?;
            }
            CoreFlatStmt::BreakIf(c) => {
                append_bytes_core(
                    body_out,
                    &mut bpos,
                    &encode_stmt_unary(STMT_TAG_BREAK_IF, c)?,
                )?;
            }
            CoreFlatStmt::Pair => append_byte_core(body_out, &mut bpos, STMT_TAG_PAIR)?,
        }
        i = i + 1;
    }
    let body_slice = &body_out[0..bpos];
    let body_b3 = blake3_domain_hash_nostd(&SW_MERKLE_BODY_DOMAIN_BYTES, body_slice);
    let hdr_len = encode_merkle_v2_header_and_edges_into(
        arity,
        num_slots,
        ret_slot,
        &ep_b3,
        &edges_out[0..edge_count],
        &body_b3,
        canon_out,
    )?;
    let mut cpos = hdr_len;
    append_bytes_core(canon_out, &mut cpos, body_slice)?;
    let witness = finalize_ssa_merkle_v2_node_core(
        arity,
        num_slots,
        ret_slot,
        edge_count,
        &ep_b3,
        &canon_out[0..hdr_len],
        body_slice,
        &canon_out[0..cpos],
    )?;
    Ok(CoreMerkleV2Build {
        witness,
        edge_count,
        canon_len: cpos,
    })
}

/// POD Merkle v2 edge descriptor for [`encode_merkle_v2_header_and_edges_into`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreMerkleEdgeDesc {
    pub is_builtin: bool,
    pub tag: u8,
    pub callee_idx: usize,
    pub depth: usize,
    pub arity: usize,
    pub builtin_kind_tag: u8,
    pub primary_b3: [u8; 32],
    pub entry_pre_b3: [u8; 32],
}

/// Encode verified Merkle v2 fixed header, all edges, and body digest into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(n) => n <= final(out)@.len(),
            Err(_) => true,
        }
))]
pub fn encode_merkle_v2_header_and_edges_into(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    ep_b3: &[u8; 32],
    edges: &[CoreMerkleEdgeDesc],
    body_b3: &[u8; 32],
    out: &mut [u8],
) -> CoreUsizeResult {
    let hw = match verify_ssa_merkle_header(arity, num_slots, ret_slot, edges.len()) {
        Ok(w) => w,
        Err(_) => return Err(SsaAstRecipeError::MerkleHeaderMismatch),
    };
    let mut pos: usize = 0;
    let hdr = encode_verified_merkle_v2_header(&hw, ep_b3);
    append_bytes_core(out, &mut pos, &hdr)?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= edges@.len(),
            out@.len() == old(out)@.len(),
            pos <= out@.len(),
        decreases edges@.len() - i,
    ))]
    while i < edges.len() {
        let e = edges[i];
        let ci = match checked_usize_to_u32(e.callee_idx) {
            Ok(v) => v,
            Err(_) => return Err(SsaAstRecipeError::U32Overflow),
        };
        if e.is_builtin {
            let rec = encode_merkle_edge_builtin(ci, e.builtin_kind_tag, &e.primary_b3);
            append_bytes_core(out, &mut pos, &rec)?;
        } else {
            let dp = match checked_usize_to_u32(e.depth) {
                Ok(v) => v,
                Err(_) => return Err(SsaAstRecipeError::U32Overflow),
            };
            let ar = match checked_usize_to_u32(e.arity) {
                Ok(v) => v,
                Err(_) => return Err(SsaAstRecipeError::U32Overflow),
            };
            let rec = match encode_merkle_edge_sw(e.tag, ci, dp, ar, &e.primary_b3, &e.entry_pre_b3)
            {
                Ok(r) => r,
                Err(_) => return Err(SsaAstRecipeError::ParseError),
            };
            append_bytes_core(out, &mut pos, &rec)?;
        }
        i = i + 1;
    }
    append_bytes_core(out, &mut pos, body_b3)?;
    Ok(pos)
}

// ============================================================================
// Section 12: Compact POD Constructors, Streaming Merkle Hashers & WASM Exec
// ============================================================================

/// Single-line result alias for [`decode_and_exec_wasm_t2_core`].
pub type CoreWasmExecResult = Result<WasmExecOutcome, SsaAstRecipeError>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreMerkleEdgeDesc {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bi(callee_idx: usize, kind_tag: u8, primary_b3: [u8; 32]) -> Self {
        Self {
            is_builtin: true,
            tag: crate::nssa_merkle_core::NSSA_TAG_EDGE_BUILTIN,
            callee_idx,
            depth: 0,
            arity: 0,
            builtin_kind_tag: kind_tag,
            primary_b3,
            entry_pre_b3: [0u8; 32],
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn sw(
        tag: u8,
        callee_idx: usize,
        depth: usize,
        arity: usize,
        primary_b3: [u8; 32],
        entry_pre_b3: [u8; 32],
    ) -> Self {
        Self {
            is_builtin: false,
            tag,
            callee_idx,
            depth,
            arity,
            builtin_kind_tag: 0,
            primary_b3,
            entry_pre_b3,
        }
    }
}

/// Default zeroed [`WasmCtrlTarget`] for scratch buffer initialization.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wasm_t2_default_ctrl_target() -> WasmCtrlTarget {
    WasmCtrlTarget {
        has_else: false,
        else_pc: 0,
        end_pc: 0,
    }
}

/// Default zeroed [`WasmCtrlFrame`] for scratch buffer initialization.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wasm_t2_default_ctrl_frame() -> WasmCtrlFrame {
    WasmCtrlFrame {
        kind: WasmCtrlKind::Block,
        start_pc: 0,
        end_pc: 0,
        stack_height: 0,
        has_result: false,
        result_is_i64: false,
    }
}

/// Complete Verus-verified `T2_PORTABLE_BYTECODE` execution driver: verifies admission live flag,
/// interpreter mode, exact module BLAKE3, linear memory geometry, export lookup, locals init,
/// body op decoding, guarded `i32.wrap_i64` enforcement, and bounded fuel execution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_and_exec_wasm_t2_core(
    live_replayed: bool,
    mode: WasmT2ExecutionMode,
    pol: WasmImportAllowlistPolicy,
    export_name: &[u8],
    expected_wasm_raw: &[u8; 32],
    wb: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    pages: u32,
    fuel: u64,
    locs: &mut [WasmCoreVal],
    ops: &mut [WasmCoreOp],
    targets: &mut [WasmCtrlTarget],
    val_stack: &mut [WasmCoreVal],
    ctrl_stack: &mut [WasmCtrlFrame],
) -> CoreWasmExecResult {
    if ops.len() != targets.len() {
        return Err(SsaAstRecipeError::CapacityExceeded);
    }
    verify_wasm_t2_exec_preconditions_core(
        live_replayed,
        mode.tag(),
        wb,
        expected_wasm_raw,
        pages,
        mem.len(),
    )?;
    let meta = match find_exported_func_core(wb, pol, export_name) {
        Ok(m) => m,
        Err(e) => return Err(map_wasm_interp_err_core(e)),
    };
    if meta.code_body_start > meta.code_body_end || meta.code_body_end > wb.len() {
        return Err(SsaAstRecipeError::WasmInvalidModule);
    }
    let body = &wb[meta.code_body_start..meta.code_body_end];
    let (nloc, off) = match init_func_locals_from_body(&meta, body, args, locs) {
        Ok(v) => v,
        Err(_) => return Err(SsaAstRecipeError::WasmExecutionFailed),
    };
    if off > body.len() || nloc > locs.len() {
        return Err(SsaAstRecipeError::WasmExecutionFailed);
    }
    let n = match decode_wasm_body_ops(&body[off..body.len()], ops, targets) {
        Ok(k) => k,
        Err(e) => return Err(map_wasm_interp_err_core(e)),
    };
    if let Err(e) = check_guarded_i32_wrap_i64_ops(ops, n) {
        return Err(map_wasm_interp_err_core(e));
    }
    let expect_i64 = match meta.result_type {
        WasmCoreValType::I64 => true,
        WasmCoreValType::I32 => false,
    };
    match exec_wasm_ops_bounded(
        ops, targets, n, locs, nloc, val_stack, ctrl_stack, mem, pages, fuel, expect_i64,
    ) {
        Ok(out) => Ok(out),
        Err(_) => Err(SsaAstRecipeError::WasmExecutionFailed),
    }
}

/// Build verified statement digests, normalized residuals, and summary directly from
/// [`ConsumerWasmT2Spec`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_wasm_t2_stmt_from_spec(
    spec: &ConsumerWasmT2Spec<'_>,
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> CoreWasmStmtBuildResult {
    build_wasm_t2_statement_core(
        &spec.spec_id,
        &spec.contract_id,
        &spec.abi_id,
        &spec.ssa_blake3,
        spec.export_name.as_bytes(),
        spec.wasm_bytes,
        spec.import_policy,
        spec.execution_mode,
        spec.declared_residuals,
        ops_buf,
        ctrl_buf,
    )
}

/// Format the consumer-owned Lean WASM T2 theorem signature into `out`, returning written byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_wasm_t2_sig_into_core(
    export: &[u8],
    mode: WasmT2ExecutionMode,
    pol: WasmImportAllowlistPolicy,
    out: &mut [u8],
) -> CoreUsizeResult {
    let mut pos: usize = 0;
    let pfx: &[u8] = "theorem wasm_t2_".as_bytes();
    let bflag: &[u8] = if mode.host_wasm_jit_outside_lean_tcb() {
        "true".as_bytes()
    } else {
        "false".as_bytes()
    };
    let ptag = wasm_t2_import_policy_tag(pol).as_bytes();
    let mid_c: &[u8] = " artifactBytes \"".as_bytes();
    let sfx: &[u8] = "\" coreExpr = true".as_bytes();
    let parts: [&[u8]; 9] = [
        pfx,
        export,
        WASM_T2_THM_MID_A.as_bytes(),
        bflag,
        WASM_T2_THM_MID_B.as_bytes(),
        ptag,
        mid_c,
        export,
        sfx,
    ];
    let mut pi: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= pi <= 9,
            pos <= out@.len(),
        decreases 9 - pi,
    ))]
    while pi < 9 {
        let s = parts[pi];
        if s.len() > out.len() - pos {
            return Err(SsaAstRecipeError::CapacityExceeded);
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= s@.len(),
                pos + s@.len() <= out@.len(),
                out@.len() <= usize::MAX,
            decreases s@.len() - j,
        ))]
        while j < s.len() {
            out[pos + j] = s[j];
            j = j + 1;
        }
        pos = pos + s.len();
        pi = pi + 1;
    }
    Ok(pos)
}

/// Upper bound on formatted WASM T2 theorem signature length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn wasm_t2_sig_cap(export_len: usize) -> usize {
    core_sat_add_usize(core_sat_mul_usize(export_len, 2), 512)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreCanonicalResidualSet {
    /// Materialize the canonical residual tags as a fixed-size [`ResidualAssumption`] array.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn to_residuals(&self) -> [ResidualAssumption; 5] {
        [
            ResidualAssumption::from_tag_checked(self.tags[0]),
            ResidualAssumption::from_tag_checked(self.tags[1]),
            ResidualAssumption::from_tag_checked(self.tags[2]),
            ResidualAssumption::from_tag_checked(self.tags[3]),
            ResidualAssumption::from_tag_checked(self.tags[4]),
        ]
    }
}

/// Canonical Merkle schema/domain constants re-exported for `noble-ssa-ast::merkle`.
pub mod merkle_exports {
    pub use crate::nssa_merkle_core::checked_usize_to_u32;
    pub use crate::tcb_parsers::ssa_merkle_roles_core::{
        EXPORT_ALIAS_SIDE_TABLE_SCHEMA, MERKLE_SCHEMA, STORE_WORLD_SSA_DOMAIN,
        SW_MERKLE_BODY_DOMAIN, SW_MERKLE_ENTRY_PRE_DOMAIN, SW_MERKLE_NODE_KIND,
        SW_MERKLE_V2_DOMAIN, SW_PORTABLE_PROG_DOMAIN,
    };
}

/// Check that every axiom string in `axioms` is in the permitted Lean axiom allowlist.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_wasm_t2_axioms_slice_core(axioms: &[&str]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= axioms@.len(),
        decreases axioms@.len() - i,
    ))]
    while i < axioms.len() {
        if !is_permitted_wasm_t2_axiom_bytes(axioms[i].as_bytes()) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Audit [`UntrustedWasmT2ReceiptInput`] directly against statement digests & recheck digests,
/// minting [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_receipt_from_input(
    u: &UntrustedWasmT2ReceiptInput<'_>,
    stmt_digests: &[[u8; 32]; 7],
    stmt_export: &[u8],
    mode: WasmT2ExecutionMode,
    stmt_residuals: &[ResidualAssumption],
    recheck_raw: &[u8; 32],
    recheck_artifact: &[u8; 32],
) -> RecipePlanResult {
    let claimed = [
        u.spec_id,
        u.contract_id,
        u.abi_id,
        u.ssa_blake3,
        u.wasm_raw_blake3,
        u.artifact_blake3,
        u.statement_blake3,
    ];
    let axioms_ok = check_wasm_t2_axioms_slice_core(u.axioms);
    verify_wasm_t2_untrusted_direct_core(
        u.schema.as_bytes(),
        u.verification_tier.as_bytes(),
        u.semantics_module.as_bytes(),
        u.soundness_theorem.as_bytes(),
        &claimed,
        stmt_digests,
        recheck_raw,
        recheck_artifact,
        u.export_name.as_bytes(),
        stmt_export,
        mode,
        u.residual_assumptions,
        stmt_residuals,
        axioms_ok,
        u.nanoda_passed,
        u.nanoda_stack_size_bytes,
        u.con_ron_passed,
        u.leanchecker_paranoid_passed,
        u.live_replayed,
        u.receipt_blake3,
    )
}

/// Pure Verus saturating multiplication for `usize` scratch-buffer capacity bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_sat_mul_usize(a: usize, b: usize) -> usize {
    if b == 0 {
        0
    } else {
        let q = usize::MAX / b;
        if a > q {
            usize::MAX
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((a as int) * (b as int) <= usize::MAX as int) by (nonlinear_arith)
                    requires
                        b > 0,
                        q == usize::MAX / b,
                        a <= q;
            }
            a * b
        }
    }
}

/// Pure Verus saturating addition for `usize` scratch-buffer capacity bounds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_sat_add_usize(a: usize, b: usize) -> usize {
    if a > usize::MAX - b {
        usize::MAX
    } else {
        a + b
    }
}

/// Compute exact scratch buffer lengths `(lines, vars, events)` for [`parse_nssa_program_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nssa_parse_buf_lens(raw: &[u8]) -> (usize, usize, usize) {
    let nl = count_nssa_nonempty_lines(raw);
    (
        nl,
        core_sat_add_usize(nl, 4),
        core_sat_add_usize(core_sat_mul_usize(nl, 6), 64),
    )
}

/// Compute exact upper bound on canonical `StoreWorldEntryPre` byte length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn entry_pre_encoded_cap(rc: usize, wc: usize, rs: usize, wt: usize, ab: usize) -> usize {
    let t0 = core_sat_add_usize(32, core_sat_mul_usize(core_sat_add_usize(rc, wc), 12));
    let t1 = core_sat_add_usize(t0, core_sat_mul_usize(rs, 16));
    let t2 = core_sat_add_usize(t1, core_sat_mul_usize(wt, 24));
    core_sat_add_usize(t2, core_sat_mul_usize(ab, 20))
}

/// Borrowed POD view of a flattened StoreWorld program for zero-boilerplate Merkle hashing.
/// `callees` stores `[builtins | sw_imports | sw_callees]` with split indices `splits = [bi_end, swi_end]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct CoreProgView<'a> {
    pub hdr: [usize; 4],
    pub ep: &'a [u8],
    pub callees: &'a [CoreCalleePod],
    pub splits: [usize; 2],
    pub cep: &'a [u8],
    pub stmts: &'a [CoreFlatStmt],
    pub args: &'a [usize],
}

/// Compute exact scratch capacities `(edges, body_buf, canon_buf)` for [`build_ssa_merkle_v2_view_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn merkle_v2_scratch_caps(v: &CoreProgView<'_>) -> (usize, usize, usize) {
    let te = v.callees.len();
    let bcap = core_sat_add_usize(
        core_sat_add_usize(
            core_sat_mul_usize(v.stmts.len(), 64),
            core_sat_mul_usize(v.args.len(), 4),
        ),
        64,
    );
    let ccap = core_sat_add_usize(core_sat_add_usize(bcap, 128), core_sat_mul_usize(te, 128));
    (te, bcap, ccap)
}

/// Compute header scratch buffer capacity for [`verify_ssa_merkle_v2_from_edges_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn merkle_v2_verify_hdr_cap(edge_count: usize) -> usize {
    core_sat_add_usize(128, core_sat_mul_usize(edge_count, 128))
}

/// Stream-hash SSA v1 from [`CoreProgView`] (`hdr = [arity, num_slots, frame_bytes, ret_slot]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_ssa_v1_view_core(v: &CoreProgView<'_>) -> SsaMerkleResult {
    let (s0, s1, n) = (v.splits[0], v.splits[1], v.callees.len());
    if s0 > s1 || s1 > n {
        return Err(SsaAstRecipeError::ParseError);
    }
    hash_ssa_v1_core(
        v.hdr[0],
        v.hdr[1],
        v.hdr[2],
        v.hdr[3],
        v.ep,
        &v.callees[0..s0],
        &v.callees[s1..n],
        &v.callees[s0..s1],
        v.stmts,
        v.args,
    )
}

/// Stream-hash portable StoreWorld program from [`CoreProgView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_ssa_portable_view_core(v: &CoreProgView<'_>) -> SsaMerkleResult {
    let (s0, s1, n) = (v.splits[0], v.splits[1], v.callees.len());
    if s0 > s1 || s1 > n {
        return Err(SsaAstRecipeError::ParseError);
    }
    hash_ssa_portable_core(
        v.hdr[0],
        v.hdr[1],
        v.hdr[3],
        v.ep,
        &v.callees[0..s0],
        &v.callees[s0..s1],
        &v.callees[s1..n],
        v.cep,
        v.stmts,
        v.args,
    )
}

/// Build and verify complete Merkle v2 node from [`CoreProgView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_ssa_merkle_v2_view_core(
    v: &CoreProgView<'_>,
    eo: &mut [CoreMerkleEdgeDesc],
    bo: &mut [u8],
    co: &mut [u8],
) -> CoreMerkleV2BuildResult {
    let (s0, s1, n) = (v.splits[0], v.splits[1], v.callees.len());
    if s0 > s1 || s1 > n {
        return Err(SsaAstRecipeError::ParseError);
    }
    build_ssa_merkle_v2_core(
        v.hdr[0],
        v.hdr[1],
        v.hdr[3],
        v.ep,
        &v.callees[0..s0],
        &v.callees[s0..s1],
        &v.callees[s1..n],
        v.cep,
        v.stmts,
        v.args,
        eo,
        bo,
        co,
    )
}

/// Verify a `StoreWorldMerkleNode` directly from its edge descriptors + scratch header buffer,
/// minting [`VerifiedSsaMerkleWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_ssa_merkle_v2_from_edges_core(
    schema: &[u8],
    node_kind: &[u8],
    hdr: [usize; 3],
    ep: &[u8; 32],
    eb: &[u8; 32],
    mb: &[u8; 32],
    raw: &[u8],
    edges: &[CoreMerkleEdgeDesc],
    eh_buf: &mut [u8],
) -> SsaMerkleResult {
    let en = encode_merkle_v2_header_and_edges_into(hdr[0], hdr[1], hdr[2], ep, edges, eb, eh_buf)?;
    verify_ssa_merkle_v2_witness_core(
        schema,
        node_kind,
        hdr[0],
        hdr[1],
        hdr[2],
        edges.len(),
        ep,
        raw,
        &eh_buf[0..en],
        eb,
        mb,
    )
}

/// Borrowed POD view of a `ConsumerWasmT2Statement` or `AdmittedWasmT2Receipt` for concise calls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub struct CoreWasmT2StmtView<'a> {
    pub digs: &'a [[u8; 32]; 7],
    pub export: &'a [u8],
    pub pol: WasmImportAllowlistPolicy,
    pub mode: WasmT2ExecutionMode,
    pub residuals: &'a [ResidualAssumption],
}

/// Static Lean theorem statement template fragments for `build_consumer_wasm_t2_statement`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_THM_MID_A: &'static str = concat!(
    "_certified : NobleCoreWasmModuleSem.canonicalWasmT2Boundary.tier = .T2_WASM_BYTECODE ",
    "/\\ NobleCoreWasmModuleSem.canonicalWasmT2Boundary.hostWasmJitOutsideLeanTcb = ",
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_T2_THM_MID_B: &'static str =
    " /\\ NobleCoreWasmModuleSem.validateWasmModule NobleCoreWasmModuleSem.";

/// Audit untrusted receipt + re-validate binary using [`CoreWasmT2StmtView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_receipt_view_core(
    sv: &CoreWasmT2StmtView<'_>,
    wb: &[u8],
    u: &UntrustedWasmT2ReceiptInput<'_>,
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> RecipePlanResult {
    verify_wasm_t2_receipt_and_module_core(
        wb,
        sv.pol,
        u,
        sv.digs,
        sv.export,
        sv.mode,
        sv.residuals,
        ops_buf,
        ctrl_buf,
    )
}

/// Verify live replay token + re-validate binary using [`CoreWasmT2StmtView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_token_view_core(
    sv: &CoreWasmT2StmtView<'_>,
    wb: &[u8],
    tok_digs: &[[u8; 32]; 3],
    tok_pk_hex: &[u8],
    dev_ci_pk: &[u8; 32],
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> RecipePlanResult {
    verify_wasm_t2_token_and_module_core(
        wb,
        sv.pol,
        sv.digs,
        sv.export,
        sv.mode,
        sv.residuals,
        tok_digs,
        tok_pk_hex,
        dev_ci_pk,
        ops_buf,
        ctrl_buf,
    )
}

/// Decode and execute an admitted WASM T2 binary using [`CoreWasmT2StmtView`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_and_exec_wasm_t2_view_core(
    sv: &CoreWasmT2StmtView<'_>,
    live_replayed: bool,
    wb: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    pages: u32,
    fuel: u64,
    locs: &mut [WasmCoreVal],
    ops: &mut [WasmCoreOp],
    targets: &mut [WasmCtrlTarget],
    val_stack: &mut [WasmCoreVal],
    ctrl_stack: &mut [WasmCtrlFrame],
) -> CoreWasmExecResult {
    decode_and_exec_wasm_t2_core(
        live_replayed,
        sv.mode,
        sv.pol,
        sv.export,
        &sv.digs[4],
        wb,
        args,
        mem,
        pages,
        fuel,
        locs,
        ops,
        targets,
        val_stack,
        ctrl_stack,
    )
}

/// Re-validate WASM binary, compute raw + artifact digests, and audit untrusted receipt input in
/// one Verus-verified call, minting [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_receipt_and_module_core(
    wb: &[u8],
    pol: WasmImportAllowlistPolicy,
    u: &UntrustedWasmT2ReceiptInput<'_>,
    stmt_digests: &[[u8; 32]; 7],
    stmt_export: &[u8],
    mode: WasmT2ExecutionMode,
    stmt_residuals: &[ResidualAssumption],
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> RecipePlanResult {
    let _sum = validate_wasm_t2_module_and_guards_core(wb, pol, stmt_export, ops_buf, ctrl_buf)?;
    let rr = blake3_hash_256(wb);
    let ra3 = compute_wasm_t2_artifact_digest_core(&stmt_digests[3], wb);
    verify_wasm_t2_receipt_from_input(
        u,
        stmt_digests,
        stmt_export,
        mode,
        stmt_residuals,
        &rr,
        &ra3,
    )
}

/// Re-validate WASM binary, compute raw + artifact digests, and verify live replay token
/// admission in one Verus-verified call, minting [`VerifiedRecipePlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_wasm_t2_token_and_module_core(
    wb: &[u8],
    pol: WasmImportAllowlistPolicy,
    stmt_digests: &[[u8; 32]; 7],
    stmt_export: &[u8],
    mode: WasmT2ExecutionMode,
    stmt_residuals: &[ResidualAssumption],
    tok_digs: &[[u8; 32]; 3],
    tok_pk_hex: &[u8],
    dev_ci_pk: &[u8; 32],
    ops_buf: &mut [WasmCoreOp],
    ctrl_buf: &mut [WasmCtrlTarget],
) -> RecipePlanResult {
    let _sum = validate_wasm_t2_module_and_guards_core(wb, pol, stmt_export, ops_buf, ctrl_buf)?;
    let rr = blake3_hash_256(wb);
    let ra3 = compute_wasm_t2_artifact_digest_core(&stmt_digests[3], wb);
    verify_wasm_t2_live_token_direct_core(
        wb,
        stmt_digests,
        stmt_export,
        mode,
        stmt_residuals,
        &rr,
        &ra3,
        &tok_digs[0],
        &tok_digs[1],
        &tok_digs[2],
        tok_pk_hex,
        dev_ci_pk,
    )
}
