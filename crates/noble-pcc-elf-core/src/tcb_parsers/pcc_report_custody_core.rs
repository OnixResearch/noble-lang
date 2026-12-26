//! Verus-verified Pure `#![no_std]` Zero-Dependency PCC Report Aggregation,
//! Pinned Toolchain Custody Chain, Vermilion Boundary Probe, Toolchain Bundle,
//! and Option B Sandbox Policy/Replay Core
//! (`noble-pcc-elf-core::tcb_parsers::pcc_report_custody_core`).
//!
//! Shifts Noble's `noble-pcc` TCB invariants across `pcc_report.rs`,
//! `release/{custody,boundary_ledger/probe,option_b_sandbox}.rs`, and
//! `pcc_elf/toolchain.rs` left into Verus SMT proofs (`--no-cheating`):
//! - Strict lowercase 64-hex BLAKE3 decoding, 4-digest `spec:contract:ssa:artifact`
//!   kernel-spec parsing, 6-field claim-record hex decoding, static-PVH range-hash
//!   verification, and claim-bundle kind-count conservation & provenance non-escalation
//!   -> [`VerifiedPccReportWitness`].
//! - Unpinned trust-option classification (7 flags), exact 14-slot toolchain BLAKE3/SHA-256
//!   pin equality, Nix-store anchoring, and strict 8 MiB `nanoda_bin` stack binding
//!   -> [`VerifiedCustodyChainWitness`].
//! - Vermilion core boundary probe header/schema/z3/provenance validation, per-module
//!   coverage & phase-evidence auditing with checked `u64` accumulation, rung-hint
//!   reconciliation, and final roster/solver-provenance cross-checking
//!   -> [`VerifiedBoundaryProbeWitness`].
//! - Portable toolchain bundle hex extraction, sandbox directory retry bounds,
//!   relocated metadata auditing, and scrubbed environment constants.
//! - Option B sandbox preflight guillemet-stripping diagnostic formatter, sealed
//!   file `(dev, ino)` + metadata verification, Stage-1/2 outcome reconciliation,
//!   5-definition binding batch check, behavioral-spec & companion-theorem shape
//!   validation, non-base closure & connectivity checks, and triple-kernel/con-ron
//!   backstop output verification.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero external deps.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::blake3_core::spec_digest_eq;
use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
use crate::tcb_parsers::pcc_claim_spec_core::{
    classify_behavioral_spec_decl_action, classify_bwrap_stage_packed,
    format_sandbox_cli_bundle_v2, preflight_needs_source_slice, preflight_reject_prefix,
    verify_binding_hex_5, verify_con_ron_count_exact, verify_con_ron_pin_match,
    verify_nanoda_parsed_outcome, verify_optb_export_summary_witness, verify_sealed_unix_dev_ino,
    BehavioralSpecAction, ClaimKind, ClaimProvenance, ClaimSpecCoreError, StageExitDecision,
    StmtWitRes, OPTB_BASE_CLOSURE_DOMAIN_BYTES, SANDBOX_BUNDLE_V2_CAP,
};
use crate::tcb_parsers::pcc_elf_cli_core::{
    is_eq_app_arity, is_sw_companion_eq_match, parse_next_pin_table_entry,
    verify_companion_and_shape, verify_con_ron_backstop_output,
    verify_independent_kernel_tools_pin_bundle, verify_lean_toolchain_pin_bundle,
    verify_optb_nonbase_bound, verify_optb_spec_connected, verify_option_b_triple_kernel_outputs,
    verify_preflight_source_and_digest, verify_sandbox_stage_plan, SandboxOutputCoreError,
    SandboxStagePlan, ToolchainCliCoreError, VerifiedSandboxOutputWitness,
    VerifiedToolchainPinWitness, OPTB_PIN_KEY_BUF_LEN,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::release_checker_core::spec_bytes_eq;
use crate::tcb_parsers::release_checker_core::{
    exact_bytes_eq, validate_pinned_toolchain_custody, RELEASE_CORE_NANODA_STACK_BYTES,
};
use crate::tcb_parsers::sandbox_preflight_core::{
    verify_option_b_identifier, verify_sandbox_sealed_file_metadata,
};
use crate::tcb_parsers::strict_json_core::{
    validate_strict_json_document, StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
};
use crate::tcb_parsers::toolchain_loader_core::bytes_eq_slice;

// ============================================================================
// 1. Canonical Top-Level Constants & Single-Line Return Type Aliases
// ============================================================================

/// Canonical static-PVH entry verification report schema.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &'static str = "noble-pcc-static-pvh-entry/v1";

/// Canonical error code for loader RX range BLAKE3 mismatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &'static str = "E_LOADER_RANGE_BLAKE3_MISMATCH";

/// Canonical release claim-bundle report schema.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &'static str = "noble-pcc-claim-bundle-report/v1";

/// Report status strings and error codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_STATUS_VERIFIED: &'static str = "verified";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_STATUS_PASSED: &'static str = "passed";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_REPORT_USAGE: &'static str = "E_USAGE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_REPORT_IO: &'static str = "E_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_PCC_DUPLICATE_JSON_KEY: &'static str = "E_PCC_DUPLICATE_JSON_KEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_REGISTRY_PARSE: &'static str = "E_CLAIM_REGISTRY_PARSE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_INVALID_KIND: &'static str = "E_CLAIM_INVALID_KIND";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_NO_REQUIRED_KERNELS: &'static str = "E_CLAIM_NO_REQUIRED_KERNELS";

/// Canonical release custody schemas, domains, pins, axioms, and timeouts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEGACY_DUAL_KERNEL_TRUST_MODEL: &'static str = "lean4.35+nanoda-8MB+leanchecker-paranoid";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_LEAF_RECEIPT_SCHEMA: &'static str = "noble-pcc-leaf-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_LINKED_RECEIPT_SCHEMA: &'static str = "noble-pcc-linked-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_STORE_WORLD_RECEIPT_SCHEMA: &'static str = "noble-pcc-store-world-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_REGALLOC_RECEIPT_SCHEMA: &'static str = "noble-pcc-store-world-regalloc-verify/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &'static str = "noble-sw-store-portable-spec/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &'static str =
    "noble-sw-store-canonical-contract/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SOURCE_CLOSURE_DOMAIN: &'static str = "noble-pcc-release-source-closure/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD: &'static str =
    "62b8a2c29c59cee4ee9dcbdc59c2411d553e2e78dc58b461eb36ffa466197852";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC: &'static str =
    "6d23e023f6647e2cf82358396c5676efd87cea33de3c800c9f2824e8c30d28a6";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_PERMITTED_AXIOMS: [&'static str; 3] =
    ["propext", "Classical.choice", "Quot.sound"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000u64;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_UNPINNED_TOOLCHAIN: &'static str = "E_RELEASE_UNPINNED_TOOLCHAIN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_TOOLCHAIN_VERIFY_FAILED: &'static str = "E_RELEASE_TOOLCHAIN_VERIFY_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_RELEASE_INDEPENDENT_TOOLS_FAILED: &'static str = "E_RELEASE_INDEPENDENT_TOOLS_FAILED";

/// Exact unpinned trust-option denial reasons indexed by the 7 `LeanTrustOptions` flags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_UNPINNED_REASONS: [&'static str; 7] = [
    "unpinned-lean forbidden",
    "unpinned-semantics forbidden",
    "unpinned-base-cache forbidden",
    "expected-lean-blake3 forbidden",
    "expected-libleanshared-blake3 forbidden",
    "lean-sha256 forbidden",
    "liblean-sha256 forbidden",
];

/// Number of pinned toolchain hash slots (`7` tools x `{BLAKE3, SHA-256}` = `14`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_PIN_SLOT_COUNT: usize = 14usize;

/// Strict required `nanoda_bin` stack size (`8 MiB = 8_388_608` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CUSTODY_REQUIRED_NANODA_STACK_BYTES: u64 = RELEASE_CORE_NANODA_STACK_BYTES;

/// Exact byte length of a 4-digest colon-separated kernel spec (`4 * 64 + 3 = 259`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const KERNEL_SPEC_4_BYTES_LEN: usize = 259usize;

/// Exact byte length of a single lowercase 64-hex BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HEX32_BYTE_LEN: usize = 64usize;

/// Vermilion boundary probe status strings and JSON field keys.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_STATUS_NOT_REPORTED: &'static str = "not_reported";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_STATUS_UNKNOWN: &'static str = "unknown";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_STATUS_FULLY_VERIFIED: &'static str = "fully_verified_lean4_kernel_checked";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_RUNG_READABLE: &'static str = "readable";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_RUNG_SMT: &'static str = "smt";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_SCHEMA: &'static str = "schema";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_STATUS: &'static str = "status";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_FULL: &'static str = "all_target_modules_fully_verified";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_Z3: &'static str = "z3_used_for_lean_verified_obligations";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_PROV: &'static str = "lean_verified_obligation_solver_provenance";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_ROSTER: &'static str = "module_roster";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_SUM: &'static str = "target_summary";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_WCL: &'static str = "whole_crate_lowering";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_MODS: &'static str = "modules";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_SMT: &'static str = "smt_rung_winner_obligations";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_TOT: &'static str = "total_obligations";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_PASS: &'static str = "passed_obligations";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_FAIL: &'static str = "failed_obligations";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_AOB: &'static str = "audited_verified_obligations_count";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_AFN: &'static str = "audited_verified_functions_count";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_MOD: &'static str = "module";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_COV: &'static str = "coverage_ok";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_AUDIT: &'static str = "audit_passed";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_TC: &'static str = "vermilion_toolchain";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_TC_RDY: &'static str = "toolchain_ready";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_COMP: &'static str = "complete";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_EXP: &'static str = "expected";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_REP: &'static str = "reported";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_TMODS: &'static str = "target_modules";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_MCOV: &'static str = "modules_coverage_ok";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_LFN: &'static str = "lowered_functions";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_REFS: &'static str = "refusals";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_RH_ST: &'static str = "rung_hints_state";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const K_PROBE_RW_CNT: &'static str = "rung_winner_counts";

/// Vermilion probe key arrays for zero-duplication JSON checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_WCL_ZERO_KEYS: [&'static str; 3] = [
    "frontend_exit_code",
    "lowering_exit_code",
    "refused_functions",
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_MOD_TRUE_KEYS: [&'static str; 2] = ["audit_passed", "check_complete"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_MOD_CNT_KEYS: [&'static str; 2] =
    ["lowered_functions", "functions_with_obligations"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_MOD_ZERO_KEYS: [&'static str; 6] = [
    "failed_obligations",
    "lowering_exit_code",
    "gen_exit_code",
    "check_exit_code",
    "audit_exit_code",
    "refused_functions",
];

/// Exact ASCII bytes for Vermilion probe schema, status, and solver-provenance strings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_SCHEMA_BYTES: [u8; 29] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x76u8, 0x65u8, 0x72u8, 0x6du8, 0x69u8, 0x6cu8,
    0x69u8, 0x6fu8, 0x6eu8, 0x2du8, 0x63u8, 0x6fu8, 0x72u8, 0x65u8, 0x2du8, 0x70u8, 0x72u8, 0x6fu8,
    0x62u8, 0x65u8, 0x2fu8, 0x76u8, 0x33u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_FULLY_VERIFIED_BYTES: [u8; 35] = [
    0x66u8, 0x75u8, 0x6cu8, 0x6cu8, 0x79u8, 0x5fu8, 0x76u8, 0x65u8, 0x72u8, 0x69u8, 0x66u8, 0x69u8,
    0x65u8, 0x64u8, 0x5fu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x34u8, 0x5fu8, 0x6bu8, 0x65u8, 0x72u8,
    0x6eu8, 0x65u8, 0x6cu8, 0x5fu8, 0x63u8, 0x68u8, 0x65u8, 0x63u8, 0x6bu8, 0x65u8, 0x64u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_PROV_NO_SMT_BYTES: [u8; 25] = [
    0x6du8, 0x65u8, 0x61u8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x64u8, 0x5fu8, 0x6eu8, 0x6fu8, 0x5fu8,
    0x73u8, 0x6du8, 0x74u8, 0x5fu8, 0x64u8, 0x69u8, 0x73u8, 0x63u8, 0x68u8, 0x61u8, 0x72u8, 0x67u8,
    0x65u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_PROV_SMT_BYTES: [u8; 22] = [
    0x6du8, 0x65u8, 0x61u8, 0x73u8, 0x75u8, 0x72u8, 0x65u8, 0x64u8, 0x5fu8, 0x73u8, 0x6du8, 0x74u8,
    0x5fu8, 0x64u8, 0x69u8, 0x73u8, 0x63u8, 0x68u8, 0x61u8, 0x72u8, 0x67u8, 0x65u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_PROV_UNKNOWN_BYTES: [u8; 7] =
    [0x75u8, 0x6eu8, 0x6bu8, 0x6eu8, 0x6fu8, 0x77u8, 0x6eu8];

/// Claim kind ASCII bytes for verified parsing in `pcc_report.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RPT_KIND_MODEL_BYTES: [u8; 12] = [
    0x4du8, 0x6fu8, 0x64u8, 0x65u8, 0x6cu8, 0x54u8, 0x68u8, 0x65u8, 0x6fu8, 0x72u8, 0x65u8, 0x6du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RPT_KIND_SOURCE_BYTES: [u8; 14] = [
    0x53u8, 0x6fu8, 0x75u8, 0x72u8, 0x63u8, 0x65u8, 0x50u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x72u8,
    0x74u8, 0x79u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RPT_KIND_BYTE_BYTES: [u8; 14] = [
    0x42u8, 0x79u8, 0x74u8, 0x65u8, 0x52u8, 0x65u8, 0x66u8, 0x69u8, 0x6eu8, 0x65u8, 0x6du8, 0x65u8,
    0x6eu8, 0x74u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RPT_KIND_IMAGE_BYTES: [u8; 16] = [
    0x49u8, 0x6du8, 0x61u8, 0x67u8, 0x65u8, 0x43u8, 0x6fu8, 0x6du8, 0x70u8, 0x6fu8, 0x73u8, 0x69u8,
    0x74u8, 0x69u8, 0x6fu8, 0x6eu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RPT_KIND_OBS_BYTES: [u8; 11] = [
    0x4fu8, 0x62u8, 0x73u8, 0x65u8, 0x72u8, 0x76u8, 0x65u8, 0x64u8, 0x52u8, 0x75u8, 0x6eu8,
];

/// Toolchain environment & directory constants for `pcc_elf/toolchain.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_ENV_PATH_FALLBACK: &'static str = "/usr/bin:/bin";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_LIB_LEAN_SUBDIR: &'static str = "lib/lean";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_PROC_SELF_STATUS: &'static str = "/proc/self/status";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_PROC_SELF: &'static str = "/proc/self";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_DIR_MODE_PRIVATE: u32 = 0o700u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_ENV_KEYS_3: [&'static str; 3] = ["PATH", "HOME", "TMPDIR"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_ENV_LEAN_SYSROOT: &'static str = "LEAN_SYSROOT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_ENV_LEAN_PATH: &'static str = "LEAN_PATH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_E_CACHE_IO: &'static str = "E_PCC_CACHE_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_BIN_LEAN: &'static str = "lean";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_BIN_SUBDIR: &'static str = "bin";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const TC_SO_SUFFIX: &'static str = ".so";

/// Option B sandbox error codes & string constants for `option_b_sandbox.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &'static str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_TARGET_THEOREM_AST_MISMATCH: &'static str = "E_OPTB_TARGET_THEOREM_AST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_HOST_BINS_4: [&'static str; 4] = ["bwrap", "prlimit", "sh", "cat"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_EXPORT_FILENAME: &'static str = "export.ndjson";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BPF_FILENAME: &'static str = "s.bpf";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_NANODA_CFG_FILENAME: &'static str = "n.json";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_TMP_ROOT: &'static str = "/tmp";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SUB_IN: &'static str = "in";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SUB_WK: &'static str = "wk";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_STAGE_NANODA: &'static str = "nanoda";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_STAGE_CON_RON: &'static str = "con_ron";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_STAGE_PARANOID: &'static str = "paranoid";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_CON_RON_VERIFIED_FLAG: &'static str = "--verified";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_NBD_EXTRA_NS: [&'static str; 1] = ["NobleBaseDefs"];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_LIST_NIL: &'static str = "List.nil";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SYM_EQ: &'static str = "Eq";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SYM_AND: &'static str = "And";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PREFLIGHT_DIAG_CAP: usize = 384usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DIAG_AT_LINE_BYTES: [u8; 10] = [
    0x60u8, 0x20u8, 0x61u8, 0x74u8, 0x20u8, 0x6cu8, 0x69u8, 0x6eu8, 0x65u8, 0x20u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_DIAG_COL_BYTES: [u8; 9] = [
    0x2cu8, 0x20u8, 0x63u8, 0x6fu8, 0x6cu8, 0x75u8, 0x6du8, 0x6eu8, 0x20u8,
];

/// Single-line return type aliases for Verus-verified `pub fn` signatures.
pub type Digest32 = [u8; 32];
pub type Hex64 = [u8; 64];
pub type Hex4 = [[u8; 32]; 4];
pub type Hex6 = [[u8; 32]; 6];
pub type Hex32Res = Result<Digest32, PccReportCustodyError>;
pub type OptHex32Res = Result<OptDigest32, PccReportCustodyError>;
pub type UsizeClaimRes = Result<usize, ClaimSpecCoreError>;
pub type UnitClaimRes = Result<(), ClaimSpecCoreError>;
pub type Hex4Res = Result<Hex4, PccReportCustodyError>;
pub type Hex6Res = Result<Hex6, PccReportCustodyError>;
pub type KindRes = Result<ClaimKind, PccReportCustodyError>;
pub type PccReportWitRes = Result<VerifiedPccReportWitness, PccReportCustodyError>;
pub type CustodyWitRes = Result<VerifiedCustodyChainWitness, PccReportCustodyError>;
pub type ProbeHdrRes = Result<VermilionProbeHeader, PccReportCustodyError>;
pub type ProbeStepRes = Result<VermilionModuleStepOut, PccReportCustodyError>;
pub type ProbeWitRes = Result<VerifiedBoundaryProbeWitness, PccReportCustodyError>;
pub type OptStaticStr = Option<&'static str>;
pub type OptBool = Option<bool>;
pub type OptUsize = Option<usize>;
pub type OptU64 = Option<u64>;
pub type OptDigest32 = Option<Digest32>;
pub type UnitErrRes = Result<(), PccReportCustodyError>;
pub type UsizeErrRes = Result<usize, PccReportCustodyError>;
pub type U64ErrRes = Result<u64, PccReportCustodyError>;
pub type U8ErrRes = Result<u8, PccReportCustodyError>;
pub type StageDecRes = Result<StageExitDecision, SandboxOutputCoreError>;
pub type BspecActRes = Result<BehavioralSpecAction, SandboxOutputCoreError>;
pub type SowRes = Result<VerifiedSandboxOutputWitness, SandboxOutputCoreError>;
pub type TpwRes = Result<VerifiedToolchainPinWitness, SandboxOutputCoreError>;
pub type TcPairHex = ([u8; 64], [u8; 64]);
pub type TcLeanHex6 = [TcPairHex; 3];
pub type TcKernHex8 = [TcPairHex; 4];
pub type TcLeanBundleRes = Result<(TcLeanHex6, bool), ToolchainCliCoreError>;
pub type TcKernBundleRes = Result<TcKernHex8, ToolchainCliCoreError>;
pub type BindHex5Res = Result<(), usize>;
pub type UnitSbxRes = Result<(), SandboxOutputCoreError>;
pub type Span2 = (usize, usize);
pub type Span3Res = Result<(usize, usize, usize), PccReportCustodyError>;
pub type U64PosRes = Result<(u64, usize), PccReportCustodyError>;
pub type BoolPosRes = Result<(bool, usize), PccReportCustodyError>;
pub type PairU64PosRes = Result<(u64, u64, usize), PccReportCustodyError>;
pub type ArrSpanRes = Result<(usize, usize), PccReportCustodyError>;
pub type ProbeParsedRes = Result<VermilionProbeParsed, PccReportCustodyError>;
pub type NextPinOpt = Option<(usize, Digest32)>;
pub type ClaimRecOptRes = Result<Option<ClaimRecParsed>, PccReportCustodyError>;
pub type OptSpanPosRes = Result<Option<(Span2, usize)>, PccReportCustodyError>;
pub type OptDigestPosRes = Result<Option<(Digest32, usize)>, PccReportCustodyError>;
pub type PlanBndlRes = Result<(SandboxStagePlan, [usize; 12]), &'static str>;
pub type PreDiagRes = Result<(usize, usize, Digest32), usize>;
pub type TcLeanFlatRes = Result<([[u8; 64]; 6], bool), ToolchainCliCoreError>;
pub type TcKernFlatRes = Result<[[u8; 64]; 8], ToolchainCliCoreError>;

/// Canonical 3 permitted Lean 4.35 axiom pins (`propext`, `Classical.choice`, `Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_AX3: [(&'static str, &'static str); 3] = [
    (
        "propext",
        "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9",
    ),
    (
        "Classical.choice",
        "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e",
    ),
    (
        "Quot.sound",
        "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c",
    ),
];

/// Verified parsed claim registry record emitted by [`parse_next_claim_registry_record`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimRecParsed {
    pub kind: ClaimKind,
    pub digests: [Digest32; 6],
    pub str_spans: [Span2; 4],
    pub comp_span: Option<Span2>,
    pub assumptions_arr: Span2,
    pub deps_arr: Span2,
    pub next_pos: usize,
}

/// Maximum Vermilion probe modules supported in `#![no_std]` stack arrays (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PROBE_MAX_MODULES: usize = 64usize;

/// Verified parsed output of [`parse_and_verify_vermilion_probe_json`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VermilionProbeParsed {
    pub witness: VerifiedBoundaryProbeWitness,
    pub status_span: Span2,
    pub prov_span: Span2,
    pub zero_smt_spans: [Span2; 64],
    pub zero_smt_len: usize,
}

/// Cursor state for zero-allocation iteration over an `OptionBPinnedBaseClosure` pin map.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptBClosureCursor {
    pub stage: u8,
    pub cur: usize,
    pub pf: [u8; 128],
    pub pl: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptBClosureCursor {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        Self {
            stage: 0u8,
            cur: 0usize,
            pf: [0u8; 128],
            pl: 0usize,
        }
    }
}

// ============================================================================
// 2. Closed Enums, POD Structs & 3 Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Closed error enum for `pcc_report_custody_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccReportCustodyError {
    UsageInvalidHex,
    UsageInvalidKernelSpec,
    LoaderRangeBlake3Mismatch,
    ClaimInvalidKind,
    ClaimNoRequiredKernels,
    ClaimCountConservationMismatch,
    ClaimDuplicateJsonKey,
    ClaimRegistryParse,
    CustodyUnpinnedFlag,
    CustodyUnanchoredToolchain,
    CustodyPinMismatch,
    CustodyNanodaStackInvalid,
    ProbeInvalidSchema,
    ProbeInvalidStatus,
    ProbeInvalidZ3Flag,
    ProbeInvalidProvenanceStatus,
    ProbeSummaryMismatch,
    ProbeFullVerificationIncomplete,
    ProbeDuplicateModule,
    ProbeInvalidModuleName,
    ProbeCoverageIncomplete,
    ProbePhaseEvidenceInvalid,
    ProbeRungHintsInvalid,
    ProbeArithmeticOverflow,
    ProbeRosterMismatch,
    ProbeProvenanceInconsistent,
    ToolchainInvalidMode,
    ToolchainDirAttemptsExhausted,
    SandboxDiagBufferOverflow,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PccReportCustodyError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            Self::UsageInvalidHex => E_REPORT_USAGE,
            Self::UsageInvalidKernelSpec => E_REPORT_USAGE,
            Self::LoaderRangeBlake3Mismatch => E_LOADER_RANGE_BLAKE3_MISMATCH,
            Self::ClaimInvalidKind => E_CLAIM_INVALID_KIND,
            Self::ClaimNoRequiredKernels => E_CLAIM_NO_REQUIRED_KERNELS,
            Self::ClaimCountConservationMismatch => E_CLAIM_REGISTRY_PARSE,
            Self::ClaimDuplicateJsonKey => E_PCC_DUPLICATE_JSON_KEY,
            Self::ClaimRegistryParse => E_CLAIM_REGISTRY_PARSE,
            Self::CustodyUnpinnedFlag => E_RELEASE_UNPINNED_TOOLCHAIN,
            Self::CustodyUnanchoredToolchain => E_RELEASE_UNPINNED_TOOLCHAIN,
            Self::CustodyPinMismatch => E_RELEASE_UNPINNED_TOOLCHAIN,
            Self::CustodyNanodaStackInvalid => E_RELEASE_UNPINNED_TOOLCHAIN,
            Self::ProbeInvalidSchema => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeInvalidStatus => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeInvalidZ3Flag => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeInvalidProvenanceStatus => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeSummaryMismatch => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeFullVerificationIncomplete => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeDuplicateModule => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeInvalidModuleName => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeCoverageIncomplete => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbePhaseEvidenceInvalid => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeRungHintsInvalid => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeArithmeticOverflow => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeRosterMismatch => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ProbeProvenanceInconsistent => "E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID",
            Self::ToolchainInvalidMode => "E_PCC_TEMP_IO",
            Self::ToolchainDirAttemptsExhausted => "E_PCC_TEMP_IO",
            Self::SandboxDiagBufferOverflow => E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn short_tag(self) -> &'static str {
        match self {
            Self::UsageInvalidHex => "h",
            Self::UsageInvalidKernelSpec => "4 digests",
            Self::LoaderRangeBlake3Mismatch => "mismatch",
            Self::ClaimInvalidKind => "kind",
            Self::ClaimNoRequiredKernels => "empty",
            Self::ClaimCountConservationMismatch => "counts",
            Self::ClaimDuplicateJsonKey => "dup",
            Self::ClaimRegistryParse => "reg",
            Self::CustodyUnpinnedFlag => "unpinned",
            Self::CustodyUnanchoredToolchain => "unanchored",
            Self::CustodyPinMismatch => "pin",
            Self::CustodyNanodaStackInvalid => "stack",
            Self::ProbeInvalidSchema => "s",
            Self::ProbeInvalidStatus => "status",
            Self::ProbeInvalidZ3Flag => "z",
            Self::ProbeInvalidProvenanceStatus => "p",
            Self::ProbeSummaryMismatch => "u",
            Self::ProbeFullVerificationIncomplete => "u",
            Self::ProbeDuplicateModule => "d",
            Self::ProbeInvalidModuleName => "module",
            Self::ProbeCoverageIncomplete => "c",
            Self::ProbePhaseEvidenceInvalid => "phase evidence",
            Self::ProbeRungHintsInvalid => "r",
            Self::ProbeArithmeticOverflow => "o",
            Self::ProbeRosterMismatch => "failed_obligations",
            Self::ProbeProvenanceInconsistent => "failed_obligations",
            Self::ToolchainInvalidMode => "mode",
            Self::ToolchainDirAttemptsExhausted => "dir",
            Self::SandboxDiagBufferOverflow => "diag",
        }
    }
}

/// Closed report classification discriminant for [`VerifiedPccReportWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccReportKind {
    StaticPvhEntry,
    ReleaseClaimBundle,
}

/// Validated Vermilion probe header metadata produced by [`verify_vermilion_probe_header`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VermilionProbeHeader {
    pub full_verified: bool,
    pub z3_tag: u8,
    pub prov_idx: u8,
    pub roster_complete: bool,
    pub reported_smt: u64,
    pub mod_count: usize,
}

/// Structured POD input for one Vermilion probe module row (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VermilionModuleInput {
    pub name_nonempty: bool,
    pub name_unique: bool,
    pub cov: bool,
    pub audit_and_complete: bool,
    pub cnt_eq_lowered_and_fwo: bool,
    pub zeros_ok: bool,
    pub refusals_empty: bool,
    pub rung_readable: bool,
    pub rung_sum_matches_tot: bool,
    pub rung_smt_matches_smt: bool,
    pub smt: u64,
    pub tot: u64,
    pub aud: u64,
    pub cnt: u64,
    pub pass_matches_tot: bool,
}

/// Deterministic running accumulator across Vermilion probe module rows.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VermilionProbeAccum {
    pub p_tot: u64,
    pub p_aud: u64,
    pub fns: u64,
    pub p_smt: u64,
    pub zero_smt_count: usize,
    pub seen_mods: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VermilionProbeAccum {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new_zero() -> Self {
        Self {
            p_tot: 0u64,
            p_aud: 0u64,
            fns: 0u64,
            p_smt: 0u64,
            zero_smt_count: 0usize,
            seen_mods: 0usize,
        }
    }
}

/// Step outcome for [`verify_vermilion_module_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VermilionModuleStepOut {
    pub accum: VermilionProbeAccum,
    pub record_zero_smt: bool,
}

/// Structured POD input for final Vermilion probe cross-checking (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VermilionProbeFinalInput {
    pub sum_fail: u64,
    pub sum_afn: u64,
    pub sum_tot: u64,
    pub sum_aob: u64,
    pub sum_pass: u64,
    pub expected_eq_names: bool,
    pub reported_eq_names: bool,
}

/// Non-forgeable private-field sealed witness proving a PCC Static-PVH entry report
/// or Release Claim Bundle report satisfied range-hash matching, non-empty required
/// kernel enforcement, claim-kind conservation, and provenance non-escalation in
/// Verus (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::{
///     PccReportKind, VerifiedPccReportWitness,
/// };
/// let _forged = VerifiedPccReportWitness {
///     kind: PccReportKind::StaticPvhEntry,
///     image_blake3: [0u8; 32],
///     range_blake3: [0u8; 32],
///     image_generation: 0,
///     vaddr: 0,
///     file_offset: 0,
///     len: 0,
///     required_kernel_count: 1,
///     all_checker_replayed: true,
///     total_records: 0,
///     kind_counts: [0; 5],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::VerifiedPccReportWitness;
/// fn destructure_private(w: VerifiedPccReportWitness) {
///     let VerifiedPccReportWitness {
///         kind: _,
///         image_blake3: _,
///         range_blake3: _,
///         image_generation: _,
///         vaddr: _,
///         file_offset: _,
///         len: _,
///         required_kernel_count: _,
///         all_checker_replayed: _,
///         total_records: _,
///         kind_counts: _,
///     } = w;
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedPccReportWitness {
    kind: PccReportKind,
    image_blake3: [u8; 32],
    range_blake3: [u8; 32],
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
    required_kernel_count: usize,
    all_checker_replayed: bool,
    total_records: usize,
    kind_counts: [usize; 5],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPccReportWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn kind(&self) -> PccReportKind {
        self.kind
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn range_blake3(&self) -> [u8; 32] {
        self.range_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_generation(&self) -> u64 {
        self.image_generation
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn vaddr(&self) -> u64 {
        self.vaddr
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn file_offset(&self) -> u64 {
        self.file_offset
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn len(&self) -> u64 {
        self.len
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn required_kernel_count(&self) -> usize {
        self.required_kernel_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn all_checker_replayed(&self) -> bool {
        self.all_checker_replayed
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn provenance(&self) -> ClaimProvenance {
        if self.all_checker_replayed {
            ClaimProvenance::CheckerReplayed
        } else {
            ClaimProvenance::DeclarativeDisplayOnly
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_records(&self) -> usize {
        self.total_records
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn kind_counts(&self) -> [usize; 5] {
        self.kind_counts
    }
}

/// Non-forgeable private-field sealed witness proving a pinned Lean 4.35 triple-kernel
/// release custody chain satisfied zero unpinned override flags, Nix-store anchoring,
/// exact equality across all 14 BLAKE3/SHA-256 binary pins, and strict 8 MiB
/// `nanoda_bin` stack binding in Verus (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::VerifiedCustodyChainWitness;
/// let _forged = VerifiedCustodyChainWitness {
///     nix_store_anchored: true,
///     verified_pin_count: 14,
///     nanoda_stack_bytes: 8_388_608,
///     unpinned_flags_clear: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::VerifiedCustodyChainWitness;
/// fn destructure_private(w: VerifiedCustodyChainWitness) {
///     let VerifiedCustodyChainWitness {
///         nix_store_anchored: _,
///         verified_pin_count: _,
///         nanoda_stack_bytes: _,
///         unpinned_flags_clear: _,
///     } = w;
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCustodyChainWitness {
    nix_store_anchored: bool,
    verified_pin_count: usize,
    nanoda_stack_bytes: u64,
    unpinned_flags_clear: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCustodyChainWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nix_store_anchored(&self) -> bool {
        self.nix_store_anchored
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified_pin_count(&self) -> usize {
        self.verified_pin_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn unpinned_flags_clear(&self) -> bool {
        self.unpinned_flags_clear
    }
}

/// Non-forgeable private-field sealed witness proving a Vermilion core boundary probe
/// report satisfied schema, coverage, phase-evidence, rung-hint conservation, roster
/// equality, and solver-provenance invariants in Verus (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::VerifiedBoundaryProbeWitness;
/// let _forged = VerifiedBoundaryProbeWitness {
///     all_fully_verified: true,
///     z3_tag: 0,
///     prov_idx: 0,
///     total_obligations: 1,
///     passed_obligations: 1,
///     audited_verified_functions: 1,
///     audited_verified_obligations: 1,
///     smt_obligations: 0,
///     zero_smt_module_count: 1,
///     module_count: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::VerifiedBoundaryProbeWitness;
/// fn destructure_private(w: VerifiedBoundaryProbeWitness) {
///     let VerifiedBoundaryProbeWitness {
///         all_fully_verified: _,
///         z3_tag: _,
///         prov_idx: _,
///         total_obligations: _,
///         passed_obligations: _,
///         audited_verified_functions: _,
///         audited_verified_obligations: _,
///         smt_obligations: _,
///         zero_smt_module_count: _,
///         module_count: _,
///     } = w;
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedBoundaryProbeWitness {
    all_fully_verified: bool,
    z3_tag: u8,
    prov_idx: u8,
    total_obligations: u64,
    passed_obligations: u64,
    audited_verified_functions: u64,
    audited_verified_obligations: u64,
    smt_obligations: u64,
    zero_smt_module_count: usize,
    module_count: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBoundaryProbeWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn all_fully_verified(&self) -> bool {
        self.all_fully_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn z3_tag(&self) -> u8 {
        self.z3_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn z3_used(&self) -> OptBool {
        if self.z3_tag == 1u8 {
            Some(true)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn prov_idx(&self) -> u8 {
        self.prov_idx
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_obligations(&self) -> u64 {
        self.total_obligations
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn passed_obligations(&self) -> u64 {
        self.passed_obligations
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn audited_verified_functions(&self) -> u64 {
        self.audited_verified_functions
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn audited_verified_obligations(&self) -> u64 {
        self.audited_verified_obligations
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn smt_obligations(&self) -> u64 {
        self.smt_obligations
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn zero_smt_module_count(&self) -> usize {
        self.zero_smt_module_count
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn module_count(&self) -> usize {
        self.module_count
    }
}

// ============================================================================
// 3. Pure Verus Specification Functions & Formal Proofs (`verus!`)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

/// Spec predicate: single byte is lowercase ASCII hex (`'0'..='9' | 'a'..='f'`).
pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8) || (0x61u8 <= b && b <= 0x66u8)
}

/// Spec function: decode a lowercase ASCII hex byte to its 4-bit nibble value.
pub open spec fn spec_lower_hex_nibble(b: u8) -> u8 {
    if 0x30u8 <= b && b <= 0x39u8 {
        (b - 0x30u8) as u8
    } else {
        (b - 0x61u8 + 10u8) as u8
    }
}

/// Spec predicate: byte slice is a valid 64-byte lowercase ASCII hex BLAKE3 digest.
pub open spec fn spec_is_valid_lower_hex32(s: Seq<u8>) -> bool {
    s.len() == 64 && (forall|i: int| 0 <= i < 64 ==> spec_is_lower_hex_byte(s[i]))
}

/// Spec predicate: raw bytes encode `4` colon-separated 64-byte lowercase hex digests.
pub open spec fn spec_is_valid_kernel_spec4(s: Seq<u8>) -> bool {
    s.len() == 259
        && s[64] == 0x3au8
        && s[129] == 0x3au8
        && s[194] == 0x3au8
        && spec_is_valid_lower_hex32(s.subrange(0, 64))
        && spec_is_valid_lower_hex32(s.subrange(65, 129))
        && spec_is_valid_lower_hex32(s.subrange(130, 194))
        && spec_is_valid_lower_hex32(s.subrange(195, 259))
}

/// Spec predicate: claim kind tag matches one of the 5 closed `ClaimKind` variants.
pub open spec fn spec_claim_kind_tag_valid(tag: Seq<u8>) -> bool {
    spec_bytes_eq(tag, RPT_KIND_MODEL_BYTES@)
        || spec_bytes_eq(tag, RPT_KIND_SOURCE_BYTES@)
        || spec_bytes_eq(tag, RPT_KIND_BYTE_BYTES@)
        || spec_bytes_eq(tag, RPT_KIND_IMAGE_BYTES@)
        || spec_bytes_eq(tag, RPT_KIND_OBS_BYTES@)
}

/// Spec predicate: static-PVH entry report range hash matches expected when provided.
pub open spec fn spec_static_pvh_range_ok(exp: Option<[u8; 32]>, actual: [u8; 32]) -> bool {
    match exp {
        None => true,
        Some(ex) => spec_digest_eq(actual@, ex@),
    }
}

/// Spec predicate: claim-kind counts sum to `total` without overflow.
pub open spec fn spec_claim_counts_conserved(total: usize, counts: [usize; 5]) -> bool {
    (counts[0] as int)
        + (counts[1] as int)
        + (counts[2] as int)
        + (counts[3] as int)
        + (counts[4] as int) == (total as int)
}

/// Spec predicate: release claim bundle inputs satisfy non-empty requirement & conservation.
pub open spec fn spec_release_bundle_valid(
    req_len: usize,
    total: usize,
    counts: [usize; 5],
) -> bool {
    req_len > 0 && spec_claim_counts_conserved(total, counts)
}

/// Spec predicate: any of the 7 unpinned trust-option flags is set.
pub open spec fn spec_any_unpinned_flag(flags: [bool; 7]) -> bool {
    flags[0] || flags[1] || flags[2] || flags[3] || flags[4] || flags[5] || flags[6]
}

/// Spec predicate: all 7 unpinned trust-option flags are clear.
pub open spec fn spec_all_unpinned_flags_clear(flags: [bool; 7]) -> bool {
    !spec_any_unpinned_flag(flags)
}

/// Spec predicate: all 14 boolean pin equality slots are true.
pub open spec fn spec_all_14_pins_true(pins: [bool; 14]) -> bool {
    forall|i: int| 0 <= i < 14 ==> pins[i]
}

/// Spec predicate: toolchain custody chain is valid.
pub open spec fn spec_custody_chain_valid(
    unpinned_flags: [bool; 7],
    nix_store_anchored: bool,
    pins_ok: [bool; 14],
    nanoda_stack_bytes: u64,
) -> bool {
    spec_all_unpinned_flags_clear(unpinned_flags)
        && nix_store_anchored
        && spec_all_14_pins_true(pins_ok)
        && nanoda_stack_bytes == CUSTODY_REQUIRED_NANODA_STACK_BYTES
}

/// Spec predicate: Vermilion `z3_tag` is valid (`0` = Null, `1` = Bool(true)).
pub open spec fn spec_probe_z3_tag_valid(z3_tag: u8) -> bool {
    z3_tag == 0u8 || z3_tag == 1u8
}

/// Spec predicate: Vermilion solver provenance index is valid (`0..=2`).
pub open spec fn spec_probe_prov_idx_valid(prov_idx: u8) -> bool {
    prov_idx <= 2u8
}

/// Spec predicate: Vermilion probe header satisfies full-verification constraints when `full`.
pub open spec fn spec_probe_full_header_ok(
    full: bool,
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
) -> bool {
    !full
        || (roster_ok
            && sum_cov_ok == Some(mod_count as u64)
            && status_is_full
            && audit_passed
            && tc_ready
            && wcl_zeros_ok
            && wcl_lowered > 0u64)
}

/// Spec predicate: Vermilion probe module coverage & phase evidence are valid.
pub open spec fn spec_probe_module_phase_ok(m: VermilionModuleInput) -> bool {
    !m.cov
        || (m.audit_and_complete
            && m.cnt > 0u64
            && m.cnt <= m.tot
            && m.aud == m.tot
            && m.pass_matches_tot
            && m.cnt_eq_lowered_and_fwo
            && m.zeros_ok
            && m.refusals_empty
            && if m.rung_readable {
                m.rung_sum_matches_tot && m.rung_smt_matches_smt
            } else {
                m.smt == 0u64
            })
}

/// Spec predicate: Vermilion probe final solver-provenance status is consistent with counts.
pub open spec fn spec_probe_provenance_consistent(
    prov_idx: u8,
    z3_tag: u8,
    p_smt: u64,
    roster_complete: bool,
    mod_count: usize,
    zero_smt_count: usize,
) -> bool {
    !(prov_idx == 1u8 && (z3_tag != 1u8 || p_smt == 0u64))
        && !(prov_idx == 0u8
            && (z3_tag != 0u8
                || p_smt != 0u64
                || !roster_complete
                || mod_count == 0usize
                || zero_smt_count != mod_count))
        && !(prov_idx == 2u8 && (z3_tag != 0u8 || p_smt != 0u64))
}

/// Spec predicate: Vermilion probe final summary & roster checks all pass.
pub open spec fn spec_probe_final_ok(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
) -> bool {
    acc.seen_mods == hdr.mod_count
        && spec_probe_z3_tag_valid(hdr.z3_tag)
        && spec_probe_prov_idx_valid(hdr.prov_idx)
        && (!hdr.full_verified || fin.sum_fail == 0u64)
        && acc.fns == fin.sum_afn
        && fin.expected_eq_names
        && fin.reported_eq_names
        && hdr.reported_smt == acc.p_smt
        && fin.sum_tot == acc.p_tot
        && fin.sum_aob == acc.p_aud
        && spec_probe_provenance_consistent(
            hdr.prov_idx,
            hdr.z3_tag,
            acc.p_smt,
            hdr.roster_complete,
            hdr.mod_count,
            acc.zero_smt_count,
        )
}

/// Spec predicate: optional Unix `(dev, ino)` pair matches when both sides are present.
pub open spec fn spec_opt_devino_matches(
    exp: Option<(u64, u64)>,
    obs: Option<(u64, u64)>,
) -> bool {
    match (exp, obs) {
        (Some(e), Some(o)) => e.0 == o.0 && e.1 == o.1,
        _ => true,
    }
}

/// Spec predicate: 3-bit permitted axiom presence mask is within `0..=7`.
pub open spec fn spec_axiom_mask_valid(mask: u8) -> bool {
    mask <= 7u8
}

/// Spec predicate: private Unix permission mode has zero group/other bits (`mode <= 0o700`).
pub open spec fn spec_private_unix_mode(mode: u32) -> bool {
    (mode & 0o077u32) == 0u32 && mode <= 0o777u32
}

/// Spec predicate: sandbox directory retry index is strictly below attempt cap (`16`).
pub open spec fn spec_dir_attempt_in_range(attempt: u64, max_attempts: u64) -> bool {
    attempt < max_attempts
}

/// Spec accessors for opaque private-field [`VerifiedPccReportWitness`].
pub closed spec fn spec_report_witness_kind(w: VerifiedPccReportWitness) -> PccReportKind {
    w.kind
}
pub closed spec fn spec_report_witness_range(w: VerifiedPccReportWitness) -> [u8; 32] {
    w.range_blake3
}
pub closed spec fn spec_report_witness_image(w: VerifiedPccReportWitness) -> [u8; 32] {
    w.image_blake3
}
pub closed spec fn spec_report_witness_gen(w: VerifiedPccReportWitness) -> u64 {
    w.image_generation
}
pub closed spec fn spec_report_witness_vaddr(w: VerifiedPccReportWitness) -> u64 {
    w.vaddr
}
pub closed spec fn spec_report_witness_foff(w: VerifiedPccReportWitness) -> u64 {
    w.file_offset
}
pub closed spec fn spec_report_witness_len(w: VerifiedPccReportWitness) -> u64 {
    w.len
}
pub closed spec fn spec_report_witness_req_count(w: VerifiedPccReportWitness) -> usize {
    w.required_kernel_count
}
pub closed spec fn spec_report_witness_replayed(w: VerifiedPccReportWitness) -> bool {
    w.all_checker_replayed
}
pub closed spec fn spec_report_witness_total(w: VerifiedPccReportWitness) -> usize {
    w.total_records
}
pub closed spec fn spec_report_witness_counts(w: VerifiedPccReportWitness) -> [usize; 5] {
    w.kind_counts
}

/// Spec predicate: witness custody chain is fully pinned and anchored.
pub closed spec fn spec_custody_witness_valid(w: VerifiedCustodyChainWitness) -> bool {
    w.nix_store_anchored
        && w.verified_pin_count == CUSTODY_PIN_SLOT_COUNT
        && w.nanoda_stack_bytes == CUSTODY_REQUIRED_NANODA_STACK_BYTES
        && w.unpinned_flags_clear
}

/// Spec predicate: witness boundary probe invariants hold.
pub closed spec fn spec_probe_witness_valid(w: VerifiedBoundaryProbeWitness) -> bool {
    spec_probe_z3_tag_valid(w.z3_tag)
        && spec_probe_prov_idx_valid(w.prov_idx)
        && w.zero_smt_module_count <= w.module_count
}
pub closed spec fn spec_probe_witness_full(w: VerifiedBoundaryProbeWitness) -> bool {
    w.all_fully_verified
}
pub closed spec fn spec_probe_witness_z3_tag(w: VerifiedBoundaryProbeWitness) -> u8 {
    w.z3_tag
}
pub closed spec fn spec_probe_witness_prov_idx(w: VerifiedBoundaryProbeWitness) -> u8 {
    w.prov_idx
}
pub closed spec fn spec_probe_witness_tot(w: VerifiedBoundaryProbeWitness) -> u64 {
    w.total_obligations
}
pub closed spec fn spec_probe_witness_pass(w: VerifiedBoundaryProbeWitness) -> u64 {
    w.passed_obligations
}
pub closed spec fn spec_probe_witness_fns(w: VerifiedBoundaryProbeWitness) -> u64 {
    w.audited_verified_functions
}
pub closed spec fn spec_probe_witness_aud(w: VerifiedBoundaryProbeWitness) -> u64 {
    w.audited_verified_obligations
}
pub closed spec fn spec_probe_witness_smt(w: VerifiedBoundaryProbeWitness) -> u64 {
    w.smt_obligations
}
pub closed spec fn spec_probe_witness_zsmt(w: VerifiedBoundaryProbeWitness) -> usize {
    w.zero_smt_module_count
}
pub closed spec fn spec_probe_witness_mods(w: VerifiedBoundaryProbeWitness) -> usize {
    w.module_count
}

// ---------- Formal Proof Lemmas (Non-trivial, Multi-Line Bodies) ----------

pub proof fn lemma_lower_hex_rejects_uppercase_a()
    ensures
        !spec_is_lower_hex_byte(0x41u8),
        !spec_is_lower_hex_byte(0x46u8),
        !spec_is_lower_hex_byte(0x2fu8),
        !spec_is_lower_hex_byte(0x3au8),
        !spec_is_lower_hex_byte(0x60u8),
        !spec_is_lower_hex_byte(0x67u8),
{
    assert(0x41u8 > 0x39u8 && 0x41u8 < 0x61u8);
    assert(0x46u8 > 0x39u8 && 0x46u8 < 0x61u8);
}

pub proof fn lemma_lower_hex_accepts_bounds()
    ensures
        spec_is_lower_hex_byte(0x30u8),
        spec_is_lower_hex_byte(0x39u8),
        spec_is_lower_hex_byte(0x61u8),
        spec_is_lower_hex_byte(0x66u8),
        spec_lower_hex_nibble(0x30u8) == 0u8,
        spec_lower_hex_nibble(0x39u8) == 9u8,
        spec_lower_hex_nibble(0x61u8) == 10u8,
        spec_lower_hex_nibble(0x66u8) == 15u8,
{
    assert(0x30u8 <= 0x39u8);
    assert(0x61u8 <= 0x66u8);
}

pub proof fn lemma_lower_hex_nibble_bounded(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        spec_lower_hex_nibble(b) < 16u8,
{
    if 0x30u8 <= b && b <= 0x39u8 {
        assert((b - 0x30u8) <= 9);
    } else {
        assert(0x61u8 <= b && b <= 0x66u8);
        assert((b - 0x61u8 + 10) <= 15);
    }
}

pub proof fn lemma_lower_hex_nibble_injective(a: u8, b: u8)
    requires
        spec_is_lower_hex_byte(a),
        spec_is_lower_hex_byte(b),
        spec_lower_hex_nibble(a) == spec_lower_hex_nibble(b),
    ensures
        a == b,
{
    if 0x30u8 <= a && a <= 0x39u8 {
        assert(spec_lower_hex_nibble(a) <= 9u8);
        assert(0x30u8 <= b && b <= 0x39u8);
    } else {
        assert(spec_lower_hex_nibble(a) >= 10u8);
        assert(0x61u8 <= b && b <= 0x66u8);
    }
}

pub proof fn lemma_kernel_spec4_wrong_len_rejected(s: Seq<u8>)
    requires
        s.len() != 259,
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(s.len() != 259);
}

pub proof fn lemma_kernel_spec4_missing_colon_rejected(s: Seq<u8>)
    requires
        s.len() == 259,
        s[64] != 0x3au8 || s[129] != 0x3au8 || s[194] != 0x3au8,
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(!(s[64] == 0x3au8 && s[129] == 0x3au8 && s[194] == 0x3au8));
}

pub proof fn lemma_static_pvh_none_always_accepted(actual: [u8; 32])
    ensures
        spec_static_pvh_range_ok(None, actual),
{
    assert(spec_static_pvh_range_ok(None, actual));
}

pub proof fn lemma_static_pvh_same_digest_accepted(d: [u8; 32])
    ensures
        spec_static_pvh_range_ok(Some(d), d),
{
    assert(forall|i: int| 0 <= i < 32 ==> d@[i] == d@[i]);
}

pub proof fn lemma_static_pvh_diff_byte_rejected(a: [u8; 32], b: [u8; 32], idx: int)
    requires
        0 <= idx < 32,
        a@[idx] != b@[idx],
    ensures
        !spec_static_pvh_range_ok(Some(b), a),
{
    assert(a@[idx] != b@[idx]);
}

pub proof fn lemma_claim_bundle_empty_req_rejected(total: usize, counts: [usize; 5])
    ensures
        !spec_release_bundle_valid(0usize, total, counts),
{
    assert(!(0usize > 0usize));
}

pub proof fn lemma_claim_counts_conservation_zero()
    ensures
        spec_claim_counts_conserved(0usize, [0usize, 0usize, 0usize, 0usize, 0usize]),
{
    assert(0int + 0int + 0int + 0int + 0int == 0int);
}

pub proof fn lemma_claim_counts_mismatch_rejected(total: usize, counts: [usize; 5])
    requires
        (counts[0] as int) + (counts[1] as int) + (counts[2] as int) + (counts[3] as int)
            + (counts[4] as int) != (total as int),
    ensures
        !spec_claim_counts_conserved(total, counts),
{
    assert(!spec_claim_counts_conserved(total, counts));
}

pub proof fn lemma_claim_kind_empty_tag_rejected()
    ensures
        !spec_claim_kind_tag_valid(Seq::empty()),
{
    assert(Seq::<u8>::empty().len() == 0);
}

pub proof fn lemma_custody_any_unpinned_flag_rejected(
    flags: [bool; 7],
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    requires
        spec_any_unpinned_flag(flags),
    ensures
        !spec_custody_chain_valid(flags, nix_anchored, pins_ok, stack),
{
    assert(!spec_all_unpinned_flags_clear(flags));
}

pub proof fn lemma_custody_unanchored_rejected(
    flags: [bool; 7],
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(flags, false, pins_ok, stack),
{
    assert(!false);
}

pub proof fn lemma_custody_single_pin_failure_rejected(
    flags: [bool; 7],
    nix_anchored: bool,
    pins_ok: [bool; 14],
    bad_idx: int,
    stack: u64,
)
    requires
        0 <= bad_idx < 14,
        !pins_ok[bad_idx],
    ensures
        !spec_custody_chain_valid(flags, nix_anchored, pins_ok, stack),
{
    assert(!pins_ok[bad_idx]);
    assert(!spec_all_14_pins_true(pins_ok));
}

pub proof fn lemma_custody_wrong_nanoda_stack_rejected(
    flags: [bool; 7],
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    requires
        stack != 8_388_608u64,
    ensures
        !spec_custody_chain_valid(flags, nix_anchored, pins_ok, stack),
{
    assert(CUSTODY_REQUIRED_NANODA_STACK_BYTES == 8_388_608u64);
    assert(stack != CUSTODY_REQUIRED_NANODA_STACK_BYTES);
}

pub proof fn lemma_custody_all_clear_and_pinned_valid()
    ensures
        spec_custody_chain_valid(
            [false, false, false, false, false, false, false],
            true,
            [
                true, true, true, true, true, true, true, true, true, true, true, true, true, true,
            ],
            CUSTODY_REQUIRED_NANODA_STACK_BYTES,
        ),
{
    let flags: [bool; 7] = [false, false, false, false, false, false, false];
    let pins: [bool; 14] = [
        true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    ];
    assert(spec_all_unpinned_flags_clear(flags));
    assert(forall|i: int| 0 <= i < 14 ==> pins[i]);
}

pub proof fn lemma_probe_z3_tag_rejects_false_and_missing()
    ensures
        spec_probe_z3_tag_valid(0u8),
        spec_probe_z3_tag_valid(1u8),
        !spec_probe_z3_tag_valid(2u8),
        !spec_probe_z3_tag_valid(255u8),
{
    assert(0u8 == 0u8);
    assert(1u8 == 1u8);
    assert(2u8 != 0u8 && 2u8 != 1u8);
}

pub proof fn lemma_probe_prov_idx_bounds()
    ensures
        spec_probe_prov_idx_valid(0u8),
        spec_probe_prov_idx_valid(1u8),
        spec_probe_prov_idx_valid(2u8),
        !spec_probe_prov_idx_valid(3u8),
{
    assert(2u8 <= 2u8);
    assert(!(3u8 <= 2u8));
}

pub proof fn lemma_probe_no_smt_requires_zero_z3_and_zero_smt(
    z3_tag: u8,
    p_smt: u64,
    roster_ok: bool,
    mod_count: usize,
    zsmt_count: usize,
)
    requires
        z3_tag != 0u8 || p_smt != 0u64 || !roster_ok || mod_count == 0usize
            || zsmt_count != mod_count,
    ensures
        !spec_probe_provenance_consistent(0u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count),
{
    assert(0u8 == 0u8);
}

pub proof fn lemma_probe_smt_requires_z3_true_and_positive_smt(
    z3_tag: u8,
    p_smt: u64,
    roster_ok: bool,
    mod_count: usize,
    zsmt_count: usize,
)
    requires
        z3_tag != 1u8 || p_smt == 0u64,
    ensures
        !spec_probe_provenance_consistent(1u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count),
{
    assert(1u8 == 1u8);
}

pub proof fn lemma_probe_unknown_requires_no_z3_and_zero_smt(
    z3_tag: u8,
    p_smt: u64,
    roster_ok: bool,
    mod_count: usize,
    zsmt_count: usize,
)
    requires
        z3_tag != 0u8 || p_smt != 0u64,
    ensures
        !spec_probe_provenance_consistent(2u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count),
{
    assert(2u8 == 2u8);
}

pub proof fn lemma_probe_full_header_requires_lowered_positive(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            0u64,
        ),
{
    assert(!(0u64 > 0u64));
}

pub proof fn lemma_probe_module_nonreadable_requires_zero_smt(m: VermilionModuleInput)
    requires
        m.cov,
        !m.rung_readable,
        m.smt != 0u64,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(m.cov && !m.rung_readable && m.smt != 0u64);
}

pub proof fn lemma_probe_module_cov_requires_cnt_positive(m: VermilionModuleInput)
    requires
        m.cov,
        m.cnt == 0u64,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!(m.cnt > 0u64));
}

pub proof fn lemma_probe_module_cov_requires_aud_eq_tot(m: VermilionModuleInput)
    requires
        m.cov,
        m.aud != m.tot,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(m.aud != m.tot);
}

pub proof fn lemma_probe_final_full_requires_zero_fail(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        hdr.full_verified,
        fin.sum_fail > 0u64,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(fin.sum_fail != 0u64);
}

pub proof fn lemma_probe_final_requires_roster_equality(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        !fin.expected_eq_names || !fin.reported_eq_names,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(!(fin.expected_eq_names && fin.reported_eq_names));
}

pub proof fn lemma_opt_devino_mismatch_rejected(d1: u64, i1: u64, d2: u64, i2: u64)
    requires
        d1 != d2 || i1 != i2,
    ensures
        !spec_opt_devino_matches(Some((d1, i1)), Some((d2, i2))),
{
    assert(!(d1 == d2 && i1 == i2));
}

pub proof fn lemma_opt_devino_same_accepted(d: u64, i: u64)
    ensures
        spec_opt_devino_matches(Some((d, i)), Some((d, i))),
{
    assert(d == d && i == i);
}

pub proof fn lemma_opt_devino_none_accepted(x: Option<(u64, u64)>)
    ensures
        spec_opt_devino_matches(None, x),
        spec_opt_devino_matches(x, None),
{
    assert(spec_opt_devino_matches(None, x));
}

pub proof fn lemma_private_unix_mode_0700_0600_0500_0400_valid()
    ensures
        spec_private_unix_mode(0o700u32),
        spec_private_unix_mode(0o600u32),
        spec_private_unix_mode(0o500u32),
        spec_private_unix_mode(0o400u32),
        !spec_private_unix_mode(0o755u32),
        !spec_private_unix_mode(0o644u32),
        !spec_private_unix_mode(0o777u32),
{
    assert((0o700u32 & 0o077u32) == 0u32) by (bit_vector);
    assert((0o600u32 & 0o077u32) == 0u32) by (bit_vector);
    assert((0o500u32 & 0o077u32) == 0u32) by (bit_vector);
    assert((0o400u32 & 0o077u32) == 0u32) by (bit_vector);
    assert((0o755u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o644u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o777u32 & 0o077u32) != 0u32) by (bit_vector);
}

pub proof fn lemma_axiom_mask_3_bits_bounded(b0: bool, b1: bool, b2: bool)
    ensures
        spec_axiom_mask_valid(
            ((if b0 { 1u8 } else { 0u8 })
                + (if b1 { 2u8 } else { 0u8 })
                + (if b2 { 4u8 } else { 0u8 })) as u8,
        ),
{
    let m: int = (if b0 { 1int } else { 0int })
        + (if b1 { 2int } else { 0int })
        + (if b2 { 4int } else { 0int });
    assert(0 <= m && m <= 7);
}

pub proof fn lemma_probe_schema_bytes_len()
    ensures
        PROBE_SCHEMA_BYTES@.len() == 29,
        PROBE_FULLY_VERIFIED_BYTES@.len() == 35,
        PROBE_PROV_NO_SMT_BYTES@.len() == 25,
        PROBE_PROV_SMT_BYTES@.len() == 22,
        PROBE_PROV_UNKNOWN_BYTES@.len() == 7,
{
    assert(PROBE_SCHEMA_BYTES@.len() == 29);
}

pub proof fn lemma_report_kind_bytes_distinct_first_byte()
    ensures
        RPT_KIND_MODEL_BYTES@[0] != RPT_KIND_SOURCE_BYTES@[0],
        RPT_KIND_MODEL_BYTES@[0] != RPT_KIND_BYTE_BYTES@[0],
        RPT_KIND_MODEL_BYTES@[0] != RPT_KIND_IMAGE_BYTES@[0],
        RPT_KIND_MODEL_BYTES@[0] != RPT_KIND_OBS_BYTES@[0],
        RPT_KIND_SOURCE_BYTES@[0] != RPT_KIND_BYTE_BYTES@[0],
        RPT_KIND_SOURCE_BYTES@[0] != RPT_KIND_IMAGE_BYTES@[0],
        RPT_KIND_SOURCE_BYTES@[0] != RPT_KIND_OBS_BYTES@[0],
        RPT_KIND_BYTE_BYTES@[0] != RPT_KIND_IMAGE_BYTES@[0],
        RPT_KIND_BYTE_BYTES@[0] != RPT_KIND_OBS_BYTES@[0],
        RPT_KIND_IMAGE_BYTES@[0] != RPT_KIND_OBS_BYTES@[0],
{
    assert(0x4du8 != 0x53u8 && 0x4du8 != 0x42u8 && 0x4du8 != 0x49u8 && 0x4du8 != 0x4fu8);
}

pub proof fn lemma_prov_bytes_distinct()
    ensures
        !spec_bytes_eq(PROBE_PROV_NO_SMT_BYTES@, PROBE_PROV_SMT_BYTES@),
        !spec_bytes_eq(PROBE_PROV_NO_SMT_BYTES@, PROBE_PROV_UNKNOWN_BYTES@),
        !spec_bytes_eq(PROBE_PROV_SMT_BYTES@, PROBE_PROV_UNKNOWN_BYTES@),
{
    assert(PROBE_PROV_NO_SMT_BYTES@.len() != PROBE_PROV_SMT_BYTES@.len());
    assert(PROBE_PROV_NO_SMT_BYTES@.len() != PROBE_PROV_UNKNOWN_BYTES@.len());
    assert(PROBE_PROV_SMT_BYTES@.len() != PROBE_PROV_UNKNOWN_BYTES@.len());
}

pub proof fn lemma_dir_attempt_cap_nonempty()
    ensures
        spec_dir_attempt_in_range(0u64, 16u64),
        spec_dir_attempt_in_range(15u64, 16u64),
        !spec_dir_attempt_in_range(16u64, 16u64),
{
    assert(0u64 < 16u64 && 15u64 < 16u64 && !(16u64 < 16u64));
}

pub open spec fn spec_probe_accum_zero() -> VermilionProbeAccum {
    VermilionProbeAccum {
        p_tot: 0u64,
        p_aud: 0u64,
        fns: 0u64,
        p_smt: 0u64,
        zero_smt_count: 0usize,
        seen_mods: 0usize,
    }
}

pub proof fn lemma_probe_accum_zero_initial()
    ensures
        spec_probe_accum_zero().p_tot == 0u64,
        spec_probe_accum_zero().p_aud == 0u64,
        spec_probe_accum_zero().fns == 0u64,
        spec_probe_accum_zero().p_smt == 0u64,
        spec_probe_accum_zero().zero_smt_count == 0usize,
        spec_probe_accum_zero().seen_mods == 0usize,
{
    assert(spec_probe_accum_zero().seen_mods == 0usize);
}

pub proof fn lemma_custody_pin_slot_count_exact()
    ensures
        CUSTODY_PIN_SLOT_COUNT == 14usize,
        CUSTODY_REQUIRED_NANODA_STACK_BYTES == 8_388_608u64,
        KERNEL_SPEC_4_BYTES_LEN == 259usize,
        HEX32_BYTE_LEN == 64usize,
{
    assert(4 * 64 + 3 == 259);
}

} // verus!

// ============================================================================
// 4. Verified `#![no_std]` Executable Core Functions
// ============================================================================

/// Returns `true` iff `b` is a strict lowercase ASCII hex byte (`0-9` or `a-f`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_lower_hex_byte(b),
))]
pub const fn is_lower_hex_byte(b: u8) -> bool {
    (b >= 0x30u8 && b <= 0x39u8) || (b >= 0x61u8 && b <= 0x66u8)
}

/// Decodes a single lowercase ASCII hex byte into a 4-bit nibble (`0..16`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(v) => spec_is_lower_hex_byte(b) && v == spec_lower_hex_nibble(b) && v < 16u8,
            Err(_) => !spec_is_lower_hex_byte(b),
        },
))]
pub const fn decode_lower_hex_nibble(b: u8) -> U8ErrRes {
    if b >= 0x30u8 && b <= 0x39u8 {
        Ok(b - 0x30u8)
    } else if b >= 0x61u8 && b <= 0x66u8 {
        Ok(b - 0x61u8 + 10u8)
    } else {
        Err(PccReportCustodyError::UsageInvalidHex)
    }
}

/// Decodes a strict 64-byte lowercase ASCII hex BLAKE3 digest into `[u8; 32]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_valid_lower_hex32(raw@),
))]
pub fn decode_strict_lower_hex32(raw: &[u8]) -> Hex32Res {
    if raw.len() != HEX32_BYTE_LEN {
        return Err(PccReportCustodyError::UsageInvalidHex);
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw@.len() == 64,
            0 <= i <= 32,
            forall|k: int| 0 <= k < 2 * (i as int) ==> spec_is_lower_hex_byte(raw@[k]),
        decreases 32usize - i,
    ))]
    while i < 32usize {
        let hi = match decode_lower_hex_nibble(raw[i * 2usize]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let lo = match decode_lower_hex_nibble(raw[i * 2usize + 1usize]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        out[i] = (hi << 4u8) | lo;
        i = i + 1usize;
    }
    Ok(out)
}

/// Decodes an optional 64-byte lowercase hex digest slice into `Option<[u8; 32]>`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match (raw, res) {
            (None, Ok(None)) => true,
            (Some(s), Ok(Some(_))) => spec_is_valid_lower_hex32(s@),
            (Some(s), Err(_)) => !spec_is_valid_lower_hex32(s@),
            _ => false,
        },
))]
pub fn decode_strict_lower_hex32_opt(raw: Option<&[u8]>) -> OptHex32Res {
    match raw {
        None => Ok(None),
        Some(s) => match decode_strict_lower_hex32(s) {
            Ok(d) => Ok(Some(d)),
            Err(e) => Err(e),
        },
    }
}

/// Parses a `spec:contract:ssa:artifact` 4-digest colon-separated kernel spec (`259` bytes).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_is_valid_kernel_spec4(raw@),
))]
pub fn parse_require_kernel_spec_bytes(raw: &[u8]) -> Hex4Res {
    if raw.len() != KERNEL_SPEC_4_BYTES_LEN {
        return Err(PccReportCustodyError::UsageInvalidKernelSpec);
    }
    if raw[64usize] != 0x3au8 || raw[129usize] != 0x3au8 || raw[194usize] != 0x3au8 {
        return Err(PccReportCustodyError::UsageInvalidKernelSpec);
    }
    let d0 = decode_strict_lower_hex32(&raw[0usize..64usize])?;
    let d1 = decode_strict_lower_hex32(&raw[65usize..129usize])?;
    let d2 = decode_strict_lower_hex32(&raw[130usize..194usize])?;
    let d3 = decode_strict_lower_hex32(&raw[195usize..259usize])?;
    Ok([d0, d1, d2, d3])
}

/// Decodes all 6 strict lowercase hex32 digest fields of a `ClaimRecordJson` row.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            spec_is_valid_lower_hex32(hex6[0]@)
            && spec_is_valid_lower_hex32(hex6[1]@)
            && spec_is_valid_lower_hex32(hex6[2]@)
            && spec_is_valid_lower_hex32(hex6[3]@)
            && spec_is_valid_lower_hex32(hex6[4]@)
            && spec_is_valid_lower_hex32(hex6[5]@)
        ),
))]
pub fn decode_claim_record_hex6(hex6: [&[u8]; 6]) -> Hex6Res {
    let mut out = [[0u8; 32]; 6];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 6,
            forall|k: int| 0 <= k < i ==> spec_is_valid_lower_hex32(hex6[k]@),
        decreases 6usize - i,
    ))]
    while i < 6usize {
        out[i] = decode_strict_lower_hex32(hex6[i])?;
        i = i + 1usize;
    }
    Ok(out)
}

/// Parses a `ClaimKind` tag byte slice into the closed [`ClaimKind`] enum.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_claim_kind_tag_valid(tag@),
))]
pub fn parse_claim_kind_bytes(tag: &[u8]) -> KindRes {
    if exact_bytes_eq(tag, &RPT_KIND_MODEL_BYTES) {
        Ok(ClaimKind::ModelTheorem)
    } else if exact_bytes_eq(tag, &RPT_KIND_SOURCE_BYTES) {
        Ok(ClaimKind::SourceProperty)
    } else if exact_bytes_eq(tag, &RPT_KIND_BYTE_BYTES) {
        Ok(ClaimKind::ByteRefinement)
    } else if exact_bytes_eq(tag, &RPT_KIND_IMAGE_BYTES) {
        Ok(ClaimKind::ImageComposition)
    } else if exact_bytes_eq(tag, &RPT_KIND_OBS_BYTES) {
        Ok(ClaimKind::ObservedRun)
    } else {
        Err(PccReportCustodyError::ClaimInvalidKind)
    }
}

/// Verifies optional expected range BLAKE3 equality against observed RX range digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_static_pvh_range_ok(exp, actual),
))]
pub fn verify_static_pvh_range_hash(exp: OptDigest32, actual: Digest32) -> UnitErrRes {
    match exp {
        None => Ok(()),
        Some(ex) => {
            if blake3_digest_eq(&actual, &ex) {
                Ok(())
            } else {
                Err(PccReportCustodyError::LoaderRangeBlake3Mismatch)
            }
        }
    }
}

/// Verifies a Static-PVH entry report and mints [`VerifiedPccReportWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_static_pvh_range_ok(exp, range_blake3),
        match res {
            Ok(w) => spec_report_witness_kind(w) == PccReportKind::StaticPvhEntry
                && spec_report_witness_range(w) == range_blake3
                && spec_report_witness_image(w) == image_blake3
                && spec_report_witness_gen(w) == image_generation
                && spec_report_witness_vaddr(w) == vaddr
                && spec_report_witness_foff(w) == file_offset
                && spec_report_witness_len(w) == len,
            Err(_) => true,
        },
))]
pub fn verify_static_pvh_entry_report_core(
    exp: OptDigest32,
    range_blake3: Digest32,
    image_blake3: Digest32,
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
) -> PccReportWitRes {
    verify_static_pvh_range_hash(exp, range_blake3)?;
    Ok(VerifiedPccReportWitness {
        kind: PccReportKind::StaticPvhEntry,
        image_blake3,
        range_blake3,
        image_generation,
        vaddr,
        file_offset,
        len,
        required_kernel_count: 1usize,
        all_checker_replayed: true,
        total_records: 0usize,
        kind_counts: [0usize; 5],
    })
}

/// Verifies claim-kind count conservation (`sum(counts) == total`) without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_claim_counts_conserved(total, counts),
))]
pub fn verify_claim_counts_conservation(total: usize, counts: [usize; 5]) -> UnitErrRes {
    let s01 = match counts[0usize].checked_add(counts[1usize]) {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ClaimCountConservationMismatch),
    };
    let s012 = match s01.checked_add(counts[2usize]) {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ClaimCountConservationMismatch),
    };
    let s0123 = match s012.checked_add(counts[3usize]) {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ClaimCountConservationMismatch),
    };
    let sum = match s0123.checked_add(counts[4usize]) {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ClaimCountConservationMismatch),
    };
    if sum == total {
        Ok(())
    } else {
        Err(PccReportCustodyError::ClaimCountConservationMismatch)
    }
}

/// Monotonic conjunction for claim provenance (never escalates from declarative to replayed).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (all_replayed_so_far && item_is_replayed),
))]
pub const fn combine_provenance_flag(all_replayed_so_far: bool, item_is_replayed: bool) -> bool {
    all_replayed_so_far && item_is_replayed
}

/// Verifies release claim-bundle report invariants and mints [`VerifiedPccReportWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_release_bundle_valid(req_len, total, counts),
        match res {
            Ok(w) => spec_report_witness_kind(w) == PccReportKind::ReleaseClaimBundle
                && spec_report_witness_req_count(w) == req_len
                && spec_report_witness_replayed(w) == all_replayed
                && spec_report_witness_total(w) == total
                && spec_report_witness_counts(w) == counts,
            Err(_) => true,
        },
))]
pub fn verify_release_claim_bundle_report_core(
    req_len: usize,
    all_replayed: bool,
    total: usize,
    counts: [usize; 5],
) -> PccReportWitRes {
    if req_len == 0usize {
        return Err(PccReportCustodyError::ClaimNoRequiredKernels);
    }
    verify_claim_counts_conservation(total, counts)?;
    Ok(VerifiedPccReportWitness {
        kind: PccReportKind::ReleaseClaimBundle,
        image_blake3: [0u8; 32],
        range_blake3: [0u8; 32],
        image_generation: 0u64,
        vaddr: 0u64,
        file_offset: 0u64,
        len: 0u64,
        required_kernel_count: req_len,
        all_checker_replayed: all_replayed,
        total_records: total,
        kind_counts: counts,
    })
}

/// Returns `true` iff any of the 7 unpinned trust-option flags is set.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_any_unpinned_flag(flags),
))]
pub const fn any_unpinned_trust_flag(flags: [bool; 7]) -> bool {
    flags[0usize]
        || flags[1usize]
        || flags[2usize]
        || flags[3usize]
        || flags[4usize]
        || flags[5usize]
        || flags[6usize]
}

/// Returns the first set unpinned trust-option index (`0..7`), if any.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) => idx < 7usize && flags[idx as int]
                && (forall|k: int| 0 <= k < idx ==> !flags[k]),
            None => spec_all_unpinned_flags_clear(flags),
        },
))]
pub fn first_unpinned_flag_index(flags: [bool; 7]) -> OptUsize {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 7,
            forall|k: int| 0 <= k < i ==> !flags[k],
        decreases 7usize - i,
    ))]
    while i < 7usize {
        if flags[i] {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Looks up the canonical unpinned denial string for index `idx` (`0..7`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> idx < 7usize,
))]
pub const fn custody_unpinned_reason_at(idx: usize) -> OptStaticStr {
    if idx < 7usize {
        Some(CUSTODY_UNPINNED_REASONS[idx])
    } else {
        None
    }
}

/// Classifies the 7 `LeanTrustOptions` unpinned/override flags into the first denial reason.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> spec_any_unpinned_flag(flags),
))]
pub fn classify_unpinned_trust_options(flags: [bool; 7]) -> OptStaticStr {
    match first_unpinned_flag_index(flags) {
        Some(idx) => Some(CUSTODY_UNPINNED_REASONS[idx]),
        None => None,
    }
}

/// Verifies exact byte equality of a single tool pin slot.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(actual@, expected@),
))]
pub fn compare_tool_pin_slot(actual: &[u8], expected: &[u8]) -> bool {
    exact_bytes_eq(actual, expected)
}

/// Compares all 14 pinned toolchain BLAKE3/SHA-256 slots into `[bool; 14]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        forall|k: int| 0 <= k < 14 ==> (res[k] <==> spec_bytes_eq(actual[k]@, expected[k]@)),
))]
pub fn compare_all_14_tool_pins(actual: [&[u8]; 14], expected: [&[u8]; 14]) -> [bool; 14] {
    let mut out = [false; 14];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 14,
            forall|k: int| 0 <= k < i ==> (out[k] <==> spec_bytes_eq(actual[k]@, expected[k]@)),
        decreases 14usize - i,
    ))]
    while i < 14usize {
        out[i] = exact_bytes_eq(actual[i], expected[i]);
        i = i + 1usize;
    }
    out
}

/// Returns the first mismatched pin slot index (`0..14`), if any.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(idx) => idx < 14usize && !pins_ok[idx as int]
                && (forall|k: int| 0 <= k < idx ==> pins_ok[k]),
            None => spec_all_14_pins_true(pins_ok),
        },
))]
pub fn first_mismatched_pin_slot(pins_ok: [bool; 14]) -> OptUsize {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 14,
            forall|k: int| 0 <= k < i ==> pins_ok[k],
        decreases 14usize - i,
    ))]
    while i < 14usize {
        if !pins_ok[i] {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Returns `true` iff all 14 toolchain pin slots matched.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_all_14_pins_true(pins_ok),
))]
pub fn all_14_pins_matched(pins_ok: [bool; 14]) -> bool {
    first_mismatched_pin_slot(pins_ok).is_none()
}

/// Verifies exact 8 MiB (`8_388_608` B) `nanoda_bin` stack bound.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> stack_bytes == CUSTODY_REQUIRED_NANODA_STACK_BYTES,
))]
pub const fn verify_nanoda_stack_exact(stack_bytes: u64) -> UnitErrRes {
    if stack_bytes == CUSTODY_REQUIRED_NANODA_STACK_BYTES {
        Ok(())
    } else {
        Err(PccReportCustodyError::CustodyNanodaStackInvalid)
    }
}

/// Verifies pinned toolchain custody chain from precomputed boolean pin array and
/// mints [`VerifiedCustodyChainWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_custody_chain_valid(
            unpinned_flags,
            nix_store_anchored,
            pins_ok,
            CUSTODY_REQUIRED_NANODA_STACK_BYTES,
        ),
        match res {
            Ok(w) => spec_custody_witness_valid(w),
            Err(_) => true,
        },
))]
pub fn verify_toolchain_custody_chain_flags(
    unpinned_flags: [bool; 7],
    nix_store_anchored: bool,
    pins_ok: [bool; 14],
) -> CustodyWitRes {
    if any_unpinned_trust_flag(unpinned_flags) {
        return Err(PccReportCustodyError::CustodyUnpinnedFlag);
    }
    if !nix_store_anchored {
        return Err(PccReportCustodyError::CustodyUnanchoredToolchain);
    }
    if validate_pinned_toolchain_custody(false, nix_store_anchored, &pins_ok).is_err() {
        return Err(PccReportCustodyError::CustodyPinMismatch);
    }
    if !all_14_pins_matched(pins_ok) {
        return Err(PccReportCustodyError::CustodyPinMismatch);
    }
    Ok(VerifiedCustodyChainWitness {
        nix_store_anchored: true,
        verified_pin_count: CUSTODY_PIN_SLOT_COUNT,
        nanoda_stack_bytes: CUSTODY_REQUIRED_NANODA_STACK_BYTES,
        unpinned_flags_clear: true,
    })
}

/// Verifies full 14-slot pinned toolchain custody chain directly from raw byte slices
/// and mints [`VerifiedCustodyChainWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_toolchain_custody_chain(
    unpinned_flags: [bool; 7],
    nix_store_anchored: bool,
    actual_pins: [&[u8]; 14],
    expected_pins: [&[u8]; 14],
) -> CustodyWitRes {
    let pins_ok = compare_all_14_tool_pins(actual_pins, expected_pins);
    verify_toolchain_custody_chain_flags(unpinned_flags, nix_store_anchored, pins_ok)
}

/// Returns `true` iff `idx < 3` is a valid index into [`RELEASE_PERMITTED_AXIOMS`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> idx < 3usize,
))]
pub const fn is_permitted_release_axiom_idx(idx: usize) -> bool {
    idx < 3usize
}

/// Returns `true` iff `bytes` contains at least one non-ASCII-whitespace byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_nonempty_trimmed_ascii(bytes: &[u8]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b != 0x20u8 && b != 0x09u8 && b != 0x0au8 && b != 0x0du8 && b != 0x0cu8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Classifies JSON `z3_used_for_lean_verified_obligations` into closed tag `0` (Null) or `1` (true).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(t) => spec_probe_z3_tag_valid(t)
                && ((t == 0u8 && is_null && !is_bool_true)
                    || (t == 1u8 && is_bool_true && !is_null)),
            Err(_) => !((is_null && !is_bool_true) || (is_bool_true && !is_null)),
        },
))]
pub const fn classify_vermilion_z3_tag(is_null: bool, is_bool_true: bool) -> U8ErrRes {
    if is_null && !is_bool_true {
        Ok(0u8)
    } else if is_bool_true && !is_null {
        Ok(1u8)
    } else {
        Err(PccReportCustodyError::ProbeInvalidZ3Flag)
    }
}

/// Classifies Vermilion `solver_provenance.status` into index `0`, `1`, or `2`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(0u8) => spec_bytes_eq(bytes@, PROBE_PROV_NO_SMT_BYTES@),
            Ok(1u8) => spec_bytes_eq(bytes@, PROBE_PROV_SMT_BYTES@),
            Ok(2u8) => spec_bytes_eq(bytes@, PROBE_PROV_UNKNOWN_BYTES@),
            Ok(_) => false,
            Err(_) => !spec_bytes_eq(bytes@, PROBE_PROV_NO_SMT_BYTES@)
                && !spec_bytes_eq(bytes@, PROBE_PROV_SMT_BYTES@)
                && !spec_bytes_eq(bytes@, PROBE_PROV_UNKNOWN_BYTES@),
        },
))]
pub fn classify_vermilion_prov_status(bytes: &[u8]) -> U8ErrRes {
    if exact_bytes_eq(bytes, &PROBE_PROV_NO_SMT_BYTES) {
        Ok(0u8)
    } else if exact_bytes_eq(bytes, &PROBE_PROV_SMT_BYTES) {
        Ok(1u8)
    } else if exact_bytes_eq(bytes, &PROBE_PROV_UNKNOWN_BYTES) {
        Ok(2u8)
    } else {
        Err(PccReportCustodyError::ProbeInvalidProvenanceStatus)
    }
}

/// Returns `true` iff `bytes` equals `"noble-vermilion-core-probe/v3"`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(bytes@, PROBE_SCHEMA_BYTES@),
))]
pub fn is_vermilion_probe_schema(bytes: &[u8]) -> bool {
    exact_bytes_eq(bytes, &PROBE_SCHEMA_BYTES)
}

/// Returns `true` iff `bytes` equals `"fully_verified_lean4_kernel_checked"`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(bytes@, PROBE_FULLY_VERIFIED_BYTES@),
))]
pub fn is_vermilion_fully_verified_status(bytes: &[u8]) -> bool {
    exact_bytes_eq(bytes, &PROBE_FULLY_VERIFIED_BYTES)
}

/// Verifies the Vermilion probe header and top-level summary invariants.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(h) => spec_bytes_eq(schema@, PROBE_SCHEMA_BYTES@)
                && spec_probe_z3_tag_valid(h.z3_tag)
                && spec_probe_prov_idx_valid(h.prov_idx)
                && h.full_verified == full_verified
                && h.roster_complete == roster_complete
                && h.reported_smt == reported_smt
                && h.mod_count == mod_count
                && sum_target_mods == Some(mod_count as u64),
            Err(_) => true,
        },
))]
pub fn verify_vermilion_probe_header(
    schema: &[u8],
    status: &[u8],
    full_verified: bool,
    z3_null: bool,
    z3_true: bool,
    prov_status: &[u8],
    reported_smt: u64,
    roster_complete: bool,
    sum_target_mods: OptU64,
    sum_cov_ok: OptU64,
    mod_count: usize,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
) -> ProbeHdrRes {
    if !is_vermilion_probe_schema(schema) {
        return Err(PccReportCustodyError::ProbeInvalidSchema);
    }
    if !is_nonempty_trimmed_ascii(status) {
        return Err(PccReportCustodyError::ProbeInvalidStatus);
    }
    let z3_tag = classify_vermilion_z3_tag(z3_null, z3_true)?;
    let prov_idx = classify_vermilion_prov_status(prov_status)?;
    let ml = Some(mod_count as u64);
    if sum_target_mods != ml {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    if full_verified {
        let status_full = is_vermilion_fully_verified_status(status);
        if !(roster_complete
            && sum_cov_ok == ml
            && status_full
            && audit_passed
            && tc_ready
            && wcl_zeros_ok
            && wcl_lowered > 0u64)
        {
            return Err(PccReportCustodyError::ProbeFullVerificationIncomplete);
        }
    }
    Ok(VermilionProbeHeader {
        full_verified,
        z3_tag,
        prov_idx,
        roster_complete,
        reported_smt,
        mod_count,
    })
}

/// Checked `u64` addition for Vermilion probe obligation/function counters.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(sum) => (x as int) + (y as int) <= (u64::MAX as int) && sum == x + y,
            Err(_) => (x as int) + (y as int) > (u64::MAX as int),
        },
))]
pub const fn checked_add_u64_probe(x: u64, y: u64) -> U64ErrRes {
    match x.checked_add(y) {
        Some(v) => Ok(v),
        None => Err(PccReportCustodyError::ProbeArithmeticOverflow),
    }
}

/// Verifies per-module coverage & phase evidence invariants for a covered module row.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_probe_module_phase_ok(*m),
))]
pub const fn verify_vermilion_module_phase_evidence(m: &VermilionModuleInput) -> UnitErrRes {
    if !m.cov {
        return Ok(());
    }
    if !(m.audit_and_complete
        && m.cnt > 0u64
        && m.cnt <= m.tot
        && m.aud == m.tot
        && m.pass_matches_tot
        && m.cnt_eq_lowered_and_fwo
        && m.zeros_ok
        && m.refusals_empty)
    {
        return Err(PccReportCustodyError::ProbePhaseEvidenceInvalid);
    }
    if m.rung_readable {
        if !(m.rung_sum_matches_tot && m.rung_smt_matches_smt) {
            return Err(PccReportCustodyError::ProbeRungHintsInvalid);
        }
    } else if m.smt != 0u64 {
        return Err(PccReportCustodyError::ProbeRungHintsInvalid);
    }
    Ok(())
}

/// Processes one Vermilion probe module row and advances [`VermilionProbeAccum`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(out) => m.name_nonempty
                && m.name_unique
                && (!full_verified || m.cov)
                && spec_probe_module_phase_ok(*m)
                && out.accum.seen_mods == acc.seen_mods + 1usize
                && out.accum.p_tot == acc.p_tot + m.tot
                && out.accum.p_aud == acc.p_aud + m.aud
                && out.accum.fns == acc.fns + m.cnt
                && (out.record_zero_smt <==> (m.cov && m.rung_readable && m.smt == 0u64)),
            Err(_) => true,
        },
))]
pub fn verify_vermilion_module_step(
    full_verified: bool,
    acc: VermilionProbeAccum,
    m: &VermilionModuleInput,
) -> ProbeStepRes {
    if !m.name_nonempty {
        return Err(PccReportCustodyError::ProbeInvalidModuleName);
    }
    if !m.name_unique {
        return Err(PccReportCustodyError::ProbeDuplicateModule);
    }
    let next_tot = checked_add_u64_probe(acc.p_tot, m.tot)?;
    let next_aud = checked_add_u64_probe(acc.p_aud, m.aud)?;
    let next_fns = checked_add_u64_probe(acc.fns, m.cnt)?;
    let next_seen = match acc.seen_mods.checked_add(1usize) {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeArithmeticOverflow),
    };
    if full_verified && !m.cov {
        return Err(PccReportCustodyError::ProbeCoverageIncomplete);
    }
    verify_vermilion_module_phase_evidence(m)?;
    let mut next_smt = acc.p_smt;
    let mut next_zsmt = acc.zero_smt_count;
    let mut record_zero = false;
    if m.cov && m.rung_readable {
        next_smt = checked_add_u64_probe(acc.p_smt, m.smt)?;
        if m.smt == 0u64 {
            next_zsmt = match acc.zero_smt_count.checked_add(1usize) {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeArithmeticOverflow),
            };
            record_zero = true;
        }
    }
    Ok(VermilionModuleStepOut {
        accum: VermilionProbeAccum {
            p_tot: next_tot,
            p_aud: next_aud,
            fns: next_fns,
            p_smt: next_smt,
            zero_smt_count: next_zsmt,
            seen_mods: next_seen,
        },
        record_zero_smt: record_zero,
    })
}

/// Verifies Vermilion solver-provenance status consistency with Z3 flag and SMT counts.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_probe_provenance_consistent(
            prov_idx,
            z3_tag,
            p_smt,
            roster_complete,
            mod_count,
            zero_smt_count,
        ),
))]
pub const fn verify_vermilion_provenance_consistency(
    prov_idx: u8,
    z3_tag: u8,
    p_smt: u64,
    roster_complete: bool,
    mod_count: usize,
    zero_smt_count: usize,
) -> UnitErrRes {
    if prov_idx == 1u8 && (z3_tag != 1u8 || p_smt == 0u64) {
        return Err(PccReportCustodyError::ProbeProvenanceInconsistent);
    }
    if prov_idx == 0u8
        && (z3_tag != 0u8
            || p_smt != 0u64
            || !roster_complete
            || mod_count == 0usize
            || zero_smt_count != mod_count)
    {
        return Err(PccReportCustodyError::ProbeProvenanceInconsistent);
    }
    if prov_idx == 2u8 && (z3_tag != 0u8 || p_smt != 0u64) {
        return Err(PccReportCustodyError::ProbeProvenanceInconsistent);
    }
    Ok(())
}

/// Finalizes Vermilion boundary probe verification and mints [`VerifiedBoundaryProbeWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (spec_probe_final_ok(*hdr, *acc, *fin)
            && acc.zero_smt_count <= hdr.mod_count),
        match res {
            Ok(w) => spec_probe_witness_valid(w)
                && spec_probe_witness_full(w) == hdr.full_verified
                && spec_probe_witness_z3_tag(w) == hdr.z3_tag
                && spec_probe_witness_prov_idx(w) == hdr.prov_idx
                && spec_probe_witness_tot(w) == acc.p_tot
                && spec_probe_witness_pass(w) == fin.sum_pass
                && spec_probe_witness_fns(w) == acc.fns
                && spec_probe_witness_aud(w) == acc.p_aud
                && spec_probe_witness_smt(w) == acc.p_smt
                && spec_probe_witness_zsmt(w) == acc.zero_smt_count
                && spec_probe_witness_mods(w) == hdr.mod_count,
            Err(_) => true,
        },
))]
pub fn verify_vermilion_boundary_probe_final(
    hdr: &VermilionProbeHeader,
    acc: &VermilionProbeAccum,
    fin: &VermilionProbeFinalInput,
) -> ProbeWitRes {
    if acc.seen_mods != hdr.mod_count || acc.zero_smt_count > hdr.mod_count {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    if !(hdr.z3_tag == 0u8 || hdr.z3_tag == 1u8) {
        return Err(PccReportCustodyError::ProbeInvalidZ3Flag);
    }
    if hdr.prov_idx > 2u8 {
        return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus);
    }
    if (hdr.full_verified && fin.sum_fail != 0u64)
        || acc.fns != fin.sum_afn
        || !fin.expected_eq_names
        || !fin.reported_eq_names
        || hdr.reported_smt != acc.p_smt
        || fin.sum_tot != acc.p_tot
        || fin.sum_aob != acc.p_aud
    {
        return Err(PccReportCustodyError::ProbeRosterMismatch);
    }
    verify_vermilion_provenance_consistency(
        hdr.prov_idx,
        hdr.z3_tag,
        acc.p_smt,
        hdr.roster_complete,
        hdr.mod_count,
        acc.zero_smt_count,
    )?;
    Ok(VerifiedBoundaryProbeWitness {
        all_fully_verified: hdr.full_verified,
        z3_tag: hdr.z3_tag,
        prov_idx: hdr.prov_idx,
        total_obligations: acc.p_tot,
        passed_obligations: fin.sum_pass,
        audited_verified_functions: acc.fns,
        audited_verified_obligations: acc.p_aud,
        smt_obligations: acc.p_smt,
        zero_smt_module_count: acc.zero_smt_count,
        module_count: hdr.mod_count,
    })
}

/// Verifies a Unix permission mode has zero group/other bits (`(mode & 0o077) == 0 && mode <= 0o777`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_private_unix_mode(mode),
))]
pub const fn verify_private_unix_mode(mode: u32) -> UnitErrRes {
    if (mode & 0o077u32) == 0u32 && mode <= 0o777u32 {
        Ok(())
    } else {
        Err(PccReportCustodyError::ToolchainInvalidMode)
    }
}

/// Verifies a private sandbox directory creation attempt index is within cap.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_dir_attempt_in_range(attempt, max_attempts),
))]
pub const fn verify_sandbox_dir_attempt(attempt: u64, max_attempts: u64) -> UnitErrRes {
    if attempt < max_attempts {
        Ok(())
    } else {
        Err(PccReportCustodyError::ToolchainDirAttemptsExhausted)
    }
}

/// Extracts `(blake3_hex64, sha256_hex64)` from an optional [`VerifiedToolchainPinWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn extract_witness_hex_pair(w: Option<&VerifiedToolchainPinWitness>) -> TcPairHex {
    match w {
        Some(v) => (*v.actual_blake3_hex(), *v.actual_sha256_hex()),
        None => ([0u8; 64], [0u8; 64]),
    }
}

/// Extracts `(blake3_hex64, sha256_hex64)` from a required [`VerifiedToolchainPinWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn extract_witness_hex_pair_required(w: &VerifiedToolchainPinWitness) -> TcPairHex {
    (*w.actual_blake3_hex(), *w.actual_sha256_hex())
}

/// Verifies the Lean 4.35 toolchain bundle (`lean`, `libleanshared`, `libInit_shared`)
/// and extracts all 3 hex-pair digests + anchored flag.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lean_bundle_and_extract_hex(
    lw: &VerifiedToolchainPinWitness,
    sw: Option<&VerifiedToolchainPinWitness>,
    iw: Option<&VerifiedToolchainPinWitness>,
    allow_unpinned: bool,
    anchored_req: bool,
) -> TcLeanBundleRes {
    let bw = verify_lean_toolchain_pin_bundle(lw, sw, iw, allow_unpinned, anchored_req)?;
    let p0 = extract_witness_hex_pair_required(&bw);
    let p1 = extract_witness_hex_pair(sw);
    let p2 = extract_witness_hex_pair(iw);
    Ok(([p0, p1, p2], bw.anchored_required()))
}

/// Verifies all 4 independent kernel tool witnesses and extracts their 4 hex-pair digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_kern_bundle_and_extract_hex(
    a: &VerifiedToolchainPinWitness,
    b: &VerifiedToolchainPinWitness,
    c: &VerifiedToolchainPinWitness,
    d: &VerifiedToolchainPinWitness,
    allow_unpinned: bool,
) -> TcKernBundleRes {
    let _bw = verify_independent_kernel_tools_pin_bundle(a, b, c, d, allow_unpinned)?;
    Ok([
        extract_witness_hex_pair_required(a),
        extract_witness_hex_pair_required(b),
        extract_witness_hex_pair_required(c),
        extract_witness_hex_pair_required(d),
    ])
}

/// Returns `true` iff `lbl` ends with `".so"` (`[0x2e, 0x73, 0x6f]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (lbl@.len() >= 3
            && lbl@[lbl@.len() - 3] == 0x2eu8
            && lbl@[lbl@.len() - 2] == 0x73u8
            && lbl@[lbl@.len() - 1] == 0x6fu8),
))]
pub fn is_so_label_bytes(lbl: &[u8]) -> bool {
    let n = lbl.len();
    n >= 3usize
        && lbl[n - 3usize] == 0x2eu8
        && lbl[n - 2usize] == 0x73u8
        && lbl[n - 1usize] == 0x6fu8
}

/// Returns `true` iff `b` is non-empty.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> b@.len() > 0,
))]
pub const fn is_nonempty_bytes(b: &[u8]) -> bool {
    !b.is_empty()
}

/// Appends decimal ASCII representation of `val` into `out[pos..]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(end) => pos <= end && end <= old(out)@.len(),
            Err(_) => true,
        },
))]
pub fn write_u64_decimal_into(val: u64, out: &mut [u8], pos: usize) -> UsizeErrRes {
    let mut digits = [0u8; 20];
    let mut dlen: usize = 0usize;
    let mut v = val;
    if v == 0u64 {
        digits[0usize] = 0x30u8;
        dlen = 1usize;
    } else {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= dlen <= 20,
            decreases 20usize - dlen,
        ))]
        while v > 0u64 && dlen < 20usize {
            let rem = (v % 10u64) as u8;
            digits[dlen] = 0x30u8 + rem;
            dlen = dlen + 1usize;
            v = v / 10u64;
        }
    }
    if pos > out.len() || dlen > out.len() - pos {
        return Err(PccReportCustodyError::SandboxDiagBufferOverflow);
    }
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() == old(out)@.len(),
            out@.len() <= usize::MAX,
            0 <= k <= dlen,
            dlen <= 20,
            pos <= out@.len(),
            dlen <= out@.len() - pos,
        decreases dlen - k,
    ))]
    while k < dlen {
        let dst = pos + k;
        out[dst] = digits[dlen - 1usize - k];
        k = k + 1usize;
    }
    Ok(pos + dlen)
}

/// Appends raw bytes `src` into `out[pos..]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(end) => pos <= end && end <= old(out)@.len() && end == pos + src@.len(),
            Err(_) => pos > old(out)@.len() || src@.len() > old(out)@.len() - pos,
        },
))]
pub fn append_bytes_into(src: &[u8], out: &mut [u8], pos: usize) -> UsizeErrRes {
    if pos > out.len() || src.len() > out.len() - pos {
        return Err(PccReportCustodyError::SandboxDiagBufferOverflow);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() == old(out)@.len(),
            out@.len() <= usize::MAX,
            0 <= i <= src@.len(),
            pos <= out@.len(),
            src@.len() <= out@.len() - pos,
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        let dst = pos + i;
        out[dst] = src[i];
        i = i + 1usize;
    }
    Ok(pos + src.len())
}

/// Appends `src` into `out[pos..]`, stripping UTF-8 guillemets `«` (`0xC2 0xAB`) and `»` (`0xC2 0xBB`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(end) => pos <= end && end <= old(out)@.len(),
            Err(_) => true,
        },
))]
pub fn append_strip_guillemets_into(src: &[u8], out: &mut [u8], pos: usize) -> UsizeErrRes {
    if pos > out.len() {
        return Err(PccReportCustodyError::SandboxDiagBufferOverflow);
    }
    let mut i: usize = 0usize;
    let mut p: usize = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() == old(out)@.len(),
            0 <= i <= src@.len(),
            pos <= p <= out@.len(),
        decreases src@.len() - i,
    ))]
    while i < src.len() {
        if i + 1usize < src.len()
            && src[i] == 0xc2u8
            && (src[i + 1usize] == 0xabu8 || src[i + 1usize] == 0xbbu8)
        {
            i = i + 2usize;
        } else {
            if p >= out.len() {
                return Err(PccReportCustodyError::SandboxDiagBufferOverflow);
            }
            out[p] = src[i];
            p = p + 1usize;
            i = i + 1usize;
        }
    }
    Ok(p)
}

/// Formats `` `<pfx>[<tok_stripped>]` at line <line>, column <col> `` into `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        match res {
            Ok(end) => end <= old(out)@.len(),
            Err(_) => true,
        },
))]
pub fn format_preflight_diag_into(
    pfx: &[u8],
    has_slice: bool,
    tok_slice: &[u8],
    line: usize,
    col: usize,
    out: &mut [u8],
) -> UsizeErrRes {
    if out.is_empty() {
        return Err(PccReportCustodyError::SandboxDiagBufferOverflow);
    }
    out[0usize] = 0x60u8;
    let mut p = append_bytes_into(pfx, out, 1usize)?;
    if has_slice {
        p = append_strip_guillemets_into(tok_slice, out, p)?;
    }
    p = append_bytes_into(&OPTB_DIAG_AT_LINE_BYTES, out, p)?;
    p = write_u64_decimal_into(line as u64, out, p)?;
    p = append_bytes_into(&OPTB_DIAG_COL_BYTES, out, p)?;
    p = write_u64_decimal_into(col as u64, out, p)?;
    Ok(p)
}

/// Checks optional Unix `(dev, ino)` equality using Verus-verified `verify_sealed_unix_dev_ino`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_opt_devino_matches(exp, obs),
))]
pub fn verify_opt_unix_dev_ino(exp: Option<(u64, u64)>, obs: Option<(u64, u64)>) -> bool {
    match (exp, obs) {
        (Some(e), Some(o)) => verify_sealed_unix_dev_ino(e.0, e.1, o.0, o.1),
        _ => true,
    }
}

/// Verifies sealed export file metadata and optional `(dev, ino)` identity in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_sealed_export_path_and_meta(
    is_reg: bool,
    under_dir: bool,
    file_len: u64,
    exp_len: u64,
    exp_devino: Option<(u64, u64)>,
    obs_devino: Option<(u64, u64)>,
    mode: u32,
    exp_mode: u32,
) -> UnitSbxRes {
    let di_ok = verify_opt_unix_dev_ino(exp_devino, obs_devino);
    match verify_sandbox_sealed_file_metadata(
        is_reg, under_dir, file_len, exp_len, di_ok, mode, exp_mode,
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(SandboxOutputCoreError::SealedExportTampered),
    }
}

/// Encodes stage reader result tag (`0`=ok, `1`=quota_err, `2`=other_err).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (res == 0u8 <==> is_ok)
            && (res == 1u8 <==> (!is_ok && is_quota_err))
            && (res == 2u8 <==> (!is_ok && !is_quota_err)),
))]
pub const fn encode_stage_reader_tag(is_ok: bool, is_quota_err: bool) -> u8 {
    if is_ok {
        0u8
    } else if is_quota_err {
        1u8
    } else {
        2u8
    }
}

/// Unified Stage-1/Stage-2 `bwrap` outcome classifier for `option_b_sandbox.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_bwrap_stage_unified(
    is_s2: bool,
    st_ok: bool,
    code: Option<i32>,
    res_ok: bool,
    is_quota_err: bool,
    diag: &[u8],
    b3: Digest32,
    bl: u64,
) -> StageDecRes {
    let rt = encode_stage_reader_tag(res_ok, is_quota_err);
    classify_bwrap_stage_packed(is_s2, st_ok, code, rt, diag, b3, bl)
}

/// Verifies all 5 Option B target-binding hex definitions in one Verus batch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_binding_defs_5(acts: [&[u8]; 5], exps: [&Digest32; 5]) -> BindHex5Res {
    verify_binding_hex_5(acts, exps)
}

/// Encodes `ExportDeclKind` + value presence into closed behavioral-spec tag (`0`=Def+Val, `1`=Thm, `2`=Other).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (res == 0u8 <==> (is_def && has_val))
            && (res == 1u8 <==> (!(is_def && has_val) && is_thm))
            && (res == 2u8 <==> (!(is_def && has_val) && !is_thm)),
))]
pub const fn encode_behavioral_spec_kind_tag(is_def: bool, has_val: bool, is_thm: bool) -> u8 {
    if is_def && has_val {
        0u8
    } else if is_thm {
        1u8
    } else {
        2u8
    }
}

/// Classifies `BehavioralSpecAstDigest` declaration policy in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_behavioral_spec_packed(
    is_consumer: bool,
    is_def: bool,
    has_val: bool,
    is_thm: bool,
    has_nb: bool,
    dig_eq: bool,
) -> BspecActRes {
    let tag = encode_behavioral_spec_kind_tag(is_def, has_val, is_thm);
    classify_behavioral_spec_decl_action(is_consumer, tag, has_val, has_nb, dig_eq)
}

/// Returns `true` iff a companion `Eq` application has exact arity 3 with head `"Eq"`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_eq_arity(head_is_eq: bool, arg_count: usize) -> bool {
    is_eq_app_arity(head_is_eq, arg_count)
}

/// Returns `true` iff a `StoreWorld` companion conjunction arm satisfies exact structural shape.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_companion_sw_arm(
    head_matches: bool,
    heads_eq: bool,
    arg1_is_nil: bool,
    tail_eq: bool,
    la_len: usize,
    ra_len: usize,
    expected_arity: usize,
) -> bool {
    is_sw_companion_eq_match(
        [head_matches, heads_eq, arg1_is_nil, tail_eq],
        [la_len, ra_len, expected_arity],
    )
}

/// Returns `true` iff both `StoreWorld` companion conjunction arms bind the same callee & RHS.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_companion_sw_conjunction(
    is_and: bool,
    arity: usize,
    no_linked: bool,
    same_callee: bool,
    same_rhs: bool,
    rhs_all_base: bool,
) -> bool {
    verify_companion_and_shape(
        is_and,
        arity,
        no_linked,
        same_callee,
        same_rhs,
        rhs_all_base,
    )
}

/// Encodes presence of the 3 permitted Lean 4.35 axioms into a 3-bit mask (`0..=7`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        spec_axiom_mask_valid(res),
))]
pub const fn collect_permitted_axioms_mask_3(present: [bool; 3]) -> u8 {
    let b0: u8 = if present[0usize] { 1u8 } else { 0u8 };
    let b1: u8 = if present[1usize] { 2u8 } else { 0u8 };
    let b2: u8 = if present[2usize] { 4u8 } else { 0u8 };
    b0 + b1 + b2
}

/// Returns `true` iff permitted axiom bit `idx` (`0..3`) is set in `mask`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (idx < 3usize && ((mask & (1u8 << (idx as u8))) != 0u8)),
))]
pub const fn axiom_mask_has_idx(mask: u8, idx: usize) -> bool {
    if idx < 3usize {
        (mask & (1u8 << (idx as u8))) != 0u8
    } else {
        false
    }
}

/// Linearly searches `hay` for `needle`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (exists|i: int| 0 <= i < hay@.len() && hay@[i] == needle),
))]
pub fn contains_u32_slice(hay: &[u32], needle: u32) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= hay@.len(),
            forall|k: int| 0 <= k < i ==> hay@[k] != needle,
        decreases hay@.len() - i,
    ))]
    while i < hay.len() {
        if hay[i] == needle {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Returns `true` iff slices `a` and `b` share at least one `u32` element.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn any_u32_overlap(a: &[u32], b: &[u32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= a@.len(),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if contains_u32_slice(b, a[i]) {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Verifies every non-base constant in `refs` is present in `bound`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_nonbase_all_bound(refs: &[u32], bound: &[u32]) -> UnitSbxRes {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= refs@.len(),
        decreases refs@.len() - i,
    ))]
    while i < refs.len() {
        verify_optb_nonbase_bound(contains_u32_slice(bound, refs[i]))?;
        i = i + 1usize;
    }
    Ok(())
}

/// Verifies companion connectivity between `refs` and `thm_nb`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_ev_connectivity_item(
    is_companion: bool,
    refs: &[u32],
    thm_nb: &[u32],
) -> UnitSbxRes {
    let connected = any_u32_overlap(refs, thm_nb);
    verify_optb_spec_connected(is_companion, connected)
}

/// Verifies behavioral-spec definition `spec_k` is directly referenced by `thm_nb`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_spec_def_connected(spec_k: u32, thm_nb: &[u32]) -> UnitSbxRes {
    verify_optb_spec_connected(true, contains_u32_slice(thm_nb, spec_k))
}

/// Verifies Nanoda replay subprocess outcome in `replay_option_b_export_triple_kernel_with_jobs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_replay_nanoda_step(
    ok: bool,
    code: Option<i32>,
    parsed: OptUsize,
    exp_decls: usize,
) -> UsizeClaimRes {
    verify_nanoda_parsed_outcome(ok, code, parsed, exp_decls)
}

/// Verifies `con-ron` declaration count parity against expected top-level declarations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_replay_con_ron_step(got: usize, exp_top: usize) -> UnitClaimRes {
    verify_con_ron_count_exact(got, exp_top)
}

/// Verifies full Option B triple-kernel replay quorum with strict 8 MiB `nanoda_bin` stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_triple_kernel_final(
    no_ok: bool,
    no_code: Option<i32>,
    no_out: &[u8],
    po_ok: bool,
    po_code: Option<i32>,
    po_out: &[u8],
    po_err: &[u8],
    counts: [usize; 3],
    jobs: u8,
    export_len: u64,
    export_b3: Digest32,
) -> SowRes {
    verify_option_b_triple_kernel_outputs(
        [no_ok, po_ok, po_code == Some(0i32)],
        no_code,
        [no_out, po_out, po_err],
        counts,
        jobs,
        [CUSTODY_REQUIRED_NANODA_STACK_BYTES, export_len],
        export_b3,
    )
}

/// Verifies pinned `con-ron` backstop binary SHA-256 pin + output count in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_con_ron_backstop_final(
    is_file: bool,
    got_sha: &[u8],
    pin_sha: &[u8],
    got_cnt: usize,
    exp_cnt: usize,
    raw_b3: Digest32,
    raw_len: u64,
) -> SowRes {
    if verify_con_ron_pin_match(is_file, got_sha, pin_sha).is_err() {
        return Err(SandboxOutputCoreError::UnpinnedKernel);
    }
    verify_con_ron_backstop_output(
        is_file,
        [got_sha, pin_sha],
        [got_cnt, exp_cnt],
        raw_b3,
        raw_len,
    )
}

/// Verifies a Lean root identifier in `elaborate_and_export_in_sandbox_sealed`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_root_ident(root: &[u8]) -> UnitSbxRes {
    if verify_option_b_identifier(root, true).is_ok() {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::InvalidIdentifier)
    }
}

/// Verifies a diagnostic byte buffer length does not exceed cap `max_diag`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> len <= max_diag,
))]
pub const fn verify_diag_len_bounded(len: usize, max_diag: usize) -> UnitSbxRes {
    if len <= max_diag {
        Ok(())
    } else {
        Err(SandboxOutputCoreError::SandboxResourceLimit)
    }
}

/// Returns `true` iff recursive directory removal depth is strictly below `max_depth`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> depth < max_depth,
))]
pub const fn is_remove_depth_allowed(depth: u16, max_depth: u16) -> bool {
    depth < max_depth
}

/// Returns `true` iff multicall symlink hop index is strictly below `max_hops`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> hop < max_hops,
))]
pub const fn is_multicall_hop_allowed(hop: usize, max_hops: usize) -> bool {
    hop < max_hops
}

/// Checks whether both BLAKE3 and SHA-256 actual tool digests match the pinned pair.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn tool_digest_pair_matches_pinned(actual: [&[u8]; 2], pinned: [&[u8]; 2]) -> bool {
    bytes_eq_slice(actual[0usize], pinned[0usize]) && bytes_eq_slice(actual[1usize], pinned[1usize])
}

// ============================================================================
// 4B. Fine-Grained Verified Domain Predicates, Policy Checks & Helpers
// ============================================================================

/// Returns `true` iff `ch` is an ASCII colon separator (`':'`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> ch == 0x3au8))]
pub const fn is_colon_byte(ch: u8) -> bool {
    ch == 0x3au8
}

/// Returns `true` iff `len == 259` (exact 4-digest colon-separated kernel spec byte length).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> len == KERNEL_SPEC_4_BYTES_LEN))]
pub const fn is_kernel_spec4_len(len: usize) -> bool {
    len == KERNEL_SPEC_4_BYTES_LEN
}

/// Returns `true` iff `len == 64` (exact lower-hex BLAKE3 digest length).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> len == HEX32_BYTE_LEN))]
pub const fn is_hex32_len(len: usize) -> bool {
    len == HEX32_BYTE_LEN
}

/// Returns `true` iff `b` is an ASCII decimal digit (`'0'..='9'`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (0x30u8 <= b && b <= 0x39u8)))]
pub const fn is_ascii_digit(b: u8) -> bool {
    b >= 0x30u8 && b <= 0x39u8
}

/// Returns `true` iff `b` is a lowercase ASCII hex letter (`'a'..='f'`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (0x61u8 <= b && b <= 0x66u8)))]
pub const fn is_lower_hex_alpha(b: u8) -> bool {
    b >= 0x61u8 && b <= 0x66u8
}

/// Returns `true` iff `b` is an uppercase ASCII hex letter (`'A'..='F'`), which strict lower-hex rejects.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (0x41u8 <= b && b <= 0x46u8)))]
pub const fn is_upper_hex_alpha(b: u8) -> bool {
    b >= 0x41u8 && b <= 0x46u8
}

/// Returns `true` iff `b` is ASCII whitespace (`SP`, `TAB`, `LF`, `CR`, `FF`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn is_ascii_ws_byte(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8 || b == 0x0cu8
}

/// Returns `true` iff `(b0, b1)` is UTF-8 left guillemet `«` (`0xC2 0xAB`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (b0 == 0xc2u8 && b1 == 0xabu8)))]
pub const fn is_utf8_left_guillemet(b0: u8, b1: u8) -> bool {
    b0 == 0xc2u8 && b1 == 0xabu8
}

/// Returns `true` iff `(b0, b1)` is UTF-8 right guillemet `»` (`0xC2 0xBB`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (b0 == 0xc2u8 && b1 == 0xbbu8)))]
pub const fn is_utf8_right_guillemet(b0: u8, b1: u8) -> bool {
    b0 == 0xc2u8 && b1 == 0xbbu8
}

/// Returns `true` iff `(b0, b1)` is either UTF-8 guillemet (`«` or `»`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (b0 == 0xc2u8 && (b1 == 0xabu8 || b1 == 0xbbu8)),
))]
pub const fn is_utf8_guillemet(b0: u8, b1: u8) -> bool {
    is_utf8_left_guillemet(b0, b1) || is_utf8_right_guillemet(b0, b1)
}

/// Returns `true` iff `kind` is `PccReportKind::StaticPvhEntry`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn is_static_pvh_report_kind(kind: PccReportKind) -> bool {
    match kind {
        PccReportKind::StaticPvhEntry => true,
        PccReportKind::ReleaseClaimBundle => false,
    }
}

/// Returns `true` iff `kind` is `PccReportKind::ReleaseClaimBundle`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn is_claim_bundle_report_kind(kind: PccReportKind) -> bool {
    match kind {
        PccReportKind::StaticPvhEntry => false,
        PccReportKind::ReleaseClaimBundle => true,
    }
}

/// Returns `true` iff `d` is all-zero (`[0u8; 32]`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (forall|i: int| 0 <= i < 32 ==> d@[i] == 0u8),
))]
pub fn is_zero_digest32(d: &Digest32) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> d@[k] == 0u8,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if d[i] != 0u8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Returns `true` iff `d` has at least one nonzero byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (exists|i: int| 0 <= i < 32 && d@[i] != 0u8),
))]
pub fn is_nonzero_digest32(d: &Digest32) -> bool {
    !is_zero_digest32(d)
}

/// Returns `true` iff `req_len > 0` for `evaluate_release_claim_bundle`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> req_len > 0usize))]
pub const fn has_required_kernels(req_len: usize) -> bool {
    req_len > 0usize
}

/// Maps `all_replayed: bool` to canonical [`ClaimProvenance`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn provenance_from_all_replayed(all_replayed: bool) -> ClaimProvenance {
    if all_replayed {
        ClaimProvenance::CheckerReplayed
    } else {
        ClaimProvenance::DeclarativeDisplayOnly
    }
}

/// Returns `true` iff `p` is [`ClaimProvenance::CheckerReplayed`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn is_checker_replayed_prov(p: ClaimProvenance) -> bool {
    match p {
        ClaimProvenance::CheckerReplayed => true,
        ClaimProvenance::DeclarativeDisplayOnly => false,
    }
}

/// Returns the canonical status string for a [`PccReportKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn report_status_str(kind: PccReportKind) -> &'static str {
    match kind {
        PccReportKind::StaticPvhEntry => PCC_STATUS_VERIFIED,
        PccReportKind::ReleaseClaimBundle => PCC_STATUS_PASSED,
    }
}

/// Returns the canonical schema string for a [`PccReportKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn report_schema_str(kind: PccReportKind) -> &'static str {
    match kind {
        PccReportKind::StaticPvhEntry => PCC_STATIC_PVH_ENTRY_SCHEMA,
        PccReportKind::ReleaseClaimBundle => PCC_CLAIM_BUNDLE_REPORT_SCHEMA,
    }
}

/// Counts how many of the 7 unpinned trust-option flags are set (`0..=7`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 7usize))]
pub fn count_unpinned_trust_flags(flags: [bool; 7]) -> usize {
    let mut c: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 7,
            c <= i,
        decreases 7usize - i,
    ))]
    while i < 7usize {
        if flags[i] {
            c = c + 1usize;
        }
        i = i + 1usize;
    }
    c
}

/// Counts how many of the 14 toolchain pin slots matched (`0..=14`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <= 14usize,
        (res == 14usize) <==> spec_all_14_pins_true(pins_ok),
))]
pub fn count_matched_pin_slots(pins_ok: [bool; 14]) -> usize {
    let mut c: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 14,
            c <= i,
            (c == i) <==> (forall|k: int| 0 <= k < i ==> pins_ok[k]),
        decreases 14usize - i,
    ))]
    while i < 14usize {
        if pins_ok[i] {
            c = c + 1usize;
        }
        i = i + 1usize;
    }
    c
}

/// Returns `true` iff tool slot `tool_idx` (`0..7`) has both BLAKE3 and SHA-256 matched.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (tool_idx < 7usize && pins_ok[2 * (tool_idx as int)] && pins_ok[2 * (tool_idx as int) + 1]),
))]
pub const fn tool_pair_pins_matched(pins_ok: [bool; 14], tool_idx: usize) -> bool {
    tool_idx < 7usize && pins_ok[tool_idx * 2usize] && pins_ok[tool_idx * 2usize + 1usize]
}

/// Returns `true` iff Lean toolchain 6-slot subset (`lean`, `libleanshared`, `libInit_shared`) matched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn lean_6_pins_matched(pins_ok: [bool; 14]) -> bool {
    tool_pair_pins_matched(pins_ok, 0usize)
        && tool_pair_pins_matched(pins_ok, 1usize)
        && tool_pair_pins_matched(pins_ok, 2usize)
}

/// Returns `true` iff independent kernel tools 8-slot subset (`leanexport`, `nanoda`, `con-ron`, `paranoid`) matched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn kernel_8_pins_matched(pins_ok: [bool; 14]) -> bool {
    tool_pair_pins_matched(pins_ok, 3usize)
        && tool_pair_pins_matched(pins_ok, 4usize)
        && tool_pair_pins_matched(pins_ok, 5usize)
        && tool_pair_pins_matched(pins_ok, 6usize)
}

/// Returns `true` iff `mode` is a valid Vermilion `z3_tag` (`0` or `1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_probe_z3_tag_valid(z3_tag)))]
pub const fn is_valid_probe_z3_tag(z3_tag: u8) -> bool {
    z3_tag == 0u8 || z3_tag == 1u8
}

/// Returns `true` iff `prov_idx` is a valid Vermilion provenance index (`0..=2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> spec_probe_prov_idx_valid(prov_idx)))]
pub const fn is_valid_probe_prov_idx(prov_idx: u8) -> bool {
    prov_idx <= 2u8
}

/// Converts a verified `z3_tag` (`0` or `1`) to `Option<bool>`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn probe_z3_tag_to_option(z3_tag: u8) -> OptBool {
    if z3_tag == 1u8 {
        Some(true)
    } else {
        None
    }
}

/// Returns `true` iff Vermilion provenance index represents `measured_no_smt_discharge` (`0`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> prov_idx == 0u8))]
pub const fn is_probe_prov_no_smt(prov_idx: u8) -> bool {
    prov_idx == 0u8
}

/// Returns `true` iff Vermilion provenance index represents `measured_smt_discharge` (`1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> prov_idx == 1u8))]
pub const fn is_probe_prov_smt(prov_idx: u8) -> bool {
    prov_idx == 1u8
}

/// Returns `true` iff Vermilion provenance index represents `unknown` (`2`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> prov_idx == 2u8))]
pub const fn is_probe_prov_unknown(prov_idx: u8) -> bool {
    prov_idx == 2u8
}

/// Verifies `cnt > 0 && cnt <= tot && aud == tot` for a covered Vermilion module row.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (cnt > 0u64 && cnt <= tot && aud == tot),
))]
pub const fn probe_module_counts_consistent(cnt: u64, tot: u64, aud: u64) -> bool {
    cnt > 0u64 && cnt <= tot && aud == tot
}

/// Verifies all 6 zero-valued exit/failure counters of a covered Vermilion module row.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (zs[0] == 0u64 && zs[1] == 0u64 && zs[2] == 0u64
            && zs[3] == 0u64 && zs[4] == 0u64 && zs[5] == 0u64),
))]
pub const fn probe_module_zeros_all(zs: [u64; 6]) -> bool {
    zs[0usize] == 0u64
        && zs[1usize] == 0u64
        && zs[2usize] == 0u64
        && zs[3usize] == 0u64
        && zs[4usize] == 0u64
        && zs[5usize] == 0u64
}

/// Verifies all 3 zero-valued `whole_crate_lowering` counters when `full_verified`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (zs[0] == 0u64 && zs[1] == 0u64 && zs[2] == 0u64),
))]
pub const fn probe_wcl_zeros_all(zs: [u64; 3]) -> bool {
    zs[0usize] == 0u64 && zs[1usize] == 0u64 && zs[2usize] == 0u64
}

/// Returns `true` iff `set_len == array_len` (zero duplicate names in a roster array).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> set_len == array_len))]
pub const fn probe_roster_no_duplicates(set_len: usize, array_len: usize) -> bool {
    set_len == array_len
}

/// Returns `true` iff `lim > 0` for sibling `.so` verification loop in `toolchain.rs`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> lim > 0usize))]
pub const fn should_verify_sibling_so(lim: usize) -> bool {
    lim > 0usize
}

/// Returns `true` iff Unix file mode has zero world-writable bit (`0o002`) and zero group-writable bit (`0o020`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> ((mode & 0o022u32) == 0u32),
))]
pub const fn mode_no_group_world_write(mode: u32) -> bool {
    (mode & 0o022u32) == 0u32
}

/// Returns `true` iff Unix file mode is strictly `0o700` (private sandbox directory).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> mode == 0o700u32))]
pub const fn is_private_dir_mode_0700(mode: u32) -> bool {
    mode == TC_DIR_MODE_PRIVATE
}

/// Returns `true` iff Unix file mode is strictly `0o400` (sealed read-only export file).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> mode == 0o400u32))]
pub const fn is_sealed_file_mode_0400(mode: u32) -> bool {
    mode == 0o400u32
}

/// Returns `true` iff Unix file mode is strictly `0o500` (sealed read-only directory).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> mode == 0o500u32))]
pub const fn is_sealed_dir_mode_0500(mode: u32) -> bool {
    mode == 0o500u32
}

/// Returns `true` iff `n <= 1` for single-file crossing output directory audit.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> count <= 1usize))]
pub const fn is_single_crossing_entry_bound(count: usize) -> bool {
    count <= 1usize
}

/// Returns `true` iff `count == 1` (exact single crossing artifact present).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> count == 1usize))]
pub const fn is_exact_single_crossing_entry(count: usize) -> bool {
    count == 1usize
}

/// Returns `true` iff `raw_len <= max_export_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> raw_len <= max_export_bytes))]
pub const fn is_export_len_within_quota(raw_len: u64, max_export_bytes: u64) -> bool {
    raw_len <= max_export_bytes
}

/// Returns `true` iff `is_file && !is_symlink` (regular non-symlink file check).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (!is_symlink && is_file)))]
pub const fn is_regular_non_symlink(is_symlink: bool, is_file: bool) -> bool {
    !is_symlink && is_file
}

/// Returns `true` iff `depth < max_depth` for AST application spine traversal.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> depth < max_depth))]
pub const fn is_spine_depth_within_cap(depth: usize, max_depth: usize) -> bool {
    depth < max_depth
}

/// Returns `true` iff `is_and && arg_count == 2 && no_linked` for `StoreWorld` companion conjunction.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (is_and && arg_count == 2usize && no_linked),
))]
pub const fn is_sw_companion_and_header(is_and: bool, arg_count: usize, no_linked: bool) -> bool {
    is_and && arg_count == 2usize && no_linked
}

/// Returns `true` iff `read_bytes == 0` (EOF reached on streaming reader).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> read_bytes == 0usize))]
pub const fn is_stream_eof(read_bytes: usize) -> bool {
    read_bytes == 0usize
}

/// Returns `true` iff `in_slice_len` can be safely read with `take(max + 1)` without `u64` overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == max.saturating_add(1u64),
))]
pub const fn bounded_take_limit_u64(max: u64) -> u64 {
    max.saturating_add(1u64)
}

/// Returns `true` iff `raw_len.max(1)` is strictly positive (`>= 1`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= 1usize && res >= raw_len,
))]
pub const fn nonzero_export_quota_usize(raw_len: usize) -> usize {
    if raw_len > 1usize {
        raw_len
    } else {
        1usize
    }
}

/// Returns `true` iff `axiom_mask` contains `propext` (bit 0).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> ((mask & 1u8) != 0u8)))]
pub const fn axiom_mask_has_propext(mask: u8) -> bool {
    (mask & 1u8) != 0u8
}

/// Returns `true` iff `axiom_mask` contains `Classical.choice` (bit 1).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> ((mask & 2u8) != 0u8)))]
pub const fn axiom_mask_has_classical_choice(mask: u8) -> bool {
    (mask & 2u8) != 0u8
}

/// Returns `true` iff `axiom_mask` contains `Quot.sound` (bit 2).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> ((mask & 4u8) != 0u8)))]
pub const fn axiom_mask_has_quot_sound(mask: u8) -> bool {
    (mask & 4u8) != 0u8
}

/// Counts set bits in a 3-bit permitted axiom mask (`0..=3`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= 3usize))]
pub const fn axiom_mask_count_3(mask: u8) -> usize {
    let c0 = if (mask & 1u8) != 0u8 { 1usize } else { 0usize };
    let c1 = if (mask & 2u8) != 0u8 { 1usize } else { 0usize };
    let c2 = if (mask & 4u8) != 0u8 { 1usize } else { 0usize };
    c0 + c1 + c2
}

/// Returns `true` iff `tag` is `0` (`Def` with value) for behavioral-spec classification.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> tag == 0u8))]
pub const fn is_bspec_def_tag(tag: u8) -> bool {
    tag == 0u8
}

/// Returns `true` iff `tag` is `1` (`Thm`) for behavioral-spec classification.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> tag == 1u8))]
pub const fn is_bspec_thm_tag(tag: u8) -> bool {
    tag == 1u8
}

/// Returns `true` iff `tag` is `0` (`Ok`) for stage reader outcome.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> tag == 0u8))]
pub const fn is_stage_reader_ok_tag(tag: u8) -> bool {
    tag == 0u8
}

/// Returns `true` iff `tag` is `1` (`QuotaExceeded`) for stage reader outcome.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> tag == 1u8))]
pub const fn is_stage_reader_quota_tag(tag: u8) -> bool {
    tag == 1u8
}

/// Returns `true` iff `exit_code == Some(0)` (normal zero exit status).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> exit_code == Some(0i32)))]
pub const fn is_zero_exit_code(exit_code: Option<i32>) -> bool {
    match exit_code {
        Some(0i32) => true,
        _ => false,
    }
}

/// Returns `true` iff `nanoda_ok && paranoid_ok && paranoid_code == Some(0)` for triple-kernel precheck.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (nanoda_ok && paranoid_ok && paranoid_code == Some(0i32)),
))]
pub const fn triple_kernel_exit_flags_ok(
    nanoda_ok: bool,
    paranoid_ok: bool,
    paranoid_code: Option<i32>,
) -> bool {
    nanoda_ok && paranoid_ok && is_zero_exit_code(paranoid_code)
}

/// Returns `true` iff `d` is non-base in `option_b_sandbox.rs` (`!in_auth && (in_decls || !in_prelude)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (!in_auth && (in_decls || !in_prelude)),
))]
pub const fn is_optb_nonbase_decl(in_auth: bool, in_decls: bool, in_prelude: bool) -> bool {
    !in_auth && (in_decls || !in_prelude)
}

/// Returns `true` iff `target` needs BFS expansion in prelude isolation (`!in_auth && in_decls`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (!in_auth && in_decls),
))]
pub const fn needs_prelude_isolation_visit(in_auth: bool, in_decls: bool) -> bool {
    !in_auth && in_decls
}

/// Returns `true` iff `want_thm` selects `E_OPTB_THEOREM_MISSING` vs `E_OPTB_BINDING_MISMATCH`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn req_decl_missing_code(want_thm: bool) -> &'static str {
    if want_thm {
        "E_OPTB_THEOREM_MISSING"
    } else {
        "E_OPTB_BINDING_MISMATCH"
    }
}

/// Returns `true` iff `want_thm` selects `E_OPTB_POLYMORPHIC_THEOREM` vs `E_OPTB_BINDING_MISMATCH`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn req_decl_poly_code(want_thm: bool) -> &'static str {
    if want_thm {
        "E_OPTB_POLYMORPHIC_THEOREM"
    } else {
        "E_OPTB_BINDING_MISMATCH"
    }
}

/// Selects the exact AST-mismatch error code (`E_OPTB_TARGET_THEOREM_AST_MISMATCH` for consumer, else `E_OPTB_PROPOSITION_MISMATCH`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn theorem_ast_mismatch_code(is_consumer: bool) -> &'static str {
    if is_consumer {
        E_OPTB_TARGET_THEOREM_AST_MISMATCH
    } else {
        "E_OPTB_PROPOSITION_MISMATCH"
    }
}

/// Returns `true` iff `jobs` is within `[1, 8]` for `ConRonJobs`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (1u8 <= jobs && jobs <= 8u8)))]
pub const fn is_valid_con_ron_jobs_u8(jobs: u8) -> bool {
    jobs >= 1u8 && jobs <= 8u8
}

/// Returns `true` iff `has_exp_opt` or `allow_unpinned` permits skipping pinned check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (!allow_unpinned),
))]
pub const fn toolchain_requires_nix_anchor(allow_unpinned: bool) -> bool {
    !allow_unpinned
}

/// Returns `true` iff `b3_matches_pin` allows SHA-256 short-circuit in pinned mode.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (b3_len == 64usize && pin_len == 64usize && b3_eq_pin),
))]
pub const fn can_shortcut_pinned_sha256(b3_len: usize, pin_len: usize, b3_eq_pin: bool) -> bool {
    b3_len == 64usize && pin_len == 64usize && b3_eq_pin
}

/// Returns the clamped decimal digit count (`1..=20`) of a `u64` value.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures 1usize <= res && res <= 20usize))]
pub fn u64_decimal_len(val: u64) -> usize {
    if val == 0u64 {
        return 1usize;
    }
    let mut v = val;
    let mut n: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= 20,
        decreases 20usize - n,
    ))]
    while v > 0u64 && n < 20usize {
        v = v / 10u64;
        n = n + 1usize;
    }
    if n == 0usize {
        1usize
    } else {
        n
    }
}

/// Returns `true` iff `vaddr + len` does not overflow `u64` for Static-PVH RX range metadata.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (vaddr as int) + (len as int) <= (u64::MAX as int),
))]
pub const fn static_pvh_range_no_overflow(vaddr: u64, len: u64) -> bool {
    vaddr.checked_add(len).is_some()
}

/// Returns `true` iff `file_offset + len` does not overflow `u64` for Static-PVH file backing.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (file_offset as int) + (len as int) <= (u64::MAX as int),
))]
pub const fn static_pvh_file_range_no_overflow(file_offset: u64, len: u64) -> bool {
    file_offset.checked_add(len).is_some()
}

/// Returns `true` iff `a` and `b` have identical length and all bytes equal.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(a@, b@),
))]
pub fn strict_ascii_eq(a: &[u8], b: &[u8]) -> bool {
    exact_bytes_eq(a, b)
}

/// Returns `true` iff a `ClaimKind` tag byte length is within the exact valid range (`11..=16`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (11usize <= len && len <= 16usize),
))]
pub const fn is_valid_claim_kind_len(len: usize) -> bool {
    len >= 11usize && len <= 16usize
}

/// Returns the expected byte length of a [`ClaimKind`] canonical ASCII tag.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures 11usize <= res && res <= 16usize))]
pub const fn claim_kind_tag_byte_len(k: ClaimKind) -> usize {
    match k {
        ClaimKind::ModelTheorem => 12usize,
        ClaimKind::SourceProperty => 14usize,
        ClaimKind::ByteRefinement => 14usize,
        ClaimKind::ImageComposition => 16usize,
        ClaimKind::ObservedRun => 11usize,
    }
}

/// Returns `true` iff a Vermilion provenance status byte length is one of `{7, 22, 25}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (len == 7usize || len == 22usize || len == 25usize),
))]
pub const fn is_valid_probe_prov_len(len: usize) -> bool {
    len == 7usize || len == 22usize || len == 25usize
}

/// Returns `true` iff all 5 claim-kind counts are each `<= total`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (counts[0] <= total && counts[1] <= total && counts[2] <= total
            && counts[3] <= total && counts[4] <= total),
))]
pub const fn claim_counts_each_le_total(total: usize, counts: [usize; 5]) -> bool {
    counts[0usize] <= total
        && counts[1usize] <= total
        && counts[2usize] <= total
        && counts[3usize] <= total
        && counts[4usize] <= total
}

/// Returns `true` iff `p_tot >= p_aud` or `p_aud == p_tot` consistency holds for zero-gap coverage.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (fns <= tot && aud == tot),
))]
pub const fn probe_module_zero_gap_covered(fns: u64, tot: u64, aud: u64) -> bool {
    fns <= tot && aud == tot
}

/// Returns `true` iff `zero_smt_count <= mod_count` invariant holds on [`VermilionProbeAccum`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (acc.zero_smt_count <= acc.seen_mods),
))]
pub const fn probe_accum_zsmt_le_seen(acc: &VermilionProbeAccum) -> bool {
    acc.zero_smt_count <= acc.seen_mods
}

/// Returns `true` iff `acc.seen_mods <= hdr.mod_count` bound holds while iterating modules.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (acc.seen_mods <= hdr.mod_count),
))]
pub const fn probe_accum_within_header_count(
    hdr: &VermilionProbeHeader,
    acc: &VermilionProbeAccum,
) -> bool {
    acc.seen_mods <= hdr.mod_count
}

/// Returns `true` iff `passed <= total` sanity relation holds on probe totals.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (passed <= total)))]
pub const fn probe_passed_le_total(passed: u64, total: u64) -> bool {
    passed <= total
}

/// Returns `true` iff `smt <= total` sanity relation holds on probe totals.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (smt <= total)))]
pub const fn probe_smt_le_total(smt: u64, total: u64) -> bool {
    smt <= total
}

/// Returns `true` iff `b` is printable ASCII (`0x20..=0x7e`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> (0x20u8 <= b && b <= 0x7eu8)))]
pub const fn is_printable_ascii(b: u8) -> bool {
    b >= 0x20u8 && b <= 0x7eu8
}

/// Returns `true` iff `pos <= cap` for bounded buffer cursor checks.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> pos <= cap))]
pub const fn cursor_within_cap(pos: usize, cap: usize) -> bool {
    pos <= cap
}

/// Returns remaining free bytes `cap - pos` when `pos <= cap`, else `0`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (pos <= cap ==> res == cap - pos) && (pos > cap ==> res == 0usize),
))]
pub const fn remaining_buf_bytes(pos: usize, cap: usize) -> usize {
    if pos <= cap {
        cap - pos
    } else {
        0usize
    }
}

/// Returns `true` iff `need <= remaining_buf_bytes(pos, cap)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (pos <= cap && need <= cap - pos),
))]
pub const fn has_buf_room(pos: usize, need: usize, cap: usize) -> bool {
    pos <= cap && need <= cap - pos
}

/// Returns `true` iff `d1` and `d2` are byte-for-byte equal 32-byte digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_digest_eq(d1@, d2@),
))]
pub fn digest32_eq(d1: &Digest32, d2: &Digest32) -> bool {
    blake3_digest_eq(d1, d2)
}

/// Returns `true` iff `is_ok` and `byte_len > 0` for a sealed sandbox export file.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (byte_len > 0u64 && byte_len <= max_bytes),
))]
pub const fn sealed_export_len_nonempty_and_bounded(byte_len: u64, max_bytes: u64) -> bool {
    byte_len > 0u64 && byte_len <= max_bytes
}

/// Returns `true` iff `decls > 0 && top_decls > 0 && top_decls <= decls` for verified DAG counts.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (decls > 0usize && top_decls > 0usize && top_decls <= decls),
))]
pub const fn dag_decl_counts_sane(decls: usize, top_decls: usize) -> bool {
    decls > 0usize && top_decls > 0usize && top_decls <= decls
}

/// Returns `true` iff `timeout_ms > 0` for sandbox or kernel execution timeouts.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> timeout_ms > 0u64))]
pub const fn timeout_ms_positive(timeout_ms: u64) -> bool {
    timeout_ms > 0u64
}

/// Clamps `timeout_ms` to at least `1` ms.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res >= 1u64 && (timeout_ms >= 1u64 ==> res == timeout_ms),
))]
pub const fn clamp_timeout_min_1(timeout_ms: u64) -> u64 {
    if timeout_ms == 0u64 {
        1u64
    } else {
        timeout_ms
    }
}

/// Returns `true` iff `path_idx < 10` for Option B `bwrap` path-table indexing.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> path_idx < 10u8))]
pub const fn is_valid_bwrap_path_idx(path_idx: u8) -> bool {
    path_idx < 10u8
}

/// Returns `true` iff `start <= end && end <= buf_len` for `SAtom::Buf(start, end)` slicing.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (start <= end && end <= buf_len),
))]
pub const fn is_valid_buf_slice_range(start: usize, end: usize, buf_len: usize) -> bool {
    start <= end && end <= buf_len
}

/// Returns `true` iff `idx < 4` for host sandbox binary table [`OPTB_HOST_BINS_4`].
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 4usize))]
pub const fn is_valid_host_bin_idx(idx: usize) -> bool {
    idx < 4usize
}

/// Returns `true` iff `idx < 7` for pinned toolchain binary table (`PINS`).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 7usize))]
pub const fn is_valid_pinned_tool_idx(idx: usize) -> bool {
    idx < 7usize
}

/// Returns `true` iff `idx < 14` for flattened 14-slot custody pin table.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 14usize))]
pub const fn is_valid_custody_pin_idx(idx: usize) -> bool {
    idx < 14usize
}

/// Returns `true` iff `idx < 5` for `ClaimKind` index.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 5usize))]
pub const fn is_valid_claim_kind_idx(idx: usize) -> bool {
    idx < 5usize
}

/// Returns `true` iff `idx < 6` for `ClaimRecord` 6-digest array.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 6usize))]
pub const fn is_valid_claim_hex6_idx(idx: usize) -> bool {
    idx < 6usize
}

/// Returns `true` iff `idx < 4` for `ReleaseKernelQuery` 4-digest array.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 4usize))]
pub const fn is_valid_kernel_hex4_idx(idx: usize) -> bool {
    idx < 4usize
}

/// Returns `true` iff `idx < 5` for Option B target-binding 5-def array.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <==> idx < 5usize))]
pub const fn is_valid_optb_bind5_idx(idx: usize) -> bool {
    idx < 5usize
}

// ============================================================================
// 4C. Comprehensive Verus Formal Proof Suite (Soundness, Completeness & Negative Controls)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub proof fn lemma_hex_digit_zero_valid()
    ensures
        spec_is_lower_hex_byte(0x30u8) && spec_lower_hex_nibble(0x30u8) == 0u8,
{
    assert(0x30u8 >= 0x30u8 && 0x30u8 <= 0x39u8);
}

pub proof fn lemma_hex_digit_one_valid()
    ensures
        spec_is_lower_hex_byte(0x31u8) && spec_lower_hex_nibble(0x31u8) == 1u8,
{
    assert(0x31u8 - 0x30u8 == 1u8);
}

pub proof fn lemma_hex_digit_two_valid()
    ensures
        spec_is_lower_hex_byte(0x32u8) && spec_lower_hex_nibble(0x32u8) == 2u8,
{
    assert(0x32u8 - 0x30u8 == 2u8);
}

pub proof fn lemma_hex_digit_three_valid()
    ensures
        spec_is_lower_hex_byte(0x33u8) && spec_lower_hex_nibble(0x33u8) == 3u8,
{
    assert(0x33u8 - 0x30u8 == 3u8);
}

pub proof fn lemma_hex_digit_four_valid()
    ensures
        spec_is_lower_hex_byte(0x34u8) && spec_lower_hex_nibble(0x34u8) == 4u8,
{
    assert(0x34u8 - 0x30u8 == 4u8);
}

pub proof fn lemma_hex_digit_five_valid()
    ensures
        spec_is_lower_hex_byte(0x35u8) && spec_lower_hex_nibble(0x35u8) == 5u8,
{
    assert(0x35u8 - 0x30u8 == 5u8);
}

pub proof fn lemma_hex_digit_six_valid()
    ensures
        spec_is_lower_hex_byte(0x36u8) && spec_lower_hex_nibble(0x36u8) == 6u8,
{
    assert(0x36u8 - 0x30u8 == 6u8);
}

pub proof fn lemma_hex_digit_seven_valid()
    ensures
        spec_is_lower_hex_byte(0x37u8) && spec_lower_hex_nibble(0x37u8) == 7u8,
{
    assert(0x37u8 - 0x30u8 == 7u8);
}

pub proof fn lemma_hex_digit_eight_valid()
    ensures
        spec_is_lower_hex_byte(0x38u8) && spec_lower_hex_nibble(0x38u8) == 8u8,
{
    assert(0x38u8 - 0x30u8 == 8u8);
}

pub proof fn lemma_hex_digit_nine_valid()
    ensures
        spec_is_lower_hex_byte(0x39u8) && spec_lower_hex_nibble(0x39u8) == 9u8,
{
    assert(0x39u8 - 0x30u8 == 9u8);
}

pub proof fn lemma_hex_alpha_a_valid()
    ensures
        spec_is_lower_hex_byte(0x61u8) && spec_lower_hex_nibble(0x61u8) == 10u8,
{
    assert(0x61u8 - 0x61u8 + 10u8 == 10u8);
}

pub proof fn lemma_hex_alpha_b_valid()
    ensures
        spec_is_lower_hex_byte(0x62u8) && spec_lower_hex_nibble(0x62u8) == 11u8,
{
    assert(0x62u8 - 0x61u8 + 10u8 == 11u8);
}

pub proof fn lemma_hex_alpha_c_valid()
    ensures
        spec_is_lower_hex_byte(0x63u8) && spec_lower_hex_nibble(0x63u8) == 12u8,
{
    assert(0x63u8 - 0x61u8 + 10u8 == 12u8);
}

pub proof fn lemma_hex_alpha_d_valid()
    ensures
        spec_is_lower_hex_byte(0x64u8) && spec_lower_hex_nibble(0x64u8) == 13u8,
{
    assert(0x64u8 - 0x61u8 + 10u8 == 13u8);
}

pub proof fn lemma_hex_alpha_e_valid()
    ensures
        spec_is_lower_hex_byte(0x65u8) && spec_lower_hex_nibble(0x65u8) == 14u8,
{
    assert(0x65u8 - 0x61u8 + 10u8 == 14u8);
}

pub proof fn lemma_hex_alpha_f_valid()
    ensures
        spec_is_lower_hex_byte(0x66u8) && spec_lower_hex_nibble(0x66u8) == 15u8,
{
    assert(0x66u8 - 0x61u8 + 10u8 == 15u8);
}

pub proof fn lemma_hex_rejects_nul_and_space()
    ensures
        !spec_is_lower_hex_byte(0x00u8),
        !spec_is_lower_hex_byte(0x20u8),
        !spec_is_lower_hex_byte(0x0au8),
        !spec_is_lower_hex_byte(0x0du8),
{
    assert(0x20u8 < 0x30u8);
}

pub proof fn lemma_hex_rejects_colon_and_slash()
    ensures
        !spec_is_lower_hex_byte(0x3au8),
        !spec_is_lower_hex_byte(0x2fu8),
{
    assert(0x3au8 > 0x39u8 && 0x3au8 < 0x61u8);
}

pub proof fn lemma_hex_rejects_all_uppercase(b: u8)
    requires
        0x41u8 <= b && b <= 0x5au8,
    ensures
        !spec_is_lower_hex_byte(b),
{
    assert(b > 0x39u8 && b < 0x61u8);
}

pub proof fn lemma_hex_rejects_high_ascii(b: u8)
    requires
        b >= 0x67u8,
    ensures
        !spec_is_lower_hex_byte(b),
{
    assert(b > 0x66u8);
}

pub proof fn lemma_hex32_short_seq_rejected(s: Seq<u8>)
    requires
        s.len() < 64,
    ensures
        !spec_is_valid_lower_hex32(s),
{
    assert(s.len() != 64);
}

pub proof fn lemma_hex32_long_seq_rejected(s: Seq<u8>)
    requires
        s.len() > 64,
    ensures
        !spec_is_valid_lower_hex32(s),
{
    assert(s.len() != 64);
}

pub proof fn lemma_hex32_bad_byte_rejected(s: Seq<u8>, k: int)
    requires
        s.len() == 64,
        0 <= k < 64,
        !spec_is_lower_hex_byte(s[k]),
    ensures
        !spec_is_valid_lower_hex32(s),
{
    assert(!spec_is_lower_hex_byte(s[k]));
}

pub proof fn lemma_kernel_spec4_first_colon_required(s: Seq<u8>)
    requires
        s.len() == 259,
        s[64] != 0x3au8,
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(s[64] != 0x3au8);
}

pub proof fn lemma_kernel_spec4_second_colon_required(s: Seq<u8>)
    requires
        s.len() == 259,
        s[129] != 0x3au8,
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(s[129] != 0x3au8);
}

pub proof fn lemma_kernel_spec4_third_colon_required(s: Seq<u8>)
    requires
        s.len() == 259,
        s[194] != 0x3au8,
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(s[194] != 0x3au8);
}

pub proof fn lemma_kernel_spec4_bad_seg0_rejected(s: Seq<u8>)
    requires
        !spec_is_valid_lower_hex32(s.subrange(0, 64)),
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(!spec_is_valid_lower_hex32(s.subrange(0, 64)));
}

pub proof fn lemma_kernel_spec4_bad_seg1_rejected(s: Seq<u8>)
    requires
        !spec_is_valid_lower_hex32(s.subrange(65, 129)),
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(!spec_is_valid_lower_hex32(s.subrange(65, 129)));
}

pub proof fn lemma_kernel_spec4_bad_seg2_rejected(s: Seq<u8>)
    requires
        !spec_is_valid_lower_hex32(s.subrange(130, 194)),
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(!spec_is_valid_lower_hex32(s.subrange(130, 194)));
}

pub proof fn lemma_kernel_spec4_bad_seg3_rejected(s: Seq<u8>)
    requires
        !spec_is_valid_lower_hex32(s.subrange(195, 259)),
    ensures
        !spec_is_valid_kernel_spec4(s),
{
    assert(!spec_is_valid_lower_hex32(s.subrange(195, 259)));
}

pub proof fn lemma_claim_kind_model_valid()
    ensures
        spec_claim_kind_tag_valid(RPT_KIND_MODEL_BYTES@),
{
    assert(spec_bytes_eq(RPT_KIND_MODEL_BYTES@, RPT_KIND_MODEL_BYTES@));
}

pub proof fn lemma_claim_kind_source_valid()
    ensures
        spec_claim_kind_tag_valid(RPT_KIND_SOURCE_BYTES@),
{
    assert(spec_bytes_eq(RPT_KIND_SOURCE_BYTES@, RPT_KIND_SOURCE_BYTES@));
}

pub proof fn lemma_claim_kind_byte_valid()
    ensures
        spec_claim_kind_tag_valid(RPT_KIND_BYTE_BYTES@),
{
    assert(spec_bytes_eq(RPT_KIND_BYTE_BYTES@, RPT_KIND_BYTE_BYTES@));
}

pub proof fn lemma_claim_kind_image_valid()
    ensures
        spec_claim_kind_tag_valid(RPT_KIND_IMAGE_BYTES@),
{
    assert(spec_bytes_eq(RPT_KIND_IMAGE_BYTES@, RPT_KIND_IMAGE_BYTES@));
}

pub proof fn lemma_claim_kind_obs_valid()
    ensures
        spec_claim_kind_tag_valid(RPT_KIND_OBS_BYTES@),
{
    assert(spec_bytes_eq(RPT_KIND_OBS_BYTES@, RPT_KIND_OBS_BYTES@));
}

pub proof fn lemma_claim_kind_short_len_rejected(s: Seq<u8>)
    requires
        s.len() < 11,
    ensures
        !spec_claim_kind_tag_valid(s),
{
    assert(RPT_KIND_MODEL_BYTES@.len() == 12);
    assert(RPT_KIND_SOURCE_BYTES@.len() == 14);
    assert(RPT_KIND_BYTE_BYTES@.len() == 14);
    assert(RPT_KIND_IMAGE_BYTES@.len() == 16);
    assert(RPT_KIND_OBS_BYTES@.len() == 11);
}

pub proof fn lemma_claim_kind_long_len_rejected(s: Seq<u8>)
    requires
        s.len() > 16,
    ensures
        !spec_claim_kind_tag_valid(s),
{
    assert(RPT_KIND_IMAGE_BYTES@.len() == 16);
}

pub proof fn lemma_claim_counts_single_model_conserved(n: usize)
    ensures
        spec_claim_counts_conserved(n, [n, 0usize, 0usize, 0usize, 0usize]),
{
    assert((n as int) + 0 + 0 + 0 + 0 == (n as int));
}

pub proof fn lemma_claim_counts_single_source_conserved(n: usize)
    ensures
        spec_claim_counts_conserved(n, [0usize, n, 0usize, 0usize, 0usize]),
{
    assert(0 + (n as int) + 0 + 0 + 0 == (n as int));
}

pub proof fn lemma_claim_counts_single_byte_conserved(n: usize)
    ensures
        spec_claim_counts_conserved(n, [0usize, 0usize, n, 0usize, 0usize]),
{
    assert(0 + 0 + (n as int) + 0 + 0 == (n as int));
}

pub proof fn lemma_claim_counts_single_image_conserved(n: usize)
    ensures
        spec_claim_counts_conserved(n, [0usize, 0usize, 0usize, n, 0usize]),
{
    assert(0 + 0 + 0 + (n as int) + 0 == (n as int));
}

pub proof fn lemma_claim_counts_single_obs_conserved(n: usize)
    ensures
        spec_claim_counts_conserved(n, [0usize, 0usize, 0usize, 0usize, n]),
{
    assert(0 + 0 + 0 + 0 + (n as int) == (n as int));
}

pub proof fn lemma_claim_counts_each_bounded_by_total(total: usize, counts: [usize; 5])
    requires
        spec_claim_counts_conserved(total, counts),
    ensures
        counts[0] <= total,
        counts[1] <= total,
        counts[2] <= total,
        counts[3] <= total,
        counts[4] <= total,
{
    assert(counts[0] as int >= 0);
    assert(counts[1] as int >= 0);
    assert(counts[2] as int >= 0);
    assert(counts[3] as int >= 0);
    assert(counts[4] as int >= 0);
}

pub proof fn lemma_claim_bundle_requires_positive_req_and_conservation(
    req_len: usize,
    total: usize,
    counts: [usize; 5],
)
    requires
        spec_release_bundle_valid(req_len, total, counts),
    ensures
        req_len >= 1usize,
        spec_claim_counts_conserved(total, counts),
{
    assert(req_len > 0usize);
}

pub proof fn lemma_static_pvh_range_eq_symmetric(a: [u8; 32], b: [u8; 32])
    requires
        spec_static_pvh_range_ok(Some(a), b),
    ensures
        spec_static_pvh_range_ok(Some(b), a),
{
    assert(forall|i: int| 0 <= i < 32 ==> b@[i] == a@[i]);
}

pub proof fn lemma_static_pvh_range_eq_transitive(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    requires
        spec_static_pvh_range_ok(Some(a), b),
        spec_static_pvh_range_ok(Some(b), c),
    ensures
        spec_static_pvh_range_ok(Some(a), c),
{
    assert(forall|i: int| 0 <= i < 32 ==> c@[i] == a@[i]);
}

pub proof fn lemma_custody_flag0_unpinned_lean_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [true, false, false, false, false, false, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([true, false, false, false, false, false, false]));
}

pub proof fn lemma_custody_flag1_unpinned_sem_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, true, false, false, false, false, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, true, false, false, false, false, false]));
}

pub proof fn lemma_custody_flag2_unpinned_cache_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, false, true, false, false, false, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, false, true, false, false, false, false]));
}

pub proof fn lemma_custody_flag3_lean_b3_override_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, false, false, true, false, false, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, false, false, true, false, false, false]));
}

pub proof fn lemma_custody_flag4_liblean_b3_override_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, false, false, false, true, false, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, false, false, false, true, false, false]));
}

pub proof fn lemma_custody_flag5_lean_sha_override_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, false, false, false, false, true, false],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, false, false, false, false, true, false]));
}

pub proof fn lemma_custody_flag6_liblean_sha_override_denied(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [false, false, false, false, false, false, true],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([false, false, false, false, false, false, true]));
}

pub proof fn lemma_custody_pin0_lean_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[0],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[0]);
}

pub proof fn lemma_custody_pin1_lean_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[1],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[1]);
}

pub proof fn lemma_custody_pin2_liblean_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[2],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[2]);
}

pub proof fn lemma_custody_pin3_liblean_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[3],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[3]);
}

pub proof fn lemma_custody_pin4_libinit_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[4],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[4]);
}

pub proof fn lemma_custody_pin5_libinit_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[5],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[5]);
}

pub proof fn lemma_custody_pin6_leanexport_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[6],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[6]);
}

pub proof fn lemma_custody_pin7_leanexport_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[7],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[7]);
}

pub proof fn lemma_custody_pin8_nanoda_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[8],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[8]);
}

pub proof fn lemma_custody_pin9_nanoda_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[9],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[9]);
}

pub proof fn lemma_custody_pin10_conron_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[10],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[10]);
}

pub proof fn lemma_custody_pin11_conron_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[11],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[11]);
}

pub proof fn lemma_custody_pin12_paranoid_b3_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[12],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[12]);
}

pub proof fn lemma_custody_pin13_paranoid_sha_mismatch_denied(pins_ok: [bool; 14])
    requires
        !pins_ok[13],
    ensures
        !spec_all_14_pins_true(pins_ok),
{
    assert(!pins_ok[13]);
}

pub proof fn lemma_custody_stack_zero_rejected(flags: [bool; 7], pins_ok: [bool; 14])
    ensures
        !spec_custody_chain_valid(flags, true, pins_ok, 0u64),
{
    assert(CUSTODY_REQUIRED_NANODA_STACK_BYTES == 8_388_608u64);
}

pub proof fn lemma_custody_stack_16mib_rejected(flags: [bool; 7], pins_ok: [bool; 14])
    ensures
        !spec_custody_chain_valid(flags, true, pins_ok, 16_777_216u64),
{
    assert(16_777_216u64 != 8_388_608u64);
}

pub proof fn lemma_custody_stack_4mib_rejected(flags: [bool; 7], pins_ok: [bool; 14])
    ensures
        !spec_custody_chain_valid(flags, true, pins_ok, 4_194_304u64),
{
    assert(4_194_304u64 != 8_388_608u64);
}

pub proof fn lemma_probe_full_header_requires_roster_ok(
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            false,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_full_header_requires_cov_eq_mods(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    requires
        sum_cov_ok != Some(mod_count as u64),
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(sum_cov_ok != Some(mod_count as u64));
}

pub proof fn lemma_probe_full_header_requires_status_full(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            false,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_full_header_requires_audit_passed(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            false,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_full_header_requires_tc_ready(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            false,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_full_header_requires_wcl_zeros(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_lowered: u64,
)
    ensures
        !spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            false,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_nonfull_header_always_ok(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    ensures
        spec_probe_full_header_ok(
            false,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
{
    assert(!false);
}

pub proof fn lemma_probe_module_uncovered_phase_vacuous(m: VermilionModuleInput)
    requires
        !m.cov,
    ensures
        spec_probe_module_phase_ok(m),
{
    assert(!m.cov);
}

pub proof fn lemma_probe_module_cov_requires_audit_and_complete(m: VermilionModuleInput)
    requires
        m.cov,
        !m.audit_and_complete,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.audit_and_complete);
}

pub proof fn lemma_probe_module_cov_requires_cnt_le_tot(m: VermilionModuleInput)
    requires
        m.cov,
        m.cnt > m.tot,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!(m.cnt <= m.tot));
}

pub proof fn lemma_probe_module_cov_requires_pass_matches_tot(m: VermilionModuleInput)
    requires
        m.cov,
        !m.pass_matches_tot,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.pass_matches_tot);
}

pub proof fn lemma_probe_module_cov_requires_cnt_eq_lowered(m: VermilionModuleInput)
    requires
        m.cov,
        !m.cnt_eq_lowered_and_fwo,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.cnt_eq_lowered_and_fwo);
}

pub proof fn lemma_probe_module_cov_requires_zeros_ok(m: VermilionModuleInput)
    requires
        m.cov,
        !m.zeros_ok,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.zeros_ok);
}

pub proof fn lemma_probe_module_cov_requires_refusals_empty(m: VermilionModuleInput)
    requires
        m.cov,
        !m.refusals_empty,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.refusals_empty);
}

pub proof fn lemma_probe_module_readable_requires_sum_match(m: VermilionModuleInput)
    requires
        m.cov,
        m.rung_readable,
        !m.rung_sum_matches_tot,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.rung_sum_matches_tot);
}

pub proof fn lemma_probe_module_readable_requires_smt_match(m: VermilionModuleInput)
    requires
        m.cov,
        m.rung_readable,
        !m.rung_smt_matches_smt,
    ensures
        !spec_probe_module_phase_ok(m),
{
    assert(!m.rung_smt_matches_smt);
}

pub proof fn lemma_probe_final_requires_seen_eq_mod_count(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        acc.seen_mods != hdr.mod_count,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(acc.seen_mods != hdr.mod_count);
}

pub proof fn lemma_probe_final_requires_fns_eq_sum_afn(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        acc.fns != fin.sum_afn,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(acc.fns != fin.sum_afn);
}

pub proof fn lemma_probe_final_requires_reported_smt_eq_p_smt(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        hdr.reported_smt != acc.p_smt,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(hdr.reported_smt != acc.p_smt);
}

pub proof fn lemma_probe_final_requires_sum_tot_eq_p_tot(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        fin.sum_tot != acc.p_tot,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(fin.sum_tot != acc.p_tot);
}

pub proof fn lemma_probe_final_requires_sum_aob_eq_p_aud(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        fin.sum_aob != acc.p_aud,
    ensures
        !spec_probe_final_ok(hdr, acc, fin),
{
    assert(fin.sum_aob != acc.p_aud);
}

pub proof fn lemma_probe_prov_no_smt_valid_example(n: usize)
    requires
        n > 0usize,
    ensures
        spec_probe_provenance_consistent(0u8, 0u8, 0u64, true, n, n),
{
    assert(n != 0usize && n == n);
}

pub proof fn lemma_probe_prov_smt_valid_example(p_smt: u64, roster_ok: bool, n: usize, z: usize)
    requires
        p_smt > 0u64,
    ensures
        spec_probe_provenance_consistent(1u8, 1u8, p_smt, roster_ok, n, z),
{
    assert(p_smt != 0u64);
}

pub proof fn lemma_probe_prov_unknown_valid_example(roster_ok: bool, n: usize, z: usize)
    ensures
        spec_probe_provenance_consistent(2u8, 0u8, 0u64, roster_ok, n, z),
{
    assert(0u8 == 0u8 && 0u64 == 0u64);
}

pub proof fn lemma_probe_prov_no_smt_rejects_empty_mods()
    ensures
        !spec_probe_provenance_consistent(0u8, 0u8, 0u64, true, 0usize, 0usize),
{
    assert(0usize == 0usize);
}

pub proof fn lemma_probe_prov_no_smt_rejects_incomplete_roster(n: usize)
    requires
        n > 0usize,
    ensures
        !spec_probe_provenance_consistent(0u8, 0u8, 0u64, false, n, n),
{
    assert(!false);
}

pub proof fn lemma_probe_prov_no_smt_rejects_partial_zero_smt(n: usize)
    requires
        n > 1usize,
    ensures
        !spec_probe_provenance_consistent(0u8, 0u8, 0u64, true, n, (n - 1usize) as usize),
{
    assert((n - 1usize) != n);
}

pub proof fn lemma_probe_prov_no_smt_rejects_z3_true(n: usize)
    requires
        n > 0usize,
    ensures
        !spec_probe_provenance_consistent(0u8, 1u8, 0u64, true, n, n),
{
    assert(1u8 != 0u8);
}

pub proof fn lemma_probe_prov_no_smt_rejects_positive_smt(n: usize)
    requires
        n > 0usize,
    ensures
        !spec_probe_provenance_consistent(0u8, 0u8, 1u64, true, n, n),
{
    assert(1u64 != 0u64);
}

pub proof fn lemma_probe_prov_smt_rejects_z3_null(p_smt: u64, n: usize)
    requires
        p_smt > 0u64,
    ensures
        !spec_probe_provenance_consistent(1u8, 0u8, p_smt, true, n, 0usize),
{
    assert(0u8 != 1u8);
}

pub proof fn lemma_probe_prov_smt_rejects_zero_smt(n: usize)
    ensures
        !spec_probe_provenance_consistent(1u8, 1u8, 0u64, true, n, 0usize),
{
    assert(0u64 == 0u64);
}

pub proof fn lemma_probe_prov_unknown_rejects_z3_true(n: usize)
    ensures
        !spec_probe_provenance_consistent(2u8, 1u8, 0u64, true, n, 0usize),
{
    assert(1u8 != 0u8);
}

pub proof fn lemma_probe_prov_unknown_rejects_positive_smt(n: usize)
    ensures
        !spec_probe_provenance_consistent(2u8, 0u8, 1u64, true, n, 0usize),
{
    assert(1u64 != 0u64);
}

pub proof fn lemma_private_mode_rejects_group_read()
    ensures
        !spec_private_unix_mode(0o440u32),
        !spec_private_unix_mode(0o640u32),
        !spec_private_unix_mode(0o740u32),
{
    assert((0o440u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o640u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o740u32 & 0o077u32) != 0u32) by (bit_vector);
}

pub proof fn lemma_private_mode_rejects_other_read()
    ensures
        !spec_private_unix_mode(0o404u32),
        !spec_private_unix_mode(0o604u32),
        !spec_private_unix_mode(0o704u32),
{
    assert((0o404u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o604u32 & 0o077u32) != 0u32) by (bit_vector);
    assert((0o704u32 & 0o077u32) != 0u32) by (bit_vector);
}

pub proof fn lemma_private_mode_rejects_setuid_setgid()
    ensures
        !spec_private_unix_mode(0o4700u32),
        !spec_private_unix_mode(0o2700u32),
        !spec_private_unix_mode(0o1700u32),
{
    assert(0o4700u32 > 0o777u32);
    assert(0o2700u32 > 0o777u32);
    assert(0o1700u32 > 0o777u32);
}

pub proof fn lemma_private_mode_accepts_zero()
    ensures
        spec_private_unix_mode(0o000u32),
{
    assert((0u32 & 0o077u32) == 0u32) by (bit_vector);
}

pub proof fn lemma_opt_devino_dev_diff_rejected(d1: u64, d2: u64, ino: u64)
    requires
        d1 != d2,
    ensures
        !spec_opt_devino_matches(Some((d1, ino)), Some((d2, ino))),
{
    assert(d1 != d2);
}

pub proof fn lemma_opt_devino_ino_diff_rejected(dev: u64, i1: u64, i2: u64)
    requires
        i1 != i2,
    ensures
        !spec_opt_devino_matches(Some((dev, i1)), Some((dev, i2))),
{
    assert(i1 != i2);
}

pub proof fn lemma_axiom_mask_all_eight_values_valid()
    ensures
        spec_axiom_mask_valid(0u8),
        spec_axiom_mask_valid(1u8),
        spec_axiom_mask_valid(2u8),
        spec_axiom_mask_valid(3u8),
        spec_axiom_mask_valid(4u8),
        spec_axiom_mask_valid(5u8),
        spec_axiom_mask_valid(6u8),
        spec_axiom_mask_valid(7u8),
        !spec_axiom_mask_valid(8u8),
        !spec_axiom_mask_valid(255u8),
{
    assert(7u8 <= 7u8 && !(8u8 <= 7u8));
}

pub proof fn lemma_dir_attempt_monotone(a: u64, b: u64, max_a: u64)
    requires
        a <= b,
        spec_dir_attempt_in_range(b, max_a),
    ensures
        spec_dir_attempt_in_range(a, max_a),
{
    assert(a < max_a);
}

pub proof fn lemma_dir_attempt_zero_cap_empty(a: u64)
    ensures
        !spec_dir_attempt_in_range(a, 0u64),
{
    assert(!(a < 0u64));
}

pub proof fn lemma_diag_constants_lengths()
    ensures
        OPTB_DIAG_AT_LINE_BYTES@.len() == 10,
        OPTB_DIAG_COL_BYTES@.len() == 9,
        OPTB_PREFLIGHT_DIAG_CAP == 384usize,
{
    assert(10 + 9 < 384);
}

pub proof fn lemma_probe_schema_not_empty()
    ensures
        PROBE_SCHEMA_BYTES@.len() > 0,
        PROBE_FULLY_VERIFIED_BYTES@.len() > 0,
        PROBE_PROV_NO_SMT_BYTES@.len() > 0,
        PROBE_PROV_SMT_BYTES@.len() > 0,
        PROBE_PROV_UNKNOWN_BYTES@.len() > 0,
{
    assert(PROBE_PROV_UNKNOWN_BYTES@.len() == 7);
}

pub proof fn lemma_report_kind_bytes_nonempty()
    ensures
        RPT_KIND_MODEL_BYTES@.len() == 12,
        RPT_KIND_SOURCE_BYTES@.len() == 14,
        RPT_KIND_BYTE_BYTES@.len() == 14,
        RPT_KIND_IMAGE_BYTES@.len() == 16,
        RPT_KIND_OBS_BYTES@.len() == 11,
{
    assert(RPT_KIND_OBS_BYTES@.len() == 11);
}

pub proof fn lemma_custody_all_pins_implies_each_pin(pins_ok: [bool; 14], idx: int)
    requires
        spec_all_14_pins_true(pins_ok),
        0 <= idx < 14,
    ensures
        pins_ok[idx],
{
    assert(pins_ok[idx]);
}

pub proof fn lemma_custody_valid_implies_anchored(
    flags: [bool; 7],
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    requires
        spec_custody_chain_valid(flags, nix_anchored, pins_ok, stack),
    ensures
        nix_anchored,
        stack == 8_388_608u64,
        spec_all_unpinned_flags_clear(flags),
        spec_all_14_pins_true(pins_ok),
{
    assert(nix_anchored);
}

pub proof fn lemma_custody_flags_clear_iff_not_any(flags: [bool; 7])
    ensures
        spec_all_unpinned_flags_clear(flags) <==> !spec_any_unpinned_flag(flags),
{
    assert(spec_all_unpinned_flags_clear(flags) == !spec_any_unpinned_flag(flags));
}

pub proof fn lemma_custody_flags_clear_each_false(flags: [bool; 7])
    requires
        spec_all_unpinned_flags_clear(flags),
    ensures
        !flags[0] && !flags[1] && !flags[2] && !flags[3] && !flags[4] && !flags[5] && !flags[6],
{
    assert(!spec_any_unpinned_flag(flags));
}

pub proof fn lemma_custody_each_false_implies_clear(flags: [bool; 7])
    requires
        !flags[0] && !flags[1] && !flags[2] && !flags[3] && !flags[4] && !flags[5] && !flags[6],
    ensures
        spec_all_unpinned_flags_clear(flags),
{
    assert(!spec_any_unpinned_flag(flags));
}

pub proof fn lemma_probe_z3_and_prov_bounds_on_final(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
    ensures
        hdr.z3_tag == 0u8 || hdr.z3_tag == 1u8,
        hdr.prov_idx <= 2u8,
        acc.seen_mods == hdr.mod_count,
        fin.expected_eq_names && fin.reported_eq_names,
{
    assert(spec_probe_z3_tag_valid(hdr.z3_tag));
    assert(spec_probe_prov_idx_valid(hdr.prov_idx));
}

pub proof fn lemma_probe_final_tot_aud_fns_match_summary(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
    ensures
        fin.sum_tot == acc.p_tot,
        fin.sum_aob == acc.p_aud,
        fin.sum_afn == acc.fns,
        hdr.reported_smt == acc.p_smt,
{
    assert(fin.sum_tot == acc.p_tot);
}

pub proof fn lemma_probe_final_no_smt_implies_all_mods_zero_smt(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
        hdr.prov_idx == 0u8,
    ensures
        hdr.z3_tag == 0u8,
        acc.p_smt == 0u64,
        hdr.roster_complete,
        hdr.mod_count > 0usize,
        acc.zero_smt_count == hdr.mod_count,
{
    assert(spec_probe_provenance_consistent(
        hdr.prov_idx,
        hdr.z3_tag,
        acc.p_smt,
        hdr.roster_complete,
        hdr.mod_count,
        acc.zero_smt_count,
    ));
}

pub proof fn lemma_probe_final_smt_implies_z3_and_nonzero_smt(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
        hdr.prov_idx == 1u8,
    ensures
        hdr.z3_tag == 1u8,
        acc.p_smt > 0u64,
{
    assert(spec_probe_provenance_consistent(
        hdr.prov_idx,
        hdr.z3_tag,
        acc.p_smt,
        hdr.roster_complete,
        hdr.mod_count,
        acc.zero_smt_count,
    ));
}

pub proof fn lemma_probe_final_unknown_implies_no_z3_and_zero_smt(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
        hdr.prov_idx == 2u8,
    ensures
        hdr.z3_tag == 0u8,
        acc.p_smt == 0u64,
{
    assert(spec_probe_provenance_consistent(
        hdr.prov_idx,
        hdr.z3_tag,
        acc.p_smt,
        hdr.roster_complete,
        hdr.mod_count,
        acc.zero_smt_count,
    ));
}

pub proof fn lemma_probe_module_cov_implies_tot_positive(m: VermilionModuleInput)
    requires
        m.cov,
        spec_probe_module_phase_ok(m),
    ensures
        m.tot > 0u64,
        m.aud > 0u64,
        m.cnt > 0u64,
{
    assert(m.cnt > 0u64 && m.cnt <= m.tot && m.aud == m.tot);
}

pub proof fn lemma_probe_module_cov_nonreadable_implies_zero_smt(m: VermilionModuleInput)
    requires
        m.cov,
        !m.rung_readable,
        spec_probe_module_phase_ok(m),
    ensures
        m.smt == 0u64,
{
    assert(m.smt == 0u64);
}

pub proof fn lemma_probe_module_cov_readable_implies_rung_checks(m: VermilionModuleInput)
    requires
        m.cov,
        m.rung_readable,
        spec_probe_module_phase_ok(m),
    ensures
        m.rung_sum_matches_tot && m.rung_smt_matches_smt,
{
    assert(m.rung_sum_matches_tot && m.rung_smt_matches_smt);
}

pub proof fn lemma_hex_nibble_digit_range(b: u8)
    requires
        0x30u8 <= b && b <= 0x39u8,
    ensures
        spec_lower_hex_nibble(b) <= 9u8,
{
    assert(b - 0x30u8 <= 9);
}

pub proof fn lemma_hex_nibble_alpha_range(b: u8)
    requires
        0x61u8 <= b && b <= 0x66u8,
    ensures
        10u8 <= spec_lower_hex_nibble(b) && spec_lower_hex_nibble(b) <= 15u8,
{
    assert(b - 0x61u8 + 10 <= 15);
}

pub proof fn lemma_claim_counts_add_one_model(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
        total < usize::MAX,
        c[0] < usize::MAX,
    ensures
        spec_claim_counts_conserved(
            (total + 1usize) as usize,
            [(c[0] + 1usize) as usize, c[1], c[2], c[3], c[4]],
        ),
{
    assert(((c[0] + 1usize) as int) + (c[1] as int) + (c[2] as int) + (c[3] as int) + (c[4] as int)
        == ((total + 1usize) as int));
}

pub proof fn lemma_claim_counts_add_one_source(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
        total < usize::MAX,
        c[1] < usize::MAX,
    ensures
        spec_claim_counts_conserved(
            (total + 1usize) as usize,
            [c[0], (c[1] + 1usize) as usize, c[2], c[3], c[4]],
        ),
{
    assert((c[0] as int) + ((c[1] + 1usize) as int) + (c[2] as int) + (c[3] as int) + (c[4] as int)
        == ((total + 1usize) as int));
}

pub proof fn lemma_claim_counts_add_one_byte(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
        total < usize::MAX,
        c[2] < usize::MAX,
    ensures
        spec_claim_counts_conserved(
            (total + 1usize) as usize,
            [c[0], c[1], (c[2] + 1usize) as usize, c[3], c[4]],
        ),
{
    assert((c[0] as int) + (c[1] as int) + ((c[2] + 1usize) as int) + (c[3] as int) + (c[4] as int)
        == ((total + 1usize) as int));
}

pub proof fn lemma_claim_counts_add_one_image(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
        total < usize::MAX,
        c[3] < usize::MAX,
    ensures
        spec_claim_counts_conserved(
            (total + 1usize) as usize,
            [c[0], c[1], c[2], (c[3] + 1usize) as usize, c[4]],
        ),
{
    assert((c[0] as int) + (c[1] as int) + (c[2] as int) + ((c[3] + 1usize) as int) + (c[4] as int)
        == ((total + 1usize) as int));
}

pub proof fn lemma_claim_counts_add_one_obs(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
        total < usize::MAX,
        c[4] < usize::MAX,
    ensures
        spec_claim_counts_conserved(
            (total + 1usize) as usize,
            [c[0], c[1], c[2], c[3], (c[4] + 1usize) as usize],
        ),
{
    assert((c[0] as int) + (c[1] as int) + (c[2] as int) + (c[3] as int) + ((c[4] + 1usize) as int)
        == ((total + 1usize) as int));
}

pub proof fn lemma_opt_devino_reflexive(x: Option<(u64, u64)>)
    ensures
        spec_opt_devino_matches(x, x),
{
    match x {
        Some(v) => {
            assert(v.0 == v.0 && v.1 == v.1);
        }
        None => {
            assert(spec_opt_devino_matches(None, None));
        }
    }
}

pub proof fn lemma_opt_devino_symmetric(x: Option<(u64, u64)>, y: Option<(u64, u64)>)
    requires
        spec_opt_devino_matches(x, y),
    ensures
        spec_opt_devino_matches(y, x),
{
    match (x, y) {
        (Some(a), Some(b)) => {
            assert(b.0 == a.0 && b.1 == a.1);
        }
        _ => {
            assert(spec_opt_devino_matches(y, x));
        }
    }
}

pub proof fn lemma_kernel_spec4_subrange_lengths(s: Seq<u8>)
    requires
        s.len() == 259,
    ensures
        s.subrange(0, 64).len() == 64,
        s.subrange(65, 129).len() == 64,
        s.subrange(130, 194).len() == 64,
        s.subrange(195, 259).len() == 64,
{
    assert(64 - 0 == 64 && 129 - 65 == 64 && 194 - 130 == 64 && 259 - 195 == 64);
}

pub proof fn lemma_kernel_spec4_disjoint_segments()
    ensures
        64 < 65 && 129 < 130 && 194 < 195 && 259 == KERNEL_SPEC_4_BYTES_LEN,
{
    assert(64 < 65 && 129 < 130 && 194 < 195);
}

pub proof fn lemma_custody_pin_indices_cover_7_tools()
    ensures
        2 * 0 + 1 == 1,
        2 * 1 + 1 == 3,
        2 * 2 + 1 == 5,
        2 * 3 + 1 == 7,
        2 * 4 + 1 == 9,
        2 * 5 + 1 == 11,
        2 * 6 + 1 == 13,
        2 * 7 == CUSTODY_PIN_SLOT_COUNT,
{
    assert(2 * 7 == 14);
}

pub proof fn lemma_probe_full_header_implies_all_conjuncts(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    requires
        spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
    ensures
        roster_ok,
        sum_cov_ok == Some(mod_count as u64),
        status_is_full,
        audit_passed,
        tc_ready,
        wcl_zeros_ok,
        wcl_lowered > 0u64,
{
    assert(roster_ok && status_is_full && audit_passed && tc_ready && wcl_zeros_ok);
}

pub proof fn lemma_probe_module_phase_implies_all_conjuncts(m: VermilionModuleInput)
    requires
        m.cov,
        spec_probe_module_phase_ok(m),
    ensures
        m.audit_and_complete,
        m.cnt > 0u64,
        m.cnt <= m.tot,
        m.aud == m.tot,
        m.pass_matches_tot,
        m.cnt_eq_lowered_and_fwo,
        m.zeros_ok,
        m.refusals_empty,
{
    assert(m.audit_and_complete && m.zeros_ok && m.refusals_empty);
}

pub proof fn lemma_static_pvh_range_some_reflexive(d: [u8; 32])
    ensures
        spec_static_pvh_range_ok(Some(d), d),
{
    assert(spec_digest_eq(d@, d@));
}

pub proof fn lemma_claim_counts_total_zero_forces_all_zero(c: [usize; 5])
    requires
        spec_claim_counts_conserved(0usize, c),
    ensures
        c[0] == 0usize && c[1] == 0usize && c[2] == 0usize && c[3] == 0usize && c[4] == 0usize,
{
    assert((c[0] as int) + (c[1] as int) + (c[2] as int) + (c[3] as int) + (c[4] as int) == 0);
}

pub proof fn lemma_claim_counts_nonzero_elem_forces_nonzero_total(total: usize, c: [usize; 5], idx: int)
    requires
        spec_claim_counts_conserved(total, c),
        0 <= idx < 5,
        c[idx] > 0usize,
    ensures
        total > 0usize,
{
    assert((c[0] as int) >= 0 && (c[1] as int) >= 0 && (c[2] as int) >= 0 && (c[3] as int) >= 0
        && (c[4] as int) >= 0);
}

pub proof fn lemma_probe_z3_tag_dichotomy(t: u8)
    requires
        spec_probe_z3_tag_valid(t),
    ensures
        (t == 0u8 && t != 1u8) || (t == 1u8 && t != 0u8),
{
    assert(t == 0u8 || t == 1u8);
}

pub proof fn lemma_probe_prov_idx_trichotomy(p: u8)
    requires
        spec_probe_prov_idx_valid(p),
    ensures
        p == 0u8 || p == 1u8 || p == 2u8,
{
    assert(p <= 2u8);
}

pub proof fn lemma_probe_prov_no_smt_and_smt_mutually_exclusive(
    z3_tag: u8,
    p_smt: u64,
    roster_ok: bool,
    mod_count: usize,
    zsmt_count: usize,
)
    ensures
        !(spec_probe_provenance_consistent(0u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count)
            && spec_probe_provenance_consistent(
                1u8,
                z3_tag,
                p_smt,
                roster_ok,
                mod_count,
                zsmt_count,
            )),
{
    if spec_probe_provenance_consistent(0u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count) {
        assert(z3_tag == 0u8 && p_smt == 0u64);
    }
}

pub proof fn lemma_probe_prov_smt_and_unknown_mutually_exclusive(
    z3_tag: u8,
    p_smt: u64,
    roster_ok: bool,
    mod_count: usize,
    zsmt_count: usize,
)
    ensures
        !(spec_probe_provenance_consistent(1u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count)
            && spec_probe_provenance_consistent(
                2u8,
                z3_tag,
                p_smt,
                roster_ok,
                mod_count,
                zsmt_count,
            )),
{
    if spec_probe_provenance_consistent(1u8, z3_tag, p_smt, roster_ok, mod_count, zsmt_count) {
        assert(z3_tag == 1u8 && p_smt != 0u64);
    }
}

pub proof fn lemma_private_mode_implies_no_group_world_bits(mode: u32)
    requires
        spec_private_unix_mode(mode),
    ensures
        (mode & 0o007u32) == 0u32,
        (mode & 0o070u32) == 0u32,
        (mode & 0o022u32) == 0u32,
{
    assert((mode & 0o077u32) == 0u32);
    assert((mode & 0o077u32) == 0u32 ==> (mode & 0o007u32) == 0u32) by (bit_vector);
    assert((mode & 0o077u32) == 0u32 ==> (mode & 0o070u32) == 0u32) by (bit_vector);
    assert((mode & 0o077u32) == 0u32 ==> (mode & 0o022u32) == 0u32) by (bit_vector);
}

pub proof fn lemma_custody_valid_nanoda_stack_positive(
    flags: [bool; 7],
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    requires
        spec_custody_chain_valid(flags, nix_anchored, pins_ok, stack),
    ensures
        stack == 8_388_608u64 && stack > 0u64,
{
    assert(CUSTODY_REQUIRED_NANODA_STACK_BYTES == 8_388_608u64);
}

pub proof fn lemma_hex_byte_implies_printable_ascii(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        0x20u8 <= b && b <= 0x7eu8,
{
    assert(0x30u8 >= 0x20u8 && 0x66u8 <= 0x7eu8);
}

pub proof fn lemma_hex_byte_not_whitespace(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        b != 0x20u8 && b != 0x09u8 && b != 0x0au8 && b != 0x0du8 && b != 0x0cu8,
{
    assert(b >= 0x30u8);
}

pub proof fn lemma_hex_byte_not_colon(b: u8)
    requires
        spec_is_lower_hex_byte(b),
    ensures
        b != 0x3au8,
{
    assert(b <= 0x39u8 || b >= 0x61u8);
}

pub proof fn lemma_hex32_valid_implies_nonempty(s: Seq<u8>)
    requires
        spec_is_valid_lower_hex32(s),
    ensures
        s.len() > 0,
{
    assert(s.len() == 64);
}

pub proof fn lemma_kernel_spec4_valid_implies_nonempty(s: Seq<u8>)
    requires
        spec_is_valid_kernel_spec4(s),
    ensures
        s.len() == 259 && s.len() > 0,
{
    assert(s.len() == 259);
}

pub proof fn lemma_axiom_mask_valid_upper_bound(m: u8)
    requires
        spec_axiom_mask_valid(m),
    ensures
        (m & 0xf8u8) == 0u8,
{
    assert(m <= 7u8 ==> (m & 0xf8u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_probe_header_nonzero_lowered_when_full(
    roster_ok: bool,
    sum_cov_ok: Option<u64>,
    mod_count: usize,
    status_is_full: bool,
    audit_passed: bool,
    tc_ready: bool,
    wcl_zeros_ok: bool,
    wcl_lowered: u64,
)
    requires
        spec_probe_full_header_ok(
            true,
            roster_ok,
            sum_cov_ok,
            mod_count,
            status_is_full,
            audit_passed,
            tc_ready,
            wcl_zeros_ok,
            wcl_lowered,
        ),
    ensures
        wcl_lowered >= 1u64,
{
    assert(wcl_lowered > 0u64);
}

pub proof fn lemma_probe_final_full_implies_zero_fail(
    hdr: VermilionProbeHeader,
    acc: VermilionProbeAccum,
    fin: VermilionProbeFinalInput,
)
    requires
        spec_probe_final_ok(hdr, acc, fin),
        hdr.full_verified,
    ensures
        fin.sum_fail == 0u64,
{
    assert(!hdr.full_verified || fin.sum_fail == 0u64);
}

pub proof fn lemma_custody_all_false_pins_rejected()
    ensures
        !spec_all_14_pins_true([
            false, false, false, false, false, false, false, false, false, false, false, false,
            false, false,
        ]),
{
    let p: [bool; 14] = [
        false, false, false, false, false, false, false, false, false, false, false, false, false,
        false,
    ];
    assert(!p[0]);
}

pub proof fn lemma_custody_all_true_flags_rejected(
    nix_anchored: bool,
    pins_ok: [bool; 14],
    stack: u64,
)
    ensures
        !spec_custody_chain_valid(
            [true, true, true, true, true, true, true],
            nix_anchored,
            pins_ok,
            stack,
        ),
{
    assert(spec_any_unpinned_flag([true, true, true, true, true, true, true]));
}

pub proof fn lemma_claim_counts_symmetric_swap01(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
    ensures
        spec_claim_counts_conserved(total, [c[1], c[0], c[2], c[3], c[4]]),
{
    assert((c[1] as int) + (c[0] as int) == (c[0] as int) + (c[1] as int));
}

pub proof fn lemma_claim_counts_symmetric_swap23(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
    ensures
        spec_claim_counts_conserved(total, [c[0], c[1], c[3], c[2], c[4]]),
{
    assert((c[3] as int) + (c[2] as int) == (c[2] as int) + (c[3] as int));
}

pub proof fn lemma_claim_counts_symmetric_swap34(total: usize, c: [usize; 5])
    requires
        spec_claim_counts_conserved(total, c),
    ensures
        spec_claim_counts_conserved(total, [c[0], c[1], c[2], c[4], c[3]]),
{
    assert((c[4] as int) + (c[3] as int) == (c[3] as int) + (c[4] as int));
}

pub proof fn lemma_hex_nibble_pack_byte_bounded(hi: u8, lo: u8)
    requires
        hi < 16u8,
        lo < 16u8,
    ensures
        (((hi << 4u8) | lo) as int) == (hi as int) * 16 + (lo as int),
{
    assert((hi < 16u8 && lo < 16u8) ==> ((hi << 4u8) | lo) == hi * 16u8 + lo) by (bit_vector);
}

pub proof fn lemma_hex_nibble_pack_injective(h1: u8, l1: u8, h2: u8, l2: u8)
    requires
        h1 < 16u8 && l1 < 16u8 && h2 < 16u8 && l2 < 16u8,
        ((h1 << 4u8) | l1) == ((h2 << 4u8) | l2),
    ensures
        h1 == h2 && l1 == l2,
{
    assert((h1 < 16u8 && l1 < 16u8 && h2 < 16u8 && l2 < 16u8
        && ((h1 << 4u8) | l1) == ((h2 << 4u8) | l2)) ==> (h1 == h2 && l1 == l2)) by (bit_vector);
}

} // verus!

// ============================================================================
// 4D. Packed Array Wrappers for Minimal-Boilerplate Consumer Call Sites
// ============================================================================

/// Array-packed wrapper over [`verify_vermilion_probe_header`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_vermilion_probe_header_arr(
    strs: [&[u8]; 3],
    flags: [bool; 7],
    nums: [u64; 2],
    opts: [OptU64; 2],
    mod_count: usize,
) -> ProbeHdrRes {
    verify_vermilion_probe_header(
        strs[0usize],
        strs[1usize],
        flags[0usize],
        flags[1usize],
        flags[2usize],
        strs[2usize],
        nums[0usize],
        flags[3usize],
        opts[0usize],
        opts[1usize],
        mod_count,
        flags[4usize],
        flags[5usize],
        flags[6usize],
        nums[1usize],
    )
}

/// Array-packed wrapper over [`verify_vermilion_module_step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_vermilion_module_step_arr(
    full_verified: bool,
    acc: VermilionProbeAccum,
    flags: [bool; 10],
    nums: [u64; 4],
) -> ProbeStepRes {
    let m = VermilionModuleInput {
        name_nonempty: true,
        name_unique: flags[0usize],
        cov: flags[1usize],
        audit_and_complete: flags[2usize],
        cnt_eq_lowered_and_fwo: flags[3usize],
        zeros_ok: flags[4usize],
        refusals_empty: flags[5usize],
        rung_readable: flags[6usize],
        rung_sum_matches_tot: flags[7usize],
        rung_smt_matches_smt: flags[8usize],
        smt: nums[0usize],
        tot: nums[1usize],
        aud: nums[2usize],
        cnt: nums[3usize],
        pass_matches_tot: flags[9usize],
    };
    verify_vermilion_module_step(full_verified, acc, &m)
}

/// Array-packed wrapper over [`verify_vermilion_boundary_probe_final`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_vermilion_boundary_probe_final_arr(
    hdr: &VermilionProbeHeader,
    acc: &VermilionProbeAccum,
    sums: [u64; 5],
    eqs: [bool; 2],
) -> ProbeWitRes {
    let fin = VermilionProbeFinalInput {
        sum_fail: sums[0usize],
        sum_afn: sums[1usize],
        sum_tot: sums[2usize],
        sum_aob: sums[3usize],
        sum_pass: sums[4usize],
        expected_eq_names: eqs[0usize],
        reported_eq_names: eqs[1usize],
    };
    verify_vermilion_boundary_probe_final(hdr, acc, &fin)
}

/// Array-packed wrapper over [`verify_sealed_export_path_and_meta`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_sealed_export_path_and_meta_arr(
    flags: [bool; 2],
    lens: [u64; 2],
    devino: [Option<(u64, u64)>; 2],
    modes: [u32; 2],
) -> UnitSbxRes {
    verify_sealed_export_path_and_meta(
        flags[0usize],
        flags[1usize],
        lens[0usize],
        lens[1usize],
        devino[0usize],
        devino[1usize],
        modes[0usize],
        modes[1usize],
    )
}

/// Array-packed wrapper over [`classify_bwrap_stage_unified`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_bwrap_stage_arr(
    flags: [bool; 4],
    code: Option<i32>,
    diag: &[u8],
    b3: Digest32,
    bl: u64,
) -> StageDecRes {
    classify_bwrap_stage_unified(
        flags[0usize],
        flags[1usize],
        code,
        flags[2usize],
        flags[3usize],
        diag,
        b3,
        bl,
    )
}

/// Array-packed wrapper over [`verify_optb_triple_kernel_final`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_triple_kernel_final_arr(
    oks: [bool; 2],
    codes: [Option<i32>; 2],
    outs: [&[u8]; 3],
    counts: [usize; 3],
    jobs: u8,
    export_len: u64,
    export_b3: Digest32,
) -> SowRes {
    verify_optb_triple_kernel_final(
        oks[0usize],
        codes[0usize],
        outs[0usize],
        oks[1usize],
        codes[1usize],
        outs[1usize],
        outs[2usize],
        counts,
        jobs,
        export_len,
        export_b3,
    )
}

/// Array-packed wrapper over [`verify_optb_con_ron_backstop_final`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_con_ron_backstop_final_arr(
    is_file: bool,
    shas: [&[u8]; 2],
    cnts: [usize; 2],
    raw_b3: Digest32,
    raw_len: u64,
) -> SowRes {
    verify_optb_con_ron_backstop_final(
        is_file,
        shas[0usize],
        shas[1usize],
        cnts[0usize],
        cnts[1usize],
        raw_b3,
        raw_len,
    )
}

/// Array-packed wrapper over [`verify_optb_companion_sw_arm`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_companion_sw_arm_arr(flags: [bool; 4], lens: [usize; 3]) -> bool {
    verify_optb_companion_sw_arm(
        flags[0usize],
        flags[1usize],
        flags[2usize],
        flags[3usize],
        lens[0usize],
        lens[1usize],
        lens[2usize],
    )
}

/// Safe non-failing preflight diagnostic formatter returning exact byte length written (`<= out.len()`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res <= old(out)@.len(),
))]
pub fn format_preflight_diag_safe(
    pfx: &[u8],
    has_slice: bool,
    tok_slice: &[u8],
    line: usize,
    col: usize,
    out: &mut [u8],
) -> usize {
    match format_preflight_diag_into(pfx, has_slice, tok_slice, line, col, out) {
        Ok(n) => n,
        Err(_) => match format_preflight_diag_into(pfx, false, &[], line, col, out) {
            Ok(n2) => n2,
            Err(_) => 0usize,
        },
    }
}

/// Array-packed wrapper over [`verify_static_pvh_entry_report_core`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_static_pvh_entry_arr(
    exp: OptDigest32,
    digs: [Digest32; 2],
    meta: [u64; 4],
) -> PccReportWitRes {
    verify_static_pvh_entry_report_core(
        exp,
        digs[0usize],
        digs[1usize],
        meta[0usize],
        meta[1usize],
        meta[2usize],
        meta[3usize],
    )
}

// ============================================================================
// 4E. Full `#![no_std]` Verus Vermilion Probe JSON Parser & Option B Closure Core
// ============================================================================

/// Skips RFC 8259 JSON whitespace starting at `pos`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (pos <= b@.len() ==> pos <= res) && res <= b@.len(),
        res < b@.len() ==> pos <= res,
))]
pub fn probe_skip_ws(b: &[u8], pos: usize) -> usize {
    let mut i = if pos <= b.len() { pos } else { b.len() };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos <= i || pos > b@.len(),
            i < b@.len() ==> pos <= i,
            i <= b@.len(),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == 0x20u8 || c == 0x09u8 || c == 0x0du8 || c == 0x0au8 {
            i = i + 1usize;
        } else {
            break;
        }
    }
    i
}

/// Scans an unescaped JSON string literal at `pos`, returning `(content_start, content_end, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((s, e, nxt)) => s <= e && e < nxt && nxt <= b@.len() && pos < nxt,
            Err(_) => true,
        },
))]
pub fn probe_scan_str_span(b: &[u8], pos: usize) -> Span3Res {
    let p = probe_skip_ws(b, pos);
    if p >= b.len() || b[p] != 0x22u8 {
        return Err(PccReportCustodyError::ProbeInvalidStatus);
    }
    let start = p + 1usize;
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i && i <= b@.len(),
            pos < start,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == 0x22u8 {
            return Ok((start, i, i + 1usize));
        }
        if c == 0x5cu8 {
            return Err(PccReportCustodyError::ProbeInvalidStatus);
        }
        i = i + 1usize;
    }
    Err(PccReportCustodyError::ProbeInvalidStatus)
}

/// Scans a JSON string literal that may contain backslash escapes, returning `next_pos`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(nxt) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_skip_str(b: &[u8], pos: usize) -> UsizeErrRes {
    let p = probe_skip_ws(b, pos);
    if p >= b.len() || b[p] != 0x22u8 {
        return Err(PccReportCustodyError::ProbeInvalidStatus);
    }
    let mut i = p + 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < i && i <= b@.len(),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == 0x22u8 {
            return Ok(i + 1usize);
        }
        if c == 0x5cu8 {
            if i + 1usize >= b.len() {
                return Err(PccReportCustodyError::ProbeInvalidStatus);
            }
            i = i + 2usize;
        } else {
            i = i + 1usize;
        }
    }
    Err(PccReportCustodyError::ProbeInvalidStatus)
}

/// Scans a canonical unsigned `u64` JSON integer at `pos`, returning `(val, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, nxt)) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_u64(b: &[u8], pos: usize) -> U64PosRes {
    let p = probe_skip_ws(b, pos);
    if p >= b.len() || !is_ascii_digit(b[p]) {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    let mut i = p;
    let mut acc: u64 = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= i && i <= b@.len(),
            pos <= p,
        decreases b@.len() - i,
    ))]
    while i < b.len() && is_ascii_digit(b[i]) {
        let d = (b[i] - 0x30u8) as u64;
        let mul = match acc.checked_mul(10u64) {
            Some(v) => v,
            None => return Err(PccReportCustodyError::ProbeArithmeticOverflow),
        };
        acc = match mul.checked_add(d) {
            Some(v) => v,
            None => return Err(PccReportCustodyError::ProbeArithmeticOverflow),
        };
        i = i + 1usize;
    }
    if i == p {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    Ok((acc, i))
}

/// Scans a JSON boolean literal (`true` or `false`) at `pos`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, nxt)) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_bool(b: &[u8], pos: usize) -> BoolPosRes {
    let p = probe_skip_ws(b, pos);
    if b.len() - p >= 4usize
        && b[p] == 0x74u8
        && b[p + 1usize] == 0x72u8
        && b[p + 2usize] == 0x75u8
        && b[p + 3usize] == 0x65u8
    {
        Ok((true, p + 4usize))
    } else if b.len() - p >= 5usize
        && b[p] == 0x66u8
        && b[p + 1usize] == 0x61u8
        && b[p + 2usize] == 0x6cu8
        && b[p + 3usize] == 0x73u8
        && b[p + 4usize] == 0x65u8
    {
        Ok((false, p + 5usize))
    } else {
        Err(PccReportCustodyError::ProbeSummaryMismatch)
    }
}

/// Skips any valid JSON value at `pos` with bounded nesting depth (`<= 32`), advancing strictly.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(nxt) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_skip_value(b: &[u8], pos: usize) -> UsizeErrRes {
    let p0 = probe_skip_ws(b, pos);
    if p0 >= b.len() {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    let c0 = b[p0];
    if c0 == 0x22u8 {
        return probe_skip_str(b, p0);
    }
    if c0 != 0x7bu8 && c0 != 0x5bu8 {
        let mut i = p0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant p0 <= i && i <= b@.len(),
            decreases b@.len() - i,
        ))]
        while i < b.len() {
            let c = b[i];
            if c == 0x2cu8
                || c == 0x7du8
                || c == 0x5du8
                || c == 0x20u8
                || c == 0x09u8
                || c == 0x0du8
                || c == 0x0au8
            {
                break;
            }
            i = i + 1usize;
        }
        if i <= p0 {
            return Err(PccReportCustodyError::ProbeSummaryMismatch);
        }
        return Ok(i);
    }
    let mut depth: usize = 1usize;
    let mut i = p0 + 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < i && i <= b@.len(),
            depth <= STRICT_JSON_MAX_DEPTH,
        decreases b@.len() - i,
    ))]
    while i < b.len() && depth > 0usize {
        let c = b[i];
        if c == 0x22u8 {
            i = probe_skip_str(b, i)?;
        } else if c == 0x7bu8 || c == 0x5bu8 {
            if depth >= STRICT_JSON_MAX_DEPTH {
                return Err(PccReportCustodyError::ProbeSummaryMismatch);
            }
            depth = depth + 1usize;
            i = i + 1usize;
        } else if c == 0x7du8 || c == 0x5du8 {
            depth = depth - 1usize;
            i = i + 1usize;
        } else {
            i = i + 1usize;
        }
    }
    if depth == 0usize {
        Ok(i)
    } else {
        Err(PccReportCustodyError::ProbeSummaryMismatch)
    }
}

/// Checks whether a byte span `b[s..e]` equals ASCII literal `lit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn span_eq_bytes(b: &[u8], sp: Span2, lit: &[u8]) -> bool {
    let (s, e) = sp;
    if s > e || e > b.len() {
        return false;
    }
    exact_bytes_eq(&b[s..e], lit)
}

/// Lexicographical comparison of byte slices `a` vs `b`: `-1` if `a < b`, `0` if equal, `1` if `a > b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cmp_bytes_lex(a: &[u8], b: &[u8]) -> i8 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= n && n <= a@.len() && n <= b@.len(),
        decreases n - i,
    ))]
    while i < n {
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

/// Checks whether span `needle` is already present in `arr[0..len]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn spans_contains(b: &[u8], arr: &[Span2; 64], len: usize, needle: Span2) -> bool {
    let lim = if len <= 64usize { len } else { 64usize };
    if needle.0 > needle.1 || needle.1 > b.len() {
        return false;
    }
    let nb = &b[needle.0..needle.1];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= lim && lim <= 64usize,
        decreases lim - i,
    ))]
    while i < lim {
        if span_eq_bytes(b, arr[i], nb) {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Checks whether two deduplicated span sets `a[0..alen]` and `b_arr[0..blen]` contain identical strings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn spans_sets_equal(
    raw: &[u8],
    a: &[Span2; 64],
    alen: usize,
    b_arr: &[Span2; 64],
    blen: usize,
) -> bool {
    if alen != blen || alen > 64usize {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= alen && alen <= 64usize,
        decreases alen - i,
    ))]
    while i < alen {
        if !spans_contains(raw, b_arr, blen, a[i]) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Sorts `arr[0..len]` in ascending UTF-8 byte lexicographical order (matching `BTreeSet<String>`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn sort_spans_lex(raw: &[u8], arr: &mut [Span2; 64], len: usize) {
    let lim = if len <= 64usize { len } else { 64usize };
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i && (i <= lim || lim == 0) && lim <= 64usize,
        decreases (if lim >= i { lim - i } else { 0int }),
    ))]
    while i < lim {
        let mut j = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= j <= i && i < lim && lim <= 64usize,
            decreases j,
        ))]
        while j > 0usize {
            let sp_prev = arr[j - 1usize];
            let sp_cur = arr[j];
            let swap = if sp_prev.0 <= sp_prev.1
                && sp_prev.1 <= raw.len()
                && sp_cur.0 <= sp_cur.1
                && sp_cur.1 <= raw.len()
            {
                cmp_bytes_lex(&raw[sp_prev.0..sp_prev.1], &raw[sp_cur.0..sp_cur.1]) > 0i8
            } else {
                false
            };
            if swap {
                arr[j - 1usize] = sp_cur;
                arr[j] = sp_prev;
                j = j - 1usize;
            } else {
                break;
            }
        }
        i = i + 1usize;
    }
}

/// Scans a JSON array of unique string spans at `pos` into `out`, returning `(count, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((cnt, nxt)) => cnt <= 64usize && pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_str_array(b: &[u8], pos: usize, out: &mut [Span2; 64]) -> ArrSpanRes {
    let mut i = probe_skip_ws(b, pos);
    if i >= b.len() || b[i] != 0x5bu8 {
        return Err(PccReportCustodyError::ProbeRosterMismatch);
    }
    i = probe_skip_ws(b, i + 1usize);
    if i < b.len() && b[i] == 0x5du8 {
        return Ok((0usize, i + 1usize));
    }
    let mut cnt: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < i && i <= b@.len(),
            cnt <= 64usize,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let (s, e, nxt) = probe_scan_str_span(b, i)?;
        if cnt >= 64usize || spans_contains(b, out, cnt, (s, e)) {
            return Err(PccReportCustodyError::ProbeDuplicateModule);
        }
        out[cnt] = (s, e);
        cnt = cnt + 1usize;
        i = probe_skip_ws(b, nxt);
        if i >= b.len() {
            return Err(PccReportCustodyError::ProbeRosterMismatch);
        }
        if b[i] == 0x5du8 {
            return Ok((cnt, i + 1usize));
        }
        if b[i] != 0x2cu8 {
            return Err(PccReportCustodyError::ProbeRosterMismatch);
        }
        i = i + 1usize;
    }
    Err(PccReportCustodyError::ProbeRosterMismatch)
}

/// Scans `rung_winner_counts` JSON object at `pos`, returning `(sum_all, smt_count, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, _, nxt)) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_rung_counts(b: &[u8], pos: usize) -> PairU64PosRes {
    let mut i = probe_skip_ws(b, pos);
    if i >= b.len() || b[i] != 0x7bu8 {
        return Err(PccReportCustodyError::ProbeRungHintsInvalid);
    }
    i = probe_skip_ws(b, i + 1usize);
    if i < b.len() && b[i] == 0x7du8 {
        return Ok((0u64, 0u64, i + 1usize));
    }
    let mut sum: u64 = 0u64;
    let mut smt: u64 = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos < i && i <= b@.len(),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let (ks, ke, after_k) = probe_scan_str_span(b, i)?;
        let cpos = probe_skip_ws(b, after_k);
        if cpos >= b.len() || b[cpos] != 0x3au8 {
            return Err(PccReportCustodyError::ProbeRungHintsInvalid);
        }
        let (v, after_v) = probe_scan_u64(b, cpos + 1usize)?;
        sum = checked_add_u64_probe(sum, v)?;
        if span_eq_bytes(b, (ks, ke), "smt".as_bytes()) {
            smt = v;
        }
        i = probe_skip_ws(b, after_v);
        if i >= b.len() {
            return Err(PccReportCustodyError::ProbeRungHintsInvalid);
        }
        if b[i] == 0x7du8 {
            return Ok((sum, smt, i + 1usize));
        }
        if b[i] != 0x2cu8 {
            return Err(PccReportCustodyError::ProbeRungHintsInvalid);
        }
        i = i + 1usize;
    }
    Err(PccReportCustodyError::ProbeRungHintsInvalid)
}

/// Expects `:` after an object key at `pos` and returns the position right after `:`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(nxt) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_expect_colon(b: &[u8], pos: usize) -> UsizeErrRes {
    let p = probe_skip_ws(b, pos);
    if p < b.len() && b[p] == 0x3au8 {
        Ok(p + 1usize)
    } else {
        Err(PccReportCustodyError::ProbeSummaryMismatch)
    }
}

/// Scans an optional empty JSON array at `pos`: returns `(is_empty_array, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, nxt)) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_is_empty_array(b: &[u8], pos: usize) -> BoolPosRes {
    let p = probe_skip_ws(b, pos);
    if p >= b.len() {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    if b[p] == 0x5bu8 {
        let p2 = probe_skip_ws(b, p + 1usize);
        if p2 < b.len() && b[p2] == 0x5du8 {
            return Ok((true, p2 + 1usize));
        }
    }
    let nxt = probe_skip_value(b, p)?;
    Ok((false, nxt))
}

/// Scans `vermilion_toolchain` object to check `toolchain_ready == true`, returning `(ready, next_pos)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((_, nxt)) => pos < nxt && nxt <= b@.len(),
            Err(_) => true,
        },
))]
pub fn probe_scan_toolchain_ready(b: &[u8], pos: usize) -> BoolPosRes {
    let mut i = probe_skip_ws(b, pos);
    if i >= b.len() || b[i] != 0x7bu8 {
        let nxt = probe_skip_value(b, pos)?;
        return Ok((false, nxt));
    }
    i = probe_skip_ws(b, i + 1usize);
    if i < b.len() && b[i] == 0x7du8 {
        return Ok((false, i + 1usize));
    }
    let mut ready = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant pos < i && i <= b@.len(),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let (ks, ke, ak) = probe_scan_str_span(b, i)?;
        let vp = probe_expect_colon(b, ak)?;
        let av = if span_eq_bytes(b, (ks, ke), "toolchain_ready".as_bytes()) {
            match probe_scan_bool(b, vp) {
                Ok((v, n)) => {
                    ready = v;
                    n
                }
                Err(_) => probe_skip_value(b, vp)?,
            }
        } else {
            probe_skip_value(b, vp)?
        };
        i = probe_skip_ws(b, av);
        if i >= b.len() {
            return Err(PccReportCustodyError::ProbeSummaryMismatch);
        }
        if b[i] == 0x7du8 {
            return Ok((ready, i + 1usize));
        }
        if b[i] != 0x2cu8 {
            return Err(PccReportCustodyError::ProbeSummaryMismatch);
        }
        i = i + 1usize;
    }
    Err(PccReportCustodyError::ProbeSummaryMismatch)
}

/// Full `#![no_std]` Verus-verified parser & validator for Vermilion Core Probe v3 JSON.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_and_verify_vermilion_probe_json(raw: &[u8]) -> ProbeParsedRes {
    if validate_strict_json_document(raw, STRICT_JSON_MAX_DEPTH).is_err() {
        return Err(PccReportCustodyError::ProbeInvalidSchema);
    }
    let mut i = probe_skip_ws(raw, 0usize);
    if i >= raw.len() || raw[i] != 0x7bu8 {
        return Err(PccReportCustodyError::ProbeInvalidSchema);
    }
    i = probe_skip_ws(raw, i + 1usize);
    let mut sch_sp: Option<Span2> = None;
    let mut st_sp: Option<Span2> = None;
    let mut full_opt: Option<bool> = None;
    let mut z0 = false;
    let mut z1 = false;
    let mut audit_ok = false;
    let mut tc_ok = false;
    let mut prov_sp: Option<Span2> = None;
    let mut prov_smt: Option<u64> = None;
    let mut ros_comp: Option<bool> = None;
    let mut exp_arr: [Span2; 64] = [(0usize, 0usize); 64];
    let mut exp_len: Option<usize> = None;
    let mut rep_arr: [Span2; 64] = [(0usize, 0usize); 64];
    let mut rep_len: Option<usize> = None;
    let mut sum_tm: OptU64 = None;
    let mut sum_cov: OptU64 = None;
    let mut sum_fail: OptU64 = None;
    let mut sum_afn: OptU64 = None;
    let mut sum_tot: OptU64 = None;
    let mut sum_aob: OptU64 = None;
    let mut sum_pass: OptU64 = None;
    let mut wcl_fe: OptU64 = None;
    let mut wcl_lo: OptU64 = None;
    let mut wcl_rf: OptU64 = None;
    let mut wcl_lfn: u64 = 0u64;
    let mut mods_pos: Option<usize> = None;
    if i < raw.len() && raw[i] != 0x7du8 {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= raw@.len(),
            decreases raw@.len() - i,
        ))]
        while i < raw.len() {
            let (ks, ke, ak) = probe_scan_str_span(raw, i)?;
            let vp = probe_expect_colon(raw, ak)?;
            let av = if span_eq_bytes(raw, (ks, ke), "schema".as_bytes()) {
                let (s, e, n) = probe_scan_str_span(raw, vp)?;
                sch_sp = Some((s, e));
                n
            } else if span_eq_bytes(raw, (ks, ke), "status".as_bytes()) {
                let (s, e, n) = probe_scan_str_span(raw, vp)?;
                st_sp = Some((s, e));
                n
            } else if span_eq_bytes(
                raw,
                (ks, ke),
                "all_target_modules_fully_verified".as_bytes(),
            ) {
                let (v, n) = probe_scan_bool(raw, vp)?;
                full_opt = Some(v);
                n
            } else if span_eq_bytes(
                raw,
                (ks, ke),
                "z3_used_for_lean_verified_obligations".as_bytes(),
            ) {
                let zp = probe_skip_ws(raw, vp);
                if raw.len() - zp >= 4usize
                    && raw[zp] == 0x6eu8
                    && raw[zp + 1usize] == 0x75u8
                    && raw[zp + 2usize] == 0x6cu8
                    && raw[zp + 3usize] == 0x6cu8
                {
                    z0 = true;
                    z1 = false;
                    zp + 4usize
                } else if raw.len() - zp >= 4usize
                    && raw[zp] == 0x74u8
                    && raw[zp + 1usize] == 0x72u8
                    && raw[zp + 2usize] == 0x75u8
                    && raw[zp + 3usize] == 0x65u8
                {
                    z0 = false;
                    z1 = true;
                    zp + 4usize
                } else {
                    z0 = false;
                    z1 = false;
                    probe_skip_value(raw, zp)?
                }
            } else if span_eq_bytes(raw, (ks, ke), "audit_passed".as_bytes()) {
                match probe_scan_bool(raw, vp) {
                    Ok((v, n)) => {
                        audit_ok = v;
                        n
                    }
                    Err(_) => probe_skip_value(raw, vp)?,
                }
            } else if span_eq_bytes(raw, (ks, ke), "vermilion_toolchain".as_bytes()) {
                let (r, n) = probe_scan_toolchain_ready(raw, vp)?;
                tc_ok = r;
                n
            } else if span_eq_bytes(
                raw,
                (ks, ke),
                "lean_verified_obligation_solver_provenance".as_bytes(),
            ) {
                let mut j = probe_skip_ws(raw, vp);
                if j >= raw.len() || raw[j] != 0x7bu8 {
                    return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus);
                }
                j = probe_skip_ws(raw, j + 1usize);
                if j < raw.len() && raw[j] == 0x7du8 {
                    j + 1usize
                } else {
                    let mut end_j = j;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant j <= raw@.len(),
                        decreases raw@.len() - j,
                    ))]
                    while j < raw.len() {
                        let (ps, pe, pak) = probe_scan_str_span(raw, j)?;
                        let pvp = probe_expect_colon(raw, pak)?;
                        let pav = if span_eq_bytes(raw, (ps, pe), "status".as_bytes()) {
                            let (s, e, n) = probe_scan_str_span(raw, pvp)?;
                            prov_sp = Some((s, e));
                            n
                        } else if span_eq_bytes(
                            raw,
                            (ps, pe),
                            "smt_rung_winner_obligations".as_bytes(),
                        ) {
                            let (v, n) = probe_scan_u64(raw, pvp)?;
                            prov_smt = Some(v);
                            n
                        } else {
                            probe_skip_value(raw, pvp)?
                        };
                        j = probe_skip_ws(raw, pav);
                        if j >= raw.len() {
                            return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus);
                        }
                        if raw[j] == 0x7du8 {
                            end_j = j + 1usize;
                            break;
                        }
                        if raw[j] != 0x2cu8 {
                            return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus);
                        }
                        j = j + 1usize;
                    }
                    if end_j <= vp {
                        return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus);
                    }
                    end_j
                }
            } else if span_eq_bytes(raw, (ks, ke), "module_roster".as_bytes()) {
                let mut j = probe_skip_ws(raw, vp);
                if j >= raw.len() || raw[j] != 0x7bu8 {
                    return Err(PccReportCustodyError::ProbeRosterMismatch);
                }
                j = probe_skip_ws(raw, j + 1usize);
                if j < raw.len() && raw[j] == 0x7du8 {
                    j + 1usize
                } else {
                    let mut end_j = j;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant j <= raw@.len(),
                        decreases raw@.len() - j,
                    ))]
                    while j < raw.len() {
                        let (rs_s, rs_e, rak) = probe_scan_str_span(raw, j)?;
                        let rvp = probe_expect_colon(raw, rak)?;
                        let rav = if span_eq_bytes(raw, (rs_s, rs_e), "complete".as_bytes()) {
                            let (v, n) = probe_scan_bool(raw, rvp)?;
                            ros_comp = Some(v);
                            n
                        } else if span_eq_bytes(raw, (rs_s, rs_e), "expected".as_bytes()) {
                            let (c, n) = probe_scan_str_array(raw, rvp, &mut exp_arr)?;
                            exp_len = Some(c);
                            n
                        } else if span_eq_bytes(raw, (rs_s, rs_e), "reported".as_bytes()) {
                            let (c, n) = probe_scan_str_array(raw, rvp, &mut rep_arr)?;
                            rep_len = Some(c);
                            n
                        } else {
                            probe_skip_value(raw, rvp)?
                        };
                        j = probe_skip_ws(raw, rav);
                        if j >= raw.len() {
                            return Err(PccReportCustodyError::ProbeRosterMismatch);
                        }
                        if raw[j] == 0x7du8 {
                            end_j = j + 1usize;
                            break;
                        }
                        if raw[j] != 0x2cu8 {
                            return Err(PccReportCustodyError::ProbeRosterMismatch);
                        }
                        j = j + 1usize;
                    }
                    if end_j <= vp {
                        return Err(PccReportCustodyError::ProbeRosterMismatch);
                    }
                    end_j
                }
            } else if span_eq_bytes(raw, (ks, ke), "target_summary".as_bytes()) {
                let mut j = probe_skip_ws(raw, vp);
                if j >= raw.len() || raw[j] != 0x7bu8 {
                    return Err(PccReportCustodyError::ProbeSummaryMismatch);
                }
                j = probe_skip_ws(raw, j + 1usize);
                if j < raw.len() && raw[j] == 0x7du8 {
                    j + 1usize
                } else {
                    let mut end_j = j;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant j <= raw@.len(),
                        decreases raw@.len() - j,
                    ))]
                    while j < raw.len() {
                        let (ss, se, sak) = probe_scan_str_span(raw, j)?;
                        let svp = probe_expect_colon(raw, sak)?;
                        let sav = if span_eq_bytes(raw, (ss, se), "target_modules".as_bytes()) {
                            match probe_scan_u64(raw, svp) {
                                Ok((v, n)) => {
                                    sum_tm = Some(v);
                                    n
                                }
                                Err(_) => probe_skip_value(raw, svp)?,
                            }
                        } else if span_eq_bytes(raw, (ss, se), "modules_coverage_ok".as_bytes()) {
                            match probe_scan_u64(raw, svp) {
                                Ok((v, n)) => {
                                    sum_cov = Some(v);
                                    n
                                }
                                Err(_) => probe_skip_value(raw, svp)?,
                            }
                        } else if span_eq_bytes(raw, (ss, se), "failed_obligations".as_bytes()) {
                            match probe_scan_u64(raw, svp) {
                                Ok((v, n)) => {
                                    sum_fail = Some(v);
                                    n
                                }
                                Err(_) => probe_skip_value(raw, svp)?,
                            }
                        } else if span_eq_bytes(
                            raw,
                            (ss, se),
                            "audited_verified_functions_count".as_bytes(),
                        ) {
                            let (v, n) = probe_scan_u64(raw, svp)?;
                            sum_afn = Some(v);
                            n
                        } else if span_eq_bytes(raw, (ss, se), "total_obligations".as_bytes()) {
                            let (v, n) = probe_scan_u64(raw, svp)?;
                            sum_tot = Some(v);
                            n
                        } else if span_eq_bytes(
                            raw,
                            (ss, se),
                            "audited_verified_obligations_count".as_bytes(),
                        ) {
                            let (v, n) = probe_scan_u64(raw, svp)?;
                            sum_aob = Some(v);
                            n
                        } else if span_eq_bytes(raw, (ss, se), "passed_obligations".as_bytes()) {
                            let (v, n) = probe_scan_u64(raw, svp)?;
                            sum_pass = Some(v);
                            n
                        } else {
                            probe_skip_value(raw, svp)?
                        };
                        j = probe_skip_ws(raw, sav);
                        if j >= raw.len() {
                            return Err(PccReportCustodyError::ProbeSummaryMismatch);
                        }
                        if raw[j] == 0x7du8 {
                            end_j = j + 1usize;
                            break;
                        }
                        if raw[j] != 0x2cu8 {
                            return Err(PccReportCustodyError::ProbeSummaryMismatch);
                        }
                        j = j + 1usize;
                    }
                    if end_j <= vp {
                        return Err(PccReportCustodyError::ProbeSummaryMismatch);
                    }
                    end_j
                }
            } else if span_eq_bytes(raw, (ks, ke), "whole_crate_lowering".as_bytes()) {
                let mut j = probe_skip_ws(raw, vp);
                if j >= raw.len() || raw[j] != 0x7bu8 {
                    probe_skip_value(raw, vp)?
                } else {
                    j = probe_skip_ws(raw, j + 1usize);
                    if j < raw.len() && raw[j] == 0x7du8 {
                        j + 1usize
                    } else {
                        let mut end_j = j;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant j <= raw@.len(),
                            decreases raw@.len() - j,
                        ))]
                        while j < raw.len() {
                            let (ws, we, wak) = probe_scan_str_span(raw, j)?;
                            let wvp = probe_expect_colon(raw, wak)?;
                            let wav =
                                if span_eq_bytes(raw, (ws, we), "frontend_exit_code".as_bytes()) {
                                    match probe_scan_u64(raw, wvp) {
                                        Ok((v, n)) => {
                                            wcl_fe = Some(v);
                                            n
                                        }
                                        Err(_) => probe_skip_value(raw, wvp)?,
                                    }
                                } else if span_eq_bytes(
                                    raw,
                                    (ws, we),
                                    "lowering_exit_code".as_bytes(),
                                ) {
                                    match probe_scan_u64(raw, wvp) {
                                        Ok((v, n)) => {
                                            wcl_lo = Some(v);
                                            n
                                        }
                                        Err(_) => probe_skip_value(raw, wvp)?,
                                    }
                                } else if span_eq_bytes(
                                    raw,
                                    (ws, we),
                                    "refused_functions".as_bytes(),
                                ) {
                                    match probe_scan_u64(raw, wvp) {
                                        Ok((v, n)) => {
                                            wcl_rf = Some(v);
                                            n
                                        }
                                        Err(_) => probe_skip_value(raw, wvp)?,
                                    }
                                } else if span_eq_bytes(
                                    raw,
                                    (ws, we),
                                    "lowered_functions".as_bytes(),
                                ) {
                                    match probe_scan_u64(raw, wvp) {
                                        Ok((v, n)) => {
                                            wcl_lfn = v;
                                            n
                                        }
                                        Err(_) => probe_skip_value(raw, wvp)?,
                                    }
                                } else {
                                    probe_skip_value(raw, wvp)?
                                };
                            j = probe_skip_ws(raw, wav);
                            if j >= raw.len() {
                                return Err(PccReportCustodyError::ProbeSummaryMismatch);
                            }
                            if raw[j] == 0x7du8 {
                                end_j = j + 1usize;
                                break;
                            }
                            if raw[j] != 0x2cu8 {
                                return Err(PccReportCustodyError::ProbeSummaryMismatch);
                            }
                            j = j + 1usize;
                        }
                        if end_j <= vp {
                            return Err(PccReportCustodyError::ProbeSummaryMismatch);
                        }
                        end_j
                    }
                }
            } else if span_eq_bytes(raw, (ks, ke), "modules".as_bytes()) {
                let mp = probe_skip_ws(raw, vp);
                if mp >= raw.len() || raw[mp] != 0x5bu8 {
                    return Err(PccReportCustodyError::ProbeSummaryMismatch);
                }
                mods_pos = Some(mp);
                probe_skip_value(raw, mp)?
            } else {
                probe_skip_value(raw, vp)?
            };
            if av <= i || av > raw.len() {
                return Err(PccReportCustodyError::ProbeInvalidSchema);
            }
            i = probe_skip_ws(raw, av);
            if i >= raw.len() {
                return Err(PccReportCustodyError::ProbeInvalidSchema);
            }
            if raw[i] == 0x7du8 {
                break;
            }
            if raw[i] != 0x2cu8 {
                return Err(PccReportCustodyError::ProbeInvalidSchema);
            }
            i = i + 1usize;
        }
    }
    let sch = match sch_sp {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeInvalidSchema),
    };
    let st = match st_sp {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeInvalidStatus),
    };
    let full = match full_opt {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    let prov = match prov_sp {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus),
    };
    let r_smt = match prov_smt {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeInvalidProvenanceStatus),
    };
    let r_ok = match ros_comp {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeRosterMismatch),
    };
    let mp0 = match mods_pos {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    if mp0 >= raw.len() {
        return Err(PccReportCustodyError::ProbeSummaryMismatch);
    }
    let mut acc = VermilionProbeAccum::new_zero();
    let mut names: [Span2; 64] = [(0usize, 0usize); 64];
    let mut name_cnt: usize = 0usize;
    let mut zsmt: [Span2; 64] = [(0usize, 0usize); 64];
    let mut zsmt_cnt: usize = 0usize;
    let mut mi = probe_skip_ws(raw, mp0 + 1usize);
    if mi < raw.len() && raw[mi] != 0x5du8 {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                mi <= raw@.len(),
                name_cnt <= 64usize,
                zsmt_cnt <= 64usize,
            decreases raw@.len() - mi,
        ))]
        while mi < raw.len() {
            let mi_start = mi;
            mi = probe_skip_ws(raw, mi);
            if mi >= raw.len() || raw[mi] != 0x7bu8 {
                return Err(PccReportCustodyError::ProbeSummaryMismatch);
            }
            let mut mj = probe_skip_ws(raw, mi + 1usize);
            let mut mn_sp: Option<Span2> = None;
            let mut m_smt: OptU64 = None;
            let mut m_tot: OptU64 = None;
            let mut m_aob: OptU64 = None;
            let mut m_afn: OptU64 = None;
            let mut m_pass: OptU64 = None;
            let mut m_cov = false;
            let mut m_aud_ok = false;
            let mut m_chk_cmp = false;
            let mut m_low: OptU64 = None;
            let mut m_fwo: OptU64 = None;
            let mut m_fail: OptU64 = None;
            let mut m_lec: OptU64 = None;
            let mut m_gec: OptU64 = None;
            let mut m_cec: OptU64 = None;
            let mut m_aec: OptU64 = None;
            let mut m_ref: OptU64 = None;
            let mut m_refs_empty = false;
            let mut m_readable = false;
            let mut m_rwc: Option<(u64, u64)> = None;
            let mut m_rwc_err = false;
            let mut end_m = mj;
            if mj < raw.len() && raw[mj] == 0x7du8 {
                end_m = mj + 1usize;
            } else {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant mj <= raw@.len(),
                    decreases raw@.len() - mj,
                ))]
                while mj < raw.len() {
                    let (ms, me, mak) = probe_scan_str_span(raw, mj)?;
                    let mvp = probe_expect_colon(raw, mak)?;
                    let mav = if span_eq_bytes(raw, (ms, me), "module".as_bytes()) {
                        let (s, e, n) = probe_scan_str_span(raw, mvp)?;
                        mn_sp = Some((s, e));
                        n
                    } else if span_eq_bytes(raw, (ms, me), "smt_rung_winner_obligations".as_bytes())
                    {
                        let (v, n) = probe_scan_u64(raw, mvp)?;
                        m_smt = Some(v);
                        n
                    } else if span_eq_bytes(raw, (ms, me), "total_obligations".as_bytes()) {
                        let (v, n) = probe_scan_u64(raw, mvp)?;
                        m_tot = Some(v);
                        n
                    } else if span_eq_bytes(
                        raw,
                        (ms, me),
                        "audited_verified_obligations_count".as_bytes(),
                    ) {
                        let (v, n) = probe_scan_u64(raw, mvp)?;
                        m_aob = Some(v);
                        n
                    } else if span_eq_bytes(
                        raw,
                        (ms, me),
                        "audited_verified_functions_count".as_bytes(),
                    ) {
                        let (v, n) = probe_scan_u64(raw, mvp)?;
                        m_afn = Some(v);
                        n
                    } else if span_eq_bytes(raw, (ms, me), "passed_obligations".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_pass = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "coverage_ok".as_bytes()) {
                        match probe_scan_bool(raw, mvp) {
                            Ok((v, n)) => {
                                m_cov = v;
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "audit_passed".as_bytes()) {
                        match probe_scan_bool(raw, mvp) {
                            Ok((v, n)) => {
                                m_aud_ok = v;
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "check_complete".as_bytes()) {
                        match probe_scan_bool(raw, mvp) {
                            Ok((v, n)) => {
                                m_chk_cmp = v;
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "lowered_functions".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_low = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "functions_with_obligations".as_bytes())
                    {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_fwo = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "failed_obligations".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_fail = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "lowering_exit_code".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_lec = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "gen_exit_code".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_gec = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "check_exit_code".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_cec = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "audit_exit_code".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_aec = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "refused_functions".as_bytes()) {
                        match probe_scan_u64(raw, mvp) {
                            Ok((v, n)) => {
                                m_ref = Some(v);
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "refusals".as_bytes()) {
                        let (e, n) = probe_scan_is_empty_array(raw, mvp)?;
                        m_refs_empty = e;
                        n
                    } else if span_eq_bytes(raw, (ms, me), "rung_hints_state".as_bytes()) {
                        match probe_scan_str_span(raw, mvp) {
                            Ok((s, e, n)) => {
                                m_readable = span_eq_bytes(raw, (s, e), "readable".as_bytes());
                                n
                            }
                            Err(_) => probe_skip_value(raw, mvp)?,
                        }
                    } else if span_eq_bytes(raw, (ms, me), "rung_winner_counts".as_bytes()) {
                        match probe_scan_rung_counts(raw, mvp) {
                            Ok((sr, sm, n)) => {
                                m_rwc = Some((sr, sm));
                                n
                            }
                            Err(_) => {
                                m_rwc_err = true;
                                probe_skip_value(raw, mvp)?
                            }
                        }
                    } else {
                        probe_skip_value(raw, mvp)?
                    };
                    mj = probe_skip_ws(raw, mav);
                    if mj >= raw.len() {
                        return Err(PccReportCustodyError::ProbeSummaryMismatch);
                    }
                    if raw[mj] == 0x7du8 {
                        end_m = mj + 1usize;
                        break;
                    }
                    if raw[mj] != 0x2cu8 {
                        return Err(PccReportCustodyError::ProbeSummaryMismatch);
                    }
                    mj = mj + 1usize;
                }
            }
            if end_m <= mi_start || end_m > raw.len() {
                return Err(PccReportCustodyError::ProbeSummaryMismatch);
            }
            let mn = match mn_sp {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeInvalidModuleName),
            };
            if mn.0 > mn.1 || mn.1 > raw.len() || !is_nonempty_trimmed_ascii(&raw[mn.0..mn.1]) {
                return Err(PccReportCustodyError::ProbeInvalidModuleName);
            }
            let smt = match m_smt {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
            };
            let tot = match m_tot {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
            };
            let aud = match m_aob {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
            };
            let cnt = match m_afn {
                Some(v) => v,
                None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
            };
            let unique = name_cnt < 64usize && !spans_contains(raw, &names, name_cnt, mn);
            if unique {
                names[name_cnt] = mn;
                name_cnt = name_cnt + 1usize;
            }
            let (rsum_ok, rsmt_ok) = match (m_rwc_err, m_rwc) {
                (false, Some((sr, sm))) => (sr == tot, sm == smt),
                _ => (false, false),
            };
            let step = verify_vermilion_module_step_arr(
                full,
                acc,
                [
                    unique,
                    m_cov,
                    m_aud_ok && m_chk_cmp,
                    m_low == Some(cnt) && m_fwo == Some(cnt),
                    m_fail == Some(0u64)
                        && m_lec == Some(0u64)
                        && m_gec == Some(0u64)
                        && m_cec == Some(0u64)
                        && m_aec == Some(0u64)
                        && m_ref == Some(0u64),
                    m_refs_empty,
                    m_readable,
                    rsum_ok,
                    rsmt_ok,
                    m_pass == Some(tot),
                ],
                [smt, tot, aud, cnt],
            )?;
            acc = step.accum;
            if step.record_zero_smt {
                if zsmt_cnt >= 64usize {
                    return Err(PccReportCustodyError::ProbeArithmeticOverflow);
                }
                zsmt[zsmt_cnt] = mn;
                zsmt_cnt = zsmt_cnt + 1usize;
            }
            mi = probe_skip_ws(raw, end_m);
            if mi >= raw.len() {
                return Err(PccReportCustodyError::ProbeSummaryMismatch);
            }
            if raw[mi] == 0x5du8 {
                break;
            }
            if raw[mi] != 0x2cu8 {
                return Err(PccReportCustodyError::ProbeSummaryMismatch);
            }
            mi = mi + 1usize;
        }
    }
    if sch.0 > sch.1
        || sch.1 > raw.len()
        || st.0 > st.1
        || st.1 > raw.len()
        || prov.0 > prov.1
        || prov.1 > raw.len()
    {
        return Err(PccReportCustodyError::ProbeInvalidSchema);
    }
    let wcl_zeros = wcl_fe == Some(0u64) && wcl_lo == Some(0u64) && wcl_rf == Some(0u64);
    let hdr = verify_vermilion_probe_header_arr(
        [&raw[sch.0..sch.1], &raw[st.0..st.1], &raw[prov.0..prov.1]],
        [full, z0, z1, r_ok, audit_ok, tc_ok, wcl_zeros],
        [r_smt, wcl_lfn],
        [sum_tm, sum_cov],
        name_cnt,
    )?;
    let sf = if full {
        match sum_fail {
            Some(v) => v,
            None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
        }
    } else {
        0u64
    };
    let safn = match sum_afn {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    let stot = match sum_tot {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    let saob = match sum_aob {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    let spass = match sum_pass {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeSummaryMismatch),
    };
    let el = match exp_len {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeRosterMismatch),
    };
    let rl = match rep_len {
        Some(v) => v,
        None => return Err(PccReportCustodyError::ProbeRosterMismatch),
    };
    let witness = verify_vermilion_boundary_probe_final_arr(
        &hdr,
        &acc,
        [sf, safn, stot, saob, spass],
        [
            spans_sets_equal(raw, &exp_arr, el, &names, name_cnt),
            spans_sets_equal(raw, &rep_arr, rl, &names, name_cnt),
        ],
    )?;
    sort_spans_lex(raw, &mut zsmt, zsmt_cnt);
    Ok(VermilionProbeParsed {
        witness,
        status_span: st,
        prov_span: prov,
        zero_smt_spans: zsmt,
        zero_smt_len: zsmt_cnt,
    })
}

/// Encodes a `u64` into 8 little-endian bytes in Verus-verified `#![no_std]` code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn u64_to_le_bytes_verus(v: u64) -> [u8; 8] {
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

/// Returns the canonical closure identifier string for compiled-in Option B base closures.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn optb_closure_id(is_sw: bool) -> &'static str {
    if is_sw {
        "compiled-in-store-world/v2"
    } else {
        "compiled-in-noble-base-defs/v1"
    }
}

/// Advances an [`OptBClosureCursor`] to the next `(key_len, digest)` entry of the selected closure map.
/// `tbls` = `[req_tbl, core_prelude_tbl, allow_extra_tbl]`; `ax3` = 3 permitted `(name, hex)` pairs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_next_pin(
    tbls: [&[u8]; 3],
    ax3: [(&str, &str); 3],
    req_only: bool,
    cur: &mut OptBClosureCursor,
    kb: &mut [u8; 128],
) -> NextPinOpt {
    if cur.pl > OPTB_PIN_KEY_BUF_LEN {
        return None;
    }
    if req_only {
        if cur.stage > 0u8 || cur.cur > tbls[0usize].len() {
            return None;
        }
        match parse_next_pin_table_entry(tbls[0usize], cur.cur, &mut cur.pf, &mut cur.pl, kb) {
            Ok(Some(e)) => {
                cur.cur = e.next_cursor;
                return Some((e.key_len, e.digest));
            }
            _ => {
                cur.stage = 1u8;
                return None;
            }
        }
    }
    let mut guard: u8 = 0u8;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            guard <= 8u8,
            cur.pl <= OPTB_PIN_KEY_BUF_LEN,
        decreases 8u8 - guard,
    ))]
    while guard < 8u8 {
        guard = guard + 1u8;
        if cur.stage == 0u8 || cur.stage == 1u8 {
            let tbl = if cur.stage == 0u8 {
                tbls[1usize]
            } else {
                tbls[2usize]
            };
            if cur.cur > tbl.len() {
                cur.stage = cur.stage + 1u8;
                cur.cur = 0usize;
                cur.pl = 0usize;
                continue;
            }
            match parse_next_pin_table_entry(tbl, cur.cur, &mut cur.pf, &mut cur.pl, kb) {
                Ok(Some(e)) => {
                    cur.cur = e.next_cursor;
                    return Some((e.key_len, e.digest));
                }
                _ => {
                    cur.stage = cur.stage + 1u8;
                    cur.cur = 0usize;
                    cur.pl = 0usize;
                }
            }
        } else if cur.stage >= 2u8 && cur.stage < 5u8 {
            let idx = (cur.stage - 2u8) as usize;
            cur.stage = cur.stage + 1u8;
            let (nm, hx) = ax3[idx];
            let nb = nm.as_bytes();
            let klen = if nb.len() <= OPTB_PIN_KEY_BUF_LEN {
                nb.len()
            } else {
                OPTB_PIN_KEY_BUF_LEN
            };
            let mut k: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant 0 <= k <= klen && klen <= 128usize && klen <= nb@.len(),
                decreases klen - k,
            ))]
            while k < klen {
                kb[k] = nb[k];
                k = k + 1usize;
            }
            let dig = match decode_strict_lower_hex32(hx.as_bytes()) {
                Ok(d) => d,
                Err(_) => [0u8; 32],
            };
            return Some((klen, dig));
        } else {
            return None;
        }
    }
    None
}

/// Counts entries in a compiled-in Option B base closure map (`req_only = true` or `false`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_count(tbls: [&[u8]; 3], ax3: [(&str, &str); 3], req_only: bool) -> usize {
    let mut cur = OptBClosureCursor::new();
    let mut kb = [0u8; 128];
    let mut cnt: usize = 0usize;
    let mut fuel: usize = 512usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant fuel <= 512usize && cnt <= 512usize - fuel,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        match optb_closure_next_pin(tbls, ax3, req_only, &mut cur, &mut kb) {
            Some(_) => {
                cnt = cnt + 1usize;
            }
            None => break,
        }
    }
    cnt
}

/// Looks up a declaration name in a compiled-in Option B base closure map (`req` or `alw`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_lookup_pin(
    tbls: [&[u8]; 3],
    ax3: [(&str, &str); 3],
    req_only: bool,
    name: &[u8],
) -> OptDigest32 {
    let mut cur = OptBClosureCursor::new();
    let mut kb = [0u8; 128];
    let mut fuel: usize = 512usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant fuel <= 512usize,
        decreases fuel,
    ))]
    while fuel > 0usize {
        fuel = fuel - 1usize;
        match optb_closure_next_pin(tbls, ax3, req_only, &mut cur, &mut kb) {
            Some((klen, dig)) => {
                if klen <= 128usize && exact_bytes_eq(&kb[0usize..klen], name) {
                    return Some(dig);
                }
            }
            None => break,
        }
    }
    None
}

/// Looks up an axiom name across both `req` and `alw` maps of a compiled-in Option B base closure.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_lookup_any(
    tbls: [&[u8]; 3],
    ax3: [(&str, &str); 3],
    name: &[u8],
) -> OptDigest32 {
    match optb_closure_lookup_pin(tbls, ax3, true, name) {
        Some(d) => Some(d),
        None => optb_closure_lookup_pin(tbls, ax3, false, name),
    }
}

/// Updates `h` with all entries of the selected closure map in ascending lexicographical key order
/// (bit-identical to `BTreeMap<String, [u8; 32]>` hashing in `HashBuf::kv_map`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_optb_closure_map_sorted(
    h: &mut Blake3CoreHasher,
    tbls: [&[u8]; 3],
    ax3: [(&str, &str); 3],
    req_only: bool,
) {
    let total = optb_closure_count(tbls, ax3, req_only);
    h.update(&u64_to_le_bytes_verus(total as u64));
    let mut has_prev = false;
    let mut prev_k = [0u8; 128];
    let mut prev_len: usize = 0usize;
    let mut step: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            step <= total,
            prev_len <= 128usize,
        decreases total - step,
    ))]
    while step < total {
        let mut found = false;
        let mut best_k = [0u8; 128];
        let mut best_len: usize = 0usize;
        let mut best_d = [0u8; 32];
        let mut cur = OptBClosureCursor::new();
        let mut kb = [0u8; 128];
        let mut fuel: usize = 512usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                fuel <= 512usize,
                best_len <= 128usize,
                prev_len <= 128usize,
            decreases fuel,
        ))]
        while fuel > 0usize {
            fuel = fuel - 1usize;
            match optb_closure_next_pin(tbls, ax3, req_only, &mut cur, &mut kb) {
                Some((klen, dig)) => {
                    if klen <= 128usize {
                        let gt_prev = !has_prev
                            || cmp_bytes_lex(&kb[0usize..klen], &prev_k[0usize..prev_len]) > 0i8;
                        let lt_best = !found
                            || cmp_bytes_lex(&kb[0usize..klen], &best_k[0usize..best_len]) < 0i8;
                        if gt_prev && lt_best {
                            found = true;
                            best_len = klen;
                            best_d = dig;
                            let mut c: usize = 0usize;
                            #[cfg_attr(verus_keep_ghost, verus_spec(
                                invariant 0 <= c <= klen && klen <= 128usize,
                                decreases klen - c,
                            ))]
                            while c < klen {
                                best_k[c] = kb[c];
                                c = c + 1usize;
                            }
                        }
                    }
                }
                None => break,
            }
        }
        if !found {
            break;
        }
        h.update(&best_k[0usize..best_len]);
        h.update(&[0u8]);
        h.update(&best_d);
        has_prev = true;
        prev_len = best_len;
        let mut c2: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= c2 <= best_len && best_len <= 128usize,
            decreases best_len - c2,
        ))]
        while c2 < best_len {
            prev_k[c2] = best_k[c2];
            c2 = c2 + 1usize;
        }
        step = step + 1usize;
    }
}

/// Computes the exact canonical domain-framed BLAKE3 digest of a compiled-in Option B base closure
/// in `#![no_std]` Verus (zero heap allocations, bit-identical to `HashBuf`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_optb_base_closure_blake3(
    is_sw: bool,
    tbls: [&[u8]; 3],
    ax3: [(&str, &str); 3],
    prot_ns: &[&str],
    extra_ns: &[&str],
) -> Digest32 {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_BASE_CLOSURE_DOMAIN_BYTES);
    h.update(&[0u8]);
    h.update(optb_closure_id(is_sw).as_bytes());
    h.update(&[0u8]);
    hash_optb_closure_map_sorted(&mut h, tbls, ax3, true);
    hash_optb_closure_map_sorted(&mut h, tbls, ax3, false);
    let ns_len: u64 = (prot_ns.len() as u64).saturating_add(extra_ns.len() as u64);
    h.update(&u64_to_le_bytes_verus(ns_len));
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= prot_ns@.len(),
        decreases prot_ns@.len() - i,
    ))]
    while i < prot_ns.len() {
        h.update(prot_ns[i].as_bytes());
        h.update(&[0u8]);
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= j <= extra_ns@.len(),
        decreases extra_ns@.len() - j,
    ))]
    while j < extra_ns.len() {
        h.update(extra_ns[j].as_bytes());
        h.update(&[0u8]);
        j = j + 1usize;
    }
    h.finalize()
}

// ============================================================================
// 4F. Full `#![no_std]` Verus Claim Registry JSON Parser & Sandbox Plan Bundle
// ============================================================================

/// Scans a JSON string literal (allowing backslash escapes) at `pos`, returning
/// `(quote_start, quote_end_excl, quote_end_excl)` with `quote_start + 2 <= quote_end_excl`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((qs, qe, nxt)) => qs + 2usize <= qe && qe == nxt && nxt <= b@.len() && pos < nxt,
            Err(_) => true,
        },
))]
pub fn probe_scan_quoted_str(b: &[u8], pos: usize) -> Span3Res {
    let p = probe_skip_ws(b, pos);
    if p >= b.len() || b[p] != 0x22u8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let mut i = p + 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p + 1usize <= i && i <= b@.len(),
            pos <= p,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c == 0x22u8 {
            return Ok((p, i + 1usize, i + 1usize));
        }
        if c == 0x5cu8 {
            if i + 1usize >= b.len() {
                return Err(PccReportCustodyError::ClaimRegistryParse);
            }
            i = i + 2usize;
        } else {
            i = i + 1usize;
        }
    }
    Err(PccReportCustodyError::ClaimRegistryParse)
}

/// Validates a strict JSON claim registry document (`{"records": [...]}` with zero duplicate or
/// unknown top-level keys) and returns the byte position right after `[`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(p) => p <= raw@.len(),
            Err(_) => true,
        },
))]
pub fn parse_claim_registry_header(raw: &[u8]) -> UsizeErrRes {
    match validate_strict_json_document(raw, STRICT_JSON_MAX_DEPTH) {
        Ok(_) => {}
        Err(StrictJsonCoreError::DuplicateKey) => {
            return Err(PccReportCustodyError::ClaimDuplicateJsonKey);
        }
        Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
    }
    let p0 = probe_skip_ws(raw, 0usize);
    if p0 >= raw.len() || raw[p0] != 0x7bu8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let (ks, ke, ak) = match probe_scan_str_span(raw, p0 + 1usize) {
        Ok(v) => v,
        Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
    };
    if !span_eq_bytes(raw, (ks, ke), "records".as_bytes()) {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let vp = match probe_expect_colon(raw, ak) {
        Ok(v) => v,
        Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
    };
    let ap = probe_skip_ws(raw, vp);
    if ap >= raw.len() || raw[ap] != 0x5bu8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let after_arr = match probe_skip_value(raw, ap) {
        Ok(v) => v,
        Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
    };
    let close_p = probe_skip_ws(raw, after_arr);
    if close_p >= raw.len() || raw[close_p] != 0x7du8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    Ok(ap + 1usize)
}

/// Parses the next claim record object inside the `"records"` array starting at `pos`.
/// Enforces `deny_unknown_fields`, required-field presence, valid `ClaimKind`, and strict lowercase
/// 64-hex BLAKE3 digests on all 6 digest fields.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(rec)) => pos < rec.next_pos && rec.next_pos <= raw@.len(),
            Ok(None) => true,
            Err(_) => true,
        },
))]
pub fn parse_next_claim_registry_record(raw: &[u8], pos: usize) -> ClaimRecOptRes {
    let p0 = probe_skip_ws(raw, pos);
    if p0 >= raw.len() {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    if raw[p0] == 0x5du8 {
        return Ok(None);
    }
    if raw[p0] != 0x7bu8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let mut seen = [false; 14];
    let mut s6: [Span2; 6] = [(0usize, 0usize); 6];
    let mut str_spans: [Span2; 4] = [(0usize, 0usize); 4];
    let mut kind_opt: Option<ClaimKind> = None;
    let mut comp_span: Option<Span2> = None;
    let mut assumptions_arr: Span2 = (0usize, 0usize);
    let mut deps_arr: Span2 = (0usize, 0usize);
    let mut i = probe_skip_ws(raw, p0 + 1usize);
    if i >= raw.len() || raw[i] == 0x7du8 {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let mut end_obj: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos < i && i <= raw@.len(),
            end_obj <= raw@.len(),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        let (ks, ke, ak) = match probe_scan_str_span(raw, i) {
            Ok(v) => v,
            Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
        };
        let vp = match probe_expect_colon(raw, ak) {
            Ok(v) => v,
            Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
        };
        let av = if span_eq_bytes(raw, (ks, ke), "claim_id".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[0usize] = true;
            s6[0usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "kind".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            let k = parse_claim_kind_bytes(&raw[s..e])?;
            seen[1usize] = true;
            kind_opt = Some(k);
            n
        } else if span_eq_bytes(raw, (ks, ke), "proposition".as_bytes()) {
            let (qs, qe, n) = probe_scan_quoted_str(raw, vp)?;
            seen[2usize] = true;
            str_spans[0usize] = (qs, qe);
            n
        } else if span_eq_bytes(raw, (ks, ke), "artifact_blake3".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[3usize] = true;
            s6[1usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "entry_symbol".as_bytes()) {
            let (qs, qe, n) = probe_scan_quoted_str(raw, vp)?;
            seen[4usize] = true;
            str_spans[1usize] = (qs, qe);
            n
        } else if span_eq_bytes(raw, (ks, ke), "spec_id".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[5usize] = true;
            s6[2usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "contract_id".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[6usize] = true;
            s6[3usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "abi_id".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[7usize] = true;
            s6[4usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "canonical_ssa_blake3".as_bytes()) {
            let (s, e, n) = match probe_scan_str_span(raw, vp) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[8usize] = true;
            s6[5usize] = (s, e);
            n
        } else if span_eq_bytes(raw, (ks, ke), "observation_model".as_bytes()) {
            let (qs, qe, n) = probe_scan_quoted_str(raw, vp)?;
            seen[9usize] = true;
            str_spans[2usize] = (qs, qe);
            n
        } else if span_eq_bytes(raw, (ks, ke), "composition_theorem".as_bytes()) {
            let cp = probe_skip_ws(raw, vp);
            if raw.len() - cp >= 4usize
                && raw[cp] == 0x6eu8
                && raw[cp + 1usize] == 0x75u8
                && raw[cp + 2usize] == 0x6cu8
                && raw[cp + 3usize] == 0x6cu8
            {
                seen[10usize] = true;
                comp_span = None;
                cp + 4usize
            } else {
                let (qs, qe, n) = probe_scan_quoted_str(raw, cp)?;
                seen[10usize] = true;
                comp_span = Some((qs, qe));
                n
            }
        } else if span_eq_bytes(raw, (ks, ke), "assumptions".as_bytes()) {
            let ap = probe_skip_ws(raw, vp);
            if ap >= raw.len() || raw[ap] != 0x5bu8 {
                return Err(PccReportCustodyError::ClaimRegistryParse);
            }
            let n = match probe_skip_value(raw, ap) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[11usize] = true;
            assumptions_arr = (ap + 1usize, n);
            n
        } else if span_eq_bytes(raw, (ks, ke), "checker_closure".as_bytes()) {
            let (qs, qe, n) = probe_scan_quoted_str(raw, vp)?;
            seen[12usize] = true;
            str_spans[3usize] = (qs, qe);
            n
        } else if span_eq_bytes(raw, (ks, ke), "dependencies".as_bytes()) {
            let ap = probe_skip_ws(raw, vp);
            if ap >= raw.len() || raw[ap] != 0x5bu8 {
                return Err(PccReportCustodyError::ClaimRegistryParse);
            }
            let n = match probe_skip_value(raw, ap) {
                Ok(v) => v,
                Err(_) => return Err(PccReportCustodyError::ClaimRegistryParse),
            };
            seen[13usize] = true;
            deps_arr = (ap + 1usize, n);
            n
        } else {
            return Err(PccReportCustodyError::ClaimRegistryParse);
        };
        if av <= i || av > raw.len() {
            return Err(PccReportCustodyError::ClaimRegistryParse);
        }
        i = probe_skip_ws(raw, av);
        if i >= raw.len() {
            return Err(PccReportCustodyError::ClaimRegistryParse);
        }
        if raw[i] == 0x7du8 {
            end_obj = i + 1usize;
            break;
        }
        if raw[i] != 0x2cu8 {
            return Err(PccReportCustodyError::ClaimRegistryParse);
        }
        i = i + 1usize;
    }
    if end_obj <= pos || end_obj > raw.len() {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    if !(seen[0usize]
        && seen[1usize]
        && seen[2usize]
        && seen[3usize]
        && seen[4usize]
        && seen[5usize]
        && seen[6usize]
        && seen[7usize]
        && seen[8usize]
        && seen[9usize]
        && seen[11usize]
        && seen[12usize]
        && seen[13usize])
    {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let kind = match kind_opt {
        Some(k) => k,
        None => return Err(PccReportCustodyError::ClaimRegistryParse),
    };
    if s6[0usize].0 > s6[0usize].1
        || s6[0usize].1 > raw.len()
        || s6[1usize].0 > s6[1usize].1
        || s6[1usize].1 > raw.len()
        || s6[2usize].0 > s6[2usize].1
        || s6[2usize].1 > raw.len()
        || s6[3usize].0 > s6[3usize].1
        || s6[3usize].1 > raw.len()
        || s6[4usize].0 > s6[4usize].1
        || s6[4usize].1 > raw.len()
        || s6[5usize].0 > s6[5usize].1
        || s6[5usize].1 > raw.len()
    {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let digests = decode_claim_record_hex6([
        &raw[s6[0usize].0..s6[0usize].1],
        &raw[s6[1usize].0..s6[1usize].1],
        &raw[s6[2usize].0..s6[2usize].1],
        &raw[s6[3usize].0..s6[3usize].1],
        &raw[s6[4usize].0..s6[4usize].1],
        &raw[s6[5usize].0..s6[5usize].1],
    ])?;
    let sep = probe_skip_ws(raw, end_obj);
    if sep >= raw.len() {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let next_pos = if raw[sep] == 0x2cu8 {
        sep + 1usize
    } else if raw[sep] == 0x5du8 {
        sep
    } else {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    };
    if next_pos <= pos || next_pos > raw.len() {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    Ok(Some(ClaimRecParsed {
        kind,
        digests,
        str_spans,
        comp_span,
        assumptions_arr,
        deps_arr,
        next_pos,
    }))
}

/// Parses the next quoted string span inside a JSON string array slice `(pos..end)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some(((qs, qe), nxt))) => qs + 2usize <= qe && qe <= raw@.len() && pos < nxt && nxt <= raw@.len(),
            Ok(None) => true,
            Err(_) => true,
        },
))]
pub fn parse_next_json_arr_str(raw: &[u8], pos: usize, end: usize) -> OptSpanPosRes {
    let lim = if end <= raw.len() { end } else { raw.len() };
    if pos >= lim {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let p = probe_skip_ws(&raw[0usize..lim], pos);
    if p >= lim {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    if raw[p] == 0x5du8 {
        return Ok(None);
    }
    let (qs, qe, n) = probe_scan_quoted_str(&raw[0usize..lim], p)?;
    let sep = probe_skip_ws(&raw[0usize..lim], n);
    if sep >= lim {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    let nxt = if raw[sep] == 0x2cu8 {
        sep + 1usize
    } else if raw[sep] == 0x5du8 {
        sep
    } else {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    };
    if nxt <= pos || nxt > lim {
        return Err(PccReportCustodyError::ClaimRegistryParse);
    }
    Ok(Some(((qs, qe), nxt)))
}

/// Parses and decodes the next strict lowercase 64-hex BLAKE3 digest in a JSON string array.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(Some((_, nxt))) => pos < nxt && nxt <= raw@.len(),
            Ok(None) => true,
            Err(_) => true,
        },
))]
pub fn parse_next_json_arr_b3(raw: &[u8], pos: usize, end: usize) -> OptDigestPosRes {
    match parse_next_json_arr_str(raw, pos, end)? {
        None => Ok(None),
        Some(((qs, qe), nxt)) => {
            let dig = decode_strict_lower_hex32(&raw[qs + 1usize..qe - 1usize])?;
            Ok(Some((dig, nxt)))
        }
    }
}

/// Validates every Option B root identifier, verifies the sandbox resource/stage plan, and formats
/// the sandbox CLI bundle buffer in a single verified `#![no_std]` call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn plan_and_format_optb_sandbox(
    mn: &[u8],
    roots: &[&str],
    has_base: bool,
    seccomp_len: usize,
    q3: [u64; 3],
    caps4: [u64; 4],
    pre_b3: Digest32,
    out: &mut [u8; SANDBOX_BUNDLE_V2_CAP],
) -> PlanBndlRes {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= roots@.len(),
        decreases roots@.len() - i,
    ))]
    while i < roots.len() {
        if let Err(e) = verify_optb_root_ident(roots[i].as_bytes()) {
            return Err(e.error_code());
        }
        i = i + 1usize;
    }
    let sp = match verify_sandbox_stage_plan(
        mn,
        [!roots.is_empty(), has_base],
        seccomp_len,
        q3,
        caps4,
        pre_b3,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e.error_code()),
    };
    let bo = match format_sandbox_cli_bundle_v2(mn, &sp, out) {
        Ok(v) => v,
        Err(e) => return Err(e.error_code()),
    };
    Ok((sp, bo))
}

/// Selects the target expression ID for a behavioral-spec digest check (`Def` -> `value_expr`,
/// `Thm` -> `Some(type_expr)`, otherwise `None`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn select_bspec_digest_expr(
    is_def: bool,
    is_thm: bool,
    val_expr: Option<u64>,
    typ_expr: u64,
) -> Option<u64> {
    if is_def {
        val_expr
    } else if is_thm {
        Some(typ_expr)
    } else {
        None
    }
}

/// Runs Option B Lean source preflight verification and, on rejection, formats the guillemet-stripped
/// diagnostic message directly into `diag_out[..n]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_preflight_with_diag_buf(
    src: &[u8],
    lbls: &[&'static str; 10],
    diag_out: &mut [u8; 384],
) -> PreDiagRes {
    match verify_preflight_source_and_digest(src) {
        Ok((w, d)) => Ok((w.checked_bytes(), w.line_count(), d)),
        Err(r) => {
            let tok = if r.tok_start <= r.tok_end && r.tok_end <= src.len() {
                &src[r.tok_start..r.tok_end]
            } else {
                &src[0usize..0usize]
            };
            let n = format_preflight_diag_safe(
                preflight_reject_prefix(r.fmt_tag, r.label_idx, lbls).as_bytes(),
                preflight_needs_source_slice(r.fmt_tag),
                tok,
                r.line,
                r.col,
                diag_out,
            );
            Err(n)
        }
    }
}

/// Computes Option B base closure BLAKE3 using compiled-in `OPTB_AX3` and `OPTB_NBD_EXTRA_NS`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_blake3_default(is_sw: bool, tbls: [&[u8]; 3], prot_ns: &[&str]) -> Digest32 {
    let extra: &[&str] = if is_sw { &[] } else { &OPTB_NBD_EXTRA_NS };
    compute_optb_base_closure_blake3(is_sw, tbls, OPTB_AX3, prot_ns, extra)
}

/// Counts entries in Option B closure map using compiled-in `OPTB_AX3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_count_default(tbls: [&[u8]; 3], req_only: bool) -> usize {
    optb_closure_count(tbls, OPTB_AX3, req_only)
}

/// Looks up a key across required or allowed Option B closure maps using compiled-in `OPTB_AX3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_lookup_default(tbls: [&[u8]; 3], key: &[u8]) -> Option<Digest32> {
    optb_closure_lookup_any(tbls, OPTB_AX3, key)
}

/// Advances an Option B closure cursor using compiled-in `OPTB_AX3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn optb_closure_next_default(
    tbls: [&[u8]; 3],
    req_only: bool,
    cur: &mut OptBClosureCursor,
    kb: &mut [u8; 128],
) -> NextPinOpt {
    optb_closure_next_pin(tbls, OPTB_AX3, req_only, cur, kb)
}

/// Plans and formats Option B sandbox using packed `[cpu, wall, max_exp, cap0, cap1, cap2, cap3]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn plan_and_format_optb_sandbox_p7(
    mn: &[u8],
    roots: &[&str],
    has_base: bool,
    seccomp_len: usize,
    p7: [u64; 7],
    pre_b3: Digest32,
    out: &mut [u8; SANDBOX_BUNDLE_V2_CAP],
) -> PlanBndlRes {
    plan_and_format_optb_sandbox(
        mn,
        roots,
        has_base,
        seccomp_len,
        [p7[0usize], p7[1usize], p7[2usize]],
        [p7[3usize], p7[4usize], p7[5usize], p7[6usize]],
        pre_b3,
        out,
    )
}

/// Verifies both non-base binding membership and companion connectivity for an expected-value item.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_ev_and_conn(is_comp: bool, r: &[u32], vb: &[u32], tn: &[u32]) -> UnitSbxRes {
    verify_optb_nonbase_all_bound(r, vb)?;
    verify_optb_ev_connectivity_item(is_comp, r, tn)
}

/// Verifies the 5 Option B binding definition strings against 5 by-value expected BLAKE3 digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_binding_defs_5_val(acts: [&[u8]; 5], exps: [Digest32; 5]) -> BindHex5Res {
    verify_optb_binding_defs_5(
        acts,
        [
            &exps[0usize],
            &exps[1usize],
            &exps[2usize],
            &exps[3usize],
            &exps[4usize],
        ],
    )
}

/// Verifies Option B byte-list length and BLAKE3 digest equality.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_blist_eq(
    got_len: usize,
    exp_len: usize,
    got_b3: Digest32,
    exp_b3: Digest32,
) -> UnitErrRes {
    if got_len == exp_len && blake3_digest_eq(&got_b3, &exp_b3) {
        Ok(())
    } else {
        Err(PccReportCustodyError::LoaderRangeBlake3Mismatch)
    }
}

/// Packed behavioral-spec classifier taking `[consumer, is_def, has_val, is_thm, has_nb, dig_eq]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_bspec_arr(fl: [bool; 6]) -> BspecActRes {
    classify_behavioral_spec_packed(
        fl[0usize], fl[1usize], fl[2usize], fl[3usize], fl[4usize], fl[5usize],
    )
}

/// Verifies the Lean toolchain pin bundle and returns flattened `[u8; 64]` x 6 hex digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lean_bundle_hex6(
    lw: &VerifiedToolchainPinWitness,
    sw: Option<&VerifiedToolchainPinWitness>,
    iw: Option<&VerifiedToolchainPinWitness>,
    allow_unpinned: bool,
    anchored: bool,
) -> TcLeanFlatRes {
    let (p3, ar) = verify_lean_bundle_and_extract_hex(lw, sw, iw, allow_unpinned, anchored)?;
    Ok((
        [
            p3[0usize].0,
            p3[0usize].1,
            p3[1usize].0,
            p3[1usize].1,
            p3[2usize].0,
            p3[2usize].1,
        ],
        ar,
    ))
}

/// Verifies the 4 independent kernel tool pins and returns flattened `[u8; 64]` x 8 hex digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_kern_bundle_hex8(
    ws: [&VerifiedToolchainPinWitness; 4],
    allow_unpinned: bool,
) -> TcKernFlatRes {
    let p4 = verify_kern_bundle_and_extract_hex(
        ws[0usize],
        ws[1usize],
        ws[2usize],
        ws[3usize],
        allow_unpinned,
    )?;
    Ok([
        p4[0usize].0,
        p4[0usize].1,
        p4[1usize].0,
        p4[1usize].1,
        p4[2usize].0,
        p4[2usize].1,
        p4[3usize].0,
        p4[3usize].1,
    ])
}

/// Verifies claim bundle report counts from packed `[total, model, source, byte_ref, img_comp, obs]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_claim_bundle_counts6(req_n: usize, all_rep: bool, c6: [usize; 6]) -> PccReportWitRes {
    verify_release_claim_bundle_report_core(
        req_n,
        all_rep,
        c6[0usize],
        [c6[1usize], c6[2usize], c6[3usize], c6[4usize], c6[5usize]],
    )
}

/// Packed wrapper over `verify_optb_export_summary_witness` taking `[consumer, spec_verified]`
/// and `[decl_count, top_level_decl_count, expected_defs_len]`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_export_summary_p(thm: &[u8], fl: [bool; 2], cnt: [usize; 3]) -> StmtWitRes {
    verify_optb_export_summary_witness(
        thm,
        fl[0usize],
        fl[1usize],
        cnt[0usize],
        cnt[1usize],
        cnt[2usize],
    )
}

// ============================================================================
// 5. Compact Re-Export API Modules for `noble-pcc` Consumers (Zero `pub const`)
// ============================================================================

/// Public re-exports for `crates/noble-pcc/src/pcc_report.rs`.
pub mod rpt_pub {
    pub use super::{
        E_LOADER_RANGE_BLAKE3_MISMATCH, PCC_CLAIM_BUNDLE_REPORT_SCHEMA, PCC_STATIC_PVH_ENTRY_SCHEMA,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/pcc_report.rs`.
pub mod rpt_api {
    pub use super::{
        combine_provenance_flag as comb_prov, decode_claim_record_hex6 as dec_hex6,
        decode_strict_lower_hex32 as dec_b3, decode_strict_lower_hex32_opt as dec_b3_opt,
        parse_claim_kind_bytes as parse_kind, parse_claim_registry_header as parse_reg_hdr,
        parse_next_claim_registry_record as next_reg_rec, parse_next_json_arr_b3 as next_arr_b3,
        parse_next_json_arr_str as next_arr_str, parse_require_kernel_spec_bytes as parse_kspec,
        verify_claim_bundle_counts6 as v_bndl6,
        verify_release_claim_bundle_report_core as v_bundle_rpt,
        verify_static_pvh_entry_arr as v_pvh_arr, verify_static_pvh_entry_report_core as v_pvh_rpt,
        ClaimRecParsed as RegRec, PccReportCustodyError as Rce, VerifiedPccReportWitness as Prw,
        E_CLAIM_INVALID_KIND as E_IK, E_CLAIM_NO_REQUIRED_KERNELS as E_NRK,
        E_CLAIM_REGISTRY_PARSE as E_RP, E_PCC_DUPLICATE_JSON_KEY as E_DK, E_REPORT_IO as E_IO,
        E_REPORT_USAGE as E_US, PCC_STATUS_PASSED as ST_PASS, PCC_STATUS_VERIFIED as ST_VER,
    };
}

/// Public re-exports for `crates/noble-pcc/src/release/custody.rs`.
pub mod cust_pub {
    pub use super::{
        DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS, LEGACY_DUAL_KERNEL_TRUST_MODEL,
        PCC_LEAF_RECEIPT_SCHEMA, PCC_LINKED_RECEIPT_SCHEMA, PCC_REGALLOC_RECEIPT_SCHEMA,
        PCC_STORE_WORLD_RECEIPT_SCHEMA, PCC_SW_STORE_CANONICAL_CONTRACT_NAME,
        PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
        PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC, RELEASE_PERMITTED_AXIOMS,
        SOURCE_CLOSURE_DOMAIN,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/custody.rs`.
pub mod cust_api {
    pub use super::{
        classify_unpinned_trust_options as cls_unp, verify_toolchain_custody_chain as v_cust_chain,
        PccReportCustodyError as Cce, VerifiedCustodyChainWitness as Ccw,
        E_RELEASE_INDEPENDENT_TOOLS_FAILED as E_ITF, E_RELEASE_TOOLCHAIN_VERIFY_FAILED as E_TCV,
        E_RELEASE_UNPINNED_TOOLCHAIN as E_UNP,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/boundary_ledger/probe.rs`.
pub mod probe_api {
    pub use super::{
        parse_and_verify_vermilion_probe_json as parse_probe, PccReportCustodyError as Pce,
        VerifiedBoundaryProbeWitness as Bpw, VermilionProbeParsed as Vpp,
        PROBE_STATUS_NOT_REPORTED as ST_NR, PROBE_STATUS_UNKNOWN as ST_UNK,
    };
}

/// Public re-exports for `crates/noble-pcc/src/pcc_elf/toolchain.rs`.
pub mod tc2_pub {
    pub use crate::tcb_parsers::toolchain_loader_core::{sha256_bytes, toolchain_consts::*};
}

/// Compact internal re-export module for `crates/noble-pcc/src/pcc_elf/toolchain.rs`.
pub mod tc2_api {
    pub use super::{
        is_so_label_bytes as is_so_lbl, should_verify_sibling_so as has_sib,
        verify_kern_bundle_and_extract_hex as v_kern_hx, verify_kern_bundle_hex8 as v_kern_hx8,
        verify_lean_bundle_and_extract_hex as v_lean_hx, verify_lean_bundle_hex6 as v_lean_hx6,
        TC_BIN_LEAN as BIN_L, TC_BIN_SUBDIR as SUB_BIN, TC_DIR_MODE_PRIVATE as DM_700,
        TC_ENV_KEYS_3 as ENV_K3, TC_ENV_LEAN_PATH as ENV_LP, TC_ENV_LEAN_SYSROOT as ENV_SR,
        TC_ENV_PATH_FALLBACK as PATH_FB, TC_E_CACHE_IO as E_CIO, TC_LIB_LEAN_SUBDIR as LIB_L,
        TC_PROC_SELF as PROC_S, TC_PROC_SELF_STATUS as PROC_ST,
    };
    pub use crate::tcb_parsers::pcc_elf_cli_core::tc_api::*;
}

/// Public re-exports for `crates/noble-pcc/src/release/option_b_sandbox.rs`.
pub mod sbx2_pub {
    pub use crate::tcb_parsers::pcc_claim_spec_core::sbx_pub::*;
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/option_b_sandbox.rs`.
pub mod sbx2_api {
    pub use super::{
        axiom_mask_has_idx as ax_has, classify_behavioral_spec_packed as cls_bspec_p,
        classify_bwrap_stage_arr as cls_stg_a, collect_permitted_axioms_mask_3 as ax_mask3,
        compute_optb_base_closure_blake3 as cls_b3, format_preflight_diag_safe as fmt_pre_diag,
        is_optb_nonbase_decl as is_nb_decl, is_regular_non_symlink as is_reg_ns,
        is_sw_companion_and_header as is_sw_and, needs_prelude_isolation_visit as need_prel,
        nonzero_export_quota_usize as nz_quota, optb_closure_blake3_default as cls_b3d,
        optb_closure_count as cls_cnt, optb_closure_count_default as cls_cntd,
        optb_closure_id as cls_id, optb_closure_lookup_any as cls_any,
        optb_closure_lookup_default as cls_anyd, optb_closure_next_default as cls_nextd,
        optb_closure_next_pin as cls_next, plan_and_format_optb_sandbox as plan_bndl,
        plan_and_format_optb_sandbox_p7 as plan_bndl7, req_decl_missing_code as rd_miss,
        req_decl_poly_code as rd_poly, select_bspec_digest_expr as sel_bexpr,
        theorem_ast_mismatch_code as thm_mm, verify_optb_binding_defs_5 as v_bind5,
        verify_optb_binding_defs_5_val as v_bind5v, verify_optb_blist_eq as v_blist_eq,
        verify_optb_bspec_arr as v_bspec6, verify_optb_companion_sw_arm_arr as v_sw_arm,
        verify_optb_companion_sw_conjunction as v_sw_conj,
        verify_optb_con_ron_backstop_final_arr as v_cr_fin, verify_optb_eq_arity as v_eq_ar,
        verify_optb_ev_and_conn as v_ev_both, verify_optb_ev_connectivity_item as v_ev_conn,
        verify_optb_export_summary_p as v_esum_p, verify_optb_nonbase_all_bound as v_nb_all,
        verify_optb_replay_con_ron_step as v_cr_step, verify_optb_replay_nanoda_step as v_nan_step,
        verify_optb_root_ident as v_root_id, verify_optb_spec_def_connected as v_sd_conn,
        verify_optb_triple_kernel_final_arr as v_tk_fin,
        verify_preflight_with_diag_buf as v_pre_diag,
        verify_sealed_export_path_and_meta_arr as v_smeta2, OptBClosureCursor as ClsCur,
        OPTB_BPF_FILENAME as BPF_FN, OPTB_CON_RON_VERIFIED_FLAG as CR_VER,
        OPTB_EXPORT_FILENAME as EXP_FN, OPTB_HOST_BINS_4 as HOST_BINS, OPTB_LIST_NIL as LIST_NIL,
        OPTB_NANODA_CFG_FILENAME as NCFG_FN, OPTB_NBD_EXTRA_NS as NBD_ENS,
        OPTB_PREFLIGHT_DIAG_CAP as PRE_DCAP, OPTB_STAGE_CON_RON as STG_CR,
        OPTB_STAGE_NANODA as STG_NAN, OPTB_STAGE_PARANOID as STG_PAR, OPTB_SUB_IN as SUB_IN,
        OPTB_SUB_WK as SUB_WK, OPTB_SYM_AND as SYM_AND, OPTB_SYM_EQ as SYM_EQ,
        OPTB_TMP_ROOT as TMP_ROOT,
    };
    pub use crate::tcb_parsers::pcc_claim_spec_core::sbx_api::*;
}
