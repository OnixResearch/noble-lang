//! Verus-verified Pure `#![no_std]` Zero-Dependency PCC Claim Registry, Spec Profile
//! Manifest Custody, Base `.olean` Stage Policy, Option B Statement Builder Framing,
//! and Option B Sandbox Arg/Exit/Replay Core
//! (`noble-pcc-elf-core::tcb_parsers::pcc_claim_spec_core`).
//!
//! Shifts Noble's `noble-pcc` TCB invariants across `claim_registry.rs`,
//! `release/{spec_manifest,base_olean_stage,option_b_stmt_builder,option_b_sandbox}.rs`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Claim Registry domain-framed BLAKE3 `claim_id` hashing, DAG self-dep/missing-dep/
//!   cycle-check validation, claim-kind conservation counting, provenance non-escalation,
//!   and release-kernel join precedence -> [`VerifiedClaimRegistryWitness`].
//! - Spec Profile Manifest schema/signature-kind/bound validation, strict 6-field lower-hex
//!   decoding, canonical lexicographic `SwImportId` sorting & duplicate rejection, catalog
//!   membership auditing, domain-framed BLAKE3 digest & hardening bitmask parity, LMS error
//!   classification, and signing message construction -> [`VerifiedSpecManifestWitness`].
//! - Base `.olean` stage file-read metadata auditing, zero-copy vs private-copy mode
//!   soundness, V1 manifest upgrade eligibility, prebuilt candidate priority resolution,
//!   and Lean subprocess exit-code validation.
//! - Option B statement builder behavioral-spec definition-name formatting, unified leaf
//!   statement AST opcode emission, linked-callee descriptor planning, and consumer
//!   obligation framing -> [`VerifiedStmtBuilderWitness`].
//! - Option B sandbox `prlimit` & Stage-1 Lean CLI arg formatting, bounded `con-ron` job
//!   flag lookup, preflight error framing, stream-quota & unix-inode auditing, Stage-1/2
//!   exit-state classification, domain-framed base-closure BLAKE3 hashing, behavioral-spec
//!   declaration action classification, and triple-kernel subprocess verification.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` or
//! `#[cfg_attr(verus_keep_ghost, verus_verify)]` — zero `assume`/`admit`/`external_body`,
//! zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards, and zero external deps.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};
#[cfg(verus_keep_ghost)]
use crate::blake3_core::{spec_digest_eq, spec_hasher_wf};
use crate::optb_stmt_core::CoreProgBindingMode;
use crate::receipt_admit_core::{
    validate_claim_registry_join_pair, ClaimJoinPairError, ClaimJoinPairInput, CoreClaimKind,
    CoreClaimProvenance,
};
use crate::tcb_parsers::export_dag_parse_core::decode_hex32_nostd;
use crate::tcb_parsers::pcc_elf_cli_core::{
    parse_nanoda_checked_count_bytes, verify_sandbox_stage_exit_and_output, SandboxOutputCoreError,
};
use crate::tcb_parsers::sandbox_preflight_core::OPTB_STAGE2_SH_SCRIPT;
use crate::tcb_parsers::ssa_merkle_roles_core::{
    LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth,
};
use crate::tcb_parsers::stmt_stage_core::{
    emit_builtin_callee_ops, emit_sw_stmt_binop_ops, emit_sw_stmt_call_ops, emit_sw_stmt_ctrl_ops,
    emit_sw_stmt_load_ops, emit_sw_stmt_store_ops, validate_lean_identifier,
    verify_consumer_stmt_spec_witness_arr, verify_linked_callee_stmt_witness,
    ConsumerStmtSpecFlags, StmtAstOp, StmtStageCoreError,
};
use crate::tcb_parsers::store_lms_delta_core::{
    encode_spec_manifest_signing_message_core, LMS_SPEC_MANIFEST_MSG_BYTES,
};
use crate::tcb_parsers::toolchain_loader_core::{bytes_eq_slice, encode_hex32_lower};

// ============================================================================
// 1. Canonical Top-Level Constants & Single-Line Return Type Aliases
// ============================================================================

/// Canonical domain separator for `ClaimRecord` BLAKE3 claim IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_RECORD_DOMAIN: &'static str = "noble-claim-record/v2";

/// Exact ASCII bytes of [`CLAIM_RECORD_DOMAIN`] (`21` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_RECORD_DOMAIN_BYTES: [u8; 21] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x63u8, 0x6cu8, 0x61u8, 0x69u8, 0x6du8, 0x2du8,
    0x72u8, 0x65u8, 0x63u8, 0x6fu8, 0x72u8, 0x64u8, 0x2fu8, 0x76u8, 0x32u8,
];

/// Claim registry error codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_ID_MISMATCH: &'static str = "E_CLAIM_ID_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_MISSING_DEPENDENCY: &'static str = "E_CLAIM_MISSING_DEPENDENCY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_CYCLE_DETECTED: &'static str = "E_CLAIM_CYCLE_DETECTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_MISSING_BYTE_REFINEMENT: &'static str = "E_CLAIM_MISSING_BYTE_REFINEMENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_MISSING_SOURCE_PROPERTY: &'static str = "E_CLAIM_MISSING_SOURCE_PROPERTY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_METADATA_MISMATCH: &'static str = "E_CLAIM_METADATA_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_MISSING_COMPOSITION_THEOREM: &'static str = "E_CLAIM_MISSING_COMPOSITION_THEOREM";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_CLAIM_ASSUMPTION_MISMATCH: &'static str = "E_CLAIM_ASSUMPTION_MISMATCH";

/// Number of closed `ClaimKind` variants (`5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_KIND_COUNT: usize = 5usize;

/// Exact ASCII tag byte arrays for [`ClaimKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_TAG_MODEL_THEOREM_BYTES: [u8; 12] = [
    0x4du8, 0x6fu8, 0x64u8, 0x65u8, 0x6cu8, 0x54u8, 0x68u8, 0x65u8, 0x6fu8, 0x72u8, 0x65u8, 0x6du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_TAG_SOURCE_PROPERTY_BYTES: [u8; 14] = [
    0x53u8, 0x6fu8, 0x75u8, 0x72u8, 0x63u8, 0x65u8, 0x50u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x72u8,
    0x74u8, 0x79u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_TAG_BYTE_REFINEMENT_BYTES: [u8; 14] = [
    0x42u8, 0x79u8, 0x74u8, 0x65u8, 0x52u8, 0x65u8, 0x66u8, 0x69u8, 0x6eu8, 0x65u8, 0x6du8, 0x65u8,
    0x6eu8, 0x74u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_TAG_IMAGE_COMPOSITION_BYTES: [u8; 16] = [
    0x49u8, 0x6du8, 0x61u8, 0x67u8, 0x65u8, 0x43u8, 0x6fu8, 0x6du8, 0x70u8, 0x6fu8, 0x73u8, 0x69u8,
    0x74u8, 0x69u8, 0x6fu8, 0x6eu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_TAG_OBSERVED_RUN_BYTES: [u8; 11] = [
    0x4fu8, 0x62u8, 0x73u8, 0x65u8, 0x72u8, 0x76u8, 0x65u8, 0x64u8, 0x52u8, 0x75u8, 0x6eu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SLASH_BYTE: [u8; 1] = [0x2fu8];

/// Canonical tag strings for [`ClaimKind`] indexed by discriminant.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_KIND_TAGS: [&'static str; 5] = [
    "ModelTheorem",
    "SourceProperty",
    "ByteRefinement",
    "ImageComposition",
    "ObservedRun",
];

/// Canonical tag strings for [`ClaimProvenance`] indexed by discriminant.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_PROVENANCE_TAGS: [&'static str; 2] =
    ["declarative-display-only", "checker-replayed"];

/// Canonical AsciiDoc table header for `ClaimRegistry::render_vault_claim_table`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_VAULT_TABLE_HEADER: &'static str = concat!(
    "|===\n| Claim ID | Entry Symbol | Observation Model | ",
    "Composition Theorem | Provenance | Proposition | Checker Closure | Assumptions"
);

/// Canonical spec profile manifest JSON schema identifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_PROFILE_MANIFEST_SCHEMA: &'static str = "noble-pcc-spec-profile-manifest/v1";

/// Exact ASCII bytes of [`SPEC_PROFILE_MANIFEST_SCHEMA`] (`34` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_PROFILE_MANIFEST_SCHEMA_BYTES: [u8; 34] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x73u8, 0x70u8,
    0x65u8, 0x63u8, 0x2du8, 0x70u8, 0x72u8, 0x6fu8, 0x66u8, 0x69u8, 0x6cu8, 0x65u8, 0x2du8, 0x6du8,
    0x61u8, 0x6eu8, 0x69u8, 0x66u8, 0x65u8, 0x73u8, 0x74u8, 0x2fu8, 0x76u8, 0x31u8,
];

/// Canonical spec profile manifest BLAKE3 digest domain separator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &'static str =
    "noble-spec-profile-manifest-digest/v1";

/// Exact ASCII bytes of [`SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN`] (`37` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN_BYTES: [u8; 37] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x73u8, 0x70u8, 0x65u8, 0x63u8, 0x2du8, 0x70u8,
    0x72u8, 0x6fu8, 0x66u8, 0x69u8, 0x6cu8, 0x65u8, 0x2du8, 0x6du8, 0x61u8, 0x6eu8, 0x69u8, 0x66u8,
    0x65u8, 0x73u8, 0x74u8, 0x2du8, 0x64u8, 0x69u8, 0x67u8, 0x65u8, 0x73u8, 0x74u8, 0x2fu8, 0x76u8,
    0x31u8,
];

/// Canonical LMS signature kind expected on spec profile manifests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_MANIFEST_LMS_SIG_KIND: &'static str = "lms_shake_m32_h5_cnsa2";

/// Exact ASCII bytes of [`SPEC_MANIFEST_LMS_SIG_KIND`] (`22` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SPEC_MANIFEST_LMS_SIG_KIND_BYTES: [u8; 22] = [
    0x6cu8, 0x6du8, 0x73u8, 0x5fu8, 0x73u8, 0x68u8, 0x61u8, 0x6bu8, 0x65u8, 0x5fu8, 0x6du8, 0x33u8,
    0x32u8, 0x5fu8, 0x68u8, 0x35u8, 0x5fu8, 0x63u8, 0x6eu8, 0x73u8, 0x61u8, 0x32u8,
];

/// Exact ASCII bytes of `"E_LMS_ROOT_MISMATCH"` (`19` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LMS_ROOT_MISMATCH_BYTES: [u8; 19] = [
    0x45u8, 0x5fu8, 0x4cu8, 0x4du8, 0x53u8, 0x5fu8, 0x52u8, 0x4fu8, 0x4fu8, 0x54u8, 0x5fu8, 0x4du8,
    0x49u8, 0x53u8, 0x4du8, 0x41u8, 0x54u8, 0x43u8, 0x48u8,
];

/// Maximum number of `SwImportId` entries permitted in a spec profile manifest (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256usize;

/// Spec profile manifest error codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_DUPLICATE_JSON_KEY: &'static str = "E_MANIFEST_DUPLICATE_JSON_KEY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_UNKNOWN_JSON_FIELD: &'static str = "E_MANIFEST_UNKNOWN_JSON_FIELD";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_INVALID_JSON: &'static str = "E_MANIFEST_INVALID_JSON";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SCHEMA_MISMATCH: &'static str = "E_MANIFEST_SCHEMA_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SIGNATURE_KIND_MISMATCH: &'static str = "E_MANIFEST_SIGNATURE_KIND_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_INVALID_HEX: &'static str = "E_MANIFEST_INVALID_HEX";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SW_IMPORT_DUPLICATE: &'static str = "E_MANIFEST_SW_IMPORT_DUPLICATE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_TOO_MANY_SW_IMPORTS: &'static str = "E_MANIFEST_TOO_MANY_SW_IMPORTS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SW_IMPORT_UNRESOLVED: &'static str = "E_MANIFEST_SW_IMPORT_UNRESOLVED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_DIGEST_MISMATCH: &'static str = "E_MANIFEST_DIGEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SIGNATURE_MALFORMED: &'static str = "E_MANIFEST_SIGNATURE_MALFORMED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_MANIFEST_SIGNATURE_INVALID: &'static str = "E_MANIFEST_SIGNATURE_INVALID";

/// Base `.olean` stage error codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_IO: &'static str = "E_OPTB_BASE_STAGE_IO";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_MANIFEST_INVALID: &'static str = "E_OPTB_BASE_STAGE_MANIFEST_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_COMPILE_FAILED: &'static str = "E_OPTB_BASE_STAGE_COMPILE_FAILED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_SOURCE_MISSING: &'static str = "E_OPTB_BASE_STAGE_SOURCE_MISSING";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_MISSING: &'static str = "E_OPTB_BASE_STAGE_MISSING";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN: &'static str = "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_INVALID_ENTRY: &'static str = "E_OPTB_BASE_STAGE_INVALID_ENTRY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_OPTB_BASE_STAGE_OLEAN_TAMPERED: &'static str = "E_OPTB_BASE_STAGE_OLEAN_TAMPERED";

/// Base `.olean` stage default cold-compile timeout per module (`300_000` ms).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_DEFAULT_COMPILE_TIMEOUT_MS: u64 = 300_000u64;

/// Private read-write directory permission mode during staging (`0o700`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_RW_DIR_MODE: u32 = 0o700u32;

/// Private read-write file permission mode before sealing (`0o600`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_RW_FILE_MODE: u32 = 0o600u32;

/// Prebuilt candidate selection tag: `<root>/<cache_key>` directory (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PREBUILT_CANDIDATE_KEY_DIR: u8 = 0u8;

/// Prebuilt candidate selection tag: `<root>` directly contains manifest (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PREBUILT_CANDIDATE_ROOT_DIR: u8 = 1u8;

/// Prebuilt candidate selection tag: no prebuilt candidate found (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PREBUILT_CANDIDATE_NONE: u8 = 2u8;

/// Stage mode tag: zero-copy hardlinked (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MODE_ZERO_COPY: u8 = 0u8;

/// Stage mode tag: private copy fallback (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE_MODE_PRIVATE_COPY: u8 = 1u8;

/// Behavioral spec definition-name prefix bytes (`"NobleSpec.h"`, `11` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BEHAVIORAL_SPEC_PREFIX_BYTES: [u8; 11] = [
    0x4eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x53u8, 0x70u8, 0x65u8, 0x63u8, 0x2eu8, 0x68u8,
];

/// Exact byte length of `"NobleSpec.h"` + 64 lower-hex chars (`75` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BEHAVIORAL_SPEC_DEF_NAME_LEN: usize = 75usize;

/// Verification depth tag: `CompilationVerified` (`0`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_DEPTH_COMPILATION_VERIFIED: u8 = 0u8;

/// Verification depth tag: `SpecVerified` (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_DEPTH_SPEC_VERIFIED: u8 = 1u8;

/// Fixed buffer capacity for formatted `prlimit` CLI arguments (`160` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_PRLIMIT_BUF_LEN: usize = 160usize;

/// Fixed buffer capacity for formatted Stage-1 Lean CLI arguments (`600` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_STAGE1_ARGS_BUF_LEN: usize = 600usize;

/// Fixed buffer capacity for formatted module filenames (`270` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_FILENAME_BUF_LEN: usize = 270usize;

/// Maximum recursive removal depth for private ephemeral sandbox trees (`256`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_MAX_REMOVE_DEPTH: u16 = 256u16;

/// Streaming read buffer size for sealed sandbox export capture (`64 KiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_STREAM_BUF_BYTES: usize = 65_536usize;

/// Sealed export file read-only permission mode (`0o400`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_FILE_MODE_RO: u32 = 0o400u32;

/// Sealed export directory read-only permission mode (`0o500`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_DIR_MODE_RO: u32 = 0o500u32;

/// Bounded `con-ron` `--jobs=N` CLI argument strings (`1..=8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_CON_RON_JOBS_FLAGS: [&'static str; 8] = [
    "--jobs=1", "--jobs=2", "--jobs=3", "--jobs=4", "--jobs=5", "--jobs=6", "--jobs=7", "--jobs=8",
];

/// Stage-2 sandbox shell head arguments (`["-eu", "-c", OPTB_STAGE2_SH_SCRIPT, "e"]`).
pub const OPTB_STAGE2_SH_HEAD_ARGS: [&'static str; 4] = ["-eu", "-c", OPTB_STAGE2_SH_SCRIPT, "e"];

/// Exact ASCII bytes for `prlimit` argument fragments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_PREFIX_CPU: [u8; 6] = [0x2du8, 0x2du8, 0x63u8, 0x70u8, 0x75u8, 0x3du8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_PREFIX_AS: [u8; 6] = [0x20u8, 0x2du8, 0x2du8, 0x61u8, 0x73u8, 0x3du8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_PREFIX_FSIZE: [u8; 9] = [
    0x20u8, 0x2du8, 0x2du8, 0x66u8, 0x73u8, 0x69u8, 0x7au8, 0x65u8, 0x3du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_PREFIX_NPROC: [u8; 9] = [
    0x20u8, 0x2du8, 0x2du8, 0x6eu8, 0x70u8, 0x72u8, 0x6fu8, 0x63u8, 0x3du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_SUFFIX_NOFILE: [u8; 16] = [
    0x20u8, 0x2du8, 0x2du8, 0x6eu8, 0x6fu8, 0x66u8, 0x69u8, 0x6cu8, 0x65u8, 0x3du8, 0x32u8, 0x35u8,
    0x36u8, 0x20u8, 0x2du8, 0x2du8,
];

/// Exact ASCII bytes for Stage-1 Lean CLI fragments.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_LEAN_PREFIX: [u8; 20] = [
    0x2du8, 0x6au8, 0x20u8, 0x31u8, 0x20u8, 0x2du8, 0x52u8, 0x20u8, 0x2fu8, 0x69u8, 0x6eu8, 0x20u8,
    0x2du8, 0x6fu8, 0x20u8, 0x2fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6bu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_OLEAN_IN_MID: [u8; 11] = [
    0x2eu8, 0x6fu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8, 0x20u8, 0x2fu8, 0x69u8, 0x6eu8, 0x2fu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXT_LEAN_BYTES: [u8; 5] = [0x2eu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXT_OLEAN_BYTES: [u8; 6] = [0x2eu8, 0x6fu8, 0x6cu8, 0x65u8, 0x61u8, 0x6eu8];

/// Maximum hardening policy bitmask (`5` bits -> `0x1f`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const HARDENING_MASK_ALL: u8 = 0x1fu8;

/// Exact ASCII bytes of `"noble-pcc-optb-base-closure/v2"` (`30` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BASE_CLOSURE_DOMAIN_BYTES: [u8; 30] = [
    0x6eu8, 0x6fu8, 0x62u8, 0x6cu8, 0x65u8, 0x2du8, 0x70u8, 0x63u8, 0x63u8, 0x2du8, 0x6fu8, 0x70u8,
    0x74u8, 0x62u8, 0x2du8, 0x62u8, 0x61u8, 0x73u8, 0x65u8, 0x2du8, 0x63u8, 0x6cu8, 0x6fu8, 0x73u8,
    0x75u8, 0x72u8, 0x65u8, 0x2fu8, 0x76u8, 0x32u8,
];

/// Fixed capacities for discrete sandbox argv, v2 bundle, callee names, and expanded AST ops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_ARGV_CAP: usize = 72usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const SANDBOX_BUNDLE_V2_CAP: usize = 512usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CALLEE_NAMES_BUF_CAP: usize = 320usize;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STMT_FLAT_OPS_CAP: usize = 1_024usize;

/// ASCII prefix/suffix bytes for discrete sandbox arguments and callee/vault formatting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WORK_SLASH_BYTES: [u8; 6] = [0x2fu8, 0x77u8, 0x6fu8, 0x72u8, 0x6bu8, 0x2fu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const IN_SLASH_BYTES: [u8; 4] = [0x2fu8, 0x69u8, 0x6eu8, 0x2fu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_TOK_AS: [u8; 5] = [0x2du8, 0x2du8, 0x61u8, 0x73u8, 0x3du8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_TOK_FSIZE: [u8; 8] = [
    0x2du8, 0x2du8, 0x66u8, 0x73u8, 0x69u8, 0x7au8, 0x65u8, 0x3du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRLIMIT_TOK_NPROC: [u8; 8] = [
    0x2du8, 0x2du8, 0x6eu8, 0x70u8, 0x72u8, 0x6fu8, 0x63u8, 0x3du8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXT_BYTES_SUFFIX: [u8; 6] = [0x2eu8, 0x62u8, 0x79u8, 0x74u8, 0x65u8, 0x73u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXT_SOUND_SUFFIX: [u8; 6] = [0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_NONE_BYTES: [u8; 4] = [0x6eu8, 0x6fu8, 0x6eu8, 0x65u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_ROW_OPEN: [u8; 3] = [0x7cu8, 0x20u8, 0x60u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_SEP_BT_BT: [u8; 5] = [0x60u8, 0x20u8, 0x7cu8, 0x20u8, 0x60u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_SEP_BT_PL: [u8; 4] = [0x60u8, 0x20u8, 0x7cu8, 0x20u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_SEP_PL_BT: [u8; 4] = [0x20u8, 0x7cu8, 0x20u8, 0x60u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VAULT_AX_SEP: [u8; 2] = [0x3bu8, 0x20u8];

/// Pre-formatted AsciiDoc section headers for each `ClaimKind`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_HDR_MODEL_THEOREM: &'static str = concat!(
    "=== ModelTheorem\n\n|===\n| Claim ID | Entry | Observation Model | Composition Theorem",
    " | Provenance | Proposition | Checker Closure | Assumptions\n\n"
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_HDR_SOURCE_PROPERTY: &'static str = concat!(
    "=== SourceProperty\n\n|===\n| Claim ID | Entry | Observation Model | Composition Theorem",
    " | Provenance | Proposition | Checker Closure | Assumptions\n\n"
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_HDR_BYTE_REFINEMENT: &'static str = concat!(
    "=== ByteRefinement\n\n|===\n| Claim ID | Entry | Observation Model | Composition Theorem",
    " | Provenance | Proposition | Checker Closure | Assumptions\n\n"
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_HDR_IMAGE_COMPOSITION: &'static str = concat!(
    "=== ImageComposition\n\n|===\n| Claim ID | Entry | Observation Model | Composition Theorem",
    " | Provenance | Proposition | Checker Closure | Assumptions\n\n"
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CLAIM_HDR_OBSERVED_RUN: &'static str = concat!(
    "=== ObservedRun\n\n|===\n| Claim ID | Entry | Observation Model | Composition Theorem",
    " | Provenance | Proposition | Checker Closure | Assumptions\n\n"
);

/// Single-line return type aliases (preventing multi-line `rustfmt` breaks on `pub fn`).
pub type SpecHex6 = [[u8; 32]; 6];
pub type SpecHex6Res = Result<SpecHex6, ClaimSpecCoreError>;
pub type ClaimWitRes = Result<VerifiedClaimRegistryWitness, ClaimSpecCoreError>;
pub type SpecWitRes = Result<VerifiedSpecManifestWitness, ClaimSpecCoreError>;
pub type StmtWitRes = Result<VerifiedStmtBuilderWitness, ClaimSpecCoreError>;
pub type CalleePlanRes = Result<LinkedCalleeEmitPlan, ClaimSpecCoreError>;
pub type BspecActRes = Result<BehavioralSpecAction, ClaimSpecCoreError>;
pub type StageExitRes = Result<StageExitDecision, SandboxOutputCoreError>;
pub type UsizeRes = Result<usize, ClaimSpecCoreError>;
pub type U64Res = Result<u64, ClaimSpecCoreError>;
pub type U8Res = Result<u8, ClaimSpecCoreError>;
pub type BoolRes = Result<bool, ClaimSpecCoreError>;
/// Fixed buffer capacity for combined Stage-1 filenames, Lean args, and both `prlimit` arg strings.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_SANDBOX_BUNDLE_BUF_LEN: usize = 1_536usize;

pub type BundleOffsetsRes = Result<[usize; 6], ClaimSpecCoreError>;
pub type BundleV2Res = Result<[usize; 12], ClaimSpecCoreError>;
pub type CalleeNamesRes = Result<[usize; 4], ClaimSpecCoreError>;
pub type BindHex5Res = Result<(), usize>;
pub type OptUsize = Option<usize>;
pub type U32StmtRes = Result<u32, StmtStageCoreError>;
pub type UnitStmtRes = Result<(), StmtStageCoreError>;
pub type UnitSbxRes = Result<(), SandboxOutputCoreError>;
pub type UnitRes = Result<(), ClaimSpecCoreError>;

// ============================================================================
// 2. Closed Enums, POD Structs & 3 Private-Field Sealed Witnesses (+6 E0451)
// ============================================================================

/// Closed enum of `ClaimRegistry` claim kinds (`#![no_std]`, zero invalid states).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimKind {
    ModelTheorem,
    SourceProperty,
    ByteRefinement,
    ImageComposition,
    ObservedRun,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tag(self) -> &'static str {
        CLAIM_KIND_TAGS[self as usize]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn all() -> [Self; 5] {
        [
            Self::ModelTheorem,
            Self::SourceProperty,
            Self::ByteRefinement,
            Self::ImageComposition,
            Self::ObservedRun,
        ]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn to_core(self) -> CoreClaimKind {
        match self {
            Self::ModelTheorem => CoreClaimKind::ModelTheorem,
            Self::SourceProperty => CoreClaimKind::SourceProperty,
            Self::ByteRefinement => CoreClaimKind::ByteRefinement,
            Self::ImageComposition => CoreClaimKind::ImageComposition,
            Self::ObservedRun => CoreClaimKind::ObservedRun,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_claim_kind_u8(self)))]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::ModelTheorem => 0u8,
            Self::SourceProperty => 1u8,
            Self::ByteRefinement => 2u8,
            Self::ImageComposition => 3u8,
            Self::ObservedRun => 4u8,
        }
    }
}

/// Closed enum of `ClaimRegistry` provenance levels (`#![no_std]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClaimProvenance {
    DeclarativeDisplayOnly,
    CheckerReplayed,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimProvenance {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tag(self) -> &'static str {
        CLAIM_PROVENANCE_TAGS[self as usize]
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn to_core(self) -> CoreClaimProvenance {
        match self {
            Self::DeclarativeDisplayOnly => CoreClaimProvenance::DeclarativeDisplayOnly,
            Self::CheckerReplayed => CoreClaimProvenance::CheckerReplayed,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_core(p: CoreClaimProvenance) -> Self {
        match p {
            CoreClaimProvenance::DeclarativeDisplayOnly => Self::DeclarativeDisplayOnly,
            CoreClaimProvenance::CheckerReplayed => Self::CheckerReplayed,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_claim_prov_u8(self)))]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::DeclarativeDisplayOnly => 0u8,
            Self::CheckerReplayed => 1u8,
        }
    }
}

/// Per-kind claim summary counts for `ClaimRegistry::kind_counts`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClaimKindCounts {
    pub total: usize,
    pub model_theorem: usize,
    pub source_property: usize,
    pub byte_refinement: usize,
    pub image_composition: usize,
    pub observed_run: usize,
}

/// Closed enum of Option B artifact byte-list layouts in Lean.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArtifactByteListLayout {
    FlatListUInt8,
    ChunkedListOfLists,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ArtifactByteListLayout {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_chunked(self) -> bool {
        match self {
            Self::FlatListUInt8 => false,
            Self::ChunkedListOfLists => true,
        }
    }
}

/// Closed enum of base `.olean` stage acquisition origins.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageSource {
    CacheHit,
    ColdBuilt,
}

/// Closed error enum for `pcc_claim_spec_core` validation and framing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimSpecCoreError {
    ClaimIdMismatch,
    ClaimMissingDependency,
    ClaimCycleDetected,
    ClaimMissingByteRefinement,
    ClaimMissingSourceProperty,
    ClaimMetadataMismatch,
    ClaimMissingCompositionTheorem,
    ClaimAssumptionMismatch,
    ManifestSchemaMismatch,
    ManifestSignatureKindMismatch,
    ManifestTooManySwImports,
    ManifestInvalidHex,
    ManifestSwImportDuplicate,
    ManifestSwImportUnresolved(usize),
    ManifestDigestMismatch,
    StageNotDirectory,
    StageSymlinkForbidden,
    StageFileNotRegular,
    StageFileTooLarge,
    StageOleanTampered,
    StageCompileFailed,
    StageInvalidModuleName,
    StmtCore(StmtStageCoreError),
    SandboxQuotaExceeded,
    SandboxSealedTampered,
    SandboxNanodaFailed,
    SandboxConRonFailed,
    SandboxUnpinnedKernel,
    SandboxBufferTooSmall,
    SandboxInvalidModuleName,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimSpecCoreError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn error_code(self) -> &'static str {
        match self {
            Self::ClaimIdMismatch => E_CLAIM_ID_MISMATCH,
            Self::ClaimMissingDependency => E_CLAIM_MISSING_DEPENDENCY,
            Self::ClaimCycleDetected => E_CLAIM_CYCLE_DETECTED,
            Self::ClaimMissingByteRefinement => E_CLAIM_MISSING_BYTE_REFINEMENT,
            Self::ClaimMissingSourceProperty => E_CLAIM_MISSING_SOURCE_PROPERTY,
            Self::ClaimMetadataMismatch => E_CLAIM_METADATA_MISMATCH,
            Self::ClaimMissingCompositionTheorem => E_CLAIM_MISSING_COMPOSITION_THEOREM,
            Self::ClaimAssumptionMismatch => E_CLAIM_ASSUMPTION_MISMATCH,
            Self::ManifestSchemaMismatch => E_MANIFEST_SCHEMA_MISMATCH,
            Self::ManifestSignatureKindMismatch => E_MANIFEST_SIGNATURE_KIND_MISMATCH,
            Self::ManifestTooManySwImports => E_MANIFEST_TOO_MANY_SW_IMPORTS,
            Self::ManifestInvalidHex => E_MANIFEST_INVALID_HEX,
            Self::ManifestSwImportDuplicate => E_MANIFEST_SW_IMPORT_DUPLICATE,
            Self::ManifestSwImportUnresolved(_) => E_MANIFEST_SW_IMPORT_UNRESOLVED,
            Self::ManifestDigestMismatch => E_MANIFEST_DIGEST_MISMATCH,
            Self::StageNotDirectory => E_OPTB_BASE_STAGE_MISSING,
            Self::StageSymlinkForbidden => E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN,
            Self::StageFileNotRegular => E_OPTB_BASE_STAGE_IO,
            Self::StageFileTooLarge => E_OPTB_BASE_STAGE_IO,
            Self::StageOleanTampered => E_OPTB_BASE_STAGE_OLEAN_TAMPERED,
            Self::StageCompileFailed => E_OPTB_BASE_STAGE_COMPILE_FAILED,
            Self::StageInvalidModuleName => E_OPTB_BASE_STAGE_INVALID_ENTRY,
            Self::StmtCore(e) => e.error_code(),
            Self::SandboxQuotaExceeded => "E_OPTB_EXPORT_QUOTA_EXCEEDED",
            Self::SandboxSealedTampered => "E_OPTB_SEALED_EXPORT_TAMPERED",
            Self::SandboxNanodaFailed => "E_OPTB_NANODA_FAILED",
            Self::SandboxConRonFailed => "E_OPTB_CON_RON_FAILED",
            Self::SandboxUnpinnedKernel => "E_WITNESS_UNPINNED_KERNEL",
            Self::SandboxBufferTooSmall => "E_OPTB_SANDBOX_SETUP_FAILED",
            Self::SandboxInvalidModuleName => "E_OPTB_INVALID_IDENTIFIER",
        }
    }
}

/// Pairwise join outcome returned by [`ClaimJoinScanState::step`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimJoinPairStep {
    JoinedCheckerReplayed,
    JoinedDeclarativeFallback,
    MetadataOnly,
    AssumptionMismatch,
    MetadataMismatch,
}

/// Deterministic scan accumulator for `ClaimRegistry::require_release_kernel`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimJoinScanState {
    pub checked_pairs: usize,
    pub meta_ok: bool,
    pub thm_ok: bool,
    pub has_fallback: bool,
    pub has_replayed: bool,
}

/// Planned linked-callee emission metadata produced by [`verify_linked_callee_plan_and_emit`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkedCalleeEmitPlan {
    pub op_count: usize,
    pub placed_bytes_len: usize,
    pub needs_sound_companion: bool,
    pub callee_kind_tag: u8,
    pub target_offset: u64,
}

/// Closed decision enum for `BehavioralSpecAstDigest` verification in `option_b_sandbox.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BehavioralSpecAction {
    BindDefAndRecord,
    RecordCompanion,
}

/// Closed decision enum for `run_bwrap_stage` exit & reader outcome reconciliation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageExitDecision {
    Success,
    PropagateReaderError,
}

/// Non-forgeable private-field sealed witness proving a `ClaimRegistry` registration
/// or release-kernel join satisfied all BLAKE3 ID, DAG acyclicity, dependency closure,
/// and provenance non-escalation invariants in Verus (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness;
/// let _forged = VerifiedClaimRegistryWitness {
///     claim_id: [0u8; 32],
///     spec_id: [0u8; 32],
///     contract_id: [0u8; 32],
///     canonical_ssa_blake3: [0u8; 32],
///     artifact_blake3: [0u8; 32],
///     kind_tag: 2,
///     provenance_tag: 1,
///     dep_count: 0,
///     is_joined_kernel: true,
///     dag_acyclic_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedClaimRegistryWitness;
/// fn forge_replayed(w: VerifiedClaimRegistryWitness) -> VerifiedClaimRegistryWitness {
///     VerifiedClaimRegistryWitness { provenance_tag: 1, is_joined_kernel: true, ..w }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedClaimRegistryWitness {
    claim_id: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    canonical_ssa_blake3: [u8; 32],
    artifact_blake3: [u8; 32],
    kind_tag: u8,
    provenance_tag: u8,
    dep_count: usize,
    is_joined_kernel: bool,
    dag_acyclic_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedClaimRegistryWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_claim_id(*self)))]
    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_spec_id(*self)))]
    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_contract_id(*self)))]
    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_ssa(*self)))]
    pub const fn canonical_ssa_blake3(&self) -> [u8; 32] {
        self.canonical_ssa_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_artifact(*self)))]
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_kind_tag(*self)))]
    pub const fn kind_tag(&self) -> u8 {
        self.kind_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_prov_tag(*self)))]
    pub const fn provenance_tag(&self) -> u8 {
        self.provenance_tag
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_dep_count(*self)))]
    pub const fn dep_count(&self) -> usize {
        self.dep_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_is_joined(*self)))]
    pub const fn is_joined_kernel(&self) -> bool {
        self.is_joined_kernel
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_crw_dag_acyclic(*self)))]
    pub const fn dag_acyclic_verified(&self) -> bool {
        self.dag_acyclic_verified
    }
}

/// Non-forgeable private-field sealed witness proving a Spec Profile Manifest
/// passed schema, LMS signature-kind, strict 6-field lower-hex decoding, sorted
/// duplicate-free `SwImportId` catalog resolution, and domain-framed BLAKE3
/// digest verification in Verus (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness;
/// let _forged = VerifiedSpecManifestWitness {
///     spec_id: [0u8; 32],
///     contract_id: [0u8; 32],
///     abi_id: [0u8; 32],
///     semantics_closure_blake3: [0u8; 32],
///     target_theorem_ast_blake3: [0u8; 32],
///     manifest_blake3: [0u8; 32],
///     import_count: 0,
///     max_stack_bytes: 0,
///     max_unverified_rx_bytes: 0,
///     hardening_mask: 0x1f,
///     signing_message: [0u8; 155],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedSpecManifestWitness;
/// fn forge_digest(w: VerifiedSpecManifestWitness) -> VerifiedSpecManifestWitness {
///     VerifiedSpecManifestWitness { manifest_blake3: [0xffu8; 32], hardening_mask: 0x1f, ..w }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSpecManifestWitness {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    manifest_blake3: [u8; 32],
    import_count: usize,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_mask: u8,
    signing_message: [u8; LMS_SPEC_MANIFEST_MSG_BYTES],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedSpecManifestWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_spec_id(*self)))]
    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_contract_id(*self)))]
    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_abi_id(*self)))]
    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_sem_closure(*self)))]
    pub const fn semantics_closure_blake3(&self) -> [u8; 32] {
        self.semantics_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_target_thm(*self)))]
    pub const fn target_theorem_ast_blake3(&self) -> [u8; 32] {
        self.target_theorem_ast_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_manifest_b3(*self)))]
    pub const fn manifest_blake3(&self) -> [u8; 32] {
        self.manifest_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_import_count(*self)))]
    pub const fn import_count(&self) -> usize {
        self.import_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_max_stack(*self)))]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_max_rx(*self)))]
    pub const fn max_unverified_rx_bytes(&self) -> u64 {
        self.max_unverified_rx_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_smw_hardening_mask(*self)))]
    pub const fn hardening_mask(&self) -> u8 {
        self.hardening_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn signing_message(&self) -> &[u8; LMS_SPEC_MANIFEST_MSG_BYTES] {
        &self.signing_message
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ids5(&self) -> [[u8; 32]; 5] {
        [
            self.spec_id,
            self.contract_id,
            self.abi_id,
            self.semantics_closure_blake3,
            self.target_theorem_ast_blake3,
        ]
    }
}

/// Non-forgeable private-field sealed witness proving a consumer-owned Option B
/// statement builder obligation satisfied identifier validation, non-aliasing,
/// linked-graph SSA/image/stack parity, and depth classification in Verus
/// (`--no-cheating`).
///
/// Zero public fields, zero `pub fn new`, zero `Default`, zero `Deserialize`,
/// zero `Clone`, and zero `Copy`.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness;
/// let _forged = VerifiedStmtBuilderWitness {
///     artifact_len: 64,
///     max_stack_bytes: 1024,
///     callee_count: 0,
///     base_def_count: 4,
///     is_chunked: false,
///     is_linked: false,
///     uses_companion_prog_eq: false,
///     is_spec_verified: true,
///     requires_caller_def: false,
///     depth_tag: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::VerifiedStmtBuilderWitness;
/// fn forge_spec_flag(w: VerifiedStmtBuilderWitness) -> VerifiedStmtBuilderWitness {
///     VerifiedStmtBuilderWitness { is_spec_verified: true, depth_tag: 1, ..w }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStmtBuilderWitness {
    artifact_len: usize,
    max_stack_bytes: u64,
    callee_count: usize,
    base_def_count: usize,
    is_chunked: bool,
    is_linked: bool,
    uses_companion_prog_eq: bool,
    is_spec_verified: bool,
    requires_caller_def: bool,
    depth_tag: u8,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStmtBuilderWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_artifact_len(*self)))]
    pub const fn artifact_len(&self) -> usize {
        self.artifact_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_max_stack(*self)))]
    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_callee_count(*self)))]
    pub const fn callee_count(&self) -> usize {
        self.callee_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_base_def_count(*self)))]
    pub const fn base_def_count(&self) -> usize {
        self.base_def_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_is_chunked(*self)))]
    pub const fn is_chunked(&self) -> bool {
        self.is_chunked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_is_linked(*self)))]
    pub const fn is_linked(&self) -> bool {
        self.is_linked
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_companion(*self)))]
    pub const fn uses_companion_prog_eq(&self) -> bool {
        self.uses_companion_prog_eq
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_spec_verified(*self)))]
    pub const fn is_spec_verified(&self) -> bool {
        self.is_spec_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_requires_caller(*self)))]
    pub const fn requires_caller_def(&self) -> bool {
        self.requires_caller_def
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_sbw_depth_tag(*self)))]
    pub const fn depth_tag(&self) -> u8 {
        self.depth_tag
    }
}

// ============================================================================
// 3. Verus Formal Specifications & Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

// --- 3A. Witness Accessor Specs ---

pub closed spec fn spec_crw_claim_id(w: VerifiedClaimRegistryWitness) -> [u8; 32] {
    w.claim_id
}

pub closed spec fn spec_crw_spec_id(w: VerifiedClaimRegistryWitness) -> [u8; 32] {
    w.spec_id
}

pub closed spec fn spec_crw_contract_id(w: VerifiedClaimRegistryWitness) -> [u8; 32] {
    w.contract_id
}

pub closed spec fn spec_crw_ssa(w: VerifiedClaimRegistryWitness) -> [u8; 32] {
    w.canonical_ssa_blake3
}

pub closed spec fn spec_crw_artifact(w: VerifiedClaimRegistryWitness) -> [u8; 32] {
    w.artifact_blake3
}

pub closed spec fn spec_crw_kind_tag(w: VerifiedClaimRegistryWitness) -> u8 {
    w.kind_tag
}

pub closed spec fn spec_crw_prov_tag(w: VerifiedClaimRegistryWitness) -> u8 {
    w.provenance_tag
}

pub closed spec fn spec_crw_dep_count(w: VerifiedClaimRegistryWitness) -> usize {
    w.dep_count
}

pub closed spec fn spec_crw_is_joined(w: VerifiedClaimRegistryWitness) -> bool {
    w.is_joined_kernel
}

pub closed spec fn spec_crw_dag_acyclic(w: VerifiedClaimRegistryWitness) -> bool {
    w.dag_acyclic_verified
}

pub closed spec fn spec_smw_spec_id(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.spec_id
}

pub closed spec fn spec_smw_contract_id(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.contract_id
}

pub closed spec fn spec_smw_abi_id(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.abi_id
}

pub closed spec fn spec_smw_sem_closure(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.semantics_closure_blake3
}

pub closed spec fn spec_smw_target_thm(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.target_theorem_ast_blake3
}

pub closed spec fn spec_smw_manifest_b3(w: VerifiedSpecManifestWitness) -> [u8; 32] {
    w.manifest_blake3
}

pub closed spec fn spec_smw_import_count(w: VerifiedSpecManifestWitness) -> usize {
    w.import_count
}

pub closed spec fn spec_smw_max_stack(w: VerifiedSpecManifestWitness) -> u64 {
    w.max_stack_bytes
}

pub closed spec fn spec_smw_max_rx(w: VerifiedSpecManifestWitness) -> u64 {
    w.max_unverified_rx_bytes
}

pub closed spec fn spec_smw_hardening_mask(w: VerifiedSpecManifestWitness) -> u8 {
    w.hardening_mask
}

pub closed spec fn spec_sbw_artifact_len(w: VerifiedStmtBuilderWitness) -> usize {
    w.artifact_len
}

pub closed spec fn spec_sbw_max_stack(w: VerifiedStmtBuilderWitness) -> u64 {
    w.max_stack_bytes
}

pub closed spec fn spec_sbw_callee_count(w: VerifiedStmtBuilderWitness) -> usize {
    w.callee_count
}

pub closed spec fn spec_sbw_base_def_count(w: VerifiedStmtBuilderWitness) -> usize {
    w.base_def_count
}

pub closed spec fn spec_sbw_is_chunked(w: VerifiedStmtBuilderWitness) -> bool {
    w.is_chunked
}

pub closed spec fn spec_sbw_is_linked(w: VerifiedStmtBuilderWitness) -> bool {
    w.is_linked
}

pub closed spec fn spec_sbw_companion(w: VerifiedStmtBuilderWitness) -> bool {
    w.uses_companion_prog_eq
}

pub closed spec fn spec_sbw_spec_verified(w: VerifiedStmtBuilderWitness) -> bool {
    w.is_spec_verified
}

pub closed spec fn spec_sbw_requires_caller(w: VerifiedStmtBuilderWitness) -> bool {
    w.requires_caller_def
}

pub closed spec fn spec_sbw_depth_tag(w: VerifiedStmtBuilderWitness) -> u8 {
    w.depth_tag
}

// --- 3B. Claim Registry Specs ---

pub open spec fn spec_claim_kind_u8(k: ClaimKind) -> u8 {
    match k {
        ClaimKind::ModelTheorem => 0u8,
        ClaimKind::SourceProperty => 1u8,
        ClaimKind::ByteRefinement => 2u8,
        ClaimKind::ImageComposition => 3u8,
        ClaimKind::ObservedRun => 4u8,
    }
}

pub open spec fn spec_claim_prov_u8(p: ClaimProvenance) -> u8 {
    match p {
        ClaimProvenance::DeclarativeDisplayOnly => 0u8,
        ClaimProvenance::CheckerReplayed => 1u8,
    }
}

pub open spec fn spec_claim_kind_counts_sum(c: ClaimKindCounts) -> int {
    (c.model_theorem as int)
        + (c.source_property as int)
        + (c.byte_refinement as int)
        + (c.image_composition as int)
        + (c.observed_run as int)
}

pub open spec fn spec_claim_kind_counts_wf(c: ClaimKindCounts) -> bool {
    (c.total as int) == spec_claim_kind_counts_sum(c)
}

pub open spec fn spec_claim_filter_match(
    rec_kind: ClaimKind,
    want_kind: ClaimKind,
    spec_eq: bool,
    contract_eq: bool,
    ssa_eq: bool,
    chk_art: bool,
    art_eq: bool,
) -> bool {
    rec_kind == want_kind && spec_eq && contract_eq && ssa_eq && (!chk_art || art_eq)
}

pub open spec fn spec_claim_join_scan_wf(s: ClaimJoinScanState) -> bool {
    (s.has_replayed ==> s.has_fallback)
        && (s.has_fallback ==> (s.meta_ok && s.thm_ok))
        && (s.thm_ok ==> s.meta_ok)
}

pub open spec fn spec_claim_provenance_joined(
    br_p: ClaimProvenance,
    sp_p: ClaimProvenance,
) -> ClaimProvenance {
    if br_p == ClaimProvenance::CheckerReplayed && sp_p == ClaimProvenance::CheckerReplayed {
        ClaimProvenance::CheckerReplayed
    } else {
        ClaimProvenance::DeclarativeDisplayOnly
    }
}

pub closed spec fn spec_claim_id_hasher_wf(h: ClaimIdHasher) -> bool {
    spec_hasher_wf(h.inner)
}

// --- 3C. Spec Manifest Specs ---

pub open spec fn spec_pack_hardening(h: [bool; 5]) -> u8 {
    let b0: u8 = if h[0] { 1u8 } else { 0u8 };
    let b1: u8 = if h[1] { 2u8 } else { 0u8 };
    let b2: u8 = if h[2] { 4u8 } else { 0u8 };
    let b3: u8 = if h[3] { 8u8 } else { 0u8 };
    let b4: u8 = if h[4] { 16u8 } else { 0u8 };
    (b0 | b1 | b2 | b3 | b4)
}

pub open spec fn spec_unpack_hardening(mask: u8) -> [bool; 5] {
    [
        (mask & 1u8) != 0u8,
        (mask & 2u8) != 0u8,
        (mask & 4u8) != 0u8,
        (mask & 8u8) != 0u8,
        (mask & 16u8) != 0u8,
    ]
}

pub open spec fn spec_bytes32_lt_from(a: [u8; 32], b: [u8; 32], k: int) -> bool
    decreases 32 - k,
{
    if k < 0 || k >= 32 {
        false
    } else if a[k] < b[k] {
        true
    } else if a[k] > b[k] {
        false
    } else {
        spec_bytes32_lt_from(a, b, k + 1)
    }
}

pub open spec fn spec_bytes32_lt(a: [u8; 32], b: [u8; 32]) -> bool {
    spec_bytes32_lt_from(a, b, 0)
}

pub open spec fn spec_b3_eq(a: [u8; 32], b: [u8; 32]) -> bool {
    spec_digest_eq(a@, b@)
}

pub open spec fn spec_bytes32_le(a: [u8; 32], b: [u8; 32]) -> bool {
    spec_bytes32_lt(a, b) || spec_b3_eq(a, b)
}

pub open spec fn spec_slice_sorted_bytes32(s: Seq<[u8; 32]>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> spec_bytes32_le(s[i], s[j])
}

pub open spec fn spec_slice_strictly_sorted_bytes32(s: Seq<[u8; 32]>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> spec_bytes32_lt(s[i], s[j])
}

pub open spec fn spec_bytes32_in_seq(needle: [u8; 32], hay: Seq<[u8; 32]>) -> bool {
    exists|i: int| 0 <= i < hay.len() && spec_b3_eq(hay[i], needle)
}

// --- 3D. Base Stage, Stmt Builder & Sandbox Specs ---

pub open spec fn spec_stage_mode_tag(all_hardlinked: bool) -> u8 {
    if all_hardlinked {
        STAGE_MODE_ZERO_COPY
    } else {
        STAGE_MODE_PRIVATE_COPY
    }
}

pub open spec fn spec_stage_should_upgrade_v1(is_v2: bool, allow_upgrade: bool) -> bool {
    !is_v2 && allow_upgrade
}

pub open spec fn spec_prebuilt_candidate_tag(key_exists: bool, manifest_exists: bool) -> u8 {
    if key_exists {
        PREBUILT_CANDIDATE_KEY_DIR
    } else if manifest_exists {
        PREBUILT_CANDIDATE_ROOT_DIR
    } else {
        PREBUILT_CANDIDATE_NONE
    }
}

pub open spec fn spec_stage_compile_ok(ok: bool, exit_code: Option<i32>) -> bool {
    ok && match exit_code {
        Some(c) => c == 0i32,
        None => false,
    }
}

pub open spec fn spec_stmt_depth_tag(is_spec_verified: bool) -> u8 {
    if is_spec_verified {
        STMT_DEPTH_SPEC_VERIFIED
    } else {
        STMT_DEPTH_COMPILATION_VERIFIED
    }
}

pub open spec fn spec_expected_def_base_count(
    requires_caller_def: bool,
    has_behavioral_spec: bool,
) -> usize {
    (4int
        + (if requires_caller_def { 1int } else { 0int })
        + (if has_behavioral_spec { 1int } else { 0int })) as usize
}

pub closed spec fn spec_base_closure_hasher_wf(h: BaseClosureHasher) -> bool {
    spec_hasher_wf(h.inner)
}

pub open spec fn spec_con_ron_jobs_valid(jobs: u8) -> bool {
    1u8 <= jobs && jobs <= 8u8
}

pub open spec fn spec_preflight_needs_slice(fmt_tag: u8) -> bool {
    fmt_tag != 0u8
}

pub open spec fn spec_stream_quota_ok(prev: u64, chunk: usize, max_bytes: u64) -> bool {
    (prev as int) + (chunk as int) <= (max_bytes as int)
}

// --- 3E. Proof Lemmas (Security & Structural Invariants) ---

pub proof fn lemma_claim_provenance_never_escalates(
    br_p: ClaimProvenance,
    sp_p: ClaimProvenance,
)
    ensures
        spec_claim_provenance_joined(br_p, sp_p) == ClaimProvenance::CheckerReplayed
            <==> (br_p == ClaimProvenance::CheckerReplayed
                && sp_p == ClaimProvenance::CheckerReplayed),
{
}

pub proof fn lemma_claim_declarative_dominates_left(sp_p: ClaimProvenance)
    ensures
        spec_claim_provenance_joined(ClaimProvenance::DeclarativeDisplayOnly, sp_p)
            == ClaimProvenance::DeclarativeDisplayOnly,
{
}

pub proof fn lemma_claim_declarative_dominates_right(br_p: ClaimProvenance)
    ensures
        spec_claim_provenance_joined(br_p, ClaimProvenance::DeclarativeDisplayOnly)
            == ClaimProvenance::DeclarativeDisplayOnly,
{
}

pub proof fn lemma_claim_join_scan_init_wf()
    ensures
        spec_claim_join_scan_wf(ClaimJoinScanState {
            checked_pairs: 0usize,
            meta_ok: false,
            thm_ok: false,
            has_fallback: false,
            has_replayed: false,
        }),
{
}

pub proof fn lemma_claim_filter_requires_kind_match(
    rk: ClaimKind,
    wk: ClaimKind,
    se: bool,
    ce: bool,
    ssae: bool,
    chk: bool,
    ae: bool,
)
    requires
        rk != wk,
    ensures
        !spec_claim_filter_match(rk, wk, se, ce, ssae, chk, ae),
{
}

pub proof fn lemma_claim_filter_artifact_checked_requires_match(
    rk: ClaimKind,
    wk: ClaimKind,
    se: bool,
    ce: bool,
    ssae: bool,
)
    ensures
        !spec_claim_filter_match(rk, wk, se, ce, ssae, true, false),
{
}

pub proof fn lemma_claim_filter_artifact_unchecked_ignores_art(
    rk: ClaimKind,
    wk: ClaimKind,
    se: bool,
    ce: bool,
    ssae: bool,
)
    ensures
        spec_claim_filter_match(rk, wk, se, ce, ssae, false, false)
            == spec_claim_filter_match(rk, wk, se, ce, ssae, false, true),
{
}

pub proof fn lemma_claim_counts_zero_wf()
    ensures
        spec_claim_kind_counts_wf(ClaimKindCounts {
            total: 0usize,
            model_theorem: 0usize,
            source_property: 0usize,
            byte_refinement: 0usize,
            image_composition: 0usize,
            observed_run: 0usize,
        }),
{
}

pub proof fn lemma_hardening_mask_bounded(h: [bool; 5])
    ensures
        spec_pack_hardening(h) <= HARDENING_MASK_ALL,
{
    let b0: u8 = if h[0] { 1u8 } else { 0u8 };
    let b1: u8 = if h[1] { 2u8 } else { 0u8 };
    let b2: u8 = if h[2] { 4u8 } else { 0u8 };
    let b3: u8 = if h[3] { 8u8 } else { 0u8 };
    let b4: u8 = if h[4] { 16u8 } else { 0u8 };
    assert(
        ((b0 == 0u8 || b0 == 1u8)
            && (b1 == 0u8 || b1 == 2u8)
            && (b2 == 0u8 || b2 == 4u8)
            && (b3 == 0u8 || b3 == 8u8)
            && (b4 == 0u8 || b4 == 16u8))
        ==> ((b0 | b1 | b2 | b3 | b4) <= 0x1fu8)
    ) by (bit_vector);
}

pub proof fn lemma_hardening_strict_all_is_0x1f()
    ensures
        spec_pack_hardening([true, true, true, true, true]) == HARDENING_MASK_ALL,
{
    assert((1u8 | 2u8 | 4u8 | 8u8 | 16u8) == 0x1fu8) by (bit_vector);
}

pub proof fn lemma_hardening_all_false_is_zero()
    ensures
        spec_pack_hardening([false, false, false, false, false]) == 0u8,
{
    assert((0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_hardening_pack_unpack_roundtrip(h: [bool; 5])
    ensures
        spec_unpack_hardening(spec_pack_hardening(h)) == h,
{
    let b0: u8 = if h[0] { 1u8 } else { 0u8 };
    let b1: u8 = if h[1] { 2u8 } else { 0u8 };
    let b2: u8 = if h[2] { 4u8 } else { 0u8 };
    let b3: u8 = if h[3] { 8u8 } else { 0u8 };
    let b4: u8 = if h[4] { 16u8 } else { 0u8 };
    assert(
        ((b0 == 0u8 || b0 == 1u8)
            && (b1 == 0u8 || b1 == 2u8)
            && (b2 == 0u8 || b2 == 4u8)
            && (b3 == 0u8 || b3 == 8u8)
            && (b4 == 0u8 || b4 == 16u8))
        ==> (((((b0 | b1 | b2 | b3 | b4) & 1u8) != 0u8) <==> (b0 == 1u8))
            && ((((b0 | b1 | b2 | b3 | b4) & 2u8) != 0u8) <==> (b1 == 2u8))
            && ((((b0 | b1 | b2 | b3 | b4) & 4u8) != 0u8) <==> (b2 == 4u8))
            && ((((b0 | b1 | b2 | b3 | b4) & 8u8) != 0u8) <==> (b3 == 8u8))
            && ((((b0 | b1 | b2 | b3 | b4) & 16u8) != 0u8) <==> (b4 == 16u8)))
    ) by (bit_vector);
    let m: u8 = b0 | b1 | b2 | b3 | b4;
    let u = spec_unpack_hardening(m);
    assert(u[0] == h[0]);
    assert(u[1] == h[1]);
    assert(u[2] == h[2]);
    assert(u[3] == h[3]);
    assert(u[4] == h[4]);
    assert(u =~= h);
}

pub proof fn lemma_bytes32_lt_irreflexive_from(a: [u8; 32], k: int)
    requires
        0 <= k <= 32,
    ensures
        !spec_bytes32_lt_from(a, a, k),
    decreases 32 - k,
{
    if k < 32 {
        lemma_bytes32_lt_irreflexive_from(a, k + 1);
    }
}

pub proof fn lemma_bytes32_lt_irreflexive(a: [u8; 32])
    ensures
        !spec_bytes32_lt(a, a),
{
    lemma_bytes32_lt_irreflexive_from(a, 0);
}

pub proof fn lemma_bytes32_lt_asymmetric_from(a: [u8; 32], b: [u8; 32], k: int)
    requires
        0 <= k <= 32,
        spec_bytes32_lt_from(a, b, k),
    ensures
        !spec_bytes32_lt_from(b, a, k),
    decreases 32 - k,
{
    if k < 32 {
        if a[k] == b[k] {
            lemma_bytes32_lt_asymmetric_from(a, b, k + 1);
        }
    }
}

pub proof fn lemma_bytes32_lt_asymmetric(a: [u8; 32], b: [u8; 32])
    requires
        spec_bytes32_lt(a, b),
    ensures
        !spec_bytes32_lt(b, a),
{
    lemma_bytes32_lt_asymmetric_from(a, b, 0);
}

pub proof fn lemma_bytes32_lt_transitive_from(a: [u8; 32], b: [u8; 32], c: [u8; 32], k: int)
    requires
        0 <= k <= 32,
        spec_bytes32_lt_from(a, b, k),
        spec_bytes32_lt_from(b, c, k),
    ensures
        spec_bytes32_lt_from(a, c, k),
    decreases 32 - k,
{
    if k < 32 {
        if a[k] == b[k] && b[k] == c[k] {
            lemma_bytes32_lt_transitive_from(a, b, c, k + 1);
        }
    }
}

pub proof fn lemma_bytes32_lt_transitive(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    requires
        spec_bytes32_lt(a, b),
        spec_bytes32_lt(b, c),
    ensures
        spec_bytes32_lt(a, c),
{
    lemma_bytes32_lt_transitive_from(a, b, c, 0);
}

pub proof fn lemma_bytes32_trichotomy_from(a: [u8; 32], b: [u8; 32], k: int)
    requires
        0 <= k <= 32,
    ensures
        spec_bytes32_lt_from(a, b, k)
            || spec_bytes32_lt_from(b, a, k)
            || (forall|i: int| k <= i < 32 ==> a[i] == b[i]),
    decreases 32 - k,
{
    if k < 32 {
        if a[k] == b[k] {
            lemma_bytes32_trichotomy_from(a, b, k + 1);
        }
    }
}

pub proof fn lemma_bytes32_trichotomy(a: [u8; 32], b: [u8; 32])
    ensures
        spec_bytes32_lt(a, b) || spec_bytes32_lt(b, a) || spec_b3_eq(a, b),
{
    lemma_bytes32_trichotomy_from(a, b, 0);
}

pub proof fn lemma_bytes32_le_transitive(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    requires
        spec_bytes32_le(a, b),
        spec_bytes32_le(b, c),
    ensures
        spec_bytes32_le(a, c),
{
    if spec_b3_eq(a, b) {
        assert(a@ =~= b@);
        assert(a =~= b);
    } else if spec_b3_eq(b, c) {
        assert(b@ =~= c@);
        assert(b =~= c);
    } else {
        lemma_bytes32_lt_transitive(a, b, c);
    }
}

pub proof fn lemma_bytes32_lt_implies_ne(a: [u8; 32], b: [u8; 32])
    requires
        spec_bytes32_lt(a, b),
    ensures
        !spec_b3_eq(a, b),
{
    if spec_b3_eq(a, b) {
        assert(a@ =~= b@);
        assert(a =~= b);
        lemma_bytes32_lt_irreflexive(a);
    }
}

pub proof fn lemma_strictly_sorted_implies_no_duplicates(s: Seq<[u8; 32]>)
    requires
        spec_slice_strictly_sorted_bytes32(s),
    ensures
        forall|i: int, j: int| 0 <= i < j < s.len() ==> !spec_b3_eq(s[i], s[j]),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies !spec_b3_eq(s[i], s[j]) by {
        lemma_bytes32_lt_implies_ne(s[i], s[j]);
    }
}

pub proof fn lemma_stage_zero_copy_requires_all_hardlinked(all_hl: bool)
    ensures
        (spec_stage_mode_tag(all_hl) == STAGE_MODE_ZERO_COPY) <==> all_hl,
{
}

pub proof fn lemma_stage_v2_never_upgrades(allow: bool)
    ensures
        !spec_stage_should_upgrade_v1(true, allow),
{
}

pub proof fn lemma_stage_v1_readonly_never_upgrades()
    ensures
        !spec_stage_should_upgrade_v1(false, false),
{
}

pub proof fn lemma_stage_compile_nonzero_rejected(code: i32)
    requires
        code != 0i32,
    ensures
        !spec_stage_compile_ok(true, Some(code)),
{
}

pub proof fn lemma_stage_compile_killed_rejected()
    ensures
        !spec_stage_compile_ok(true, None),
{
}

pub proof fn lemma_stage_compile_false_ok_rejected(code: Option<i32>)
    ensures
        !spec_stage_compile_ok(false, code),
{
}

pub proof fn lemma_prebuilt_key_dir_beats_root(manifest_exists: bool)
    ensures
        spec_prebuilt_candidate_tag(true, manifest_exists) == PREBUILT_CANDIDATE_KEY_DIR,
{
}

pub proof fn lemma_prebuilt_fallback_to_root()
    ensures
        spec_prebuilt_candidate_tag(false, true) == PREBUILT_CANDIDATE_ROOT_DIR,
{
}

pub proof fn lemma_prebuilt_absent_is_none()
    ensures
        spec_prebuilt_candidate_tag(false, false) == PREBUILT_CANDIDATE_NONE,
{
}

pub proof fn lemma_stmt_depth_tag_bijection(sv: bool)
    ensures
        (spec_stmt_depth_tag(sv) == STMT_DEPTH_SPEC_VERIFIED) <==> sv,
{
}

pub proof fn lemma_expected_def_base_count_bounds(rc: bool, bs: bool)
    ensures
        4usize <= spec_expected_def_base_count(rc, bs)
            && spec_expected_def_base_count(rc, bs) <= 6usize,
{
}

pub proof fn lemma_con_ron_jobs_zero_invalid()
    ensures
        !spec_con_ron_jobs_valid(0u8),
{
}

pub proof fn lemma_con_ron_jobs_above_8_invalid(j: u8)
    requires
        j > 8u8,
    ensures
        !spec_con_ron_jobs_valid(j),
{
}

pub proof fn lemma_stream_quota_monotonic(prev: u64, chunk: usize, max_bytes: u64)
    requires
        spec_stream_quota_ok(prev, chunk, max_bytes),
    ensures
        prev <= max_bytes,
{
}

// --- 3F. Extended Formal Security & Structural Invariant Lemmas ---

pub open spec fn spec_claim_kind_valid_u8(tag: u8) -> bool {
    tag <= 4u8
}

pub open spec fn spec_claim_prov_valid_u8(tag: u8) -> bool {
    tag <= 1u8
}

pub open spec fn spec_prlimit_max_formatted_bytes() -> int {
    6int + 20int + 6int + 20int + 9int + 20int + 9int + 20int + 16int
}

pub open spec fn spec_stage1_args_max_formatted_bytes() -> int {
    20int + 1int + 256int + 11int + 256int + 5int
}

pub open spec fn spec_module_filename_max_bytes() -> int {
    256int + 6int
}

pub open spec fn spec_behavioral_spec_name_len() -> int {
    11int + 64int
}

pub open spec fn spec_artifact_layout_chunked(lay: ArtifactByteListLayout) -> bool {
    match lay {
        ArtifactByteListLayout::FlatListUInt8 => false,
        ArtifactByteListLayout::ChunkedListOfLists => true,
    }
}

pub open spec fn spec_stage_source_is_cache_hit(src: BaseOleanStageSource) -> bool {
    match src {
        BaseOleanStageSource::CacheHit => true,
        BaseOleanStageSource::ColdBuilt => false,
    }
}

pub open spec fn spec_stage_file_read_allowed(
    is_symlink: bool,
    is_file: bool,
    len: u64,
    max_bytes: u64,
) -> bool {
    !is_symlink && is_file && len <= max_bytes
}

pub open spec fn spec_join_error_precedence(
    meta_ok: bool,
    thm_ok: bool,
    has_fallback: bool,
) -> u8 {
    if has_fallback {
        0u8
    } else if !meta_ok {
        1u8
    } else if !thm_ok {
        2u8
    } else {
        3u8
    }
}

pub open spec fn spec_dev_ino_eq(d1: u64, i1: u64, d2: u64, i2: u64) -> bool {
    d1 == d2 && i1 == i2
}

pub open spec fn spec_con_ron_jobs_in_bounds(j: u8) -> bool {
    1u8 <= j && j <= 8u8
}

pub proof fn lemma_claim_kind_u8_in_range(k: ClaimKind)
    ensures
        spec_claim_kind_valid_u8(spec_claim_kind_u8(k)),
{
}

pub proof fn lemma_claim_kind_u8_injective(a: ClaimKind, b: ClaimKind)
    requires
        spec_claim_kind_u8(a) == spec_claim_kind_u8(b),
    ensures
        a == b,
{
}

pub proof fn lemma_claim_prov_u8_in_range(p: ClaimProvenance)
    ensures
        spec_claim_prov_valid_u8(spec_claim_prov_u8(p)),
{
}

pub proof fn lemma_claim_prov_u8_injective(a: ClaimProvenance, b: ClaimProvenance)
    requires
        spec_claim_prov_u8(a) == spec_claim_prov_u8(b),
    ensures
        a == b,
{
}

pub proof fn lemma_claim_prov_replayed_symmetric(a: ClaimProvenance, b: ClaimProvenance)
    ensures
        spec_claim_provenance_joined(a, b) == spec_claim_provenance_joined(b, a),
{
}

pub proof fn lemma_claim_prov_replayed_idempotent(a: ClaimProvenance)
    ensures
        spec_claim_provenance_joined(a, a) == a,
{
}

pub proof fn lemma_claim_prov_replayed_associative(
    a: ClaimProvenance,
    b: ClaimProvenance,
    c: ClaimProvenance,
)
    ensures
        spec_claim_provenance_joined(spec_claim_provenance_joined(a, b), c)
            == spec_claim_provenance_joined(a, spec_claim_provenance_joined(b, c)),
{
}

pub proof fn lemma_claim_filter_requires_spec_eq(
    rk: ClaimKind,
    wk: ClaimKind,
    ce: bool,
    ssae: bool,
    chk: bool,
    ae: bool,
)
    ensures
        !spec_claim_filter_match(rk, wk, false, ce, ssae, chk, ae),
{
}

pub proof fn lemma_claim_filter_requires_contract_eq(
    rk: ClaimKind,
    wk: ClaimKind,
    se: bool,
    ssae: bool,
    chk: bool,
    ae: bool,
)
    ensures
        !spec_claim_filter_match(rk, wk, se, false, ssae, chk, ae),
{
}

pub proof fn lemma_claim_filter_requires_ssa_eq(
    rk: ClaimKind,
    wk: ClaimKind,
    se: bool,
    ce: bool,
    chk: bool,
    ae: bool,
)
    ensures
        !spec_claim_filter_match(rk, wk, se, ce, false, chk, ae),
{
}

pub proof fn lemma_claim_filter_all_true_accepts(k: ClaimKind, chk: bool)
    ensures
        spec_claim_filter_match(k, k, true, true, true, chk, true),
{
}

pub proof fn lemma_claim_join_scan_replayed_implies_meta_and_thm(s: ClaimJoinScanState)
    requires
        spec_claim_join_scan_wf(s),
        s.has_replayed,
    ensures
        s.meta_ok && s.thm_ok && s.has_fallback,
{
}

pub proof fn lemma_claim_join_scan_no_meta_implies_no_fallback(s: ClaimJoinScanState)
    requires
        spec_claim_join_scan_wf(s),
        !s.meta_ok,
    ensures
        !s.thm_ok && !s.has_fallback && !s.has_replayed,
{
}

pub proof fn lemma_claim_join_scan_no_thm_implies_no_fallback(s: ClaimJoinScanState)
    requires
        spec_claim_join_scan_wf(s),
        !s.thm_ok,
    ensures
        !s.has_fallback && !s.has_replayed,
{
}

pub proof fn lemma_claim_join_error_precedence_ok(m: bool, t: bool)
    ensures
        spec_join_error_precedence(m, t, true) == 0u8,
{
}

pub proof fn lemma_claim_join_error_precedence_meta_first(t: bool)
    ensures
        spec_join_error_precedence(false, t, false) == 1u8,
{
}

pub proof fn lemma_claim_join_error_precedence_thm_second()
    ensures
        spec_join_error_precedence(true, false, false) == 2u8,
{
}

pub proof fn lemma_claim_join_error_precedence_assumption_third()
    ensures
        spec_join_error_precedence(true, true, false) == 3u8,
{
}

pub proof fn lemma_claim_counts_sum_nonneg(c: ClaimKindCounts)
    ensures
        spec_claim_kind_counts_sum(c) >= 0,
{
}

pub proof fn lemma_claim_counts_each_le_total(c: ClaimKindCounts)
    requires
        spec_claim_kind_counts_wf(c),
    ensures
        c.model_theorem <= c.total
            && c.source_property <= c.total
            && c.byte_refinement <= c.total
            && c.image_composition <= c.total
            && c.observed_run <= c.total,
{
}

pub proof fn lemma_hardening_bit0_pku_isolated()
    ensures
        spec_pack_hardening([true, false, false, false, false]) == 1u8,
{
    assert((1u8 | 0u8 | 0u8 | 0u8 | 0u8) == 1u8) by (bit_vector);
}

pub proof fn lemma_hardening_bit1_ct_isolated()
    ensures
        spec_pack_hardening([false, true, false, false, false]) == 2u8,
{
    assert((0u8 | 2u8 | 0u8 | 0u8 | 0u8) == 2u8) by (bit_vector);
}

pub proof fn lemma_hardening_bit2_no_indirect_isolated()
    ensures
        spec_pack_hardening([false, false, true, false, false]) == 4u8,
{
    assert((0u8 | 0u8 | 4u8 | 0u8 | 0u8) == 4u8) by (bit_vector);
}

pub proof fn lemma_hardening_bit3_slh_isolated()
    ensures
        spec_pack_hardening([false, false, false, true, false]) == 8u8,
{
    assert((0u8 | 0u8 | 0u8 | 8u8 | 0u8) == 8u8) by (bit_vector);
}

pub proof fn lemma_hardening_bit4_wx_isolated()
    ensures
        spec_pack_hardening([false, false, false, false, true]) == 16u8,
{
    assert((0u8 | 0u8 | 0u8 | 0u8 | 16u8) == 16u8) by (bit_vector);
}

pub proof fn lemma_hardening_unpack_pack_roundtrip(mask: u8)
    requires
        mask <= HARDENING_MASK_ALL,
    ensures
        spec_pack_hardening(spec_unpack_hardening(mask)) == mask,
{
    let b0: u8 = if (mask & 1u8) != 0u8 { 1u8 } else { 0u8 };
    let b1: u8 = if (mask & 2u8) != 0u8 { 2u8 } else { 0u8 };
    let b2: u8 = if (mask & 4u8) != 0u8 { 4u8 } else { 0u8 };
    let b3: u8 = if (mask & 8u8) != 0u8 { 8u8 } else { 0u8 };
    let b4: u8 = if (mask & 16u8) != 0u8 { 16u8 } else { 0u8 };
    assert(
        (mask <= 0x1fu8
            && b0 == (if (mask & 1u8) != 0u8 { 1u8 } else { 0u8 })
            && b1 == (if (mask & 2u8) != 0u8 { 2u8 } else { 0u8 })
            && b2 == (if (mask & 4u8) != 0u8 { 4u8 } else { 0u8 })
            && b3 == (if (mask & 8u8) != 0u8 { 8u8 } else { 0u8 })
            && b4 == (if (mask & 16u8) != 0u8 { 16u8 } else { 0u8 }))
        ==> ((b0 | b1 | b2 | b3 | b4) == mask)
    ) by (bit_vector);
}

pub proof fn lemma_hardening_strict_all_unpacks_all_true()
    ensures
        spec_unpack_hardening(HARDENING_MASK_ALL) == [true, true, true, true, true],
{
    lemma_hardening_strict_all_is_0x1f();
    lemma_hardening_pack_unpack_roundtrip([true, true, true, true, true]);
}

pub proof fn lemma_hardening_zero_unpacks_all_false()
    ensures
        spec_unpack_hardening(0u8) == [false, false, false, false, false],
{
    lemma_hardening_all_false_is_zero();
    lemma_hardening_pack_unpack_roundtrip([false, false, false, false, false]);
}

pub proof fn lemma_b3_eq_reflexive(a: [u8; 32])
    ensures
        spec_b3_eq(a, a),
{
}

pub proof fn lemma_b3_eq_symmetric(a: [u8; 32], b: [u8; 32])
    requires
        spec_b3_eq(a, b),
    ensures
        spec_b3_eq(b, a),
{
}

pub proof fn lemma_b3_eq_transitive(a: [u8; 32], b: [u8; 32], c: [u8; 32])
    requires
        spec_b3_eq(a, b),
        spec_b3_eq(b, c),
    ensures
        spec_b3_eq(a, c),
{
}

pub proof fn lemma_bytes32_le_reflexive(a: [u8; 32])
    ensures
        spec_bytes32_le(a, a),
{
}

pub proof fn lemma_bytes32_le_antisymmetric(a: [u8; 32], b: [u8; 32])
    requires
        spec_bytes32_le(a, b),
        spec_bytes32_le(b, a),
    ensures
        spec_b3_eq(a, b),
{
    if spec_bytes32_lt(a, b) && spec_bytes32_lt(b, a) {
        lemma_bytes32_lt_asymmetric(a, b);
    }
}

pub proof fn lemma_bytes32_le_total(a: [u8; 32], b: [u8; 32])
    ensures
        spec_bytes32_le(a, b) || spec_bytes32_le(b, a),
{
    lemma_bytes32_trichotomy(a, b);
}

pub proof fn lemma_strictly_sorted_implies_sorted(s: Seq<[u8; 32]>)
    requires
        spec_slice_strictly_sorted_bytes32(s),
    ensures
        spec_slice_sorted_bytes32(s),
{
}

pub proof fn lemma_empty_seq_strictly_sorted()
    ensures
        spec_slice_strictly_sorted_bytes32(Seq::<[u8; 32]>::empty()),
{
}

pub proof fn lemma_singleton_seq_strictly_sorted(x: [u8; 32])
    ensures
        spec_slice_strictly_sorted_bytes32(Seq::<[u8; 32]>::empty().push(x)),
{
}

pub proof fn lemma_bytes32_in_empty_false(x: [u8; 32])
    ensures
        !spec_bytes32_in_seq(x, Seq::<[u8; 32]>::empty()),
{
}

pub proof fn lemma_bytes32_in_singleton_iff(x: [u8; 32], y: [u8; 32])
    ensures
        spec_bytes32_in_seq(x, Seq::<[u8; 32]>::empty().push(y)) <==> spec_b3_eq(y, x),
{
    let s = Seq::<[u8; 32]>::empty().push(y);
    if spec_b3_eq(y, x) {
        assert(s[0] == y);
        assert(0 <= 0 < s.len() && spec_b3_eq(s[0], x));
    }
}

pub proof fn lemma_stage_mode_private_copy_when_not_all_hl()
    ensures
        spec_stage_mode_tag(false) == STAGE_MODE_PRIVATE_COPY,
{
}

pub proof fn lemma_stage_mode_distinct()
    ensures
        STAGE_MODE_ZERO_COPY != STAGE_MODE_PRIVATE_COPY,
{
}

pub proof fn lemma_stage_v1_writable_upgrades()
    ensures
        spec_stage_should_upgrade_v1(false, true),
{
}

pub proof fn lemma_stage_file_read_symlink_denied(is_file: bool, len: u64, max_b: u64)
    ensures
        !spec_stage_file_read_allowed(true, is_file, len, max_b),
{
}

pub proof fn lemma_stage_file_read_nonfile_denied(is_sym: bool, len: u64, max_b: u64)
    ensures
        !spec_stage_file_read_allowed(is_sym, false, len, max_b),
{
}

pub proof fn lemma_stage_file_read_oversize_denied(is_sym: bool, is_file: bool, len: u64, max_b: u64)
    requires
        len > max_b,
    ensures
        !spec_stage_file_read_allowed(is_sym, is_file, len, max_b),
{
}

pub proof fn lemma_stage_file_read_exact_cap_allowed(max_b: u64)
    ensures
        spec_stage_file_read_allowed(false, true, max_b, max_b),
{
}

pub proof fn lemma_stage_compile_zero_ok_accepted()
    ensures
        spec_stage_compile_ok(true, Some(0i32)),
{
}

pub proof fn lemma_prebuilt_tags_distinct()
    ensures
        PREBUILT_CANDIDATE_KEY_DIR != PREBUILT_CANDIDATE_ROOT_DIR
            && PREBUILT_CANDIDATE_ROOT_DIR != PREBUILT_CANDIDATE_NONE
            && PREBUILT_CANDIDATE_KEY_DIR != PREBUILT_CANDIDATE_NONE,
{
}

pub proof fn lemma_stage_source_cache_hit_distinct()
    ensures
        spec_stage_source_is_cache_hit(BaseOleanStageSource::CacheHit)
            && !spec_stage_source_is_cache_hit(BaseOleanStageSource::ColdBuilt),
{
}

pub proof fn lemma_artifact_layout_chunked_distinct()
    ensures
        !spec_artifact_layout_chunked(ArtifactByteListLayout::FlatListUInt8)
            && spec_artifact_layout_chunked(ArtifactByteListLayout::ChunkedListOfLists),
{
}

pub proof fn lemma_stmt_depth_tags_distinct()
    ensures
        STMT_DEPTH_COMPILATION_VERIFIED != STMT_DEPTH_SPEC_VERIFIED,
{
}

pub proof fn lemma_expected_def_base_count_plain()
    ensures
        spec_expected_def_base_count(false, false) == 4usize,
{
}

pub proof fn lemma_expected_def_base_count_linked()
    ensures
        spec_expected_def_base_count(true, false) == 5usize,
{
}

pub proof fn lemma_expected_def_base_count_spec()
    ensures
        spec_expected_def_base_count(false, true) == 5usize,
{
}

pub proof fn lemma_expected_def_base_count_linked_spec()
    ensures
        spec_expected_def_base_count(true, true) == 6usize,
{
}

pub proof fn lemma_prlimit_buffer_fits_worst_case()
    ensures
        spec_prlimit_max_formatted_bytes() <= (OPTB_SANDBOX_PRLIMIT_BUF_LEN as int),
{
}

pub proof fn lemma_stage1_args_buffer_fits_worst_case()
    ensures
        spec_stage1_args_max_formatted_bytes() <= (OPTB_SANDBOX_STAGE1_ARGS_BUF_LEN as int),
{
}

pub proof fn lemma_module_filename_buffer_fits_worst_case()
    ensures
        spec_module_filename_max_bytes() <= (OPTB_SANDBOX_FILENAME_BUF_LEN as int),
{
}

pub proof fn lemma_behavioral_spec_name_len_exact()
    ensures
        spec_behavioral_spec_name_len() == (BEHAVIORAL_SPEC_DEF_NAME_LEN as int),
{
}

pub proof fn lemma_con_ron_jobs_min_max_valid()
    ensures
        spec_con_ron_jobs_in_bounds(1u8) && spec_con_ron_jobs_in_bounds(8u8),
{
}

pub proof fn lemma_con_ron_jobs_all_valid_in_array_bounds(j: u8)
    requires
        spec_con_ron_jobs_in_bounds(j),
    ensures
        ((j - 1u8) as usize) < 8usize,
{
}

pub proof fn lemma_preflight_tag0_no_slice()
    ensures
        !spec_preflight_needs_slice(0u8),
{
}

pub proof fn lemma_preflight_tag1_needs_slice()
    ensures
        spec_preflight_needs_slice(1u8),
{
}

pub proof fn lemma_preflight_tag2_needs_slice()
    ensures
        spec_preflight_needs_slice(2u8),
{
}

pub proof fn lemma_stream_quota_zero_chunk_preserves(prev: u64, max_b: u64)
    requires
        prev <= max_b,
    ensures
        spec_stream_quota_ok(prev, 0usize, max_b),
{
}

pub proof fn lemma_stream_quota_exact_cap_ok(max_b: u64)
    ensures
        spec_stream_quota_ok(max_b, 0usize, max_b),
{
}

pub proof fn lemma_stream_quota_exceed_rejected(prev: u64, chunk: usize, max_b: u64)
    requires
        (prev as int) + (chunk as int) > (max_b as int),
    ensures
        !spec_stream_quota_ok(prev, chunk, max_b),
{
}

pub proof fn lemma_dev_ino_reflexive(d: u64, i: u64)
    ensures
        spec_dev_ino_eq(d, i, d, i),
{
}

pub proof fn lemma_dev_ino_dev_mismatch_fails(d1: u64, d2: u64, i: u64)
    requires
        d1 != d2,
    ensures
        !spec_dev_ino_eq(d1, i, d2, i),
{
}

pub proof fn lemma_dev_ino_ino_mismatch_fails(d: u64, i1: u64, i2: u64)
    requires
        i1 != i2,
    ensures
        !spec_dev_ino_eq(d, i1, d, i2),
{
}

pub proof fn lemma_sandbox_ro_modes_nonwritable()
    ensures
        (OPTB_SANDBOX_FILE_MODE_RO & 0o222u32) == 0u32
            && (OPTB_SANDBOX_DIR_MODE_RO & 0o222u32) == 0u32,
{
    assert((0o400u32 & 0o222u32) == 0u32 && (0o500u32 & 0o222u32) == 0u32) by (bit_vector);
}

pub proof fn lemma_sandbox_ro_modes_zero_group_other()
    ensures
        (OPTB_SANDBOX_FILE_MODE_RO & 0o077u32) == 0u32
            && (OPTB_SANDBOX_DIR_MODE_RO & 0o077u32) == 0u32,
{
    assert((0o400u32 & 0o077u32) == 0u32 && (0o500u32 & 0o077u32) == 0u32) by (bit_vector);
}

pub proof fn lemma_stage_rw_modes_zero_group_other()
    ensures
        (STAGE_RW_FILE_MODE & 0o077u32) == 0u32
            && (STAGE_RW_DIR_MODE & 0o077u32) == 0u32,
{
    assert((0o600u32 & 0o077u32) == 0u32 && (0o700u32 & 0o077u32) == 0u32) by (bit_vector);
}

pub proof fn lemma_manifest_max_imports_positive()
    ensures
        MAX_MANIFEST_SW_IMPORTS == 256usize,
{
}

pub proof fn lemma_claim_domain_len_exact()
    ensures
        CLAIM_RECORD_DOMAIN_BYTES.len() == 21usize,
{
}

pub proof fn lemma_manifest_schema_and_domain_lens_exact()
    ensures
        SPEC_PROFILE_MANIFEST_SCHEMA_BYTES.len() == 34usize
            && SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN_BYTES.len() == 37usize
            && SPEC_MANIFEST_LMS_SIG_KIND_BYTES.len() == 22usize,
{
}

} // verus!

// ============================================================================
// 4A. Claim Registry Verified Core (Domain BLAKE3 Hasher, DAG, Counts & Join)
// ============================================================================

/// Domain-framed streaming BLAKE3 hasher for `ClaimRecord` (`"noble-claim-record/v2\0"`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct ClaimIdHasher {
    inner: Blake3CoreHasher,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn claim_id_hasher_new() -> ClaimIdHasher {
    let mut h = Blake3CoreHasher::new();
    h.update(&CLAIM_RECORD_DOMAIN_BYTES);
    h.update_byte(0u8);
    ClaimIdHasher { inner: h }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimIdHasher {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new() -> Self {
        claim_id_hasher_new()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_header(
        &mut self,
        kind: ClaimKind,
        proposition: &[u8],
        artifact_blake3: &[u8; 32],
        entry_symbol: &[u8],
        ids4: [&[u8; 32]; 4],
        observation_model: &[u8],
    ) {
        self.inner.update_len_prefixed(claim_kind_tag_bytes(kind));
        self.inner.update_len_prefixed(proposition);
        self.inner.update(artifact_blake3);
        self.inner.update_len_prefixed(entry_symbol);
        self.inner.update(ids4[0]);
        self.inner.update(ids4[1]);
        self.inner.update(ids4[2]);
        self.inner.update(ids4[3]);
        self.inner.update_len_prefixed(observation_model);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_opt_str(&mut self, opt: Option<&[u8]>) {
        match opt {
            Some(s) => {
                self.inner.update_byte(1u8);
                self.inner.update_len_prefixed(s);
            }
            None => {
                self.inner.update_byte(0u8);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_count(&mut self, count: usize) {
        self.inner.update_u64_le(count as u64);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_lstr(&mut self, s: &[u8]) {
        self.inner.update_len_prefixed(s);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_dep(&mut self, dep: &[u8; 32]) {
        self.inner.update(dep);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize(&self) -> [u8; 32] {
        self.inner.finalize()
    }
}

/// Exact ASCII tag bytes for [`ClaimKind`] (matches `ClaimKind::tag().as_bytes()`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn claim_kind_tag_bytes(kind: ClaimKind) -> &'static [u8] {
    match kind {
        ClaimKind::ModelTheorem => &CLAIM_TAG_MODEL_THEOREM_BYTES,
        ClaimKind::SourceProperty => &CLAIM_TAG_SOURCE_PROPERTY_BYTES,
        ClaimKind::ByteRefinement => &CLAIM_TAG_BYTE_REFINEMENT_BYTES,
        ClaimKind::ImageComposition => &CLAIM_TAG_IMAGE_COMPOSITION_BYTES,
        ClaimKind::ObservedRun => &CLAIM_TAG_OBSERVED_RUN_BYTES,
    }
}

/// Parse a [`ClaimKind`] from its exact ASCII tag bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_claim_kind_tag(tag: &[u8]) -> Option<ClaimKind> {
    if bytes_eq_slice(tag, &CLAIM_TAG_MODEL_THEOREM_BYTES) {
        Some(ClaimKind::ModelTheorem)
    } else if bytes_eq_slice(tag, &CLAIM_TAG_SOURCE_PROPERTY_BYTES) {
        Some(ClaimKind::SourceProperty)
    } else if bytes_eq_slice(tag, &CLAIM_TAG_BYTE_REFINEMENT_BYTES) {
        Some(ClaimKind::ByteRefinement)
    } else if bytes_eq_slice(tag, &CLAIM_TAG_IMAGE_COMPOSITION_BYTES) {
        Some(ClaimKind::ImageComposition)
    } else if bytes_eq_slice(tag, &CLAIM_TAG_OBSERVED_RUN_BYTES) {
        Some(ClaimKind::ObservedRun)
    } else {
        None
    }
}

/// Increment per-kind counts while preserving exact `total == sum(kinds)` conservation.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        spec_claim_kind_counts_wf(*old(counts)),
        old(counts).total < usize::MAX,
    ensures
        spec_claim_kind_counts_wf(*final(counts)),
        final(counts).total == old(counts).total + 1usize,
))]
pub fn accumulate_claim_kind_count(counts: &mut ClaimKindCounts, kind: ClaimKind) {
    counts.total = counts.total + 1usize;
    match kind {
        ClaimKind::ModelTheorem => {
            counts.model_theorem = counts.model_theorem + 1usize;
        }
        ClaimKind::SourceProperty => {
            counts.source_property = counts.source_property + 1usize;
        }
        ClaimKind::ByteRefinement => {
            counts.byte_refinement = counts.byte_refinement + 1usize;
        }
        ClaimKind::ImageComposition => {
            counts.image_composition = counts.image_composition + 1usize;
        }
        ClaimKind::ObservedRun => {
            counts.observed_run = counts.observed_run + 1usize;
        }
    }
}

/// Saturating variant for unbounded registry scans.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn accumulate_claim_kind_count_saturating(counts: &mut ClaimKindCounts, kind: ClaimKind) {
    counts.total = counts.total.saturating_add(1usize);
    match kind {
        ClaimKind::ModelTheorem => {
            counts.model_theorem = counts.model_theorem.saturating_add(1usize);
        }
        ClaimKind::SourceProperty => {
            counts.source_property = counts.source_property.saturating_add(1usize);
        }
        ClaimKind::ByteRefinement => {
            counts.byte_refinement = counts.byte_refinement.saturating_add(1usize);
        }
        ClaimKind::ImageComposition => {
            counts.image_composition = counts.image_composition.saturating_add(1usize);
        }
        ClaimKind::ObservedRun => {
            counts.observed_run = counts.observed_run.saturating_add(1usize);
        }
    }
}

/// Check that a candidate `ClaimRecord` matches the release-kernel filter predicate.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_claim_filter_match(
        rec_kind,
        want_kind,
        spec_b3_eq(*rec_spec, *want_spec),
        spec_b3_eq(*rec_contract, *want_contract),
        spec_b3_eq(*rec_ssa, *want_ssa),
        check_artifact,
        spec_b3_eq(*rec_art, *want_art),
    )
))]
pub fn filter_claim_record_match(
    rec_kind: ClaimKind,
    want_kind: ClaimKind,
    rec_spec: &[u8; 32],
    want_spec: &[u8; 32],
    rec_contract: &[u8; 32],
    want_contract: &[u8; 32],
    rec_ssa: &[u8; 32],
    want_ssa: &[u8; 32],
    check_artifact: bool,
    rec_art: &[u8; 32],
    want_art: &[u8; 32],
) -> bool {
    if rec_kind.as_u8() != want_kind.as_u8() {
        return false;
    }
    if !blake3_digest_eq(rec_spec, want_spec) {
        return false;
    }
    if !blake3_digest_eq(rec_contract, want_contract) {
        return false;
    }
    if !blake3_digest_eq(rec_ssa, want_ssa) {
        return false;
    }
    if check_artifact && !blake3_digest_eq(rec_art, want_art) {
        return false;
    }
    true
}

/// Verify a single declared dependency edge during `ClaimRegistry::register`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!spec_b3_eq(*dep_id, *claim_id) && dep_present),
))]
pub fn verify_claim_dep_edge(claim_id: &[u8; 32], dep_id: &[u8; 32], dep_present: bool) -> UnitRes {
    if blake3_digest_eq(dep_id, claim_id) {
        return Err(ClaimSpecCoreError::ClaimCycleDetected);
    }
    if !dep_present {
        return Err(ClaimSpecCoreError::ClaimMissingDependency);
    }
    Ok(())
}

/// Verify a DFS traversal visit during `ClaimRegistry::register` cycle detection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> !spec_b3_eq(*current_id, *claim_id),
))]
pub fn verify_claim_dfs_visit(claim_id: &[u8; 32], current_id: &[u8; 32]) -> UnitRes {
    if blake3_digest_eq(current_id, claim_id) {
        return Err(ClaimSpecCoreError::ClaimCycleDetected);
    }
    Ok(())
}

/// Verify claim registration ID equality & DAG acyclicity, minting a private-field
/// [`VerifiedClaimRegistryWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            spec_b3_eq(*claimed_id, *computed_id)
                && all_deps_verified
                && dag_acyclic_verified
        ),
        match res {
            Ok(w) =>
                spec_b3_eq(spec_crw_claim_id(w), *claimed_id)
                    && spec_crw_kind_tag(w) == spec_claim_kind_u8(kind)
                    && spec_crw_prov_tag(w) == 0u8
                    && !spec_crw_is_joined(w)
                    && spec_crw_dag_acyclic(w),
            Err(_) => true,
        }
))]
pub fn verify_claim_registration_witness(
    claimed_id: &[u8; 32],
    computed_id: &[u8; 32],
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    canonical_ssa_blake3: &[u8; 32],
    artifact_blake3: &[u8; 32],
    kind: ClaimKind,
    dep_count: usize,
    all_deps_verified: bool,
    dag_acyclic_verified: bool,
) -> ClaimWitRes {
    if !blake3_digest_eq(claimed_id, computed_id) {
        return Err(ClaimSpecCoreError::ClaimIdMismatch);
    }
    if !all_deps_verified {
        return Err(ClaimSpecCoreError::ClaimMissingDependency);
    }
    if !dag_acyclic_verified {
        return Err(ClaimSpecCoreError::ClaimCycleDetected);
    }
    Ok(VerifiedClaimRegistryWitness {
        claim_id: *claimed_id,
        spec_id: *spec_id,
        contract_id: *contract_id,
        canonical_ssa_blake3: *canonical_ssa_blake3,
        artifact_blake3: *artifact_blake3,
        kind_tag: kind.as_u8(),
        provenance_tag: ClaimProvenance::DeclarativeDisplayOnly.as_u8(),
        dep_count,
        is_joined_kernel: false,
        dag_acyclic_verified: true,
    })
}

/// Verify non-empty candidate lists before scanning release-kernel join pairs.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> (br_count > 0usize && sp_count > 0usize),
))]
pub fn verify_claim_join_candidates_nonempty(br_count: usize, sp_count: usize) -> UnitRes {
    if br_count == 0usize {
        return Err(ClaimSpecCoreError::ClaimMissingByteRefinement);
    }
    if sp_count == 0usize {
        return Err(ClaimSpecCoreError::ClaimMissingSourceProperty);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures spec_claim_join_scan_wf(res)))]
pub const fn claim_join_scan_new() -> ClaimJoinScanState {
    ClaimJoinScanState {
        checked_pairs: 0usize,
        meta_ok: false,
        thm_ok: false,
        has_fallback: false,
        has_replayed: false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimJoinScanState {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        claim_join_scan_new()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(_res =>
        requires spec_claim_join_scan_wf(*old(self)),
        ensures spec_claim_join_scan_wf(*final(self)),
    ))]
    pub fn step(
        &mut self,
        input: &ClaimJoinPairInput,
        has_composition_theorem: bool,
    ) -> ClaimJoinPairStep {
        self.checked_pairs = self.checked_pairs.saturating_add(1usize);
        let res = validate_claim_registry_join_pair(input);
        match res {
            Ok(cp) => {
                if has_composition_theorem {
                    self.meta_ok = true;
                    self.thm_ok = true;
                    self.has_fallback = true;
                    match cp {
                        CoreClaimProvenance::CheckerReplayed => {
                            self.has_replayed = true;
                            ClaimJoinPairStep::JoinedCheckerReplayed
                        }
                        CoreClaimProvenance::DeclarativeDisplayOnly => {
                            ClaimJoinPairStep::JoinedDeclarativeFallback
                        }
                    }
                } else {
                    self.meta_ok = true;
                    ClaimJoinPairStep::MetadataOnly
                }
            }
            Err(ClaimJoinPairError::MissingCompositionTheorem) => {
                self.meta_ok = true;
                ClaimJoinPairStep::MetadataOnly
            }
            Err(ClaimJoinPairError::ClaimAssumptionMismatch) => {
                self.meta_ok = true;
                self.thm_ok = true;
                ClaimJoinPairStep::AssumptionMismatch
            }
            Err(ClaimJoinPairError::MissingByteRefinement)
            | Err(ClaimJoinPairError::MissingSourceProperty)
            | Err(ClaimJoinPairError::ClaimMetadataMismatch) => ClaimJoinPairStep::MetadataMismatch,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        requires spec_claim_join_scan_wf(*self),
        ensures
            res.is_ok() <==> self.has_fallback,
            match res {
                Ok(w) =>
                    spec_crw_is_joined(w)
                        && (spec_crw_prov_tag(w) == 1u8
                            <==> self.has_replayed),
                Err(ClaimSpecCoreError::ClaimMetadataMismatch) => !self.meta_ok,
                Err(ClaimSpecCoreError::ClaimMissingCompositionTheorem) =>
                    self.meta_ok && !self.thm_ok,
                Err(ClaimSpecCoreError::ClaimAssumptionMismatch) =>
                    self.meta_ok && self.thm_ok && !self.has_fallback,
                Err(_) => false,
            }
    ))]
    pub fn finalize(
        &self,
        joined_br_claim_id: &[u8; 32],
        spec_id: &[u8; 32],
        contract_id: &[u8; 32],
        canonical_ssa_blake3: &[u8; 32],
        artifact_blake3: &[u8; 32],
    ) -> ClaimWitRes {
        if !self.has_fallback {
            if !self.meta_ok {
                return Err(ClaimSpecCoreError::ClaimMetadataMismatch);
            }
            if !self.thm_ok {
                return Err(ClaimSpecCoreError::ClaimMissingCompositionTheorem);
            }
            return Err(ClaimSpecCoreError::ClaimAssumptionMismatch);
        }
        let prov = if self.has_replayed {
            ClaimProvenance::CheckerReplayed
        } else {
            ClaimProvenance::DeclarativeDisplayOnly
        };
        Ok(VerifiedClaimRegistryWitness {
            claim_id: *joined_br_claim_id,
            spec_id: *spec_id,
            contract_id: *contract_id,
            canonical_ssa_blake3: *canonical_ssa_blake3,
            artifact_blake3: *artifact_blake3,
            kind_tag: ClaimKind::ByteRefinement.as_u8(),
            provenance_tag: prov.as_u8(),
            dep_count: self.checked_pairs,
            is_joined_kernel: true,
            dag_acyclic_verified: true,
        })
    }
}

// ============================================================================
// 4B. Spec Profile Manifest Verified Core (Hex, Sort/Dedup, Digest & Custody)
// ============================================================================

/// Pack the 5 boolean hardening flags into a 5-bit mask (`0..=0x1f`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_pack_hardening(h),
        res <= HARDENING_MASK_ALL,
))]
pub const fn pack_hardening_mask(h: [bool; 5]) -> u8 {
    let b0: u8 = if h[0] { 1u8 } else { 0u8 };
    let b1: u8 = if h[1] { 2u8 } else { 0u8 };
    let b2: u8 = if h[2] { 4u8 } else { 0u8 };
    let b3: u8 = if h[3] { 8u8 } else { 0u8 };
    let b4: u8 = if h[4] { 16u8 } else { 0u8 };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hardening_mask_bounded(h);
    }
    b0 | b1 | b2 | b3 | b4
}

/// Unpack a 5-bit hardening mask back to 5 booleans.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_unpack_hardening(mask)))]
pub const fn unpack_hardening_mask(mask: u8) -> [bool; 5] {
    [
        (mask & 1u8) != 0u8,
        (mask & 2u8) != 0u8,
        (mask & 4u8) != 0u8,
        (mask & 8u8) != 0u8,
        (mask & 16u8) != 0u8,
    ]
}

/// Convert 5 boolean hardening flags into 5 canonical digest bytes (`0u8`/`1u8`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn hardening_flags_to_bytes(h: [bool; 5]) -> [u8; 5] {
    [
        if h[0] { 1u8 } else { 0u8 },
        if h[1] { 1u8 } else { 0u8 },
        if h[2] { 1u8 } else { 0u8 },
        if h[3] { 1u8 } else { 0u8 },
        if h[4] { 1u8 } else { 0u8 },
    ]
}

/// Lexicographic strict `<` comparison on two 32-byte digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_bytes32_lt(*a, *b)))]
pub fn bytes32_lt(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i ==> a[k] == b[k],
            spec_bytes32_lt(*a, *b) == spec_bytes32_lt_from(*a, *b, i as int),
        decreases 32 - i,
    ))]
    while i < 32usize {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i = i + 1usize;
    }
    false
}

/// Lexicographic `<=` comparison on two 32-byte digests.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_bytes32_le(*a, *b)))]
pub fn bytes32_le(a: &[u8; 32], b: &[u8; 32]) -> bool {
    bytes32_lt(a, b) || blake3_digest_eq(a, b)
}

/// In-place Verus-verified insertion sort of `[u8; 32]` slice + strict duplicate rejection.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires len <= old(buf).len(),
    ensures
        match res {
            Ok(()) => spec_slice_strictly_sorted_bytes32(final(buf)@.subrange(0, len as int)),
            Err(ClaimSpecCoreError::ManifestSwImportDuplicate) => true,
            Err(_) => false,
        }
))]
pub fn sort_and_dedup_sw_imports(buf: &mut [[u8; 32]], len: usize) -> UnitRes {
    if len <= 1usize {
        return Ok(());
    }
    let mut i: usize = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= len,
            len <= buf.len(),
            forall|p: int, q: int| 0 <= p < q < i ==> spec_bytes32_lt(buf[p], buf[q]),
        decreases len - i,
    ))]
    while i < len {
        let key = buf[i];
        let mut j: usize = i;
        let mut placed: bool = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= j <= i < len,
                len <= buf.len(),
                forall|p: int, q: int|
                    0 <= p < q <= i && p != j && q != j ==> spec_bytes32_lt(buf[p], buf[q]),
                forall|q: int| j < q <= i ==> spec_bytes32_lt(key, buf[q]),
                placed ==> (j > 0 && spec_bytes32_lt(buf[j - 1], key)),
            decreases (if placed { 0int } else { (j as int) + 1int }),
        ))]
        while j > 0usize && !placed {
            let prev = buf[j - 1usize];
            if blake3_digest_eq(&prev, &key) {
                return Err(ClaimSpecCoreError::ManifestSwImportDuplicate);
            }
            if bytes32_lt(&key, &prev) {
                buf[j] = prev;
                j = j - 1usize;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_bytes32_trichotomy(key, prev);
                    assert(spec_bytes32_lt(prev, key));
                }
                placed = true;
            }
        }
        buf[j] = key;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p: int, q: int| 0 <= p < q <= i implies spec_bytes32_lt(buf[p], buf[q])
            by {
                if p < j && q == j {
                    assert(j > 0);
                    assert(placed);
                    if p < j - 1 {
                        lemma_bytes32_lt_transitive(buf[p], buf[j - 1], key);
                    }
                } else if p == j && q > j {
                    assert(spec_bytes32_lt(key, buf[q]));
                } else if p < j && q > j {
                    assert(j > 0);
                    assert(placed);
                    if p < j - 1 {
                        lemma_bytes32_lt_transitive(buf[p], buf[j - 1], key);
                    }
                    lemma_bytes32_lt_transitive(buf[p], key, buf[q]);
                }
            }
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Linear membership search returning the catalog index of a 32-byte digest.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_some() <==> spec_bytes32_in_seq(*needle, catalog@),
        match res {
            Some(idx) => idx < catalog.len() && spec_b3_eq(catalog[idx as int], *needle),
            None => true,
        }
))]
pub fn find_bytes32_idx_in_catalog(needle: &[u8; 32], catalog: &[[u8; 32]]) -> OptUsize {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= catalog.len(),
            forall|k: int| 0 <= k < i ==> !spec_b3_eq(catalog[k], *needle),
        decreases catalog.len() - i,
    ))]
    while i < catalog.len() {
        if blake3_digest_eq(&catalog[i], needle) {
            return Some(i);
        }
        i = i + 1usize;
    }
    None
}

/// Linear membership search for a 32-byte digest inside a catalog slice.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_bytes32_in_seq(*needle, catalog@),
))]
pub fn find_bytes32_in_catalog(needle: &[u8; 32], catalog: &[[u8; 32]]) -> bool {
    find_bytes32_idx_in_catalog(needle, catalog).is_some()
}

/// Compute canonical domain-framed spec profile manifest BLAKE3 digest over the first `len`
/// entries of a pre-sorted `allowed_sw_imports` slice.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires len <= sorted_imports.len(),
))]
pub fn compute_spec_profile_manifest_blake3_sorted_len(
    ids5: &[[u8; 32]; 5],
    sorted_imports: &[[u8; 32]],
    len: usize,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening: [bool; 5],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN_BYTES);
    h.update_byte(0u8);
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= k <= 5,
        decreases 5 - k,
    ))]
    while k < 5usize {
        h.update(&ids5[k]);
        h.update_byte(0u8);
        k = k + 1usize;
    }
    h.update_u64_le(len as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= len,
            len <= sorted_imports.len(),
        decreases len - i,
    ))]
    while i < len {
        h.update(&sorted_imports[i]);
        i = i + 1usize;
    }
    h.update_byte(0u8);
    h.update_u64_le(max_stack_bytes);
    h.update_u64_le(max_unverified_rx_bytes);
    h.update_byte(0u8);
    let hb = hardening_flags_to_bytes(hardening);
    h.update(&hb);
    h.finalize()
}

/// Compute canonical domain-framed spec profile manifest BLAKE3 digest over a pre-sorted
/// `allowed_sw_imports` slice (bit-exact with `compute_spec_profile_manifest_blake3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_spec_profile_manifest_blake3_sorted(
    ids5: &[[u8; 32]; 5],
    sorted_imports: &[[u8; 32]],
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening: [bool; 5],
) -> [u8; 32] {
    compute_spec_profile_manifest_blake3_sorted_len(
        ids5,
        sorted_imports,
        sorted_imports.len(),
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening,
    )
}

/// Decode all 6 fixed 32-byte lower-hex fields of an untrusted spec profile manifest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_six_manifest_hex32(fields: [&[u8]; 6]) -> SpecHex6Res {
    let mut out = [[0u8; 32]; 6];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= 6,
        decreases 6 - i,
    ))]
    while i < 6usize {
        match decode_hex32_nostd(fields[i]) {
            Ok(b) => {
                out[i] = b;
            }
            Err(_) => {
                return Err(ClaimSpecCoreError::ManifestInvalidHex);
            }
        }
        i = i + 1usize;
    }
    Ok(out)
}

/// Verify an untrusted spec profile manifest and also record each sorted import's exact
/// resolved index inside `catalog` into `cat_idxs_out[..w.import_count()]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_smw_import_count(w) == import_hexes.len()
                    && spec_smw_import_count(w) <= MAX_MANIFEST_SW_IMPORTS
                    && spec_smw_max_stack(w) == max_stack_bytes
                    && spec_smw_max_rx(w) == max_unverified_rx_bytes
                    && spec_smw_hardening_mask(w) == spec_pack_hardening(hardening)
                    && spec_slice_strictly_sorted_bytes32(
                        final(sorted_out)@.subrange(0, import_hexes.len() as int)
                    )
                    && (forall|k: int|
                        0 <= k < import_hexes.len() ==> final(cat_idxs_out)[k] < catalog.len()),
            Err(_) => true,
        }
))]
pub fn verify_spec_manifest_resolved_core(
    schema: &[u8],
    sig_kind: &[u8],
    hex_fields: [&[u8]; 6],
    import_hexes: &[&[u8]],
    catalog: &[[u8; 32]],
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening: [bool; 5],
    sorted_out: &mut [[u8; 32]; 256],
    cat_idxs_out: &mut [usize; 256],
) -> SpecWitRes {
    if !bytes_eq_slice(schema, &SPEC_PROFILE_MANIFEST_SCHEMA_BYTES) {
        return Err(ClaimSpecCoreError::ManifestSchemaMismatch);
    }
    if !bytes_eq_slice(sig_kind, &SPEC_MANIFEST_LMS_SIG_KIND_BYTES) {
        return Err(ClaimSpecCoreError::ManifestSignatureKindMismatch);
    }
    let n = import_hexes.len();
    if n > MAX_MANIFEST_SW_IMPORTS {
        return Err(ClaimSpecCoreError::ManifestTooManySwImports);
    }
    let decoded = decode_six_manifest_hex32(hex_fields)?;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            n == import_hexes.len(),
            n <= MAX_MANIFEST_SW_IMPORTS,
        decreases n - i,
    ))]
    while i < n {
        match decode_hex32_nostd(import_hexes[i]) {
            Ok(b) => {
                sorted_out[i] = b;
            }
            Err(_) => {
                return Err(ClaimSpecCoreError::ManifestInvalidHex);
            }
        }
        i = i + 1usize;
    }
    sort_and_dedup_sw_imports(sorted_out, n)?;
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= n,
            n == import_hexes.len(),
            n <= MAX_MANIFEST_SW_IMPORTS,
            spec_slice_strictly_sorted_bytes32(sorted_out@.subrange(0, n as int)),
            forall|k: int| 0 <= k < j ==> cat_idxs_out[k] < catalog.len(),
        decreases n - j,
    ))]
    while j < n {
        match find_bytes32_idx_in_catalog(&sorted_out[j], catalog) {
            Some(cidx) => {
                cat_idxs_out[j] = cidx;
            }
            None => {
                return Err(ClaimSpecCoreError::ManifestSwImportUnresolved(j));
            }
        }
        j = j + 1usize;
    }
    let ids5 = [decoded[0], decoded[1], decoded[2], decoded[3], decoded[4]];
    let recomputed = compute_spec_profile_manifest_blake3_sorted_len(
        &ids5,
        sorted_out,
        n,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening,
    );
    if !blake3_digest_eq(&recomputed, &decoded[5]) {
        return Err(ClaimSpecCoreError::ManifestDigestMismatch);
    }
    let msg = encode_spec_manifest_signing_message_core(
        &recomputed,
        &decoded[0],
        &decoded[1],
        &decoded[2],
    );
    Ok(VerifiedSpecManifestWitness {
        spec_id: decoded[0],
        contract_id: decoded[1],
        abi_id: decoded[2],
        semantics_closure_blake3: decoded[3],
        target_theorem_ast_blake3: decoded[4],
        manifest_blake3: recomputed,
        import_count: n,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_mask: pack_hardening_mask(hardening),
        signing_message: msg,
    })
}

/// Convenience wrapper around [`verify_spec_manifest_resolved_core`] when catalog indices
/// are not needed by the caller.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_spec_manifest_full_core(
    schema: &[u8],
    sig_kind: &[u8],
    hex_fields: [&[u8]; 6],
    import_hexes: &[&[u8]],
    catalog: &[[u8; 32]],
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening: [bool; 5],
    sorted_out: &mut [[u8; 32]; 256],
) -> SpecWitRes {
    let mut idxs = [0usize; 256];
    verify_spec_manifest_resolved_core(
        schema,
        sig_kind,
        hex_fields,
        import_hexes,
        catalog,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening,
        sorted_out,
        &mut idxs,
    )
}

/// Map an LMS signature verification error code to the canonical manifest denial code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_manifest_lms_error_code(lms_err_code: &[u8]) -> &'static str {
    if bytes_eq_slice(lms_err_code, &E_LMS_ROOT_MISMATCH_BYTES) {
        E_MANIFEST_SIGNATURE_INVALID
    } else {
        E_MANIFEST_SIGNATURE_MALFORMED
    }
}

// ============================================================================
// 4C. Base `.olean` Stage Verified Core
// ============================================================================

/// Reject symlinks unconditionally during base `.olean` stage traversal.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> !is_symlink))]
pub const fn verify_stage_lstat_non_symlink(is_symlink: bool) -> UnitRes {
    if is_symlink {
        Err(ClaimSpecCoreError::StageSymlinkForbidden)
    } else {
        Ok(())
    }
}

/// Verify that a stage root path is an actual directory (not file/FIFO/symlink).
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> is_dir))]
pub const fn verify_stage_dir_flag(is_dir: bool) -> UnitRes {
    if is_dir {
        Ok(())
    } else {
        Err(ClaimSpecCoreError::StageNotDirectory)
    }
}

/// Verify regular-file status and byte-length cap before reading a stage artifact.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> (is_file && len <= max_bytes),
))]
pub const fn verify_stage_regular_file_bounds(is_file: bool, len: u64, max_bytes: u64) -> UnitRes {
    if !is_file {
        return Err(ClaimSpecCoreError::StageFileNotRegular);
    }
    if len > max_bytes {
        return Err(ClaimSpecCoreError::StageFileTooLarge);
    }
    Ok(())
}

/// Verify actual byte count read from a stage file does not exceed `max_bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> read_len <= max_bytes))]
pub const fn verify_stage_read_bytes_bound(read_len: u64, max_bytes: u64) -> UnitRes {
    if read_len > max_bytes {
        Err(ClaimSpecCoreError::StageFileTooLarge)
    } else {
        Ok(())
    }
}

/// Verify staged `.olean` digest match (V2 BLAKE3 when present, else V1 SHA-256).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_stage_one_hash_match(
    has_v2_b3: bool,
    actual_b3: &[u8],
    expected_b3: &[u8],
    actual_sha: &[u8],
    expected_sha: &[u8],
) -> UnitRes {
    let ok = if has_v2_b3 {
        bytes_eq_slice(actual_b3, expected_b3)
    } else {
        bytes_eq_slice(actual_sha, expected_sha)
    };
    if ok {
        Ok(())
    } else {
        Err(ClaimSpecCoreError::StageOleanTampered)
    }
}

/// Select `ZeroCopyHardlinked` iff every module in the closure was safely hardlinked.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_stage_mode_tag(all_hardlinked),
        (res == STAGE_MODE_ZERO_COPY) <==> all_hardlinked,
))]
pub const fn select_base_stage_mode_tag(all_hardlinked: bool) -> u8 {
    if all_hardlinked {
        STAGE_MODE_ZERO_COPY
    } else {
        STAGE_MODE_PRIVATE_COPY
    }
}

/// Determine whether a V1 manifest should be opportunistically upgraded to V2.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_stage_should_upgrade_v1(is_v2, allow_upgrade),
        is_v2 ==> !res,
        !allow_upgrade ==> !res,
))]
pub const fn should_upgrade_v1_manifest(is_v2: bool, allow_upgrade: bool) -> bool {
    !is_v2 && allow_upgrade
}

/// Resolve prebuilt stage directory candidate priority (`<root>/<key>` > `<root>` > none).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_prebuilt_candidate_tag(key_exists, manifest_exists),
))]
pub const fn resolve_prebuilt_candidate_tag(key_exists: bool, manifest_exists: bool) -> u8 {
    if key_exists {
        PREBUILT_CANDIDATE_KEY_DIR
    } else if manifest_exists {
        PREBUILT_CANDIDATE_ROOT_DIR
    } else {
        PREBUILT_CANDIDATE_NONE
    }
}

/// Verify cold-build Lean subprocess exited cleanly with status code `0`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() <==> spec_stage_compile_ok(ok, exit_code),
))]
pub const fn verify_stage_compile_subprocess(ok: bool, exit_code: Option<i32>) -> UnitRes {
    if !ok {
        return Err(ClaimSpecCoreError::StageCompileFailed);
    }
    match exit_code {
        Some(0i32) => Ok(()),
        _ => Err(ClaimSpecCoreError::StageCompileFailed),
    }
}

// ============================================================================
// 4D. Option B Statement Builder Verified Core
// ============================================================================

/// Format `"NobleSpec.h" + hex32(digest)` into an exact 75-byte ASCII buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_behavioral_spec_def_name(digest: &[u8; 32]) -> [u8; BEHAVIORAL_SPEC_DEF_NAME_LEN] {
    let mut out = [0u8; BEHAVIORAL_SPEC_DEF_NAME_LEN];
    let hex = encode_hex32_lower(digest);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= 11,
        decreases 11 - i,
    ))]
    while i < 11usize {
        out[i] = BEHAVIORAL_SPEC_PREFIX_BYTES[i];
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= j <= 64,
        decreases 64 - j,
    ))]
    while j < 64usize {
        out[11usize + j] = hex[j];
        j = j + 1usize;
    }
    out
}

/// Verify consumer Option B statement specification and mint private-field
/// [`VerifiedStmtBuilderWitness`].
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(w) =>
                spec_sbw_callee_count(w) == flags.direct_callee_count
                    && spec_sbw_depth_tag(w) == spec_stmt_depth_tag(spec_sbw_spec_verified(w))
                    && spec_sbw_base_def_count(w) == spec_expected_def_base_count(
                        spec_sbw_requires_caller(w),
                        spec_sbw_spec_verified(w),
                    ),
            Err(_) => true,
        }
))]
pub fn verify_stmt_builder_obligation_witness(
    ids: [&[u8]; 7],
    flags: &ConsumerStmtSpecFlags,
) -> StmtWitRes {
    let w = match verify_consumer_stmt_spec_witness_arr(&ids, flags) {
        Ok(ok_w) => ok_w,
        Err(e) => return Err(ClaimSpecCoreError::StmtCore(e)),
    };
    let req_caller = w.requires_caller_def();
    let sv = w.is_spec_verified();
    let depth_tag = if sv {
        STMT_DEPTH_SPEC_VERIFIED
    } else {
        STMT_DEPTH_COMPILATION_VERIFIED
    };
    let base_def_count =
        4usize + (if req_caller { 1usize } else { 0usize }) + (if sv { 1usize } else { 0usize });
    Ok(VerifiedStmtBuilderWitness {
        artifact_len: w.artifact_len(),
        max_stack_bytes: w.max_stack_bytes(),
        callee_count: flags.direct_callee_count,
        base_def_count,
        is_chunked: w.is_chunked(),
        is_linked: w.is_linked(),
        uses_companion_prog_eq: w.uses_companion_prog_eq(),
        is_spec_verified: sv,
        requires_caller_def: req_caller,
        depth_tag,
    })
}

/// Verify a linked callee descriptor and emit its built-in Lean AST bytecode ops in one step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_linked_callee_plan_and_emit(
    id: &[u8],
    kind_tag: u8,
    target_offset: u64,
    placed_len: usize,
    out_ops: &mut [StmtAstOp],
) -> CalleePlanRes {
    let cw = match verify_linked_callee_stmt_witness(id, kind_tag, target_offset, placed_len) {
        Ok(ok_cw) => ok_cw,
        Err(e) => return Err(ClaimSpecCoreError::StmtCore(e)),
    };
    let op_count = match emit_builtin_callee_ops(&cw, out_ops) {
        Ok(k) => k,
        Err(e) => return Err(ClaimSpecCoreError::StmtCore(e)),
    };
    Ok(LinkedCalleeEmitPlan {
        op_count,
        placed_bytes_len: cw.placed_bytes_len(),
        needs_sound_companion: cw.needs_sound_companion(),
        callee_kind_tag: cw.callee_kind_tag(),
        target_offset: cw.target_offset(),
    })
}

/// Unified Verus-verified AST bytecode emitter for StoreWorld leaf & control statements.
///
/// Tag encoding:
/// `0`=Nop, `1`=Copy, `2`=SetConst, `3`=BinOp, `4`=Load/LoadBE, `5`=Store/StoreBE,
/// `6`=Call/CallSW, `10`=IfNz, `11`=ForLoop, `12`=Pair, `13`=BreakIf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn emit_sw_unified_stmt_ops(
    tag: u8,
    flag: bool,
    rc: MemRegionClass,
    lw: LoadWidth,
    sw: StoreWidth,
    binop: ScalarBinOp,
    a: u64,
    b: u64,
    c: u64,
    args: &[usize],
    out: &mut [StmtAstOp],
) -> UsizeRes {
    let res = match tag {
        3u8 => emit_sw_stmt_binop_ops(binop, a as usize, b as usize, c as usize, out),
        4u8 => emit_sw_stmt_load_ops(flag, rc, lw, a as usize, b as usize, c as usize, out),
        5u8 => emit_sw_stmt_store_ops(flag, rc, sw, a as usize, b as usize, c as usize, out),
        6u8 => emit_sw_stmt_call_ops(flag, a as usize, b as usize, args, out),
        _ => emit_sw_stmt_ctrl_ops(tag, a, b, out),
    };
    match res {
        Ok(k) => Ok(k),
        Err(e) => Err(ClaimSpecCoreError::StmtCore(e)),
    }
}

/// Map `CoreProgBindingMode` flag from whether a companion theorem name is supplied.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn core_prog_binding_mode_from_flag(has_companion: bool) -> CoreProgBindingMode {
    if has_companion {
        CoreProgBindingMode::CompanionProgEq
    } else {
        CoreProgBindingMode::DirectExactDef
    }
}

// ============================================================================
// 4E. Option B Sandbox Verified Core (Arg Format, Exit, Closure & Replay)
// ============================================================================

/// Copy `src` into `dst[pos..pos + src.len()]` with checked bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(end) => end == pos + src.len() && end <= old(dst).len(),
            Err(_) => pos > old(dst).len() || src.len() > old(dst).len() - pos,
        }
))]
pub fn copy_bytes_into(dst: &mut [u8], pos: usize, src: &[u8]) -> UsizeRes {
    if pos > dst.len() || src.len() > dst.len() - pos {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= src.len(),
            pos + src.len() <= dst.len(),
        decreases src.len() - i,
    ))]
    while i < src.len() {
        dst[pos + i] = src[i];
        i = i + 1usize;
    }
    Ok(pos + src.len())
}

/// Write a `u64` in base-10 ASCII into `dst[pos..]` with verified buffer bounds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(end) => pos < end && end <= pos + 20usize && end <= old(dst).len(),
            Err(_) => true,
        }
))]
pub fn write_u64_dec_into(val: u64, dst: &mut [u8], pos: usize) -> UsizeRes {
    if pos >= dst.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    if val == 0u64 {
        dst[pos] = 0x30u8;
        return Ok(pos + 1usize);
    }
    let mut rev = [0u8; 20];
    let mut n: usize = 0usize;
    let mut cur: u64 = val;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= 20,
            cur == 0 ==> n >= 1,
        decreases cur,
    ))]
    while cur > 0u64 {
        if n >= 20usize {
            return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
        }
        let d = (cur % 10u64) as u8;
        rev[n] = 0x30u8 + d;
        n = n + 1usize;
        cur = cur / 10u64;
    }
    if n > dst.len() - pos {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= n,
            1 <= n <= 20,
            pos + n <= dst.len(),
        decreases n - i,
    ))]
    while i < n {
        dst[pos + i] = rev[n - 1usize - i];
        i = i + 1usize;
    }
    Ok(pos + n)
}

/// Format `--cpu=<c> --as=<a> --fsize=<f> --nproc=<n> --nofile=256 --` into a fixed buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n <= OPTB_SANDBOX_PRLIMIT_BUF_LEN,
            Err(_) => true,
        }
))]
pub fn format_prlimit_args_buf(
    cpu: u64,
    as_b: u64,
    fsz: u64,
    nproc: u64,
    out: &mut [u8; OPTB_SANDBOX_PRLIMIT_BUF_LEN],
) -> UsizeRes {
    let mut p = copy_bytes_into(out, 0usize, &PRLIMIT_PREFIX_CPU)?;
    p = write_u64_dec_into(cpu, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_AS)?;
    p = write_u64_dec_into(as_b, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_FSIZE)?;
    p = write_u64_dec_into(fsz, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_NPROC)?;
    p = write_u64_dec_into(nproc, out, p)?;
    copy_bytes_into(out, p, &PRLIMIT_SUFFIX_NOFILE)
}

/// Format `<mn>.lean` or `<mn>.olean` after validating `mn` as a canonical Lean identifier.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n <= OPTB_SANDBOX_FILENAME_BUF_LEN,
            Err(_) => true,
        }
))]
pub fn format_optb_module_filename_buf(
    mn: &[u8],
    is_olean: bool,
    out: &mut [u8; OPTB_SANDBOX_FILENAME_BUF_LEN],
) -> UsizeRes {
    if validate_lean_identifier(mn).is_err() {
        return Err(ClaimSpecCoreError::SandboxInvalidModuleName);
    }
    let p = copy_bytes_into(out, 0usize, mn)?;
    if is_olean {
        copy_bytes_into(out, p, &EXT_OLEAN_BYTES)
    } else {
        copy_bytes_into(out, p, &EXT_LEAN_BYTES)
    }
}

/// Format `-j 1 -R /in -o /work/<mn>.olean /in/<mn>.lean` into a fixed buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(n) => n <= OPTB_SANDBOX_STAGE1_ARGS_BUF_LEN,
            Err(_) => true,
        }
))]
pub fn format_stage1_lean_args_buf(
    mn: &[u8],
    out: &mut [u8; OPTB_SANDBOX_STAGE1_ARGS_BUF_LEN],
) -> UsizeRes {
    if validate_lean_identifier(mn).is_err() {
        return Err(ClaimSpecCoreError::SandboxInvalidModuleName);
    }
    let mut p = copy_bytes_into(out, 0usize, &STAGE1_LEAN_PREFIX)?;
    p = copy_bytes_into(out, p, &SLASH_BYTE)?;
    p = copy_bytes_into(out, p, mn)?;
    p = copy_bytes_into(out, p, &STAGE1_OLEAN_IN_MID)?;
    p = copy_bytes_into(out, p, mn)?;
    copy_bytes_into(out, p, &EXT_LEAN_BYTES)
}

/// Return the static `"--jobs=N"` CLI flag for validated `con-ron` job count `1..=8`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn con_ron_jobs_flag_str(jobs: u8) -> &'static str {
    if jobs >= 1u8 && jobs <= 8u8 {
        OPTB_CON_RON_JOBS_FLAGS[(jobs - 1u8) as usize]
    } else {
        "--jobs=1"
    }
}

/// Return the static preflight label prefix for `(fmt_tag, label_idx)` from a label table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn preflight_reject_prefix(
    fmt_tag: u8,
    label_idx: usize,
    labels: &[&'static str],
) -> &'static str {
    if fmt_tag <= 1u8 && label_idx < labels.len() {
        labels[label_idx]
    } else {
        ""
    }
}

/// Whether the preflight error formatter appends the offending source token slice.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_preflight_needs_slice(fmt_tag)))]
pub const fn preflight_needs_source_slice(fmt_tag: u8) -> bool {
    fmt_tag != 0u8
}

/// Checked streaming byte-quota accumulation for `SealedExportFile::from_reader`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_stream_quota_ok(prev_total, chunk_len, max_bytes),
        match res {
            Ok(next) => (next as int) == (prev_total as int) + (chunk_len as int)
                && next <= max_bytes,
            Err(ClaimSpecCoreError::SandboxQuotaExceeded) => true,
            Err(_) => false,
        }
))]
pub const fn verify_stream_chunk_quota(
    prev_total: u64,
    chunk_len: usize,
    max_bytes: u64,
) -> U64Res {
    let chunk_u64 = chunk_len as u64;
    if prev_total > max_bytes || chunk_u64 > max_bytes - prev_total {
        Err(ClaimSpecCoreError::SandboxQuotaExceeded)
    } else {
        Ok(prev_total + chunk_u64)
    }
}

/// Verify unix `(dev, ino)` identity equality for sealed export files.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> (expected_dev == actual_dev && expected_ino == actual_ino),
))]
pub const fn verify_sealed_unix_dev_ino(
    expected_dev: u64,
    expected_ino: u64,
    actual_dev: u64,
    actual_ino: u64,
) -> bool {
    expected_dev == actual_dev && expected_ino == actual_ino
}

/// Reconcile `bwrap` child exit status, diagnostic capture, and reader outcome in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_bwrap_stage_outcome(
    expect_export: bool,
    exited_ok: bool,
    exit_code: Option<i32>,
    reader_err_is_quota: bool,
    reader_err_other: bool,
    reader_ok: bool,
    diag_bytes: &[u8],
    export_b3: [u8; 32],
    export_len: u64,
) -> StageExitRes {
    let fl = [
        expect_export,
        exited_ok,
        reader_err_is_quota,
        reader_err_other,
    ];
    match verify_sandbox_stage_exit_and_output(fl, exit_code, diag_bytes, export_b3, export_len) {
        Ok(_) => {
            if reader_ok {
                Ok(StageExitDecision::Success)
            } else {
                Ok(StageExitDecision::PropagateReaderError)
            }
        }
        Err(SandboxOutputCoreError::ExportQuotaExceeded) if !reader_ok => {
            Ok(StageExitDecision::PropagateReaderError)
        }
        Err(SandboxOutputCoreError::SandboxEscapeOrFailed) if !reader_ok && exited_ok => {
            Ok(StageExitDecision::PropagateReaderError)
        }
        Err(e) => Err(e),
    }
}

/// Domain-framed `#![no_std]` BLAKE3 hasher for `OptionBPinnedBaseClosure::closure_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BaseClosureHasher {
    inner: Blake3CoreHasher,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn base_closure_hasher_new(closure_id: &[u8]) -> BaseClosureHasher {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_BASE_CLOSURE_DOMAIN_BYTES);
    h.update_byte(0u8);
    h.update(closure_id);
    h.update_byte(0u8);
    BaseClosureHasher { inner: h }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseClosureHasher {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(closure_id: &[u8]) -> Self {
        base_closure_hasher_new(closure_id)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_count(&mut self, count: usize) {
        self.inner.update_u64_le(count as u64);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_kv(&mut self, key: &[u8], val: &[u8; 32]) {
        self.inner.update(key);
        self.inner.update_byte(0u8);
        self.inner.update(val);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn feed_cstr(&mut self, s: &[u8]) {
        self.inner.update(s);
        self.inner.update_byte(0u8);
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize(&self) -> [u8; 32] {
        self.inner.finalize()
    }
}

/// Classify `BehavioralSpecAstDigest` verification action via `verify_behavioral_spec_decl_policy`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_behavioral_spec_decl_action(
    is_consumer: bool,
    kind_tag: u8,
    has_val: bool,
    has_nb: bool,
    digest_eq: bool,
) -> Result<BehavioralSpecAction, SandboxOutputCoreError> {
    let is_def = crate::tcb_parsers::pcc_elf_cli_core::verify_behavioral_spec_decl_policy(
        is_consumer,
        kind_tag,
        has_val,
        has_nb,
        digest_eq,
    )?;
    if is_def {
        Ok(BehavioralSpecAction::BindDefAndRecord)
    } else {
        Ok(BehavioralSpecAction::RecordCompanion)
    }
}

/// Verify `nanoda_bin` subprocess exit code `0` and exact checked declaration count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_nanoda_subprocess_outcome(
    ok: bool,
    exit_code: Option<i32>,
    stdout: &[u8],
    expected_decls: usize,
) -> UsizeRes {
    if !ok {
        return Err(ClaimSpecCoreError::SandboxNanodaFailed);
    }
    match exit_code {
        Some(0i32) => {}
        _ => return Err(ClaimSpecCoreError::SandboxNanodaFailed),
    }
    match parse_nanoda_checked_count_bytes(stdout) {
        Some(n) if n == expected_decls => Ok(n),
        _ => Err(ClaimSpecCoreError::SandboxNanodaFailed),
    }
}

/// Verify `con-ron` binary pin (regular file + exact SHA-256 hex equality).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_con_ron_pin_match(is_file: bool, got_sha: &[u8], expected_sha: &[u8]) -> UnitRes {
    if !is_file || !bytes_eq_slice(got_sha, expected_sha) {
        Err(ClaimSpecCoreError::SandboxUnpinnedKernel)
    } else {
        Ok(())
    }
}

/// Verify `con-ron` top-level declaration count equals the expected count.
#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res.is_ok() <==> got == expected))]
pub const fn verify_con_ron_count_exact(got: usize, expected: usize) -> UnitRes {
    if got == expected {
        Ok(())
    } else {
        Err(ClaimSpecCoreError::SandboxConRonFailed)
    }
}

/// Verify an Option B sealed-export statement binding has non-empty theorem name & valid
/// artifact binding before constructing `VerifiedOptionBExport`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_export_summary_witness(
    theorem_name: &[u8],
    is_consumer: bool,
    is_spec_verified: bool,
    decl_count: usize,
    top_level_decl_count: usize,
    expected_def_count: usize,
) -> StmtWitRes {
    if validate_lean_identifier(theorem_name).is_err() {
        return Err(ClaimSpecCoreError::SandboxInvalidModuleName);
    }
    if decl_count == 0usize || top_level_decl_count == 0usize {
        return Err(ClaimSpecCoreError::SandboxSealedTampered);
    }
    let depth_tag = if is_spec_verified {
        STMT_DEPTH_SPEC_VERIFIED
    } else {
        STMT_DEPTH_COMPILATION_VERIFIED
    };
    Ok(VerifiedStmtBuilderWitness {
        artifact_len: decl_count,
        max_stack_bytes: top_level_decl_count as u64,
        callee_count: 0usize,
        base_def_count: expected_def_count,
        is_chunked: false,
        is_linked: is_consumer,
        uses_companion_prog_eq: false,
        is_spec_verified,
        requires_caller_def: false,
        depth_tag,
    })
}

/// Compute `ClaimRecord` BLAKE3 ID directly from packed slices in `#![no_std]` Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_claim_id_from_slices(
    kind: ClaimKind,
    strs: [&[u8]; 4],
    ids: [&[u8; 32]; 5],
    comp_thm: Option<&[u8]>,
    assumptions: &[&[u8]],
    deps: &[[u8; 32]],
) -> [u8; 32] {
    let mut h = ClaimIdHasher::new();
    h.feed_header(
        kind,
        strs[0],
        ids[0],
        strs[1],
        [ids[1], ids[2], ids[3], ids[4]],
        strs[2],
    );
    h.feed_opt_str(comp_thm);
    h.feed_count(assumptions.len());
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= assumptions.len(),
        decreases assumptions.len() - i,
    ))]
    while i < assumptions.len() {
        h.feed_lstr(assumptions[i]);
        i = i + 1usize;
    }
    h.feed_lstr(strs[3]);
    h.feed_count(deps.len());
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= j <= deps.len(),
        decreases deps.len() - j,
    ))]
    while j < deps.len() {
        h.feed_dep(&deps[j]);
        j = j + 1usize;
    }
    h.finalize()
}

/// Packed wrapper around [`filter_claim_record_match`] for concise consumer calls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn filter_claim_record_packed(
    kinds: [ClaimKind; 2],
    ids: [&[u8; 32]; 8],
    check_artifact: bool,
) -> bool {
    filter_claim_record_match(
        kinds[0],
        kinds[1],
        ids[0],
        ids[1],
        ids[2],
        ids[3],
        ids[4],
        ids[5],
        check_artifact,
        ids[6],
        ids[7],
    )
}

/// Packed wrapper around [`verify_claim_registration_witness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_claim_registration_packed(
    ids: [&[u8; 32]; 6],
    kind: ClaimKind,
    dep_count: usize,
) -> ClaimWitRes {
    verify_claim_registration_witness(
        ids[0], ids[1], ids[2], ids[3], ids[4], ids[5], kind, dep_count, true, true,
    )
}

/// Packed wrapper around [`ClaimJoinScanState::step`] eliminating 22-field caller literals.
#[cfg_attr(verus_keep_ghost, verus_spec(_res =>
    requires spec_claim_join_scan_wf(*old(scan)),
    ensures spec_claim_join_scan_wf(*final(scan)),
))]
pub fn step_claim_join_packed(
    scan: &mut ClaimJoinScanState,
    kinds: [ClaimKind; 2],
    provs: [ClaimProvenance; 2],
    ids: [&[u8; 32]; 13],
    flags: [bool; 5],
) -> ClaimJoinPairStep {
    let inp = ClaimJoinPairInput {
        br_kind: kinds[0].to_core(),
        sp_kind: kinds[1].to_core(),
        target_spec_id: *ids[0],
        target_contract_id: *ids[1],
        target_canonical_ssa_blake3: *ids[2],
        target_artifact_blake3: *ids[3],
        br_spec_id: *ids[4],
        br_contract_id: *ids[5],
        br_canonical_ssa_blake3: *ids[6],
        br_artifact_blake3: *ids[7],
        sp_spec_id: *ids[8],
        sp_contract_id: *ids[9],
        sp_canonical_ssa_blake3: *ids[10],
        br_abi_id: *ids[11],
        sp_abi_id: *ids[12],
        entry_symbol_matches: flags[0],
        sp_observation_model_nonempty: flags[1],
        br_observation_model_nonempty: flags[2],
        has_nonempty_composition_theorem: flags[3],
        assumptions_match: flags[4],
        br_provenance: provs[0].to_core(),
        sp_provenance: provs[1].to_core(),
    };
    scan.step(&inp, flags[3])
}

/// Verify base `.olean` stage directory entries in one Verus-verified loop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_stage_dir_entry_names(names: &[&[u8]], closure_tag: u8) -> UnitStmtRes {
    let mut mask: u16 = 0u16;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= names.len(),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        let bit = crate::tcb_parsers::stmt_stage_core::classify_stage_dir_entry_bit(
            names[i],
            closure_tag,
        )?;
        mask = mask | bit;
        i = i + 1usize;
    }
    crate::tcb_parsers::stmt_stage_core::validate_stage_dir_entry_mask(mask, closure_tag)
}

/// Hash source closure files and verify cold-build policy in one Verus call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_stage_cold_build_from_slices(
    closure_tag: u8,
    names: &[&[u8]],
    lens: &[u64],
    hashes: &[[u8; 32]],
) -> U32StmtRes {
    if names.len() != lens.len() || names.len() != hashes.len() {
        return Err(StmtStageCoreError::SourceClosureMismatch);
    }
    let mut ch = crate::tcb_parsers::stmt_stage_core::BaseOleanSourceClosureHasher::new();
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= names.len(),
            names.len() == lens.len(),
            names.len() == hashes.len(),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        ch.update_file(names[i], lens[i], &hashes[i]);
        i = i + 1usize;
    }
    crate::tcb_parsers::stmt_stage_core::verify_stage_cold_build_policy(closure_tag, ch.finalize())
}

/// Packed wrapper around [`verify_stmt_builder_obligation_witness`] avoiding verbose `Fl::new_raw`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_stmt_builder_packed(
    ids: [&[u8]; 7],
    lens: [usize; 2],
    stacks: [u64; 2],
    flags: [bool; 8],
) -> StmtWitRes {
    let fl = ConsumerStmtSpecFlags::new_raw(
        lens[0],
        stacks[0],
        flags[0],
        core_prog_binding_mode_from_flag(flags[1]),
        flags[2],
        flags[3],
        lens[1],
        flags[4],
        flags[5],
        flags[6],
        stacks[1],
        flags[7],
    );
    verify_stmt_builder_obligation_witness(ids, &fl)
}

/// Verify all 5 Option B binding definition hex strings against expected digests in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_five_binding_hexes(actuals: [&[u8]; 5], expected: [&[u8; 32]; 5]) -> UnitSbxRes {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= 5,
        decreases 5 - i,
    ))]
    while i < 5usize {
        crate::tcb_parsers::pcc_elf_cli_core::verify_binding_def_hex_match(
            actuals[i],
            expected[i],
        )?;
        i = i + 1usize;
    }
    Ok(())
}

/// Compute `OptionBPinnedBaseClosure::closure_blake3` over packed key/value slices in Verus.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_base_closure_blake3_slices(
    closure_id: &[u8],
    req_k: &[&[u8]],
    req_v: &[[u8; 32]],
    alw_k: &[&[u8]],
    alw_v: &[[u8; 32]],
    prot_ns: &[&[u8]],
) -> [u8; 32] {
    let mut h = BaseClosureHasher::new(closure_id);
    let rlen = if req_k.len() <= req_v.len() {
        req_k.len()
    } else {
        req_v.len()
    };
    h.feed_count(rlen);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= rlen,
            rlen <= req_k.len(),
            rlen <= req_v.len(),
        decreases rlen - i,
    ))]
    while i < rlen {
        h.feed_kv(req_k[i], &req_v[i]);
        i = i + 1usize;
    }
    let alen = if alw_k.len() <= alw_v.len() {
        alw_k.len()
    } else {
        alw_v.len()
    };
    h.feed_count(alen);
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= alen,
            alen <= alw_k.len(),
            alen <= alw_v.len(),
        decreases alen - j,
    ))]
    while j < alen {
        h.feed_kv(alw_k[j], &alw_v[j]);
        j = j + 1usize;
    }
    h.feed_count(prot_ns.len());
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= k <= prot_ns.len(),
        decreases prot_ns.len() - k,
    ))]
    while k < prot_ns.len() {
        h.feed_cstr(prot_ns[k]);
        k = k + 1usize;
    }
    h.finalize()
}

/// Format all 5 sandbox CLI strings (`<mn>.lean`, `<mn>.olean`, Stage-1 Lean args,
/// Stage-1 `prlimit` args, Stage-2 `prlimit` args) contiguously into one buffer, returning
/// monotonic boundary offsets `[0, e1, e2, e3, e4, e5]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(o) =>
                o[0] == 0usize
                    && o[0] <= o[1]
                    && o[1] <= o[2]
                    && o[2] <= o[3]
                    && o[3] <= o[4]
                    && o[4] <= o[5]
                    && o[5] <= OPTB_SANDBOX_BUNDLE_BUF_LEN,
            Err(_) => true,
        }
))]
pub fn format_sandbox_cli_bundle(
    mn: &[u8],
    cpu: u64,
    as_b: u64,
    fsz1: u64,
    fsz2: u64,
    nproc: u64,
    out: &mut [u8; OPTB_SANDBOX_BUNDLE_BUF_LEN],
) -> BundleOffsetsRes {
    if validate_lean_identifier(mn).is_err() {
        return Err(ClaimSpecCoreError::SandboxInvalidModuleName);
    }
    let mut p = copy_bytes_into(out, 0usize, mn)?;
    p = copy_bytes_into(out, p, &EXT_LEAN_BYTES)?;
    let e1 = p;
    p = copy_bytes_into(out, p, mn)?;
    p = copy_bytes_into(out, p, &EXT_OLEAN_BYTES)?;
    let e2 = p;
    p = copy_bytes_into(out, p, &STAGE1_LEAN_PREFIX)?;
    p = copy_bytes_into(out, p, &SLASH_BYTE)?;
    p = copy_bytes_into(out, p, mn)?;
    p = copy_bytes_into(out, p, &STAGE1_OLEAN_IN_MID)?;
    p = copy_bytes_into(out, p, mn)?;
    p = copy_bytes_into(out, p, &EXT_LEAN_BYTES)?;
    let e3 = p;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_CPU)?;
    p = write_u64_dec_into(cpu, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_AS)?;
    p = write_u64_dec_into(as_b, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_FSIZE)?;
    p = write_u64_dec_into(fsz1, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_NPROC)?;
    p = write_u64_dec_into(nproc, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_SUFFIX_NOFILE)?;
    let e4 = p;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_CPU)?;
    p = write_u64_dec_into(cpu, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_AS)?;
    p = write_u64_dec_into(as_b, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_FSIZE)?;
    p = write_u64_dec_into(fsz2, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_PREFIX_NPROC)?;
    p = write_u64_dec_into(nproc, out, p)?;
    p = copy_bytes_into(out, p, &PRLIMIT_SUFFIX_NOFILE)?;
    Ok([0usize, e1, e2, e3, e4, p])
}

/// Packed 4-ID claim filter helper (`[spec, contract, ssa, artifact]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn filter_claim_ids4(
    kinds: [ClaimKind; 2],
    rec4: [&[u8; 32]; 4],
    want4: [&[u8; 32]; 4],
    check_artifact: bool,
) -> bool {
    filter_claim_record_match(
        kinds[0],
        kinds[1],
        rec4[0],
        want4[0],
        rec4[1],
        want4[1],
        rec4[2],
        want4[2],
        check_artifact,
        rec4[3],
        want4[3],
    )
}

/// Compact `ClaimJoinScanState::step` taking grouped 4-IDs `(tgt4, br4, sp3)` & `abis2`.
#[cfg_attr(verus_keep_ghost, verus_spec(_res =>
    requires spec_claim_join_scan_wf(*old(scan)),
    ensures spec_claim_join_scan_wf(*final(scan)),
))]
pub fn step_claim_join_ids4(
    scan: &mut ClaimJoinScanState,
    kinds: [ClaimKind; 2],
    provs: [ClaimProvenance; 2],
    tgt4: [&[u8; 32]; 4],
    br4: [&[u8; 32]; 4],
    sp3: [&[u8; 32]; 3],
    abis2: [&[u8; 32]; 2],
    flags: [bool; 5],
) -> ClaimJoinPairStep {
    step_claim_join_packed(
        scan,
        kinds,
        provs,
        [
            tgt4[0], tgt4[1], tgt4[2], tgt4[3], br4[0], br4[1], br4[2], br4[3], sp3[0], sp3[1],
            sp3[2], abis2[0], abis2[1],
        ],
        flags,
    )
}

// ============================================================================
// 4B. Deep Subtractive Verus Lifts (Base Mode, Vault Row, Stmt Ops, Sandbox Argv)
// ============================================================================

/// Verus-verified closed enum of base `.olean` stage modes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreBaseOleanStageMode {
    ZeroCopyHardlinked,
    PrivateCopyFallback,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CoreBaseOleanStageMode {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_hardlinked(hardlinked: bool) -> Self {
        if hardlinked {
            Self::ZeroCopyHardlinked
        } else {
            Self::PrivateCopyFallback
        }
    }
}

/// Pre-formatted AsciiDoc section header for a given [`ClaimKind`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn claim_kind_section_header(kind: ClaimKind) -> &'static str {
    match kind {
        ClaimKind::ModelTheorem => CLAIM_HDR_MODEL_THEOREM,
        ClaimKind::SourceProperty => CLAIM_HDR_SOURCE_PROPERTY,
        ClaimKind::ByteRefinement => CLAIM_HDR_BYTE_REFINEMENT,
        ClaimKind::ImageComposition => CLAIM_HDR_IMAGE_COMPOSITION,
        ClaimKind::ObservedRun => CLAIM_HDR_OBSERVED_RUN,
    }
}

/// Check whether a byte slice contains at least one non-ASCII-whitespace byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn has_non_ascii_ws(b: &[u8]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= b.len(),
        decreases b.len() - i,
    ))]
    while i < b.len() {
        let c = b[i];
        if c != 0x20u8 && c != 0x09u8 && c != 0x0au8 && c != 0x0du8 && c != 0x0cu8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Exact byte length of one rendered vault claim table row (`saturating_add` bounded).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn vault_claim_row_len(f5: [&[u8]; 5], ct: Option<&[u8]>, ax: &[&[u8]]) -> usize {
    let ct_len = match ct {
        Some(s) => {
            if has_non_ascii_ws(s) {
                s.len()
            } else {
                4usize
            }
        }
        None => 4usize,
    };
    let mut ax_len: usize = 0usize;
    if ax.len() == 0usize {
        ax_len = 4usize;
    } else {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= ax.len(),
            decreases ax.len() - i,
        ))]
        while i < ax.len() {
            if i > 0usize {
                ax_len = ax_len.saturating_add(2usize);
            }
            ax_len = ax_len.saturating_add(ax[i].len());
            i = i + 1usize;
        }
    }
    // `| `<16hex>` | `<f0>` | `<f1>` | `<ct>` | `<f2>` | <f3> | `<f4>` | <ax>\n`
    // Fixed bytes: 3 + 16 + 5 + 5 + 5 + 5 + 4 + 4 + 4 + 1 = 52
    52usize
        .saturating_add(f5[0].len())
        .saturating_add(f5[1].len())
        .saturating_add(ct_len)
        .saturating_add(f5[2].len())
        .saturating_add(f5[3].len())
        .saturating_add(f5[4].len())
        .saturating_add(ax_len)
}

/// Copy `src` into `dst[pos..]` with bounds check (general slice helper).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        match res {
            Ok(end) => end == pos + src.len() && end <= final(dst).len(),
            Err(_) => true,
        },
))]
pub fn copy_into_slice(dst: &mut [u8], pos: usize, src: &[u8]) -> UsizeRes {
    let end = match pos.checked_add(src.len()) {
        Some(e) => e,
        None => return Err(ClaimSpecCoreError::SandboxBufferTooSmall),
    };
    if end > dst.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= src.len(),
            end == pos + src.len(),
            end <= dst.len(),
            dst.len() == old(dst).len(),
        decreases src.len() - i,
    ))]
    while i < src.len() {
        dst[pos + i] = src[i];
        i = i + 1usize;
    }
    Ok(end)
}

/// Format one AsciiDoc vault claim table row into `out`, returning exact bytes written.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_vault_claim_row_into(
    claim_id: &[u8; 32],
    f5: [&[u8]; 5],
    ct: Option<&[u8]>,
    ax: &[&[u8]],
    out: &mut [u8],
) -> UsizeRes {
    let mut p = copy_into_slice(out, 0usize, &VAULT_ROW_OPEN)?;
    let hex = encode_hex32_lower(claim_id);
    if out.len() < p || out.len() - p < 16usize {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= 16usize, p + 16usize <= out.len(),
        decreases 16usize - k,
    ))]
    while k < 16usize {
        out[p + k] = hex[k];
        k = k + 1usize;
    }
    p = p + 16usize;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_BT)?;
    p = copy_into_slice(out, p, f5[0])?;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_BT)?;
    p = copy_into_slice(out, p, f5[1])?;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_BT)?;
    let ct_slice = match ct {
        Some(s) => {
            if has_non_ascii_ws(s) {
                s
            } else {
                &VAULT_NONE_BYTES
            }
        }
        None => &VAULT_NONE_BYTES,
    };
    p = copy_into_slice(out, p, ct_slice)?;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_BT)?;
    p = copy_into_slice(out, p, f5[2])?;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_PL)?;
    p = copy_into_slice(out, p, f5[3])?;
    p = copy_into_slice(out, p, &VAULT_SEP_PL_BT)?;
    p = copy_into_slice(out, p, f5[4])?;
    p = copy_into_slice(out, p, &VAULT_SEP_BT_PL)?;
    if ax.len() == 0usize {
        p = copy_into_slice(out, p, &VAULT_NONE_BYTES)?;
    } else {
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= ax.len(), p <= out.len(),
            decreases ax.len() - i,
        ))]
        while i < ax.len() {
            if i > 0usize {
                p = copy_into_slice(out, p, &VAULT_AX_SEP)?;
            }
            p = copy_into_slice(out, p, ax[i])?;
            i = i + 1usize;
        }
    }
    if p >= out.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    out[p] = 0x0au8;
    Ok(p + 1usize)
}

/// Flattened statement AST op after Verus-verified `Nat` desugaring.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlatStmtOp {
    Nop,
    Sym(u8),
    DynConst(u8),
    DynStr(u8),
    Slot(u8),
    BVar(u64),
    NatLit(u64),
    App(u8),
    Bind(u8),
    AndN(u8),
}

/// Push one `FlatStmtOp` into `dst[pos]`, returning `pos + 1` or buffer error.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        match res {
            Ok(next) => next == pos + 1 && next <= final(dst).len(),
            Err(_) => true,
        },
))]
pub fn push_flat_op(dst: &mut [FlatStmtOp], pos: usize, op: FlatStmtOp) -> UsizeRes {
    if pos >= dst.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    dst[pos] = op;
    Ok(pos + 1usize)
}

/// Desugar `StmtAstOp` stream (expanding `Op::Nat(v)` -> `OfNat.ofNat Nat v (instOfNatNat v)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn expand_stmt_ops_core(src: &[StmtAstOp], dst: &mut [FlatStmtOp]) -> UsizeRes {
    let mut i: usize = 0usize;
    let mut p: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= src.len(), p <= dst.len(),
        decreases src.len() - i,
    ))]
    while i < src.len() {
        match src[i] {
            StmtAstOp::Nop => {}
            StmtAstOp::Sym(s) => {
                p = push_flat_op(dst, p, FlatStmtOp::Sym(s))?;
            }
            StmtAstOp::DynConst(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::DynConst(k))?;
            }
            StmtAstOp::DynStr(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::DynStr(k))?;
            }
            StmtAstOp::Slot(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::Slot(k))?;
            }
            StmtAstOp::BVar(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::BVar(k))?;
            }
            StmtAstOp::Nat(v) => {
                p = push_flat_op(
                    dst,
                    p,
                    FlatStmtOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_OF_NAT),
                )?;
                p = push_flat_op(
                    dst,
                    p,
                    FlatStmtOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_NAT),
                )?;
                p = push_flat_op(dst, p, FlatStmtOp::NatLit(v))?;
                p = push_flat_op(
                    dst,
                    p,
                    FlatStmtOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_INST_OF_NAT_NAT),
                )?;
                p = push_flat_op(dst, p, FlatStmtOp::NatLit(v))?;
                p = push_flat_op(dst, p, FlatStmtOp::App(1u8))?;
                p = push_flat_op(dst, p, FlatStmtOp::App(3u8))?;
            }
            StmtAstOp::App(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::App(k))?;
            }
            StmtAstOp::Bind(k) => {
                p = push_flat_op(dst, p, FlatStmtOp::Bind(k))?;
            }
            StmtAstOp::AndN(k) => {
                if k == 0u8 {
                    p = push_flat_op(
                        dst,
                        p,
                        FlatStmtOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_TRUE),
                    )?;
                } else if k > 1u8 {
                    p = push_flat_op(dst, p, FlatStmtOp::AndN(k))?;
                }
            }
        }
        i = i + 1usize;
    }
    Ok(p)
}

/// Push one `StmtAstOp` into `dst[pos]`, returning `pos + 1` or buffer error.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        match res {
            Ok(next) => next == pos + 1 && next <= final(dst).len(),
            Err(_) => true,
        },
))]
pub fn push_stmt_op(dst: &mut [StmtAstOp], pos: usize, op: StmtAstOp) -> UsizeRes {
    if pos >= dst.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    dst[pos] = op;
    Ok(pos + 1usize)
}

/// Emit `List.cons` / `List.nil` ops for `LinkedCallee` (`wrap_entry=false`) or `LinkEntry` (`wrap_entry=true`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn emit_sw_linked_list_ops(n: usize, wrap_entry: bool, out: &mut [StmtAstOp]) -> UsizeRes {
    if n > 255usize {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    let ty = if wrap_entry {
        crate::tcb_parsers::stmt_stage_core::SYM_LINK_ENTRY
    } else {
        crate::tcb_parsers::stmt_stage_core::SYM_LINKED_CALLEE
    };
    let mut p: usize = 0usize;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= 255usize, p <= out.len(),
        decreases n - i,
    ))]
    while i < n {
        p = push_stmt_op(
            out,
            p,
            StmtAstOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_LIST_CONS),
        )?;
        p = push_stmt_op(out, p, StmtAstOp::Sym(ty))?;
        if wrap_entry {
            p = push_stmt_op(
                out,
                p,
                StmtAstOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_LINKED_CALLEE_TO_ENTRY),
            )?;
            p = push_stmt_op(out, p, StmtAstOp::DynConst(i as u8))?;
            p = push_stmt_op(out, p, StmtAstOp::App(1u8))?;
        } else {
            p = push_stmt_op(out, p, StmtAstOp::DynConst(i as u8))?;
        }
        i = i + 1usize;
    }
    p = push_stmt_op(
        out,
        p,
        StmtAstOp::Sym(crate::tcb_parsers::stmt_stage_core::SYM_LIST_NIL),
    )?;
    p = push_stmt_op(out, p, StmtAstOp::Sym(ty))?;
    p = push_stmt_op(out, p, StmtAstOp::App(1u8))?;
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= n, p <= out.len(),
        decreases n - j,
    ))]
    while j < n {
        p = push_stmt_op(out, p, StmtAstOp::App(3u8))?;
        j = j + 1usize;
    }
    Ok(p)
}

/// Format `"{id}.bytes"`, `hex32(pb)`, and `"{id}.sound"` into a single stack buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_callee_bundle_names(
    id: &[u8],
    pb: &[u8; 32],
    out: &mut [u8; CALLEE_NAMES_BUF_CAP],
) -> CalleeNamesRes {
    let mut p = copy_into_slice(out, 0usize, id)?;
    p = copy_into_slice(out, p, &EXT_BYTES_SUFFIX)?;
    let e1 = p;
    let hex = encode_hex32_lower(pb);
    p = copy_into_slice(out, p, &hex)?;
    let e2 = p;
    p = copy_into_slice(out, p, id)?;
    p = copy_into_slice(out, p, &EXT_SOUND_SUFFIX)?;
    Ok([0usize, e1, e2, p])
}

/// Discrete argv element emitted by Verus-verified `build_sandbox_bwrap_argv`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SandboxArgAtom {
    Lit(&'static str),
    Buf(usize, usize),
    Path(u8),
}

/// Push one `SandboxArgAtom` into `dst[pos]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        match res {
            Ok(next) => next == pos + 1 && next <= final(dst).len(),
            Err(_) => true,
        },
))]
pub fn push_sbx_atom(dst: &mut [SandboxArgAtom], pos: usize, a: SandboxArgAtom) -> UsizeRes {
    if pos >= dst.len() {
        return Err(ClaimSpecCoreError::SandboxBufferTooSmall);
    }
    dst[pos] = a;
    Ok(pos + 1usize)
}

/// Format all discrete sandbox CLI strings into one 512-byte buffer (11 spans: `[0..=11]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn format_sandbox_cli_bundle_v2(
    mn: &[u8],
    sp: &crate::tcb_parsers::pcc_elf_cli_core::SandboxStagePlan,
    out: &mut [u8; SANDBOX_BUNDLE_V2_CAP],
) -> BundleV2Res {
    if validate_lean_identifier(mn).is_err() {
        return Err(ClaimSpecCoreError::SandboxInvalidModuleName);
    }
    // 0: "{mn}.lean"
    let mut p = copy_into_slice(out, 0usize, mn)?;
    p = copy_into_slice(out, p, &EXT_LEAN_BYTES)?;
    let e1 = p;
    // 1: "{mn}.olean"
    p = copy_into_slice(out, p, mn)?;
    p = copy_into_slice(out, p, &EXT_OLEAN_BYTES)?;
    let e2 = p;
    // 2: "/work/{mn}.olean"
    p = copy_into_slice(out, p, &WORK_SLASH_BYTES)?;
    p = copy_into_slice(out, p, mn)?;
    p = copy_into_slice(out, p, &EXT_OLEAN_BYTES)?;
    let e3 = p;
    // 3: "/in/{mn}.lean"
    p = copy_into_slice(out, p, &IN_SLASH_BYTES)?;
    p = copy_into_slice(out, p, mn)?;
    p = copy_into_slice(out, p, &EXT_LEAN_BYTES)?;
    let e4 = p;
    // 4: "--cpu={cpu}"
    p = copy_into_slice(out, p, &PRLIMIT_PREFIX_CPU)?;
    p = write_u64_dec_into(sp.cpu, out, p)?;
    let e5 = p;
    // 5: "--as={as_b}"
    p = copy_into_slice(out, p, &PRLIMIT_TOK_AS)?;
    p = write_u64_dec_into(sp.as_b, out, p)?;
    let e6 = p;
    // 6: "--fsize={s1_fsz}"
    p = copy_into_slice(out, p, &PRLIMIT_TOK_FSIZE)?;
    p = write_u64_dec_into(sp.s1_fsz, out, p)?;
    let e7 = p;
    // 7: "--fsize={s2_fsz}"
    p = copy_into_slice(out, p, &PRLIMIT_TOK_FSIZE)?;
    p = write_u64_dec_into(sp.s2_fsz, out, p)?;
    let e8 = p;
    // 8: "--nproc={nproc}"
    p = copy_into_slice(out, p, &PRLIMIT_TOK_NPROC)?;
    p = write_u64_dec_into(sp.nproc, out, p)?;
    let e9 = p;
    // 9: "{tmp_b}"
    p = write_u64_dec_into(sp.tmp_b, out, p)?;
    let e10 = p;
    // 10: "{out_b}"
    p = write_u64_dec_into(sp.out_b, out, p)?;
    Ok([0usize, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, p])
}

/// Build the complete discrete `bwrap` + `prlimit` + stage1/stage2 argv list in Verus-verified code.
/// Path slots: 0=cb, 1=wkd, 2=ind, 3=bd, 4=sr, 5=prlimit, 6=lean, 7=sh, 8=leanexport, 9=cat.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_sandbox_bwrap_argv(
    stage2: bool,
    has_base: bool,
    lp: &'static str,
    s2_script: &'static str,
    mn_len: usize,
    bo: &[usize; 12],
    out: &mut [SandboxArgAtom; SANDBOX_ARGV_CAP],
) -> UsizeRes {
    let mut p: usize = 0usize;
    let base: [&'static str; 13] = [
        "--unshare-all",
        "--unshare-user",
        "--disable-userns",
        "--assert-userns-disabled",
        "--cap-drop",
        "ALL",
        "--die-with-parent",
        "--new-session",
        "--seccomp",
        "0",
        "--ro-bind",
        "/nix/store",
        "/nix/store",
    ];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 13usize, p == i, p <= out.len(),
        decreases 13usize - i,
    ))]
    while i < 13usize {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit(base[i]))?;
        i = i + 1usize;
    }
    if has_base {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--ro-bind"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(0u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/base"))?;
    }
    if stage2 {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--ro-bind"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(1u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/work"))?;
    } else {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--bind"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(1u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/work"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--ro-bind"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(2u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/in"))?;
    }
    let mid: [&'static str; 5] = ["--proc", "/proc", "--dev", "/dev", "--size"];
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= 5usize, p <= out.len(),
        decreases 5usize - j,
    ))]
    while j < 5usize {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit(mid[j]))?;
        j = j + 1usize;
    }
    p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[9], bo[10]))?;
    let env: [&'static str; 12] = [
        "--tmpfs",
        "/tmp",
        "--chdir",
        "/work",
        "--setenv",
        "HOME",
        "/tmp",
        "--setenv",
        "TMPDIR",
        "/tmp",
        "--setenv",
        "LEAN_PATH",
    ];
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= 12usize, p <= out.len(),
        decreases 12usize - k,
    ))]
    while k < 12usize {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit(env[k]))?;
        k = k + 1usize;
    }
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit(lp))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--setenv"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("PATH"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Path(3u8))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--setenv"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("LEAN_SYSROOT"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Path(4u8))?;
    if stage2 {
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--size"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[10], bo[11]))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--tmpfs"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/out"))?;
    }
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Path(5u8))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[4], bo[5]))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[5], bo[6]))?;
    if stage2 {
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[7], bo[8]))?;
    } else {
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[6], bo[7]))?;
    }
    p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[8], bo[9]))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--nofile=256"))?;
    p = push_sbx_atom(out, p, SandboxArgAtom::Lit("--"))?;
    if stage2 {
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(7u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("-eu"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("-c"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit(s2_script))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("e"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(8u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(9u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(0usize, mn_len))?;
    } else {
        p = push_sbx_atom(out, p, SandboxArgAtom::Path(6u8))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("-j"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("1"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("-R"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("/in"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Lit("-o"))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[2], bo[3]))?;
        p = push_sbx_atom(out, p, SandboxArgAtom::Buf(bo[3], bo[4]))?;
    }
    Ok(p)
}

/// Verify all 5 Option B binding hex definitions in one Verus loop, returning `Err(idx)` on mismatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_binding_hex_5(acts: [&[u8]; 5], exps: [&[u8; 32]; 5]) -> BindHex5Res {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 5usize,
        decreases 5usize - i,
    ))]
    while i < 5usize {
        if crate::tcb_parsers::pcc_elf_cli_core::verify_binding_def_hex_match(acts[i], exps[i])
            .is_err()
        {
            return Err(i);
        }
        i = i + 1usize;
    }
    Ok(())
}

/// Verify Nanoda subprocess outcome given caller-parsed checked count (`Option<usize>`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_nanoda_parsed_outcome(
    ok: bool,
    exit_code: Option<i32>,
    parsed_count: Option<usize>,
    expected_decls: usize,
) -> UsizeRes {
    if !ok || exit_code != Some(0i32) {
        return Err(ClaimSpecCoreError::SandboxNanodaFailed);
    }
    match parsed_count {
        Some(n) => {
            if n == expected_decls && n > 0usize {
                Ok(n)
            } else {
                Err(ClaimSpecCoreError::SandboxNanodaFailed)
            }
        }
        None => Err(ClaimSpecCoreError::SandboxNanodaFailed),
    }
}

/// Compact stage exit classifier (`r_tag`: `0`=ok, `1`=quota_err, `2`=other_err).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn classify_bwrap_stage_packed(
    is_s2: bool,
    st_ok: bool,
    code: Option<i32>,
    r_tag: u8,
    diag: &[u8],
    b3: [u8; 32],
    bl: u64,
) -> StageExitRes {
    classify_bwrap_stage_outcome(
        is_s2,
        st_ok,
        code,
        r_tag == 1u8,
        r_tag == 2u8,
        r_tag == 0u8,
        diag,
        b3,
        bl,
    )
}

/// Decode 3 permitted axiom lower-hex pins into `[[u8; 32]; 3]` in Verus-verified code.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_axiom_pins_3(hex3: [&[u8]; 3]) -> [[u8; 32]; 3] {
    let mut out = [[0u8; 32]; 3];
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 3usize,
        decreases 3usize - i,
    ))]
    while i < 3usize {
        if let Ok(d) = crate::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(hex3[i]) {
            out[i] = d;
        }
        i = i + 1usize;
    }
    out
}

// ============================================================================
// 5. Compact Re-Export API Modules for `noble-pcc` Consumers (Zero `pub const`)
// ============================================================================

/// Public re-exports for `crates/noble-pcc/src/claim_registry.rs`.
pub mod claim_pub {
    pub use super::{
        ClaimKind, ClaimKindCounts, ClaimProvenance, CLAIM_RECORD_DOMAIN,
        E_CLAIM_ASSUMPTION_MISMATCH, E_CLAIM_CYCLE_DETECTED, E_CLAIM_ID_MISMATCH,
        E_CLAIM_METADATA_MISMATCH, E_CLAIM_MISSING_BYTE_REFINEMENT,
        E_CLAIM_MISSING_COMPOSITION_THEOREM, E_CLAIM_MISSING_DEPENDENCY,
        E_CLAIM_MISSING_SOURCE_PROPERTY,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/claim_registry.rs`.
pub mod claim_api {
    pub use super::{
        accumulate_claim_kind_count_saturating as acc_kind, claim_kind_section_header as kind_hdr,
        compute_claim_id_from_slices as hash_claim, filter_claim_ids4 as flt_rec,
        format_vault_claim_row_into as fmt_row,
        step_claim_join_ids4 as validate_claim_registry_join_pair, vault_claim_row_len as row_len,
        verify_claim_dep_edge as v_dep, verify_claim_dfs_visit as v_dfs,
        verify_claim_join_candidates_nonempty as v_nonempty,
        verify_claim_registration_packed as v_reg, ClaimJoinPairStep as JStep,
        ClaimJoinScanState as JScan, ClaimSpecCoreError as Cce,
        VerifiedClaimRegistryWitness as Crw,
    };
}

/// Public re-exports for `crates/noble-pcc/src/release/spec_manifest.rs`.
pub mod spec_pub {
    pub use super::{
        E_MANIFEST_DIGEST_MISMATCH, E_MANIFEST_DUPLICATE_JSON_KEY, E_MANIFEST_INVALID_HEX,
        E_MANIFEST_INVALID_JSON, E_MANIFEST_SCHEMA_MISMATCH, E_MANIFEST_SIGNATURE_INVALID,
        E_MANIFEST_SIGNATURE_KIND_MISMATCH, E_MANIFEST_SW_IMPORT_DUPLICATE,
        E_MANIFEST_SW_IMPORT_UNRESOLVED, E_MANIFEST_TOO_MANY_SW_IMPORTS,
        E_MANIFEST_UNKNOWN_JSON_FIELD, MAX_MANIFEST_SW_IMPORTS,
        SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN, SPEC_PROFILE_MANIFEST_SCHEMA,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/spec_manifest.rs`.
pub mod spec_api {
    pub use super::{
        classify_manifest_lms_error_code as cls_lms_err,
        compute_spec_profile_manifest_blake3_sorted as hash_sorted,
        verify_spec_manifest_resolved_core as v_manifest, ClaimSpecCoreError as Sce,
        VerifiedSpecManifestWitness as Smw,
    };
}

/// Public re-exports for `crates/noble-pcc/src/release/base_olean_stage.rs`.
pub mod stage_pub {
    pub use super::BaseOleanStageSource;
    pub use crate::tcb_parsers::stmt_stage_core::{
        BASE_OLEAN_MANIFEST_DIGEST_DOMAIN, BASE_OLEAN_MANIFEST_FILE, BASE_OLEAN_MANIFEST_SCHEMA,
        BASE_OLEAN_MANIFEST_SCHEMA_V2, BASE_OLEAN_STAGE_KEY_DOMAIN, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
        PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
        PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/base_olean_stage.rs`.
pub mod stage_api {
    pub use super::{
        resolve_prebuilt_candidate_tag as pre_tag, should_upgrade_v1_manifest as should_up_v1,
        verify_stage_cold_build_from_slices as v_cold_slices,
        verify_stage_compile_subprocess as v_comp, verify_stage_dir_entry_names as v_dir_ents,
        verify_stage_dir_flag as v_dir, verify_stage_lstat_non_symlink as v_nosym,
        verify_stage_one_hash_match as v_hmatch, verify_stage_read_bytes_bound as v_rlen,
        verify_stage_regular_file_bounds as v_reg_f, ClaimSpecCoreError as Cce,
        CoreBaseOleanStageMode, E_OPTB_BASE_STAGE_COMPILE_FAILED as E_CF,
        E_OPTB_BASE_STAGE_INVALID_ENTRY as E_IE, E_OPTB_BASE_STAGE_IO as E_IO,
        E_OPTB_BASE_STAGE_MANIFEST_INVALID as E_MI, E_OPTB_BASE_STAGE_MISSING as E_MS,
        E_OPTB_BASE_STAGE_SOURCE_MISSING as E_SM, PREBUILT_CANDIDATE_KEY_DIR as PRE_KEY,
        PREBUILT_CANDIDATE_ROOT_DIR as PRE_ROOT, STAGE_DEFAULT_COMPILE_TIMEOUT_MS as COMP_MS,
        STAGE_RW_DIR_MODE as RW_DM, STAGE_RW_FILE_MODE as RW_FM,
    };
    pub use crate::tcb_parsers::stmt_stage_core::{
        audit_stage_file_metadata, closure_pinned_source_blake3_by_tag as pin_b3,
        compute_base_olean_stage_cache_key_nostd as key_nostd,
        encode_base_olean_manifest_v2_json as enc_v2, map_stage_meta_err as map_me,
        parse_and_verify_base_olean_manifest_json as parse_man,
        validate_closure_module_names as v_mod_nms, StmtStageCoreError as Sce,
        BASE_OLEAN_MANIFEST_FILE as MF, STAGE_BASE_DEFS_MODULES as NBD_MODS,
        STAGE_BASE_DEFS_WAVES as NBD_WAVES, STAGE_FILE_MODE_SEALED as FM_SEAL,
        STAGE_MANIFEST_JSON_BUF_CAP as MAN_CAP, STAGE_MAX_MANIFEST_BYTES as MAX_MAN,
        STAGE_MAX_OLEAN_BYTES as MAX_OL, STAGE_RFC8439_MODULES as RFC_MODS,
        STAGE_RFC8439_WAVES as RFC_WAVES, STAGE_STORE_WORLD_MODULES as SW_MODS,
        STAGE_STORE_WORLD_WAVES as SW_WAVES,
    };
}

/// Public re-exports for `crates/noble-pcc/src/release/option_b_stmt_builder.rs`.
pub mod stmt_pub {
    pub use super::ArtifactByteListLayout;
    pub use crate::tcb_parsers::stmt_stage_core::{
        E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED, E_OPTB_UNSUPPORTED_CALLEE_KIND,
        E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/option_b_stmt_builder.rs`.
pub mod stmt_api {
    pub use super::{
        emit_sw_linked_list_ops as e_ltab, format_behavioral_spec_def_name as fmt_bspec,
        verify_linked_callee_plan_and_emit as v_callee_emit,
        verify_stmt_builder_packed as v_stmt_p, ClaimSpecCoreError as Cce,
        VerifiedStmtBuilderWitness as Sbw, STMT_DEPTH_SPEC_VERIFIED as DEPTH_SV,
    };
    pub use crate::tcb_parsers::stmt_stage_core::{
        emit_k1_sound_companion_ops as e_k1, emit_sw_entry_pre_ops as e_pre,
        emit_sw_nonvacuous_companion_ops as e_nv, emit_sw_pcc_sound_stmt_ops as e_snd,
        emit_sw_prog_eq_companion_ops as e_peq, emit_sw_prog_ops as e_prg,
        emit_sw_stmt_binop_ops as e_bin, emit_sw_stmt_call_ops as e_cl,
        emit_sw_stmt_ctrl_ops as e_ctl, emit_sw_stmt_load_ops as e_ld,
        emit_sw_stmt_store_ops as e_st, map_optb_stmt_core_error as map_se, stmt_sym_str as ssym,
        validate_option_b_theorem_shape, CoreOptionBTheoremShape as Sh, StmtAstOp as Op,
        StmtStageCoreError as Sce, AST_BIND_EXISTS, AST_BIND_LET, STMT_MAX_AST_OPS as OPS_CAP,
        SYM_AND, SYM_EXISTS, SYM_INST_OF_NAT_NAT, SYM_NAT, SYM_OF_NAT, SYM_TRUE,
    };
}

/// Public re-exports for `crates/noble-pcc/src/release/option_b_sandbox.rs`.
pub mod sbx_pub {
    pub use crate::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
    pub use crate::tcb_parsers::pcc_elf_cli_core::optb_api::*;
    pub use crate::tcb_parsers::pcc_elf_cli_core::{
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH_STR as E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
        E_OPTB_SPEC_BINDING_DISCONNECTED_STR as E_OPTB_SPEC_BINDING_DISCONNECTED,
        E_OPTB_SPEC_VERIFICATION_REQUIRED_STR as E_OPTB_SPEC_VERIFICATION_REQUIRED,
        E_OPTB_UNBOUND_NONBASE_CONST_STR as E_OPTB_UNBOUND_NONBASE_CONST,
    };
}

/// Compact internal re-export module for `crates/noble-pcc/src/release/option_b_sandbox.rs`.
pub mod sbx_api {
    pub use super::{
        build_sandbox_bwrap_argv as bld_argv, classify_behavioral_spec_decl_action as cls_bspec,
        classify_bwrap_stage_packed as cls_stg_p, con_ron_jobs_flag_str as jobs_flag,
        decode_axiom_pins_3 as dec_ax3, format_sandbox_cli_bundle_v2 as fmt_bndl2,
        preflight_needs_source_slice as pre_has_sl, preflight_reject_prefix as pre_pfx,
        verify_con_ron_count_exact as v_cr_cnt, verify_con_ron_pin_match as v_cr_pin,
        verify_nanoda_parsed_outcome as v_nanoda_p, verify_optb_export_summary_witness as v_esum,
        verify_sealed_unix_dev_ino as v_devino, verify_stream_chunk_quota as v_squota,
        BehavioralSpecAction as BAct, ClaimSpecCoreError as Cce, SandboxArgAtom as SAtom,
        StageExitDecision as SDec, VerifiedStmtBuilderWitness as Sbw,
        OPTB_SANDBOX_DIR_MODE_RO as S_DM, OPTB_SANDBOX_FILE_MODE_RO as S_FM,
        OPTB_SANDBOX_MAX_REMOVE_DEPTH as RM_MAX, OPTB_SANDBOX_STREAM_BUF_BYTES as STRM_BUF,
        SANDBOX_ARGV_CAP as ARGV_CAP, SANDBOX_BUNDLE_V2_CAP as BNDL2_CAP,
    };
    pub use crate::tcb_parsers::pcc_elf_cli_core::optb_codes::*;
}
