#![forbid(unsafe_code)]
//! One-command CLI handlers for `noble ucm test`, `noble ucm prove`, `noble ucm gc`, and
//! `noble ucm compile`.
//!
//! Strictly outside Noble's TCB (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards, ZERO panics/unwraps).
//!
//! Honest boundary:
//! - `noble ucm test` deterministically evaluates a stored `NFD1` `StoreWorldSsaProgram` over
//!   zero memory regions with exact arity checking, pinned host-AST `checker_id`/`isa_tag`, and
//!   O(1) `NPC1` `PureTest` cache lookup + atomic root updates.
//! - `noble ucm prove` ingests a `.npkg` v3 + `NLD1` proof artifact into the `NPC1` proof cache
//!   and atomically updates `TermBinding.npkg_v3_blob` across all sibling aliases sharing
//!   `dag_root` under the canonical 4-lock hierarchy (`StoreWriteBarrier` -> `WorldStoreLock` ->
//!   `ProofCacheRootLock` -> `UcmBranchHeadLock`). In structural mode it records a
//!   `StructuralUnadmitted` Pareto candidate; with `--admit-policy` + `--lms-pubkey` +
//!   `--base-ndjson`, it runs live `#![no_std]` `NoStdLeanKernel` CIC replay + ProductionRelease
//!   LMS signature verification via Gate 17 (`verify_npkg_v3_embed_admitted`) and promotes to
//!   `ProofAdmitted` (while `NPC1` and Pareto metrics remain caller-supplied metadata).
//! - `noble ucm gc` runs unified fail-closed store GC across `world_root.hex`, `ucm-branches/`,
//!   `ucm-proof-cache.root`, and `LocalOfflineStore` roots with optional `--keep-last <N>`
//!   compaction and strictly read-only `--dry-run`.
//! - `noble ucm compile` lowers a stored `NFD1` term via untrusted `noble-lower` x86-64 regalloc
//!   and atomically writes raw `.text` bytes without admitting them for execution.
//! - All four commands ALWAYS report `"execution_admitted": false`. Live OS RX sealing remains
//!   strictly gated by typed Gate 17 `.npkg` v3 admission (`SpecHandle` /
//!   `AdmittedStoreWorldRuntime`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_lower::flat_eval::eval_store_world_ast_flat_regions;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    cic_verify_v3_ast_ops_stack, wc_v3_sym_binding, MAX_KL_SYMS, MAX_V3_OPS,
};
use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::extract_v3_sig_hex_span_core;
use noble_pcc_elf_core::tcb_parsers::witness_verify_core::{
    parse_v3_admission_policy_json, V3AstOp, V3PolicySymEntry,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::core::{Blake3Hex32, CoreError, MAX_BUNDLE_BYTES};
use noble_store_core::flat_dag_store::get_store_world_prog_dag;
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, ReadRegularFileError,
};
use noble_store_core::local_disk::{
    read_proof_cache_root_file, write_file_atomic_nofollow, AtomicWorldRootRef, GcExecutionMode,
    GcReport, LocalOfflineStore, ProofCacheRootLock, ShardedDiskBlobStore, StoreWriteBarrier,
    UcmBranchHeadLock, UcmBranchName, UcmGcHistoryPolicy, WorldStoreLock,
    E_GC_INVALID_HISTORY_LIMIT, MAX_UCM_GC_HISTORY_DEPTH,
};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, insert_pareto_candidate_unadmitted,
    load_world_root, AdmittedParetoCandidate, ParetoCandidate, ParetoCandidateMetrics,
    WorldRootCommitInput, WorldRootSnapshot, E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
    E_MERKLE_WORLD_BLOB_NOT_FOUND, E_MERKLE_WORLD_CORRUPT_PARETO, E_MERKLE_WORLD_EQUIV_CONFLICT,
    E_MERKLE_WORLD_INVALID_BITMAP, E_MERKLE_WORLD_INVALID_CANDIDATE,
    E_MERKLE_WORLD_INVALID_GENERATION, E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH,
    E_MERKLE_WORLD_KEY_MISMATCH, E_MERKLE_WORLD_KIND, E_MERKLE_WORLD_LIMIT_EXCEEDED,
    E_MERKLE_WORLD_MAGIC, E_MERKLE_WORLD_MAX_DEPTH, E_MERKLE_WORLD_MVCC_DIVERGED,
    E_MERKLE_WORLD_MVCC_DOWNGRADE, E_MERKLE_WORLD_TRAILING_BYTES, E_MERKLE_WORLD_TRUNCATED,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE, MAX_PARETO_CT_LEVEL,
};
use noble_store_core::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, E_UCM_GENERATION_REGRESSION,
};
use noble_store_core::ucm_proof_cache::{
    get_proof_cache_entry, put_proof_cache_entry, validate_cache_isa_tag, validate_checker_id,
    ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload, E_NPC1_INVALID_NLD1,
    E_NPC1_INVALID_NPKG, E_NPC1_KEY_MISMATCH,
};
use noble_store_core::ucm_propagate::normalize_pareto_isa_tag;
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, ReleaseKeyCustodyProfile,
    E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature, LMS_PUBKEY_BYTES};
use noble_verify_ext::flat_ssa_dag::DagDigest;
use serde_json::json;

use crate::nfd1_view::{render_store_world_prog_view, DagViewStyle};
use crate::self_dogfood_gate::MAX_EVAL_FOR_ITERS;
use crate::ucm_cache_cli::map_npc1_store_err;
use crate::ucm_cli::{
    assign_once_path, assign_once_str, derive_view_fn_name, emit_ucm_report, load_branch_snapshot,
    map_flat_err, map_lock_acquire_err, parse_bool_strict, parse_branch_opt, parse_optional_hex32,
    parse_u64_strict, read_branch_head_if_present, require_path_opt, require_str_opt,
    resolve_term_selector, ucm_usage_err, BranchName, UcmCliError, UcmOutputFormat,
    E_NUCM_AMBIGUOUS_HASH, E_NUCM_BRANCH_CAS_MISMATCH, E_NUCM_IO, E_NUCM_STORE,
};
use crate::ucm_propagate_cli::E_WORLD_ROOT_CAS_MISMATCH;

/// Frozen JSON schema identifier for `noble ucm test`.
pub const UCM_TEST_SCHEMA_V1: &str = "noble.ucm-test.v1";

/// Frozen JSON schema identifier for `noble ucm prove`.
pub const UCM_PROVE_SCHEMA_V1: &str = "noble.ucm-prove.v1";

/// Frozen JSON schema identifier for `noble ucm gc`.
pub const UCM_GC_SCHEMA_V1: &str = "noble.ucm-gc.v1";

/// Frozen JSON schema identifier for `noble ucm compile`.
pub const UCM_COMPILE_SCHEMA_V1: &str = "noble.ucm-compile.v1";

/// Target ISA tag emitted by direct `noble ucm compile` (`noble-lower` x86-64 regalloc backend).
pub const UCM_COMPILE_ISA_X86_64_REGALLOC: &str = "x86_64-regalloc";

/// Honest boundary admission note emitted by `noble ucm compile`.
pub const UCM_COMPILE_ADMISSION_NOTE: &str =
    "Untrusted noble-lower output; requires Gate 17 .npkg v3 admission before execution.";

/// Honest boundary admission note emitted by `noble ucm prove` in live LMS Gate 17 admission mode.
pub const UCM_PROVE_LIVE_ADMISSION_NOTE: &str = "\
Live #![no_std] NoStdLeanKernel CIC replay and ProductionRelease LMS signature verified the \
.npkg v3 and promoted it to ProofAdmitted in the Pareto frontier; NPC1 metadata \
(nanoda_stack_bytes, con_ron_verified, leanchecker_verified) and Pareto metrics (step_bound, \
ct_level) remain caller-supplied metadata, and live OS RX sealing remains strictly gated by \
SpecHandle / AdmittedStoreWorldRuntime (execution_admitted=false).";

/// Honest boundary admission note emitted by `noble ucm prove` in keyless BLAKE3 pin live Gate 17
/// admission mode.
pub const UCM_PROVE_KEYLESS_ADMISSION_NOTE: &str = "\
Live #![no_std] NoStdLeanKernel CIC replay and exact keyless BLAKE3 exec_text+artifact pins \
verified the .npkg v3 and promoted it to ProofAdmitted in the Pareto frontier (zero signature key \
ceremony; caller-supplied metadata in NPC1/Pareto remains informational, and live OS RX sealing \
remains strictly gated by SpecHandle / AdmittedStoreWorldRuntime (execution_admitted=false)).";

/// Pinned `checker_id` recorded by `noble ucm test`.
pub const DEFAULT_UCM_TEST_CHECKER_ID: &str = "noble-ucm-flat-eval/v1";

/// Pinned canonical ISA tag recorded by `noble ucm test`.
pub const DEFAULT_UCM_TEST_ISA: &str = "x86_64-baseline";

/// Default `checker_id` recorded by `noble ucm prove` when `--checker-id` is omitted.
pub const DEFAULT_UCM_PROVE_CHECKER_ID: &str = "noble-pcc/4.35";

/// Domain separator for deterministic `noble ucm test` input digests.
pub const UCM_TEST_INPUT_DOMAIN: &[u8] = b"noble-ucm-test-inputs/v1\0";

/// Domain separator for deterministic `noble ucm test` output digests.
pub const UCM_TEST_OUTPUT_DOMAIN: &[u8] = b"noble-ucm-test-output/v1\0";

/// Domain-separated sentinel `spec_id` keying `NPC1` `PureTest` entries independently of mutable
/// `TermBinding.spec_id` or alias sort order.
pub const UCM_PURE_TEST_SPEC_DOMAIN: &[u8] = b"noble-ucm-pure-test-spec/v1\0";

/// Maximum scalar u64 arguments accepted by `noble ucm test --args`.
pub const MAX_UCM_TEST_ARGS: usize = 6;

/// Honest boundary admission note emitted by `noble ucm prove`.
pub const UCM_PROVE_ADMISSION_NOTE: &str = "\
Structural .npkg v3 and NLD1 wire verification, NPC1 cache ingestion, and StructuralUnadmitted \
Pareto indexing only; .npkg v3 binding is verified structurally by frozen spec_id/abi_id/isa/nld1 \
(not dag_root-to-code semantic refinement), and kernel verification flags are recorded as \
caller-supplied NPC1 metadata pending live Gate 17 replay (execution_admitted=false). Executable \
RX sealing remains strictly gated by typed Gate 17 .npkg v3 admission.";

/// Fail-closed error code: `noble ucm test` AST evaluation trapped or required memory regions.
pub const E_NUCM_TEST_EVAL_FAILED: &str = "E_NUCM_TEST_EVAL_FAILED";

/// Fail-closed error code: term lacks frozen `spec_id`, sibling aliases conflict, or `--spec-id`
/// conflicts with term `binding.spec_id` / `.npkg` v3 header.
pub const E_NUCM_PROVE_SPEC_MISMATCH: &str = "E_NUCM_PROVE_SPEC_MISMATCH";

/// Fail-closed error code: `--abi-id` conflicts with `.npkg` v3 container `abi_id`.
pub const E_NUCM_PROVE_ABI_MISMATCH: &str = "E_NUCM_PROVE_ABI_MISMATCH";

/// Fail-closed error code: symlink rejected while reading `--npkg` or `--proof-nld1`.
pub const E_NUCM_PROVE_SYMLINK: &str = "E_NUCM_PROVE_SYMLINK";

/// Fail-closed error code: `--admit-policy` JSON or `--lms-pubkey` / `--base-ndjson` invalid.
pub const E_NUCM_PROVE_POLICY_INVALID: &str = "E_NUCM_PROVE_POLICY_INVALID";

/// Fail-closed error code: `noble ucm compile` failed projecting or lowering an NFD1 term.
pub const E_NUCM_COMPILE_FAILED: &str = "E_NUCM_COMPILE_FAILED";

const MAX_ADMIT_POLICY_BYTES: usize = 1_048_576;
const MAX_LMS_PUBKEY_FILE_BYTES: usize = 4096;
const MAX_PROVE_BASE_NDJSON_BYTES: usize = 64 * 1024 * 1024;

const LIVE_ADMIT_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

const UCM_TEST_USAGE: &str = "\
usage: noble ucm test <path|#hash> --store <dir> [--args <u64,...>] \
[--branch main] [--no-cache] [--json]";

const UCM_PROVE_USAGE: &str = "\
usage: noble ucm prove <path|#hash> --store <dir> --npkg <file.npkg> \
--proof-nld1 <file.nld1> --isa <isa> --step-bound <N> --stack-bytes <B> \
--nanoda-stack <B> --con-ron-verified <bool> --leanchecker-verified <bool> \
[--checker-id <id>] [--spec-id <hex64>] [--abi-id <hex64>] [--ct <0..2>] \
[--admit-policy <policy.json> (--lms-pubkey <pubkey.bin|hex> | --keyless-exec-blake3 <hex64> --keyless-artifact-blake3 <hex64>) --base-ndjson <base.ndjson>] \
[--branch main] [--json]";

const UCM_GC_USAGE: &str =
    "usage: noble ucm gc --store <dir> [--keep-last <N>] [--dry-run] [--json]";

const UCM_COMPILE_USAGE: &str =
    "usage: noble ucm compile <path|#hash> --store <dir> --out <out.bin> [--branch main] [--json]";

const TEST_VALUE_FLAGS: &[&str] = &["--store", "--args", "--branch"];

const PROVE_VALUE_FLAGS: &[&str] = &[
    "--store",
    "--npkg",
    "--proof-nld1",
    "--isa",
    "--step-bound",
    "--stack-bytes",
    "--nanoda-stack",
    "--con-ron-verified",
    "--leanchecker-verified",
    "--checker-id",
    "--spec-id",
    "--abi-id",
    "--ct",
    "--admit-policy",
    "--lms-pubkey",
    "--keyless-exec-blake3",
    "--keyless-artifact-blake3",
    "--base-ndjson",
    "--branch",
];

const GC_VALUE_FLAGS: &[&str] = &["--store", "--keep-last"];

const COMPILE_VALUE_FLAGS: &[&str] = &["--store", "--out", "--branch"];

// ---------------------------------------------------------------------------
// Shared strict flag helpers, symlink-safe I/O, and error mapping
// ---------------------------------------------------------------------------

fn reject_flag_like_value(val: &str, flag: &str, cmd: &str) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    if val.starts_with('-') {
        return Err(ucm_usage_err(format!(
            "{flag} received flag-like value `{val}` for `{cmd}`"
        )));
    }
    Ok(())
}

struct FlagScanSpec<'a> {
    cmd: &'a str,
    usage: &'a str,
    value_flags: &'a [&'a str],
    bool_flags: &'a [&'a str],
    max_positionals: usize,
}

struct FlagScanResult {
    positionals: Vec<String>,
    format: UcmOutputFormat,
}

fn scan_cli_flags(
    args: &[String],
    spec: &FlagScanSpec<'_>,
    mut on_value: impl FnMut(&str, &str) -> Result<(), UcmCliError>,
    mut on_bool: impl FnMut(&str) -> Result<(), UcmCliError>,
) -> Result<Option<FlagScanResult>, UcmCliError> {
    let mut positionals: Vec<String> = Vec::new();
    let mut json_seen = false;
    let mut format = UcmOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{}", spec.usage);
                return Ok(None);
            }
            "--json" => {
                if json_seen {
                    return Err(ucm_usage_err(format!(
                        "duplicate --json for `{}`",
                        spec.cmd
                    )));
                }
                json_seen = true;
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            flag if spec.bool_flags.contains(&flag) => {
                on_bool(flag)?;
                i = i.saturating_add(1);
            }
            flag if spec.value_flags.contains(&flag) => {
                let val = args.get(i.saturating_add(1)).ok_or_else(|| {
                    ucm_usage_err(format!("{flag} requires a value for `{}`", spec.cmd))
                })?;
                on_value(flag, val)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    if spec.value_flags.contains(&flag) {
                        on_value(flag, val)?;
                        i = i.saturating_add(1);
                        continue;
                    }
                }
                if other.starts_with('-') {
                    return Err(ucm_usage_err(format!(
                        "unknown flag `{other}` for `{}`",
                        spec.cmd
                    )));
                }
                if other.is_empty() || positionals.len() >= spec.max_positionals {
                    return Err(ucm_usage_err(spec.usage));
                }
                positionals.push(other.to_string());
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(FlagScanResult {
        positionals,
        format,
    }))
}

fn parse_test_args_csv(raw: &str) -> Result<Vec<u64>, UcmCliError> {
    let mut out: Vec<u64> = Vec::with_capacity(MAX_UCM_TEST_ARGS);
    for part in raw.split(',') {
        if part.is_empty() {
            return Err(ucm_usage_err(format!(
                "invalid --args `{raw}`: empty element in CSV"
            )));
        }
        if out.len() >= MAX_UCM_TEST_ARGS {
            return Err(ucm_usage_err(format!(
                "invalid --args `{raw}`: at most {MAX_UCM_TEST_ARGS} u64 arguments are supported"
            )));
        }
        out.push(parse_u64_strict(part, "--args")?);
    }
    Ok(out)
}

const MERKLE_WORLD_ERROR_CODES: &[&str] = &[
    E_MERKLE_WORLD_MAGIC,
    E_MERKLE_WORLD_KIND,
    E_MERKLE_WORLD_TRUNCATED,
    E_MERKLE_WORLD_TRAILING_BYTES,
    E_MERKLE_WORLD_BLOB_NOT_FOUND,
    E_MERKLE_WORLD_MAX_DEPTH,
    E_MERKLE_WORLD_INVALID_BITMAP,
    E_MERKLE_WORLD_INVALID_CANDIDATE,
    E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_KEY_MISMATCH,
    E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_MVCC_DIVERGED,
    E_MERKLE_WORLD_LIMIT_EXCEEDED,
    E_MERKLE_WORLD_CORRUPT_PARETO,
    E_MERKLE_WORLD_EQUIV_CONFLICT,
    E_MERKLE_WORLD_INVALID_PATH,
    E_MERKLE_WORLD_INVALID_NPKG,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
];

fn map_prove_test_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        if let Some(&code) = MERKLE_WORLD_ERROR_CODES
            .iter()
            .find(|&&code| msg.starts_with(code))
        {
            return UcmCliError::fail(code, msg.clone());
        }
    }
    map_npc1_store_err(err)
}

fn verify_and_open_existing_stores(
    store_dir: &Path,
) -> Result<(PathBuf, LocalOfflineStore, ShardedDiskBlobStore), UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    verify_existing_dir_no_symlinks(&resolved).map_err(|e| {
        UcmCliError::fail(E_NUCM_STORE, format!("store dir missing or invalid: {e}"))
    })?;
    let ucm_store = LocalOfflineStore::open_existing(resolved.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let sharded = ShardedDiskBlobStore::open_existing(resolved.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    Ok((resolved, ucm_store, sharded))
}

fn is_symlink_core_err(err: &CoreError) -> bool {
    match err {
        CoreError::Transport(inner) => inner.starts_with("symlink "),
        CoreError::InvalidDigest(_)
        | CoreError::InvalidAuthor(_)
        | CoreError::InvalidDocKey(_)
        | CoreError::BundleTooLarge { actual: _, max: _ }
        | CoreError::ArtifactTooLarge { actual: _, max: _ }
        | CoreError::WitnessTooLarge { actual: _, max: _ }
        | CoreError::DuplicateJsonKey(_)
        | CoreError::MalformedJson(_)
        | CoreError::InvalidArtifactHex(_)
        | CoreError::ArtifactHashMismatch {
            expected: _,
            actual: _,
        }
        | CoreError::BundleHashMismatch {
            expected: _,
            actual: _,
        }
        | CoreError::AdmissionViolation {
            code: _,
            message: _,
        }
        | CoreError::EligibilityRejected(_)
        | CoreError::LayoutValidationFailed {
            code: _,
            message: _,
        }
        | CoreError::Verifier(_) => false,
    }
}

fn read_input_file_nofollow(
    path: &Path,
    max_bytes: usize,
    label: &str,
) -> Result<Vec<u8>, UcmCliError> {
    let resolved = resolve_out_dir_path(path)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid path for {label}: {e}")))?;
    reject_symlink_in_path(&resolved, false).map_err(|e| {
        let code = if is_symlink_core_err(&e) {
            E_NUCM_PROVE_SYMLINK
        } else {
            E_NUCM_IO
        };
        UcmCliError::fail(code, format!("symlink check failed for {label}: {e}"))
    })?;
    read_regular_file_nofollow(&resolved, max_bytes).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => UcmCliError::fail(
            E_NUCM_PROVE_SYMLINK,
            format!("symlink rejected for {label}: {msg}"),
        ),
        ReadRegularFileError::Other => UcmCliError::fail(
            E_NUCM_IO,
            format!(
                "failed reading regular {label} `{}` within {max_bytes} bytes",
                path.display()
            ),
        ),
    })
}

fn compute_test_input_digest(args: &[u64]) -> Result<Blake3Hex32, UcmCliError> {
    let len_u32 = u32::try_from(args.len())
        .map_err(|_| ucm_usage_err("too many --args for u32 length prefix"))?;
    let cap = UCM_TEST_INPUT_DOMAIN
        .len()
        .saturating_add(4)
        .saturating_add(args.len().saturating_mul(8));
    let mut buf = Vec::with_capacity(cap);
    buf.extend_from_slice(UCM_TEST_INPUT_DOMAIN);
    buf.extend_from_slice(&len_u32.to_le_bytes());
    for &arg in args {
        buf.extend_from_slice(&arg.to_le_bytes());
    }
    Ok(Blake3Hex32::of_bytes(&buf))
}

fn compute_test_output_digest(ret_val: u64) -> Blake3Hex32 {
    let mut buf = Vec::with_capacity(UCM_TEST_OUTPUT_DOMAIN.len().saturating_add(8));
    buf.extend_from_slice(UCM_TEST_OUTPUT_DOMAIN);
    buf.extend_from_slice(&ret_val.to_le_bytes());
    Blake3Hex32::of_bytes(&buf)
}

// ---------------------------------------------------------------------------
// 1. `noble ucm test`
// ---------------------------------------------------------------------------

struct TestCliArgs {
    selector: String,
    store_dir: PathBuf,
    args: Option<Vec<u64>>,
    branch: BranchName,
    no_cache: bool,
    format: UcmOutputFormat,
}

struct TestFlagAcc {
    store: Option<PathBuf>,
    args_csv: Option<String>,
    branch: Option<String>,
}

fn assign_test_flag(
    acc: &mut TestFlagAcc,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    reject_flag_like_value(val, flag, cmd)?;
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--args" => assign_once_str(&mut acc.args_csv, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn finish_test_cli_args(
    mut positionals: Vec<String>,
    acc: TestFlagAcc,
    no_cache: bool,
    format: UcmOutputFormat,
) -> Result<TestCliArgs, UcmCliError> {
    let cmd = "noble ucm test";
    if positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_TEST_USAGE));
    }
    let store_dir = require_path_opt(&acc.store, "--store <dir>", cmd)?;
    let args = match acc.args_csv.as_deref() {
        Some(csv) => Some(parse_test_args_csv(csv)?),
        None => None,
    };
    let branch = parse_branch_opt(acc.branch.as_deref())?;
    Ok(TestCliArgs {
        selector: positionals.remove(0),
        store_dir,
        args,
        branch,
        no_cache,
        format,
    })
}

fn parse_test_cli_args(args: &[String]) -> Result<Option<TestCliArgs>, UcmCliError> {
    let cmd = "noble ucm test";
    let mut acc = TestFlagAcc {
        store: None,
        args_csv: None,
        branch: None,
    };
    let mut no_cache = false;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_TEST_USAGE,
        value_flags: TEST_VALUE_FLAGS,
        bool_flags: &["--no-cache"],
        max_positionals: 2,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| assign_test_flag(&mut acc, flag, val, cmd),
        |flag| match flag {
            "--no-cache" => {
                if no_cache {
                    return Err(ucm_usage_err(format!("duplicate --no-cache for `{cmd}`")));
                }
                no_cache = true;
                Ok(())
            }
            other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
        },
    )?
    else {
        return Ok(None);
    };
    Ok(Some(finish_test_cli_args(
        scanned.positionals,
        acc,
        no_cache,
        scanned.format,
    )?))
}

fn resolve_exact_arity_args(
    supplied: Option<&[u64]>,
    expected_arity: usize,
    term_path: &str,
) -> Result<Vec<u64>, UcmCliError> {
    match supplied {
        Some(args) => {
            if args.len() != expected_arity {
                return Err(ucm_usage_err(format!(
                    "--args provided {} value(s) but term `{term_path}` requires exact arity \
                     {expected_arity}",
                    args.len()
                )));
            }
            Ok(args.to_vec())
        }
        None => {
            if expected_arity == 0 {
                Ok(Vec::new())
            } else {
                Err(ucm_usage_err(format!(
                    "missing required `--args` for term `{term_path}` (exact arity \
                     {expected_arity}; zero-padding is disabled)"
                )))
            }
        }
    }
}

struct TestRunOutcome {
    output_digest: Blake3Hex32,
    return_value: Option<u64>,
    step_count: u64,
    cache_hit: bool,
    cache_root: Option<Blake3Hex32>,
    cache_note: &'static str,
}

fn try_lookup_pure_test_cache(
    sharded: &ShardedDiskBlobStore,
    resolved_store: &Path,
    key: &ProofCacheKey,
    input_digest: &Blake3Hex32,
) -> Result<Option<TestRunOutcome>, UcmCliError> {
    let cache_root = read_proof_cache_root_file(resolved_store)
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let Some(ref root_digest) = cache_root else {
        return Ok(None);
    };
    let Some(entry) =
        get_proof_cache_entry(sharded, Some(root_digest), key).map_err(map_prove_test_store_err)?
    else {
        return Ok(None);
    };
    match entry.payload() {
        ProofCachePayload::PureTest {
            input_digest: cached_in,
            output_digest: cached_out,
            passed,
            step_count,
        } => {
            if cached_in != input_digest {
                return Err(UcmCliError::fail(
                    E_NPC1_KEY_MISMATCH,
                    format!(
                        "cached PureTest input_digest `{}` disagrees with computed `{}`",
                        cached_in.to_hex(),
                        input_digest.to_hex()
                    ),
                ));
            }
            if !*passed {
                return Err(UcmCliError::fail(
                    E_NUCM_TEST_EVAL_FAILED,
                    "cached PureTest entry recorded passed=false",
                ));
            }
            Ok(Some(TestRunOutcome {
                output_digest: cached_out.clone(),
                return_value: None,
                step_count: *step_count,
                cache_hit: true,
                cache_root,
                cache_note: "O(1) NPC1 PureTest cache hit skipped re-evaluation",
            }))
        }
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: _,
            proof_nld1_blob: _,
            semantics_blake3: _,
            nanoda_stack_bytes: _,
            con_ron_verified: _,
            leanchecker_verified: _,
            proven_step_bound: _,
            proven_stack_bytes: _,
        }
        | ProofCachePayload::SiliconFuzz {
            calls_executed: _,
            guard_page_prot_none: _,
            stack_poison_pattern: _,
            mismatches: _,
        } => Err(UcmCliError::fail(
            E_NPC1_KEY_MISMATCH,
            "unexpected non-PureTest payload returned for PureTest cache key",
        )),
    }
}

fn eval_reconstructed_term(
    reconstructed: &noble_verify_ext::flat_ssa_dag::ReconstructedStoreWorldProg,
    term_path: &str,
    args: &[u64],
) -> Result<(u64, u64), UcmCliError> {
    let fn_name = derive_view_fn_name(term_path);
    let rendered = render_store_world_prog_view(reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_TEST_EVAL_FAILED,
                format!("failed projecting NFD1 term `{term_path}` for evaluation: {e}"),
            )
        })?;
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(&rendered, &resolver).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_TEST_EVAL_FAILED,
            format!("failed lifting NFD1 term `{term_path}` for evaluation: {e}"),
        )
    })?;
    if prog.arity() != args.len() {
        return Err(ucm_usage_err(format!(
            "--args provided {} value(s) but lifted term `{term_path}` has arity {}",
            args.len(),
            prog.arity()
        )));
    }
    let raw_steps = prog.body().stmt_count();
    let ast_stmt_count = match u64::try_from(raw_steps) {
        Ok(0) => 1u64,
        Ok(n) => n,
        Err(_) => u64::MAX,
    };
    let ret_val = eval_store_world_ast_flat_regions(&prog, args, &mut [], MAX_EVAL_FOR_ITERS)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_TEST_EVAL_FAILED,
                format!(
                    "deterministic evaluation of `{term_path}` failed ({}): {}",
                    e.code, e.message
                ),
            )
        })?;
    Ok((ret_val, ast_stmt_count))
}

fn persist_pure_test_entry(
    sharded: &mut ShardedDiskBlobStore,
    resolved_store: &Path,
    key: ProofCacheKey,
    input_digest: Blake3Hex32,
    output_digest: Blake3Hex32,
    step_count: u64,
) -> Result<Blake3Hex32, UcmCliError> {
    let payload = ProofCachePayload::PureTest {
        input_digest,
        output_digest,
        passed: true,
        step_count,
    };
    let entry = ProofCacheEntry::new(key, payload).map_err(map_prove_test_store_err)?;
    let root_lock = ProofCacheRootLock::acquire_existing(resolved_store)
        .map_err(|e| map_lock_acquire_err(e, "proof cache root lock"))?;
    let current_root = root_lock
        .read_root()
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, format!("read proof cache root: {e}")))?;
    let receipt = put_proof_cache_entry(sharded, current_root.as_ref(), &entry)
        .map_err(map_prove_test_store_err)?;
    root_lock
        .write_root(receipt.new_cache_root())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write proof cache root: {e}")))?;
    Ok(receipt.new_cache_root().clone())
}

struct TestMissInputs<'a> {
    resolved_store: &'a Path,
    reconstructed: &'a noble_verify_ext::flat_ssa_dag::ReconstructedStoreWorldProg,
    term_path: &'a str,
    resolved_args: &'a [u64],
    no_cache: bool,
    input_digest: &'a Blake3Hex32,
}

fn execute_test_miss(
    sharded: &mut ShardedDiskBlobStore,
    miss: &TestMissInputs<'_>,
    key: ProofCacheKey,
) -> Result<TestRunOutcome, UcmCliError> {
    let (ret_val, step_count) =
        eval_reconstructed_term(miss.reconstructed, miss.term_path, miss.resolved_args)?;
    let output_digest = compute_test_output_digest(ret_val);
    let (cache_root, cache_note) = if miss.no_cache {
        let existing_root = read_proof_cache_root_file(miss.resolved_store)
            .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
        (
            existing_root,
            "re-evaluated with --no-cache (NPC1 cache not updated)",
        )
    } else {
        let new_root = persist_pure_test_entry(
            sharded,
            miss.resolved_store,
            key,
            miss.input_digest.clone(),
            output_digest.clone(),
            step_count,
        )?;
        (
            Some(new_root),
            "evaluated deterministically and stored NPC1 PureTest receipt",
        )
    };
    Ok(TestRunOutcome {
        output_digest,
        return_value: Some(ret_val),
        step_count,
        cache_hit: false,
        cache_root,
        cache_note,
    })
}

struct TestReportData<'a> {
    inp: &'a TestCliArgs,
    term_path: &'a str,
    dag_root: &'a Blake3Hex32,
    binding_spec_id: Option<&'a Blake3Hex32>,
    cache_key_spec_id: &'a Blake3Hex32,
    resolved_args: &'a [u64],
    input_digest: &'a Blake3Hex32,
    outcome: &'a TestRunOutcome,
}

/// CLI entrypoint for `noble ucm test`.
pub fn run_ucm_test_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_test_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, ucm_store, mut sharded) = verify_and_open_existing_stores(&inp.store_dir)?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, binding, _aliases) = resolve_term_selector(&snap, &inp.selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let reconstructed = get_store_world_prog_dag(&sharded, &binding.dag_blob, expected_root)
        .map_err(map_prove_test_store_err)?;

    let resolved_args =
        resolve_exact_arity_args(inp.args.as_deref(), reconstructed.arity, &term_path)?;
    let input_digest = compute_test_input_digest(&resolved_args)?;
    let cache_key_spec_id = Blake3Hex32::of_bytes(UCM_PURE_TEST_SPEC_DOMAIN);
    let key = ProofCacheKey {
        dag_root: binding.dag_root.clone(),
        spec_id: cache_key_spec_id.clone(),
        abi_id: input_digest.clone(),
        checker_id: DEFAULT_UCM_TEST_CHECKER_ID.to_string(),
        isa_tag: DEFAULT_UCM_TEST_ISA.to_string(),
        kind: ProofCacheKind::PureTest,
    };

    let cached_opt = if inp.no_cache {
        None
    } else {
        try_lookup_pure_test_cache(&sharded, &resolved_store, &key, &input_digest)?
    };
    let outcome = match cached_opt {
        Some(hit) => hit,
        None => execute_test_miss(
            &mut sharded,
            &TestMissInputs {
                resolved_store: &resolved_store,
                reconstructed: &reconstructed,
                term_path: &term_path,
                resolved_args: &resolved_args,
                no_cache: inp.no_cache,
                input_digest: &input_digest,
            },
            key,
        )?,
    };

    emit_test_report(&TestReportData {
        inp: &inp,
        term_path: &term_path,
        dag_root: &binding.dag_root,
        binding_spec_id: binding.spec_id.as_ref(),
        cache_key_spec_id: &cache_key_spec_id,
        resolved_args: &resolved_args,
        input_digest: &input_digest,
        outcome: &outcome,
    })
}

fn emit_test_report(data: &TestReportData<'_>) -> Result<(), UcmCliError> {
    let return_value_note = if data.outcome.cache_hit {
        Some("omitted_on_cache_hit_output_digest_verified")
    } else {
        None
    };
    let json_val = json!({
        "schema": UCM_TEST_SCHEMA_V1,
        "ok": true,
        "branch": data.inp.branch.as_str(),
        "term_path": data.term_path,
        "dag_root": data.dag_root.to_hex(),
        "spec_id": data.binding_spec_id.map(Blake3Hex32::to_hex),
        "cache_key_spec_id": data.cache_key_spec_id.to_hex(),
        "cache_key_abi_id": data.input_digest.to_hex(),
        "checker_id": DEFAULT_UCM_TEST_CHECKER_ID,
        "isa_tag": DEFAULT_UCM_TEST_ISA,
        "args": data.resolved_args,
        "input_digest": data.input_digest.to_hex(),
        "output_digest": data.outcome.output_digest.to_hex(),
        "return_value": data.outcome.return_value,
        "return_value_note": return_value_note,
        "step_count": data.outcome.step_count,
        "ast_stmt_count": data.outcome.step_count,
        "step_count_kind": "static_ast_stmt_count",
        "cache_hit": data.outcome.cache_hit,
        "no_cache": data.inp.no_cache,
        "cache_root": data.outcome.cache_root.as_ref().map(Blake3Hex32::to_hex),
        "cache_note": data.outcome.cache_note,
        "execution_admitted": false,
    });
    let ret_display = match data.outcome.return_value {
        Some(v) => v.to_string(),
        None => "cached (output_digest verified)".to_string(),
    };
    let cache_root_display = match &data.outcome.cache_root {
        Some(r) => r.to_hex(),
        None => "none".to_string(),
    };
    let rows = [
        ("branch", data.inp.branch.as_str().to_string()),
        ("term_path", data.term_path.to_string()),
        ("dag_root", data.dag_root.to_hex()),
        ("cache_hit", data.outcome.cache_hit.to_string()),
        ("return_value", ret_display),
        ("ast_stmt_count", data.outcome.step_count.to_string()),
        ("output_digest", data.outcome.output_digest.to_hex()),
        ("cache_root", cache_root_display),
    ];
    emit_ucm_report(data.inp.format, &json_val, "Noble UCM Test", &rows)
}

// ---------------------------------------------------------------------------
// 2. `noble ucm prove`
// ---------------------------------------------------------------------------

enum LiveAdmitAuthCli {
    LmsPubkey(PathBuf),
    KeylessPins {
        exec_text_blake3: Blake3Hex32,
        artifact_blake3: Blake3Hex32,
    },
}

struct LiveAdmitCliArgs {
    policy_path: PathBuf,
    auth: LiveAdmitAuthCli,
    base_ndjson_path: PathBuf,
}

struct ProveCliArgs {
    selector: String,
    store_dir: PathBuf,
    npkg_path: PathBuf,
    proof_nld1_path: PathBuf,
    isa_tag: String,
    step_bound: u64,
    stack_bytes: u64,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    checker_id: String,
    spec_id_opt: Option<Blake3Hex32>,
    abi_id_opt: Option<Blake3Hex32>,
    ct_level: u8,
    live_admit: Option<LiveAdmitCliArgs>,
    branch: BranchName,
    format: UcmOutputFormat,
}

struct ProveFlagAcc {
    store: Option<PathBuf>,
    npkg: Option<PathBuf>,
    proof_nld1: Option<PathBuf>,
    isa: Option<String>,
    step_bound: Option<String>,
    stack_bytes: Option<String>,
    nanoda_stack: Option<String>,
    con_ron_verified: Option<String>,
    leanchecker_verified: Option<String>,
    checker_id: Option<String>,
    spec_id: Option<String>,
    abi_id: Option<String>,
    ct: Option<String>,
    admit_policy: Option<PathBuf>,
    lms_pubkey: Option<PathBuf>,
    keyless_exec_blake3: Option<String>,
    keyless_artifact_blake3: Option<String>,
    base_ndjson: Option<PathBuf>,
    branch: Option<String>,
}

impl ProveFlagAcc {
    const fn new() -> Self {
        Self {
            store: None,
            npkg: None,
            proof_nld1: None,
            isa: None,
            step_bound: None,
            stack_bytes: None,
            nanoda_stack: None,
            con_ron_verified: None,
            leanchecker_verified: None,
            checker_id: None,
            spec_id: None,
            abi_id: None,
            ct: None,
            admit_policy: None,
            lms_pubkey: None,
            keyless_exec_blake3: None,
            keyless_artifact_blake3: None,
            base_ndjson: None,
            branch: None,
        }
    }
}

fn assign_prove_flag(
    acc: &mut ProveFlagAcc,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    reject_flag_like_value(val, flag, cmd)?;
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--npkg" => assign_once_path(&mut acc.npkg, val, flag, cmd),
        "--proof-nld1" => assign_once_path(&mut acc.proof_nld1, val, flag, cmd),
        "--isa" => assign_once_str(&mut acc.isa, val, flag, cmd),
        "--step-bound" => assign_once_str(&mut acc.step_bound, val, flag, cmd),
        "--stack-bytes" => assign_once_str(&mut acc.stack_bytes, val, flag, cmd),
        "--nanoda-stack" => assign_once_str(&mut acc.nanoda_stack, val, flag, cmd),
        "--con-ron-verified" => assign_once_str(&mut acc.con_ron_verified, val, flag, cmd),
        "--leanchecker-verified" => assign_once_str(&mut acc.leanchecker_verified, val, flag, cmd),
        "--checker-id" => assign_once_str(&mut acc.checker_id, val, flag, cmd),
        "--spec-id" => assign_once_str(&mut acc.spec_id, val, flag, cmd),
        "--abi-id" => assign_once_str(&mut acc.abi_id, val, flag, cmd),
        "--ct" => assign_once_str(&mut acc.ct, val, flag, cmd),
        "--admit-policy" => assign_once_path(&mut acc.admit_policy, val, flag, cmd),
        "--lms-pubkey" => assign_once_path(&mut acc.lms_pubkey, val, flag, cmd),
        "--keyless-exec-blake3" => assign_once_str(&mut acc.keyless_exec_blake3, val, flag, cmd),
        "--keyless-artifact-blake3" => {
            assign_once_str(&mut acc.keyless_artifact_blake3, val, flag, cmd)
        }
        "--base-ndjson" => assign_once_path(&mut acc.base_ndjson, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

struct ParsedVerifyFlags {
    isa_tag: String,
    step_bound: u64,
    stack_bytes: u64,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
}

fn parse_prove_verify_flags(
    acc: &ProveFlagAcc,
    cmd: &str,
) -> Result<ParsedVerifyFlags, UcmCliError> {
    let isa_raw = require_str_opt(&acc.isa, "--isa <isa>", cmd)?;
    let isa_tag = normalize_pareto_isa_tag(isa_raw)
        .map_err(map_prove_test_store_err)?
        .to_string();
    validate_cache_isa_tag(&isa_tag).map_err(map_prove_test_store_err)?;

    let step_bound = parse_u64_strict(
        require_str_opt(&acc.step_bound, "--step-bound <N>", cmd)?,
        "--step-bound",
    )?;
    let stack_bytes = parse_u64_strict(
        require_str_opt(&acc.stack_bytes, "--stack-bytes <B>", cmd)?,
        "--stack-bytes",
    )?;
    let nanoda_stack_bytes = parse_u64_strict(
        require_str_opt(&acc.nanoda_stack, "--nanoda-stack <B>", cmd)?,
        "--nanoda-stack",
    )?;
    let con_ron_verified = parse_bool_strict(
        require_str_opt(&acc.con_ron_verified, "--con-ron-verified <bool>", cmd)?,
        "--con-ron-verified",
    )?;
    let leanchecker_verified = parse_bool_strict(
        require_str_opt(
            &acc.leanchecker_verified,
            "--leanchecker-verified <bool>",
            cmd,
        )?,
        "--leanchecker-verified",
    )?;
    Ok(ParsedVerifyFlags {
        isa_tag,
        step_bound,
        stack_bytes,
        nanoda_stack_bytes,
        con_ron_verified,
        leanchecker_verified,
    })
}

fn parse_ct_level_opt(raw_opt: Option<&str>) -> Result<u8, UcmCliError> {
    match raw_opt {
        Some(raw) => {
            if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ucm_usage_err(format!(
                    "invalid --ct `{raw}` (expected decimal 0..={MAX_PARETO_CT_LEVEL})"
                )));
            }
            let v = raw.parse::<u8>().map_err(|e| {
                ucm_usage_err(format!(
                    "invalid --ct `{raw}` (expected 0..={MAX_PARETO_CT_LEVEL}): {e}"
                ))
            })?;
            if v > MAX_PARETO_CT_LEVEL {
                return Err(ucm_usage_err(format!(
                    "invalid --ct `{v}`: exceeds maximum {MAX_PARETO_CT_LEVEL}"
                )));
            }
            Ok(v)
        }
        None => Ok(0u8),
    }
}

fn parse_live_admit_cli_args(
    admit_policy: Option<PathBuf>,
    lms_pubkey: Option<PathBuf>,
    keyless_exec_blake3: Option<String>,
    keyless_artifact_blake3: Option<String>,
    base_ndjson: Option<PathBuf>,
) -> Result<Option<LiveAdmitCliArgs>, UcmCliError> {
    let keyless_exec_opt =
        parse_optional_hex32(keyless_exec_blake3.as_deref(), "--keyless-exec-blake3")?;
    let keyless_art_opt = parse_optional_hex32(
        keyless_artifact_blake3.as_deref(),
        "--keyless-artifact-blake3",
    )?;
    let keyless_opt = match (keyless_exec_opt, keyless_art_opt) {
        (Some(exec_text_blake3), Some(artifact_blake3)) => {
            Some((exec_text_blake3, artifact_blake3))
        }
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => {
            return Err(ucm_usage_err(
                "keyless Gate 17 admission requires BOTH --keyless-exec-blake3 <hex64> \
                 and --keyless-artifact-blake3 <hex64>",
            ));
        }
    };
    let auth_opt = match (lms_pubkey, keyless_opt) {
        (Some(_), Some(_)) => {
            return Err(ucm_usage_err(
                "--lms-pubkey and --keyless-{exec,artifact}-blake3 are mutually exclusive for `noble ucm prove`",
            ));
        }
        (Some(lms_pubkey_path), None) => Some(LiveAdmitAuthCli::LmsPubkey(lms_pubkey_path)),
        (None, Some((exec_text_blake3, artifact_blake3))) => Some(LiveAdmitAuthCli::KeylessPins {
            exec_text_blake3,
            artifact_blake3,
        }),
        (None, None) => None,
    };
    match (admit_policy, auth_opt, base_ndjson) {
        (Some(policy_path), Some(auth), Some(base_ndjson_path)) => Ok(Some(LiveAdmitCliArgs {
            policy_path,
            auth,
            base_ndjson_path,
        })),
        (None, None, None) => Ok(None),
        (Some(_), Some(_), None)
        | (Some(_), None, Some(_))
        | (Some(_), None, None)
        | (None, Some(_), Some(_))
        | (None, Some(_), None)
        | (None, None, Some(_)) => Err(ucm_usage_err(
            "live Gate 17 admission requires --admit-policy <policy.json>, \
             --base-ndjson <base.ndjson>, and either --lms-pubkey <pubkey.bin|hex> \
             or (--keyless-exec-blake3 <64-hex> + --keyless-artifact-blake3 <64-hex>)",
        )),
    }
}

fn finish_prove_cli_args(
    mut positionals: Vec<String>,
    acc: ProveFlagAcc,
    format: UcmOutputFormat,
) -> Result<ProveCliArgs, UcmCliError> {
    let cmd = "noble ucm prove";
    if positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_PROVE_USAGE));
    }
    let store_dir = require_path_opt(&acc.store, "--store <dir>", cmd)?;
    let npkg_path = require_path_opt(&acc.npkg, "--npkg <file.npkg>", cmd)?;
    let proof_nld1_path = require_path_opt(&acc.proof_nld1, "--proof-nld1 <file.nld1>", cmd)?;
    let vf = parse_prove_verify_flags(&acc, cmd)?;

    let checker_id = match acc.checker_id {
        Some(id) => id,
        None => DEFAULT_UCM_PROVE_CHECKER_ID.to_string(),
    };
    validate_checker_id(&checker_id).map_err(map_prove_test_store_err)?;

    let spec_id_opt = parse_optional_hex32(acc.spec_id.as_deref(), "--spec-id")?;
    let abi_id_opt = parse_optional_hex32(acc.abi_id.as_deref(), "--abi-id")?;
    let ct_level = parse_ct_level_opt(acc.ct.as_deref())?;
    let live_admit = parse_live_admit_cli_args(
        acc.admit_policy,
        acc.lms_pubkey,
        acc.keyless_exec_blake3,
        acc.keyless_artifact_blake3,
        acc.base_ndjson,
    )?;
    let branch = parse_branch_opt(acc.branch.as_deref())?;

    Ok(ProveCliArgs {
        selector: positionals.remove(0),
        store_dir,
        npkg_path,
        proof_nld1_path,
        isa_tag: vf.isa_tag,
        step_bound: vf.step_bound,
        stack_bytes: vf.stack_bytes,
        nanoda_stack_bytes: vf.nanoda_stack_bytes,
        con_ron_verified: vf.con_ron_verified,
        leanchecker_verified: vf.leanchecker_verified,
        checker_id,
        spec_id_opt,
        abi_id_opt,
        ct_level,
        live_admit,
        branch,
        format,
    })
}

fn parse_prove_cli_args(args: &[String]) -> Result<Option<ProveCliArgs>, UcmCliError> {
    let cmd = "noble ucm prove";
    let mut acc = ProveFlagAcc::new();
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_PROVE_USAGE,
        value_flags: PROVE_VALUE_FLAGS,
        bool_flags: &[],
        max_positionals: 2,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| assign_prove_flag(&mut acc, flag, val, cmd),
        |other| Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    )?
    else {
        return Ok(None);
    };
    Ok(Some(finish_prove_cli_args(
        scanned.positionals,
        acc,
        scanned.format,
    )?))
}

fn resolve_prove_spec_id(
    binding: &TermBinding,
    cli_spec_id: Option<&Blake3Hex32>,
    term_path: &str,
) -> Result<Blake3Hex32, UcmCliError> {
    let Some(existing) = binding.spec_id.as_ref() else {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            format!(
                "term `{term_path}` has no frozen spec_id; bind/freeze spec_id first via \
                 `noble ucm add --spec-id` or `noble ucm update --spec-id`"
            ),
        ));
    };
    if let Some(supplied) = cli_spec_id {
        if existing != supplied {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_SPEC_MISMATCH,
                format!(
                    "supplied --spec-id `{}` conflicts with term `{term_path}` binding spec_id \
                     `{}`",
                    supplied.to_hex(),
                    existing.to_hex()
                ),
            ));
        }
    }
    Ok(existing.clone())
}

fn verify_sibling_aliases_spec_id(
    snap: &NamespaceSnapshot,
    expected_dag_root: &Blake3Hex32,
    expected_spec_id: &Blake3Hex32,
    term_path: &str,
) -> Result<(), UcmCliError> {
    for (path, binding) in &snap.terms {
        if &binding.dag_root != expected_dag_root {
            continue;
        }
        if binding.spec_id.as_ref() != Some(expected_spec_id) {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_SPEC_MISMATCH,
                format!(
                    "sibling alias `{path}` sharing dag_root `{}` has inconsistent or missing \
                     spec_id relative to `{term_path}` (`{}`)",
                    expected_dag_root.to_hex(),
                    expected_spec_id.to_hex()
                ),
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiveProveAuthMode {
    LmsProductionRelease,
    KeylessBlake3Pins,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProveAuthOutcome {
    StructuralUnadmitted,
    LiveAdmittedLmsProductionRelease,
    LiveAdmittedKeylessBlake3Pins,
}

impl ProveAuthOutcome {
    const fn from_live_mode(mode: LiveProveAuthMode) -> Self {
        match mode {
            LiveProveAuthMode::LmsProductionRelease => Self::LiveAdmittedLmsProductionRelease,
            LiveProveAuthMode::KeylessBlake3Pins => Self::LiveAdmittedKeylessBlake3Pins,
        }
    }

    const fn live_nostd_kernel_replayed(self) -> bool {
        match self {
            Self::StructuralUnadmitted => false,
            Self::LiveAdmittedLmsProductionRelease | Self::LiveAdmittedKeylessBlake3Pins => true,
        }
    }

    const fn pareto_tier_str(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => "structural_unadmitted",
            Self::LiveAdmittedLmsProductionRelease | Self::LiveAdmittedKeylessBlake3Pins => {
                "proof_admitted"
            }
        }
    }

    const fn auth_mode_str(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => "structural_unadmitted",
            Self::LiveAdmittedLmsProductionRelease => "lms_production_release",
            Self::LiveAdmittedKeylessBlake3Pins => "keyless_blake3_pins",
        }
    }

    const fn admission_note(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => UCM_PROVE_ADMISSION_NOTE,
            Self::LiveAdmittedLmsProductionRelease => UCM_PROVE_LIVE_ADMISSION_NOTE,
            Self::LiveAdmittedKeylessBlake3Pins => UCM_PROVE_KEYLESS_ADMISSION_NOTE,
        }
    }
}

enum ProveParetoPayload {
    StructuralUnadmitted(ParetoCandidate),
    ProofAdmitted {
        candidate: AdmittedParetoCandidate,
        proof_table_blob: Blake3Hex32,
        proof_table_bytes: Vec<u8>,
        replayed_symbol_count: usize,
        auth_mode: LiveProveAuthMode,
    },
}

struct VerifiedProveInputs {
    spec_id: Blake3Hex32,
    abi_id: Blake3Hex32,
    semantics_blake3: Blake3Hex32,
    npkg_bytes: Vec<u8>,
    npkg_v3_blob: Blake3Hex32,
    proof_bytes: Vec<u8>,
    proof_nld1_blob: Blake3Hex32,
    cache_entry: ProofCacheEntry,
    pareto_payload: ProveParetoPayload,
}

struct ParsedV3AdmitPolicy {
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    certified_steps_const: Option<u64>,
}

fn slice_policy_span<'a>(raw: &'a str, span: (usize, usize)) -> Result<&'a str, UcmCliError> {
    raw.get(span.0..span.1).ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy JSON produced out-of-bounds UTF-8 span",
        )
    })
}

fn eval_policy_ast_ops(raw: &str, ops: &[V3AstOp]) -> Result<OptionBNoStdExprAst, UcmCliError> {
    let cap = cic_verify_v3_ast_ops_stack(ops).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST failed stack verification",
        )
    })?;
    let mut stack: Vec<OptionBNoStdExprAst> = Vec::with_capacity(cap);
    for &op in ops {
        let node = match op {
            V3AstOp::Const(a, b) => {
                OptionBNoStdExprAst::Const(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::Nat(a, b) => {
                OptionBNoStdExprAst::NatVal(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::Str(a, b) => {
                OptionBNoStdExprAst::StrVal(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::BVar(u) => OptionBNoStdExprAst::BVar(u),
            V3AstOp::Sort(u) => OptionBNoStdExprAst::Sort(u),
            V3AstOp::App => {
                let rhs = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST App missing rhs")
                })?);
                let lhs = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST App missing lhs")
                })?);
                OptionBNoStdExprAst::App(lhs, rhs)
            }
            V3AstOp::Lam => {
                let body = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Lam missing body")
                })?);
                let ty = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Lam missing type")
                })?);
                OptionBNoStdExprAst::Lam { ty, body }
            }
            V3AstOp::Forall => {
                let body = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Forall missing body")
                })?);
                let ty = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Forall missing type")
                })?);
                OptionBNoStdExprAst::ForallE { ty, body }
            }
        };
        stack.push(node);
    }
    if stack.len() != 1 {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST left unbalanced stack",
        ));
    }
    stack.pop().ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST empty",
        )
    })
}

struct PolicyParseAcc {
    seen_keys: BTreeSet<(String, String)>,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
}

fn ingest_policy_symbol_entry(
    raw_str: &str,
    entry: &V3PolicySymEntry,
    ops: &[V3AstOp],
    acc: &mut PolicyParseAcc,
) -> Result<(), UcmCliError> {
    let isa = slice_policy_span(raw_str, entry.isa)?.to_string();
    let sym = slice_policy_span(raw_str, entry.symbol)?.to_string();
    let key = (isa, sym);
    if !acc.seen_keys.insert(key.clone()) {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!(
                "duplicate admission policy entry for (isa=`{}`, symbol=`{}`)",
                key.0, key.1
            ),
        ));
    }
    let sid = entry.spec_id.ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!(
                "admission policy symbol (isa=`{}`, symbol=`{}`) missing mandatory `spec_id`",
                key.0, key.1
            ),
        )
    })?;
    acc.expected_symbol_spec_ids.insert(key.clone(), sid);
    if let Some((a, b)) = entry.stmt_ops {
        let op_slice = ops.get(a..b).ok_or_else(|| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                "admission policy AST span out of range",
            )
        })?;
        let ast = eval_policy_ast_ops(raw_str, op_slice)?;
        acc.expected_statements.insert(key.clone(), ast);
    }
    if let Some((is_chunked, code_span, meaning_closure_blake3)) = wc_v3_sym_binding(entry) {
        let code_def = slice_policy_span(raw_str, code_span)?.to_string();
        let code_layout = if is_chunked {
            ByteListLayout::ChunkedListU8
        } else {
            ByteListLayout::FlatU8
        };
        acc.symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def,
                code_layout,
                meaning_closure_blake3,
            },
        );
    }
    Ok(())
}

fn load_v3_admit_policy(policy_path: &Path) -> Result<ParsedV3AdmitPolicy, UcmCliError> {
    let raw_bytes =
        read_input_file_nofollow(policy_path, MAX_ADMIT_POLICY_BYTES, "admission policy JSON")?;
    let raw_str = std::str::from_utf8(&raw_bytes).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy JSON is not valid UTF-8",
        )
    })?;
    let mut syms = vec![V3PolicySymEntry::empty(); MAX_KL_SYMS];
    let mut ops = vec![V3AstOp::App; MAX_V3_OPS];
    let parsed =
        parse_v3_admission_policy_json(raw_str.as_bytes(), &mut syms, &mut ops).map_err(|_| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                "invalid noble-npkg-v3-admission-policy/v1 JSON document",
            )
        })?;
    let count = parsed.sym_count.min(syms.len());
    let mut acc = PolicyParseAcc {
        seen_keys: BTreeSet::new(),
        expected_statements: BTreeMap::new(),
        symbol_bindings: BTreeMap::new(),
        expected_symbol_spec_ids: BTreeMap::new(),
    };
    for entry in &syms[..count] {
        ingest_policy_symbol_entry(raw_str, entry, &ops, &mut acc)?;
    }
    Ok(ParsedV3AdmitPolicy {
        expected_statements: acc.expected_statements,
        symbol_bindings: acc.symbol_bindings,
        expected_symbol_spec_ids: acc.expected_symbol_spec_ids,
        certified_steps_const: parsed.bound.map(|b| b.steps_const),
    })
}

fn load_lms_pubkey_file(path: &Path) -> Result<LmsPublicKey, UcmCliError> {
    let raw = read_input_file_nofollow(path, MAX_LMS_PUBKEY_FILE_BYTES, "LMS public key")?;
    if raw.len() == LMS_PUBKEY_BYTES {
        return LmsPublicKey::from_bytes(&raw).map_err(|e| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!("invalid binary LMS public key: {}", e.message),
            )
        });
    }
    let hex_str = std::str::from_utf8(&raw)
        .map_err(|_| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!("LMS public key must be {LMS_PUBKEY_BYTES} raw bytes or valid UTF-8 hex"),
            )
        })?
        .trim();
    LmsPublicKey::from_hex(hex_str).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!("invalid hex LMS public key: {}", e.message),
        )
    })
}

fn extract_embedded_lms_signature(approval: &[u8]) -> Result<LmsSignature, UcmCliError> {
    if approval.is_empty() {
        return Err(UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            ".npkg v3 approval section is empty; embedded LMS signature is required",
        ));
    }
    if let Ok(sig) = LmsSignature::from_bytes(approval) {
        return Ok(sig);
    }
    let (start, end) = extract_v3_sig_hex_span_core(approval).map_err(|_| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "failed extracting embedded LMS signature from .npkg v3 approval section",
        )
    })?;
    let hex_bytes = approval.get(start..end).ok_or_else(|| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "embedded LMS signature span out of bounds",
        )
    })?;
    let hex_str = std::str::from_utf8(hex_bytes).map_err(|_| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "embedded LMS signature hex is not valid UTF-8",
        )
    })?;
    LmsSignature::from_hex(hex_str).map_err(|e| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            format!("invalid embedded LMS signature: {}", e.message),
        )
    })
}

struct LiveAdmitMatchCtx<'a> {
    npkg_bytes: &'a [u8],
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    certified_steps_const: Option<u64>,
    auth_mode: LiveProveAuthMode,
    inp: &'a ProveCliArgs,
}

fn verify_live_admit_identities_and_bound(
    embed_binding: &noble_embed::npkg_v3::VerifiedNpkgV3EmbedBinding,
    ctx: &LiveAdmitMatchCtx<'_>,
) -> Result<(), UcmCliError> {
    if embed_binding.spec_id() != ctx.spec_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            "live Gate 17 admitted spec_id disagrees with resolved term spec_id",
        ));
    }
    if embed_binding.abi_id() != ctx.abi_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_ABI_MISMATCH,
            "live Gate 17 admitted abi_id disagrees with resolved .npkg v3 abi_id",
        ));
    }
    if let Some(bound_steps) = ctx.certified_steps_const {
        if ctx.inp.step_bound < bound_steps {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!(
                    "--step-bound ({}) is below admission policy certified_bound.steps_const \
                     ({bound_steps})",
                    ctx.inp.step_bound
                ),
            ));
        }
    }
    Ok(())
}

fn verify_admitted_candidate_matches_cli(
    admitted: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
    embed_binding: &noble_embed::npkg_v3::VerifiedNpkgV3EmbedBinding,
    ctx: &LiveAdmitMatchCtx<'_>,
) -> Result<ProveParetoPayload, UcmCliError> {
    verify_live_admit_identities_and_bound(embed_binding, ctx)?;
    let admitted_candidate = AdmittedParetoCandidate::from_npkg_v3_admitted(
        admitted,
        ctx.npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: ctx.inp.step_bound,
            ct_level: ctx.inp.ct_level,
            dep_cut_mask: 0,
        },
    )
    .map_err(map_prove_test_store_err)?;
    if admitted_candidate.isa_tag() != ctx.inp.isa_tag {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 admitted ISA `{}` disagrees with --isa `{}`",
                admitted_candidate.isa_tag(),
                ctx.inp.isa_tag
            ),
        ));
    }
    if admitted_candidate.stack_bytes() != ctx.inp.stack_bytes {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 admitted stack_bytes ({}) disagrees with --stack-bytes ({})",
                admitted_candidate.stack_bytes(),
                ctx.inp.stack_bytes
            ),
        ));
    }
    let proof_table_bytes = admitted.view().structure().proof_table_slice().to_vec();
    let proof_table_blob = Blake3Hex32::of_bytes(&proof_table_bytes);
    if &proof_table_blob != admitted_candidate.proof_blob_blake3() {
        return Err(UcmCliError::fail(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "admitted proof_table BLAKE3 disagrees with AdmittedParetoCandidate proof_blob_blake3",
        ));
    }
    Ok(ProveParetoPayload::ProofAdmitted {
        candidate: admitted_candidate,
        proof_table_blob,
        proof_table_bytes,
        replayed_symbol_count: embed_binding.replayed_symbol_count(),
        auth_mode: ctx.auth_mode,
    })
}

enum PreparedLiveAuth<'a> {
    Lms {
        pubkey: LmsPublicKey,
        signature: LmsSignature,
    },
    Keyless {
        exec_text_blake3: &'a Blake3Hex32,
        artifact_blake3: &'a Blake3Hex32,
    },
}

impl<'a> PreparedLiveAuth<'a> {
    fn from_cli(auth: &'a LiveAdmitAuthCli, approval_slice: &[u8]) -> Result<Self, UcmCliError> {
        match auth {
            LiveAdmitAuthCli::LmsPubkey(lms_pubkey_path) => Ok(Self::Lms {
                pubkey: load_lms_pubkey_file(lms_pubkey_path)?,
                signature: extract_embedded_lms_signature(approval_slice)?,
            }),
            LiveAdmitAuthCli::KeylessPins {
                exec_text_blake3,
                artifact_blake3,
            } => Ok(Self::Keyless {
                exec_text_blake3,
                artifact_blake3,
            }),
        }
    }

    const fn auth_mode(&self) -> LiveProveAuthMode {
        match self {
            Self::Lms {
                pubkey: _,
                signature: _,
            } => LiveProveAuthMode::LmsProductionRelease,
            Self::Keyless {
                exec_text_blake3: _,
                artifact_blake3: _,
            } => LiveProveAuthMode::KeylessBlake3Pins,
        }
    }

    fn as_npkg_auth(&'a self, spec_id: &'a Blake3Hex32) -> NpkgV3Auth<'a> {
        match self {
            Self::Lms { pubkey, signature } => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
                pubkey,
                signature,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            Self::Keyless {
                exec_text_blake3,
                artifact_blake3,
            } => NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: Some(*spec_id.as_bytes()),
                expected_exec_text_blake3: Some(*exec_text_blake3.as_bytes()),
                expected_artifact_blake3: Some(*artifact_blake3.as_bytes()),
            },
        }
    }
}

fn build_live_admitted_pareto(
    npkg_bytes: &[u8],
    approval_slice: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    inp: &ProveCliArgs,
    live: &LiveAdmitCliArgs,
) -> Result<ProveParetoPayload, UcmCliError> {
    let parsed_policy = load_v3_admit_policy(&live.policy_path)?;
    let base_bytes = read_input_file_nofollow(
        &live.base_ndjson_path,
        MAX_PROVE_BASE_NDJSON_BYTES,
        "base NDJSON checkpoint",
    )?;
    let base_checkpoint = checkpoint_base_env(
        &base_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_PROVE_BASE_NDJSON_BYTES,
        &LIVE_ADMIT_KERNEL_LIMITS,
    )
    .map_err(|e| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!("failed checkpointing --base-ndjson: {}", e.message),
        )
    })?;
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base_checkpoint,
        expected_symbol_spec_ids: Some(&parsed_policy.expected_symbol_spec_ids),
        expected_statements: &parsed_policy.expected_statements,
        symbol_bindings: &parsed_policy.symbol_bindings,
        limits: LIVE_ADMIT_KERNEL_LIMITS,
    };
    let prepared_auth = PreparedLiveAuth::from_cli(&live.auth, approval_slice)?;
    let auth_mode = prepared_auth.auth_mode();
    let auth = prepared_auth.as_npkg_auth(spec_id);
    let (embed_binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, &auth, &policy)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    verify_admitted_candidate_matches_cli(
        &admitted,
        &embed_binding,
        &LiveAdmitMatchCtx {
            npkg_bytes,
            spec_id,
            abi_id,
            certified_steps_const: parsed_policy.certified_steps_const,
            auth_mode,
            inp,
        },
    )
}

fn verify_npkg_header_identities(
    npkg_view: &noble_verify_core::npkg_v3_core::NpkgV3StructuralView<'_>,
    spec_id: &Blake3Hex32,
    abi_id_opt: Option<&Blake3Hex32>,
) -> Result<Blake3Hex32, UcmCliError> {
    let container_spec = Blake3Hex32::from_bytes(*npkg_view.spec_id());
    if &container_spec != spec_id {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            format!(
                ".npkg v3 spec_id `{}` disagrees with resolved spec_id `{}`",
                container_spec.to_hex(),
                spec_id.to_hex()
            ),
        ));
    }
    let container_abi = Blake3Hex32::from_bytes(*npkg_view.abi_id());
    match abi_id_opt {
        Some(supplied) => {
            if supplied != &container_abi {
                return Err(UcmCliError::fail(
                    E_NUCM_PROVE_ABI_MISMATCH,
                    format!(
                        "supplied --abi-id `{}` disagrees with .npkg v3 container abi_id `{}`",
                        supplied.to_hex(),
                        container_abi.to_hex()
                    ),
                ));
            }
            Ok(supplied.clone())
        }
        None => Ok(container_abi),
    }
}

fn verify_npkg_exact_stack_entry(
    npkg_view: &noble_verify_core::npkg_v3_core::NpkgV3StructuralView<'_>,
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    isa_tag: &str,
    expected_stack_bytes: u64,
) -> Result<(), UcmCliError> {
    let exact_match = npkg_view.proof_entries().iter().any(|pe| {
        pe.isa_profile().as_str() == isa_tag
            && pe.spec_id() == spec_id.as_bytes()
            && pe.abi_id() == abi_id.as_bytes()
            && pe.nld1_blake3() == proof_nld1_blob.as_bytes()
            && u64::from(pe.stack_bound_bytes()) == expected_stack_bytes
    });
    if !exact_match {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 has no proof entry matching (isa=`{isa_tag}`, spec_id=`{}`, \
                 abi_id=`{}`, nld1=`{}`) with exact stack_bound_bytes == {expected_stack_bytes}",
                spec_id.to_hex(),
                abi_id.to_hex(),
                proof_nld1_blob.to_hex()
            ),
        ));
    }
    Ok(())
}

fn build_structural_pareto_candidate(
    npkg_bytes: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    inp: &ProveCliArgs,
) -> Result<ParetoCandidate, UcmCliError> {
    let target_isa = NpkgCoreIsaProfile::parse_strict(&inp.isa_tag).ok_or_else(|| {
        UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                "unsupported canonical --isa `{}` for .npkg v3 entry lookup",
                inp.isa_tag
            ),
        )
    })?;
    let pareto_candidate = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        npkg_bytes,
        target_isa,
        spec_id,
        abi_id,
        proof_nld1_blob,
        ParetoCandidateMetrics {
            step_bound: inp.step_bound,
            ct_level: inp.ct_level,
            dep_cut_mask: 0,
        },
    )
    .map_err(map_prove_test_store_err)?;
    if pareto_candidate.isa_tag() != inp.isa_tag {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 derived ISA `{}` disagrees with --isa `{}`",
                pareto_candidate.isa_tag(),
                inp.isa_tag
            ),
        ));
    }
    if pareto_candidate.stack_bytes() != inp.stack_bytes {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 derived stack_bytes ({}) disagrees with --stack-bytes ({})",
                pareto_candidate.stack_bytes(),
                inp.stack_bytes
            ),
        ));
    }
    Ok(pareto_candidate)
}

struct ProveCacheBuildInputs<'a> {
    inp: &'a ProveCliArgs,
    dag_root: &'a Blake3Hex32,
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    semantics_blake3: &'a Blake3Hex32,
    npkg_v3_blob: &'a Blake3Hex32,
    proof_nld1_blob: &'a Blake3Hex32,
}

fn build_verified_prove_cache_entry(
    info: &ProveCacheBuildInputs<'_>,
    npkg_bytes: &[u8],
    proof_bytes: &[u8],
) -> Result<ProofCacheEntry, UcmCliError> {
    let key = ProofCacheKey {
        dag_root: info.dag_root.clone(),
        spec_id: info.spec_id.clone(),
        abi_id: info.abi_id.clone(),
        checker_id: info.inp.checker_id.clone(),
        isa_tag: info.inp.isa_tag.clone(),
        kind: ProofCacheKind::OptionBProof,
    };
    let payload = ProofCachePayload::OptionBProof {
        npkg_v3_blob: info.npkg_v3_blob.clone(),
        proof_nld1_blob: info.proof_nld1_blob.clone(),
        semantics_blake3: info.semantics_blake3.clone(),
        nanoda_stack_bytes: info.inp.nanoda_stack_bytes,
        con_ron_verified: info.inp.con_ron_verified,
        leanchecker_verified: info.inp.leanchecker_verified,
        proven_step_bound: info.inp.step_bound,
        proven_stack_bytes: info.inp.stack_bytes,
    };
    let cache_entry = ProofCacheEntry::new(key, payload).map_err(map_prove_test_store_err)?;
    cache_entry
        .verify_option_b_blob_bytes(npkg_bytes, proof_bytes)
        .map_err(map_prove_test_store_err)?;
    Ok(cache_entry)
}

fn build_prove_pareto_payload(
    npkg_bytes: &[u8],
    approval_slice: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    inp: &ProveCliArgs,
) -> Result<ProveParetoPayload, UcmCliError> {
    match &inp.live_admit {
        Some(live) => {
            build_live_admitted_pareto(npkg_bytes, approval_slice, spec_id, abi_id, inp, live)
        }
        None => Ok(ProveParetoPayload::StructuralUnadmitted(
            build_structural_pareto_candidate(npkg_bytes, spec_id, abi_id, proof_nld1_blob, inp)?,
        )),
    }
}

fn validate_prove_artifacts(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    term_path: &str,
) -> Result<VerifiedProveInputs, UcmCliError> {
    let spec_id = resolve_prove_spec_id(binding, inp.spec_id_opt.as_ref(), term_path)?;
    let npkg_bytes = read_input_file_nofollow(&inp.npkg_path, MAX_BUNDLE_BYTES, ".npkg v3 input")?;
    let proof_bytes = read_input_file_nofollow(
        &inp.proof_nld1_path,
        MAX_DELTA_WIRE_BYTES,
        "NLD1 proof input",
    )?;

    let npkg_view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(".npkg v3 structural verification failed: {e}"),
        )
    })?;
    let abi_id = verify_npkg_header_identities(&npkg_view, &spec_id, inp.abi_id_opt.as_ref())?;
    let decoded_nld1 = decode_binary_delta_export_with_limit(&proof_bytes, MAX_DELTA_WIRE_BYTES)
        .map_err(|e| {
            UcmCliError::fail(
                E_NPC1_INVALID_NLD1,
                format!("NLD1 proof wire decode failed: {e}"),
            )
        })?;
    let semantics_blake3 = Blake3Hex32::from_bytes(decoded_nld1.base_closure_blake3());
    let npkg_v3_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_nld1_blob = Blake3Hex32::of_bytes(&proof_bytes);

    let cache_entry = build_verified_prove_cache_entry(
        &ProveCacheBuildInputs {
            inp,
            dag_root: &binding.dag_root,
            spec_id: &spec_id,
            abi_id: &abi_id,
            semantics_blake3: &semantics_blake3,
            npkg_v3_blob: &npkg_v3_blob,
            proof_nld1_blob: &proof_nld1_blob,
        },
        &npkg_bytes,
        &proof_bytes,
    )?;
    verify_npkg_exact_stack_entry(
        &npkg_view,
        &spec_id,
        &abi_id,
        &proof_nld1_blob,
        &inp.isa_tag,
        inp.stack_bytes,
    )?;
    let pareto_payload = build_prove_pareto_payload(
        &npkg_bytes,
        npkg_view.approval_slice(),
        &spec_id,
        &abi_id,
        &proof_nld1_blob,
        inp,
    )?;

    Ok(VerifiedProveInputs {
        spec_id,
        abi_id,
        semantics_blake3,
        npkg_bytes,
        npkg_v3_blob,
        proof_bytes,
        proof_nld1_blob,
        cache_entry,
        pareto_payload,
    })
}

struct ProveTxContext<'a> {
    resolved_store: &'a Path,
    branch: &'a BranchName,
    initial_head: &'a Blake3Hex32,
    term_path: &'a str,
    expected_dag_root: &'a Blake3Hex32,
    expected_dag_blob: &'a Blake3Hex32,
    expected_initial_spec_id: &'a Blake3Hex32,
}

struct ProveTxOutcome {
    cache_root: Blake3Hex32,
    world_root: Blake3Hex32,
    snapshot_hash: Blake3Hex32,
    generation: u64,
    pareto_admitted_to_frontier: bool,
    auth_outcome: ProveAuthOutcome,
    replayed_symbol_count: usize,
    proof_table_blob: Option<Blake3Hex32>,
    updated_paths: Vec<String>,
}

fn verify_locked_branch_state(
    current_snap: &NamespaceSnapshot,
    ctx: &ProveTxContext<'_>,
) -> Result<(), UcmCliError> {
    let current_binding = current_snap.terms.get(ctx.term_path).ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "term `{}` no longer exists on branch `{}`",
                ctx.term_path,
                ctx.branch.as_str()
            ),
        )
    })?;
    if &current_binding.dag_root != ctx.expected_dag_root
        || &current_binding.dag_blob != ctx.expected_dag_blob
    {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: term `{}` dag_root changed from `{}` to `{}`",
                ctx.branch.as_str(),
                ctx.term_path,
                ctx.expected_dag_root.to_hex(),
                current_binding.dag_root.to_hex()
            ),
        ));
    }
    if current_binding.spec_id.as_ref() != Some(ctx.expected_initial_spec_id) {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: term `{}` spec_id changed",
                ctx.branch.as_str(),
                ctx.term_path
            ),
        ));
    }
    verify_sibling_aliases_spec_id(
        current_snap,
        ctx.expected_dag_root,
        ctx.expected_initial_spec_id,
        ctx.term_path,
    )
}

fn prepare_branch_update(
    current_snap: NamespaceSnapshot,
    head_hash: Blake3Hex32,
    expected_dag_root: &Blake3Hex32,
    npkg_v3_blob: &Blake3Hex32,
) -> Result<(Option<NamespaceSnapshot>, Vec<String>, u64), UcmCliError> {
    let mut updated_paths: Vec<String> = Vec::new();
    let mut needs_write = false;
    for (path, entry) in &current_snap.terms {
        if &entry.dag_root == expected_dag_root {
            updated_paths.push(path.clone());
            if entry.npkg_v3_blob.as_ref() != Some(npkg_v3_blob) {
                needs_write = true;
            }
        }
    }
    if !needs_write {
        return Ok((None, updated_paths, current_snap.generation));
    }
    let next_generation = current_snap.generation.checked_add(1).ok_or_else(|| {
        UcmCliError::fail(
            E_UCM_GENERATION_REGRESSION,
            "namespace snapshot generation overflow",
        )
    })?;
    let mut updated_terms = current_snap.terms;
    for entry in updated_terms.values_mut() {
        if &entry.dag_root == expected_dag_root {
            entry.npkg_v3_blob = Some(npkg_v3_blob.clone());
        }
    }
    let next_snap = NamespaceSnapshot {
        generation: next_generation,
        parent_snapshot: Some(head_hash),
        terms: updated_terms,
        patches: current_snap.patches,
    };
    next_snap.validate().map_err(map_prove_test_store_err)?;
    Ok((Some(next_snap), updated_paths, next_generation))
}

fn stage_world_root_update(
    sharded: &mut ShardedDiskBlobStore,
    existing_world: Option<&WorldRootSnapshot>,
    pareto_payload: ProveParetoPayload,
) -> Result<(Option<WorldRootSnapshot>, Blake3Hex32, bool), UcmCliError> {
    let existing_pareto_root = existing_world.and_then(|w| w.pareto_egraph_root()).cloned();
    let pareto_receipt = match pareto_payload {
        ProveParetoPayload::StructuralUnadmitted(candidate) => {
            insert_pareto_candidate_unadmitted(sharded, existing_pareto_root.as_ref(), candidate)
                .map_err(map_prove_test_store_err)?
        }
        ProveParetoPayload::ProofAdmitted {
            candidate,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count: _,
            auth_mode: _,
        } => insert_pareto_candidate(sharded, existing_pareto_root.as_ref(), candidate)
            .map_err(map_prove_test_store_err)?,
    };
    let admitted_to_frontier = pareto_receipt.admitted_to_frontier();

    if existing_pareto_root.as_ref() == Some(pareto_receipt.new_pareto_root()) {
        if let Some(world) = existing_world {
            let root = world.world_root_blake3().clone();
            return Ok((None, root, admitted_to_frontier));
        }
    }
    let commit_input = match existing_world {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            parent.spec_subgraph_root().cloned(),
            Some(pareto_receipt.new_pareto_root().clone()),
            parent.equiv_edges_root().cloned(),
            parent.vein_promotions_blob().cloned(),
        )
        .map_err(map_prove_test_store_err)?,
        None => WorldRootCommitInput::genesis(
            None,
            Some(pareto_receipt.new_pareto_root().clone()),
            None,
            None,
        ),
    };
    let committed = commit_world_root(sharded, commit_input).map_err(map_prove_test_store_err)?;
    let root = committed.world_root_blake3().clone();
    Ok((Some(committed), root, admitted_to_frontier))
}

fn stage_prove_cas_blobs(
    ucm_store: &mut LocalOfflineStore,
    sharded: &mut ShardedDiskBlobStore,
    verified: &VerifiedProveInputs,
) -> Result<(), UcmCliError> {
    sharded
        .put_blob_verified(&verified.npkg_v3_blob, &verified.npkg_bytes)
        .map_err(map_prove_test_store_err)?;
    sharded
        .put_blob_verified(&verified.proof_nld1_blob, &verified.proof_bytes)
        .map_err(map_prove_test_store_err)?;
    if let ProveParetoPayload::ProofAdmitted {
        candidate: _,
        proof_table_blob,
        proof_table_bytes,
        replayed_symbol_count: _,
        auth_mode: _,
    } = &verified.pareto_payload
    {
        sharded
            .put_blob_verified(proof_table_blob, proof_table_bytes)
            .map_err(map_prove_test_store_err)?;
    }
    ucm_store
        .put_blob_verified(&verified.npkg_v3_blob, &verified.npkg_bytes)
        .map_err(map_prove_test_store_err)?;
    Ok(())
}

fn read_and_verify_locked_branch_head(
    ucm_store: &LocalOfflineStore,
    ctx: &ProveTxContext<'_>,
) -> Result<(Blake3Hex32, NamespaceSnapshot), UcmCliError> {
    let head_hash =
        read_branch_head_if_present(ctx.resolved_store, ctx.branch)?.ok_or_else(|| {
            UcmCliError::fail(
                E_NUCM_BRANCH_CAS_MISMATCH,
                format!(
                    "branch `{}` head disappeared concurrently",
                    ctx.branch.as_str()
                ),
            )
        })?;
    if &head_hash != ctx.initial_head {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: expected head `{}`, observed `{}`",
                ctx.branch.as_str(),
                ctx.initial_head.to_hex(),
                head_hash.to_hex()
            ),
        ));
    }
    let current_snap = get_snapshot(ucm_store, &head_hash).map_err(map_prove_test_store_err)?;
    verify_locked_branch_state(&current_snap, ctx)?;
    Ok((head_hash, current_snap))
}

struct RootCommitPlan<'a> {
    world_ref: &'a AtomicWorldRootRef,
    world_lock: &'a WorldStoreLock,
    cache_lock: &'a ProofCacheRootLock,
    branch_lock: &'a UcmBranchHeadLock,
    prev_cache_root: Option<&'a Blake3Hex32>,
    new_cache_root: &'a Blake3Hex32,
    expected_world_root: Option<&'a Blake3Hex32>,
    prev_world_snap: Option<&'a WorldRootSnapshot>,
    world_to_commit: Option<&'a WorldRootSnapshot>,
    branch_head_to_write: Option<&'a Blake3Hex32>,
}

fn append_world_rollback(msg: &mut String, world_changed: bool, plan: &RootCommitPlan<'_>) {
    if !world_changed {
        return;
    }
    if let Err(rb_err) = plan
        .world_ref
        .restore_root_under_lock(plan.world_lock, plan.prev_world_snap)
    {
        msg.push_str(&format!("; world_root rollback failed: {rb_err}"));
    }
}

fn append_cache_rollback(msg: &mut String, cache_changed: bool, plan: &RootCommitPlan<'_>) {
    if !cache_changed {
        return;
    }
    let res = match plan.prev_cache_root {
        Some(prev) => plan.cache_lock.write_root(prev),
        None => plan.cache_lock.remove_root(),
    };
    if let Err(rb_err) = res {
        msg.push_str(&format!("; cache_root rollback failed: {rb_err}"));
    }
}

fn commit_three_roots_under_locks(plan: &RootCommitPlan<'_>) -> Result<(), UcmCliError> {
    let world_changed = plan.world_to_commit.is_some();
    let cache_changed = plan.prev_cache_root != Some(plan.new_cache_root);

    // Step 1 (CAS-first): if this fails, zero roots have been modified.
    if let Some(new_world_snap) = plan.world_to_commit {
        plan.world_ref
            .compare_and_swap_under_lock(plan.world_lock, plan.expected_world_root, new_world_snap)
            .map_err(|e| {
                let msg = e.to_string();
                if msg.contains(E_WORLD_ROOT_CAS_MISMATCH) {
                    UcmCliError::fail(E_WORLD_ROOT_CAS_MISMATCH, msg)
                } else {
                    UcmCliError::fail(E_NUCM_IO, msg)
                }
            })?;
    }

    // Step 2: write proof cache root; on failure, roll back world_root if modified.
    if cache_changed {
        if let Err(e) = plan.cache_lock.write_root(plan.new_cache_root) {
            let mut msg = format!("write proof cache root: {e}");
            append_world_rollback(&mut msg, world_changed, plan);
            return Err(UcmCliError::fail(E_NUCM_IO, msg));
        }
    }

    // Step 3: write branch head; on failure, roll back cache_root and world_root if modified.
    if let Some(new_head) = plan.branch_head_to_write {
        if let Err(e) = plan.branch_lock.write_head(new_head) {
            let mut msg = format!("write branch head: {e}");
            append_cache_rollback(&mut msg, cache_changed, plan);
            append_world_rollback(&mut msg, world_changed, plan);
            return Err(UcmCliError::fail(E_NUCM_IO, msg));
        }
    }
    Ok(())
}

/// Canonical 4-lock guard bundle for `noble ucm prove`.
/// Field order is reverse acquisition order so Rust drops inner locks before `_write_barrier`.
struct ProveTxLocks {
    branch_lock: UcmBranchHeadLock,
    cache_lock: ProofCacheRootLock,
    world_lock: WorldStoreLock,
    _write_barrier: StoreWriteBarrier,
}

fn acquire_prove_tx_locks(
    resolved_store: &Path,
    branch: &BranchName,
) -> Result<ProveTxLocks, UcmCliError> {
    let disk_branch = UcmBranchName::parse(branch.as_str())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    // Strict canonical GC lock acquisition order (one shared `.gc.lock` barrier fd):
    // StoreWriteBarrier -> WorldStoreLock -> ProofCacheRootLock -> UcmBranchHeadLock
    let write_barrier = StoreWriteBarrier::acquire_existing(resolved_store)
        .map_err(|e| map_lock_acquire_err(e, "store write barrier"))?;
    let world_lock = WorldStoreLock::acquire_under_barrier(resolved_store, &write_barrier)
        .map_err(|e| map_lock_acquire_err(e, "world store lock"))?;
    let cache_lock =
        ProofCacheRootLock::acquire_existing_under_barrier(resolved_store, &write_barrier)
            .map_err(|e| map_lock_acquire_err(e, "proof cache root lock"))?;
    let branch_lock =
        UcmBranchHeadLock::acquire_under_barrier(resolved_store, &disk_branch, &write_barrier)
            .map_err(|e| map_lock_acquire_err(e, "ucm branch head lock"))?;
    Ok(ProveTxLocks {
        branch_lock,
        cache_lock,
        world_lock,
        _write_barrier: write_barrier,
    })
}

fn load_locked_world_state(
    sharded: &ShardedDiskBlobStore,
    resolved_store: &Path,
) -> Result<
    (
        AtomicWorldRootRef,
        Option<Blake3Hex32>,
        Option<WorldRootSnapshot>,
    ),
    UcmCliError,
> {
    let world_ref = AtomicWorldRootRef::open_existing(resolved_store.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let expected_world_root = world_ref
        .read_current()
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let existing_world = match &expected_world_root {
        Some(digest) => Some(load_world_root(sharded, digest).map_err(map_prove_test_store_err)?),
        None => None,
    };
    Ok((world_ref, expected_world_root, existing_world))
}

fn pareto_replay_summary(
    payload: &ProveParetoPayload,
) -> (ProveAuthOutcome, usize, Option<Blake3Hex32>) {
    match payload {
        ProveParetoPayload::StructuralUnadmitted(_) => {
            (ProveAuthOutcome::StructuralUnadmitted, 0usize, None)
        }
        ProveParetoPayload::ProofAdmitted {
            candidate: _,
            proof_table_blob,
            proof_table_bytes: _,
            replayed_symbol_count,
            auth_mode,
        } => (
            ProveAuthOutcome::from_live_mode(*auth_mode),
            *replayed_symbol_count,
            Some(proof_table_blob.clone()),
        ),
    }
}

fn commit_prove_transaction(
    ucm_store: &mut LocalOfflineStore,
    sharded: &mut ShardedDiskBlobStore,
    ctx: &ProveTxContext<'_>,
    verified: VerifiedProveInputs,
) -> Result<ProveTxOutcome, UcmCliError> {
    let locks = acquire_prove_tx_locks(ctx.resolved_store, ctx.branch)?;
    let (head_hash, current_snap) = read_and_verify_locked_branch_head(ucm_store, ctx)?;
    let (next_snap_opt, updated_paths, generation) = prepare_branch_update(
        current_snap,
        head_hash.clone(),
        ctx.expected_dag_root,
        &verified.npkg_v3_blob,
    )?;
    let (world_ref, expected_world_root, existing_world) =
        load_locked_world_state(sharded, ctx.resolved_store)?;
    let prev_cache_root = locks
        .cache_lock
        .read_root()
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, format!("read proof cache root: {e}")))?;

    let (auth_outcome, replayed_symbol_count, proof_table_blob) =
        pareto_replay_summary(&verified.pareto_payload);
    stage_prove_cas_blobs(ucm_store, sharded, &verified)?;
    let cache_receipt =
        put_proof_cache_entry(sharded, prev_cache_root.as_ref(), &verified.cache_entry)
            .map_err(map_prove_test_store_err)?;
    let new_cache_root = cache_receipt.new_cache_root().clone();
    let (world_to_commit, final_world_root, pareto_admitted_to_frontier) =
        stage_world_root_update(sharded, existing_world.as_ref(), verified.pareto_payload)?;
    let (snapshot_hash, branch_head_to_write) = match next_snap_opt {
        Some(ref next_snap) => {
            let hash = put_snapshot(ucm_store, next_snap).map_err(map_prove_test_store_err)?;
            (hash.clone(), Some(hash))
        }
        None => (head_hash, None),
    };

    commit_three_roots_under_locks(&RootCommitPlan {
        world_ref: &world_ref,
        world_lock: &locks.world_lock,
        cache_lock: &locks.cache_lock,
        branch_lock: &locks.branch_lock,
        prev_cache_root: prev_cache_root.as_ref(),
        new_cache_root: &new_cache_root,
        expected_world_root: expected_world_root.as_ref(),
        prev_world_snap: existing_world.as_ref(),
        world_to_commit: world_to_commit.as_ref(),
        branch_head_to_write: branch_head_to_write.as_ref(),
    })?;

    Ok(ProveTxOutcome {
        cache_root: new_cache_root,
        world_root: final_world_root,
        snapshot_hash,
        generation,
        pareto_admitted_to_frontier,
        auth_outcome,
        replayed_symbol_count,
        proof_table_blob,
        updated_paths,
    })
}

struct ProveReportData<'a> {
    inp: &'a ProveCliArgs,
    term_path: &'a str,
    dag_root: &'a Blake3Hex32,
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    semantics_blake3: &'a Blake3Hex32,
    npkg_v3_blob: &'a Blake3Hex32,
    proof_nld1_blob: &'a Blake3Hex32,
    tx: &'a ProveTxOutcome,
}

fn emit_prove_report(data: &ProveReportData<'_>) -> Result<(), UcmCliError> {
    let auth_outcome = data.tx.auth_outcome;
    let tier_str = auth_outcome.pareto_tier_str();
    let admission_note = auth_outcome.admission_note();
    let json_val = json!({
        "schema": UCM_PROVE_SCHEMA_V1,
        "ok": true,
        "term_path": data.term_path,
        "updated_paths": data.tx.updated_paths,
        "branch": data.inp.branch.as_str(),
        "dag_root": data.dag_root.to_hex(),
        "spec_id": data.spec_id.to_hex(),
        "abi_id": data.abi_id.to_hex(),
        "isa_tag": data.inp.isa_tag,
        "checker_id": data.inp.checker_id,
        "semantics_blake3": data.semantics_blake3.to_hex(),
        "npkg_v3_blob": data.npkg_v3_blob.to_hex(),
        "proof_nld1_blob": data.proof_nld1_blob.to_hex(),
        "proof_table_blob": data.tx.proof_table_blob.as_ref().map(Blake3Hex32::to_hex),
        "cache_root": data.tx.cache_root.to_hex(),
        "world_root": data.tx.world_root.to_hex(),
        "snapshot_hash": data.tx.snapshot_hash.to_hex(),
        "generation": data.tx.generation,
        "pareto_admission_tier": tier_str,
        "pareto_admitted_to_frontier": data.tx.pareto_admitted_to_frontier,
        "auth_mode": auth_outcome.auth_mode_str(),
        "live_nostd_kernel_replayed": auth_outcome.live_nostd_kernel_replayed(),
        "replayed_symbol_count": data.tx.replayed_symbol_count,
        "execution_admitted": false,
        "admission_note": admission_note,
    });
    let rows = [
        ("branch", data.inp.branch.as_str().to_string()),
        ("term_path", data.term_path.to_string()),
        ("spec_id", data.spec_id.to_hex()),
        ("abi_id", data.abi_id.to_hex()),
        ("isa_tag", data.inp.isa_tag.clone()),
        ("npkg_v3_blob", data.npkg_v3_blob.to_hex()),
        ("proof_nld1_blob", data.proof_nld1_blob.to_hex()),
        ("pareto_tier", tier_str.to_string()),
        ("auth_mode", auth_outcome.auth_mode_str().to_string()),
        ("cache_root", data.tx.cache_root.to_hex()),
        ("world_root", data.tx.world_root.to_hex()),
        ("snapshot_hash", data.tx.snapshot_hash.to_hex()),
    ];
    emit_ucm_report(data.inp.format, &json_val, "Noble UCM Prove", &rows)
}

fn reject_ambiguous_prove_hash(
    selector: &str,
    term_path: &str,
    aliases: &[String],
) -> Result<(), UcmCliError> {
    if selector.starts_with('#') && !aliases.is_empty() {
        return Err(UcmCliError::fail(
            E_NUCM_AMBIGUOUS_HASH,
            format!(
                "hash selector `{selector}` matches multiple aliases ({term_path}, {}); specify an \
                 explicit term path",
                aliases.join(", ")
            ),
        ));
    }
    Ok(())
}

/// CLI entrypoint for `noble ucm prove`.
pub fn run_ucm_prove_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_prove_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, mut ucm_store, mut sharded) =
        verify_and_open_existing_stores(&inp.store_dir)?;
    let (initial_head, initial_snap) =
        load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, initial_binding, aliases) =
        resolve_term_selector(&initial_snap, &inp.selector)?;
    reject_ambiguous_prove_hash(&inp.selector, &term_path, &aliases)?;

    let expected_dag_root = initial_binding.dag_root.clone();
    let expected_dag_blob = initial_binding.dag_blob.clone();
    let expected_digest =
        DagDigest::parse_hex(&expected_dag_root.to_hex()).map_err(map_flat_err)?;
    let _verified_prog = get_store_world_prog_dag(&sharded, &expected_dag_blob, expected_digest)
        .map_err(map_prove_test_store_err)?;

    let verified = validate_prove_artifacts(&inp, initial_binding, &term_path)?;
    verify_sibling_aliases_spec_id(
        &initial_snap,
        &expected_dag_root,
        &verified.spec_id,
        &term_path,
    )?;

    let spec_id = verified.spec_id.clone();
    let abi_id = verified.abi_id.clone();
    let semantics_blake3 = verified.semantics_blake3.clone();
    let npkg_v3_blob = verified.npkg_v3_blob.clone();
    let proof_nld1_blob = verified.proof_nld1_blob.clone();
    let tx = commit_prove_transaction(
        &mut ucm_store,
        &mut sharded,
        &ProveTxContext {
            resolved_store: &resolved_store,
            branch: &inp.branch,
            initial_head: &initial_head,
            term_path: &term_path,
            expected_dag_root: &expected_dag_root,
            expected_dag_blob: &expected_dag_blob,
            expected_initial_spec_id: &spec_id,
        },
        verified,
    )?;
    emit_prove_report(&ProveReportData {
        inp: &inp,
        term_path: &term_path,
        dag_root: &expected_dag_root,
        spec_id: &spec_id,
        abi_id: &abi_id,
        semantics_blake3: &semantics_blake3,
        npkg_v3_blob: &npkg_v3_blob,
        proof_nld1_blob: &proof_nld1_blob,
        tx: &tx,
    })
}

// ---------------------------------------------------------------------------
// 3. `noble ucm gc`
// ---------------------------------------------------------------------------

struct GcCliArgs {
    store_dir: PathBuf,
    history_policy: UcmGcHistoryPolicy,
    mode: GcExecutionMode,
    format: UcmOutputFormat,
}

const GC_PRESERVED_ERROR_CODES: &[&str] = &[
    E_GC_INVALID_HISTORY_LIMIT,
    "E_GC_LOCK_TIMEOUT",
    "E_GC_STORE_ROOT_MISMATCH",
    "E_UCM_GC_HISTORY_CYCLE",
    "E_UCM_GC_GENERATION_NON_MONOTONIC",
];

fn map_gc_core_err(err: CoreError) -> UcmCliError {
    let msg = err.to_string();
    for &code in GC_PRESERVED_ERROR_CODES {
        if msg.contains(code) {
            return UcmCliError::fail(code, msg);
        }
    }
    map_lock_acquire_err(err, "ucm gc")
}

fn parse_gc_history_policy(keep_last_raw: Option<&str>) -> Result<UcmGcHistoryPolicy, UcmCliError> {
    let Some(raw) = keep_last_raw else {
        return Ok(UcmGcHistoryPolicy::FullBounded);
    };
    let parsed = parse_u64_strict(raw, "--keep-last")?;
    let count = usize::try_from(parsed).map_err(|_| {
        UcmCliError::fail(
            E_GC_INVALID_HISTORY_LIMIT,
            format!(
                "{E_GC_INVALID_HISTORY_LIMIT}: --keep-last {parsed} outside \
                 1..={MAX_UCM_GC_HISTORY_DEPTH}"
            ),
        )
    })?;
    let policy = UcmGcHistoryPolicy::KeepLast(count);
    let _validated = policy.validated_limit().map_err(map_gc_core_err)?;
    Ok(policy)
}

fn parse_gc_cli_args(args: &[String]) -> Result<Option<GcCliArgs>, UcmCliError> {
    let cmd = "noble ucm gc";
    let mut store: Option<PathBuf> = None;
    let mut keep_last_raw: Option<String> = None;
    let mut dry_run = false;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_GC_USAGE,
        value_flags: GC_VALUE_FLAGS,
        bool_flags: &["--dry-run"],
        max_positionals: 0,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| {
            reject_flag_like_value(val, flag, cmd)?;
            match flag {
                "--store" => assign_once_path(&mut store, val, flag, cmd),
                "--keep-last" => assign_once_str(&mut keep_last_raw, val, flag, cmd),
                other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
            }
        },
        |flag| match flag {
            "--dry-run" => {
                if dry_run {
                    return Err(ucm_usage_err(format!("duplicate --dry-run for `{cmd}`")));
                }
                dry_run = true;
                Ok(())
            }
            other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
        },
    )?
    else {
        return Ok(None);
    };
    if !scanned.positionals.is_empty() {
        return Err(ucm_usage_err(UCM_GC_USAGE));
    }
    let store_dir = require_path_opt(&store, "--store <dir>", cmd)?;
    let history_policy = parse_gc_history_policy(keep_last_raw.as_deref())?;
    let mode = if dry_run {
        GcExecutionMode::DryRun
    } else {
        GcExecutionMode::Execute
    };
    Ok(Some(GcCliArgs {
        store_dir,
        history_policy,
        mode,
        format: scanned.format,
    }))
}

/// CLI entrypoint for `noble ucm gc`.
pub fn run_ucm_gc_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_gc_cli_args(args)? else {
        return Ok(());
    };
    let resolved_store = resolve_out_dir_path(&inp.store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    verify_existing_dir_no_symlinks(&resolved_store).map_err(|e| {
        UcmCliError::fail(E_NUCM_STORE, format!("store dir missing or invalid: {e}"))
    })?;
    let sharded = ShardedDiskBlobStore::open_existing(resolved_store.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let report = sharded
        .gc_store_with_policy(&resolved_store, inp.history_policy, inp.mode)
        .map_err(map_gc_core_err)?;

    let (policy_name, keep_last) = match inp.history_policy {
        UcmGcHistoryPolicy::FullBounded => ("full_bounded", None),
        UcmGcHistoryPolicy::KeepLast(n) => ("keep_last", Some(n)),
    };
    let is_dry_run = match inp.mode {
        GcExecutionMode::DryRun => true,
        GcExecutionMode::Execute => false,
    };
    let GcReport {
        retained_blobs,
        deleted_blobs,
        stale_tmps_deleted,
        reclaimed_bytes,
    } = report;
    let json_val = json!({
        "schema": UCM_GC_SCHEMA_V1,
        "ok": true,
        "store_dir": resolved_store.display().to_string(),
        "history_policy": policy_name,
        "keep_last": keep_last,
        "dry_run": is_dry_run,
        "retained_blobs": retained_blobs,
        "deleted_blobs": deleted_blobs,
        "stale_tmps_deleted": stale_tmps_deleted,
        "reclaimed_bytes": reclaimed_bytes,
        "execution_admitted": false,
    });
    let rows = [
        ("store_dir", resolved_store.display().to_string()),
        ("history_policy", policy_name.to_string()),
        ("dry_run", is_dry_run.to_string()),
        ("retained_blobs", retained_blobs.to_string()),
        ("deleted_blobs", deleted_blobs.to_string()),
        ("stale_tmps_deleted", stale_tmps_deleted.to_string()),
        ("reclaimed_bytes", reclaimed_bytes.to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM GC", &rows)
}

// ---------------------------------------------------------------------------
// 4. `noble ucm compile`
// ---------------------------------------------------------------------------

struct CompileCliArgs {
    selector: String,
    store_dir: PathBuf,
    out_path: PathBuf,
    branch: BranchName,
    format: UcmOutputFormat,
}

fn parse_compile_cli_args(args: &[String]) -> Result<Option<CompileCliArgs>, UcmCliError> {
    let cmd = "noble ucm compile";
    let mut store: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut branch_raw: Option<String> = None;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_COMPILE_USAGE,
        value_flags: COMPILE_VALUE_FLAGS,
        bool_flags: &[],
        max_positionals: 2,
    };
    let Some(mut scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| {
            reject_flag_like_value(val, flag, cmd)?;
            match flag {
                "--store" => assign_once_path(&mut store, val, flag, cmd),
                "--out" => assign_once_path(&mut out, val, flag, cmd),
                "--branch" => assign_once_str(&mut branch_raw, val, flag, cmd),
                other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
            }
        },
        |other| Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    )?
    else {
        return Ok(None);
    };
    if scanned.positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_COMPILE_USAGE));
    }
    let store_dir = require_path_opt(&store, "--store <dir>", cmd)?;
    let out_path = require_path_opt(&out, "--out <out.bin>", cmd)?;
    let branch = parse_branch_opt(branch_raw.as_deref())?;
    Ok(Some(CompileCliArgs {
        selector: scanned.positionals.remove(0),
        store_dir,
        out_path,
        branch,
        format: scanned.format,
    }))
}

/// CLI entrypoint for `noble ucm compile`.
pub fn run_ucm_compile_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_compile_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, ucm_store, sharded) = verify_and_open_existing_stores(&inp.store_dir)?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, binding, _aliases) = resolve_term_selector(&snap, &inp.selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let reconstructed = get_store_world_prog_dag(&sharded, &binding.dag_blob, expected_root)
        .map_err(map_prove_test_store_err)?;

    let fn_name = derive_view_fn_name(&term_path);
    let rendered = render_store_world_prog_view(&reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_COMPILE_FAILED,
                format!("failed projecting NFD1 term `{term_path}` for compile: {e}"),
            )
        })?;
    let artifact = compile_store_world_ssa_regalloc(&rendered, Some(&fn_name)).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_COMPILE_FAILED,
            format!("noble-lower compile failed for `{term_path}`: {e}"),
        )
    })?;

    let resolved_out = resolve_out_dir_path(&inp.out_path)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid --out path: {e}")))?;
    reject_symlink_in_path(&resolved_out, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink rejected for --out: {e}")))?;
    write_file_atomic_nofollow(&resolved_out, &artifact.text_bytes).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_IO,
            format!(
                "failed writing compiled output `{}`: {e}",
                resolved_out.display()
            ),
        )
    })?;

    let code_blake3 = Blake3Hex32::of_bytes(&artifact.text_bytes);
    let json_val = json!({
        "schema": UCM_COMPILE_SCHEMA_V1,
        "ok": true,
        "term_path": term_path,
        "branch": inp.branch.as_str(),
        "dag_root": binding.dag_root.to_hex(),
        "isa": UCM_COMPILE_ISA_X86_64_REGALLOC,
        "code_bytes": artifact.text_bytes.len(),
        "frame_bytes": artifact.frame_bytes,
        "code_blake3": code_blake3.to_hex(),
        "out_path": resolved_out.display().to_string(),
        "execution_admitted": false,
        "admission_note": UCM_COMPILE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", term_path),
        ("branch", inp.branch.as_str().to_string()),
        ("dag_root", binding.dag_root.to_hex()),
        ("isa", UCM_COMPILE_ISA_X86_64_REGALLOC.to_string()),
        ("code_bytes", artifact.text_bytes.len().to_string()),
        ("frame_bytes", artifact.frame_bytes.to_string()),
        ("code_blake3", code_blake3.to_hex()),
        ("out_path", resolved_out.display().to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Compile", &rows)
}
