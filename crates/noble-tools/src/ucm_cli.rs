#![forbid(unsafe_code)]
//! First-class Unison-style `noble ucm` CLI backed by `noble_store_core::ucm_namespace`,
//! `noble_store_core::flat_dag_store`, `noble_store_core::local_disk::LocalOfflineStore`,
//! and `crate::nfd1_view`.
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`,
//! ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Honest boundary: `noble ucm` manages content-addressed `NFD1` namespace snapshots,
//! reverse-dependency patches, hash-cached scratchpad runs, and `.npkg` v3 remote closure
//! bundles, always reporting `execution_admitted: false`. Executable RX sealing remains
//! strictly gated by typed Gate 17 `.npkg` v3 admission.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::time::Duration;

use noble_ssa_ast::{
    ast::{StoreWorldEntryPre, StoreWorldSsaProgram, WritableTableExtent},
    builtins::BuiltinCalleeResolver,
    parser::parse_store_world_ssa_with_resolver,
};
use noble_store_core::core::{
    decode_hex_bytes, reject_duplicate_json_keys, Blake3Hex32, MAX_BUNDLE_BYTES,
};
use noble_store_core::flat_dag_store::{
    get_store_world_prog_dag, put_flat_dag, E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH,
};
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, read_regular_file_nofollow_if_present, reject_symlink_in_path,
    resolve_out_dir_path, verify_existing_dir_no_symlinks, ReadRegularFileError,
};
use noble_store_core::local_disk::{
    write_file_atomic_nofollow, LocalOfflineStore, UcmBranchHeadLock, UcmBranchName,
};
use noble_store_core::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    add_term, alias_term, build_remote_closure_plan, diff_snapshots, find_terms, get_snapshot,
    is_npkg_v3_magic, merge_snapshots, move_term, preview_update_frontier, put_snapshot,
    update_term, verify_npkg_v3_container_bytes, verify_remote_closure_blobs, MergeConflict,
    MergeOutcome, NamespaceSnapshot, RemoteClosurePlan, TermBinding, TermMatch, TermQuery, UcmPath,
    E_UCM_CAPACITY_EXCEEDED, E_UCM_CLOSURE_BLOB_MISSING, E_UCM_CLOSURE_INVALID,
    E_UCM_GENERATION_REGRESSION, E_UCM_INVALID_NPKG_V3, E_UCM_INVALID_PATH, E_UCM_INVALID_QUERY,
    E_UCM_SNAPSHOT_NOT_FOUND, E_UCM_TERM_ALREADY_EXISTS, E_UCM_TERM_NOT_FOUND,
    E_UCM_WIRE_INVALID_UTF8, E_UCM_WIRE_MAGIC, E_UCM_WIRE_NON_CANONICAL, E_UCM_WIRE_TOO_LARGE,
    E_UCM_WIRE_TRAILING_BYTES, E_UCM_WIRE_TRUNCATED, MAX_UCM_CALLEE_ROOTS, MAX_UCM_CLOSURE_BLOBS,
    MAX_UCM_PATCHES, MAX_UCM_TERMS,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, FlatDagError, MAX_FLAT_DAG_BYTES};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::nfd1_view::{
    render_store_world_prog_view, validate_nfd1_view_fn_name, DagViewStyle,
    DEFAULT_NFD1_VIEW_FN_NAME, E_NFD1_VIEW_INVALID_FN_NAME, E_NFD1_VIEW_INVALID_PROG,
    E_NFD1_VIEW_INVALID_STYLE, E_NFD1_VIEW_PROJECTION_FAILED, E_NFD1_VIEW_UNSUPPORTED_ROOT,
};
use crate::workflow_cli::WorkflowError;

/// Shared fail-closed CLI error type for `noble ucm`.
pub type UcmCliError = WorkflowError;

/// Default namespace branch name when `--branch` is omitted.
pub const DEFAULT_UCM_BRANCH: &str = "main";

/// Maximum branch name byte length.
pub const MAX_UCM_BRANCH_BYTES: usize = 64;

/// Maximum byte length of a branch head file (`<64-hex>\n`).
const MAX_BRANCH_HEAD_BYTES: usize = 128;

/// Maximum byte length of a cached scratchpad JSON entry (`64 KiB`).
const MAX_SCRATCH_CACHE_BYTES: usize = 64 * 1024;

/// Domain separator for canonical program signature digests.
const UCM_SIG_DOMAIN: &[u8] = b"noble-ucm-signature/v1\0";

/// Default watch poll interval in milliseconds.
const DEFAULT_WATCH_INTERVAL_MS: u64 = 100;

/// Maximum watch poll interval in milliseconds (`60s`).
const MAX_WATCH_INTERVAL_MS: u64 = 60_000;

/// Maximum bounded `--max-events` value accepted by `noble ucm watch`.
const MAX_WATCH_EVENTS: usize = 10_000;

/// Maximum directory traversal depth for `noble ucm seed`.
const MAX_SEED_DIR_DEPTH: usize = 8;

/// Honest boundary admission note emitted on remote bundle pack/verify.
pub const UCM_REMOTE_ADMISSION_NOTE: &str =
    "Remote closure verifies BLAKE3 integrity and .npkg v3 structural layout only; \
     RX sealing remains strictly gated by typed Gate 17 .npkg v3 admission.";

/// Frozen JSON schema identifiers for `noble ucm` subcommands.
pub const UCM_INIT_SCHEMA_V1: &str = "noble.ucm-init.v1";
pub const UCM_ADD_SCHEMA_V1: &str = "noble.ucm-add.v1";
pub const UCM_UPDATE_SCHEMA_V1: &str = "noble.ucm-update.v1";
pub const UCM_MOVE_SCHEMA_V1: &str = "noble.ucm-move.v1";
pub const UCM_ALIAS_SCHEMA_V1: &str = "noble.ucm-alias.v1";
pub const UCM_VIEW_SCHEMA_V1: &str = "noble.ucm-view.v1";
pub const UCM_FIND_SCHEMA_V1: &str = "noble.ucm-find.v1";
pub const UCM_DIFF_SCHEMA_V1: &str = "noble.ucm-diff.v1";
pub const UCM_MERGE_SCHEMA_V1: &str = "noble.ucm-merge.v1";
pub const UCM_SCRATCH_SCHEMA_V1: &str = "noble.ucm-scratch.v1";
pub const UCM_SCRATCH_CACHE_SCHEMA_V1: &str = "noble.ucm-scratch-cache.v1";
pub const UCM_REMOTE_BUNDLE_SCHEMA_V1: &str = "noble.ucm-remote-bundle.v1";
pub const UCM_REMOTE_PACK_SCHEMA_V1: &str = "noble.ucm-remote-pack.v1";
pub const UCM_REMOTE_VERIFY_SCHEMA_V1: &str = "noble.ucm-remote-verify.v1";
pub const UCM_WATCH_SCHEMA_V1: &str = "noble.ucm-watch.v1";
pub const UCM_SEED_SCHEMA_V1: &str = "noble.ucm-seed.v1";
pub const UCM_SYNC_PUSH_SCHEMA_V1: &str = "noble.ucm-sync-push.v1";
pub const UCM_SYNC_PULL_SCHEMA_V1: &str = "noble.ucm-sync-pull.v1";

/// Machine-checkable error codes specific to `noble ucm` CLI operations.
pub const E_NUCM_USAGE: &str = "E_NUCM_USAGE";
pub const E_NUCM_IO: &str = "E_NUCM_IO";
pub const E_NUCM_INVALID_BRANCH: &str = "E_NUCM_INVALID_BRANCH";
pub const E_NUCM_BRANCH_EXISTS: &str = "E_NUCM_BRANCH_EXISTS";
pub const E_NUCM_BRANCH_NOT_FOUND: &str = "E_NUCM_BRANCH_NOT_FOUND";
pub const E_NUCM_BRANCH_CAS_MISMATCH: &str = "E_NUCM_BRANCH_CAS_MISMATCH";
pub const E_NUCM_BRANCH_LOCK_TIMEOUT: &str = "E_NUCM_BRANCH_LOCK_TIMEOUT";
pub const E_NUCM_INVALID_NSSA: &str = "E_NUCM_INVALID_NSSA";
pub const E_NUCM_STORE: &str = "E_NUCM_STORE";
pub const E_NUCM_JSON_ENCODE: &str = "E_NUCM_JSON_ENCODE";
pub const E_NUCM_AMBIGUOUS_HASH: &str = "E_NUCM_AMBIGUOUS_HASH";
pub const E_NUCM_MERGE_CONFLICT: &str = "E_NUCM_MERGE_CONFLICT";
pub const E_NUCM_SCRATCH_CACHE_CORRUPT: &str = "E_NUCM_SCRATCH_CACHE_CORRUPT";
pub const E_NUCM_REMOTE_BUNDLE_INVALID: &str = "E_NUCM_REMOTE_BUNDLE_INVALID";
pub const E_NUCM_REMOTE_TAMPER: &str = "E_NUCM_REMOTE_TAMPER";

/// Usage text for `noble ucm`.
pub const UCM_CLI_USAGE: &str = "\
usage: noble ucm <subcommand> [args...]
  noble ucm init --store <dir> [--branch main] [--json]
      Initialize a content-addressed namespace branch snapshot in <dir>.
  noble ucm add <file.nssa|file.nsrc> --as <path> --store <dir> [--branch main] [--spec-id <hex64>] [--callee-root <hex64>]... [--doc <summary>] [--json]
      Parse .nssa (or lower structured .nsrc), compute canonical signature_digest, store NFD1 DAG in CAS, and bind <path>.
  noble ucm update <file.nssa|file.nsrc> --as <path> --store <dir> [--branch main] [--spec-id <hex64>] \
[--callee-root <hex64>]... [--clear-callee-roots] [--doc <summary>] [--json]
      Update <path>, compute transitive reverse-dependency frontier and alpha-equivalence cutoff.
  noble ucm move <old.path> <new.path> --store <dir> [--branch main] [--json]
      Zero-cost namespace rename preserving exact dag_blob and dag_root.
  noble ucm alias <src.path> <alias.path> --store <dir> [--branch main] [--json]
      Zero-cost namespace alias preserving exact dag_blob and dag_root.
  noble ucm view <path|#hash_prefix> --store <dir> [--branch main] [--style nssa|rust|c|nssa-annotated] [--out <scratch.nssa>] [--json]
      Project a stored term directly from CAS via nfd1_view.
  noble ucm find --store <dir> [--branch main] [--prefix <p>] [--hash <hex>] [--sig <hex>] [--spec-id <hex>] [--json]
      Search namespace terms by path prefix, hash prefix, signature digest, or spec_id.
  noble ucm diff <branch_a> <branch_b> --store <dir> [--json]
      Compare two namespace branches, highlighting zero-cost same-hash renames.
  noble ucm merge --base <b0> --ours <b1> --theirs <b2> --into <out_branch> --store <dir> [--json]
      Conflict-free 3-way hash-addressed namespace merge (fail-closed on divergent hashes).
  noble ucm scratch <scratch.nssa> --as <path> --store <dir> [--branch main] [--once] [--json]
      Evaluate a scratchpad .nssa file against the hash-keyed scratch cache and branch frontier.
  noble ucm watch <scratch.nssa> --as <path> --store <dir> [--branch main] [--auto-update] [--interval-ms <N>] [--max-events <N>] [--once] [--json]
      Watch a scratchpad .nssa file with O(1) hash skip and optional atomic CAS auto-update.
  noble ucm seed --dir <kernels_dir> --store <dir> [--branch main] [--prefix <p>] [--json]
      Deterministically seed all valid StoreWorld .nssa kernels in <kernels_dir> in one atomic CAS commit.
  noble ucm sync-push --store <dir> --peer-store <dir> [--branch main] [--json]
      Push missing hash-verified Merkle closure blobs from --store to --peer-store monotonically.
  noble ucm sync-pull --store <dir> --peer-store <dir> [--branch main] [--json]
      Pull missing hash-verified Merkle closure blobs from --peer-store into --store monotonically.
  noble ucm remote-pack <path> --npkg <file.npkg> --store <dir> --out <bundle.json> [--branch main] [--json]
      Pack a term's NFD1 closure and verified .npkg v3 container into a remote transfer bundle.
  noble ucm remote-verify --bundle <bundle.json> --store <dir> [--json]
      Import missing closure blobs after full in-memory BLAKE3 + NFD1 + .npkg v3 verification (execution_admitted=false).
  noble ucm propagate --store <dir> [--branch main] [--from <hex64> --to <hex64>] [--dry-run] [--json]
      Propagate pending or explicit NFD1 callee root rewrites across callers, \
      clearing stale concrete .npkg v3 blobs and recording advisory equivalence provenance (reproof_required=true).
  noble ucm resolve <path|#hash> --store <dir> --isa <isa> [--max-stack <B>] [--max-steps <N>] \
[--ct <0..2>] [--allow-unadmitted-diagnostic] [--branch main] [--json]
      Resolve the Pareto-optimal proof-admitted implementation for a term's spec_id (fails closed unless --allow-unadmitted-diagnostic).
  noble ucm equiv-register --lhs <path|#hash> --rhs <path|#hash> --proof-blob <hex64> --store <dir> [--dep-cut-mask <u64>] [--branch main] [--json]
      Record an unverified CAS-blob equivalence advisory edge in the store Pareto/E-graph index.
  noble ucm lsp --store <dir> [--branch main]
      Start the bounded stdio JSON-RPC 2.0 Language Server Protocol daemon over the content-addressed UCM store.
  noble ucm cutoff-check <path|#hash> --store <dir> [--branch main] [--max-callee-stack <B>] [--json]
      Inspect which callers qualify for kernel-verified abstract-spec zero-reproof cutoff vs concrete reproof.
  noble ucm cache-put --store <dir> --kind <proof|fuzz|test> --dag-root <hex64> [flags...] [--json]
      Store a verified content-addressed NPC1 proof, silicon-fuzz, or pure-test cache receipt in the store HAMT.
  noble ucm cache-get --store <dir> --kind <proof|fuzz|test> --dag-root <hex64> [flags...] [--json]
      Look up a content-addressed NPC1 verification/test cache receipt by exact canonical key.
  noble ucm cache-stats --store <dir> [--json]
      Inspect content-addressed NPC1 proof/fuzz/test cache root and entry counts.
  noble ucm effects [path|#hash] --store <dir> [--branch main] [--max-effect <mask>] [--min-ct <0..2>] [--pure] [--json]
      Derive static NFD1 capability/effect masks and query or verify transitive capability attenuation.
  noble ucm test <path|#hash> --store <dir> [--args <u64,...>] [--branch main] [--no-cache] [--json]
      Deterministically evaluate a stored NFD1 term with O(1) NPC1 PureTest cache lookup and persistence.
  noble ucm prove <path|#hash> --store <dir> --npkg <file.npkg> --proof-nld1 <file.nld1> --isa <isa> --step-bound <N> --stack-bytes <B> \\
      --nanoda-stack <B> --con-ron-verified <bool> --leanchecker-verified <bool> [--checker-id <id>] [--spec-id <hex64>] [--abi-id <hex64>] \\
      [--ct <0..2>] [--admit-policy <policy.json> --lms-pubkey <pubkey.bin|hex> --base-ndjson <base.ndjson>] [--branch main] [--json]
      Ingest a verified .npkg v3 + NLD1 proof into NPC1 cache, Pareto frontier (ProofAdmitted with live Gate 17 policy), and branch binding.
  noble ucm gc --store <dir> [--keep-last <N>] [--dry-run] [--json]
      Run unified fail-closed store garbage collection across all roots with bounded UCM snapshot history compaction.
  noble ucm compile <path|#hash> --store <dir> --out <out.bin> [--branch main] [--json]
      Compile a verified CAS NFD1 StoreWorld term directly via untrusted noble-lower to raw x86-64 bytes (execution_admitted=false).";

/// Closed output format selector for `noble ucm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UcmOutputFormat {
    Text,
    Json,
}

/// Validated symlink-safe branch name (`[a-z0-9]` at start/end, internal `[a-z0-9._-]`, no `..`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct BranchName(String);

impl BranchName {
    pub(crate) fn parse(raw: &str) -> Result<Self, UcmCliError> {
        let bytes = raw.as_bytes();
        if bytes.is_empty() || bytes.len() > MAX_UCM_BRANCH_BYTES {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!("branch name `{raw}` length outside 1..={MAX_UCM_BRANCH_BYTES}"),
            ));
        }
        let first_ok = matches!(bytes[0], b'a'..=b'z' | b'0'..=b'9');
        let last_ok = matches!(bytes[bytes.len() - 1], b'a'..=b'z' | b'0'..=b'9');
        if !first_ok || !last_ok {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!(
                    "branch name `{raw}` must start and end with lowercase ASCII alphanumeric [a-z0-9]"
                ),
            ));
        }
        if raw.contains("..") {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!("branch name `{raw}` contains forbidden `..` sequence"),
            ));
        }
        if !bytes
            .iter()
            .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b'-'))
        {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!("branch name `{raw}` must contain only [a-z0-9._-]"),
            ));
        }
        Ok(Self(raw.to_string()))
    }

    pub(crate) fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

/// Compute canonical domain-separated signature digest from a parsed [`StoreWorldSsaProgram`]'s
/// parameter arity, return word type, and entry precondition contracts (independent of body/name).
#[must_use]
pub fn compute_program_signature_digest(prog: &StoreWorldSsaProgram) -> Blake3Hex32 {
    let mut hasher = blake3::Hasher::new();
    hasher.update(UCM_SIG_DOMAIN);
    hasher.update(&(prog.arity() as u64).to_le_bytes());
    hasher.update(b"ret:u64\0");
    hash_entry_pre_signature(&mut hasher, prog.entry_pre());
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

fn hash_entry_pre_signature(hasher: &mut blake3::Hasher, entry_pre: &StoreWorldEntryPre) {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = entry_pre;
    hasher.update(&[if *has_world_token { 1u8 } else { 0u8 }]);
    hash_u64_pairs(hasher, readable_const);
    hash_u64_pairs(hasher, writable_const);
    hash_u64_triples(hasher, readable_slices);

    let mut wt: Vec<(usize, usize, u64, u64)> = writable_tables
        .iter()
        .map(|t| {
            let WritableTableExtent {
                ptr_arg,
                cap_arg,
                elem_stride,
                max_cap,
            } = *t;
            (ptr_arg, cap_arg, elem_stride, max_cap)
        })
        .collect();
    wt.sort_unstable();
    hasher.update(&(wt.len() as u64).to_le_bytes());
    for (ptr_arg, cap_arg, elem_stride, max_cap) in wt {
        hasher.update(&(ptr_arg as u64).to_le_bytes());
        hasher.update(&(cap_arg as u64).to_le_bytes());
        hasher.update(&elem_stride.to_le_bytes());
        hasher.update(&max_cap.to_le_bytes());
    }
    hash_arg_bounds(hasher, arg_bounds);
}

fn hash_u64_pairs(hasher: &mut blake3::Hasher, items: &[(usize, u64)]) {
    let mut sorted = items.to_vec();
    sorted.sort_unstable();
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for (a, b) in sorted {
        hasher.update(&(a as u64).to_le_bytes());
        hasher.update(&b.to_le_bytes());
    }
}

fn hash_u64_triples(hasher: &mut blake3::Hasher, items: &[(usize, usize, u64)]) {
    let mut sorted = items.to_vec();
    sorted.sort_unstable();
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for (a, b, c) in sorted {
        hasher.update(&(a as u64).to_le_bytes());
        hasher.update(&(b as u64).to_le_bytes());
        hasher.update(&c.to_le_bytes());
    }
}

fn hash_arg_bounds(hasher: &mut blake3::Hasher, items: &[(usize, u64, u64)]) {
    let mut sorted = items.to_vec();
    sorted.sort_unstable();
    hasher.update(&(sorted.len() as u64).to_le_bytes());
    for (a, lo, hi) in sorted {
        hasher.update(&(a as u64).to_le_bytes());
        hasher.update(&lo.to_le_bytes());
        hasher.update(&hi.to_le_bytes());
    }
}

/// Top-level CLI entrypoint for `noble ucm <subcommand> [args...]`.
pub fn run_ucm_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!("{UCM_CLI_USAGE}");
        return Err(ucm_usage_err("missing subcommand for `noble ucm`"));
    };
    let rest = &args[1..];
    match sub {
        "-h" | "--help" | "help" => {
            println!("{UCM_CLI_USAGE}");
            Ok(())
        }
        "init" => run_ucm_init(rest),
        "add" => run_ucm_add(rest),
        "update" => run_ucm_update(rest),
        "move" => run_ucm_move(rest),
        "alias" => run_ucm_alias(rest),
        "view" => run_ucm_view(rest),
        "find" => run_ucm_find(rest),
        "diff" => run_ucm_diff(rest),
        "merge" => run_ucm_merge(rest),
        "scratch" => run_ucm_scratch(rest),
        "watch" => run_ucm_watch(rest),
        "seed" => run_ucm_seed(rest),
        "sync-push" => run_ucm_sync(rest, SyncDirection::Push),
        "sync-pull" => run_ucm_sync(rest, SyncDirection::Pull),
        "remote-pack" => run_ucm_remote_pack(rest),
        "remote-verify" => run_ucm_remote_verify(rest),
        "propagate" => crate::ucm_propagate_cli::run_ucm_propagate_cli(rest),
        "resolve" => crate::ucm_propagate_cli::run_ucm_resolve_cli(rest),
        "equiv-register" => crate::ucm_propagate_cli::run_ucm_equiv_register_cli(rest),
        "lsp" => crate::ucm_lsp::run_ucm_lsp_cli(rest),
        "cutoff-check" => crate::ucm_cutoff_cli::run_ucm_cutoff_check_cli(rest),
        "cache-put" => crate::ucm_cache_cli::run_ucm_cache_put_cli(rest),
        "cache-get" => crate::ucm_cache_cli::run_ucm_cache_get_cli(rest),
        "cache-stats" => crate::ucm_cache_cli::run_ucm_cache_stats_cli(rest),
        "effects" => crate::ucm_effects_cli::run_ucm_effects_cli(rest),
        "test" => crate::ucm_prove_test_cli::run_ucm_test_cli(rest),
        "prove" => crate::ucm_prove_test_cli::run_ucm_prove_cli(rest),
        "gc" => crate::ucm_prove_test_cli::run_ucm_gc_cli(rest),
        "compile" => crate::ucm_prove_test_cli::run_ucm_compile_cli(rest),
        other => {
            eprintln!("{UCM_CLI_USAGE}");
            Err(ucm_usage_err(format!(
                "unknown subcommand `{other}` for `noble ucm`"
            )))
        }
    }
}

const F_STORE: u32 = 1 << 0;
const F_BRANCH: u32 = 1 << 1;
const F_AS: u32 = 1 << 2;
const F_SPEC_ID: u32 = 1 << 3;
const F_CALLEE_ROOT: u32 = 1 << 4;
const F_CLEAR_CALLEE_ROOTS: u32 = 1 << 5;
const F_DOC: u32 = 1 << 6;
const F_STYLE: u32 = 1 << 7;
const F_OUT: u32 = 1 << 8;
const F_PREFIX: u32 = 1 << 9;
const F_HASH: u32 = 1 << 10;
const F_SIG: u32 = 1 << 11;
const F_BASE: u32 = 1 << 12;
const F_OURS: u32 = 1 << 13;
const F_THEIRS: u32 = 1 << 14;
const F_INTO: u32 = 1 << 15;
const F_NPKG: u32 = 1 << 16;
const F_BUNDLE: u32 = 1 << 17;
const F_ONCE: u32 = 1 << 18;
const F_AUTO_UPDATE: u32 = 1 << 19;
const F_INTERVAL_MS: u32 = 1 << 20;
const F_MAX_EVENTS: u32 = 1 << 21;
const F_DIR: u32 = 1 << 22;
const F_PEER_STORE: u32 = 1 << 23;

struct ParsedUcmFlags {
    positionals: Vec<String>,
    store: Option<PathBuf>,
    branch: Option<String>,
    as_path: Option<String>,
    spec_id: Option<String>,
    callee_roots: Vec<String>,
    clear_callee_roots: bool,
    doc: Option<String>,
    style: Option<String>,
    out: Option<PathBuf>,
    prefix: Option<String>,
    hash: Option<String>,
    sig: Option<String>,
    base: Option<String>,
    ours: Option<String>,
    theirs: Option<String>,
    into: Option<String>,
    npkg: Option<PathBuf>,
    bundle: Option<PathBuf>,
    once: bool,
    auto_update: bool,
    interval_ms: Option<String>,
    max_events: Option<String>,
    dir: Option<PathBuf>,
    peer_store: Option<PathBuf>,
    format: UcmOutputFormat,
    help: bool,
}

impl ParsedUcmFlags {
    const fn new() -> Self {
        Self {
            positionals: Vec::new(),
            store: None,
            branch: None,
            as_path: None,
            spec_id: None,
            callee_roots: Vec::new(),
            clear_callee_roots: false,
            doc: None,
            style: None,
            out: None,
            prefix: None,
            hash: None,
            sig: None,
            base: None,
            ours: None,
            theirs: None,
            into: None,
            npkg: None,
            bundle: None,
            once: false,
            auto_update: false,
            interval_ms: None,
            max_events: None,
            dir: None,
            peer_store: None,
            format: UcmOutputFormat::Text,
            help: false,
        }
    }
}

fn flag_bit(flag: &str) -> Option<u32> {
    match flag {
        "--store" => Some(F_STORE),
        "--branch" => Some(F_BRANCH),
        "--as" => Some(F_AS),
        "--spec-id" => Some(F_SPEC_ID),
        "--callee-root" => Some(F_CALLEE_ROOT),
        "--clear-callee-roots" => Some(F_CLEAR_CALLEE_ROOTS),
        "--doc" => Some(F_DOC),
        "--style" => Some(F_STYLE),
        "--out" => Some(F_OUT),
        "--prefix" => Some(F_PREFIX),
        "--hash" => Some(F_HASH),
        "--sig" => Some(F_SIG),
        "--base" => Some(F_BASE),
        "--ours" => Some(F_OURS),
        "--theirs" => Some(F_THEIRS),
        "--into" => Some(F_INTO),
        "--npkg" => Some(F_NPKG),
        "--bundle" => Some(F_BUNDLE),
        "--once" => Some(F_ONCE),
        "--auto-update" => Some(F_AUTO_UPDATE),
        "--interval-ms" => Some(F_INTERVAL_MS),
        "--max-events" => Some(F_MAX_EVENTS),
        "--dir" => Some(F_DIR),
        "--peer-store" => Some(F_PEER_STORE),
        _ => None,
    }
}

fn check_flag_allowed(flag: &str, allowed: u32, cmd: &str) -> Result<(), UcmCliError> {
    match flag_bit(flag) {
        Some(bit) if (allowed & bit) != 0 => Ok(()),
        _ => Err(ucm_usage_err(format!(
            "flag `{flag}` is not applicable to `{cmd}`"
        ))),
    }
}

fn push_positional_arg(
    parsed: &mut ParsedUcmFlags,
    other: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if other.is_empty() {
        return Err(ucm_usage_err(format!(
            "empty positional argument for `{cmd}`"
        )));
    }
    if parsed.positionals.len() >= 8 {
        return Err(ucm_usage_err(format!(
            "too many positional arguments for `{cmd}`"
        )));
    }
    parsed.positionals.push(other.to_string());
    Ok(())
}

fn parse_ucm_flags(
    args: &[String],
    cmd: &str,
    allowed: u32,
) -> Result<ParsedUcmFlags, UcmCliError> {
    let mut parsed = ParsedUcmFlags::new();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                parsed.help = true;
                i = i.saturating_add(1);
            }
            "--json" => {
                parsed.format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--once" | "--clear-callee-roots" | "--auto-update" => {
                check_flag_allowed(arg, allowed, cmd)?;
                match arg {
                    "--once" => parsed.once = true,
                    "--clear-callee-roots" => parsed.clear_callee_roots = true,
                    "--auto-update" => parsed.auto_update = true,
                    _ => {}
                }
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--as" | "--spec-id" | "--callee-root" | "--doc"
            | "--style" | "--out" | "--prefix" | "--hash" | "--sig" | "--base" | "--ours"
            | "--theirs" | "--into" | "--npkg" | "--bundle" | "--interval-ms" | "--max-events"
            | "--dir" | "--peer-store" => {
                check_flag_allowed(arg, allowed, cmd)?;
                let val = args
                    .get(i.saturating_add(1))
                    .ok_or_else(|| ucm_usage_err(format!("{arg} requires a value for `{cmd}`")))?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before flag `{val}` for `{cmd}`"
                    )));
                }
                assign_ucm_flag(&mut parsed, arg, val, cmd)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = split_ucm_eq_flag(other) {
                    check_flag_allowed(flag, allowed, cmd)?;
                    assign_ucm_flag(&mut parsed, flag, val, cmd)?;
                } else if other.starts_with('-') {
                    return Err(ucm_usage_err(format!(
                        "unknown argument `{other}` for `{cmd}`"
                    )));
                } else {
                    push_positional_arg(&mut parsed, other, cmd)?;
                }
                i = i.saturating_add(1);
            }
        }
    }
    Ok(parsed)
}

fn split_ucm_eq_flag(raw: &str) -> Option<(&str, &str)> {
    let (flag, val) = raw.split_once('=')?;
    match flag {
        "--store" | "--branch" | "--as" | "--spec-id" | "--callee-root" | "--doc" | "--style"
        | "--out" | "--prefix" | "--hash" | "--sig" | "--base" | "--ours" | "--theirs"
        | "--into" | "--npkg" | "--bundle" | "--interval-ms" | "--max-events" | "--dir"
        | "--peer-store" => Some((flag, val)),
        _ => None,
    }
}

fn assign_ucm_flag(
    parsed: &mut ParsedUcmFlags,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    match flag {
        "--store" => assign_once_path(&mut parsed.store, val, flag, cmd),
        "--branch" => assign_once_str(&mut parsed.branch, val, flag, cmd),
        "--as" => assign_once_str(&mut parsed.as_path, val, flag, cmd),
        "--spec-id" => assign_once_str(&mut parsed.spec_id, val, flag, cmd),
        "--callee-root" => {
            if parsed.callee_roots.len() >= MAX_UCM_CALLEE_ROOTS {
                return Err(UcmCliError::fail(
                    E_UCM_CAPACITY_EXCEEDED,
                    format!("exceeded maximum {MAX_UCM_CALLEE_ROOTS} --callee-root flags"),
                ));
            }
            parsed.callee_roots.push(val.to_string());
            Ok(())
        }
        "--doc" => assign_once_str(&mut parsed.doc, val, flag, cmd),
        "--style" => assign_once_str(&mut parsed.style, val, flag, cmd),
        "--out" => assign_once_path(&mut parsed.out, val, flag, cmd),
        "--prefix" => assign_once_str(&mut parsed.prefix, val, flag, cmd),
        "--hash" => assign_once_str(&mut parsed.hash, val, flag, cmd),
        "--sig" => assign_once_str(&mut parsed.sig, val, flag, cmd),
        "--base" => assign_once_str(&mut parsed.base, val, flag, cmd),
        "--ours" => assign_once_str(&mut parsed.ours, val, flag, cmd),
        "--theirs" => assign_once_str(&mut parsed.theirs, val, flag, cmd),
        "--into" => assign_once_str(&mut parsed.into, val, flag, cmd),
        "--npkg" => assign_once_path(&mut parsed.npkg, val, flag, cmd),
        "--bundle" => assign_once_path(&mut parsed.bundle, val, flag, cmd),
        "--interval-ms" => assign_once_str(&mut parsed.interval_ms, val, flag, cmd),
        "--max-events" => assign_once_str(&mut parsed.max_events, val, flag, cmd),
        "--dir" => assign_once_path(&mut parsed.dir, val, flag, cmd),
        "--peer-store" => assign_once_path(&mut parsed.peer_store, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn assign_once_val<'a, T>(
    slot: &mut Option<T>,
    val: &'a str,
    flag: &str,
    cmd: &str,
    convert: impl FnOnce(&'a str) -> T,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(convert(val));
    Ok(())
}

pub(crate) fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    assign_once_val(slot, val, flag, cmd, |s| s.to_string())
}

pub(crate) fn assign_once_path(
    slot: &mut Option<PathBuf>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    assign_once_val(slot, val, flag, cmd, PathBuf::from)
}

pub(crate) fn require_str_opt<'a>(
    opt: &'a Option<String>,
    flag: &str,
    cmd: &str,
) -> Result<&'a str, UcmCliError> {
    opt.as_deref()
        .ok_or_else(|| ucm_usage_err(format!("missing required `{flag}` for `{cmd}`")))
}

pub(crate) fn require_path_opt(
    opt: &Option<PathBuf>,
    flag: &str,
    cmd: &str,
) -> Result<PathBuf, UcmCliError> {
    opt.clone()
        .ok_or_else(|| ucm_usage_err(format!("missing required `{flag}` for `{cmd}`")))
}

pub(crate) fn parse_u64_strict(raw: &str, flag: &str) -> Result<u64, UcmCliError> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(ucm_usage_err(format!("invalid hex u64 {flag} `{raw}`")));
        }
        u64::from_str_radix(hex, 16)
            .map_err(|e| ucm_usage_err(format!("invalid hex u64 {flag} `{raw}`: {e}")))
    } else {
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ucm_usage_err(format!("invalid u64 {flag} `{raw}`")));
        }
        raw.parse::<u64>()
            .map_err(|e| ucm_usage_err(format!("invalid u64 {flag} `{raw}`: {e}")))
    }
}

pub(crate) fn parse_bool_strict(raw: &str, flag: &str) -> Result<bool, UcmCliError> {
    match raw {
        "true" | "1" => Ok(true),
        "false" | "0" => Ok(false),
        other => Err(ucm_usage_err(format!(
            "invalid boolean {flag} `{other}` (expected true|false)"
        ))),
    }
}

pub(crate) fn parse_branch_opt(raw: Option<&str>) -> Result<BranchName, UcmCliError> {
    let name = match raw {
        Some(name) => name,
        None => DEFAULT_UCM_BRANCH,
    };
    BranchName::parse(name)
}

pub(crate) fn map_lock_acquire_err(
    err: noble_store_core::core::CoreError,
    label: &str,
) -> UcmCliError {
    let msg = err.to_string();
    let code = if msg.contains("E_NPC1_CACHE_LOCK_TIMEOUT") {
        "E_NPC1_CACHE_LOCK_TIMEOUT"
    } else if msg.contains("E_UCM_BRANCH_LOCK_TIMEOUT") {
        E_NUCM_BRANCH_LOCK_TIMEOUT
    } else if msg.contains("E_WORLD_STORE_LOCK_TIMEOUT") {
        "E_WORLD_STORE_LOCK_TIMEOUT"
    } else if msg.contains("E_GC_LOCK_TIMEOUT") {
        "E_GC_LOCK_TIMEOUT"
    } else {
        E_NUCM_IO
    };
    UcmCliError::fail(code, format!("acquire {label}: {msg}"))
}

fn require_store(parsed: &ParsedUcmFlags, cmd: &str) -> Result<PathBuf, UcmCliError> {
    require_path_opt(&parsed.store, "--store <dir>", cmd)
}

fn resolve_branch(parsed: &ParsedUcmFlags) -> Result<BranchName, UcmCliError> {
    parse_branch_opt(parsed.branch.as_deref())
}

fn branch_head_path(store_dir: &Path, branch: &BranchName) -> Result<PathBuf, UcmCliError> {
    let root = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    let full = root
        .join("ucm-branches")
        .join(format!("{}.head", branch.as_str()));
    reject_symlink_in_path(&full, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in branch head path: {e}")))?;
    Ok(full)
}

fn scratch_cache_path(store_dir: &Path, dag_root_hex: &str) -> Result<PathBuf, UcmCliError> {
    let root = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    let full = root
        .join("ucm-scratch-cache")
        .join(format!("{dag_root_hex}.json"));
    reject_symlink_in_path(&full, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in scratch cache path: {e}")))?;
    Ok(full)
}

pub(crate) fn commit_branch_head_cas_inner(
    store_dir: &Path,
    branch: &BranchName,
    expected_prev: Option<&Blake3Hex32>,
    next: &Blake3Hex32,
) -> Result<(), UcmCliError> {
    let disk_branch = UcmBranchName::parse(branch.as_str())
        .map_err(|e| UcmCliError::fail(E_NUCM_INVALID_BRANCH, e.to_string()))?;
    let lock = UcmBranchHeadLock::acquire(store_dir, &disk_branch)
        .map_err(|e| map_lock_acquire_err(e, "ucm branch head lock"))?;
    let current = read_branch_head_if_present(store_dir, branch)?;
    if current.as_ref() != expected_prev {
        let exp_s = match expected_prev {
            Some(d) => d.to_hex(),
            None => "none".to_string(),
        };
        let cur_s = match current.as_ref() {
            Some(d) => d.to_hex(),
            None => "none".to_string(),
        };
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "concurrent update on branch `{}`: expected head={exp_s}, observed head={cur_s}",
                branch.as_str()
            ),
        ));
    }
    lock.write_head(next)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write branch head: {e}")))
}

/// Atomically advance `<store>/ucm-branches/<branch>.head` under an exclusive `O_NOFOLLOW`
/// lockfile only when the observed head matches `expected_prev` (compare-and-swap).
pub fn commit_branch_head_cas(
    store_dir: &Path,
    branch: &str,
    expected_prev: Option<&Blake3Hex32>,
    next: &Blake3Hex32,
) -> Result<(), UcmCliError> {
    let parsed_branch = BranchName::parse(branch)?;
    commit_branch_head_cas_inner(store_dir, &parsed_branch, expected_prev, next)
}

pub(crate) fn read_branch_head_if_present(
    store_dir: &Path,
    branch: &BranchName,
) -> Result<Option<Blake3Hex32>, UcmCliError> {
    let path = branch_head_path(store_dir, branch)?;
    let raw = match read_regular_file_nofollow_if_present(&path, MAX_BRANCH_HEAD_BYTES) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return Ok(None),
        Err(ReadRegularFileError::SymlinkAttack(msg)) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!(
                    "symlink rejected for branch head `{}`: {msg}",
                    path.display()
                ),
            ));
        }
        Err(ReadRegularFileError::Other) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!(
                    "failed reading regular branch head `{}` within {MAX_BRANCH_HEAD_BYTES} bytes",
                    path.display()
                ),
            ));
        }
    };
    let text = String::from_utf8(raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_IO,
            format!("branch head `{}` is not valid UTF-8: {e}", path.display()),
        )
    })?;
    let digest = Blake3Hex32::parse_hex(text.trim()).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_STORE,
            format!("corrupt branch head `{}`: {e}", branch.as_str()),
        )
    })?;
    Ok(Some(digest))
}

pub(crate) fn open_existing_store_if_present(
    store_dir: &Path,
) -> Result<Option<LocalOfflineStore>, UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    reject_symlink_in_path(&resolved, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in store path: {e}")))?;
    match fs::symlink_metadata(&resolved) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!("stat store dir `{}`: {e}", resolved.display()),
            ));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!(
                        "store path `{}` is not a non-symlink directory",
                        resolved.display()
                    ),
                ));
            }
        }
    }
    let blobs_dir = resolved.join("blobs");
    match fs::symlink_metadata(&blobs_dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!("stat store blobs dir `{}`: {e}", blobs_dir.display()),
            ));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!(
                        "store blobs path `{}` is not a non-symlink directory",
                        blobs_dir.display()
                    ),
                ));
            }
        }
    }
    let store = LocalOfflineStore::open_existing(resolved)
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    Ok(Some(store))
}

pub(crate) fn load_branch_snapshot(
    store: &LocalOfflineStore,
    store_dir: &Path,
    branch: &BranchName,
) -> Result<(Blake3Hex32, NamespaceSnapshot), UcmCliError> {
    let head = match read_branch_head_if_present(store_dir, branch)? {
        Some(digest) => digest,
        None => {
            return Err(UcmCliError::fail(
                E_NUCM_BRANCH_NOT_FOUND,
                format!(
                    "branch `{}` not initialized in `{}` (run `noble ucm init`)",
                    branch.as_str(),
                    store_dir.display()
                ),
            ));
        }
    };
    let snap = get_snapshot(store, &head).map_err(map_store_err)?;
    Ok((head, snap))
}

pub(crate) struct LoweredNssaProgram {
    pub(crate) prog: StoreWorldSsaProgram,
    pub(crate) arena: FlatDagArena,
    pub(crate) signature_digest: Blake3Hex32,
    pub(crate) dag_root: Blake3Hex32,
    pub(crate) wire_bytes: Vec<u8>,
    pub(crate) wire_blob_blake3: Blake3Hex32,
    pub(crate) structured_source_blake3: Option<String>,
}

pub(crate) fn is_nsrc_path_or_uri(label_path: &Path) -> bool {
    if label_path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("nsrc"))
    {
        return true;
    }
    let raw = label_path.to_string_lossy();
    let without_query = raw.split(['?', '#']).next().unwrap_or(raw.as_ref());
    without_query
        .rsplit('.')
        .next()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("nsrc"))
}

pub(crate) fn has_structured_nsrc_header(source: &str) -> bool {
    for raw_line in source.lines() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.starts_with("#[repr(packed)]") || trimmed.starts_with("enum ") {
            return true;
        }
        if trimmed.starts_with("@pre(")
            || trimmed.starts_with("@post(")
            || trimmed.starts_with("@requires(")
            || trimmed.starts_with("@ensures(")
        {
            return true;
        }
        if let Some(after_fn) = trimmed.strip_prefix("fn ") {
            if let (Some(open), Some(close)) = (after_fn.find('('), after_fn.find(')')) {
                if close > open {
                    let params = &after_fn[open.saturating_add(1)..close];
                    if !params.trim().is_empty() && !params.contains('%') {
                        return true;
                    }
                }
            }
            return false;
        }
        if trimmed.starts_with("@pre ") && trimmed.contains('(') && trimmed.contains(')') {
            return true;
        }
        if trimmed.starts_with("@pre ") {
            continue;
        }
        return false;
    }
    false
}

pub(crate) fn parse_and_lower_nssa_bytes(
    label_path: &Path,
    raw: &[u8],
) -> Result<LoweredNssaProgram, UcmCliError> {
    let source = core::str::from_utf8(raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_INVALID_NSSA,
            format!("`{}` is not valid UTF-8: {e}", label_path.display()),
        )
    })?;
    let (nssa_owned, structured_source_blake3) =
        if is_nsrc_path_or_uri(label_path) || has_structured_nsrc_header(source) {
            let lowered_nsrc = noble_lower::structured_frontend::lower_structured_to_nssa(source)
                .map_err(|e| {
                UcmCliError::fail(
                    e.code(),
                    format!(
                        "failed lowering `{}` as structured .nsrc: {e}",
                        label_path.display()
                    ),
                )
            })?;
            (
                Some(lowered_nsrc.nssa_source().to_string()),
                Some(lowered_nsrc.structured_source_blake3().as_str().to_string()),
            )
        } else {
            (None, None)
        };
    let effective_source = match nssa_owned.as_deref() {
        Some(s) => s,
        None => source,
    };
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(effective_source, &resolver).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_INVALID_NSSA,
            format!(
                "failed parsing `{}` as StoreWorld .nssa: {e}",
                label_path.display()
            ),
        )
    })?;
    let signature_digest = compute_program_signature_digest(&prog);
    let arena = FlatDagArena::from_store_world_prog(&prog).map_err(map_flat_err)?;
    let wire_bytes = arena.encode_nfd1().map_err(map_flat_err)?;
    let wire_blob_blake3 = Blake3Hex32::of_bytes(&wire_bytes);
    let dag_root = Blake3Hex32::from_bytes(*arena.root_digest().as_bytes());
    Ok(LoweredNssaProgram {
        prog,
        arena,
        signature_digest,
        dag_root,
        wire_bytes,
        wire_blob_blake3,
        structured_source_blake3,
    })
}

fn parse_and_lower_nssa(path: &Path) -> Result<LoweredNssaProgram, UcmCliError> {
    let raw = read_bounded_file(path, MAX_FLAT_DAG_BYTES, ".nssa input")?;
    parse_and_lower_nssa_bytes(path, &raw)
}

pub(crate) fn parse_optional_hex32(
    raw: Option<&str>,
    flag: &str,
) -> Result<Option<Blake3Hex32>, UcmCliError> {
    match raw {
        None => Ok(None),
        Some(hex) => {
            let parsed = Blake3Hex32::parse_hex(hex)
                .map_err(|e| ucm_usage_err(format!("invalid {flag} digest `{hex}`: {e}")))?;
            Ok(Some(parsed))
        }
    }
}

fn parse_callee_roots(raws: &[String]) -> Result<Vec<Blake3Hex32>, UcmCliError> {
    let mut set: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for raw in raws {
        let digest = Blake3Hex32::parse_hex(raw)
            .map_err(|e| ucm_usage_err(format!("invalid --callee-root digest `{raw}`: {e}")))?;
        set.insert(digest);
    }
    Ok(set.into_iter().collect())
}

fn run_ucm_init(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm init", F_STORE | F_BRANCH)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(
            "unexpected positional argument for `noble ucm init`",
        ));
    }
    let store_dir = require_store(&parsed, "noble ucm init")?;
    let branch = resolve_branch(&parsed)?;
    if read_branch_head_if_present(&store_dir, &branch)?.is_some() {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_EXISTS,
            format!("branch `{}` already exists", branch.as_str()),
        ));
    }
    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;

    let snap = NamespaceSnapshot::empty();
    let digest = put_snapshot(&mut store, &snap).map_err(map_store_err)?;
    commit_branch_head_cas_inner(&store_dir, &branch, None, &digest)?;

    let json_val = json!({
        "schema": UCM_INIT_SCHEMA_V1,
        "ok": true,
        "store_dir": store_dir.display().to_string(),
        "branch": branch.as_str(),
        "snapshot_digest": digest.to_hex(),
        "generation": snap.generation,
        "term_count": snap.terms.len(),
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("snapshot_digest", digest.to_hex()),
        ("generation", snap.generation.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Init", &rows)
}

struct TermMutateInput {
    file_path: PathBuf,
    ucm_path: UcmPath,
    store_dir: PathBuf,
    branch: BranchName,
    spec_id: Option<Blake3Hex32>,
    callee_roots: Vec<Blake3Hex32>,
    clear_callee_roots: bool,
    doc: Option<String>,
    format: UcmOutputFormat,
}

fn parse_term_mutate_input(
    args: &[String],
    cmd: &str,
    usage: &str,
    allowed: u32,
) -> Result<Option<TermMutateInput>, UcmCliError> {
    let parsed = parse_ucm_flags(args, cmd, allowed)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(None);
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(usage));
    }
    if parsed.clear_callee_roots && !parsed.callee_roots.is_empty() {
        return Err(ucm_usage_err(format!(
            "cannot combine --clear-callee-roots with --callee-root for `{cmd}`"
        )));
    }
    let file_path = PathBuf::from(&parsed.positionals[0]);
    let as_raw = parsed
        .as_path
        .as_deref()
        .ok_or_else(|| ucm_usage_err(format!("missing required `--as <path>` for `{cmd}`")))?;
    let ucm_path = UcmPath::parse(as_raw).map_err(map_store_err)?;
    let store_dir = require_store(&parsed, cmd)?;
    let branch = resolve_branch(&parsed)?;
    let spec_id = parse_optional_hex32(parsed.spec_id.as_deref(), "--spec-id")?;
    let callee_roots = parse_callee_roots(&parsed.callee_roots)?;
    Ok(Some(TermMutateInput {
        file_path,
        ucm_path,
        store_dir,
        branch,
        spec_id,
        callee_roots,
        clear_callee_roots: parsed.clear_callee_roots,
        doc: parsed.doc,
        format: parsed.format,
    }))
}

fn commit_branch_snapshot_cas(
    store: &mut LocalOfflineStore,
    store_dir: &Path,
    branch: &BranchName,
    expected_prev: Option<&Blake3Hex32>,
    next_snap: &NamespaceSnapshot,
) -> Result<Blake3Hex32, UcmCliError> {
    let next_digest = put_snapshot(store, next_snap).map_err(map_store_err)?;
    commit_branch_head_cas_inner(store_dir, branch, expected_prev, &next_digest)?;
    Ok(next_digest)
}

fn default_doc_summary(doc: Option<String>, lowered: &LoweredNssaProgram) -> String {
    match doc {
        Some(text) => text,
        None => match lowered.structured_source_blake3.as_deref() {
            Some(digest) => {
                let prefix = digest.get(..16).unwrap_or(digest);
                format!(
                    "fn {} (arity={}, nsrc={prefix})",
                    lowered.prog.fn_name(),
                    lowered.prog.arity()
                )
            }
            None => format!(
                "fn {} (arity={})",
                lowered.prog.fn_name(),
                lowered.prog.arity()
            ),
        },
    }
}

fn run_ucm_add(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_term_mutate_input(
        args,
        "noble ucm add",
        "usage: noble ucm add <file.nssa|file.nsrc> --as <path> --store <dir> [--branch main] [--json]",
        F_STORE | F_BRANCH | F_AS | F_SPEC_ID | F_CALLEE_ROOT | F_DOC,
    )?
    else {
        return Ok(());
    };
    let lowered = parse_and_lower_nssa(&inp.file_path)?;
    let mut store = LocalOfflineStore::open(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (prev_head, snap) = load_branch_snapshot(&store, &inp.store_dir, &inp.branch)?;
    if snap.terms.contains_key(inp.ucm_path.as_str()) {
        return Err(UcmCliError::fail(
            E_UCM_TERM_ALREADY_EXISTS,
            format!(
                "term `{}` already exists (use update to replace it)",
                inp.ucm_path.as_str()
            ),
        ));
    }
    if snap.terms.len() >= MAX_UCM_TERMS {
        return Err(UcmCliError::fail(
            E_UCM_CAPACITY_EXCEEDED,
            format!("namespace reached maximum {MAX_UCM_TERMS} terms"),
        ));
    }
    let receipt = put_flat_dag(&mut store, &lowered.arena).map_err(map_store_err)?;
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let binding = TermBinding {
        dag_blob: dag_blob.clone(),
        dag_root: dag_root.clone(),
        signature_digest: lowered.signature_digest.clone(),
        spec_id: inp.spec_id.clone(),
        npkg_v3_blob: None,
        callee_roots: inp.callee_roots.clone(),
        doc_summary: default_doc_summary(inp.doc.clone(), &lowered),
    };
    let next_snap = add_term(&snap, &inp.ucm_path, binding).map_err(map_store_err)?;
    let next_digest = commit_branch_snapshot_cas(
        &mut store,
        &inp.store_dir,
        &inp.branch,
        Some(&prev_head),
        &next_snap,
    )?;
    emit_ucm_add_report(
        &inp,
        &lowered,
        &dag_blob,
        &dag_root,
        &next_digest,
        next_snap.generation,
    )
}

fn emit_ucm_add_report(
    inp: &TermMutateInput,
    lowered: &LoweredNssaProgram,
    dag_blob: &Blake3Hex32,
    dag_root: &Blake3Hex32,
    next_digest: &Blake3Hex32,
    generation: u64,
) -> Result<(), UcmCliError> {
    let callee_hexes: Vec<String> = inp.callee_roots.iter().map(Blake3Hex32::to_hex).collect();
    let source_kind = if lowered.structured_source_blake3.is_some() {
        "nsrc"
    } else {
        "nssa"
    };
    let json_val = json!({
        "schema": UCM_ADD_SCHEMA_V1,
        "ok": true,
        "branch": inp.branch.as_str(),
        "path": inp.ucm_path.as_str(),
        "source_kind": source_kind,
        "structured_source_blake3": lowered.structured_source_blake3,
        "dag_blob": dag_blob.to_hex(),
        "dag_root": dag_root.to_hex(),
        "signature_digest": lowered.signature_digest.to_hex(),
        "ssa_blake3": lowered.prog.ssa_blake3(),
        "spec_id": inp.spec_id.as_ref().map(Blake3Hex32::to_hex),
        "callee_roots": callee_hexes,
        "snapshot_digest": next_digest.to_hex(),
        "generation": generation,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", inp.branch.as_str().to_string()),
        ("path", inp.ucm_path.as_str().to_string()),
        ("source_kind", source_kind.to_string()),
        ("dag_root", dag_root.to_hex()),
        ("dag_blob", dag_blob.to_hex()),
        ("signature_digest", lowered.signature_digest.to_hex()),
        ("generation", generation.to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Add", &rows)
}

fn build_updated_binding(
    existing: &TermBinding,
    dag_blob: Blake3Hex32,
    dag_root: Blake3Hex32,
    lowered: &LoweredNssaProgram,
    inp: &TermMutateInput,
) -> TermBinding {
    let preserved_npkg = if dag_root == existing.dag_root {
        existing.npkg_v3_blob.clone()
    } else {
        None
    };
    let resolved_callees = if inp.clear_callee_roots {
        Vec::new()
    } else if inp.callee_roots.is_empty() {
        existing.callee_roots.clone()
    } else {
        inp.callee_roots.clone()
    };
    TermBinding {
        dag_blob,
        dag_root,
        signature_digest: lowered.signature_digest.clone(),
        spec_id: inp.spec_id.clone().or_else(|| existing.spec_id.clone()),
        npkg_v3_blob: preserved_npkg,
        callee_roots: resolved_callees,
        doc_summary: default_doc_summary(inp.doc.clone(), lowered),
    }
}

fn run_ucm_update(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_term_mutate_input(
        args,
        "noble ucm update",
        "usage: noble ucm update <file.nssa> --as <path> --store <dir> [--branch main] [--json]",
        F_STORE | F_BRANCH | F_AS | F_SPEC_ID | F_CALLEE_ROOT | F_CLEAR_CALLEE_ROOTS | F_DOC,
    )?
    else {
        return Ok(());
    };
    let lowered = parse_and_lower_nssa(&inp.file_path)?;
    let mut store = LocalOfflineStore::open(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (prev_head, snap) = load_branch_snapshot(&store, &inp.store_dir, &inp.branch)?;
    let existing = snap.terms.get(inp.ucm_path.as_str()).ok_or_else(|| {
        UcmCliError::fail(
            E_UCM_TERM_NOT_FOUND,
            format!("cannot update unknown term `{}`", inp.ucm_path.as_str()),
        )
    })?;
    if snap.patches.len() >= MAX_UCM_PATCHES {
        return Err(UcmCliError::fail(
            E_UCM_CAPACITY_EXCEEDED,
            format!("namespace patch log reached maximum {MAX_UCM_PATCHES} entries"),
        ));
    }
    let receipt = put_flat_dag(&mut store, &lowered.arena).map_err(map_store_err)?;
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let new_binding =
        build_updated_binding(existing, dag_blob.clone(), dag_root.clone(), &lowered, &inp);
    let (next_snap, patch) =
        update_term(&snap, &inp.ucm_path, new_binding).map_err(map_store_err)?;
    let next_digest = commit_branch_snapshot_cas(
        &mut store,
        &inp.store_dir,
        &inp.branch,
        Some(&prev_head),
        &next_snap,
    )?;
    let json_val = json!({
        "schema": UCM_UPDATE_SCHEMA_V1,
        "ok": true,
        "branch": inp.branch.as_str(),
        "path": inp.ucm_path.as_str(),
        "dag_blob": dag_blob.to_hex(),
        "dag_root": dag_root.to_hex(),
        "old_root": patch.old_root.to_hex(),
        "new_root": patch.new_root.to_hex(),
        "alpha_equivalent": patch.alpha_equivalent,
        "affected_dependents": patch.affected_dependents,
        "patch_count": next_snap.patches.len(),
        "snapshot_digest": next_digest.to_hex(),
        "generation": next_snap.generation,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", inp.branch.as_str().to_string()),
        ("path", inp.ucm_path.as_str().to_string()),
        ("old_root", patch.old_root.to_hex()),
        ("new_root", patch.new_root.to_hex()),
        ("alpha_equivalent", patch.alpha_equivalent.to_string()),
        ("affected_deps", patch.affected_dependents.len().to_string()),
        ("generation", next_snap.generation.to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Update", &rows)
}

#[derive(Clone, Copy)]
enum RebindKind {
    Move,
    Alias,
}

fn run_ucm_move(args: &[String]) -> Result<(), UcmCliError> {
    run_ucm_path_rebind(args, RebindKind::Move)
}

fn run_ucm_alias(args: &[String]) -> Result<(), UcmCliError> {
    run_ucm_path_rebind(args, RebindKind::Alias)
}

fn rebind_spec(
    kind: RebindKind,
) -> (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
) {
    match kind {
        RebindKind::Move => (
            "noble ucm move",
            "usage: noble ucm move <old.path> <new.path> --store <dir> [--branch main] [--json]",
            UCM_MOVE_SCHEMA_V1,
            "old_path",
            "new_path",
            "Noble UCM Move",
        ),
        RebindKind::Alias => (
            "noble ucm alias",
            "usage: noble ucm alias <src.path> <alias.path> --store <dir> [--branch main] [--json]",
            UCM_ALIAS_SCHEMA_V1,
            "src_path",
            "alias_path",
            "Noble UCM Alias",
        ),
    }
}

fn run_ucm_path_rebind(args: &[String], kind: RebindKind) -> Result<(), UcmCliError> {
    let (cmd, usage, schema, src_key, dst_key, title) = rebind_spec(kind);
    let parsed = parse_ucm_flags(args, cmd, F_STORE | F_BRANCH)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if parsed.positionals.len() != 2 {
        return Err(ucm_usage_err(usage));
    }
    let src_path = UcmPath::parse(&parsed.positionals[0]).map_err(map_store_err)?;
    let dst_path = UcmPath::parse(&parsed.positionals[1]).map_err(map_store_err)?;
    let store_dir = require_store(&parsed, cmd)?;
    let branch = resolve_branch(&parsed)?;

    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (prev_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    let next_snap = match kind {
        RebindKind::Move => move_term(&snap, &src_path, &dst_path).map_err(map_store_err)?,
        RebindKind::Alias => alias_term(&snap, &src_path, &dst_path).map_err(map_store_err)?,
    };
    let binding = next_snap.terms.get(dst_path.as_str()).ok_or_else(|| {
        UcmCliError::fail(E_UCM_TERM_NOT_FOUND, "rebound binding missing unexpectedly")
    })?;
    let next_digest = commit_branch_snapshot_cas(
        &mut store,
        &store_dir,
        &branch,
        Some(&prev_head),
        &next_snap,
    )?;

    let json_val = json!({
        "schema": schema,
        "ok": true,
        "branch": branch.as_str(),
        src_key: src_path.as_str(),
        dst_key: dst_path.as_str(),
        "dag_blob": binding.dag_blob.to_hex(),
        "dag_root": binding.dag_root.to_hex(),
        "zero_cost_recompilation": true,
        "snapshot_digest": next_digest.to_hex(),
        "generation": next_snap.generation,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        (src_key, src_path.as_str().to_string()),
        (dst_key, dst_path.as_str().to_string()),
        ("dag_root", binding.dag_root.to_hex()),
        ("generation", next_snap.generation.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, title, &rows)
}

fn run_ucm_view(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm view", F_STORE | F_BRANCH | F_STYLE | F_OUT)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm view <path|#hash_prefix> --store <dir> [--branch main] [--style nssa|rust|c|nssa-annotated] [--out <file>] [--json]",
        ));
    }
    let selector = parsed.positionals[0].as_str();
    let store_dir = require_store(&parsed, "noble ucm view")?;
    let branch = resolve_branch(&parsed)?;
    let style = match parsed.style.as_deref() {
        Some(raw) => DagViewStyle::parse(raw).map_err(map_view_err)?,
        None => DagViewStyle::Nssa,
    };

    let store = LocalOfflineStore::open_existing(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    let (resolved_path, binding, aliases) = resolve_term_selector(&snap, selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let prog = get_store_world_prog_dag(&store, &binding.dag_blob, expected_root)
        .map_err(map_store_err)?;

    let fn_name = derive_view_fn_name(&resolved_path);
    let rendered = render_store_world_prog_view(&prog, style, &fn_name).map_err(map_view_err)?;

    if let Some(ref out_path) = parsed.out {
        write_file_atomic_nofollow(out_path, rendered.as_bytes())
            .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write view output: {e}")))?;
    }

    match parsed.format {
        UcmOutputFormat::Json => {
            let json_val = json!({
                "schema": UCM_VIEW_SCHEMA_V1,
                "ok": true,
                "branch": branch.as_str(),
                "path": resolved_path,
                "aliases": aliases,
                "fn_name": fn_name,
                "style": style.as_str(),
                "dag_blob": binding.dag_blob.to_hex(),
                "dag_root": binding.dag_root.to_hex(),
                "out_path": parsed.out.as_ref().map(|p| p.display().to_string()),
                "rendered": rendered,
                "execution_admitted": false,
            });
            print_json(&json_val)
        }
        UcmOutputFormat::Text => {
            print!("{rendered}");
            Ok(())
        }
    }
}

fn run_ucm_find(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm find",
        F_STORE | F_BRANCH | F_PREFIX | F_HASH | F_SIG | F_SPEC_ID,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(
            "unexpected positional argument for `noble ucm find`",
        ));
    }
    let store_dir = require_store(&parsed, "noble ucm find")?;
    let branch = resolve_branch(&parsed)?;
    let signature_digest = parse_optional_hex32(parsed.sig.as_deref(), "--sig")?;
    let spec_id = parse_optional_hex32(parsed.spec_id.as_deref(), "--spec-id")?;
    let query = TermQuery {
        prefix: parsed.prefix,
        hash_prefix: parsed.hash,
        signature_digest,
        spec_id,
    };

    let store = LocalOfflineStore::open_existing(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    let matches = find_terms(&snap, &query).map_err(map_store_err)?;

    let items: Vec<Value> = matches.iter().map(term_match_to_json).collect();
    let json_val = json!({
        "schema": UCM_FIND_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "count": matches.len(),
        "matches": items,
        "execution_admitted": false,
    });
    match parsed.format {
        UcmOutputFormat::Json => print_json(&json_val),
        UcmOutputFormat::Text => {
            println!(
                "Noble UCM Find (branch={}, count={})",
                branch.as_str(),
                matches.len()
            );
            for item in &matches {
                println!(
                    "  {}  #{}  sig={}",
                    item.path,
                    &item.binding.dag_root.to_hex()[..12],
                    &item.binding.signature_digest.to_hex()[..12]
                );
            }
            println!("  execution_admitted : false");
            Ok(())
        }
    }
}

fn run_ucm_diff(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm diff", F_STORE)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if parsed.positionals.len() != 2 {
        return Err(ucm_usage_err(
            "usage: noble ucm diff <branch_a> <branch_b> --store <dir> [--json]",
        ));
    }
    let branch_a = BranchName::parse(&parsed.positionals[0])?;
    let branch_b = BranchName::parse(&parsed.positionals[1])?;
    let store_dir = require_store(&parsed, "noble ucm diff")?;

    let store = LocalOfflineStore::open_existing(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (head_a, snap_a) = load_branch_snapshot(&store, &store_dir, &branch_a)?;
    let (head_b, snap_b) = load_branch_snapshot(&store, &store_dir, &branch_b)?;
    let diff = diff_snapshots(&snap_a, &snap_b).map_err(map_store_err)?;

    let changed_json: Vec<Value> = diff
        .changed
        .iter()
        .map(|c| {
            json!({
                "path": c.path,
                "old_root": c.old_root.to_hex(),
                "new_root": c.new_root.to_hex(),
                "alpha_equivalent": c.alpha_equivalent,
            })
        })
        .collect();
    let renamed_json: Vec<Value> = diff
        .renamed_same_hash
        .iter()
        .map(|r| {
            json!({
                "old_path": r.old_path,
                "new_path": r.new_path,
                "dag_root": r.dag_root.to_hex(),
                "dag_blob": r.dag_blob.to_hex(),
            })
        })
        .collect();

    let json_val = json!({
        "schema": UCM_DIFF_SCHEMA_V1,
        "ok": true,
        "branch_a": branch_a.as_str(),
        "branch_b": branch_b.as_str(),
        "snapshot_a": head_a.to_hex(),
        "snapshot_b": head_b.to_hex(),
        "added": diff.added,
        "removed": diff.removed,
        "changed": changed_json,
        "renamed_same_hash": renamed_json,
        "execution_admitted": false,
    });
    let rows = [
        ("branch_a", branch_a.as_str().to_string()),
        ("branch_b", branch_b.as_str().to_string()),
        ("added", diff.added.len().to_string()),
        ("removed", diff.removed.len().to_string()),
        ("changed", diff.changed.len().to_string()),
        (
            "renamed_same_hash",
            diff.renamed_same_hash.len().to_string(),
        ),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Diff", &rows)
}

fn require_branch_flag(
    opt: Option<&str>,
    flag: &str,
    cmd: &str,
) -> Result<BranchName, UcmCliError> {
    let raw = opt.ok_or_else(|| ucm_usage_err(format!("missing `{flag} <branch>` for `{cmd}`")))?;
    BranchName::parse(raw)
}

fn run_ucm_merge(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm merge",
        F_STORE | F_BASE | F_OURS | F_THEIRS | F_INTO,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(
            "unexpected positional argument for `noble ucm merge`",
        ));
    }
    let store_dir = require_store(&parsed, "noble ucm merge")?;
    let base_b = require_branch_flag(parsed.base.as_deref(), "--base", "noble ucm merge")?;
    let ours_b = require_branch_flag(parsed.ours.as_deref(), "--ours", "noble ucm merge")?;
    let theirs_b = require_branch_flag(parsed.theirs.as_deref(), "--theirs", "noble ucm merge")?;
    let into_b = require_branch_flag(parsed.into.as_deref(), "--into", "noble ucm merge")?;

    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_hb, snap_base) = load_branch_snapshot(&store, &store_dir, &base_b)?;
    let (head_ours, snap_ours) = load_branch_snapshot(&store, &store_dir, &ours_b)?;
    let (_ht, snap_theirs) = load_branch_snapshot(&store, &store_dir, &theirs_b)?;

    let expected_into_prev = if into_b == ours_b {
        Some(head_ours)
    } else {
        match read_branch_head_if_present(&store_dir, &into_b)? {
            None => None,
            Some(_) => {
                return Err(UcmCliError::fail(
                    E_NUCM_BRANCH_EXISTS,
                    format!(
                        "merge target branch `{}` already exists (use a new branch or --into equal to --ours `{}`)",
                        into_b.as_str(),
                        ours_b.as_str()
                    ),
                ));
            }
        }
    };

    match merge_snapshots(&snap_base, &snap_ours, &snap_theirs).map_err(map_store_err)? {
        MergeOutcome::Clean(merged) => {
            let digest = commit_branch_snapshot_cas(
                &mut store,
                &store_dir,
                &into_b,
                expected_into_prev.as_ref(),
                &merged,
            )?;
            emit_merge_clean(
                parsed.format,
                &base_b,
                &ours_b,
                &theirs_b,
                &into_b,
                &digest,
                &merged,
            )
        }
        MergeOutcome::Conflicts(conflicts) => emit_merge_conflicts(
            parsed.format,
            &base_b,
            &ours_b,
            &theirs_b,
            &into_b,
            &conflicts,
        ),
    }
}

fn emit_merge_clean(
    format: UcmOutputFormat,
    base_b: &BranchName,
    ours_b: &BranchName,
    theirs_b: &BranchName,
    into_b: &BranchName,
    digest: &Blake3Hex32,
    merged: &NamespaceSnapshot,
) -> Result<(), UcmCliError> {
    let json_val = json!({
        "schema": UCM_MERGE_SCHEMA_V1,
        "ok": true,
        "clean": true,
        "base": base_b.as_str(),
        "ours": ours_b.as_str(),
        "theirs": theirs_b.as_str(),
        "into": into_b.as_str(),
        "snapshot_digest": digest.to_hex(),
        "generation": merged.generation,
        "term_count": merged.terms.len(),
        "conflicts": [],
        "execution_admitted": false,
    });
    let rows = [
        ("into", into_b.as_str().to_string()),
        ("clean", "true".to_string()),
        ("snapshot_digest", digest.to_hex()),
        ("generation", merged.generation.to_string()),
        ("term_count", merged.terms.len().to_string()),
    ];
    emit_ucm_report(format, &json_val, "Noble UCM Merge", &rows)
}

fn emit_merge_conflicts(
    format: UcmOutputFormat,
    base_b: &BranchName,
    ours_b: &BranchName,
    theirs_b: &BranchName,
    into_b: &BranchName,
    conflicts: &[MergeConflict],
) -> Result<(), UcmCliError> {
    let conflicts_json: Vec<Value> = conflicts.iter().map(conflict_to_json).collect();
    let json_val = json!({
        "schema": UCM_MERGE_SCHEMA_V1,
        "ok": false,
        "clean": false,
        "base": base_b.as_str(),
        "ours": ours_b.as_str(),
        "theirs": theirs_b.as_str(),
        "into": into_b.as_str(),
        "conflicts": conflicts_json,
        "execution_admitted": false,
    });
    let summary: Vec<String> = conflicts
        .iter()
        .map(|c| format!("{} ({})", c.path, c.reason))
        .collect();
    match format {
        UcmOutputFormat::Json => print_json(&json_val)?,
        UcmOutputFormat::Text => {
            println!("Noble UCM Merge Conflicts (count={}):", conflicts.len());
            for item in &summary {
                println!("  conflict : {item}");
            }
            println!("  execution_admitted : false");
        }
    }
    Err(UcmCliError::fail(
        E_NUCM_MERGE_CONFLICT,
        format!(
            "3-way namespace merge failed with {} conflict(s): {}",
            conflicts.len(),
            summary.join(", ")
        ),
    ))
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScratchCacheRecord {
    schema: String,
    dag_root: String,
    dag_blob: String,
    signature_digest: String,
    ssa_blake3: String,
    node_count: usize,
    wire_bytes: usize,
}

struct ScratchBranchPreview {
    exists_in_branch: bool,
    alpha_equivalent: bool,
    previous_root: Option<String>,
    affected_dependents: Vec<String>,
}

fn preview_scratch_against_branch(
    store_dir: &Path,
    branch: &BranchName,
    ucm_path: &UcmPath,
    lowered: &LoweredNssaProgram,
) -> Result<ScratchBranchPreview, UcmCliError> {
    let Some(head) = read_branch_head_if_present(store_dir, branch)? else {
        return Ok(ScratchBranchPreview {
            exists_in_branch: false,
            alpha_equivalent: false,
            previous_root: None,
            affected_dependents: Vec::new(),
        });
    };
    let store = LocalOfflineStore::open_existing(store_dir.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let snap = get_snapshot(&store, &head).map_err(map_store_err)?;
    match preview_update_frontier(&snap, ucm_path, &lowered.dag_root).map_err(map_store_err)? {
        None => Ok(ScratchBranchPreview {
            exists_in_branch: false,
            alpha_equivalent: false,
            previous_root: None,
            affected_dependents: Vec::new(),
        }),
        Some(preview) => Ok(ScratchBranchPreview {
            exists_in_branch: true,
            alpha_equivalent: preview.alpha_equivalent,
            previous_root: Some(preview.old_root.to_hex()),
            affected_dependents: preview.affected_dependents,
        }),
    }
}

fn build_scratch_cache_record(lowered: &LoweredNssaProgram) -> ScratchCacheRecord {
    ScratchCacheRecord {
        schema: UCM_SCRATCH_CACHE_SCHEMA_V1.to_string(),
        dag_root: lowered.dag_root.to_hex(),
        dag_blob: lowered.wire_blob_blake3.to_hex(),
        signature_digest: lowered.signature_digest.to_hex(),
        ssa_blake3: lowered.prog.ssa_blake3().to_string(),
        node_count: lowered.arena.node_count(),
        wire_bytes: lowered.wire_bytes.len(),
    }
}

fn store_dir_exists_non_symlink(store_dir: &Path) -> Result<bool, UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    reject_symlink_in_path(&resolved, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in store path: {e}")))?;
    match fs::symlink_metadata(&resolved) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(UcmCliError::fail(
            E_NUCM_IO,
            format!("stat store dir `{}`: {e}", resolved.display()),
        )),
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!(
                        "store path `{}` is not a regular directory",
                        resolved.display()
                    ),
                ));
            }
            Ok(true)
        }
    }
}

struct ScratchEvalResult {
    rec: ScratchCacheRecord,
    cache_hit: bool,
    preview: ScratchBranchPreview,
}

fn evaluate_scratch_lowered(
    store_dir: &Path,
    branch: &BranchName,
    ucm_path: &UcmPath,
    lowered: &LoweredNssaProgram,
) -> Result<ScratchEvalResult, UcmCliError> {
    let rec = build_scratch_cache_record(lowered);
    let cache_hit = if store_dir_exists_non_symlink(store_dir)? {
        check_or_populate_scratch_cache(store_dir, &rec)?
    } else {
        false
    };
    let preview = preview_scratch_against_branch(store_dir, branch, ucm_path, lowered)?;
    Ok(ScratchEvalResult {
        rec,
        cache_hit,
        preview,
    })
}

fn run_ucm_scratch(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm scratch",
        F_STORE | F_BRANCH | F_AS | F_ONCE,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm scratch <scratch.nssa> --as <path> --store <dir> [--branch main] [--once] [--json]",
        ));
    }
    let scratch_file = PathBuf::from(&parsed.positionals[0]);
    let as_raw = parsed
        .as_path
        .as_deref()
        .ok_or_else(|| ucm_usage_err("missing required `--as <path>` for `noble ucm scratch`"))?;
    let ucm_path = UcmPath::parse(as_raw).map_err(map_store_err)?;
    let store_dir = require_store(&parsed, "noble ucm scratch")?;
    let branch = resolve_branch(&parsed)?;

    let lowered = parse_and_lower_nssa(&scratch_file)?;
    let eval = evaluate_scratch_lowered(&store_dir, &branch, &ucm_path, &lowered)?;

    let json_val = json!({
        "schema": UCM_SCRATCH_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "path": ucm_path.as_str(),
        "once": parsed.once,
        "dag_root": eval.rec.dag_root,
        "dag_blob": eval.rec.dag_blob,
        "signature_digest": eval.rec.signature_digest,
        "ssa_blake3": eval.rec.ssa_blake3,
        "cache_hit": eval.cache_hit,
        "exists_in_branch": eval.preview.exists_in_branch,
        "alpha_equivalent": eval.preview.alpha_equivalent,
        "previous_root": eval.preview.previous_root,
        "affected_dependents": eval.preview.affected_dependents,
        "ready_for_update": true,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("path", ucm_path.as_str().to_string()),
        ("dag_root", eval.rec.dag_root),
        ("cache_hit", eval.cache_hit.to_string()),
        (
            "alpha_equivalent",
            eval.preview.alpha_equivalent.to_string(),
        ),
        (
            "affected_deps",
            eval.preview.affected_dependents.len().to_string(),
        ),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Scratch", &rows)
}

fn check_or_populate_scratch_cache(
    store_dir: &Path,
    expected: &ScratchCacheRecord,
) -> Result<bool, UcmCliError> {
    let cache_file = scratch_cache_path(store_dir, &expected.dag_root)?;
    let raw_opt = match read_regular_file_nofollow_if_present(&cache_file, MAX_SCRATCH_CACHE_BYTES)
    {
        Ok(opt) => opt,
        Err(ReadRegularFileError::SymlinkAttack(msg)) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!(
                    "symlink rejected for scratch cache `{}`: {msg}",
                    cache_file.display()
                ),
            ));
        }
        Err(ReadRegularFileError::Other) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!(
                    "failed reading regular scratch cache `{}` within {MAX_SCRATCH_CACHE_BYTES} bytes",
                    cache_file.display()
                ),
            ));
        }
    };
    let Some(raw) = raw_opt else {
        let encoded = serde_json::to_vec_pretty(expected)
            .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
        write_file_atomic_nofollow(&cache_file, &encoded)
            .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write scratch cache: {e}")))?;
        return Ok(false);
    };
    reject_duplicate_json_keys(&raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_SCRATCH_CACHE_CORRUPT,
            format!("duplicate JSON keys in scratch cache: {e}"),
        )
    })?;
    let cached: ScratchCacheRecord = serde_json::from_slice(&raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_SCRATCH_CACHE_CORRUPT,
            format!("corrupt scratch cache JSON: {e}"),
        )
    })?;
    let ScratchCacheRecord {
        schema,
        dag_root,
        dag_blob,
        signature_digest,
        ssa_blake3,
        node_count,
        wire_bytes,
    } = cached;
    if schema != UCM_SCRATCH_CACHE_SCHEMA_V1
        || dag_root != expected.dag_root
        || dag_blob != expected.dag_blob
        || signature_digest != expected.signature_digest
        || ssa_blake3 != expected.ssa_blake3
        || node_count != expected.node_count
        || wire_bytes != expected.wire_bytes
    {
        return Err(UcmCliError::fail(
            E_NUCM_SCRATCH_CACHE_CORRUPT,
            "scratch cache entry disagrees with computed NFD1 metadata",
        ));
    }
    Ok(true)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RemoteBundleWire {
    schema: String,
    term_path: String,
    dag_blob: String,
    dag_root: String,
    npkg_v3_blob: String,
    closure_blobs: Vec<String>,
    blobs_hex: BTreeMap<String, String>,
    execution_admitted: bool,
    admission_note: String,
}

fn collect_bundle_blobs_hex(
    store: &LocalOfflineStore,
    plan: &RemoteClosurePlan,
) -> Result<(Vec<String>, BTreeMap<String, String>), UcmCliError> {
    let mut blobs_hex: BTreeMap<String, String> = BTreeMap::new();
    let mut closure_hex: Vec<String> = Vec::with_capacity(plan.closure_blobs().len());
    for digest in plan.closure_blobs() {
        let raw = store
            .get_blob(digest)
            .map_err(map_store_err)?
            .ok_or_else(|| {
                UcmCliError::fail(
                    E_UCM_CLOSURE_BLOB_MISSING,
                    format!("missing closure blob `{}`", digest.to_hex()),
                )
            })?;
        let hex_key = digest.to_hex();
        blobs_hex.insert(hex_key.clone(), encode_hex(&raw));
        closure_hex.push(hex_key);
    }
    Ok((closure_hex, blobs_hex))
}

fn write_remote_bundle_file(
    out_path: &Path,
    plan: &RemoteClosurePlan,
    closure_blobs: Vec<String>,
    blobs_hex: BTreeMap<String, String>,
) -> Result<(), UcmCliError> {
    let wire = RemoteBundleWire {
        schema: UCM_REMOTE_BUNDLE_SCHEMA_V1.to_string(),
        term_path: plan.term_path().to_string(),
        dag_blob: plan.dag_blob().to_hex(),
        dag_root: plan.dag_root().to_hex(),
        npkg_v3_blob: plan.npkg_v3_blob().to_hex(),
        closure_blobs,
        blobs_hex,
        execution_admitted: plan.execution_admitted(),
        admission_note: UCM_REMOTE_ADMISSION_NOTE.to_string(),
    };
    let encoded = serde_json::to_vec_pretty(&wire)
        .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
    if encoded.len() > MAX_BUNDLE_BYTES {
        return Err(UcmCliError::fail(
            E_UCM_WIRE_TOO_LARGE,
            format!(
                "encoded remote bundle size {} exceeds MAX_BUNDLE_BYTES ({MAX_BUNDLE_BYTES})",
                encoded.len()
            ),
        ));
    }
    write_file_atomic_nofollow(out_path, &encoded)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write remote bundle: {e}")))
}

fn run_ucm_remote_pack(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm remote-pack",
        F_STORE | F_BRANCH | F_NPKG | F_OUT,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm remote-pack <path> --npkg <file.npkg> --store <dir> --out <bundle.json> [--branch main] [--json]",
        ));
    }
    let ucm_path = UcmPath::parse(&parsed.positionals[0]).map_err(map_store_err)?;
    let store_dir = require_store(&parsed, "noble ucm remote-pack")?;
    let branch = resolve_branch(&parsed)?;
    let npkg_path = parsed.npkg.ok_or_else(|| {
        ucm_usage_err("missing required `--npkg <file.npkg>` for `noble ucm remote-pack`")
    })?;
    let out_path = parsed.out.ok_or_else(|| {
        ucm_usage_err("missing required `--out <bundle.json>` for `noble ucm remote-pack`")
    })?;

    let npkg_bytes = read_bounded_file(&npkg_path, MAX_BUNDLE_BYTES, ".npkg v3 input")?;
    verify_npkg_v3_container_bytes(&npkg_bytes).map_err(map_store_err)?;
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    if !snap.terms.contains_key(ucm_path.as_str()) {
        return Err(UcmCliError::fail(
            E_UCM_TERM_NOT_FOUND,
            format!(
                "term `{}` not found in branch `{}`",
                ucm_path.as_str(),
                branch.as_str()
            ),
        ));
    }
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .map_err(map_store_err)?;
    let plan =
        build_remote_closure_plan(&store, &snap, &ucm_path, npkg_digest).map_err(map_store_err)?;
    let (closure_blobs, blobs_hex) = collect_bundle_blobs_hex(&store, &plan)?;
    write_remote_bundle_file(&out_path, &plan, closure_blobs, blobs_hex)?;

    let json_val = json!({
        "schema": UCM_REMOTE_PACK_SCHEMA_V1,
        "ok": true,
        "term_path": plan.term_path(),
        "dag_blob": plan.dag_blob().to_hex(),
        "dag_root": plan.dag_root().to_hex(),
        "npkg_v3_blob": plan.npkg_v3_blob().to_hex(),
        "closure_blob_count": plan.closure_blobs().len(),
        "out_path": out_path.display().to_string(),
        "execution_admitted": plan.execution_admitted(),
        "admission_note": UCM_REMOTE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", plan.term_path().to_string()),
        ("dag_root", plan.dag_root().to_hex()),
        ("npkg_v3_blob", plan.npkg_v3_blob().to_hex()),
        ("closure_blobs", plan.closure_blobs().len().to_string()),
        ("out_path", out_path.display().to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Remote Pack", &rows)
}

fn decode_remote_bundle(
    raw: &[u8],
) -> Result<(RemoteClosurePlan, BTreeMap<String, String>), UcmCliError> {
    reject_duplicate_json_keys(raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_REMOTE_BUNDLE_INVALID,
            format!("duplicate JSON keys in remote bundle: {e}"),
        )
    })?;
    let wire: RemoteBundleWire = serde_json::from_slice(raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_REMOTE_BUNDLE_INVALID,
            format!("invalid remote bundle JSON: {e}"),
        )
    })?;
    let RemoteBundleWire {
        schema,
        term_path: raw_term_path,
        dag_blob: raw_dag_blob,
        dag_root: raw_dag_root,
        npkg_v3_blob: raw_npkg_blob,
        closure_blobs: raw_closure_blobs,
        blobs_hex,
        execution_admitted,
        admission_note: _,
    } = wire;
    if schema != UCM_REMOTE_BUNDLE_SCHEMA_V1 {
        return Err(UcmCliError::fail(
            E_NUCM_REMOTE_BUNDLE_INVALID,
            format!("unexpected remote bundle schema `{schema}`"),
        ));
    }
    if execution_admitted {
        return Err(UcmCliError::fail(
            E_NUCM_REMOTE_BUNDLE_INVALID,
            "remote bundle forged execution_admitted=true (rejected fail-closed)",
        ));
    }
    if raw_closure_blobs.len() > MAX_UCM_CLOSURE_BLOBS || blobs_hex.len() > MAX_UCM_CLOSURE_BLOBS {
        return Err(UcmCliError::fail(
            E_UCM_CAPACITY_EXCEEDED,
            format!("remote bundle exceeds {MAX_UCM_CLOSURE_BLOBS} blobs"),
        ));
    }
    let term_path = UcmPath::parse(&raw_term_path).map_err(map_store_err)?;
    let dag_blob = parse_bundle_digest(&raw_dag_blob, "dag_blob")?;
    let dag_root = parse_bundle_digest(&raw_dag_root, "dag_root")?;
    let npkg_v3_blob = parse_bundle_digest(&raw_npkg_blob, "npkg_v3_blob")?;
    let mut closure_blobs: Vec<Blake3Hex32> = Vec::with_capacity(raw_closure_blobs.len());
    let mut allowed_keys: BTreeSet<String> = BTreeSet::new();
    for h in &raw_closure_blobs {
        let digest = parse_bundle_digest(h, "closure_blobs")?;
        allowed_keys.insert(digest.to_hex());
        closure_blobs.push(digest);
    }
    let plan = RemoteClosurePlan::new(&term_path, dag_blob, dag_root, npkg_v3_blob, closure_blobs)
        .map_err(map_store_err)?;
    for key in blobs_hex.keys() {
        if !allowed_keys.contains(key) {
            return Err(UcmCliError::fail(
                E_NUCM_REMOTE_BUNDLE_INVALID,
                format!("unexpected blobs_hex key `{key}` not listed in closure_blobs"),
            ));
        }
    }
    Ok((plan, blobs_hex))
}

fn parse_bundle_digest(hex: &str, label: &str) -> Result<Blake3Hex32, UcmCliError> {
    Blake3Hex32::parse_hex(hex)
        .map_err(|e| UcmCliError::fail(E_NUCM_REMOTE_BUNDLE_INVALID, format!("bad {label}: {e}")))
}

fn validate_remote_closure_in_memory(
    existing_store: Option<&LocalOfflineStore>,
    plan: &RemoteClosurePlan,
    blobs_hex: &BTreeMap<String, String>,
) -> Result<Vec<(Blake3Hex32, Vec<u8>)>, UcmCliError> {
    let expected_dag_root =
        DagDigest::parse_hex(&plan.dag_root().to_hex()).map_err(map_flat_err)?;
    let mut pending_writes: Vec<(Blake3Hex32, Vec<u8>)> = Vec::new();
    for digest in plan.closure_blobs() {
        let hex_key = digest.to_hex();
        let existing_bytes = match existing_store {
            Some(st) => st.get_blob(digest).map_err(map_store_err)?,
            None => None,
        };
        let bytes = match blobs_hex.get(&hex_key) {
            Some(hex_payload) => {
                let decoded = decode_hex_bytes(hex_payload).map_err(|e| {
                    UcmCliError::fail(
                        E_NUCM_REMOTE_TAMPER,
                        format!("invalid hex payload for blob `{hex_key}`: {e}"),
                    )
                })?;
                let actual = Blake3Hex32::of_bytes(&decoded);
                if &actual != digest {
                    return Err(UcmCliError::fail(
                        E_NUCM_REMOTE_TAMPER,
                        format!(
                            "remote blob `{hex_key}` failed BLAKE3 check (actual={})",
                            actual.to_hex()
                        ),
                    ));
                }
                if existing_bytes.is_none() {
                    pending_writes.push((digest.clone(), decoded.clone()));
                }
                decoded
            }
            None => {
                let Some(stored) = existing_bytes else {
                    return Err(UcmCliError::fail(
                        E_UCM_CLOSURE_BLOB_MISSING,
                        format!("closure blob `{hex_key}` missing from bundle and local store"),
                    ));
                };
                let actual = Blake3Hex32::of_bytes(&stored);
                if &actual != digest {
                    return Err(UcmCliError::fail(
                        E_NUCM_REMOTE_TAMPER,
                        format!("local store blob `{hex_key}` failed BLAKE3 check"),
                    ));
                }
                stored
            }
        };
        validate_remote_blob_structure(plan, digest, &bytes, expected_dag_root)?;
    }
    Ok(pending_writes)
}

fn validate_remote_blob_structure(
    plan: &RemoteClosurePlan,
    digest: &Blake3Hex32,
    bytes: &[u8],
    expected_dag_root: DagDigest,
) -> Result<(), UcmCliError> {
    if digest == plan.npkg_v3_blob() {
        verify_npkg_v3_container_bytes(bytes).map_err(map_store_err)?;
    } else if digest == plan.dag_blob() {
        let arena = FlatDagArena::decode_nfd1(bytes).map_err(map_flat_err)?;
        if arena.root_digest() != expected_dag_root {
            return Err(UcmCliError::fail(
                E_FLAT_DAG_ROOT_MISMATCH,
                format!(
                    "decoded NFD1 root `{}` disagrees with plan dag_root `{}`",
                    arena.root_digest().to_hex(),
                    plan.dag_root().to_hex()
                ),
            ));
        }
    } else if is_npkg_v3_magic(bytes) || bytes.starts_with(b"NPKG") || bytes.starts_with(b"UNPK") {
        verify_npkg_v3_container_bytes(bytes).map_err(map_store_err)?;
    } else {
        let _arena = FlatDagArena::decode_nfd1(bytes).map_err(map_flat_err)?;
    }
    Ok(())
}

fn run_ucm_remote_verify(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm remote-verify", F_STORE | F_BUNDLE)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(
            "unexpected positional argument for `noble ucm remote-verify`",
        ));
    }
    let store_dir = require_store(&parsed, "noble ucm remote-verify")?;
    let bundle_path = parsed.bundle.ok_or_else(|| {
        ucm_usage_err("missing required `--bundle <bundle.json>` for `noble ucm remote-verify`")
    })?;

    let raw = read_bounded_file(&bundle_path, MAX_BUNDLE_BYTES, "remote bundle")?;
    let (plan, blobs_hex) = decode_remote_bundle(&raw)?;
    let existing_store = open_existing_store_if_present(&store_dir)?;
    let pending_writes =
        validate_remote_closure_in_memory(existing_store.as_ref(), &plan, &blobs_hex)?;

    let mut store = LocalOfflineStore::open(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let mut imported_blobs = 0usize;
    for (digest, bytes) in &pending_writes {
        store
            .put_blob_verified(digest, bytes)
            .map_err(map_store_err)?;
        imported_blobs = imported_blobs.saturating_add(1);
    }
    let verified_blobs = verify_remote_closure_blobs(&store, &plan).map_err(map_store_err)?;

    let json_val = json!({
        "schema": UCM_REMOTE_VERIFY_SCHEMA_V1,
        "ok": true,
        "term_path": plan.term_path(),
        "dag_blob": plan.dag_blob().to_hex(),
        "dag_root": plan.dag_root().to_hex(),
        "npkg_v3_blob": plan.npkg_v3_blob().to_hex(),
        "verified_blobs": verified_blobs,
        "imported_blobs": imported_blobs,
        "execution_admitted": plan.execution_admitted(),
        "admission_note": UCM_REMOTE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", plan.term_path().to_string()),
        ("verified_blobs", verified_blobs.to_string()),
        ("imported_blobs", imported_blobs.to_string()),
        ("npkg_v3_blob", plan.npkg_v3_blob().to_hex()),
        ("admission_note", UCM_REMOTE_ADMISSION_NOTE.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Remote Verify", &rows)
}

fn parse_bounded_u64(
    raw: Option<&str>,
    default_val: u64,
    min_val: u64,
    max_val: u64,
    flag: &str,
) -> Result<u64, UcmCliError> {
    let Some(s) = raw else {
        return Ok(default_val);
    };
    let val = s
        .parse::<u64>()
        .map_err(|e| ucm_usage_err(format!("invalid {flag} value `{s}`: {e}")))?;
    if val < min_val || val > max_val {
        return Err(ucm_usage_err(format!(
            "{flag} value {val} outside {min_val}..={max_val}"
        )));
    }
    Ok(val)
}

fn apply_watch_auto_update(
    store_dir: &Path,
    branch: &BranchName,
    ucm_path: &UcmPath,
    lowered: &LoweredNssaProgram,
) -> Result<(Blake3Hex32, u64, bool, Vec<String>), UcmCliError> {
    let mut store = LocalOfflineStore::open(store_dir.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (prev_head, snap) = load_branch_snapshot(&store, store_dir, branch)?;
    let receipt = put_flat_dag(&mut store, &lowered.arena).map_err(map_store_err)?;
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let doc_summary = format!(
        "fn {} (arity={})",
        lowered.prog.fn_name(),
        lowered.prog.arity()
    );

    let (next_snap, alpha_eq, affected) = match snap.terms.get(ucm_path.as_str()) {
        Some(existing) => {
            let preserved_npkg = if dag_root == existing.dag_root {
                existing.npkg_v3_blob.clone()
            } else {
                None
            };
            let binding = TermBinding {
                dag_blob,
                dag_root,
                signature_digest: lowered.signature_digest.clone(),
                spec_id: existing.spec_id.clone(),
                npkg_v3_blob: preserved_npkg,
                callee_roots: existing.callee_roots.clone(),
                doc_summary,
            };
            let (ns, patch) = update_term(&snap, ucm_path, binding).map_err(map_store_err)?;
            (ns, patch.alpha_equivalent, patch.affected_dependents)
        }
        None => {
            let binding = TermBinding {
                dag_blob,
                dag_root,
                signature_digest: lowered.signature_digest.clone(),
                spec_id: None,
                npkg_v3_blob: None,
                callee_roots: Vec::new(),
                doc_summary,
            };
            let ns = add_term(&snap, ucm_path, binding).map_err(map_store_err)?;
            (ns, false, Vec::new())
        }
    };
    let next_digest =
        commit_branch_snapshot_cas(&mut store, store_dir, branch, Some(&prev_head), &next_snap)?;
    Ok((next_digest, next_snap.generation, alpha_eq, affected))
}

struct WatchConfig {
    scratch_file: PathBuf,
    ucm_path: UcmPath,
    store_dir: PathBuf,
    branch: BranchName,
    auto_update: bool,
    interval_ms: u64,
    max_events: Option<usize>,
    format: UcmOutputFormat,
}

fn parse_watch_config(args: &[String]) -> Result<Option<WatchConfig>, UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm watch",
        F_STORE | F_BRANCH | F_AS | F_AUTO_UPDATE | F_INTERVAL_MS | F_MAX_EVENTS | F_ONCE,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(None);
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm watch <scratch.nssa> --as <path> --store <dir> [--branch main] \
             [--auto-update] [--interval-ms <N>] [--max-events <N>] [--once] [--json]",
        ));
    }
    let as_raw = parsed
        .as_path
        .as_deref()
        .ok_or_else(|| ucm_usage_err("missing required `--as <path>` for `noble ucm watch`"))?;
    let ucm_path = UcmPath::parse(as_raw).map_err(map_store_err)?;
    let store_dir = require_store(&parsed, "noble ucm watch")?;
    let branch = resolve_branch(&parsed)?;
    let interval_ms = parse_bounded_u64(
        parsed.interval_ms.as_deref(),
        DEFAULT_WATCH_INTERVAL_MS,
        1,
        MAX_WATCH_INTERVAL_MS,
        "--interval-ms",
    )?;
    let max_events: Option<usize> = match parsed.max_events.as_deref() {
        Some(raw) => {
            let v = parse_bounded_u64(Some(raw), 1, 1, MAX_WATCH_EVENTS as u64, "--max-events")?;
            Some(v as usize)
        }
        None if parsed.once => Some(1),
        None => None,
    };
    Ok(Some(WatchConfig {
        scratch_file: PathBuf::from(&parsed.positionals[0]),
        ucm_path,
        store_dir,
        branch,
        auto_update: parsed.auto_update,
        interval_ms,
        max_events,
        format: parsed.format,
    }))
}

fn emit_watch_event(
    cfg: &WatchConfig,
    event_index: usize,
    file_blake3: &Blake3Hex32,
    raw: &[u8],
) -> Result<(), UcmCliError> {
    let lowered = parse_and_lower_nssa_bytes(&cfg.scratch_file, raw)?;
    let eval = evaluate_scratch_lowered(&cfg.store_dir, &cfg.branch, &cfg.ucm_path, &lowered)?;
    let (updated, snap_digest, generation, alpha_eq, affected) = if cfg.auto_update {
        let (dig, gen, aeq, deps) =
            apply_watch_auto_update(&cfg.store_dir, &cfg.branch, &cfg.ucm_path, &lowered)?;
        (true, Some(dig.to_hex()), Some(gen), aeq, deps)
    } else {
        (
            false,
            None,
            None,
            eval.preview.alpha_equivalent,
            eval.preview.affected_dependents,
        )
    };
    let event_json = json!({
        "schema": UCM_WATCH_SCHEMA_V1,
        "ok": true,
        "event_index": event_index,
        "file_blake3": file_blake3.to_hex(),
        "branch": cfg.branch.as_str(),
        "path": cfg.ucm_path.as_str(),
        "dag_root": eval.rec.dag_root,
        "dag_blob": eval.rec.dag_blob,
        "signature_digest": eval.rec.signature_digest,
        "cache_hit": eval.cache_hit,
        "auto_update": cfg.auto_update,
        "updated": updated,
        "alpha_equivalent": alpha_eq,
        "affected_dependents": affected,
        "snapshot_digest": snap_digest,
        "generation": generation,
        "execution_admitted": false,
    });
    match cfg.format {
        UcmOutputFormat::Json => {
            let line = serde_json::to_string(&event_json)
                .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
            println!("{line}");
        }
        UcmOutputFormat::Text => {
            println!(
                "watch event={} path={} root=#{} cache_hit={} updated={} affected_deps={} execution_admitted=false",
                event_index,
                cfg.ucm_path.as_str(),
                &eval.rec.dag_root[..12],
                eval.cache_hit,
                updated,
                affected.len()
            );
        }
    }
    let _ = std::io::stdout().flush();
    Ok(())
}

fn run_ucm_watch(args: &[String]) -> Result<(), UcmCliError> {
    let Some(cfg) = parse_watch_config(args)? else {
        return Ok(());
    };
    let mut last_hash: Option<Blake3Hex32> = None;
    let mut events_processed = 0usize;
    loop {
        let raw = read_bounded_file(&cfg.scratch_file, MAX_FLAT_DAG_BYTES, ".nssa watch input")?;
        let file_blake3 = Blake3Hex32::of_bytes(&raw);
        if last_hash.as_ref() == Some(&file_blake3) {
            std::thread::sleep(Duration::from_millis(cfg.interval_ms));
            continue;
        }
        last_hash = Some(file_blake3.clone());
        events_processed = events_processed.saturating_add(1);
        emit_watch_event(&cfg, events_processed, &file_blake3, &raw)?;
        if let Some(limit) = cfg.max_events {
            if events_processed >= limit {
                break;
            }
        }
        std::thread::sleep(Duration::from_millis(cfg.interval_ms));
    }
    Ok(())
}

fn collect_nssa_files_sorted(
    root: &Path,
    dir: &Path,
    depth: usize,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), UcmCliError> {
    if depth > MAX_SEED_DIR_DEPTH {
        return Err(UcmCliError::fail(
            E_UCM_CAPACITY_EXCEEDED,
            format!("seed directory traversal exceeded depth {MAX_SEED_DIR_DEPTH}"),
        ));
    }
    verify_existing_dir_no_symlinks(dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("seed dir symlink check: {e}")))?;
    let mut entries: Vec<(String, PathBuf, bool)> = Vec::new();
    let rd = fs::read_dir(dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("read_dir `{}`: {e}", dir.display())))?;
    for entry_res in rd {
        let entry =
            entry_res.map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("read_dir entry: {e}")))?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            UcmCliError::fail(E_NUCM_IO, format!("lstat `{}`: {e}", path.display()))
        })?;
        if meta.file_type().is_symlink() {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!("symlink `{}` rejected in seed directory", path.display()),
            ));
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') {
            continue;
        }
        entries.push((name, path, meta.is_dir()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path, is_dir) in entries {
        if is_dir {
            collect_nssa_files_sorted(root, &path, depth.saturating_add(1), out)?;
        } else if name.ends_with(".nssa") {
            if out.len() >= MAX_UCM_TERMS {
                return Err(UcmCliError::fail(
                    E_UCM_CAPACITY_EXCEEDED,
                    format!("seed directory exceeds maximum {MAX_UCM_TERMS} .nssa files"),
                ));
            }
            let rel = path
                .strip_prefix(root)
                .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("strip prefix: {e}")))?;
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            out.push((rel_str, path));
        }
    }
    Ok(())
}

fn derive_seed_ucm_path(rel_nssa: &str, prefix: Option<&UcmPath>) -> Result<UcmPath, StoreError> {
    let trimmed = rel_nssa.strip_suffix(".nssa").unwrap_or(rel_nssa);
    let mut normalized = String::with_capacity(trimmed.len());
    for ch in trimmed.chars() {
        match ch {
            '/' => normalized.push('.'),
            '-' => normalized.push('_'),
            c => normalized.push(c.to_ascii_lowercase()),
        }
    }
    let full = match prefix {
        Some(p) => format!("{}.{normalized}", p.as_str()),
        None => normalized,
    };
    UcmPath::parse(&full)
}

fn stage_seed_kernels(
    discovered: Vec<(String, PathBuf)>,
    prefix_path: Option<&UcmPath>,
    existing_terms: &BTreeMap<String, TermBinding>,
) -> Result<(Vec<(UcmPath, LoweredNssaProgram, String)>, Vec<Value>), UcmCliError> {
    let mut staged: Vec<(UcmPath, LoweredNssaProgram, String)> = Vec::new();
    let mut staged_paths: BTreeSet<String> = BTreeSet::new();
    let mut skipped: Vec<Value> = Vec::new();
    for (rel_path, full_path) in discovered {
        let ucm_path = match derive_seed_ucm_path(&rel_path, prefix_path) {
            Ok(p) => p,
            Err(e) => {
                skipped.push(json!({ "file": rel_path, "reason": e.to_string() }));
                continue;
            }
        };
        if existing_terms.contains_key(ucm_path.as_str())
            || !staged_paths.insert(ucm_path.as_str().to_string())
        {
            skipped.push(json!({
                "file": rel_path,
                "path": ucm_path.as_str(),
                "reason": "term path already exists in branch",
            }));
            continue;
        }
        let lowered = match parse_and_lower_nssa(&full_path) {
            Ok(l) => l,
            Err(e) => {
                skipped.push(json!({ "file": rel_path, "reason": e.message }));
                continue;
            }
        };
        if existing_terms.len().saturating_add(staged.len()) >= MAX_UCM_TERMS {
            return Err(UcmCliError::fail(
                E_UCM_CAPACITY_EXCEEDED,
                format!("seeding exceeds maximum {MAX_UCM_TERMS} terms"),
            ));
        }
        staged.push((ucm_path, lowered, rel_path));
    }
    Ok((staged, skipped))
}

fn persist_and_commit_seeded_batch(
    store: &mut LocalOfflineStore,
    store_dir: &Path,
    branch: &BranchName,
    expected_prev: Option<Blake3Hex32>,
    base_snap: NamespaceSnapshot,
    staged: Vec<(UcmPath, LoweredNssaProgram, String)>,
) -> Result<(Vec<Value>, Blake3Hex32, u64), UcmCliError> {
    let mut next_terms = base_snap.terms;
    let mut seeded_items: Vec<Value> = Vec::with_capacity(staged.len());
    for (ucm_path, lowered, rel_path) in staged {
        let receipt = put_flat_dag(store, &lowered.arena).map_err(map_store_err)?;
        let dag_blob = receipt.wire_blob_blake3().clone();
        let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
        next_terms.insert(
            ucm_path.as_str().to_string(),
            TermBinding {
                dag_blob: dag_blob.clone(),
                dag_root: dag_root.clone(),
                signature_digest: lowered.signature_digest.clone(),
                spec_id: None,
                npkg_v3_blob: None,
                callee_roots: Vec::new(),
                doc_summary: default_doc_summary(None, &lowered),
            },
        );
        seeded_items.push(json!({
            "file": rel_path,
            "path": ucm_path.as_str(),
            "dag_blob": dag_blob.to_hex(),
            "dag_root": dag_root.to_hex(),
            "signature_digest": lowered.signature_digest.to_hex(),
        }));
    }
    let (snapshot_digest, final_gen) = match expected_prev {
        None => {
            let snap = NamespaceSnapshot {
                generation: 0,
                parent_snapshot: None,
                terms: next_terms,
                patches: Vec::new(),
            };
            let dig = commit_branch_snapshot_cas(store, store_dir, branch, None, &snap)?;
            (dig, snap.generation)
        }
        Some(prev_head) if seeded_items.is_empty() => (prev_head, base_snap.generation),
        Some(prev_head) => {
            let next_gen = base_snap.generation.checked_add(1).ok_or_else(|| {
                UcmCliError::fail(E_UCM_CAPACITY_EXCEEDED, "generation counter overflow")
            })?;
            let snap = NamespaceSnapshot {
                generation: next_gen,
                parent_snapshot: Some(prev_head.clone()),
                terms: next_terms,
                patches: base_snap.patches,
            };
            let dig =
                commit_branch_snapshot_cas(store, store_dir, branch, Some(&prev_head), &snap)?;
            (dig, snap.generation)
        }
    };
    Ok((seeded_items, snapshot_digest, final_gen))
}

fn run_ucm_seed(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(
        args,
        "noble ucm seed",
        F_STORE | F_BRANCH | F_DIR | F_PREFIX,
    )?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(
            "unexpected positional argument for `noble ucm seed`",
        ));
    }
    let store_dir = require_store(&parsed, "noble ucm seed")?;
    let branch = resolve_branch(&parsed)?;
    let kernels_dir_raw = parsed.dir.ok_or_else(|| {
        ucm_usage_err("missing required `--dir <kernels_dir>` for `noble ucm seed`")
    })?;
    let kernels_dir = resolve_out_dir_path(&kernels_dir_raw)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid --dir path: {e}")))?;
    let prefix_path = match parsed.prefix.as_deref() {
        Some(p) => Some(UcmPath::parse(p).map_err(map_store_err)?),
        None => None,
    };

    let mut discovered: Vec<(String, PathBuf)> = Vec::new();
    collect_nssa_files_sorted(&kernels_dir, &kernels_dir, 0, &mut discovered)?;

    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (expected_prev, base_snap) = match read_branch_head_if_present(&store_dir, &branch)? {
        Some(head) => (
            Some(head.clone()),
            get_snapshot(&store, &head).map_err(map_store_err)?,
        ),
        None => (None, NamespaceSnapshot::empty()),
    };
    let (staged, skipped) = stage_seed_kernels(discovered, prefix_path.as_ref(), &base_snap.terms)?;
    let (seeded_items, snapshot_digest, final_gen) = persist_and_commit_seeded_batch(
        &mut store,
        &store_dir,
        &branch,
        expected_prev,
        base_snap,
        staged,
    )?;

    let json_val = json!({
        "schema": UCM_SEED_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "kernels_dir": kernels_dir.display().to_string(),
        "seeded_count": seeded_items.len(),
        "skipped_count": skipped.len(),
        "seeded": seeded_items,
        "skipped": skipped,
        "snapshot_digest": snapshot_digest.to_hex(),
        "generation": final_gen,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("seeded_count", seeded_items.len().to_string()),
        ("skipped_count", skipped.len().to_string()),
        ("snapshot_digest", snapshot_digest.to_hex()),
        ("generation", final_gen.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Seed", &rows)
}

#[derive(Clone, Copy)]
enum SyncDirection {
    Push,
    Pull,
}

#[derive(Clone, PartialEq, Eq)]
enum SyncBlobKind {
    Snapshot,
    Nfd1(Blake3Hex32),
    NpkgV3,
}

fn collect_snapshot_sync_blobs(
    snap_digest: &Blake3Hex32,
    snap: &NamespaceSnapshot,
) -> Result<BTreeMap<Blake3Hex32, SyncBlobKind>, UcmCliError> {
    let mut refs: BTreeMap<Blake3Hex32, SyncBlobKind> = BTreeMap::new();
    refs.insert(snap_digest.clone(), SyncBlobKind::Snapshot);
    for binding in snap.terms.values() {
        let dag_kind = SyncBlobKind::Nfd1(binding.dag_root.clone());
        if let Some(prev) = refs.insert(binding.dag_blob.clone(), dag_kind.clone()) {
            if prev != dag_kind {
                return Err(UcmCliError::fail(
                    E_NUCM_REMOTE_BUNDLE_INVALID,
                    format!(
                        "snapshot binds dag_blob `{}` to conflicting kinds/roots",
                        binding.dag_blob.to_hex()
                    ),
                ));
            }
        }
        if let Some(ref npkg) = binding.npkg_v3_blob {
            if let Some(prev) = refs.insert(npkg.clone(), SyncBlobKind::NpkgV3) {
                if prev != SyncBlobKind::NpkgV3 {
                    return Err(UcmCliError::fail(
                        E_NUCM_REMOTE_BUNDLE_INVALID,
                        format!(
                            "snapshot binds npkg_v3_blob `{}` to conflicting blob kind",
                            npkg.to_hex()
                        ),
                    ));
                }
            }
        }
    }
    Ok(refs)
}

fn validate_sync_blob_in_memory(
    digest: &Blake3Hex32,
    kind: &SyncBlobKind,
    raw: &[u8],
) -> Result<(), UcmCliError> {
    let actual = Blake3Hex32::of_bytes(raw);
    if &actual != digest {
        return Err(UcmCliError::fail(
            E_NUCM_REMOTE_TAMPER,
            format!(
                "sync blob `{}` failed BLAKE3 verification (actual={})",
                digest.to_hex(),
                actual.to_hex()
            ),
        ));
    }
    match kind {
        SyncBlobKind::Snapshot => {
            let _ = NamespaceSnapshot::decode_wire(raw).map_err(map_store_err)?;
        }
        SyncBlobKind::Nfd1(expected_root) => {
            let expected = DagDigest::parse_hex(&expected_root.to_hex()).map_err(map_flat_err)?;
            let arena = FlatDagArena::decode_nfd1(raw).map_err(map_flat_err)?;
            if arena.root_digest() != expected {
                return Err(UcmCliError::fail(
                    E_FLAT_DAG_ROOT_MISMATCH,
                    format!(
                        "sync NFD1 blob `{}` root mismatch: expected={}, actual={}",
                        digest.to_hex(),
                        expected_root.to_hex(),
                        arena.root_digest().to_hex()
                    ),
                ));
            }
        }
        SyncBlobKind::NpkgV3 => {
            verify_npkg_v3_container_bytes(raw).map_err(map_store_err)?;
        }
    }
    Ok(())
}

fn check_sync_monotonic_target(
    dst_existing: Option<&LocalOfflineStore>,
    dst_head_opt: Option<&Blake3Hex32>,
    branch: &BranchName,
    src_head: &Blake3Hex32,
    src_snap: &NamespaceSnapshot,
) -> Result<(), UcmCliError> {
    let Some(dst_head) = dst_head_opt else {
        return Ok(());
    };
    let Some(dst_ro) = dst_existing else {
        return Err(UcmCliError::fail(
            E_NUCM_STORE,
            "destination branch head exists without destination blob store",
        ));
    };
    let dst_snap = get_snapshot(dst_ro, dst_head).map_err(map_store_err)?;
    if src_snap.generation < dst_snap.generation
        || (src_snap.generation == dst_snap.generation && src_head != dst_head)
    {
        return Err(UcmCliError::fail(
            E_UCM_GENERATION_REGRESSION,
            format!(
                "refusing non-monotonic sync on branch `{}`: source gen {} cannot overwrite target gen {}",
                branch.as_str(),
                src_snap.generation,
                dst_snap.generation
            ),
        ));
    }
    Ok(())
}

fn stage_missing_sync_blobs(
    src_store: &LocalOfflineStore,
    dst_existing: Option<&LocalOfflineStore>,
    ref_blobs: &BTreeMap<Blake3Hex32, SyncBlobKind>,
) -> Result<(Vec<(Blake3Hex32, Vec<u8>)>, usize), UcmCliError> {
    let mut pending_writes: Vec<(Blake3Hex32, Vec<u8>)> = Vec::new();
    let mut already_present_blobs = 0usize;
    for (digest, kind) in ref_blobs {
        let existing_bytes = match dst_existing {
            Some(st) => st.get_blob(digest).map_err(map_store_err)?,
            None => None,
        };
        if let Some(bytes) = existing_bytes {
            validate_sync_blob_in_memory(digest, kind, &bytes)?;
            already_present_blobs = already_present_blobs.saturating_add(1);
        } else {
            let raw = src_store
                .get_blob(digest)
                .map_err(map_store_err)?
                .ok_or_else(|| {
                    UcmCliError::fail(
                        E_UCM_CLOSURE_BLOB_MISSING,
                        format!("source blob `{}` missing during sync", digest.to_hex()),
                    )
                })?;
            validate_sync_blob_in_memory(digest, kind, &raw)?;
            pending_writes.push((digest.clone(), raw));
        }
    }
    Ok((pending_writes, already_present_blobs))
}

fn run_ucm_sync(args: &[String], direction: SyncDirection) -> Result<(), UcmCliError> {
    let (cmd, schema, title) = match direction {
        SyncDirection::Push => (
            "noble ucm sync-push",
            UCM_SYNC_PUSH_SCHEMA_V1,
            "Noble UCM Sync Push",
        ),
        SyncDirection::Pull => (
            "noble ucm sync-pull",
            UCM_SYNC_PULL_SCHEMA_V1,
            "Noble UCM Sync Pull",
        ),
    };
    let parsed = parse_ucm_flags(args, cmd, F_STORE | F_PEER_STORE | F_BRANCH)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(());
    }
    if !parsed.positionals.is_empty() {
        return Err(ucm_usage_err(format!(
            "unexpected positional argument for `{cmd}`"
        )));
    }
    let local_store_dir = require_store(&parsed, cmd)?;
    let branch = resolve_branch(&parsed)?;
    let peer_store_dir = parsed.peer_store.ok_or_else(|| {
        ucm_usage_err(format!("missing required `--peer-store <dir>` for `{cmd}`"))
    })?;
    let (src_dir, dst_dir) = match direction {
        SyncDirection::Push => (local_store_dir, peer_store_dir),
        SyncDirection::Pull => (peer_store_dir, local_store_dir),
    };

    let src_store = LocalOfflineStore::open_existing(src_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (src_head, src_snap) = load_branch_snapshot(&src_store, &src_dir, &branch)?;
    let dst_existing = open_existing_store_if_present(&dst_dir)?;
    let dst_head_opt = read_branch_head_if_present(&dst_dir, &branch)?;
    check_sync_monotonic_target(
        dst_existing.as_ref(),
        dst_head_opt.as_ref(),
        &branch,
        &src_head,
        &src_snap,
    )?;

    let ref_blobs = collect_snapshot_sync_blobs(&src_head, &src_snap)?;
    let (pending_writes, already_present_blobs) =
        stage_missing_sync_blobs(&src_store, dst_existing.as_ref(), &ref_blobs)?;
    let mut dst_store = LocalOfflineStore::open(dst_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let transferred_blobs = apply_sync_writes(
        &mut dst_store,
        &dst_dir,
        &branch,
        dst_head_opt.as_ref(),
        &src_head,
        &pending_writes,
    )?;
    let json_val = json!({
        "schema": schema,
        "ok": true,
        "branch": branch.as_str(),
        "source_store": src_dir.display().to_string(),
        "target_store": dst_dir.display().to_string(),
        "snapshot_digest": src_head.to_hex(),
        "transferred_blobs": transferred_blobs,
        "already_present_blobs": already_present_blobs,
        "target_generation": src_snap.generation,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("transferred_blobs", transferred_blobs.to_string()),
        ("already_present", already_present_blobs.to_string()),
        ("target_generation", src_snap.generation.to_string()),
        ("snapshot_digest", src_head.to_hex()),
    ];
    emit_ucm_report(parsed.format, &json_val, title, &rows)
}

fn apply_sync_writes(
    dst_store: &mut LocalOfflineStore,
    dst_dir: &Path,
    branch: &BranchName,
    dst_head_opt: Option<&Blake3Hex32>,
    src_head: &Blake3Hex32,
    pending_writes: &[(Blake3Hex32, Vec<u8>)],
) -> Result<usize, UcmCliError> {
    let mut transferred_blobs = 0usize;
    for (digest, raw) in pending_writes {
        dst_store
            .put_blob_verified(digest, raw)
            .map_err(map_store_err)?;
        transferred_blobs = transferred_blobs.saturating_add(1);
    }
    if dst_head_opt != Some(src_head) {
        commit_branch_head_cas_inner(dst_dir, branch, dst_head_opt, src_head)?;
    }
    Ok(transferred_blobs)
}

pub(crate) fn resolve_term_selector<'a>(
    snap: &'a NamespaceSnapshot,
    selector: &str,
) -> Result<(String, &'a TermBinding, Vec<String>), UcmCliError> {
    if let Some(hash_prefix) = selector.strip_prefix('#') {
        let query = TermQuery {
            prefix: None,
            hash_prefix: Some(hash_prefix.to_ascii_lowercase()),
            signature_digest: None,
            spec_id: None,
        };
        let matches = find_terms(snap, &query).map_err(map_store_err)?;
        let Some(first) = matches.first() else {
            return Err(UcmCliError::fail(
                E_UCM_TERM_NOT_FOUND,
                format!("no term matching hash prefix `#{hash_prefix}`"),
            ));
        };
        let same_dag = matches.iter().all(|m| {
            m.binding.dag_root == first.binding.dag_root
                && m.binding.dag_blob == first.binding.dag_blob
        });
        if !same_dag {
            return Err(UcmCliError::fail(
                E_NUCM_AMBIGUOUS_HASH,
                format!(
                    "hash prefix `#{hash_prefix}` matched {} distinct terms; provide a longer prefix",
                    matches.len()
                ),
            ));
        }
        let binding = snap.terms.get(&first.path).ok_or_else(|| {
            UcmCliError::fail(E_UCM_TERM_NOT_FOUND, "matched path missing from snapshot")
        })?;
        let aliases: Vec<String> = matches[1..].iter().map(|m| m.path.clone()).collect();
        Ok((first.path.clone(), binding, aliases))
    } else {
        let path = UcmPath::parse(selector).map_err(map_store_err)?;
        let binding = snap.terms.get(path.as_str()).ok_or_else(|| {
            UcmCliError::fail(
                E_UCM_TERM_NOT_FOUND,
                format!("term `{}` not found in branch", path.as_str()),
            )
        })?;
        let aliases: Vec<String> = snap
            .terms
            .iter()
            .filter(|(k, b)| {
                k.as_str() != path.as_str()
                    && b.dag_root == binding.dag_root
                    && b.dag_blob == binding.dag_blob
            })
            .map(|(k, _)| k.clone())
            .collect();
        Ok((path.as_str().to_string(), binding, aliases))
    }
}

pub(crate) fn derive_view_fn_name(ucm_path: &str) -> String {
    let leaf = match ucm_path.rsplit('.').next() {
        Some(seg) => seg,
        None => DEFAULT_NFD1_VIEW_FN_NAME,
    };
    if validate_nfd1_view_fn_name(leaf).is_ok() {
        leaf.to_string()
    } else {
        let prefixed = format!("fn_{leaf}");
        if validate_nfd1_view_fn_name(&prefixed).is_ok() {
            prefixed
        } else {
            DEFAULT_NFD1_VIEW_FN_NAME.to_string()
        }
    }
}

fn term_match_to_json(item: &TermMatch) -> Value {
    let TermMatch { path, binding } = item;
    let TermBinding {
        dag_blob,
        dag_root,
        signature_digest,
        spec_id,
        npkg_v3_blob,
        callee_roots,
        doc_summary,
    } = binding;
    let callees: Vec<String> = callee_roots.iter().map(Blake3Hex32::to_hex).collect();
    json!({
        "path": path,
        "dag_blob": dag_blob.to_hex(),
        "dag_root": dag_root.to_hex(),
        "signature_digest": signature_digest.to_hex(),
        "spec_id": spec_id.as_ref().map(Blake3Hex32::to_hex),
        "npkg_v3_blob": npkg_v3_blob.as_ref().map(Blake3Hex32::to_hex),
        "callee_roots": callees,
        "doc_summary": doc_summary,
    })
}

fn conflict_to_json(conflict: &MergeConflict) -> Value {
    let MergeConflict {
        path,
        base_root,
        ours_root,
        theirs_root,
        reason,
    } = conflict;
    json!({
        "path": path,
        "base_root": base_root.as_ref().map(Blake3Hex32::to_hex),
        "ours_root": ours_root.as_ref().map(Blake3Hex32::to_hex),
        "theirs_root": theirs_root.as_ref().map(Blake3Hex32::to_hex),
        "reason": reason,
    })
}

fn read_bounded_file(path: &Path, max_bytes: usize, label: &str) -> Result<Vec<u8>, UcmCliError> {
    let resolved = resolve_out_dir_path(path)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid path for {label}: {e}")))?;
    reject_symlink_in_path(&resolved, false)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink path for {label}: {e}")))?;
    read_regular_file_nofollow(&resolved, max_bytes).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => {
            UcmCliError::fail(E_NUCM_IO, format!("symlink rejected for {label}: {msg}"))
        }
        ReadRegularFileError::Other => UcmCliError::fail(
            E_NUCM_IO,
            format!(
                "failed reading regular {label} `{}` within {max_bytes} bytes",
                path.display()
            ),
        ),
    })
}

pub(crate) fn emit_ucm_report(
    format: UcmOutputFormat,
    json_val: &Value,
    title: &str,
    rows: &[(&str, String)],
) -> Result<(), UcmCliError> {
    match format {
        UcmOutputFormat::Json => print_json(json_val),
        UcmOutputFormat::Text => {
            println!("{title}");
            for (label, value) in rows {
                println!("  {label:<18} : {value}");
            }
            println!("  execution_admitted : false");
            Ok(())
        }
    }
}

fn print_json(val: &Value) -> Result<(), UcmCliError> {
    let rendered = serde_json::to_string_pretty(val)
        .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
    println!("{rendered}");
    Ok(())
}

pub(crate) fn ucm_usage_err(msg: impl Into<String>) -> UcmCliError {
    UcmCliError {
        code: E_NUCM_USAGE,
        message: msg.into(),
        exit_code: 2,
    }
}

pub(crate) fn map_flat_err(err: FlatDagError) -> UcmCliError {
    UcmCliError {
        code: err.code,
        message: err.message,
        exit_code: 1,
    }
}

fn map_view_err(msg: String) -> UcmCliError {
    if msg.starts_with(E_NFD1_VIEW_INVALID_STYLE) {
        UcmCliError {
            code: E_NFD1_VIEW_INVALID_STYLE,
            message: msg,
            exit_code: 2,
        }
    } else if msg.starts_with(E_NFD1_VIEW_INVALID_FN_NAME) {
        UcmCliError {
            code: E_NFD1_VIEW_INVALID_FN_NAME,
            message: msg,
            exit_code: 2,
        }
    } else if msg.starts_with(E_NFD1_VIEW_UNSUPPORTED_ROOT) {
        UcmCliError::fail(E_NFD1_VIEW_UNSUPPORTED_ROOT, msg)
    } else if msg.starts_with(E_NFD1_VIEW_PROJECTION_FAILED) {
        UcmCliError::fail(E_NFD1_VIEW_PROJECTION_FAILED, msg)
    } else {
        UcmCliError::fail(E_NFD1_VIEW_INVALID_PROG, msg)
    }
}

pub(crate) fn map_store_err(err: StoreError) -> UcmCliError {
    match err {
        StoreError::BlobDigestMismatch { expected, actual } => UcmCliError::fail(
            E_NUCM_REMOTE_TAMPER,
            format!(
                "blob BLAKE3 mismatch: expected={}, actual={}",
                expected.to_hex(),
                actual.to_hex()
            ),
        ),
        StoreError::Storage(msg) => {
            let known_codes = [
                E_UCM_INVALID_PATH,
                E_UCM_WIRE_MAGIC,
                E_UCM_WIRE_TRUNCATED,
                E_UCM_WIRE_TRAILING_BYTES,
                E_UCM_WIRE_NON_CANONICAL,
                E_UCM_WIRE_TOO_LARGE,
                E_UCM_WIRE_INVALID_UTF8,
                E_UCM_SNAPSHOT_NOT_FOUND,
                E_UCM_TERM_ALREADY_EXISTS,
                E_UCM_TERM_NOT_FOUND,
                E_UCM_GENERATION_REGRESSION,
                E_UCM_CAPACITY_EXCEEDED,
                E_UCM_INVALID_NPKG_V3,
                E_UCM_CLOSURE_BLOB_MISSING,
                E_UCM_CLOSURE_INVALID,
                E_UCM_INVALID_QUERY,
                E_FLAT_DAG_BLOB_NOT_FOUND,
                E_FLAT_DAG_ROOT_MISMATCH,
            ];
            let mut matched = E_NUCM_STORE;
            for code in known_codes {
                if msg.starts_with(code) {
                    matched = code;
                    break;
                }
            }
            UcmCliError::fail(matched, msg)
        }
        StoreError::BlobTooLarge { actual, max } => UcmCliError::fail(
            E_UCM_WIRE_TOO_LARGE,
            format!("blob size {actual} exceeds max {max}"),
        ),
        StoreError::CapacityExceeded { kind, max } => UcmCliError::fail(
            E_UCM_CAPACITY_EXCEEDED,
            format!("storage capacity exceeded for `{kind}` (max {max})"),
        ),
        StoreError::ContractAlreadyFrozenConflict {
            contract_id,
            existing_blake3: _,
            incoming_blake3: _,
        } => UcmCliError::fail(
            E_NUCM_STORE,
            format!("contract `{}` already frozen", contract_id.to_hex()),
        ),
        StoreError::ContractNotFound(contract_id) => UcmCliError::fail(
            E_NUCM_STORE,
            format!("contract `{}` not found", contract_id.to_hex()),
        ),
        StoreError::Core(e) => UcmCliError::fail(E_NUCM_STORE, e.to_string()),
        StoreError::AdmissionRejected(reason) => {
            UcmCliError::fail(E_NUCM_STORE, format!("admission rejected: {reason:?}"))
        }
    }
}
