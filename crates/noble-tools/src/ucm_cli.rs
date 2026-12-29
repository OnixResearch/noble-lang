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

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_ssa_ast::{
    ast::{StoreWorldEntryPre, StoreWorldSsaProgram, WritableTableExtent},
    builtins::BuiltinCalleeResolver,
    parser::parse_store_world_ssa_with_resolver,
};
use noble_store_core::core::{
    decode_hex_bytes, reject_duplicate_json_keys, Blake3Hex32, MAX_BUNDLE_BYTES,
};
use noble_store_core::flat_dag_store::{
    get_flat_dag, get_store_world_prog_dag, put_flat_dag, E_FLAT_DAG_BLOB_NOT_FOUND,
    E_FLAT_DAG_ROOT_MISMATCH,
};
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path, ReadRegularFileError,
};
use noble_store_core::local_disk::{write_file_atomic_nofollow, LocalOfflineStore};
use noble_store_core::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    add_term, alias_term, build_remote_closure_plan, diff_snapshots, find_terms, get_snapshot,
    is_npkg_v3_magic, merge_snapshots, move_term, put_snapshot, update_term,
    verify_remote_closure_blobs, MergeConflict, MergeOutcome, NamespaceSnapshot, RemoteClosurePlan,
    TermBinding, TermMatch, TermQuery, UcmPath, E_UCM_CAPACITY_EXCEEDED,
    E_UCM_CLOSURE_BLOB_MISSING, E_UCM_CLOSURE_INVALID, E_UCM_GENERATION_REGRESSION,
    E_UCM_INVALID_NPKG_V3, E_UCM_INVALID_PATH, E_UCM_INVALID_QUERY, E_UCM_SNAPSHOT_NOT_FOUND,
    E_UCM_TERM_ALREADY_EXISTS, E_UCM_TERM_NOT_FOUND, E_UCM_WIRE_INVALID_UTF8, E_UCM_WIRE_MAGIC,
    E_UCM_WIRE_NON_CANONICAL, E_UCM_WIRE_TOO_LARGE, E_UCM_WIRE_TRAILING_BYTES,
    E_UCM_WIRE_TRUNCATED, MAX_UCM_CALLEE_ROOTS, MAX_UCM_CLOSURE_BLOBS,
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

/// Honest boundary admission note emitted on remote bundle pack/verify.
pub const UCM_REMOTE_ADMISSION_NOTE: &str = "Remote closure verifies BLAKE3 integrity and .npkg v3 magic only; \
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

/// Machine-checkable error codes specific to `noble ucm` CLI operations.
pub const E_NUCM_USAGE: &str = "E_NUCM_USAGE";
pub const E_NUCM_IO: &str = "E_NUCM_IO";
pub const E_NUCM_INVALID_BRANCH: &str = "E_NUCM_INVALID_BRANCH";
pub const E_NUCM_BRANCH_EXISTS: &str = "E_NUCM_BRANCH_EXISTS";
pub const E_NUCM_BRANCH_NOT_FOUND: &str = "E_NUCM_BRANCH_NOT_FOUND";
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
  noble ucm add <file.nssa> --as <path> --store <dir> [--branch main] [--spec-id <hex64>] [--callee-root <hex64>]... [--doc <summary>] [--json]
      Parse .nssa, compute canonical signature_digest, store NFD1 DAG in CAS, and bind <path>.
  noble ucm update <file.nssa> --as <path> --store <dir> [--branch main] [--spec-id <hex64>] [--callee-root <hex64>]... [--doc <summary>] [--json]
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
  noble ucm remote-pack <path> --npkg <file.npkg> --store <dir> --out <bundle.json> [--branch main] [--json]
      Pack a term's NFD1 closure and verified .npkg v3 container into a remote transfer bundle.
  noble ucm remote-verify --bundle <bundle.json> --store <dir> [--json]
      Import missing closure blobs with fail-closed BLAKE3 and .npkg v3 magic verification (execution_admitted=false).";

/// Closed output format selector for `noble ucm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UcmOutputFormat {
    Text,
    Json,
}

/// Validated symlink-safe branch name (`[a-zA-Z0-9._-]`, `1..=64` bytes, no `.` / `..` / `/`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct BranchName(String);

impl BranchName {
    fn parse(raw: &str) -> Result<Self, UcmCliError> {
        if raw.is_empty() || raw.len() > MAX_UCM_BRANCH_BYTES {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!(
                    "branch name `{raw}` length outside 1..={MAX_UCM_BRANCH_BYTES}"
                ),
            ));
        }
        if raw == "." || raw == ".." || raw.contains("..") || raw.contains('/') {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!("branch name `{raw}` contains forbidden path traversal sequence"),
            ));
        }
        if !raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
        {
            return Err(UcmCliError::fail(
                E_NUCM_INVALID_BRANCH,
                format!("branch name `{raw}` must contain only [a-zA-Z0-9._-]"),
            ));
        }
        Ok(Self(raw.to_string()))
    }

    fn as_str(&self) -> &str {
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
        "remote-pack" => run_ucm_remote_pack(rest),
        "remote-verify" => run_ucm_remote_verify(rest),
        other => {
            eprintln!("{UCM_CLI_USAGE}");
            Err(ucm_usage_err(format!(
                "unknown subcommand `{other}` for `noble ucm`"
            )))
        }
    }
}

struct ParsedUcmFlags {
    positionals: Vec<String>,
    store: Option<PathBuf>,
    branch: Option<String>,
    as_path: Option<String>,
    spec_id: Option<String>,
    callee_roots: Vec<String>,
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
            format: UcmOutputFormat::Text,
            help: false,
        }
    }
}

fn parse_ucm_flags(args: &[String], cmd: &str) -> Result<ParsedUcmFlags, UcmCliError> {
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
            "--once" => {
                parsed.once = true;
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--as" | "--spec-id" | "--callee-root" | "--doc"
            | "--style" | "--out" | "--prefix" | "--hash" | "--sig" | "--base" | "--ours"
            | "--theirs" | "--into" | "--npkg" | "--bundle" => {
                let val = args.get(i.saturating_add(1)).ok_or_else(|| {
                    ucm_usage_err(format!("{arg} requires a value for `{cmd}`"))
                })?;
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
                    assign_ucm_flag(&mut parsed, flag, val, cmd)?;
                } else if other.starts_with('-') {
                    return Err(ucm_usage_err(format!(
                        "unknown argument `{other}` for `{cmd}`"
                    )));
                } else {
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
        | "--into" | "--npkg" | "--bundle" => Some((flag, val)),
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
        other => Err(ucm_usage_err(format!(
            "unknown flag `{other}` for `{cmd}`"
        ))),
    }
}

fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn assign_once_path(
    slot: &mut Option<PathBuf>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn require_store(parsed: &ParsedUcmFlags, cmd: &str) -> Result<PathBuf, UcmCliError> {
    parsed
        .store
        .clone()
        .ok_or_else(|| ucm_usage_err(format!("missing required `--store <dir>` for `{cmd}`")))
}

fn resolve_branch(parsed: &ParsedUcmFlags) -> Result<BranchName, UcmCliError> {
    let raw = match parsed.branch.as_deref() {
        Some(name) => name,
        None => DEFAULT_UCM_BRANCH,
    };
    BranchName::parse(raw)
}

fn branch_head_path(store_dir: &Path, branch: &BranchName) -> Result<PathBuf, UcmCliError> {
    let root = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    reject_symlink_in_path(&root, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in store path: {e}")))?;
    Ok(root
        .join("ucm-branches")
        .join(format!("{}.head", branch.as_str())))
}

fn write_branch_head(
    store_dir: &Path,
    branch: &BranchName,
    digest: &Blake3Hex32,
) -> Result<(), UcmCliError> {
    let path = branch_head_path(store_dir, branch)?;
    let content = format!("{}\n", digest.to_hex());
    write_file_atomic_nofollow(&path, content.as_bytes())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write branch head: {e}")))
}

fn read_branch_head_if_present(
    store_dir: &Path,
    branch: &BranchName,
) -> Result<Option<Blake3Hex32>, UcmCliError> {
    let path = branch_head_path(store_dir, branch)?;
    match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(UcmCliError::fail(
                E_NUCM_IO,
                format!("stat branch head `{}`: {e}", path.display()),
            ));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!(
                        "branch head `{}` is a symlink or non-regular file",
                        path.display()
                    ),
                ));
            }
        }
    }
    let raw = read_bounded_file(&path, MAX_BRANCH_HEAD_BYTES, "branch head")?;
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

fn load_branch_snapshot(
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

struct LoweredNssaProgram {
    prog: StoreWorldSsaProgram,
    arena: FlatDagArena,
    signature_digest: Blake3Hex32,
    dag_root: Blake3Hex32,
    wire_bytes: Vec<u8>,
    wire_blob_blake3: Blake3Hex32,
}

fn parse_and_lower_nssa(path: &Path) -> Result<LoweredNssaProgram, UcmCliError> {
    let raw = read_bounded_file(path, MAX_FLAT_DAG_BYTES, ".nssa input")?;
    let source = String::from_utf8(raw).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_INVALID_NSSA,
            format!("`{}` is not valid UTF-8: {e}", path.display()),
        )
    })?;
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(&source, &resolver).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_INVALID_NSSA,
            format!("failed parsing `{}` as StoreWorld .nssa: {e}", path.display()),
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
    })
}

fn parse_optional_hex32(
    raw: Option<&str>,
    flag: &str,
) -> Result<Option<Blake3Hex32>, UcmCliError> {
    match raw {
        None => Ok(None),
        Some(hex) => {
            let parsed = Blake3Hex32::parse_hex(hex).map_err(|e| {
                ucm_usage_err(format!("invalid {flag} digest `{hex}`: {e}"))
            })?;
            Ok(Some(parsed))
        }
    }
}

fn parse_callee_roots(raws: &[String]) -> Result<Vec<Blake3Hex32>, UcmCliError> {
    let mut out: Vec<Blake3Hex32> = Vec::with_capacity(raws.len());
    for raw in raws {
        let digest = Blake3Hex32::parse_hex(raw).map_err(|e| {
            ucm_usage_err(format!("invalid --callee-root digest `{raw}`: {e}"))
        })?;
        out.push(digest);
    }
    Ok(out)
}

fn run_ucm_init(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm init")?;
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
    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;

    if read_branch_head_if_present(&store_dir, &branch)?.is_some() {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_EXISTS,
            format!("branch `{}` already exists", branch.as_str()),
        ));
    }

    let snap = NamespaceSnapshot::empty();
    let digest = put_snapshot(&mut store, &snap).map_err(map_store_err)?;
    write_branch_head(&store_dir, &branch, &digest)?;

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
    doc: Option<String>,
    format: UcmOutputFormat,
}

fn parse_term_mutate_input(
    args: &[String],
    cmd: &str,
    usage: &str,
) -> Result<Option<TermMutateInput>, UcmCliError> {
    let parsed = parse_ucm_flags(args, cmd)?;
    if parsed.help {
        println!("{UCM_CLI_USAGE}");
        return Ok(None);
    }
    if parsed.positionals.len() != 1 {
        return Err(ucm_usage_err(usage));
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
        doc: parsed.doc,
        format: parsed.format,
    }))
}

fn commit_branch_snapshot(
    store: &mut LocalOfflineStore,
    store_dir: &Path,
    branch: &BranchName,
    next_snap: &NamespaceSnapshot,
) -> Result<Blake3Hex32, UcmCliError> {
    let next_digest = put_snapshot(store, next_snap).map_err(map_store_err)?;
    write_branch_head(store_dir, branch, &next_digest)?;
    Ok(next_digest)
}

fn run_ucm_add(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_term_mutate_input(
        args,
        "noble ucm add",
        "usage: noble ucm add <file.nssa> --as <path> --store <dir> [--branch main] [--json]",
    )?
    else {
        return Ok(());
    };
    let lowered = parse_and_lower_nssa(&inp.file_path)?;
    let mut store = LocalOfflineStore::open(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_prev_head, snap) = load_branch_snapshot(&store, &inp.store_dir, &inp.branch)?;
    let receipt = put_flat_dag(&mut store, &lowered.arena).map_err(map_store_err)?;
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let doc_summary = match inp.doc {
        Some(doc) => doc,
        None => format!("fn {} (arity={})", lowered.prog.fn_name(), lowered.prog.arity()),
    };
    let binding = TermBinding {
        dag_blob: dag_blob.clone(),
        dag_root: dag_root.clone(),
        signature_digest: lowered.signature_digest.clone(),
        spec_id: inp.spec_id.clone(),
        npkg_v3_blob: None,
        callee_roots: inp.callee_roots.clone(),
        doc_summary,
    };

    let next_snap = add_term(&snap, &inp.ucm_path, binding).map_err(map_store_err)?;
    let next_digest = commit_branch_snapshot(&mut store, &inp.store_dir, &inp.branch, &next_snap)?;
    let callee_hexes: Vec<String> = inp.callee_roots.iter().map(Blake3Hex32::to_hex).collect();
    let json_val = json!({
        "schema": UCM_ADD_SCHEMA_V1,
        "ok": true,
        "branch": inp.branch.as_str(),
        "path": inp.ucm_path.as_str(),
        "dag_blob": dag_blob.to_hex(),
        "dag_root": dag_root.to_hex(),
        "signature_digest": lowered.signature_digest.to_hex(),
        "ssa_blake3": lowered.prog.ssa_blake3(),
        "spec_id": inp.spec_id.as_ref().map(Blake3Hex32::to_hex),
        "callee_roots": callee_hexes,
        "snapshot_digest": next_digest.to_hex(),
        "generation": next_snap.generation,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", inp.branch.as_str().to_string()),
        ("path", inp.ucm_path.as_str().to_string()),
        ("dag_root", dag_root.to_hex()),
        ("dag_blob", dag_blob.to_hex()),
        ("signature_digest", lowered.signature_digest.to_hex()),
        ("generation", next_snap.generation.to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Add", &rows)
}

fn run_ucm_update(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_term_mutate_input(
        args,
        "noble ucm update",
        "usage: noble ucm update <file.nssa> --as <path> --store <dir> [--branch main] [--json]",
    )?
    else {
        return Ok(());
    };
    let lowered = parse_and_lower_nssa(&inp.file_path)?;
    let mut store = LocalOfflineStore::open(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_prev_head, snap) = load_branch_snapshot(&store, &inp.store_dir, &inp.branch)?;
    let existing = snap.terms.get(inp.ucm_path.as_str()).ok_or_else(|| {
        UcmCliError::fail(
            E_UCM_TERM_NOT_FOUND,
            format!("cannot update unknown term `{}`", inp.ucm_path.as_str()),
        )
    })?;
    let receipt = put_flat_dag(&mut store, &lowered.arena).map_err(map_store_err)?;
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let doc_summary = match inp.doc {
        Some(doc) => doc,
        None => format!("fn {} (arity={})", lowered.prog.fn_name(), lowered.prog.arity()),
    };
    let new_binding = TermBinding {
        dag_blob: dag_blob.clone(),
        dag_root: dag_root.clone(),
        signature_digest: lowered.signature_digest.clone(),
        spec_id: inp.spec_id.or_else(|| existing.spec_id.clone()),
        npkg_v3_blob: existing.npkg_v3_blob.clone(),
        callee_roots: inp.callee_roots,
        doc_summary,
    };

    let (next_snap, patch) =
        update_term(&snap, &inp.ucm_path, new_binding).map_err(map_store_err)?;
    let next_digest = commit_branch_snapshot(&mut store, &inp.store_dir, &inp.branch, &next_snap)?;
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

fn run_ucm_path_rebind(args: &[String], kind: RebindKind) -> Result<(), UcmCliError> {
    let (cmd, usage, schema, src_key, dst_key, title) = match kind {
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
    };
    let parsed = parse_ucm_flags(args, cmd)?;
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
    let (_prev_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    let next_snap = match kind {
        RebindKind::Move => move_term(&snap, &src_path, &dst_path).map_err(map_store_err)?,
        RebindKind::Alias => alias_term(&snap, &src_path, &dst_path).map_err(map_store_err)?,
    };
    let binding = next_snap.terms.get(dst_path.as_str()).ok_or_else(|| {
        UcmCliError::fail(E_UCM_TERM_NOT_FOUND, "rebound binding missing unexpectedly")
    })?;
    let next_digest = commit_branch_snapshot(&mut store, &store_dir, &branch, &next_snap)?;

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
    let parsed = parse_ucm_flags(args, "noble ucm view")?;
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
    let (resolved_path, binding) = resolve_term_selector(&snap, selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let prog = get_store_world_prog_dag(&store, &binding.dag_blob, expected_root)
        .map_err(map_store_err)?;

    let fn_name = derive_view_fn_name(&resolved_path);
    let rendered =
        render_store_world_prog_view(&prog, style, &fn_name).map_err(map_view_err)?;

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
    let parsed = parse_ucm_flags(args, "noble ucm find")?;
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
            println!("Noble UCM Find (branch={}, count={})", branch.as_str(), matches.len());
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
    let parsed = parse_ucm_flags(args, "noble ucm diff")?;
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
        ("renamed_same_hash", diff.renamed_same_hash.len().to_string()),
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
    let parsed = parse_ucm_flags(args, "noble ucm merge")?;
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
    let (_ho, snap_ours) = load_branch_snapshot(&store, &store_dir, &ours_b)?;
    let (_ht, snap_theirs) = load_branch_snapshot(&store, &store_dir, &theirs_b)?;

    match merge_snapshots(&snap_base, &snap_ours, &snap_theirs).map_err(map_store_err)? {
        MergeOutcome::Clean(merged) => {
            let digest = commit_branch_snapshot(&mut store, &store_dir, &into_b, &merged)?;
            emit_merge_clean(parsed.format, &base_b, &ours_b, &theirs_b, &into_b, &digest, &merged)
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
    if format == UcmOutputFormat::Json {
        print_json(&json_val)?;
    }
    Err(UcmCliError::fail(
        E_NUCM_MERGE_CONFLICT,
        format!(
            "3-way namespace merge failed with {} conflict(s)",
            conflicts.len()
        ),
    ))
}

#[derive(Serialize, Deserialize)]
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
    let store = LocalOfflineStore::open(store_dir.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let Some(head) = read_branch_head_if_present(store_dir, branch)? else {
        return Ok(ScratchBranchPreview {
            exists_in_branch: false,
            alpha_equivalent: false,
            previous_root: None,
            affected_dependents: Vec::new(),
        });
    };
    let snap = get_snapshot(&store, &head).map_err(map_store_err)?;
    let Some(existing) = snap.terms.get(ucm_path.as_str()) else {
        return Ok(ScratchBranchPreview {
            exists_in_branch: false,
            alpha_equivalent: false,
            previous_root: None,
            affected_dependents: Vec::new(),
        });
    };
    let candidate = TermBinding {
        dag_blob: lowered.wire_blob_blake3.clone(),
        dag_root: lowered.dag_root.clone(),
        signature_digest: lowered.signature_digest.clone(),
        spec_id: existing.spec_id.clone(),
        npkg_v3_blob: existing.npkg_v3_blob.clone(),
        callee_roots: existing.callee_roots.clone(),
        doc_summary: existing.doc_summary.clone(),
    };
    let (_preview_snap, patch) =
        update_term(&snap, ucm_path, candidate).map_err(map_store_err)?;
    Ok(ScratchBranchPreview {
        exists_in_branch: true,
        alpha_equivalent: patch.alpha_equivalent,
        previous_root: Some(patch.old_root.to_hex()),
        affected_dependents: patch.affected_dependents,
    })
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

fn run_ucm_scratch(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm scratch")?;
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
    let rec = build_scratch_cache_record(&lowered);
    let cache_file = resolve_out_dir_path(&store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?
        .join("ucm-scratch-cache")
        .join(format!("{}.json", rec.dag_root));
    let cache_hit = check_or_populate_scratch_cache(&cache_file, &rec)?;
    let preview = preview_scratch_against_branch(&store_dir, &branch, &ucm_path, &lowered)?;

    let json_val = json!({
        "schema": UCM_SCRATCH_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "path": ucm_path.as_str(),
        "once": parsed.once,
        "dag_root": rec.dag_root,
        "dag_blob": rec.dag_blob,
        "signature_digest": rec.signature_digest,
        "ssa_blake3": rec.ssa_blake3,
        "cache_hit": cache_hit,
        "exists_in_branch": preview.exists_in_branch,
        "alpha_equivalent": preview.alpha_equivalent,
        "previous_root": preview.previous_root,
        "affected_dependents": preview.affected_dependents,
        "ready_for_update": true,
        "execution_admitted": false,
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("path", ucm_path.as_str().to_string()),
        ("dag_root", rec.dag_root),
        ("cache_hit", cache_hit.to_string()),
        ("alpha_equivalent", preview.alpha_equivalent.to_string()),
        ("affected_deps", preview.affected_dependents.len().to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Scratch", &rows)
}

fn check_or_populate_scratch_cache(
    cache_file: &Path,
    expected: &ScratchCacheRecord,
) -> Result<bool, UcmCliError> {
    match fs::symlink_metadata(cache_file) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let encoded = serde_json::to_vec_pretty(expected)
                .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
            write_file_atomic_nofollow(cache_file, &encoded)
                .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write scratch cache: {e}")))?;
            Ok(false)
        }
        Err(e) => Err(UcmCliError::fail(
            E_NUCM_IO,
            format!("stat scratch cache `{}`: {e}", cache_file.display()),
        )),
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!(
                        "scratch cache `{}` is a symlink or non-regular file",
                        cache_file.display()
                    ),
                ));
            }
            let raw = read_bounded_file(cache_file, MAX_SCRATCH_CACHE_BYTES, "scratch cache")?;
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
            if cached.schema != UCM_SCRATCH_CACHE_SCHEMA_V1
                || cached.dag_root != expected.dag_root
                || cached.dag_blob != expected.dag_blob
                || cached.signature_digest != expected.signature_digest
            {
                return Err(UcmCliError::fail(
                    E_NUCM_SCRATCH_CACHE_CORRUPT,
                    "scratch cache entry disagrees with computed NFD1 digest",
                ));
            }
            Ok(true)
        }
    }
}

#[derive(Serialize, Deserialize)]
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
    let mut closure_hex: Vec<String> = Vec::with_capacity(plan.closure_blobs.len());
    for digest in &plan.closure_blobs {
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
        term_path: plan.term_path.clone(),
        dag_blob: plan.dag_blob.to_hex(),
        dag_root: plan.dag_root.to_hex(),
        npkg_v3_blob: plan.npkg_v3_blob.to_hex(),
        closure_blobs,
        blobs_hex,
        execution_admitted: plan.execution_admitted(),
        admission_note: UCM_REMOTE_ADMISSION_NOTE.to_string(),
    };
    let encoded = serde_json::to_vec_pretty(&wire)
        .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, e.to_string()))?;
    write_file_atomic_nofollow(out_path, &encoded)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write remote bundle: {e}")))
}

fn run_ucm_remote_pack(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm remote-pack")?;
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
    if !is_npkg_v3_magic(&npkg_bytes) {
        return Err(UcmCliError::fail(
            E_UCM_INVALID_NPKG_V3,
            format!(
                "`{}` does not start with canonical .npkg v3 magic (NPKG\\x03\\x00\\x00\\x00)",
                npkg_path.display()
            ),
        ));
    }
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let mut store = LocalOfflineStore::open(store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    store
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .map_err(map_store_err)?;
    let (_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;
    let plan = build_remote_closure_plan(&store, &snap, &ucm_path, npkg_digest)
        .map_err(map_store_err)?;
    let (closure_blobs, blobs_hex) = collect_bundle_blobs_hex(&store, &plan)?;
    write_remote_bundle_file(&out_path, &plan, closure_blobs, blobs_hex)?;

    let json_val = json!({
        "schema": UCM_REMOTE_PACK_SCHEMA_V1,
        "ok": true,
        "term_path": plan.term_path,
        "dag_blob": plan.dag_blob.to_hex(),
        "dag_root": plan.dag_root.to_hex(),
        "npkg_v3_blob": plan.npkg_v3_blob.to_hex(),
        "closure_blob_count": plan.closure_blobs.len(),
        "out_path": out_path.display().to_string(),
        "execution_admitted": plan.execution_admitted(),
        "admission_note": UCM_REMOTE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", plan.term_path.clone()),
        ("dag_root", plan.dag_root.to_hex()),
        ("npkg_v3_blob", plan.npkg_v3_blob.to_hex()),
        ("closure_blobs", plan.closure_blobs.len().to_string()),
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
    if raw_closure_blobs.len() > MAX_UCM_CLOSURE_BLOBS
        || blobs_hex.len() > MAX_UCM_CLOSURE_BLOBS
    {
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
    for h in &raw_closure_blobs {
        closure_blobs.push(parse_bundle_digest(h, "closure_blobs")?);
    }
    let plan = RemoteClosurePlan::new(&term_path, dag_blob, dag_root, npkg_v3_blob, closure_blobs)
        .map_err(map_store_err)?;
    Ok((plan, blobs_hex))
}

fn parse_bundle_digest(hex: &str, label: &str) -> Result<Blake3Hex32, UcmCliError> {
    Blake3Hex32::parse_hex(hex).map_err(|e| {
        UcmCliError::fail(E_NUCM_REMOTE_BUNDLE_INVALID, format!("bad {label}: {e}"))
    })
}

fn import_bundle_blobs(
    store: &mut LocalOfflineStore,
    plan: &RemoteClosurePlan,
    blobs_hex: &BTreeMap<String, String>,
) -> Result<usize, UcmCliError> {
    let mut imported_blobs = 0usize;
    for digest in &plan.closure_blobs {
        let hex_key = digest.to_hex();
        let Some(hex_payload) = blobs_hex.get(&hex_key) else {
            continue;
        };
        let bytes = decode_hex_bytes(hex_payload).map_err(|e| {
            UcmCliError::fail(
                E_NUCM_REMOTE_TAMPER,
                format!("invalid hex payload for blob `{hex_key}`: {e}"),
            )
        })?;
        let actual = Blake3Hex32::of_bytes(&bytes);
        if &actual != digest {
            return Err(UcmCliError::fail(
                E_NUCM_REMOTE_TAMPER,
                format!(
                    "remote blob `{hex_key}` failed BLAKE3 check (actual={})",
                    actual.to_hex()
                ),
            ));
        }
        if digest == &plan.npkg_v3_blob && !is_npkg_v3_magic(&bytes) {
            return Err(UcmCliError::fail(
                E_UCM_INVALID_NPKG_V3,
                "remote npkg_v3_blob does not start with canonical .npkg v3 magic",
            ));
        }
        if store.get_blob(digest).map_err(map_store_err)?.is_none() {
            store
                .put_blob_verified(digest, &bytes)
                .map_err(map_store_err)?;
            imported_blobs = imported_blobs.saturating_add(1);
        }
    }
    Ok(imported_blobs)
}

fn run_ucm_remote_verify(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_ucm_flags(args, "noble ucm remote-verify")?;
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
    let mut store = LocalOfflineStore::open(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let imported_blobs = import_bundle_blobs(&mut store, &plan, &blobs_hex)?;
    let verified_blobs = verify_remote_closure_blobs(&store, &plan).map_err(map_store_err)?;
    let expected_dag_root =
        DagDigest::parse_hex(&plan.dag_root.to_hex()).map_err(map_flat_err)?;
    let _verified_arena =
        get_flat_dag(&store, &plan.dag_blob, expected_dag_root).map_err(map_store_err)?;

    let json_val = json!({
        "schema": UCM_REMOTE_VERIFY_SCHEMA_V1,
        "ok": true,
        "term_path": plan.term_path,
        "dag_blob": plan.dag_blob.to_hex(),
        "dag_root": plan.dag_root.to_hex(),
        "npkg_v3_blob": plan.npkg_v3_blob.to_hex(),
        "verified_blobs": verified_blobs,
        "imported_blobs": imported_blobs,
        "execution_admitted": plan.execution_admitted(),
        "admission_note": UCM_REMOTE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", plan.term_path.clone()),
        ("verified_blobs", verified_blobs.to_string()),
        ("imported_blobs", imported_blobs.to_string()),
        ("npkg_v3_blob", plan.npkg_v3_blob.to_hex()),
        ("admission_note", UCM_REMOTE_ADMISSION_NOTE.to_string()),
    ];
    emit_ucm_report(parsed.format, &json_val, "Noble UCM Remote Verify", &rows)
}

fn resolve_term_selector<'a>(
    snap: &'a NamespaceSnapshot,
    selector: &str,
) -> Result<(String, &'a TermBinding), UcmCliError> {
    if let Some(hash_prefix) = selector.strip_prefix('#') {
        let query = TermQuery {
            prefix: None,
            hash_prefix: Some(hash_prefix.to_string()),
            signature_digest: None,
            spec_id: None,
        };
        let matches = find_terms(snap, &query).map_err(map_store_err)?;
        match matches.as_slice() {
            [] => Err(UcmCliError::fail(
                E_UCM_TERM_NOT_FOUND,
                format!("no term matching hash prefix `#{hash_prefix}`"),
            )),
            [only] => {
                let binding = snap.terms.get(&only.path).ok_or_else(|| {
                    UcmCliError::fail(E_UCM_TERM_NOT_FOUND, "matched path missing from snapshot")
                })?;
                Ok((only.path.clone(), binding))
            }
            many => Err(UcmCliError::fail(
                E_NUCM_AMBIGUOUS_HASH,
                format!(
                    "hash prefix `#{hash_prefix}` matched {} terms; provide a longer prefix",
                    many.len()
                ),
            )),
        }
    } else {
        let path = UcmPath::parse(selector).map_err(map_store_err)?;
        let binding = snap.terms.get(path.as_str()).ok_or_else(|| {
            UcmCliError::fail(
                E_UCM_TERM_NOT_FOUND,
                format!("term `{}` not found in branch", path.as_str()),
            )
        })?;
        Ok((path.as_str().to_string(), binding))
    }
}

fn derive_view_fn_name(ucm_path: &str) -> String {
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

fn read_bounded_file(
    path: &Path,
    max_bytes: usize,
    label: &str,
) -> Result<Vec<u8>, UcmCliError> {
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

fn emit_ucm_report(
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

fn ucm_usage_err(msg: impl Into<String>) -> UcmCliError {
    UcmCliError {
        code: E_NUCM_USAGE,
        message: msg.into(),
        exit_code: 2,
    }
}

fn map_flat_err(err: FlatDagError) -> UcmCliError {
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

fn map_store_err(err: StoreError) -> UcmCliError {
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
