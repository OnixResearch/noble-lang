#![forbid(unsafe_code)]
//! Unified Noble CI gates (`noble-ci-gates`).
//!
//! Subcommands:
//! - `baseline-manifest`: Freezes and checks deterministic compilation outcomes and independent
//!   loader-view ELF64 executable hashes across all Noble lowering routes.
//! - `route-coverage`: Direct Rust port of `scripts/pcc-route-coverage.mjs` +
//!   `scripts/pcc-route-binding.mjs` (`noble-pcc-route-coverage/v1`).
//! - `mjs-ratchet`: Enforces the downward stop-adding ceiling on tracked `.mjs` files.
//! - `tcb-footprint-report`: Machine-verified Option B TCB LOC footprint report (`v2`).
//! - `check-tcb-rule-ledger`: Machine-verified TCB rule ledger, bedrock LOC firewall & `tcb.lock` gate.
//! - `pcc-safety-diagnose`: Reflective safety-checker diagnostic evaluator.
//! - `check-full-parser-refinement`: Full-parser compiled-byte execution & release-claim honesty gate.
//! - `verify-release-claims`: End-to-end release profile, frozen dossier, and claim registry gate.
//! - `lean-core-uniqueness`: Single-definition-per-core-type uniqueness ratchet across Lean proofs.
//! - `verus-ast-audit`: `syn` + `proc_macro2` AST-based Verus hygiene, module-parity, and
//!   reviewed-property pin verifier (`noble-verus-ast-audit/v1`).
//! - `check-proof-attachment`: AST-based proof-attachment, anti-cheat, and unit-test-to-proof
//!   downward ratchet gate (`noble-proof-attachment-report/v1`).

pub mod baseline_manifest;
pub mod elf_hash;
pub mod full_parser_refinement;
pub mod lap_constructor_audit;
pub mod lean_dup_check;
pub mod live_dossier_gates;
pub mod mjs_ratchet;
pub mod pcc_safety_diagnose;
pub mod proof_attachment_gate;
pub mod route_binding;
pub mod route_coverage;
pub mod tcb_footprint;
pub mod tcb_rule_ledger;
pub mod unified_ledger;
pub mod verify_release_claims;
pub mod verus_ast_gate;

use std::fs;
use std::io::ErrorKind;
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static PRIVATE_TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Create a unique, private (`0o700` on Unix) temporary directory without using `create_dir_all`.
/// Fails closed on pre-existing path collisions by advancing an atomic counter.
pub fn create_private_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..1024 {
        let seq = PRIVATE_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("{prefix}-{pid}-{seq}"));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        match builder.create(&candidate) {
            Ok(()) => return Ok(candidate),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed creating private temp dir {}: {e}",
                    candidate.display()
                ));
            }
        }
    }
    Err(format!(
        "failed allocating unique private temp dir with prefix `{prefix}` after 1024 attempts"
    ))
}

/// Remove a file if present; returns `Err` on any non-`NotFound` I/O failure.
pub fn remove_file_if_exists(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("failed removing temp file {}: {e}", path.display())),
    }
}

/// Remove a temporary directory tree; returns `Err` on any non-`NotFound` I/O failure.
pub fn remove_dir_all_checked(path: &Path) -> Result<(), String> {
    match fs::remove_dir_all(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!(
            "failed removing temp directory {}: {e}",
            path.display()
        )),
    }
}

/// Locate repository root by walking up from `start` until `Cargo.toml` and `kernels/` exist.
pub fn find_repo_root(start: &Path) -> Result<PathBuf, String> {
    let mut cur = if start.is_file() {
        start.parent().unwrap_or(start).to_path_buf()
    } else {
        start.to_path_buf()
    };
    loop {
        if cur.join("Cargo.toml").is_file() && cur.join("kernels").is_dir() {
            return Ok(cur);
        }
        match cur.parent() {
            Some(parent) => cur = parent.to_path_buf(),
            None => {
                return Err(format!(
                    "could not locate Noble repository root from {}",
                    start.display()
                ))
            }
        }
    }
}

/// Resolve a sibling Noble binary (`noble-lower`, `noble-pcc`):
/// 1. Explicit CLI override if provided
/// 2. Sibling next to the current `noble-ci-gates` executable (supports custom Cargo `target-dir`)
/// 3. `<repo_root>/target/release/<name>`
pub fn resolve_noble_binary(
    explicit: Option<PathBuf>,
    repo_root: &Path,
    bin_name: &str,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("missing binary {}", p.display()));
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let sibling = dir.join(bin_name);
            if sibling.is_file() {
                return Ok(sibling);
            }
        }
    }
    let default_path = repo_root.join("target").join("release").join(bin_name);
    if default_path.is_file() {
        return Ok(default_path);
    }
    Err(format!(
        "missing binary `{bin_name}` (checked sibling of current exe and {})",
        default_path.display()
    ))
}

/// Return value following `--flag <VAL>` in CLI args.
pub fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).cloned();
        }
        i += 1;
    }
    None
}

/// Check whether `--flag` is present in CLI args.
pub fn cli_has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

/// Recursively list all `.nssa` files under `dir`, sorted in deterministic ASCII/UTF-8 order.
pub fn list_nssa_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    collect_nssa_files(dir, &mut out)?;
    out.sort();
    Ok(out)
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir)
        .map_err(|e| format!("failed reading directory {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let file_type = entry
            .file_type()
            .map_err(|e| format!("failed reading file type for {}: {e}", path.display()))?;
        if file_type.is_dir() {
            collect_nssa_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
    Ok(())
}

/// Convert `path` relative to `repo_root` using forward slashes.
pub fn rel_slash_path(repo_root: &Path, path: &Path) -> Result<String, String> {
    let rel = path.strip_prefix(repo_root).map_err(|_| {
        format!(
            "path {} is not under repo root {}",
            path.display(),
            repo_root.display()
        )
    })?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        let s = comp
            .as_os_str()
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 path component in {}", path.display()))?;
        parts.push(s);
    }
    Ok(parts.join("/"))
}

/// Truncate text to first line, max 200 UTF-8 characters (matching JS `firstLine`).
pub fn first_line_200(text: &str) -> String {
    let first = text.split('\n').next().unwrap_or("");
    first.chars().take(200).collect()
}
