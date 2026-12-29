#![forbid(unsafe_code)]
//! Git pre-commit hook management (`install-hooks`) and scoped fixpoint Vein pre-commit gate
//! (`pre-commit-vein-fixpoint`).
//!
//! All pre-commit checks live in the typed Lattice DAG `workflows/pre-commit.ncl`. The git
//! `pre-commit` hook stays a single portable Lattice-only entrypoint (zero host-local paths,
//! zero tracked `.sh`/`.py` scripts per Gate 14) that invokes `lattice pre-commit --fix`, which
//! auto-discovers and executes `workflows/pre-commit.ncl` (including `vein pre-commit`,
//! `xtask pre-commit-vein-fixpoint`, fail-closed `cargo-octet guard`, staged-worktree Gate 17,
//! staged-worktree Gate 22, staged-blob `.nssa` FastVC, and staged-worktree Mneme vault hygiene).

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::hygiene::{
    AUDITED_OS_SYSCALL_SHELL_FILES, LINE_PACKING_AUDITED_NON_VERUS_DIRS,
    VERUS_VERIFIED_TCB_CRATE_SRC_DIRS,
};
use crate::util::{find_in_path, is_executable_file, repo_root};

pub const LATTICE_BEGIN_MARKER: &str = "# BEGIN LATTICE-PRE-COMMIT-HOOK";
pub const LATTICE_END_MARKER: &str = "# END LATTICE-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_FIXPOINT_BEGIN_MARKER: &str = "# BEGIN VEIN-FIXPOINT-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_FIXPOINT_END_MARKER: &str = "# END VEIN-FIXPOINT-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_BEGIN_MARKER: &str = "# BEGIN VEIN-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_END_MARKER: &str = "# END VEIN-PRE-COMMIT-HOOK";
pub const PRE_COMMIT_WORKFLOW_REL: &str = "workflows/pre-commit.ncl";

/// Crates whose external registry dependencies cannot build under `cargo --offline check`.
/// Audited read-only via dry-run + scorecard rather than running `--apply --verify-cmd`.
pub const OFFLINE_CHECK_ONLY_CRATES: &[&str] = &["tools/noble-chaoscontrol-dst"];

const DEFAULT_MAX_PASSES: usize = 8;
const VEIN_VERIFY_CMD: &str = "cargo --offline --locked check --manifest-path Cargo.toml";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixpointHookMode {
    /// Run `vein --extract --apply --fixpoint --verify-cmd ...` on clean staged crates and
    /// re-stage verified extracted paths.
    Apply,
    /// Dry-run `vein --extract --json` and fail closed if any auto-extractable actions remain.
    CheckOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixpointStatus {
    Converged,
    AllRemainingBlocked,
    MaxPassesReached,
}

impl FixpointStatus {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "converged" => Ok(Self::Converged),
            "all_remaining_blocked" => Ok(Self::AllRemainingBlocked),
            "max_passes_reached" => Ok(Self::MaxPassesReached),
            other => Err(format!(
                "unknown `fixpoint_status` value `{other}` in vein --fixpoint JSON"
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Converged => "converged",
            Self::AllRemainingBlocked => "all_remaining_blocked",
            Self::MaxPassesReached => "max_passes_reached",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FixpointHookOptions {
    mode: FixpointHookMode,
    max_passes: usize,
    restage: bool,
    include_verus_extract: bool,
    no_scorecard: bool,
    apply_only: bool,
    show_help: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixpointRunVerdict {
    pub status: FixpointStatus,
    pub passes_executed: usize,
    pub total_plans_applied: usize,
    pub total_plans_rolled_back: usize,
    pub initial_non_ws_bytes: usize,
    pub final_non_ws_bytes: usize,
    pub applied_edit_paths: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScorecardVerdict {
    pub line_packing_violations: usize,
    pub max_code_line_length_observed: usize,
    pub ratchet_passed: bool,
}

pub fn lattice_hook_block() -> String {
    concat!(
        "# BEGIN LATTICE-PRE-COMMIT-HOOK\n",
        "if command -v lattice >/dev/null 2>&1; then\n",
        "  lattice pre-commit --fix || exit $?\n",
        "else\n",
        "  echo \"pre-commit: lattice not found on PATH (required for workflows/pre-commit.ncl)\" >&2\n",
        "  exit 1\n",
        "fi\n",
        "# END LATTICE-PRE-COMMIT-HOOK",
    )
    .to_string()
}

/// Remove a legacy marker-delimited hook block (and collapse surrounding blank lines) when
/// migrating all pre-commit gates into `workflows/pre-commit.ncl`.
pub fn strip_hook_block(content: &str, begin_marker: &str, end_marker: &str) -> String {
    let Some(start) = content.find(begin_marker) else {
        return content.to_string();
    };
    let Some(end_marker_start) = content[start..].find(end_marker) else {
        return content.to_string();
    };
    let end = start
        .saturating_add(end_marker_start)
        .saturating_add(end_marker.len());
    let prefix = content[..start].trim_end_matches('\n');
    let suffix = content[end..].trim_start_matches('\n');
    match (prefix.is_empty(), suffix.is_empty()) {
        (true, true) => String::new(),
        (true, false) => format!("{suffix}\n"),
        (false, true) => format!("{prefix}\n"),
        (false, false) => format!("{prefix}\n\n{suffix}"),
    }
}

/// Render the canonical Lattice-only git `pre-commit` hook content, stripping any legacy
/// standalone Vein hook blocks that have been migrated into `workflows/pre-commit.ncl`.
pub fn render_lattice_only_hook(existing: Option<&str>) -> String {
    let cleaned = existing.map(|src| {
        let no_fp = strip_hook_block(
            src,
            LEGACY_VEIN_FIXPOINT_BEGIN_MARKER,
            LEGACY_VEIN_FIXPOINT_END_MARKER,
        );
        strip_hook_block(&no_fp, LEGACY_VEIN_BEGIN_MARKER, LEGACY_VEIN_END_MARKER)
    });
    merge_hook_block(
        cleaned.as_deref(),
        LATTICE_BEGIN_MARKER,
        LATTICE_END_MARKER,
        &lattice_hook_block(),
    )
}

fn find_hook_insertion_index(lines: &[&str]) -> Option<usize> {
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with('#') && trimmed.starts_with("exec ") {
            return Some(idx);
        }
    }
    for idx in (0..lines.len()).rev() {
        let trimmed = lines[idx].trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        return if trimmed == "exit 0" { Some(idx) } else { None };
    }
    None
}

/// Idempotently insert or replace a marker-delimited shell block inside an existing hook script,
/// placing new blocks before any early-terminating `exec` or trailing `exit 0`.
pub fn merge_hook_block(
    existing: Option<&str>,
    begin_marker: &str,
    end_marker: &str,
    block: &str,
) -> String {
    let Some(content) = existing else {
        return format!("#!/bin/sh\nset -eu\n\n{block}\n");
    };
    if content.trim().is_empty() {
        return format!("#!/bin/sh\nset -eu\n\n{block}\n");
    }

    if let Some(start) = content.find(begin_marker) {
        if let Some(end_marker_rel) = content[start..].find(end_marker) {
            let end = start
                .saturating_add(end_marker_rel)
                .saturating_add(end_marker.len());
            let mut out = String::with_capacity(content.len().saturating_add(block.len()));
            out.push_str(&content[..start]);
            out.push_str(block);
            out.push_str(&content[end..]);
            if !out.ends_with('\n') {
                out.push('\n');
            }
            return out;
        }
    }

    let lines: Vec<&str> = content.lines().collect();
    let mut out =
        String::with_capacity(content.len().saturating_add(block.len()).saturating_add(4));
    match find_hook_insertion_index(&lines) {
        Some(idx) => {
            for line in &lines[..idx] {
                out.push_str(line);
                out.push('\n');
            }
            if !out.ends_with("\n\n") {
                out.push('\n');
            }
            out.push_str(block);
            out.push_str("\n\n");
            for line in &lines[idx..] {
                out.push_str(line);
                out.push('\n');
            }
        }
        None => {
            out.push_str(content);
            if !out.ends_with('\n') {
                out.push('\n');
            }
            if !out.ends_with("\n\n") {
                out.push('\n');
            }
            out.push_str(block);
            out.push('\n');
        }
    }
    out
}

fn resolve_pre_commit_hook_path(root: &Path) -> Result<PathBuf, String> {
    let cfg = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["config", "--get", "core.hooksPath"])
        .output()
        .map_err(|e| format!("failed to query git core.hooksPath: {e}"))?;
    if cfg.status.success() {
        let configured = String::from_utf8_lossy(&cfg.stdout).trim().to_string();
        if !configured.is_empty() {
            let dir = PathBuf::from(&configured);
            let abs = if dir.is_absolute() {
                dir
            } else {
                root.join(dir)
            };
            return Ok(abs.join("pre-commit"));
        }
    }

    let git_path = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "--git-path", "hooks/pre-commit"])
        .output()
        .map_err(|e| format!("failed to query git hooks/pre-commit path: {e}"))?;
    if !git_path.status.success() {
        return Err(format!(
            "git rev-parse --git-path hooks/pre-commit failed: {}",
            String::from_utf8_lossy(&git_path.stderr).trim()
        ));
    }
    let rel = String::from_utf8_lossy(&git_path.stdout).trim().to_string();
    let path = PathBuf::from(rel);
    Ok(if path.is_absolute() {
        path
    } else {
        root.join(path)
    })
}

fn write_executable_hook(hook_path: &Path, desired: &str) -> Result<(), String> {
    if let Some(parent) = hook_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    fs::write(hook_path, desired)
        .map_err(|e| format!("failed to write {}: {e}", hook_path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let perms = fs::Permissions::from_mode(0o755);
        fs::set_permissions(hook_path, perms)
            .map_err(|e| format!("failed to chmod +x {}: {e}", hook_path.display()))?;
    }
    Ok(())
}

/// Install (or `--check`) the idempotent Lattice-only git pre-commit hook backed by
/// `workflows/pre-commit.ncl`.
pub fn run_install_hooks(args: &[String]) -> Result<(), String> {
    let mut check_only = false;
    for arg in args {
        match arg.as_str() {
            "--check" => check_only = true,
            "-h" | "--help" => {
                println!(
                    "Usage: cargo xtask install-hooks [--check]\n\
                     Idempotently installs (or checks) the Lattice pre-commit hook backed by \
                     workflows/pre-commit.ncl."
                );
                return Ok(());
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for `cargo xtask install-hooks`\n\
                     usage: cargo xtask install-hooks [--check]"
                ));
            }
        }
    }

    let root = repo_root()?;
    let workflow_path = root.join(PRE_COMMIT_WORKFLOW_REL);
    if !workflow_path.is_file() {
        return Err(format!(
            "missing Lattice pre-commit DAG at {}",
            workflow_path.display()
        ));
    }
    let hook_path = resolve_pre_commit_hook_path(&root)?;
    let existing = match fs::read_to_string(&hook_path) {
        Ok(s) => Some(s),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => {
            return Err(format!(
                "failed to read existing pre-commit hook {}: {e}",
                hook_path.display()
            ));
        }
    };

    let desired = render_lattice_only_hook(existing.as_deref());

    if check_only {
        if existing.as_deref() != Some(desired.as_str()) || !is_executable_file(&hook_path) {
            return Err(format!(
                "pre-commit hook at {} is missing, out of date, or not executable; \
                 run `cargo xtask install-hooks`",
                hook_path.display()
            ));
        }
        println!(
            "install-hooks: OK (Lattice pre-commit hook verified at {} -> {PRE_COMMIT_WORKFLOW_REL})",
            hook_path.display()
        );
        return Ok(());
    }

    write_executable_hook(&hook_path, &desired)?;
    println!(
        "install-hooks: installed Lattice pre-commit hook at {} -> {PRE_COMMIT_WORKFLOW_REL}",
        hook_path.display()
    );
    Ok(())
}

/// Resolve the default fixpoint mode from `NOBLE_VEIN_FIXPOINT_MODE` and `LATTICE_PRE_COMMIT_FIX`.
///
/// Precedence:
/// 1. Explicit `NOBLE_VEIN_FIXPOINT_MODE` (`apply` | `check`) if set and non-empty.
/// 2. `LATTICE_PRE_COMMIT_FIX` (`1` -> `Apply`, `0` -> `CheckOnly`) if set and non-empty.
/// 3. Standalone manual invocation (neither set) -> `Apply`.
pub fn resolve_fixpoint_mode_from_env(
    noble_mode: Option<&str>,
    lattice_fix: Option<&str>,
) -> Result<FixpointHookMode, String> {
    if let Some(val) = noble_mode {
        if !val.is_empty() {
            if val.eq_ignore_ascii_case("check") {
                return Ok(FixpointHookMode::CheckOnly);
            }
            if val.eq_ignore_ascii_case("apply") {
                return Ok(FixpointHookMode::Apply);
            }
            return Err(format!(
                "invalid NOBLE_VEIN_FIXPOINT_MODE=`{val}` (expected `apply` or `check`)"
            ));
        }
    }

    match lattice_fix {
        Some("1") => Ok(FixpointHookMode::Apply),
        Some("0") => Ok(FixpointHookMode::CheckOnly),
        None | Some("") => Ok(FixpointHookMode::Apply),
        Some(other) => Err(format!(
            "invalid LATTICE_PRE_COMMIT_FIX=`{other}` (expected `0` or `1`)"
        )),
    }
}

fn parse_fixpoint_args(args: &[String]) -> Result<FixpointHookOptions, String> {
    let noble_mode = env::var("NOBLE_VEIN_FIXPOINT_MODE").ok();
    let lattice_fix = env::var("LATTICE_PRE_COMMIT_FIX").ok();
    let default_mode =
        resolve_fixpoint_mode_from_env(noble_mode.as_deref(), lattice_fix.as_deref())?;

    let mut opts = FixpointHookOptions {
        mode: default_mode,
        max_passes: DEFAULT_MAX_PASSES,
        restage: true,
        include_verus_extract: false,
        no_scorecard: false,
        apply_only: false,
        show_help: false,
    };

    let mut idx = 0usize;
    while idx < args.len() {
        match args[idx].as_str() {
            "-h" | "--help" => opts.show_help = true,
            "--apply" => opts.mode = FixpointHookMode::Apply,
            "--check" => opts.mode = FixpointHookMode::CheckOnly,
            "--no-restage" => opts.restage = false,
            "--include-verus-extract" => opts.include_verus_extract = true,
            "--no-scorecard" => opts.no_scorecard = true,
            "--apply-only" => {
                opts.apply_only = true;
                opts.no_scorecard = true;
            }
            "--max-passes" => {
                idx = idx.saturating_add(1);
                let Some(raw) = args.get(idx) else {
                    return Err("--max-passes requires a positive integer argument".to_string());
                };
                let parsed: usize = raw.parse().map_err(|_| {
                    format!("invalid --max-passes value `{raw}` (expected positive integer)")
                })?;
                if parsed == 0 {
                    return Err("--max-passes must be >= 1".to_string());
                }
                opts.max_passes = parsed;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for `cargo xtask pre-commit-vein-fixpoint`\n\
                     usage: cargo xtask pre-commit-vein-fixpoint [--apply|--check] \
                     [--apply-only] [--no-scorecard] [--max-passes N] [--no-restage] \
                     [--include-verus-extract]"
                ));
            }
        }
        idx = idx.saturating_add(1);
    }

    Ok(opts)
}

fn manifest_has_package_section(manifest_path: &Path) -> bool {
    let Ok(text) = fs::read_to_string(manifest_path) else {
        return false;
    };
    text.lines().any(|line| {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("[package]") else {
            return false;
        };
        let rest_trim = rest.trim_start();
        rest_trim.is_empty() || rest_trim.starts_with('#')
    })
}

/// Resolve the enclosing Cargo package crate directory (relative to `root`) for a
/// repository-relative `.rs` path. Virtual `[workspace]` manifests without `[package]`
/// (such as `tools/Cargo.toml`) are skipped. Returns `None` if no enclosing package crate exists.
pub fn enclosing_crate_rel(root: &Path, rel_file: &str) -> Option<String> {
    let mut cur = PathBuf::from(rel_file);
    if !cur.pop() {
        return None;
    }
    loop {
        if cur.as_os_str().is_empty() {
            return None;
        }
        let manifest = root.join(&cur).join("Cargo.toml");
        if manifest.is_file() && manifest_has_package_section(&manifest) {
            let norm = cur
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            return Some(norm);
        }
        if !cur.pop() {
            return None;
        }
    }
}

/// Returns true if `crate_rel` is a Verus-verified TCB crate or non-Verus TCB facade crate
/// (derived directly from `xtask::hygiene::{VERUS_VERIFIED_TCB_CRATE_SRC_DIRS, LINE_PACKING_AUDITED_NON_VERUS_DIRS}`).
pub fn is_verus_protected_crate(crate_rel: &str) -> bool {
    let src_dir = format!("{crate_rel}/src");
    VERUS_VERIFIED_TCB_CRATE_SRC_DIRS.contains(&src_dir.as_str())
        || LINE_PACKING_AUDITED_NON_VERUS_DIRS.contains(&src_dir.as_str())
}

/// Returns true if `crate_rel` owns any file in `xtask::hygiene::AUDITED_OS_SYSCALL_SHELL_FILES`
/// (e.g., `crates/noble-os-port`, `tools/noble-verify-abi`, `crates/noble-pcc`, `crates/noble-witness-check`).
pub fn is_audited_os_shell_crate(crate_rel: &str) -> bool {
    let prefix = format!("{crate_rel}/");
    AUDITED_OS_SYSCALL_SHELL_FILES
        .iter()
        .any(|rel| rel.starts_with(&prefix))
}

/// Returns true if `crate_rel` cannot build under `cargo --offline check` due to external
/// registry dependencies and must therefore run dry-run + scorecard only.
pub fn is_offline_check_only_crate(crate_rel: &str) -> bool {
    OFFLINE_CHECK_ONLY_CRATES.contains(&crate_rel)
}

fn git_nul_paths(root: &Path, args: &[&str]) -> Result<Vec<String>, String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["-c", "core.quotepath=false"])
        .args(args)
        .output()
        .map_err(|e| format!("failed to run git {:?}: {e}", args))?;
    if !out.status.success() {
        return Err(format!(
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let mut paths = Vec::new();
    for raw in out.stdout.split(|b| *b == 0) {
        if raw.is_empty() {
            continue;
        }
        let s = std::str::from_utf8(raw)
            .map_err(|e| format!("non-UTF-8 path in git {:?} output: {e}", args))?;
        paths.push(s.to_owned());
    }
    Ok(paths)
}

fn staged_rust_files(root: &Path) -> Result<Vec<String>, String> {
    git_nul_paths(
        root,
        &[
            "-c",
            "diff.renames=false",
            "diff",
            "--cached",
            "--name-only",
            "--no-renames",
            "--diff-filter=ACMT",
            "-z",
            "--",
            "*.rs",
        ],
    )
}

fn is_vein_config_staged(root: &Path) -> Result<bool, String> {
    let paths = git_nul_paths(
        root,
        &[
            "-c",
            "diff.renames=false",
            "diff",
            "--cached",
            "--name-only",
            "--no-renames",
            "--diff-filter=ACMT",
            "-z",
            "--",
            ".vein.toml",
        ],
    )?;
    Ok(!paths.is_empty())
}

/// Return the sorted union of unstaged tracked modifications AND untracked non-ignored files
/// inside `scope_rel` (NUL-delimited, `core.quotepath=false`, zero `.trim()`).
pub fn unstaged_files_in_scope(root: &Path, scope_rel: &str) -> Result<Vec<String>, String> {
    let mut dirty = BTreeSet::new();
    for path in git_nul_paths(root, &["diff", "--name-only", "-z", "--", scope_rel])? {
        dirty.insert(path);
    }
    for path in git_nul_paths(
        root,
        &[
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            scope_rel,
        ],
    )? {
        dirty.insert(path);
    }
    Ok(dirty.into_iter().collect())
}

fn extract_applied_edit_paths(val: &Value) -> Result<BTreeSet<String>, String> {
    let mut applied_ids = BTreeSet::new();
    if let Some(outcomes) = val.get("outcomes").and_then(Value::as_array) {
        for outcome in outcomes {
            if outcome.get("status").and_then(Value::as_str) == Some("applied") {
                if outcome.get("verified").and_then(Value::as_bool) != Some(true) {
                    let id_desc = outcome
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or("<missing-id>");
                    return Err(format!(
                        "vein --fixpoint reported applied outcome `{id_desc}` without `verified: true`"
                    ));
                }
                let Some(id) = outcome.get("id").and_then(Value::as_str) else {
                    return Err(
                        "vein --fixpoint reported applied outcome with missing `id`".to_string()
                    );
                };
                applied_ids.insert(id.to_owned());
            }
        }
    }

    let mut action_paths: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(actions) = val
        .get("plan")
        .and_then(|p| p.get("actions"))
        .and_then(Value::as_array)
    {
        for action in actions {
            let Some(id) = action.get("id").and_then(Value::as_str) else {
                continue;
            };
            let mut paths = Vec::new();
            if let Some(edits) = action.get("edits").and_then(Value::as_array) {
                for edit in edits {
                    if let Some(p) = edit.get("path").and_then(Value::as_str) {
                        paths.push(p.trim_start_matches("./").to_owned());
                    }
                }
            }
            action_paths.insert(id.to_owned(), paths);
        }
    }

    let mut out = BTreeSet::new();
    for id in applied_ids {
        let Some(paths) = action_paths.get(&id) else {
            return Err(format!(
                "applied outcome `{id}` missing matching action entry in vein --fixpoint JSON"
            ));
        };
        for p in paths {
            out.insert(p.clone());
        }
    }
    Ok(out)
}

/// Parse the JSON payload emitted by `vein --extract --apply --fixpoint --json`.
pub fn parse_fixpoint_json(raw: &str) -> Result<FixpointRunVerdict, String> {
    let val: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid vein --fixpoint JSON: {e}"))?;
    let status_raw = val
        .get("fixpoint_status")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `fixpoint_status` in vein --fixpoint JSON".to_string())?;
    let status = FixpointStatus::parse(status_raw)?;
    let get_usize = |field: &str| -> Result<usize, String> {
        val.get(field)
            .and_then(Value::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| format!("missing or invalid `{field}` in vein --fixpoint JSON"))
    };
    let applied_edit_paths = extract_applied_edit_paths(&val)?;
    Ok(FixpointRunVerdict {
        status,
        passes_executed: get_usize("passes_executed")?,
        total_plans_applied: get_usize("total_plans_applied")?,
        total_plans_rolled_back: get_usize("total_plans_rolled_back")?,
        initial_non_ws_bytes: get_usize("initial_non_ws_bytes")?,
        final_non_ws_bytes: get_usize("final_non_ws_bytes")?,
        applied_edit_paths,
    })
}

/// Parse the planned auto-extractable action count from dry-run `vein --extract --json`.
pub fn parse_dry_run_action_count(raw: &str) -> Result<usize, String> {
    let val: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid vein --extract JSON: {e}"))?;
    let actions = val
        .get("plan")
        .and_then(|p| p.get("actions"))
        .and_then(Value::as_array)
        .ok_or_else(|| "missing `plan.actions` array in vein --extract JSON".to_string())?;
    Ok(actions.len())
}

/// Parse the structured JSON payload emitted by `vein --scorecard --json`.
pub fn parse_scorecard_json(raw: &str) -> Result<ScorecardVerdict, String> {
    let val: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid vein --scorecard JSON: {e}"))?;
    let get_usize = |field: &str| -> Result<usize, String> {
        val.get(field)
            .and_then(Value::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| format!("missing or invalid `{field}` in vein --scorecard JSON"))
    };
    let ratchet_passed = val
        .get("ratchet_passed")
        .and_then(Value::as_bool)
        .ok_or_else(|| {
            "missing or non-boolean `ratchet_passed` in vein --scorecard JSON".to_string()
        })?;
    Ok(ScorecardVerdict {
        line_packing_violations: get_usize("line_packing_violations")?,
        max_code_line_length_observed: get_usize("max_code_line_length_observed")?,
        ratchet_passed,
    })
}

fn is_safe_crate_subpath(crate_rel: &str, repo_rel: &str) -> bool {
    let prefix = format!("{crate_rel}/");
    let Some(sub) = repo_rel.strip_prefix(&prefix) else {
        return false;
    };
    if sub.is_empty() {
        return false;
    }
    let has_normal_only = Path::new(sub)
        .components()
        .all(|c| matches!(c, Component::Normal(_)));
    if !has_normal_only {
        return false;
    }
    sub.ends_with(".rs") || sub == "Cargo.toml"
}

/// Cross-check the post-fixpoint dirty/untracked paths inside `crate_rel` against the exact
/// applied edit paths reported by Vein. Fails closed if any unexpected or non-Rust/non-Cargo.toml
/// path became dirty inside `crate_rel`.
pub fn select_verified_fixpoint_stage_paths(
    crate_rel: &str,
    post_dirty: &[String],
    applied_edit_paths: &BTreeSet<String>,
) -> Result<Vec<String>, String> {
    let mut expected_repo_paths = BTreeSet::new();
    for rel_in_crate in applied_edit_paths {
        let trimmed = rel_in_crate.trim_start_matches("./");
        let repo_rel = if trimmed.starts_with(&format!("{crate_rel}/")) {
            trimmed.to_owned()
        } else {
            format!("{crate_rel}/{trimmed}")
        };
        if !is_safe_crate_subpath(crate_rel, &repo_rel) {
            return Err(format!(
                "pre-commit-vein-fixpoint: vein reported unsafe/non-Rust edit path `{repo_rel}` outside `{crate_rel}`"
            ));
        }
        expected_repo_paths.insert(repo_rel);
    }

    let mut verified = Vec::new();
    for path in post_dirty {
        if !is_safe_crate_subpath(crate_rel, path) {
            return Err(format!(
                "pre-commit-vein-fixpoint: refusing to stage non-Rust/unexpected path `{path}` inside `{crate_rel}`"
            ));
        }
        if !expected_repo_paths.contains(path) {
            return Err(format!(
                "pre-commit-vein-fixpoint: refusing to stage `{path}` (not in Vein applied edit set for `{crate_rel}`)"
            ));
        }
        verified.push(path.clone());
    }
    Ok(verified)
}

fn run_vein_dry_run_check(
    root: &Path,
    vein_bin: &Path,
    crate_rel: &str,
    reason: &str,
) -> Result<(), String> {
    let out = Command::new(vein_bin)
        .current_dir(root)
        .args([
            "--config",
            ".vein.toml",
            "--extract",
            "--parameterize",
            "--extract-methods",
            "--extract-blocks",
            "--inline-private",
            "--json",
            crate_rel,
        ])
        .output()
        .map_err(|e| format!("failed to run vein dry-run on `{crate_rel}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "vein dry-run failed on `{crate_rel}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let pending = parse_dry_run_action_count(&stdout)?;
    if pending > 0 {
        return Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` has {pending} auto-extractable Vein \
             action(s) ({reason}); stage/stash working-tree edits or run \
             `vein --config .vein.toml --extract --apply --fixpoint {crate_rel}`"
        ));
    }
    println!(
        "pre-commit-vein-fixpoint: `{crate_rel}` dry-run converged (0 pending actions; {reason})"
    );
    Ok(())
}

fn stage_exact_paths_after_fixpoint(
    root: &Path,
    crate_rel: &str,
    verified_paths: &[String],
) -> Result<(), String> {
    if verified_paths.is_empty() {
        return Ok(());
    }
    let mut cmd = Command::new("git");
    cmd.arg("-C").arg(root).args(["add", "--"]);
    for path in verified_paths {
        cmd.arg(path);
    }
    let add = cmd
        .output()
        .map_err(|e| format!("failed to re-stage verified paths for `{crate_rel}`: {e}"))?;
    if !add.status.success() {
        return Err(format!(
            "git add failed for `{crate_rel}` ({:?}): {}",
            verified_paths,
            String::from_utf8_lossy(&add.stderr).trim()
        ));
    }
    Ok(())
}

fn check_fixpoint_verdict(
    crate_rel: &str,
    verdict: &FixpointRunVerdict,
    opts: &FixpointHookOptions,
) -> Result<(), String> {
    if verdict.total_plans_rolled_back > 0 {
        return Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` rolled back {} plan(s) during fixpoint \
             verification (status={})",
            verdict.total_plans_rolled_back,
            verdict.status.as_str()
        ));
    }
    match verdict.status {
        FixpointStatus::Converged => Ok(()),
        FixpointStatus::AllRemainingBlocked => Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` did not converge (status=all_remaining_blocked)"
        )),
        FixpointStatus::MaxPassesReached => Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` reached --max-passes={} without converging",
            opts.max_passes
        )),
    }
}

fn run_vein_fixpoint_apply(
    root: &Path,
    vein_bin: &Path,
    crate_rel: &str,
    opts: &FixpointHookOptions,
) -> Result<(), String> {
    let max_passes = opts.max_passes.to_string();
    let out = Command::new(vein_bin)
        .current_dir(root)
        .args([
            "--config",
            ".vein.toml",
            "--extract",
            "--apply",
            "--fixpoint",
            "--max-passes",
            &max_passes,
            "--parameterize",
            "--extract-methods",
            "--extract-blocks",
            "--inline-private",
            "--verify-cmd",
            VEIN_VERIFY_CMD,
            "--json",
            crate_rel,
        ])
        .output()
        .map_err(|e| format!("failed to run vein --fixpoint on `{crate_rel}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "vein --fixpoint failed on `{crate_rel}` (exit {}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }

    let verdict = parse_fixpoint_json(&String::from_utf8_lossy(&out.stdout))?;
    check_fixpoint_verdict(crate_rel, &verdict, opts)?;
    if verdict.total_plans_applied > 0 && opts.restage {
        let post_dirty = unstaged_files_in_scope(root, crate_rel)?;
        let verified_paths = select_verified_fixpoint_stage_paths(
            crate_rel,
            &post_dirty,
            &verdict.applied_edit_paths,
        )?;
        stage_exact_paths_after_fixpoint(root, crate_rel, &verified_paths)?;
    }
    println!(
        "pre-commit-vein-fixpoint: `{crate_rel}` status={} passes={} applied={} \
         non_ws_bytes={}->{}",
        verdict.status.as_str(),
        verdict.passes_executed,
        verdict.total_plans_applied,
        verdict.initial_non_ws_bytes,
        verdict.final_non_ws_bytes
    );
    Ok(())
}

fn run_vein_scorecard(
    root: &Path,
    vein_bin: &Path,
    crates: &BTreeSet<String>,
) -> Result<(), String> {
    let mut cmd = Command::new(vein_bin);
    cmd.current_dir(root)
        .args(["--scorecard", "--json", "--config", ".vein.toml"]);
    for crate_rel in crates {
        cmd.arg(crate_rel);
    }
    let out = cmd
        .output()
        .map_err(|e| format!("failed to run vein --scorecard: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        return Err(format!(
            "vein --scorecard failed (exit {}):\n{}\n{}",
            out.status,
            stdout.trim(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let verdict = parse_scorecard_json(&stdout)?;
    if verdict.line_packing_violations > 0 || !verdict.ratchet_passed {
        return Err(format!(
            "vein --scorecard rejected commit: line_packing_violations={} \
             max_code_line_length_observed={} ratchet_passed={}",
            verdict.line_packing_violations,
            verdict.max_code_line_length_observed,
            verdict.ratchet_passed
        ));
    }
    println!(
        "pre-commit-vein-fixpoint: scorecard PASS ({} crate(s), line_packing_violations={}, \
         max_code_line_length_observed={})",
        crates.len(),
        verdict.line_packing_violations,
        verdict.max_code_line_length_observed
    );
    Ok(())
}

fn process_touched_crate(
    root: &Path,
    vein_bin: &Path,
    crate_rel: &str,
    opts: &FixpointHookOptions,
) -> Result<(), String> {
    if is_audited_os_shell_crate(crate_rel) {
        println!(
            "pre-commit-vein-fixpoint: `{crate_rel}` is an audited OS syscall shell crate; \
             auditing via scorecard only"
        );
        return Ok(());
    }
    if is_verus_protected_crate(crate_rel) && !opts.include_verus_extract {
        println!(
            "pre-commit-vein-fixpoint: `{crate_rel}` is Verus/TCB-protected; \
             auditing via scorecard only"
        );
        return Ok(());
    }
    if is_offline_check_only_crate(crate_rel) {
        if opts.apply_only {
            println!(
                "pre-commit-vein-fixpoint: `{crate_rel}` is offline-check-only; \
                 deferring dry-run + scorecard to staged-worktree gate"
            );
            return Ok(());
        }
        return run_vein_dry_run_check(root, vein_bin, crate_rel, "offline-check-only crate");
    }
    match opts.mode {
        FixpointHookMode::CheckOnly => {
            if opts.apply_only {
                return Ok(());
            }
            run_vein_dry_run_check(root, vein_bin, crate_rel, "check-only mode")
        }
        FixpointHookMode::Apply => {
            let unstaged = unstaged_files_in_scope(root, crate_rel)?;
            if !unstaged.is_empty() {
                if opts.apply_only {
                    println!(
                        "pre-commit-vein-fixpoint: `{crate_rel}` has unstaged/untracked working-tree \
                         files; deferring dry-run + scorecard to staged-worktree gate"
                    );
                    return Ok(());
                }
                run_vein_dry_run_check(
                    root,
                    vein_bin,
                    crate_rel,
                    "unstaged/untracked working-tree files present",
                )
            } else {
                run_vein_fixpoint_apply(root, vein_bin, crate_rel, opts)
            }
        }
    }
}

/// Run the staged-aware fixpoint Vein pre-commit gate across touched Rust crates.
pub fn run_pre_commit_vein_fixpoint(args: &[String]) -> Result<(), String> {
    let opts = parse_fixpoint_args(args)?;
    if opts.show_help {
        println!(
            "Usage: cargo xtask pre-commit-vein-fixpoint [--apply|--check] \
             [--apply-only] [--no-scorecard] [--max-passes N] [--no-restage] \
             [--include-verus-extract]\n\
             Runs scoped fixpoint Vein convergence + anti-line-packing scorecard on staged Rust crates."
        );
        return Ok(());
    }

    if opts.apply_only && opts.mode == FixpointHookMode::CheckOnly {
        println!(
            "pre-commit-vein-fixpoint: --apply-only skipped in check-only mode \
             (staged-worktree gate enforces --check + scorecard)"
        );
        return Ok(());
    }

    let root = repo_root()?;
    let vein_bin = find_in_path("vein")
        .ok_or_else(|| "pre-commit-vein-fixpoint: `vein` binary not found on PATH".to_string())?;

    let staged_rs = staged_rust_files(&root)?;
    let vein_config_staged = is_vein_config_staged(&root)?;
    if staged_rs.is_empty() {
        if vein_config_staged && !opts.apply_only && !opts.no_scorecard {
            let mut config_probe = BTreeSet::new();
            config_probe.insert("xtask".to_string());
            run_vein_scorecard(&root, &vein_bin, &config_probe)?;
            return Ok(());
        }
        println!("pre-commit-vein-fixpoint: 0 staged .rs files; skip fixpoint extraction");
        return Ok(());
    }

    let mut touched_crates = BTreeSet::new();
    for rel in &staged_rs {
        if let Some(crate_rel) = enclosing_crate_rel(&root, rel) {
            touched_crates.insert(crate_rel);
        }
    }
    if touched_crates.is_empty() {
        if vein_config_staged && !opts.apply_only && !opts.no_scorecard {
            let mut config_probe = BTreeSet::new();
            config_probe.insert("xtask".to_string());
            run_vein_scorecard(&root, &vein_bin, &config_probe)?;
            return Ok(());
        }
        println!(
            "pre-commit-vein-fixpoint: {} staged .rs file(s) outside Cargo crates; skip",
            staged_rs.len()
        );
        return Ok(());
    }

    for crate_rel in &touched_crates {
        process_touched_crate(&root, &vein_bin, crate_rel, &opts)?;
    }

    if !opts.no_scorecard {
        run_vein_scorecard(&root, &vein_bin, &touched_crates)?;
    }
    Ok(())
}
