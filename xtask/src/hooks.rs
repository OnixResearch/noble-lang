#![forbid(unsafe_code)]
//! Git pre-commit hook management (`install-hooks`) and scoped fixpoint Vein pre-commit gate
//! (`pre-commit-vein-fixpoint`).
//!
//! All pre-commit checks live in the typed Lattice DAG `workflows/pre-commit.ncl`. The git
//! `pre-commit` hook stays a single portable Lattice-only entrypoint (zero host-local paths,
//! zero tracked `.sh`/`.py` scripts per Gate 14) that invokes `lattice pre-commit`, which
//! auto-discovers and executes `workflows/pre-commit.ncl` (including `vein pre-commit`,
//! `xtask pre-commit-vein-fixpoint`, `cargo-octet guard`, Gate 17, Gate 22, `.nssa` FastVC,
//! and Mneme vault hygiene).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::util::{find_in_path, is_executable_file, repo_root};

pub const LATTICE_BEGIN_MARKER: &str = "# BEGIN LATTICE-PRE-COMMIT-HOOK";
pub const LATTICE_END_MARKER: &str = "# END LATTICE-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_FIXPOINT_BEGIN_MARKER: &str = "# BEGIN VEIN-FIXPOINT-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_FIXPOINT_END_MARKER: &str = "# END VEIN-FIXPOINT-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_BEGIN_MARKER: &str = "# BEGIN VEIN-PRE-COMMIT-HOOK";
pub const LEGACY_VEIN_END_MARKER: &str = "# END VEIN-PRE-COMMIT-HOOK";
pub const PRE_COMMIT_WORKFLOW_REL: &str = "workflows/pre-commit.ncl";

/// Verus-verified `#![no_std]` / TCB crates whose `verus! { ... }` blocks and pinned
/// `scripts/verus-reviewed-properties.json` obligations must not be rewritten behind Verus during
/// an automated commit hook. They are always audited read-only with `vein --scorecard` (and can
/// only opt into `--fixpoint --apply` via an explicit `--include-verus-extract` CLI flag).
pub const VERUS_PROTECTED_CRATES: &[&str] = &[
    "crates/noble-pcc-elf-core",
    "crates/noble-pcc-core",
    "crates/noble-ssa-ast",
    "crates/noble-verify-core",
    "crates/noble-pcc",
    "crates/noble-witness-check",
    "crates/noble-verified-cores",
];

const DEFAULT_MAX_PASSES: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixpointHookMode {
    /// Run `vein --extract --apply --fixpoint --verify-cmd ...` on clean staged crates and
    /// re-stage any verified extractions.
    Apply,
    /// Dry-run `vein --extract --json` and fail closed if any auto-extractable actions remain.
    CheckOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FixpointHookOptions {
    mode: FixpointHookMode,
    max_passes: usize,
    restage: bool,
    include_verus_extract: bool,
    show_help: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixpointRunVerdict {
    pub status: String,
    pub passes_executed: usize,
    pub total_plans_applied: usize,
    pub total_plans_rolled_back: usize,
    pub initial_non_ws_bytes: usize,
    pub final_non_ws_bytes: usize,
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
        "  lattice pre-commit || exit $?\n",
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
    let end = start + end_marker_start + end_marker.len();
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
        return if trimmed == "exit 0" {
            Some(idx)
        } else {
            None
        };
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

    if let (Some(start), Some(end_marker_start)) =
        (content.find(begin_marker), content.find(end_marker))
    {
        if end_marker_start >= start {
            let end = end_marker_start + end_marker.len();
            let mut out = String::with_capacity(content.len() + block.len());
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
    let mut out = String::with_capacity(content.len() + block.len() + 4);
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

fn parse_fixpoint_args(args: &[String]) -> Result<FixpointHookOptions, String> {
    let default_mode = match env::var("NOBLE_VEIN_FIXPOINT_MODE") {
        Ok(val) if val.eq_ignore_ascii_case("check") => FixpointHookMode::CheckOnly,
        Ok(val) if val.is_empty() || val.eq_ignore_ascii_case("apply") => FixpointHookMode::Apply,
        Ok(other) => {
            return Err(format!(
                "invalid NOBLE_VEIN_FIXPOINT_MODE=`{other}` (expected `apply` or `check`)"
            ));
        }
        Err(_) => FixpointHookMode::Apply,
    };

    let mut opts = FixpointHookOptions {
        mode: default_mode,
        max_passes: DEFAULT_MAX_PASSES,
        restage: true,
        include_verus_extract: false,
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
            "--max-passes" => {
                idx += 1;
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
                     [--max-passes N] [--no-restage] [--include-verus-extract]"
                ));
            }
        }
        idx += 1;
    }

    Ok(opts)
}

/// Resolve the enclosing Cargo crate directory (relative to `root`) for a repository-relative
/// `.rs` path. Returns `None` if no enclosing crate `Cargo.toml` exists inside `root`.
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
        if manifest.is_file() {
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

pub fn is_verus_protected_crate(crate_rel: &str) -> bool {
    VERUS_PROTECTED_CRATES.contains(&crate_rel)
}

fn git_lines(root: &Path, args: &[&str]) -> Result<Vec<String>, String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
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
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect())
}

fn staged_rust_files(root: &Path) -> Result<Vec<String>, String> {
    git_lines(
        root,
        &[
            "-c",
            "diff.renames=false",
            "diff",
            "--cached",
            "--name-only",
            "--no-renames",
            "--diff-filter=ACMR",
            "--",
            "*.rs",
        ],
    )
}

fn unstaged_files_in_scope(root: &Path, scope_rel: &str) -> Result<Vec<String>, String> {
    git_lines(root, &["diff", "--name-only", "--", scope_rel])
}

/// Parse the JSON payload emitted by `vein --extract --apply --fixpoint --json`.
pub fn parse_fixpoint_json(raw: &str) -> Result<FixpointRunVerdict, String> {
    let val: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid vein --fixpoint JSON: {e}"))?;
    let status = val
        .get("fixpoint_status")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `fixpoint_status` in vein --fixpoint JSON".to_string())?
        .to_string();
    let get_usize = |field: &str| -> Result<usize, String> {
        val.get(field)
            .and_then(Value::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| format!("missing or invalid `{field}` in vein --fixpoint JSON"))
    };
    Ok(FixpointRunVerdict {
        status,
        passes_executed: get_usize("passes_executed")?,
        total_plans_applied: get_usize("total_plans_applied")?,
        total_plans_rolled_back: get_usize("total_plans_rolled_back")?,
        initial_non_ws_bytes: get_usize("initial_non_ws_bytes")?,
        final_non_ws_bytes: get_usize("final_non_ws_bytes")?,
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

/// Parse the human summary emitted by `vein --scorecard`.
pub fn parse_scorecard_output(raw: &str) -> Result<ScorecardVerdict, String> {
    let mut line_packing_violations: Option<usize> = None;
    let mut max_code_line_length_observed: Option<usize> = None;
    let mut ratchet_passed: Option<bool> = None;

    for token in raw.split_whitespace() {
        if let Some(val) = token.strip_prefix("line_packing_violations=") {
            line_packing_violations = val.parse::<usize>().ok();
        } else if let Some(val) = token.strip_prefix("max_code_line_length_observed=") {
            max_code_line_length_observed = val.parse::<usize>().ok();
        } else if let Some(val) = token.strip_prefix("ratchet=") {
            ratchet_passed = Some(val == "PASS");
        }
    }

    Ok(ScorecardVerdict {
        line_packing_violations: line_packing_violations
            .ok_or_else(|| "missing `line_packing_violations=` in vein scorecard".to_string())?,
        max_code_line_length_observed: max_code_line_length_observed.ok_or_else(|| {
            "missing `max_code_line_length_observed=` in vein scorecard".to_string()
        })?,
        ratchet_passed: ratchet_passed
            .ok_or_else(|| "missing `ratchet=` in vein scorecard".to_string())?,
    })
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

fn stage_crate_after_fixpoint(root: &Path, crate_rel: &str) -> Result<(), String> {
    let add = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["add", "--", crate_rel])
        .output()
        .map_err(|e| format!("failed to re-stage `{crate_rel}` after fixpoint Vein: {e}"))?;
    if !add.status.success() {
        return Err(format!(
            "git add failed for `{crate_rel}`: {}",
            String::from_utf8_lossy(&add.stderr).trim()
        ));
    }
    Ok(())
}

fn run_vein_fixpoint_apply(
    root: &Path,
    vein_bin: &Path,
    crate_rel: &str,
    opts: &FixpointHookOptions,
) -> Result<(), String> {
    let verify_cmd = format!("cargo --offline check --manifest-path {crate_rel}/Cargo.toml");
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
            &verify_cmd,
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
    if verdict.total_plans_rolled_back > 0 {
        return Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` rolled back {} plan(s) during fixpoint \
             verification (status={})",
            verdict.total_plans_rolled_back, verdict.status
        ));
    }
    if verdict.status == "max_passes_reached" {
        return Err(format!(
            "pre-commit-vein-fixpoint: `{crate_rel}` reached --max-passes={} without converging",
            opts.max_passes
        ));
    }
    if verdict.total_plans_applied > 0 && opts.restage {
        stage_crate_after_fixpoint(root, crate_rel)?;
    }
    println!(
        "pre-commit-vein-fixpoint: `{crate_rel}` status={} passes={} applied={} \
         non_ws_bytes={}->{}",
        verdict.status,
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
        .args(["--scorecard", "--config", ".vein.toml"]);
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
    let verdict = parse_scorecard_output(&stdout)?;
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

/// Run the staged-aware fixpoint Vein pre-commit gate across touched Rust crates.
pub fn run_pre_commit_vein_fixpoint(args: &[String]) -> Result<(), String> {
    let opts = parse_fixpoint_args(args)?;
    if opts.show_help {
        println!(
            "Usage: cargo xtask pre-commit-vein-fixpoint [--apply|--check] \
             [--max-passes N] [--no-restage] [--include-verus-extract]\n\
             Runs scoped fixpoint Vein convergence + anti-line-packing scorecard on staged Rust crates."
        );
        return Ok(());
    }

    let root = repo_root()?;
    let vein_bin = find_in_path("vein").ok_or_else(|| {
        "pre-commit-vein-fixpoint: `vein` binary not found on PATH".to_string()
    })?;

    let staged_rs = staged_rust_files(&root)?;
    if staged_rs.is_empty() {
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
        println!(
            "pre-commit-vein-fixpoint: {} staged .rs file(s) outside Cargo crates; skip",
            staged_rs.len()
        );
        return Ok(());
    }

    for crate_rel in &touched_crates {
        if is_verus_protected_crate(crate_rel) && !opts.include_verus_extract {
            println!(
                "pre-commit-vein-fixpoint: `{crate_rel}` is Verus-protected; \
                 auditing via scorecard only"
            );
            continue;
        }
        match opts.mode {
            FixpointHookMode::CheckOnly => {
                run_vein_dry_run_check(&root, &vein_bin, crate_rel, "check-only mode")?;
            }
            FixpointHookMode::Apply => {
                let unstaged = unstaged_files_in_scope(&root, crate_rel)?;
                if !unstaged.is_empty() {
                    run_vein_dry_run_check(
                        &root,
                        &vein_bin,
                        crate_rel,
                        "unstaged working-tree edits present",
                    )?;
                } else {
                    run_vein_fixpoint_apply(&root, &vein_bin, crate_rel, &opts)?;
                }
            }
        }
    }

    run_vein_scorecard(&root, &vein_bin, &touched_crates)?;
    Ok(())
}
