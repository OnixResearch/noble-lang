#![forbid(unsafe_code)]
//! Fast local developer preflight gate (`cargo xtask dev-check`).
//!
//! Runs four sub-second / low-second shift-left checks in `<10 s`:
//!   1. Gate 17 (`check-admission-binding`): typed `.npkg` v3 admission ledger.
//!   2. Fast `noble guard-nssa` sweep over staged `.nssa` files (or canonical repo `.nssa` kernels
//!      when nothing is staged).
//!   3. `readme --check`: verifies all generated `README.md` regions match the tree.
//!   4. `self-dogfood-gate`: executes Noble's own `.nssa` hygiene/alpha-hash/gatekeeper kernels
//!      (`noble_hygiene_scan`, `noble_alpha_hash_prep`, `agent_eval_admit`) plus committed
//!      Spec-Breaker anti-Goodharting dossier preflight in `<1 s`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde_json::Value;

use crate::util::{find_in_path, repo_root};

/// Canonical `StoreWorld` `.nssa` kernel directories swept when no `.nssa` files are staged.
pub const CANONICAL_NSSA_SWEEP_DIRS: &[&str] = &[
    "fixtures/pilot",
    "kernels/crypto",
    "kernels/data",
    "kernels/dogfood",
    "kernels/gatekeeper",
    "kernels/graph",
    "kernels/parse",
    "kernels/search",
    "kernels/stdlib",
    "kernels/verify",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DevCheckOptions {
    all_kernels: bool,
    fastvc: bool,
    show_help: bool,
}

fn parse_args(args: &[String]) -> Result<DevCheckOptions, String> {
    let mut opts = DevCheckOptions {
        all_kernels: false,
        fastvc: false,
        show_help: false,
    };
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => opts.show_help = true,
            "--all" => opts.all_kernels = true,
            "--fastvc" => opts.fastvc = true,
            other => {
                return Err(format!(
                    "unknown argument `{other}` for `cargo xtask dev-check`\n\
                     usage: cargo xtask dev-check [--all] [--fastvc]"
                ));
            }
        }
    }
    Ok(opts)
}

fn is_executable_regular_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_target_dir(root: &Path) -> PathBuf {
    match env::var("CARGO_TARGET_DIR") {
        Ok(val) if !val.trim().is_empty() => PathBuf::from(val),
        _ => root.join("target"),
    }
}

fn locate_or_build_noble_bin(root: &Path) -> Result<PathBuf, String> {
    let target_dir = resolve_target_dir(root);
    let mut candidates = Vec::new();
    if let Ok(exe) = env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join("noble"));
            if let Some(parent) = dir.parent() {
                candidates.push(parent.join("noble"));
            }
        }
    }
    candidates.push(target_dir.join("debug/noble"));
    candidates.push(target_dir.join("release/noble"));
    candidates.push(root.join("target/debug/noble"));
    candidates.push(root.join("target/release/noble"));

    for cand in candidates {
        if is_executable_regular_file(&cand) {
            return Ok(cand);
        }
    }
    if let Some(in_path) = find_in_path("noble") {
        return Ok(in_path);
    }

    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let status = Command::new(&cargo)
        .args(["--offline", "build", "-p", "noble-tools", "--bin", "noble"])
        .current_dir(root)
        .status()
        .map_err(|e| format!("failed spawning cargo to build `noble`: {e}"))?;
    if !status.success() {
        return Err(format!(
            "building `noble` binary failed with status {status}"
        ));
    }
    let built = target_dir.join("debug/noble");
    if is_executable_regular_file(&built) {
        Ok(built)
    } else {
        Err(format!(
            "built `noble` binary not found at {}",
            built.display()
        ))
    }
}

fn list_staged_nssa_files(root: &Path) -> Vec<PathBuf> {
    let Ok(out) = Command::new("git")
        .args([
            "diff",
            "--cached",
            "--name-only",
            "--diff-filter=ACMR",
            "--",
            "*.nssa",
        ])
        .current_dir(root)
        .output()
    else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    let mut files: Vec<PathBuf> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && l.ends_with(".nssa"))
        .map(|rel| root.join(rel))
        .filter(|p| p.is_file())
        .collect();
    files.sort();
    files.dedup();
    files
}

/// Deterministically collect canonical repo `.nssa` kernels for fast local sweeps.
pub fn collect_canonical_nssa_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for rel_dir in CANONICAL_NSSA_SWEEP_DIRS {
        let dir = root.join(rel_dir);
        if !dir.is_dir() {
            continue;
        }
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("failed reading {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("failed reading dir entry: {e}"))?;
            let path = entry.path();
            if path.is_file()
                && path
                    .extension()
                    .and_then(|s| s.to_str())
                    .is_some_and(|ext| ext == "nssa")
            {
                files.push(path);
            }
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardSweepSummary {
    pub scope: &'static str,
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub failure_lines: Vec<String>,
}

/// Parse JSON output emitted by `noble guard-nssa --json` (single-file or batch mode).
pub fn parse_guard_nssa_json_summary(
    stdout: &str,
    scope: &'static str,
    expected_total: usize,
) -> Result<GuardSweepSummary, String> {
    let doc: Value = serde_json::from_str(stdout.trim())
        .map_err(|e| format!("failed parsing `noble guard-nssa --json` output: {e}"))?;

    let schema = doc["schema"].as_str().unwrap_or("");
    if schema == "noble.guard-nssa.v1" {
        let ok = doc["ok"].as_bool().unwrap_or(false);
        let file = doc["file"].as_str().unwrap_or("<unknown>");
        let mut failure_lines = Vec::new();
        if !ok {
            if let Some(diags) = doc["diagnostics"].as_array() {
                for d in diags {
                    let code = d["code"].as_str().unwrap_or("E_NSSA");
                    let line = d["line"].as_u64().unwrap_or(1);
                    let msg = d["message"].as_str().unwrap_or("guard-nssa failed");
                    failure_lines.push(format!("{file}:{line} [{code}] {msg}"));
                }
            } else {
                failure_lines.push(format!("{file}: guard-nssa failed"));
            }
        }
        return Ok(GuardSweepSummary {
            scope,
            total: 1,
            passed: usize::from(ok),
            failed: usize::from(!ok),
            failure_lines,
        });
    }

    if schema == "noble.guard-nssa-batch.v1" {
        let total = doc["total"]
            .as_u64()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(expected_total);
        let passed = doc["passed"]
            .as_u64()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(0);
        let failed = doc["failed"]
            .as_u64()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(total.saturating_sub(passed));
        let mut failure_lines = Vec::new();
        if let Some(reports) = doc["reports"].as_array() {
            for rep in reports {
                if rep["ok"].as_bool() != Some(true) {
                    let file = rep["file"].as_str().unwrap_or("<unknown>");
                    if let Some(diags) = rep["diagnostics"].as_array() {
                        if diags.is_empty() {
                            failure_lines.push(format!("{file}: guard-nssa failed"));
                        }
                        for d in diags {
                            let code = d["code"].as_str().unwrap_or("E_NSSA");
                            let line = d["line"].as_u64().unwrap_or(1);
                            let msg = d["message"].as_str().unwrap_or("guard-nssa failed");
                            failure_lines.push(format!("{file}:{line} [{code}] {msg}"));
                        }
                    } else {
                        failure_lines.push(format!("{file}: guard-nssa failed"));
                    }
                }
            }
        }
        return Ok(GuardSweepSummary {
            scope,
            total,
            passed,
            failed,
            failure_lines,
        });
    }

    Err(format!(
        "unexpected `noble guard-nssa` JSON schema `{schema}`"
    ))
}

fn run_guard_nssa_sweep(
    root: &Path,
    all_kernels: bool,
    fastvc: bool,
) -> Result<GuardSweepSummary, String> {
    let staged = if all_kernels {
        Vec::new()
    } else {
        list_staged_nssa_files(root)
    };
    let (scope, files) = if !staged.is_empty() {
        ("staged", staged)
    } else {
        ("canonical-repo", collect_canonical_nssa_files(root)?)
    };

    if files.is_empty() {
        return Err("no `.nssa` files discovered for guard-nssa sweep".to_string());
    }

    let noble_bin = locate_or_build_noble_bin(root)?;
    let mut cmd_args = vec!["guard-nssa".to_string(), "--json".to_string()];
    if fastvc {
        cmd_args.push("--fastvc".to_string());
    }
    for f in &files {
        let rel = f
            .strip_prefix(root)
            .unwrap_or(f.as_path())
            .to_string_lossy()
            .into_owned();
        cmd_args.push(rel);
    }

    let out = Command::new(&noble_bin)
        .args(&cmd_args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("failed spawning `{}`: {e}", noble_bin.display()))?;

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let summary = parse_guard_nssa_json_summary(&stdout, scope, files.len()).map_err(|e| {
        format!(
            "{e} (exit={:?}, stderr={})",
            out.status.code(),
            stderr.trim()
        )
    })?;

    if !out.status.success() || summary.failed > 0 {
        let detail = if summary.failure_lines.is_empty() {
            stderr.trim().to_string()
        } else {
            summary.failure_lines.join("\n  ")
        };
        return Err(format!(
            "guard-nssa sweep failed ({}/{} passed, {} failed):\n  {detail}",
            summary.passed, summary.total, summary.failed
        ));
    }

    Ok(summary)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfDogfoodGateSummary {
    pub ok: bool,
    pub hygiene_files: usize,
    pub alpha_kernels: usize,
    pub gatekeeper_denials: usize,
    pub dossiers_verified: usize,
    pub selftest_cases: usize,
    pub failure_lines: Vec<String>,
}

/// Parse JSON output emitted by `noble dogfood-gate --json` (`noble.dogfood-gate.v1`).
pub fn parse_dogfood_gate_json_summary(stdout: &str) -> Result<SelfDogfoodGateSummary, String> {
    let doc: Value = serde_json::from_str(stdout.trim())
        .map_err(|e| format!("failed parsing `noble dogfood-gate --json` output: {e}"))?;
    let schema = doc["schema"].as_str().unwrap_or("");
    if schema != "noble.dogfood-gate.v1" {
        return Err(format!(
            "unexpected `noble dogfood-gate` JSON schema `{schema}`"
        ));
    }

    let ok = doc["ok"].as_bool().unwrap_or(false);
    let hygiene_files = doc["hygiene_scan"]["scanned_files"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
    let alpha_kernels = doc["alpha_hash_prep"]["kernels_checked"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
    let gatekeeper_denials = doc["agent_eval_admit"]["adversarial_denials_passed"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
    let dossiers_verified = doc["spec_breaker_dossiers"]["committed_dossiers_verified"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);
    let selftest_cases = doc["spec_breaker_dossiers"]["adversarial_selftest_cases_passed"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(0);

    let mut failure_lines = Vec::new();
    for stage_key in [
        "hygiene_scan",
        "alpha_hash_prep",
        "agent_eval_admit",
        "spec_breaker_dossiers",
    ] {
        if let Some(arr) = doc[stage_key]["failures"].as_array() {
            for item in arr {
                if let Some(s) = item.as_str() {
                    failure_lines.push(format!("{stage_key}: {s}"));
                }
            }
        }
    }

    Ok(SelfDogfoodGateSummary {
        ok,
        hygiene_files,
        alpha_kernels,
        gatekeeper_denials,
        dossiers_verified,
        selftest_cases,
        failure_lines,
    })
}

fn run_self_dogfood_gate_stage(root: &Path) -> Result<SelfDogfoodGateSummary, String> {
    let noble_bin = locate_or_build_noble_bin(root)?;
    let out = Command::new(&noble_bin)
        .args(["dogfood-gate", "--repo-root"])
        .arg(root)
        .arg("--json")
        .current_dir(root)
        .output()
        .map_err(|e| format!("failed spawning `{}`: {e}", noble_bin.display()))?;

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let summary = parse_dogfood_gate_json_summary(&stdout).map_err(|e| {
        format!(
            "{e} (exit={:?}, stderr={})",
            out.status.code(),
            stderr.trim()
        )
    })?;

    if !out.status.success() || !summary.ok {
        let detail = if summary.failure_lines.is_empty() {
            stderr.trim().to_string()
        } else {
            summary.failure_lines.join("\n  ")
        };
        return Err(format!("self-dogfood-gate failed:\n  {detail}"));
    }

    Ok(summary)
}

pub fn run(args: &[String]) -> Result<(), String> {
    let opts = parse_args(args)?;
    if opts.show_help {
        println!(
            "\
Usage: cargo xtask dev-check [--all] [--fastvc]

Fast (<10s) local developer shift-left gate:
  [1/4] Gate 17 (`check-admission-binding`): typed .npkg v3 admission ledger
  [2/4] `noble guard-nssa` sweep over staged .nssa files (or canonical repo kernels)
  [3/4] `readme --check`: verify generated README.md regions match the tree
  [4/4] `self-dogfood-gate`: live .nssa hygiene/alpha-hash/gatekeeper + Spec-Breaker dossier preflight

Options:
  --all      Always sweep canonical repo .nssa kernels even if .nssa files are staged
  --fastvc   Enable deterministic FastVC bounds/overflow/CT-taint pre-check during sweep
"
        );
        return Ok(());
    }

    let total_t0 = Instant::now();
    let root = repo_root()?;
    let mut failures: Vec<String> = Vec::new();

    // [1/4] Gate 17: typed .npkg v3 admission ledger
    let t1 = Instant::now();
    let gate17_res = crate::admission_gate::run(&[]);
    let gate17_ms = t1.elapsed().as_secs_f64() * 1000.0;
    if let Err(ref e) = gate17_res {
        failures.push(format!("check-admission-binding: {e}"));
    }

    // [2/4] Fast `guard-nssa` sweep over staged/repo `.nssa` kernels
    let t2 = Instant::now();
    let sweep_res = run_guard_nssa_sweep(&root, opts.all_kernels, opts.fastvc);
    let guard_ms = t2.elapsed().as_secs_f64() * 1000.0;
    if let Err(ref e) = sweep_res {
        failures.push(format!("guard-nssa: {e}"));
    }

    // [3/4] `readme --check`
    let t3 = Instant::now();
    let readme_res = crate::readme::run(&["--check".to_string()]);
    let readme_ms = t3.elapsed().as_secs_f64() * 1000.0;
    if let Err(ref e) = readme_res {
        failures.push(format!("readme --check: {e}"));
    }

    // [4/4] Live self-hosted `.nssa` dogfood & Spec-Breaker anti-Goodharting preflight
    let t4 = Instant::now();
    let dogfood_res = run_self_dogfood_gate_stage(&root);
    let dogfood_ms = t4.elapsed().as_secs_f64() * 1000.0;
    if let Err(ref e) = dogfood_res {
        failures.push(format!("self-dogfood-gate: {e}"));
    }

    let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
    println!();
    println!("=== Noble Dev-Check Summary ===");
    println!(
        "  [{}] 1/4 check-admission-binding (Gate 17)         : {gate17_ms:.0} ms",
        if gate17_res.is_ok() { "PASS" } else { "FAIL" }
    );
    match &sweep_res {
        Ok(sweep) => println!(
            "  [PASS] 2/4 guard-nssa ({}, {}/{} ok, fastvc={}) : {guard_ms:.0} ms",
            sweep.scope, sweep.passed, sweep.total, opts.fastvc
        ),
        Err(_) => println!(
            "  [FAIL] 2/4 guard-nssa (fastvc={})                : {guard_ms:.0} ms",
            opts.fastvc
        ),
    }
    println!(
        "  [{}] 3/4 readme --check                            : {readme_ms:.0} ms",
        if readme_res.is_ok() { "PASS" } else { "FAIL" }
    );
    match &dogfood_res {
        Ok(df) => println!(
            "  [PASS] 4/4 self-dogfood-gate (hygiene={}, alpha={}, deny={}, dossiers={}, selftest={}) : {dogfood_ms:.0} ms",
            df.hygiene_files,
            df.alpha_kernels,
            df.gatekeeper_denials,
            df.dossiers_verified,
            df.selftest_cases
        ),
        Err(_) => println!(
            "  [FAIL] 4/4 self-dogfood-gate                       : {dogfood_ms:.0} ms"
        ),
    }

    if failures.is_empty() {
        println!("DEV_CHECK_PASSED (total={total_ms:.0} ms)");
        Ok(())
    } else {
        Err(format!(
            "dev-check failed ({} stage(s), total={total_ms:.0} ms):\n  - {}",
            failures.len(),
            failures.join("\n  - ")
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_args_handles_flags_and_rejects_unknown() {
        let def = parse_args(&[]).expect("default args");
        assert!(!def.all_kernels && !def.fastvc && !def.show_help);

        let flags = parse_args(&["--all".to_string(), "--fastvc".to_string()]).expect("flags");
        assert!(flags.all_kernels && flags.fastvc && !flags.show_help);

        let help = parse_args(&["--help".to_string()]).expect("help");
        assert!(help.show_help);

        let err = parse_args(&["--bogus".to_string()]).expect_err("unknown rejected");
        assert!(err.contains("--bogus"));
    }

    #[test]
    fn canonical_nssa_discovery_finds_pilot_and_crypto_kernels() {
        let root = repo_root().expect("repo root");
        let files = collect_canonical_nssa_files(&root).expect("collect nssa");
        assert!(
            files.len() >= 20,
            "expected >= 20 canonical .nssa kernels, found {}",
            files.len()
        );
        assert!(files.iter().any(|p| p.ends_with("fixtures/pilot/mem_fill.nssa")));
        assert!(files.iter().any(|p| p.ends_with("kernels/crypto/chacha20_block.nssa")));
    }

    #[test]
    fn guard_nssa_canonical_sweep_passes_all_kernels_with_fastvc() {
        let root = repo_root().expect("repo root");
        let summary = run_guard_nssa_sweep(&root, true, true).expect("canonical sweep passes");
        assert_eq!(summary.scope, "canonical-repo");
        assert!(summary.total >= 40, "expected >= 40 kernels, got {}", summary.total);
        assert_eq!(summary.passed, summary.total);
        assert_eq!(summary.failed, 0);
    }

    #[test]
    fn parse_guard_nssa_json_summary_handles_single_and_batch_and_failures() {
        let single_ok = r#"{"schema":"noble.guard-nssa.v1","ok":true,"file":"a.nssa","functions":[],"diagnostics":[]}"#;
        let s1 = parse_guard_nssa_json_summary(single_ok, "staged", 1).expect("single ok");
        assert_eq!(s1.total, 1);
        assert_eq!(s1.passed, 1);
        assert_eq!(s1.failed, 0);
        assert!(s1.failure_lines.is_empty());

        let batch_fail = r#"{
            "schema": "noble.guard-nssa-batch.v1",
            "ok": false,
            "total": 2,
            "passed": 1,
            "failed": 1,
            "reports": [
                {"schema":"noble.guard-nssa.v1","ok":true,"file":"ok.nssa","functions":[],"diagnostics":[]},
                {"schema":"noble.guard-nssa.v1","ok":false,"file":"bad.nssa","functions":[],"diagnostics":[{"code":"E_FASTVC_OOB_ACCESS","severity":"error","line":8,"message":"oob"}]}
            ]
        }"#;
        let s2 = parse_guard_nssa_json_summary(batch_fail, "canonical-repo", 2).expect("batch fail");
        assert_eq!(s2.total, 2);
        assert_eq!(s2.passed, 1);
        assert_eq!(s2.failed, 1);
        assert_eq!(s2.failure_lines.len(), 1);
        assert!(s2.failure_lines[0].contains("E_FASTVC_OOB_ACCESS"));
    }

    #[test]
    fn parse_dogfood_gate_json_summary_handles_pass_and_fail() {
        let pass_json = r#"{
            "schema": "noble.dogfood-gate.v1",
            "ok": true,
            "hygiene_scan": { "scanned_files": 6, "failures": [] },
            "alpha_hash_prep": { "kernels_checked": 4, "failures": [] },
            "agent_eval_admit": { "adversarial_denials_passed": 8, "failures": [] },
            "spec_breaker_dossiers": { "committed_dossiers_verified": 18, "adversarial_selftest_cases_passed": 9, "failures": [] }
        }"#;
        let ok = parse_dogfood_gate_json_summary(pass_json).expect("parse pass");
        assert!(ok.ok);
        assert_eq!(ok.hygiene_files, 6);
        assert_eq!(ok.alpha_kernels, 4);
        assert_eq!(ok.gatekeeper_denials, 8);
        assert_eq!(ok.dossiers_verified, 18);
        assert_eq!(ok.selftest_cases, 9);
        assert!(ok.failure_lines.is_empty());

        let fail_json = r#"{
            "schema": "noble.dogfood-gate.v1",
            "ok": false,
            "hygiene_scan": { "scanned_files": 1, "failures": ["injected sorry caught"] },
            "alpha_hash_prep": { "kernels_checked": 1, "failures": [] },
            "agent_eval_admit": { "adversarial_denials_passed": 8, "failures": [] },
            "spec_breaker_dossiers": { "committed_dossiers_verified": 0, "adversarial_selftest_cases_passed": 0, "failures": ["E_SPEC_MUTANT_SURVIVED"] }
        }"#;
        let bad = parse_dogfood_gate_json_summary(fail_json).expect("parse fail");
        assert!(!bad.ok);
        assert_eq!(bad.failure_lines.len(), 2);
        assert!(bad.failure_lines[1].contains("E_SPEC_MUTANT_SURVIVED"));
    }

    #[test]
    fn self_dogfood_gate_stage_passes_end_to_end() {
        let root = repo_root().expect("repo root");
        let summary = run_self_dogfood_gate_stage(&root).expect("self-dogfood-gate passes");
        assert!(summary.ok);
        assert!(summary.hygiene_files >= 4);
        assert!(summary.alpha_kernels >= 3);
        assert!(summary.gatekeeper_denials >= 8);
        assert!(summary.dossiers_verified >= 15);
        assert!(summary.selftest_cases >= 9);
    }
}
