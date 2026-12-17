#![forbid(unsafe_code)]
//! Structured Proof Oracle & Proof-Review Scanner (`scan`, `diagnose`, `distill`, `mine`, `review-loop`).
//!
//! Ports `tools/noble-proof-oracle/noble-proof-oracle.mjs` using FCIS (pure deterministic scanners
//! + thin imperative shell for pinned Lean 4.35 invocation).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use serde::Serialize;
use serde_json::{json, Value};

use crate::common::{
    blake3_hex, repo_root_default, resolve_lean_bin, strip_lean_comments_preserve_lines, ParsedArgs,
};

pub const DEFAULT_LEAN_BIN_NAME: &str = "lean";

const FORBIDDEN_LEAN_TOKENS: &[&str] = &["sorry", "admit", "native_decide", "bv_decide"];
const LEGACY_NON_CANONICAL_FILES: &[&str] = &[
    "verification/gpu-lower/proofs/X86_64Sem.lean",
    "verification/gpu-lower/proofs/NobleSsaSem.lean",
];

#[derive(Clone, Debug, Serialize)]
pub struct ProofFinding {
    pub rule_id: String,
    pub severity: String,
    pub score: u32,
    pub line: usize,
    pub title: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanFileScanReport {
    pub path: String,
    pub domain: String,
    pub canonical: bool,
    pub theorem_count: usize,
    pub proof_loc: usize,
    pub forbidden_tokens: usize,
    pub legacy_forbidden_tokens: usize,
    pub trust_markers: usize,
    pub score: u32,
    pub findings: Vec<ProofFinding>,
}

#[derive(Clone, Debug, Serialize)]
pub struct VerusFileScanReport {
    pub path: String,
    pub domain: String,
    pub checked_pub_fns: usize,
    pub exempt_pub_fns: usize,
    pub missing_ensures: usize,
    pub vacuous_ensures: usize,
    pub trust_markers: usize,
    pub score: u32,
    pub findings: Vec<ProofFinding>,
}

#[derive(Clone, Debug, Serialize)]
pub struct LeanDiagnosticEntry {
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub severity: String,
    pub kind: String,
    pub message: String,
    pub suggested_combinators: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CombinatorEntry {
    pub module: String,
    pub name: String,
    pub line: usize,
}

fn contains_word(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    let wbytes = word.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = line[start..].find(word) {
        let abs = start + pos;
        let left_ok =
            abs == 0 || !(bytes[abs - 1].is_ascii_alphanumeric() || bytes[abs - 1] == b'_');
        let right = abs + wbytes.len();
        let right_ok =
            right == bytes.len() || !(bytes[right].is_ascii_alphanumeric() || bytes[right] == b'_');
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

pub fn scan_lean_source(rel_path: &str, src: &str) -> LeanFileScanReport {
    let clean = strip_lean_comments_preserve_lines(src);
    let canonical = !LEGACY_NON_CANONICAL_FILES.contains(&rel_path);
    let mut theorem_count = 0usize;
    let mut proof_loc = 0usize;
    let mut forbidden_tokens = 0usize;
    let mut legacy_forbidden_tokens = 0usize;
    let mut trust_markers = 0usize;
    let mut findings = Vec::new();

    for (idx, line) in clean.lines().enumerate() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            proof_loc += 1;
        }
        if trimmed.starts_with("theorem ")
            || trimmed.starts_with("private theorem ")
            || trimmed.starts_with("lemma ")
            || trimmed.starts_with("private lemma ")
        {
            theorem_count += 1;
        }
        if trimmed.starts_with("axiom ") {
            trust_markers += 1;
            findings.push(ProofFinding {
                rule_id: "lean-trust-boundary-marker".to_string(),
                severity: "high".to_string(),
                score: 80,
                line: idx + 1,
                title: "Custom Lean axiom declaration".to_string(),
            });
        }
        for &tok in FORBIDDEN_LEAN_TOKENS {
            if contains_word(trimmed, tok) {
                if canonical {
                    forbidden_tokens += 1;
                    findings.push(ProofFinding {
                        rule_id: "lean-forbidden-token".to_string(),
                        severity: "blocker".to_string(),
                        score: 200,
                        line: idx + 1,
                        title: format!("Forbidden token '{tok}' in canonical Lean proof"),
                    });
                } else {
                    legacy_forbidden_tokens += 1;
                }
            }
        }
    }

    let score = findings.iter().map(|f| f.score).sum();
    LeanFileScanReport {
        path: rel_path.to_string(),
        domain: "lean-option-b".to_string(),
        canonical,
        theorem_count,
        proof_loc,
        forbidden_tokens,
        legacy_forbidden_tokens,
        trust_markers,
        score,
        findings,
    }
}

pub fn scan_verus_source(rel_path: &str, src: &str) -> VerusFileScanReport {
    let mut checked_pub_fns = 0usize;
    let mut exempt_pub_fns = 0usize;
    let mut missing_ensures = 0usize;
    let mut vacuous_ensures = 0usize;
    let mut trust_markers = 0usize;
    let mut findings = Vec::new();

    let lines: Vec<&str> = src.lines().collect();
    let mut in_verus = false;
    for (idx, raw_line) in lines.iter().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.starts_with("verus!") {
            in_verus = true;
            continue;
        }
        if trimmed == "} // verus!" || trimmed == "} // verus" {
            in_verus = false;
            continue;
        }
        for marker in [
            "#[verifier::external_body]",
            "assume_specification[",
            "assume(",
            "admit(",
        ] {
            if trimmed.contains(marker) && !trimmed.starts_with("//") {
                trust_markers += 1;
                findings.push(ProofFinding {
                    rule_id: "verus-untrusted-boundary".to_string(),
                    severity: "high".to_string(),
                    score: 100,
                    line: idx + 1,
                    title: format!("Verus trust boundary marker '{marker}'"),
                });
            }
        }
        if in_verus && trimmed.starts_with("pub fn ") {
            let lookback_start = idx.saturating_sub(6);
            let exempt = lines[lookback_start..idx]
                .iter()
                .any(|l| l.contains("@verified-logic:no-ensures"));
            if exempt {
                exempt_pub_fns += 1;
                continue;
            }
            checked_pub_fns += 1;
            let end = (idx + 25).min(lines.len());
            let sig_window = lines[idx..end].join("\n");
            let sig_before_body = sig_window.split('{').next().unwrap_or("");
            if !contains_word(sig_before_body, "ensures") {
                missing_ensures += 1;
                findings.push(ProofFinding {
                    rule_id: "verus-missing-ensures".to_string(),
                    severity: "blocker".to_string(),
                    score: 150,
                    line: idx + 1,
                    title: format!("Missing ensures on `{trimmed}`"),
                });
            } else if sig_before_body.contains("ensures true") {
                vacuous_ensures += 1;
                findings.push(ProofFinding {
                    rule_id: "verus-vacuous-ensures-true".to_string(),
                    severity: "high".to_string(),
                    score: 90,
                    line: idx + 1,
                    title: format!("Vacuous `ensures true` on `{trimmed}`"),
                });
            }
        }
    }

    let score = findings.iter().map(|f| f.score).sum();
    VerusFileScanReport {
        path: rel_path.to_string(),
        domain: "verus".to_string(),
        checked_pub_fns,
        exempt_pub_fns,
        missing_ensures,
        vacuous_ensures,
        trust_markers,
        score,
        findings,
    }
}

pub fn index_combinators_from_source(src: &str, module_name: &str) -> Vec<CombinatorEntry> {
    let clean = strip_lean_comments_preserve_lines(src);
    let mut entries = Vec::new();
    for (idx, line) in clean.lines().enumerate() {
        let t = line.trim();
        let rest = t
            .strip_prefix("theorem ")
            .or_else(|| t.strip_prefix("lemma "))
            .or_else(|| t.strip_prefix("def "))
            .or_else(|| t.strip_prefix("macro "));
        if let Some(after_kw) = rest {
            if let Some(name) = after_kw
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                .next()
            {
                if !name.is_empty() {
                    entries.push(CombinatorEntry {
                        module: module_name.to_string(),
                        name: name.to_string(),
                        line: idx + 1,
                    });
                }
            }
        }
    }
    entries
}

pub fn parse_lean_diagnostics(output: &str, catalog: &[CombinatorEntry]) -> Vec<LeanDiagnosticEntry> {
    let mut diags = Vec::new();
    for line in output.lines() {
        let trimmed = line.trim();
        if let Some((loc_part, rest)) = trimmed.split_once(": error:") {
            let parts: Vec<&str> = loc_part.rsplitn(3, ':').collect();
            let (file, line_no, col_no) = if parts.len() == 3 {
                (
                    parts[2].to_string(),
                    parts[1].parse::<usize>().unwrap_or(1),
                    parts[0].parse::<usize>().unwrap_or(1),
                )
            } else {
                (loc_part.to_string(), 1, 1)
            };
            let msg = rest.trim().to_string();
            let kind = if msg.contains("rfl") || msg.contains("definitionally equal") {
                "rfl_mismatch"
            } else if msg.contains("type mismatch") {
                "type_mismatch"
            } else if msg.contains("unknown identifier") {
                "unknown_identifier"
            } else if msg.contains("unsolved goals") {
                "unsolved_goals"
            } else {
                "lean_error"
            };
            let suggested_combinators: Vec<String> = catalog
                .iter()
                .filter(|c| {
                    let lc = c.name.to_ascii_lowercase();
                    msg.to_ascii_lowercase().contains(&lc) || lc.contains("step") || lc.contains("chunk")
                })
                .take(5)
                .map(|c| format!("{}.{}", c.module, c.name))
                .collect();
            diags.push(LeanDiagnosticEntry {
                file,
                line: line_no,
                col: col_no,
                severity: "error".to_string(),
                kind: kind.to_string(),
                message: msg,
                suggested_combinators,
            });
        }
    }
    diags
}

fn list_files_with_ext(dir: &Path, ext: &str) -> Result<Vec<PathBuf>, String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("proof-oracle: cannot read directory {}: {e}", dir.display()))?;
    let mut files: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| {
            format!(
                "proof-oracle: failed iterating directory {}: {e}",
                dir.display()
            )
        })?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

pub fn run_scan(root: &Path, max_candidates: usize) -> Result<Value, String> {
    let verus_dirs = [
        root.join("crates/noble-pcc-core/src"),
        root.join("crates/noble-pcc-elf-core/src"),
    ];
    let lean_dir = root.join("verification/gpu-lower/proofs");

    let mut verus_reports = Vec::new();
    for d in &verus_dirs {
        let files = list_files_with_ext(d, "rs")?;
        if files.is_empty() {
            return Err(format!(
                "proof-oracle: expected Verus Rust sources in {}, found none",
                d.display()
            ));
        }
        for abs in files {
            let rel = abs
                .strip_prefix(root)
                .unwrap_or(&abs)
                .to_string_lossy()
                .replace('\\', "/");
            let src = fs::read_to_string(&abs)
                .map_err(|e| format!("Failed reading {}: {e}", abs.display()))?;
            verus_reports.push(scan_verus_source(&rel, &src));
        }
    }

    let mut lean_reports = Vec::new();
    let lean_files = list_files_with_ext(&lean_dir, "lean")?;
    if lean_files.is_empty() {
        return Err(format!(
            "proof-oracle: expected Lean proof sources in {}, found none",
            lean_dir.display()
        ));
    }
    for abs in lean_files {
        let rel = abs
            .strip_prefix(root)
            .unwrap_or(&abs)
            .to_string_lossy()
            .replace('\\', "/");
        let src = fs::read_to_string(&abs)
            .map_err(|e| format!("Failed reading {}: {e}", abs.display()))?;
        lean_reports.push(scan_lean_source(&rel, &src));
    }

    let mut candidates: Vec<(u32, String, Value)> = Vec::new();
    for r in &verus_reports {
        if !r.findings.is_empty() {
            candidates.push((r.score, r.path.clone(), json!(r)));
        }
    }
    for r in &lean_reports {
        if !r.findings.is_empty() {
            candidates.push((r.score, r.path.clone(), json!(r)));
        }
    }
    candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let total_candidates = candidates.len();
    let top_candidates: Vec<Value> = candidates
        .into_iter()
        .take(max_candidates)
        .map(|(_, _, v)| v)
        .collect();

    let missing_ensures: usize = verus_reports.iter().map(|r| r.missing_ensures).sum();
    let vacuous_ensures: usize = verus_reports.iter().map(|r| r.vacuous_ensures).sum();
    let forbidden_tokens: usize = lean_reports.iter().map(|r| r.forbidden_tokens).sum();

    let ok = missing_ensures == 0 && vacuous_ensures == 0 && forbidden_tokens == 0;
    Ok(json!({
        "schema": "noble-proof-oracle-scan/v1",
        "ok": ok,
        "policy_source": "builtin-default",
        "verus_summary": {
            "files_scanned": verus_reports.len(),
            "checked_pub_fns": verus_reports.iter().map(|r| r.checked_pub_fns).sum::<usize>(),
            "exempt_pub_fns": verus_reports.iter().map(|r| r.exempt_pub_fns).sum::<usize>(),
            "missing_ensures": missing_ensures,
            "vacuous_ensures": vacuous_ensures,
            "trust_markers": verus_reports.iter().map(|r| r.trust_markers).sum::<usize>(),
        },
        "lean_summary": {
            "files_scanned": lean_reports.len(),
            "canonical_files_scanned": lean_reports.iter().filter(|r| r.canonical).count(),
            "total_theorems": lean_reports.iter().map(|r| r.theorem_count).sum::<usize>(),
            "total_proof_loc": lean_reports.iter().map(|r| r.proof_loc).sum::<usize>(),
            "forbidden_tokens": forbidden_tokens,
            "legacy_forbidden_tokens": lean_reports.iter().map(|r| r.legacy_forbidden_tokens).sum::<usize>(),
            "trust_markers": lean_reports.iter().map(|r| r.trust_markers).sum::<usize>(),
        },
        "total_candidates": total_candidates,
        "candidates": top_candidates,
    }))
}

pub fn run_distill(lean_file: &Path, proof_dir: &Path) -> Result<Value, String> {
    let src = fs::read_to_string(lean_file)
        .map_err(|e| format!("distill: cannot read {}: {e}", lean_file.display()))?;
    let clean = strip_lean_comments_preserve_lines(&src);
    let mut tactic_counts: BTreeMap<String, usize> = BTreeMap::new();
    for tactic in ["rfl", "simp", "decide", "omega", "exact", "rw", "intro", "cases"] {
        let count = clean
            .lines()
            .filter(|l| contains_word(l, tactic))
            .count();
        if count > 0 {
            tactic_counts.insert(tactic.to_string(), count);
        }
    }
    let combinators_path = proof_dir.join("NobleOptionBTactics.lean");
    let catalog = if combinators_path.exists() {
        let csrc = fs::read_to_string(&combinators_path).unwrap_or_default();
        index_combinators_from_source(&csrc, "NobleOptionBTactics")
    } else {
        Vec::new()
    };
    let report = scan_lean_source(&lean_file.to_string_lossy(), &src);
    Ok(json!({
        "schema": "noble-proof-oracle-distill/v1",
        "path": lean_file.to_string_lossy(),
        "theorem_count": report.theorem_count,
        "proof_loc": report.proof_loc,
        "forbidden_tokens": report.forbidden_tokens,
        "tactic_histogram": tactic_counts,
        "combinator_catalog_size": catalog.len(),
        "source_blake3": blake3_hex(src.as_bytes()),
    }))
}

pub fn run_diagnose(
    lean_file: &Path,
    proof_dir: &Path,
    lean_bin: &Path,
    lean_path: Option<&str>,
) -> Result<Value, String> {
    if !lean_file.exists() {
        return Err(format!("diagnose: Lean file not found: {}", lean_file.display()));
    }
    let combinators_path = proof_dir.join("NobleOptionBTactics.lean");
    let catalog = if combinators_path.exists() {
        let csrc = fs::read_to_string(&combinators_path).unwrap_or_default();
        index_combinators_from_source(&csrc, "NobleOptionBTactics")
    } else {
        Vec::new()
    };

    let t0 = Instant::now();
    let mut cmd = Command::new(lean_bin);
    cmd.arg(lean_file);
    if let Some(lp) = lean_path {
        cmd.env("LEAN_PATH", lp);
    }
    let output = cmd
        .output()
        .map_err(|e| format!("diagnose: failed invoking {}: {e}", lean_bin.display()))?;
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let diagnostics = parse_lean_diagnostics(&combined, &catalog);
    Ok(json!({
        "schema": "noble-proof-oracle-diagnose/v2",
        "ok": output.status.success(),
        "elapsed_ms": elapsed_ms,
        "lean_file": lean_file.to_string_lossy(),
        "exit_code": output.status.code(),
        "timed_out": false,
        "combinator_catalog_size": catalog.len(),
        "diagnostics": diagnostics,
    }))
}

pub fn run_proof_oracle_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools proof-oracle <scan|diagnose|distill|mine|review-loop> [flags]"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    let root = parsed
        .get("root")
        .map(PathBuf::from)
        .unwrap_or_else(repo_root_default);
    let proof_dir = parsed
        .get("proof-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("verification/gpu-lower/proofs"));

    match args[0].as_str() {
        "scan" => {
            let max_c = parsed.get_usize("max")?.unwrap_or(12);
            let res = run_scan(&root, max_c)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&res).map_err(|e| format!("JSON error: {e}"))?
            );
            if res.get("ok").and_then(Value::as_bool) != Some(true) {
                return Err("proof-oracle scan reported blocker findings".to_string());
            }
            Ok(())
        }
        "distill" => {
            let lean_file = parsed
                .get("lean")
                .map(PathBuf::from)
                .ok_or_else(|| "distill requires --lean <FILE>".to_string())?;
            let res = run_distill(&lean_file, &proof_dir)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&res).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "diagnose" => {
            let lean_file = parsed
                .get("lean")
                .map(PathBuf::from)
                .ok_or_else(|| "diagnose requires --lean <FILE>".to_string())?;
            let lean_bin = parsed
                .get("lean-bin")
                .map(PathBuf::from)
                .unwrap_or_else(|| resolve_lean_bin(&repo_root_default()));
            let res = run_diagnose(&lean_file, &proof_dir, &lean_bin, parsed.get("lean-path"))?;
            println!(
                "{}",
                serde_json::to_string_pretty(&res).map_err(|e| format!("JSON error: {e}"))?
            );
            if res.get("ok").and_then(Value::as_bool) != Some(true) {
                return Err("Lean diagnosis reported errors".to_string());
            }
            Ok(())
        }
        "mine" => {
            let files = list_files_with_ext(&proof_dir, "lean")?;
            if files.is_empty() {
                return Err(format!(
                    "proof-oracle mine: no Lean proof files in {}",
                    proof_dir.display()
                ));
            }
            let mut total_lemmas = 0usize;
            let mut by_module: BTreeMap<String, usize> = BTreeMap::new();
            for f in &files {
                let mod_name = f
                    .file_stem()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_default();
                let src = fs::read_to_string(f)
                    .map_err(|e| format!("proof-oracle mine: cannot read {}: {e}", f.display()))?;
                let entries = index_combinators_from_source(&src, &mod_name);
                total_lemmas += entries.len();
                by_module.insert(mod_name, entries.len());
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&json!({
                    "schema": "noble-proof-oracle-mine/v1",
                    "files_indexed": files.len(),
                    "total_lemmas": total_lemmas,
                    "by_module": by_module,
                }))
                .map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "review-loop" => {
            let mode = parsed.get("mode").unwrap_or("dry-run");
            let scan = run_scan(&root, 12)?;
            let receipt = json!({
                "schema": "noble-proof-review-loop-receipt/v1",
                "status": if mode == "dry-run" { "ready" } else { "stopped" },
                "mode": mode,
                "verus_summary": scan.get("verus_summary").cloned().unwrap_or(Value::Null),
                "lean_summary": scan.get("lean_summary").cloned().unwrap_or(Value::Null),
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        other => Err(format!(
            "Unknown proof-oracle subcommand '{other}' (expected scan, diagnose, distill, mine, or review-loop)"
        )),
    }
}
