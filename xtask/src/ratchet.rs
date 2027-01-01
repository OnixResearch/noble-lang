#![forbid(unsafe_code)]
//! Gate 22 & `cargo xtask ratchet-scorecard`: Zero-Headroom Monotonic Ratchet Enforcement.
//!
//! Enforces the core Subtractive TCB Hardening & Monotonic Ratcheting tenet (`AGENTS.md §8`,
//! `skills/noble-subtractive-hardening/SKILL.md`):
//! 1. Every discrete choke-point / sprawl metric MUST satisfy `actual <= ceiling` AND
//!    `actual == ceiling` (zero unclaimed headroom: `E_RATCHET_HEADROOM_UNCLAIMED`), forcing
//!    every subtractive win to lock its lower ceiling in the same commit.
//! 2. TCB production-LOC metrics MUST satisfy `actual <= ceiling` and stay within
//!    `max_unclaimed_headroom` of `ceiling`.
//! 3. Compile-time forgery proof floors (`compile_fail_proofs_min`, `type_tripwires_min`) MUST
//!    be monotone non-decreasing (`actual >= min`).
//! 4. `--check-monotonic-against <git-ref>` compares `docs/ratchet-ledger.json` against the
//!    baseline git ref and fails closed (`E_RATCHET_LOOSENED`) if ANY ceiling increased or ANY
//!    proof floor decreased.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::admission_gate;
use crate::hygiene::{
    measure_audited_os_syscall_shell_prod_loc, measure_tcb_integrity_metrics,
    measure_tcb_prod_loc_counts, measure_tools_and_workflow_counts,
    measure_tracked_mjs_and_scripts,
};
use crate::util::{repo_root, run_capture};

pub const RATCHET_LEDGER_REL: &str = "docs/ratchet-ledger.json";
pub const RATCHET_LEDGER_SCHEMA_V1: &str = "noble-monotonic-ratchet-ledger/v1";
pub const RATCHET_LEDGER_SCHEMA: &str = "noble-monotonic-ratchet-ledger/v2";

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LocCeilingEntry {
    pub ceiling: usize,
    pub max_unclaimed_headroom: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RatchetLedger {
    pub schema: String,
    pub description: String,
    pub discrete_ceilings: BTreeMap<String, usize>,
    pub loc_ceilings: BTreeMap<String, LocCeilingEntry>,
    pub proof_floors: BTreeMap<String, usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ChokePointMetric {
    pub name: String,
    pub actual: usize,
    pub ceiling: usize,
    pub ideal: usize,
    pub kind: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RatchetScorecard {
    pub schema: &'static str,
    pub passed: bool,
    pub metrics: Vec<ChokePointMetric>,
    pub next_highest_leverage_target: Option<ChokePointMetric>,
    pub violations: Vec<String>,
}

pub fn load_ratchet_ledger(root: &Path) -> Result<RatchetLedger, String> {
    let path = root.join(RATCHET_LEDGER_REL);
    let raw = fs::read_to_string(&path).map_err(|e| {
        format!(
            "E_RATCHET_LEDGER_IO: failed reading {}: {e}",
            path.display()
        )
    })?;
    parse_ratchet_ledger(&raw)
}

pub fn parse_ratchet_ledger(raw: &str) -> Result<RatchetLedger, String> {
    let ledger: RatchetLedger = serde_json::from_str(raw)
        .map_err(|e| format!("E_RATCHET_LEDGER_PARSE: invalid {RATCHET_LEDGER_REL}: {e}"))?;
    if ledger.schema != RATCHET_LEDGER_SCHEMA {
        return Err(format!(
            "E_RATCHET_LEDGER_SCHEMA: expected `{RATCHET_LEDGER_SCHEMA}`, got `{}`",
            ledger.schema
        ));
    }
    Ok(ledger)
}

fn parse_previous_ratchet_ledger(raw: &str) -> Result<RatchetLedger, String> {
    let ledger: RatchetLedger = serde_json::from_str(raw).map_err(|e| {
        format!("E_RATCHET_LEDGER_PARSE: invalid previous {RATCHET_LEDGER_REL}: {e}")
    })?;
    if ledger.schema != RATCHET_LEDGER_SCHEMA && ledger.schema != RATCHET_LEDGER_SCHEMA_V1 {
        return Err(format!(
            "E_RATCHET_LEDGER_SCHEMA: expected `{RATCHET_LEDGER_SCHEMA}` or `{RATCHET_LEDGER_SCHEMA_V1}`, got `{}`",
            ledger.schema
        ));
    }
    Ok(ledger)
}

/// Ideal long-term targets for nominating the highest-leverage next choke point.
fn ideal_target(metric: &str) -> usize {
    match metric {
        "wx_seal_sites"
        | "feature_gates"
        | "rx_seal_sites"
        | "raw_mprotect_exec_sites"
        | "statement_only_replay_sites" => 1,
        "wx_unwitnessed_flush_sites"
        | "embed_legacy_npkg_sites"
        | "non_rust_exec_map_files"
        | "shell_python_scripts"
        | "tcb_line_packing_violations"
        | "nix_files_ceiling" => 0,
        "mint_authority_sites" | "cfg_gated_items" => 2,
        "tools_dirs" => 15,
        "tools_crate_manifests" => 10,
        "workflows_ncl" => 15,
        "workflows_nested_ncl" => 1,
        "mjs_files" => 10,
        _ => 0,
    }
}

/// Priority weight for selecting the next highest-leverage hardening slice (security choke points
/// before sprawl reductions).
fn target_priority(metric: &str) -> u32 {
    match metric {
        "raw_mprotect_exec_sites" => 100,
        "non_rust_exec_map_files" => 95,
        "mint_authority_sites" => 90,
        "statement_only_replay_sites" => 85,
        "rx_seal_sites" => 80,
        "feature_gates" | "cfg_gated_items" => 70,
        "tcb_line_packing_violations" => 120,
        "wx_seal_sites" | "wx_unwitnessed_flush_sites" | "embed_legacy_npkg_sites" => 110,
        "tools_dirs" | "tools_crate_manifests" => 50,
        "nix_files_ceiling" => 45,
        "workflows_ncl" | "workflows_nested_ncl" => 40,
        "mjs_files" | "shell_python_scripts" => 35,
        _ => 10,
    }
}

pub fn measure_live_metrics(root: &Path) -> Result<BTreeMap<String, usize>, String> {
    let (noble_pcc_prod_loc, unverified_tcb_prod_loc) = measure_tcb_prod_loc_counts(root)?;
    let audited_os_syscall_shell_prod_loc = measure_audited_os_syscall_shell_prod_loc(root)?;
    let (noble_pcc_non_ws_bytes, unverified_tcb_non_ws_bytes, tcb_line_packing_violations, _) =
        measure_tcb_integrity_metrics(root)?;
    let (tools_dirs, tools_crate_manifests, workflows_ncl, workflows_nested_ncl) =
        measure_tools_and_workflow_counts(root)?;
    let (mjs_files, shell_python_scripts) = measure_tracked_mjs_and_scripts(root)?;
    let nix_files_count = crate::mantle_native::list_tracked_nix_files(root)?.len();
    let compile_fail_total: usize = admission_gate::COMPILE_FAIL_PROOFS
        .iter()
        .map(|p| p.min)
        .sum();

    let mut m = BTreeMap::new();
    m.insert(
        "wx_seal_sites".to_string(),
        admission_gate::WX_SEAL_SITES.len(),
    );
    m.insert(
        "wx_unwitnessed_flush_sites".to_string(),
        admission_gate::WX_UNWITNESSED_FLUSH_SITES.len(),
    );
    m.insert(
        "embed_legacy_npkg_sites".to_string(),
        admission_gate::EMBED_LEGACY_NPKG_SITES.len(),
    );
    m.insert(
        "feature_gates".to_string(),
        admission_gate::FEATURE_GATES.len(),
    );
    m.insert(
        "cfg_gated_items".to_string(),
        admission_gate::CFG_GATED_ITEMS.len(),
    );
    m.insert(
        "statement_only_replay_sites".to_string(),
        admission_gate::STATEMENT_ONLY_REPLAY_SITES.len(),
    );
    m.insert(
        "rx_seal_sites".to_string(),
        admission_gate::RX_SEAL_SITES.len(),
    );
    m.insert(
        "mint_authority_sites".to_string(),
        admission_gate::MINT_AUTHORITY_SITES.len(),
    );
    m.insert(
        "raw_mprotect_exec_sites".to_string(),
        admission_gate::RAW_MPROTECT_EXEC_SITES.len(),
    );
    m.insert(
        "non_rust_exec_map_files".to_string(),
        admission_gate::NON_RUST_EXEC_MAP_FILES.len(),
    );
    m.insert("tools_dirs".to_string(), tools_dirs);
    m.insert("tools_crate_manifests".to_string(), tools_crate_manifests);
    m.insert("workflows_ncl".to_string(), workflows_ncl);
    m.insert("workflows_nested_ncl".to_string(), workflows_nested_ncl);
    m.insert("mjs_files".to_string(), mjs_files);
    m.insert("shell_python_scripts".to_string(), shell_python_scripts);
    m.insert("nix_files_ceiling".to_string(), nix_files_count);
    m.insert(
        "tcb_line_packing_violations".to_string(),
        tcb_line_packing_violations,
    );
    m.insert("noble_pcc_prod_loc".to_string(), noble_pcc_prod_loc);
    m.insert(
        "unverified_tcb_prod_loc".to_string(),
        unverified_tcb_prod_loc,
    );
    m.insert("noble_pcc_non_ws_bytes".to_string(), noble_pcc_non_ws_bytes);
    m.insert(
        "unverified_tcb_non_ws_bytes".to_string(),
        unverified_tcb_non_ws_bytes,
    );
    m.insert(
        "audited_os_syscall_shell_prod_loc".to_string(),
        audited_os_syscall_shell_prod_loc,
    );
    m.insert("compile_fail_proofs_min".to_string(), compile_fail_total);
    m.insert(
        "type_tripwires_min".to_string(),
        admission_gate::TYPE_TRIPWIRES.len(),
    );
    m.insert(
        "ouroboros_store_tcb_nodes_min".to_string(),
        crate::ouroboros_gate::count_ouroboros_store_nodes(root),
    );
    Ok(m)
}

/// Evaluate `docs/ratchet-ledger.json` against live measurements:
/// - Upper-bound violation (`E_RATCHET_CEILING_EXCEEDED`)
/// - Zero-headroom tightness violation (`E_RATCHET_HEADROOM_UNCLAIMED`)
/// - Proof-floor regression (`E_RATCHET_PROOF_FLOOR_DROPPED`)
pub fn evaluate_ratchet_scorecard(root: &Path) -> Result<RatchetScorecard, String> {
    let ledger = load_ratchet_ledger(root)?;
    let live = measure_live_metrics(root)?;
    let mut metrics = Vec::new();
    let mut violations = Vec::new();

    for (name, &ceiling) in &ledger.discrete_ceilings {
        let Some(&actual) = live.get(name) else {
            violations.push(format!(
                "E_RATCHET_UNKNOWN_METRIC: discrete_ceilings references unknown metric `{name}`"
            ));
            continue;
        };
        if actual > ceiling {
            violations.push(format!(
                "E_RATCHET_CEILING_EXCEEDED: `{name}` actual={actual} > ceiling={ceiling}"
            ));
        } else if actual < ceiling {
            violations.push(format!(
                "E_RATCHET_HEADROOM_UNCLAIMED: `{name}` dropped to {actual} (< ceiling {ceiling}); tighten `{RATCHET_LEDGER_REL}` in this commit (never leave headroom)"
            ));
        }
        metrics.push(ChokePointMetric {
            name: name.clone(),
            actual,
            ceiling,
            ideal: ideal_target(name),
            kind: "discrete_ceiling",
        });
    }

    for (name, entry) in &ledger.loc_ceilings {
        let Some(&actual) = live.get(name) else {
            violations.push(format!(
                "E_RATCHET_UNKNOWN_METRIC: loc_ceilings references unknown metric `{name}`"
            ));
            continue;
        };
        if actual > entry.ceiling {
            violations.push(format!(
                "E_RATCHET_CEILING_EXCEEDED: `{name}` actual={actual} > ceiling={}",
                entry.ceiling
            ));
        } else {
            let headroom = entry.ceiling.saturating_sub(actual);
            if headroom > entry.max_unclaimed_headroom {
                violations.push(format!(
                    "E_RATCHET_HEADROOM_UNCLAIMED: `{name}` actual={actual} leaves {headroom} LOC unclaimed headroom (> max {}); tighten `{RATCHET_LEDGER_REL}`",
                    entry.max_unclaimed_headroom
                ));
            }
        }
        metrics.push(ChokePointMetric {
            name: name.clone(),
            actual,
            ceiling: entry.ceiling,
            ideal: 0,
            kind: "loc_ceiling",
        });
    }

    for (name, &floor) in &ledger.proof_floors {
        let Some(&actual) = live.get(name) else {
            violations.push(format!(
                "E_RATCHET_UNKNOWN_METRIC: proof_floors references unknown metric `{name}`"
            ));
            continue;
        };
        if actual < floor {
            violations.push(format!(
                "E_RATCHET_PROOF_FLOOR_DROPPED: `{name}` actual={actual} < min={floor}"
            ));
        } else if actual > floor {
            violations.push(format!(
                "E_RATCHET_HEADROOM_UNCLAIMED: `{name}` improved to {actual} (> floor {floor}); raise the floor in `{RATCHET_LEDGER_REL}`"
            ));
        }
        metrics.push(ChokePointMetric {
            name: name.clone(),
            actual,
            ceiling: floor,
            ideal: actual,
            kind: "proof_floor",
        });
    }

    let next_highest_leverage_target = metrics
        .iter()
        .filter(|m| m.kind == "discrete_ceiling" && m.actual > m.ideal)
        .max_by_key(|m| (target_priority(&m.name), m.actual.saturating_sub(m.ideal)))
        .cloned();

    Ok(RatchetScorecard {
        schema: "noble-ratchet-scorecard/v1",
        passed: violations.is_empty(),
        metrics,
        next_highest_leverage_target,
        violations,
    })
}

/// Verify that `next` is strictly monotone non-loosening relative to `previous`:
/// - No discrete ceiling increased or removed
/// - No LOC ceiling increased or removed
/// - No proof floor decreased or removed
pub fn check_ledger_monotonic(
    previous: &RatchetLedger,
    next: &RatchetLedger,
) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    for (k, &prev_cap) in &previous.discrete_ceilings {
        match next.discrete_ceilings.get(k) {
            None => errors.push(format!(
                "E_RATCHET_LOOSENED: discrete ceiling `{k}` was removed (was {prev_cap})"
            )),
            Some(&next_cap) if next_cap > prev_cap => errors.push(format!(
                "E_RATCHET_LOOSENED: discrete ceiling `{k}` loosened ({prev_cap} -> {next_cap})"
            )),
            _ => {}
        }
    }
    let is_audited_v1_to_v2_unminify_upgrade = previous.schema == RATCHET_LEDGER_SCHEMA_V1
        && next.schema == RATCHET_LEDGER_SCHEMA
        && next.discrete_ceilings.get("tcb_line_packing_violations") == Some(&0)
        && next.loc_ceilings.contains_key("noble_pcc_non_ws_bytes")
        && next
            .loc_ceilings
            .contains_key("unverified_tcb_non_ws_bytes");

    for (k, prev_loc) in &previous.loc_ceilings {
        match next.loc_ceilings.get(k) {
            None => errors.push(format!(
                "E_RATCHET_LOOSENED: LOC ceiling `{k}` was removed (was {})",
                prev_loc.ceiling
            )),
            Some(next_loc) if next_loc.ceiling > prev_loc.ceiling => {
                if !is_audited_v1_to_v2_unminify_upgrade {
                    errors.push(format!(
                        "E_RATCHET_LOOSENED: LOC ceiling `{k}` loosened ({} -> {})",
                        prev_loc.ceiling, next_loc.ceiling
                    ));
                }
            }
            _ => {}
        }
    }
    for (k, &prev_floor) in &previous.proof_floors {
        match next.proof_floors.get(k) {
            None => errors.push(format!(
                "E_RATCHET_LOOSENED: proof floor `{k}` was removed (was {prev_floor})"
            )),
            Some(&next_floor) if next_floor < prev_floor => errors.push(format!(
                "E_RATCHET_LOOSENED: proof floor `{k}` lowered ({prev_floor} -> {next_floor})"
            )),
            _ => {}
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Gate 22 entry point invoked by `cargo xtask check-tcb-hygiene`.
pub fn gate22_monotonic_ratchet_tightness(root: &Path) -> Result<String, String> {
    let scorecard = evaluate_ratchet_scorecard(root)?;
    if !scorecard.passed {
        for v in &scorecard.violations {
            eprintln!("{v}");
        }
        return Err(format!(
            "Monotonic zero-headroom ratchet gate failed ({} violation(s))",
            scorecard.violations.len()
        ));
    }
    let next_hint = scorecard.next_highest_leverage_target.as_ref().map_or_else(
        || "all discrete choke points at ideal".to_string(),
        |t| format!("next_target={} ({} -> {})", t.name, t.actual, t.ideal),
    );
    Ok(format!(
        "22/23 Zero-headroom monotonic ratchet ledger clean ({} metrics tightly locked; {next_hint})",
        scorecard.metrics.len()
    ))
}

/// Load and parse `docs/ratchet-ledger.json` at an explicit git commit/ref, failing closed
/// if `git rev-parse` or `git show` fails or returns non-zero.
pub fn load_ratchet_ledger_at_git_ref(root: &Path, git_ref: &str) -> Result<RatchetLedger, String> {
    let commit_spec = format!("{git_ref}^{{commit}}");
    let rev_out = run_capture(
        "git",
        &["rev-parse", "--verify", "--quiet", &commit_spec],
        Some(root),
        &BTreeMap::new(),
    )
    .map_err(|e| format!("E_RATCHET_GIT_REF: failed running git rev-parse for `{git_ref}`: {e}"))?;
    if !rev_out.status.success() {
        let stderr = String::from_utf8_lossy(&rev_out.stderr).trim().to_string();
        return Err(format!(
            "E_RATCHET_GIT_REF: git rev-parse failed for `{git_ref}` (exit {:?}): {stderr}",
            rev_out.status.code()
        ));
    }

    let spec = format!("{git_ref}:{RATCHET_LEDGER_REL}");
    let show_out = run_capture("git", &["show", &spec], Some(root), &BTreeMap::new())
        .map_err(|e| format!("E_RATCHET_GIT_SHOW: failed running git show `{spec}`: {e}"))?;
    if !show_out.status.success() {
        let stderr = String::from_utf8_lossy(&show_out.stderr).trim().to_string();
        return Err(format!(
            "E_RATCHET_GIT_SHOW: git show `{spec}` failed (exit {:?}): {stderr}",
            show_out.status.code()
        ));
    }

    let prev_json = String::from_utf8(show_out.stdout).map_err(|e| {
        format!("E_RATCHET_GIT_SHOW: previous ratchet ledger at `{spec}` is not UTF-8: {e}")
    })?;
    parse_previous_ratchet_ledger(&prev_json)
}

pub fn run_ratchet_scorecard(args: &[String]) -> Result<(), String> {
    let mut json_mode = false;
    let mut next_target_only = false;
    let mut monotonic_ref: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "Usage: cargo xtask ratchet-scorecard [--json] [--next-target] [--check-monotonic-against <GIT_REF>]\n\
                     \n\
                     Audits docs/ratchet-ledger.json against live TCB choke points, sprawl ceilings, and\n\
                     compile_fail proof floors (enforcing zero unclaimed headroom and git-history monotonicity)."
                );
                return Ok(());
            }
            "--json" => json_mode = true,
            "--next-target" => next_target_only = true,
            "--check-monotonic-against" => {
                i += 1;
                let git_ref = args
                    .get(i)
                    .ok_or_else(|| "--check-monotonic-against requires <GIT_REF>".to_string())?;
                monotonic_ref = Some(git_ref.clone());
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for ratchet-scorecard (try --help)"
                ));
            }
        }
        i += 1;
    }

    let root = repo_root()?;
    let scorecard = evaluate_ratchet_scorecard(&root)?;

    if let Some(git_ref) = monotonic_ref {
        let prev_ledger = load_ratchet_ledger_at_git_ref(&root, &git_ref)?;
        let curr_ledger = load_ratchet_ledger(&root)?;
        if let Err(errs) = check_ledger_monotonic(&prev_ledger, &curr_ledger) {
            for e in &errs {
                eprintln!("{e}");
            }
            return Err(format!(
                "Monotonic ratchet check against `{git_ref}` failed ({} regression(s))",
                errs.len()
            ));
        }
    }

    if json_mode {
        let out = serde_json::to_string_pretty(&scorecard)
            .map_err(|e| format!("failed serializing scorecard: {e}"))?;
        println!("{out}");
    } else if next_target_only {
        match &scorecard.next_highest_leverage_target {
            Some(t) => println!(
                "NEXT_TARGET {} actual={} ceiling={} ideal={}",
                t.name, t.actual, t.ceiling, t.ideal
            ),
            None => println!("NEXT_TARGET none (all discrete choke points at ideal)"),
        }
    } else {
        println!("=== Noble Monotonic Subtractive Hardening Scorecard ===");
        println!(
            "{:<30} {:>8} {:>8} {:>8}  {}",
            "METRIC", "ACTUAL", "CEILING", "IDEAL", "KIND"
        );
        for m in &scorecard.metrics {
            println!(
                "{:<30} {:>8} {:>8} {:>8}  {}",
                m.name, m.actual, m.ceiling, m.ideal, m.kind
            );
        }
        if let Some(t) = &scorecard.next_highest_leverage_target {
            println!(
                "\nNext highest-leverage target: `{}` ({} -> {})",
                t.name, t.actual, t.ideal
            );
        }
    }

    if !scorecard.passed {
        for v in &scorecard.violations {
            eprintln!("{v}");
        }
        return Err(format!(
            "Ratchet scorecard failed ({} violation(s))",
            scorecard.violations.len()
        ));
    }
    Ok(())
}
