#![forbid(unsafe_code)]
//! CLI handler for `noble ucm cutoff-check`.
//!
//! Strictly outside Noble's TCB (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Honest boundary: `noble ucm cutoff-check` is strictly read-only, never creates missing store
//! directories, and ALWAYS reports `"execution_admitted": false`. Executable RX sealing remains
//! strictly gated by typed Gate 17 `.npkg` v3 admission.

use std::path::{Path, PathBuf};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{AtomicWorldRootRef, LocalOfflineStore, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{load_pareto_frontier, load_world_root, WorldRootSnapshot};
use noble_store_core::storage_port::StoreError;
use noble_store_core::ucm_namespace::UcmPath;
use noble_store_core::ucm_verified_cutoff::{
    plan_abstract_cutoff_eligibility, CutoffEligibilityPlan, DirectCallerEligibility,
    E_UCM_CUTOFF_ABI_MISMATCH, E_UCM_CUTOFF_CAPACITY_EXCEEDED, E_UCM_CUTOFF_CONTRACT_MISMATCH,
    E_UCM_CUTOFF_INVALID_BOUND, E_UCM_CUTOFF_INVALID_EDGE, E_UCM_CUTOFF_INVALID_WITNESS,
    E_UCM_CUTOFF_ISA_MISMATCH, E_UCM_CUTOFF_SPEC_MISMATCH, E_UCM_CUTOFF_STACK_REGRESSION,
};
use serde_json::{json, Value};

use crate::ucm_cli::{
    emit_ucm_report, load_branch_snapshot, map_store_err, resolve_term_selector, ucm_usage_err,
    BranchName, UcmCliError, UcmOutputFormat, DEFAULT_UCM_BRANCH, E_NUCM_IO, E_NUCM_STORE,
    UCM_CLI_USAGE,
};

/// Frozen JSON schema for `noble ucm cutoff-check`.
pub const UCM_CUTOFF_CHECK_SCHEMA_V1: &str = "noble.ucm-cutoff-check.v1";

const CANONICAL_PARETO_ISAS: [&str; 6] = [
    "x86_64-baseline",
    "x86_64-avx2",
    "x86_64-avx512vl",
    "aarch64-neon",
    "wasm32",
    "riscv64",
];

struct CutoffCheckCliArgs {
    selector: String,
    store_dir: PathBuf,
    branch: BranchName,
    max_callee_stack: Option<u64>,
    format: UcmOutputFormat,
}

struct CutoffFlagAcc {
    store: Option<PathBuf>,
    branch: Option<String>,
    max_callee_stack_raw: Option<String>,
}

fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!("{flag} requires a non-empty value for `{cmd}`")));
    }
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
    if val.is_empty() {
        return Err(ucm_usage_err(format!("{flag} requires a non-empty path for `{cmd}`")));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn assign_cutoff_flag(
    flag: &str,
    val: &str,
    cmd: &str,
    acc: &mut CutoffFlagAcc,
) -> Result<(), UcmCliError> {
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        "--max-callee-stack" => assign_once_str(&mut acc.max_callee_stack_raw, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn finish_cutoff_args(
    mut positionals: Vec<String>,
    acc: CutoffFlagAcc,
    format: UcmOutputFormat,
) -> Result<CutoffCheckCliArgs, UcmCliError> {
    if positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm cutoff-check <path|#hash> --store <dir> \
             [--branch main] [--max-callee-stack <u64>] [--json]",
        ));
    }
    let store_dir = acc.store.ok_or_else(|| {
        ucm_usage_err("missing required `--store <dir>` for `noble ucm cutoff-check`")
    })?;
    let branch_raw = match acc.branch.as_deref() {
        Some(name) => name,
        None => DEFAULT_UCM_BRANCH,
    };
    let branch = BranchName::parse(branch_raw)?;
    let max_callee_stack = match acc.max_callee_stack_raw.as_deref() {
        Some(raw) => Some(raw.parse::<u64>().map_err(|e| {
            ucm_usage_err(format!("invalid --max-callee-stack `{raw}`: {e}"))
        })?),
        None => None,
    };
    Ok(CutoffCheckCliArgs {
        selector: positionals.remove(0),
        store_dir,
        branch,
        max_callee_stack,
        format,
    })
}

fn parse_cutoff_check_args(args: &[String]) -> Result<Option<CutoffCheckCliArgs>, UcmCliError> {
    let cmd = "noble ucm cutoff-check";
    let mut positionals: Vec<String> = Vec::new();
    let mut acc = CutoffFlagAcc {
        store: None,
        branch: None,
        max_callee_stack_raw: None,
    };
    let mut format = UcmOutputFormat::Text;
    let mut json_seen = false;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{UCM_CLI_USAGE}");
                return Ok(None);
            }
            "--json" => {
                if json_seen {
                    return Err(ucm_usage_err(format!("duplicate --json for `{cmd}`")));
                }
                json_seen = true;
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--max-callee-stack" => {
                let val = args
                    .get(i.saturating_add(1))
                    .ok_or_else(|| ucm_usage_err(format!("{arg} requires a value for `{cmd}`")))?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before `{val}` for `{cmd}`"
                    )));
                }
                assign_cutoff_flag(arg, val, cmd, &mut acc)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    assign_cutoff_flag(flag, val, cmd, &mut acc)?;
                } else if other.starts_with('-') {
                    return Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`")));
                } else {
                    if positionals.len() >= 2 {
                        return Err(ucm_usage_err(format!(
                            "too many positional arguments for `{cmd}`"
                        )));
                    }
                    positionals.push(other.to_string());
                }
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(finish_cutoff_args(positionals, acc, format)?))
}

fn map_cutoff_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        let cutoff_codes = [
            E_UCM_CUTOFF_SPEC_MISMATCH,
            E_UCM_CUTOFF_CONTRACT_MISMATCH,
            E_UCM_CUTOFF_ABI_MISMATCH,
            E_UCM_CUTOFF_ISA_MISMATCH,
            E_UCM_CUTOFF_STACK_REGRESSION,
            E_UCM_CUTOFF_INVALID_BOUND,
            E_UCM_CUTOFF_INVALID_WITNESS,
            E_UCM_CUTOFF_CAPACITY_EXCEEDED,
            E_UCM_CUTOFF_INVALID_EDGE,
        ];
        for code in cutoff_codes {
            if msg.starts_with(code) {
                return UcmCliError::fail(code, msg.clone());
            }
        }
    }
    map_store_err(err)
}

fn load_optional_world_root_ro(
    store_dir: &Path,
) -> Result<(ShardedDiskBlobStore, Option<WorldRootSnapshot>), UcmCliError> {
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let world_ref = AtomicWorldRootRef::open_existing(store_dir.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let world_snap = match world_ref
        .read_current()
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?
    {
        Some(digest) => {
            let loaded = load_world_root(&sharded, &digest).map_err(map_cutoff_store_err)?;
            Some(loaded)
        }
        None => None,
    };
    Ok((sharded, world_snap))
}

struct IsaFrontierSummary {
    isa: &'static str,
    proof_admitted_count: usize,
    within_stack_budget_count: usize,
    structural_unadmitted_count: usize,
    min_stack_bytes: Option<u64>,
    min_step_bound: Option<u64>,
}

fn inspect_proof_admitted_frontiers(
    sharded: &ShardedDiskBlobStore,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: Option<&Blake3Hex32>,
    max_callee_stack: Option<u64>,
) -> Result<(Vec<String>, Vec<Value>, usize), UcmCliError> {
    let (Some(p_root), Some(sid)) = (pareto_root, spec_id) else {
        return Ok((Vec::new(), Vec::new(), 0));
    };
    let mut ready_isas: Vec<String> = Vec::new();
    let mut details: Vec<Value> = Vec::new();
    let mut total_ready_candidates = 0usize;

    for isa in CANONICAL_PARETO_ISAS {
        let frontier =
            load_pareto_frontier(sharded, Some(p_root), sid, isa).map_err(map_cutoff_store_err)?;
        if frontier.is_empty() {
            continue;
        }
        let summary = summarize_isa_frontier(isa, &frontier, max_callee_stack);
        if summary.within_stack_budget_count > 0 {
            ready_isas.push(isa.to_string());
            total_ready_candidates =
                total_ready_candidates.saturating_add(summary.within_stack_budget_count);
        }
        details.push(json!({
            "isa": summary.isa,
            "proof_admitted_count": summary.proof_admitted_count,
            "within_stack_budget_count": summary.within_stack_budget_count,
            "structural_unadmitted_count": summary.structural_unadmitted_count,
            "min_stack_bytes": summary.min_stack_bytes,
            "min_step_bound": summary.min_step_bound,
        }));
    }
    Ok((ready_isas, details, total_ready_candidates))
}

fn summarize_isa_frontier(
    isa: &'static str,
    frontier: &[noble_store_core::merkle_world::ParetoCandidate],
    max_callee_stack: Option<u64>,
) -> IsaFrontierSummary {
    let mut proof_admitted_count = 0usize;
    let mut within_stack_budget_count = 0usize;
    let mut structural_unadmitted_count = 0usize;
    let mut min_stack_bytes: Option<u64> = None;
    let mut min_step_bound: Option<u64> = None;

    for cand in frontier {
        if cand.is_proof_admitted() {
            proof_admitted_count = proof_admitted_count.saturating_add(1);
            let fits_stack = match max_callee_stack {
                Some(limit) => cand.stack_bytes() <= limit,
                None => true,
            };
            if fits_stack {
                within_stack_budget_count = within_stack_budget_count.saturating_add(1);
                min_stack_bytes = Some(match min_stack_bytes {
                    Some(prev) => prev.min(cand.stack_bytes()),
                    None => cand.stack_bytes(),
                });
                min_step_bound = Some(match min_step_bound {
                    Some(prev) => prev.min(cand.step_bound()),
                    None => cand.step_bound(),
                });
            }
        } else {
            structural_unadmitted_count = structural_unadmitted_count.saturating_add(1);
        }
    }

    IsaFrontierSummary {
        isa,
        proof_admitted_count,
        within_stack_budget_count,
        structural_unadmitted_count,
        min_stack_bytes,
        min_step_bound,
    }
}

fn direct_caller_to_json(caller: &DirectCallerEligibility) -> Value {
    let DirectCallerEligibility {
        caller_path,
        dag_root,
        spec_id,
        has_npkg_v3_blob,
        eligibility,
        transitive_descendants_count,
    } = caller;
    json!({
        "caller_path": caller_path,
        "dag_root": dag_root.to_hex(),
        "spec_id": spec_id.as_ref().map(Blake3Hex32::to_hex),
        "has_npkg_v3_blob": has_npkg_v3_blob,
        "eligibility": eligibility.as_str(),
        "abstract_eligible": eligibility.is_abstract_eligible(),
        "transitive_descendants_count": transitive_descendants_count,
    })
}

fn build_cutoff_diagnostic(
    plan: &CutoffEligibilityPlan,
    world_root_present: bool,
    proof_admitted_isas: &[String],
) -> Option<&'static str> {
    if plan.target_spec_id().is_none() {
        return Some(
            "term lacks a frozen spec_id; attach `--spec-id <hex64>` to enable \
             kernel-verified abstract-spec zero-reproof cutoff",
        );
    }
    if !world_root_present {
        return Some(
            "store has no committed world_root.hex Pareto index; admit at least one \
             ProofAdmitted .npkg v3 candidate to enable zero-reproof hot-swap",
        );
    }
    if proof_admitted_isas.is_empty() {
        return Some(
            "no ProofAdmitted Pareto candidate found for this term's spec_id within \
             the requested stack budget",
        );
    }
    if plan.concrete_reproof_direct_callers() > 0 {
        return Some(
            "one or more direct callers lack a frozen spec_id and require concrete reproof; \
             attach `--spec-id <hex64>` to every direct caller for full zero-reproof cutoff",
        );
    }
    if plan.abstract_eligible_direct_callers() == 0 {
        return Some(
            "term has zero abstract-spec-eligible direct callers in this namespace snapshot; \
             zero-reproof cutoff requires at least one abstract-spec-eligible direct caller",
        );
    }
    None
}

struct CutoffReportData<'a> {
    inp: &'a CutoffCheckCliArgs,
    plan: &'a CutoffEligibilityPlan,
    aliases: &'a [String],
    world_snap: Option<&'a WorldRootSnapshot>,
    proof_admitted_isas: &'a [String],
    proof_admitted_isa_details: &'a [Value],
    proof_admitted_candidates_total: usize,
}

fn build_cutoff_report_rows(
    data: &CutoffReportData<'_>,
    zero_reproof_ready: bool,
) -> [(&'static str, String); 9] {
    let spec_display = match data.plan.target_spec_id() {
        Some(sid) => sid.to_hex(),
        None => "none".to_string(),
    };
    let isas_display = if data.proof_admitted_isas.is_empty() {
        "none".to_string()
    } else {
        data.proof_admitted_isas.join(",")
    };
    [
        ("branch", data.inp.branch.as_str().to_string()),
        ("path", data.plan.target_path().to_string()),
        ("spec_id", spec_display),
        ("direct_callers", data.plan.direct_callers().len().to_string()),
        (
            "abstract_eligible",
            data.plan.abstract_eligible_direct_callers().to_string(),
        ),
        (
            "downstream_total",
            data.plan.transitive_downstream_callers().len().to_string(),
        ),
        (
            "reproofs_saveable",
            data.plan.downstream_reproofs_saveable().to_string(),
        ),
        ("proof_admitted_isa", isas_display),
        ("zero_reproof_ready", zero_reproof_ready.to_string()),
    ]
}

fn emit_cutoff_check_report(data: &CutoffReportData<'_>) -> Result<(), UcmCliError> {
    let zero_reproof_ready = data.plan.target_spec_id().is_some()
        && !data.proof_admitted_isas.is_empty()
        && data.plan.abstract_eligible_direct_callers() > 0
        && data.plan.concrete_reproof_direct_callers() == 0;
    let diagnostic = build_cutoff_diagnostic(
        data.plan,
        data.world_snap.is_some(),
        data.proof_admitted_isas,
    );
    let direct_callers_json: Vec<Value> = data
        .plan
        .direct_callers()
        .iter()
        .map(direct_caller_to_json)
        .collect();

    let json_val = json!({
        "schema": UCM_CUTOFF_CHECK_SCHEMA_V1,
        "ok": true,
        "branch": data.inp.branch.as_str(),
        "path": data.plan.target_path(),
        "aliases": data.aliases,
        "dag_root": data.plan.target_dag_root().to_hex(),
        "dag_blob": data.plan.target_dag_blob().to_hex(),
        "spec_id": data.plan.target_spec_id().map(Blake3Hex32::to_hex),
        "max_callee_stack": data.plan.max_callee_stack_budget(),
        "direct_callers": direct_callers_json,
        "direct_caller_count": data.plan.direct_callers().len(),
        "abstract_eligible_direct_callers": data.plan.abstract_eligible_direct_callers(),
        "concrete_reproof_direct_callers": data.plan.concrete_reproof_direct_callers(),
        "transitive_downstream_callers": data.plan.transitive_downstream_callers(),
        "transitive_downstream_count": data.plan.transitive_downstream_callers().len(),
        "downstream_reproofs_saveable": data.plan.downstream_reproofs_saveable(),
        "world_root": data.world_snap.map(|w| w.world_root_blake3().to_hex()),
        "proof_admitted_isas": data.proof_admitted_isas,
        "proof_admitted_isa_details": data.proof_admitted_isa_details,
        "proof_admitted_candidates_total": data.proof_admitted_candidates_total,
        "zero_reproof_ready": zero_reproof_ready,
        "diagnostic": diagnostic,
        "execution_admitted": data.plan.execution_admitted(),
    });
    let rows = build_cutoff_report_rows(data, zero_reproof_ready);
    emit_ucm_report(data.inp.format, &json_val, "Noble UCM Cutoff Check", &rows)
}

/// CLI entrypoint for `noble ucm cutoff-check`.
pub fn run_ucm_cutoff_check_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_cutoff_check_args(args)? else {
        return Ok(());
    };

    let ucm_store = LocalOfflineStore::open_existing(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &inp.store_dir, &inp.branch)?;
    let (resolved_path, _binding, aliases) = resolve_term_selector(&snap, &inp.selector)?;
    let ucm_path = UcmPath::parse(&resolved_path).map_err(map_cutoff_store_err)?;

    let plan = plan_abstract_cutoff_eligibility(&snap, &ucm_path, inp.max_callee_stack)
        .map_err(map_cutoff_store_err)?;

    let (sharded, world_snap) = load_optional_world_root_ro(&inp.store_dir)?;
    let pareto_root = world_snap.as_ref().and_then(|w| w.pareto_egraph_root());
    let (proof_admitted_isas, proof_admitted_isa_details, proof_admitted_candidates_total) =
        inspect_proof_admitted_frontiers(
            &sharded,
            pareto_root,
            plan.target_spec_id(),
            inp.max_callee_stack,
        )?;

    emit_cutoff_check_report(&CutoffReportData {
        inp: &inp,
        plan: &plan,
        aliases: &aliases,
        world_snap: world_snap.as_ref(),
        proof_admitted_isas: &proof_admitted_isas,
        proof_admitted_isa_details: &proof_admitted_isa_details,
        proof_admitted_candidates_total,
    })
}
