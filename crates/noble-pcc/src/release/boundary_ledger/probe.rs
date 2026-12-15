//! Validate module coverage and solver provenance before summarizing a probe.
use super::{bl_err, parse_strict_obj, validate_vermilion_summary, BTreeSet, ReleaseDenial,
    VermilionCoreBoundarySummary, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID,
    VERMILION_CORE_PROBE_SCHEMA, VERMILION_SOLVER_PROVENANCE_STATUSES};

impl VermilionCoreBoundarySummary {
    pub fn none_reported() -> Self {
        Self {
            status: "not_reported".to_string(),
            all_target_modules_fully_verified: false,
            z3_used_for_lean_verified_obligations: None,
            solver_provenance_status: "unknown".to_string(),
            zero_smt_discharge_modules: Vec::new(),
            total_obligations: 0,
            passed_obligations: 0,
            audited_verified_functions: 0,
            audited_verified_obligations: 0,
        }
    }

    pub fn from_vermilion_probe_json(raw_json: &str) -> Result<Self, ReleaseDenial> {
        let c = E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID;
        let val = parse_strict_obj(raw_json, c, c, "vermilion report")?;
        let obj = val.as_object().ok_or_else(|| bl_err(c, "vermilion report root must be an object"))?;
        let schema = obj.get("schema").and_then(|v| v.as_str()).ok_or_else(|| bl_err(c, "missing string `schema`"))?;
        if schema != VERMILION_CORE_PROBE_SCHEMA { return Err(bl_err(c, format!("unexpected vermilion schema `{schema}` (required `{VERMILION_CORE_PROBE_SCHEMA}`)"))); }
        let status = obj.get("status").and_then(|v| v.as_str()).filter(|s| !s.trim().is_empty()).ok_or_else(|| bl_err(c, "missing non-empty `status`"))?.to_string();
        let all_target_modules_fully_verified = obj.get("all_target_modules_fully_verified").and_then(|v| v.as_bool()).ok_or_else(|| bl_err(c, "missing bool `all_target_modules_fully_verified`"))?;
        let z3_used_for_lean_verified_obligations = match obj.get("z3_used_for_lean_verified_obligations") {
            Some(serde_json::Value::Null) => None,
            Some(serde_json::Value::Bool(true)) => Some(true),
            Some(serde_json::Value::Bool(false)) => return Err(bl_err(c, "`z3_used_for_lean_verified_obligations=false` is an unmeasured solver claim; v3 requires null (unknown) or true (measured smt discharge)")),
            None | Some(serde_json::Value::Number(_) | serde_json::Value::String(_) | serde_json::Value::Array(_) | serde_json::Value::Object(_)) => return Err(bl_err(c, "missing `z3_used_for_lean_verified_obligations` (null or true)")),
        };
        let provenance = obj.get("lean_verified_obligation_solver_provenance").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing object `lean_verified_obligation_solver_provenance`"))?;
        let solver_provenance_status = provenance.get("status").and_then(|v| v.as_str()).ok_or_else(|| bl_err(c, "missing provenance `status`"))?.to_string();
        if !VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&solver_provenance_status.as_str()) { return Err(bl_err(c, format!("unrecognized solver provenance status `{solver_provenance_status}`"))); }
        let reported_smt_winners = provenance.get("smt_rung_winner_obligations").and_then(|v| v.as_u64()).ok_or_else(|| bl_err(c, "missing u64 `smt_rung_winner_obligations`"))?;
        let roster = obj.get("module_roster").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing object `module_roster`"))?;
        let roster_complete = roster.get("complete").and_then(|v| v.as_bool()).ok_or_else(|| bl_err(c, "missing bool `module_roster.complete`"))?;
        let roster_strings = |k: &str| -> Result<BTreeSet<String>, ReleaseDenial> {
            let entries = roster.get(k).and_then(|v| v.as_array()).ok_or_else(|| bl_err(c, format!("missing array `module_roster.{k}`")))?;
            let names = entries.iter().map(|v| v.as_str().map(str::to_string).ok_or_else(|| bl_err(c, "invalid module name"))).collect::<Result<BTreeSet<_>, _>>()?;
            if names.len() != entries.len() { return Err(bl_err(c, "duplicate roster entry")); }
            Ok(names)
        };
        if all_target_modules_fully_verified && !roster_complete { return Err(bl_err(c, "all_target_modules_fully_verified requires module_roster.complete=true")); }
        let summary = obj.get("target_summary").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing object `target_summary`"))?;
        let req_u64 = |k: &str| summary.get(k).and_then(|v| v.as_u64()).ok_or_else(|| bl_err(c, format!("missing u64 `{k}`")));
        let modules = obj.get("modules").and_then(|v| v.as_array()).ok_or_else(|| bl_err(c, "missing array `modules`"))?;
        if summary.get("target_modules").and_then(|v| v.as_u64()) != Some(modules.len() as u64) { return Err(bl_err(c, "target_summary.target_modules must equal the reported module count")); }
        if all_target_modules_fully_verified && summary.get("modules_coverage_ok").and_then(|v| v.as_u64()) != Some(modules.len() as u64) { return Err(bl_err(c, "all_target_modules_fully_verified requires every reported module to have coverage_ok")); }
        let (mut zero_smt_set, mut parsed_names, mut parsed_smt_winners, mut parsed_total, mut parsed_audited): (BTreeSet<String>, BTreeSet<String>, u64, u64, u64) = (BTreeSet::new(), BTreeSet::new(), 0, 0, 0);
        let mut functions = 0u64;
        if all_target_modules_fully_verified && (status != "fully_verified_lean4_kernel_checked" || val["audit_passed"] != true || val["vermilion_toolchain"]["toolchain_ready"] != true || val["whole_crate_lowering"]["frontend_exit_code"] != 0 || val["whole_crate_lowering"]["lowering_exit_code"] != 0 || val["whole_crate_lowering"]["refused_functions"] != 0 || val["whole_crate_lowering"]["lowered_functions"].as_u64().unwrap_or(0) == 0) { return Err(bl_err(c, "incomplete whole-crate lowering or audit")); }
        for m in modules {
            let mname = m["module"].as_str().ok_or_else(|| bl_err(c, "module entry missing `module`"))?;
            if mname.trim().is_empty() || !parsed_names.insert(mname.to_string()) { return Err(bl_err(c, "empty or duplicate module")); }
            let number = |k: &str| m[k].as_u64().ok_or_else(|| bl_err(c, format!("missing u64 `{mname}.{k}`")));
            let smt = number("smt_rung_winner_obligations")?;
            let total = number("total_obligations")?;
            let audited = number("audited_verified_obligations_count")?;
            let count = number("audited_verified_functions_count")?;
            let add = |x: u64, y| x.checked_add(y).ok_or_else(|| bl_err(c, "module counts overflow"));
            parsed_total = add(parsed_total, total)?;
            parsed_audited = add(parsed_audited, audited)?;
            functions = add(functions, count)?;
            if all_target_modules_fully_verified && m["coverage_ok"] != true { return Err(bl_err(c, "missing module coverage")); }
            if m["coverage_ok"] == true {
                if m["audit_passed"] != true || m["failed_obligations"] != 0 || count == 0 || count > total || audited != total
                    || m["passed_obligations"] != total || m["check_complete"] != true
                    || m["lowered_functions"] != count || m["functions_with_obligations"] != count
                    || ["lowering_exit_code", "gen_exit_code", "check_exit_code", "audit_exit_code", "refused_functions"].iter().any(|k| m[*k] != 0)
                    || !m["refusals"].as_array().is_some_and(Vec::is_empty)
                { return Err(bl_err(c, "module coverage contradicts phase evidence")); }
                if m["rung_hints_state"] == "readable" {
                    let counts = m["rung_winner_counts"].as_object().ok_or_else(|| bl_err(c, "missing rung counts"))?;
                    if counts.values().try_fold(0u64, |n, x| n.checked_add(x.as_u64()?)) != Some(total) || counts.get("smt").map_or(Some(0), |x| x.as_u64()) != Some(smt) { return Err(bl_err(c, "rung measurements do not cover obligations")); }
                    parsed_smt_winners = add(parsed_smt_winners, smt)?;
                    if smt == 0 { zero_smt_set.insert(mname.to_string()); }
                } else if smt != 0 { return Err(bl_err(c, "unmeasured SMT winners")); }
            }
        }
        if functions != req_u64("audited_verified_functions_count")? { return Err(bl_err(c, "function totals disagree")); }
        if roster_strings("expected")? != parsed_names || roster_strings("reported")? != parsed_names { return Err(bl_err(c, "module_roster expected/reported membership disagrees with the reported module entries")); }
        if reported_smt_winners != parsed_smt_winners { return Err(bl_err(c, "provenance smt_rung_winner_obligations disagrees with per-module measurements")); }
        if req_u64("total_obligations")? != parsed_total || req_u64("audited_verified_obligations_count")? != parsed_audited { return Err(bl_err(c, "target_summary obligation totals disagree with per-module measurements")); }
        if all_target_modules_fully_verified && req_u64("failed_obligations")? != 0 { return Err(bl_err(c, "all_target_modules_fully_verified cannot be true when target_summary.failed_obligations > 0")); }
        let measured_all_modules = !modules.is_empty() && zero_smt_set.len() == modules.len();
        match solver_provenance_status.as_str() {
            "measured_smt_discharge" => if z3_used_for_lean_verified_obligations != Some(true) || parsed_smt_winners == 0 { return Err(bl_err(c, "measured_smt_discharge requires z3_used=true and a measured smt winner")); },
            "measured_no_smt_discharge" => if z3_used_for_lean_verified_obligations.is_some() || parsed_smt_winners != 0 || !roster_complete || !measured_all_modules { return Err(bl_err(c, "measured_no_smt_discharge requires z3_used=null, zero measured smt winners, a complete roster, and readable rung hints for every module")); },
            _ => if z3_used_for_lean_verified_obligations.is_some() || parsed_smt_winners != 0 { return Err(bl_err(c, "unknown solver provenance cannot hide measured SMT winners")); },
        }
        let out = Self { status, all_target_modules_fully_verified, z3_used_for_lean_verified_obligations, solver_provenance_status, zero_smt_discharge_modules: zero_smt_set.into_iter().collect(), total_obligations: req_u64("total_obligations")?, passed_obligations: req_u64("passed_obligations")?, audited_verified_functions: req_u64("audited_verified_functions_count")?, audited_verified_obligations: req_u64("audited_verified_obligations_count")? };
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
