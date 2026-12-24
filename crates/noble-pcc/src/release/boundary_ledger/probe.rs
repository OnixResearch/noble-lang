//! Validate module coverage and solver provenance before summarizing a probe.
use super::{bl_err, parse_strict_obj, validate_vermilion_summary, BTreeSet, ReleaseDenial, VermilionCoreBoundarySummary, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID, VERMILION_CORE_PROBE_SCHEMA, VERMILION_SOLVER_PROVENANCE_STATUSES};

impl VermilionCoreBoundarySummary {
    pub fn none_reported() -> Self {
        Self { status: "not_reported".into(), all_target_modules_fully_verified: false, z3_used_for_lean_verified_obligations: None, solver_provenance_status: "unknown".into(), zero_smt_discharge_modules: Vec::new(), total_obligations: 0, passed_obligations: 0, audited_verified_functions: 0, audited_verified_obligations: 0 }
    }

    pub fn from_vermilion_probe_json(raw_json: &str) -> Result<Self, ReleaseDenial> {
        let c = E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID;
        let val = parse_strict_obj(raw_json, c, c, "vermilion report")?;
        let obj = val.as_object().ok_or_else(|| bl_err(c, "vermilion report root must be object"))?;
        let schema = obj.get("schema").and_then(|v| v.as_str()).ok_or_else(|| bl_err(c, "missing `schema`"))?;
        if schema != VERMILION_CORE_PROBE_SCHEMA { return Err(bl_err(c, format!("unexpected vermilion schema `{schema}`"))); }
        let status = obj.get("status").and_then(|v| v.as_str()).filter(|s| !s.trim().is_empty()).ok_or_else(|| bl_err(c, "missing `status`"))?.to_string();
        let all_full = obj.get("all_target_modules_fully_verified").and_then(|v| v.as_bool()).ok_or_else(|| bl_err(c, "missing `all_target_modules_fully_verified`"))?;
        let z3_used = match obj.get("z3_used_for_lean_verified_obligations") {
            Some(serde_json::Value::Null) => None, Some(serde_json::Value::Bool(true)) => Some(true),
            Some(serde_json::Value::Bool(false)) => return Err(bl_err(c, "z3_used=false is unmeasured; v3 requires null or true")),
            _ => return Err(bl_err(c, "missing `z3_used_for_lean_verified_obligations`")),
        };
        let prov = obj.get("lean_verified_obligation_solver_provenance").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing provenance"))?;
        let prov_st = prov.get("status").and_then(|v| v.as_str()).ok_or_else(|| bl_err(c, "missing provenance `status`"))?.to_string();
        if !VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&prov_st.as_str()) { return Err(bl_err(c, format!("unrecognized provenance `{prov_st}`"))); }
        let rep_smt = prov.get("smt_rung_winner_obligations").and_then(|v| v.as_u64()).ok_or_else(|| bl_err(c, "missing `smt_rung_winner_obligations`"))?;
        let roster = obj.get("module_roster").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing `module_roster`"))?;
        let roster_ok = roster.get("complete").and_then(|v| v.as_bool()).ok_or_else(|| bl_err(c, "missing `module_roster.complete`"))?;
        let roster_set = |k: &str| -> Result<BTreeSet<String>, ReleaseDenial> {
            let entries = roster.get(k).and_then(|v| v.as_array()).ok_or_else(|| bl_err(c, format!("missing `module_roster.{k}`")))?;
            let names = entries.iter().map(|v| v.as_str().map(str::to_string).ok_or_else(|| bl_err(c, "invalid module name"))).collect::<Result<BTreeSet<_>, _>>()?;
            if names.len() != entries.len() { return Err(bl_err(c, "duplicate roster entry")); }
            Ok(names)
        };
        if all_full && !roster_ok { return Err(bl_err(c, "all_target_modules_fully_verified requires module_roster.complete=true")); }
        let summary = obj.get("target_summary").and_then(|v| v.as_object()).ok_or_else(|| bl_err(c, "missing `target_summary`"))?;
        let req_u64 = |k: &str| summary.get(k).and_then(|v| v.as_u64()).ok_or_else(|| bl_err(c, format!("missing u64 `{k}`")));
        let modules = obj.get("modules").and_then(|v| v.as_array()).ok_or_else(|| bl_err(c, "missing `modules`"))?;
        if summary.get("target_modules").and_then(|v| v.as_u64()) != Some(modules.len() as u64) { return Err(bl_err(c, "target_modules != modules.len()")); }
        if all_full && summary.get("modules_coverage_ok").and_then(|v| v.as_u64()) != Some(modules.len() as u64) { return Err(bl_err(c, "modules_coverage_ok != modules.len()")); }
        if all_full && (status != "fully_verified_lean4_kernel_checked" || val["audit_passed"] != true || val["vermilion_toolchain"]["toolchain_ready"] != true || val["whole_crate_lowering"]["frontend_exit_code"] != 0 || val["whole_crate_lowering"]["lowering_exit_code"] != 0 || val["whole_crate_lowering"]["refused_functions"] != 0 || val["whole_crate_lowering"]["lowered_functions"].as_u64().unwrap_or(0) == 0) {
            return Err(bl_err(c, "incomplete whole-crate lowering or audit"));
        }
        let (mut zero_smt, mut names, mut p_smt, mut p_tot, mut p_aud, mut funcs) = (BTreeSet::new(), BTreeSet::new(), 0u64, 0u64, 0u64, 0u64);
        let add = |x: u64, y| x.checked_add(y).ok_or_else(|| bl_err(c, "module counts overflow"));
        for m in modules {
            let mn = m["module"].as_str().ok_or_else(|| bl_err(c, "module entry missing `module`"))?;
            if mn.trim().is_empty() || !names.insert(mn.to_string()) { return Err(bl_err(c, "empty or duplicate module")); }
            let num = |k: &str| m[k].as_u64().ok_or_else(|| bl_err(c, format!("missing u64 `{mn}.{k}`")));
            let (smt, tot, aud, cnt) = (num("smt_rung_winner_obligations")?, num("total_obligations")?, num("audited_verified_obligations_count")?, num("audited_verified_functions_count")?);
            (p_tot, p_aud, funcs) = (add(p_tot, tot)?, add(p_aud, aud)?, add(funcs, cnt)?);
            if all_full && m["coverage_ok"] != true { return Err(bl_err(c, "missing module coverage")); }
            if m["coverage_ok"] == true {
                if m["audit_passed"] != true || m["failed_obligations"] != 0 || cnt == 0 || cnt > tot || aud != tot || m["passed_obligations"] != tot || m["check_complete"] != true || m["lowered_functions"] != cnt || m["functions_with_obligations"] != cnt || ["lowering_exit_code", "gen_exit_code", "check_exit_code", "audit_exit_code", "refused_functions"].iter().any(|k| m[*k] != 0) || !m["refusals"].as_array().is_some_and(Vec::is_empty) {
                    return Err(bl_err(c, "module coverage contradicts phase evidence"));
                }
                if m["rung_hints_state"] == "readable" {
                    let counts = m["rung_winner_counts"].as_object().ok_or_else(|| bl_err(c, "missing rung counts"))?;
                    if counts.values().try_fold(0u64, |n, x| n.checked_add(x.as_u64()?)) != Some(tot) || counts.get("smt").map_or(Some(0), |x| x.as_u64()) != Some(smt) { return Err(bl_err(c, "rung measurements do not cover obligations")); }
                    p_smt = add(p_smt, smt)?;
                    if smt == 0 { zero_smt.insert(mn.to_string()); }
                } else if smt != 0 { return Err(bl_err(c, "unmeasured SMT winners")); }
            }
        }
        if all_full && req_u64("failed_obligations")? != 0 { return Err(bl_err(c, "all_target_modules_fully_verified requires failed_obligations == 0")); }
        if funcs != req_u64("audited_verified_functions_count")? || roster_set("expected")? != names || roster_set("reported")? != names || rep_smt != p_smt || req_u64("total_obligations")? != p_tot || req_u64("audited_verified_obligations_count")? != p_aud {
            return Err(bl_err(c, "probe summary disagrees with per-module measurements or roster"));
        }
        let all_zero_smt = !modules.is_empty() && zero_smt.len() == modules.len();
        match prov_st.as_str() {
            "measured_smt_discharge" if z3_used != Some(true) || p_smt == 0 => return Err(bl_err(c, "measured_smt_discharge requires z3_used=true and smt>0")),
            "measured_no_smt_discharge" if z3_used.is_some() || p_smt != 0 || !roster_ok || !all_zero_smt => return Err(bl_err(c, "measured_no_smt_discharge invariant violated")),
            "unknown" if z3_used.is_some() || p_smt != 0 => return Err(bl_err(c, "unknown provenance cannot hide SMT winners")),
            _ => {}
        }
        let out = Self { status, all_target_modules_fully_verified: all_full, z3_used_for_lean_verified_obligations: z3_used, solver_provenance_status: prov_st, zero_smt_discharge_modules: zero_smt.into_iter().collect(), total_obligations: req_u64("total_obligations")?, passed_obligations: req_u64("passed_obligations")?, audited_verified_functions: req_u64("audited_verified_functions_count")?, audited_verified_obligations: req_u64("audited_verified_obligations_count")? };
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
