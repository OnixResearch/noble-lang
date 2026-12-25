use super::{
    dn, parse_strict_json_mapped, validate_vermilion_summary, BTreeSet, ReleaseDenial,
    VermilionCoreBoundarySummary, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID,
    VERMILION_CORE_PROBE_SCHEMA, VERMILION_SOLVER_PROVENANCE_STATUSES,
};
impl VermilionCoreBoundarySummary {
    pub fn none_reported() -> Self {
        Self {
            status: "not_reported".into(),
            all_target_modules_fully_verified: false,
            z3_used_for_lean_verified_obligations: None,
            solver_provenance_status: "unknown".into(),
            zero_smt_discharge_modules: Vec::new(),
            total_obligations: 0,
            passed_obligations: 0,
            audited_verified_functions: 0,
            audited_verified_obligations: 0,
        }
    }
    pub fn from_vermilion_probe_json(raw_json: &str) -> Result<Self, ReleaseDenial> {
        let (c, err) = (E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID, |m: &str| {
            dn(E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID, m)
        });
        let val = parse_strict_json_mapped(raw_json, c, c, "vermilion report", ReleaseDenial::new)?;
        fn req_str<'a>(v: &'a serde_json::Value, k: &str) -> Result<&'a str, ReleaseDenial> {
            v[k].as_str()
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| {
                    dn(
                        E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID,
                        format!("missing `{k}`"),
                    )
                })
        }
        let req_u64 = |v: &serde_json::Value, k: &str| {
            v[k].as_u64()
                .ok_or_else(|| dn(c, format!("missing u64 `{k}`")))
        };
        ensure_err!(
            req_str(&val, "schema")? == VERMILION_CORE_PROBE_SCHEMA,
            err("unexpected vermilion schema")
        );
        let (status, all_full, z3_used) = (
            req_str(&val, "status")?.to_string(),
            val["all_target_modules_fully_verified"]
                .as_bool()
                .ok_or_else(|| err("missing `all_target_modules_fully_verified`"))?,
            match val.get("z3_used_for_lean_verified_obligations") {
                Some(serde_json::Value::Null) => None,
                Some(serde_json::Value::Bool(true)) => Some(true),
                _ => return Err(err("invalid `z3_used_for_lean_verified_obligations`")),
            },
        );
        let (prov, roster, summary, modules) = (
            &val["lean_verified_obligation_solver_provenance"],
            &val["module_roster"],
            &val["target_summary"],
            val["modules"]
                .as_array()
                .ok_or_else(|| err("missing `modules`"))?,
        );
        let (prov_st, rep_smt, roster_ok) = (
            req_str(prov, "status")?.to_string(),
            req_u64(prov, "smt_rung_winner_obligations")?,
            roster["complete"]
                .as_bool()
                .ok_or_else(|| err("missing `module_roster.complete`"))?,
        );
        ensure_err!(
            VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&prov_st.as_str()),
            err("unrecognized solver provenance")
        );
        let roster_set = |k: &str| -> Result<BTreeSet<String>, ReleaseDenial> {
            let arr = roster[k]
                .as_array()
                .ok_or_else(|| dn(c, format!("missing `module_roster.{k}`")))?;
            let names = arr
                .iter()
                .map(|v| {
                    v.as_str()
                        .map(str::to_string)
                        .ok_or_else(|| err("invalid module name"))
                })
                .collect::<Result<BTreeSet<_>, _>>()?;
            (names.len() == arr.len())
                .then_some(names)
                .ok_or_else(|| err("duplicate roster entry"))
        };
        ensure_err!(
            summary["target_modules"].as_u64() == Some(modules.len() as u64)
                && (!all_full
                    || (roster_ok
                        && summary["modules_coverage_ok"].as_u64() == Some(modules.len() as u64)
                        && status == "fully_verified_lean4_kernel_checked"
                        && val["audit_passed"] == true
                        && val["vermilion_toolchain"]["toolchain_ready"] == true
                        && val["whole_crate_lowering"]["frontend_exit_code"] == 0
                        && val["whole_crate_lowering"]["lowering_exit_code"] == 0
                        && val["whole_crate_lowering"]["refused_functions"] == 0
                        && val["whole_crate_lowering"]["lowered_functions"]
                            .as_u64()
                            .unwrap_or(0)
                            > 0)),
            err("incomplete whole-crate lowering, roster, or audit")
        );
        let (mut zero_smt, mut names, mut p_smt, mut p_tot, mut p_aud, mut funcs, add) = (
            BTreeSet::new(),
            BTreeSet::new(),
            0u64,
            0u64,
            0u64,
            0u64,
            |x: u64, y| {
                x.checked_add(y)
                    .ok_or_else(|| err("module counts overflow"))
            },
        );
        for m in modules {
            let (mn, smt, tot, aud, cnt) = (
                req_str(m, "module")?,
                req_u64(m, "smt_rung_winner_obligations")?,
                req_u64(m, "total_obligations")?,
                req_u64(m, "audited_verified_obligations_count")?,
                req_u64(m, "audited_verified_functions_count")?,
            );
            ensure_err!(names.insert(mn.to_string()), err("duplicate module"));
            (p_tot, p_aud, funcs) = (add(p_tot, tot)?, add(p_aud, aud)?, add(funcs, cnt)?);
            ensure_err!(
                !all_full || m["coverage_ok"] == true,
                err("missing module coverage")
            );
            if m["coverage_ok"] == true {
                ensure_err!(
                    m["audit_passed"] == true
                        && m["failed_obligations"] == 0
                        && cnt > 0
                        && cnt <= tot
                        && aud == tot
                        && m["passed_obligations"] == tot
                        && m["check_complete"] == true
                        && m["lowered_functions"] == cnt
                        && m["functions_with_obligations"] == cnt
                        && [
                            "lowering_exit_code",
                            "gen_exit_code",
                            "check_exit_code",
                            "audit_exit_code",
                            "refused_functions"
                        ]
                        .iter()
                        .all(|k| m[*k] == 0)
                        && m["refusals"].as_array().is_some_and(Vec::is_empty),
                    err("module coverage contradicts phase evidence")
                );
                if m["rung_hints_state"] == "readable" {
                    let counts = m["rung_winner_counts"]
                        .as_object()
                        .ok_or_else(|| err("missing rung counts"))?;
                    ensure_err!(
                        counts
                            .values()
                            .try_fold(0u64, |n, x| n.checked_add(x.as_u64()?))
                            == Some(tot)
                            && counts.get("smt").map_or(Some(0), |x| x.as_u64()) == Some(smt),
                        err("rung measurements do not cover obligations")
                    );
                    p_smt = add(p_smt, smt)?;
                    if smt == 0 {
                        zero_smt.insert(mn.to_string());
                    }
                } else {
                    ensure_err!(smt == 0, err("unmeasured SMT winners"));
                }
            }
        }
        ensure_err!(
            (!all_full || req_u64(summary, "failed_obligations")? == 0)
                && funcs == req_u64(summary, "audited_verified_functions_count")?
                && roster_set("expected")? == names
                && roster_set("reported")? == names
                && rep_smt == p_smt
                && req_u64(summary, "total_obligations")? == p_tot
                && req_u64(summary, "audited_verified_obligations_count")? == p_aud
                && !(prov_st == "measured_smt_discharge" && (z3_used != Some(true) || p_smt == 0))
                && !(prov_st == "measured_no_smt_discharge"
                    && (z3_used.is_some()
                        || p_smt != 0
                        || !roster_ok
                        || modules.is_empty()
                        || zero_smt.len() != modules.len()))
                && !(prov_st == "unknown" && (z3_used.is_some() || p_smt != 0)),
            err("probe summary, failed_obligations, or solver provenance contradicts measurements")
        );
        let out = Self {
            status,
            all_target_modules_fully_verified: all_full,
            z3_used_for_lean_verified_obligations: z3_used,
            solver_provenance_status: prov_st,
            zero_smt_discharge_modules: zero_smt.into_iter().collect(),
            total_obligations: p_tot,
            passed_obligations: req_u64(summary, "passed_obligations")?,
            audited_verified_functions: funcs,
            audited_verified_obligations: p_aud,
        };
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
