use super::{
    dn, parse_strict_json_mapped, validate_vermilion_summary, BTreeSet, RRes, ReleaseDenial,
    VermilionCoreBoundarySummary, E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID as E_VR,
    VERMILION_CORE_PROBE_SCHEMA, VERMILION_SOLVER_PROVENANCE_STATUSES,
};
use serde_json::Value as Jv;
fn vr(ok: bool, m: &str) -> RRes<()> {
    ok.then_some(()).ok_or_else(|| dn(E_VR, m))
}
fn rs<'a>(v: &'a Jv, k: &str) -> RRes<&'a str> {
    v[k].as_str()
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| dn(E_VR, k))
}
fn ru(v: &Jv, k: &str) -> RRes<u64> {
    v[k].as_u64().ok_or_else(|| dn(E_VR, k))
}
fn rb(v: &Jv, k: &str) -> RRes<bool> {
    v[k].as_bool().ok_or_else(|| dn(E_VR, k))
}
impl VermilionCoreBoundarySummary {
    pub fn none_reported() -> Self {
        Self {
            status: "not_reported".into(),
            all_target_modules_fully_verified: false,
            z3_used_for_lean_verified_obligations: None,
            solver_provenance_status: "unknown".into(),
            zero_smt_discharge_modules: vec![],
            total_obligations: 0,
            passed_obligations: 0,
            audited_verified_functions: 0,
            audited_verified_obligations: 0,
        }
    }
    pub fn from_vermilion_probe_json(raw: &str) -> RRes<Self> {
        let ev = |m: &str| dn(E_VR, m);
        let v = parse_strict_json_mapped(raw, E_VR, E_VR, "v", ReleaseDenial::new)?;
        vr(rs(&v, "schema")? == VERMILION_CORE_PROBE_SCHEMA, "s")?;
        let (st, full) = (
            rs(&v, "status")?.to_string(),
            rb(&v, "all_target_modules_fully_verified")?,
        );
        let z3 = match v.get("z3_used_for_lean_verified_obligations") {
            Some(Jv::Null) => None,
            Some(Jv::Bool(true)) => Some(true),
            _ => return Err(ev("z")),
        };
        let (pr, ros, sum, wcl) = (
            &v["lean_verified_obligation_solver_provenance"],
            &v["module_roster"],
            &v["target_summary"],
            &v["whole_crate_lowering"],
        );
        let mods = v["modules"].as_array().ok_or_else(|| ev("m"))?;
        let (pst, r_smt, r_ok) = (
            rs(pr, "status")?.to_string(),
            ru(pr, "smt_rung_winner_obligations")?,
            rb(ros, "complete")?,
        );
        vr(
            VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&pst.as_str()),
            "p",
        )?;
        let rset = |k: &str| -> RRes<BTreeSet<String>> {
            let a = ros[k].as_array().ok_or_else(|| ev(k))?;
            let ns: BTreeSet<_> = a
                .iter()
                .map(|x| x.as_str().map(str::to_string).ok_or_else(|| ev(k)))
                .collect::<RRes<_>>()?;
            vr(ns.len() == a.len(), "d")?;
            Ok(ns)
        };
        let ml = Some(mods.len() as u64);
        let wcl_z = [
            "frontend_exit_code",
            "lowering_exit_code",
            "refused_functions",
        ];
        let full_ok = !full
            || (r_ok
                && sum["modules_coverage_ok"].as_u64() == ml
                && st == "fully_verified_lean4_kernel_checked"
                && v["audit_passed"] == true
                && v["vermilion_toolchain"]["toolchain_ready"] == true
                && wcl_z.iter().all(|k| wcl[*k] == 0)
                && wcl["lowered_functions"].as_u64().unwrap_or(0) > 0);
        vr(sum["target_modules"].as_u64() == ml && full_ok, "u")?;
        let (mut zsmt, mut names, mut p_smt, mut p_tot, mut p_aud, mut fns) =
            (BTreeSet::new(), BTreeSet::new(), 0u64, 0u64, 0u64, 0u64);
        let add = |x: u64, y| x.checked_add(y).ok_or_else(|| ev("o"));
        let z0 = [
            "lowering_exit_code",
            "gen_exit_code",
            "check_exit_code",
            "audit_exit_code",
            "refused_functions",
        ];
        for m in mods {
            let (mn, smt, tot, aud, cnt) = (
                rs(m, "module")?,
                ru(m, "smt_rung_winner_obligations")?,
                ru(m, "total_obligations")?,
                ru(m, "audited_verified_obligations_count")?,
                ru(m, "audited_verified_functions_count")?,
            );
            vr(names.insert(mn.into()), "d")?;
            (p_tot, p_aud, fns) = (add(p_tot, tot)?, add(p_aud, aud)?, add(fns, cnt)?);
            vr(!full || m["coverage_ok"] == true, "c")?;
            if m["coverage_ok"] == true {
                vr(
                    m["audit_passed"] == true
                        && m["failed_obligations"] == 0
                        && cnt > 0
                        && cnt <= tot
                        && aud == tot
                        && m["passed_obligations"] == tot
                        && m["check_complete"] == true
                        && m["lowered_functions"] == cnt
                        && m["functions_with_obligations"] == cnt
                        && z0.iter().all(|k| m[*k] == 0)
                        && m["refusals"].as_array().is_some_and(Vec::is_empty),
                    "phase evidence",
                )?;
                if m["rung_hints_state"] == "readable" {
                    let cs = m["rung_winner_counts"].as_object().ok_or_else(|| ev("r"))?;
                    let sum_r = cs
                        .values()
                        .try_fold(0u64, |n, x| n.checked_add(x.as_u64()?));
                    vr(
                        sum_r == Some(tot)
                            && cs.get("smt").map_or(Some(0), Jv::as_u64) == Some(smt),
                        "r",
                    )?;
                    p_smt = add(p_smt, smt)?;
                    if smt == 0 {
                        zsmt.insert(mn.into());
                    }
                } else {
                    vr(smt == 0, "t")?;
                }
            }
        }
        let sps = VERMILION_SOLVER_PROVENANCE_STATUSES;
        vr(
            (!full || ru(sum, "failed_obligations")? == 0)
                && fns == ru(sum, "audited_verified_functions_count")?
                && rset("expected")? == names
                && rset("reported")? == names
                && r_smt == p_smt
                && ru(sum, "total_obligations")? == p_tot
                && ru(sum, "audited_verified_obligations_count")? == p_aud
                && !(pst == sps[1] && (z3 != Some(true) || p_smt == 0))
                && !(pst == sps[0]
                    && (z3.is_some()
                        || p_smt != 0
                        || !r_ok
                        || mods.is_empty()
                        || zsmt.len() != mods.len()))
                && !(pst == sps[2] && (z3.is_some() || p_smt != 0)),
            "failed_obligations",
        )?;
        let out = Self {
            status: st,
            all_target_modules_fully_verified: full,
            z3_used_for_lean_verified_obligations: z3,
            solver_provenance_status: pst,
            zero_smt_discharge_modules: zsmt.into_iter().collect(),
            total_obligations: p_tot,
            passed_obligations: ru(sum, "passed_obligations")?,
            audited_verified_functions: fns,
            audited_verified_obligations: p_aud,
        };
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
