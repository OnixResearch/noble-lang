#!/usr/bin/env python3
"""Build the honest noble Vermilion core probe report (schema v3).

The shell runner records raw per-module artefacts (exit codes, lowered IR,
generated manifests, `vrml_check` JSON lines and the ladder's rung-hints
sidecar).  This module only *reports* those artefacts.  It never infers a
verification or solver verdict from an aggregate boolean:

* every requested module must have artefacts, successful phases and non-empty
  audited coverage before `all_target_modules_fully_verified` may be true;
* module membership is compared against the requested roster;
* solver provenance is measured from `vrml_check`'s
  `.vermilion/rung-hints.json` sidecar.  A missing sidecar is reported as
  `unknown`; absence of an `smt` winner is never reported as proof that no
  solver search happened (`z3_used_for_lean_verified_obligations` stays
  `null` unless an `smt` rung actually discharged an audited obligation).
"""

import argparse
import json
import os
import re
import sys
from collections import Counter, defaultdict

SCHEMA_V3 = "noble-vermilion-core-probe/v3"
PROVENANCE_KNOWN_STATUSES = (
    "measured_no_smt_discharge",
    "measured_smt_discharge",
    "unknown",
)
EMPTY_BODY_IR_FN_RE = re.compile(
    r'\(function \(id "[^"]+" \([^)]*\) "([^"]+)"\)'
    r'\s*\(typarams\)\s*\(binders\)\s*\(requires\)\s*\(body\s*\)\)'
)


def declared_const_names(src):
    """Return `const` item names declared in Rust source (excluding comments)."""
    cleaned = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    cleaned = re.sub(r"//[^\n]*", "", cleaned)
    return set(
        re.findall(r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?const\s+([A-Za-z0-9_]+)\s*:", cleaned)
    )


def read_text(path, errors="strict"):
    with open(path, encoding="utf-8", errors=errors) as handle:
        return handle.read()


def load_json(path):
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def opt_int(value):
    if value is None:
        return None
    if isinstance(value, int):
        return value
    text = str(value).strip()
    if text == "":
        return None
    return int(text)


def parse_check_json(path):
    """Return (complete, failed_obligations, failed_ns_reasons)."""
    failed_obls = set()
    failed_ns_reasons = defaultdict(list)
    complete = False
    if not os.path.isfile(path):
        return complete, failed_obls, failed_ns_reasons
    for line in read_text(path, errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            return False, failed_obls, failed_ns_reasons
        if not isinstance(record, dict) or complete:
            return False, failed_obls, failed_ns_reasons
        if record.get("$message_type") == "vrml_check_complete":
            complete = True
            continue
        vermilion = record.get("vermilion", {})
        if record.get("level") == "error":
            if not vermilion.get("obligation"):
                return False, failed_obls, failed_ns_reasons
            failed_obls.add(vermilion["obligation"])
            namespace = vermilion.get("namespace", "")
            message = record.get("message", "obligation failed")
            if message not in failed_ns_reasons[namespace]:
                failed_ns_reasons[namespace].append(message)
    return complete, failed_obls, failed_ns_reasons


def read_rung_hints(mod_dir, obligations):
    """Measure the ladder winning rungs recorded by `vrml_check`.

    Missing or malformed sidecars are `absent`/`invalid`, never an empty
    successful measurement.
    """
    path = os.path.join(mod_dir, ".vermilion", "rung-hints.json")
    if not os.path.isfile(path):
        return {"state": "absent", "counts": {}, "smt_winner_count": 0}
    try:
        data = load_json(path)
    except (json.JSONDecodeError, OSError):
        return {"state": "invalid", "counts": {}, "smt_winner_count": 0}
    if not isinstance(data, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in data.items()
    ):
        return {"state": "invalid", "counts": {}, "smt_winner_count": 0}
    # vrml_check writes a best-effort map keyed by statement_hash for obligations
    # that enter the ladder (obligations closed pre-ladder emit no ladder trace).
    # An empty/partial map cannot witness a negative claim (`state` stays
    # `incomplete`), but any measured in-scope rung counts (especially `smt`)
    # MUST still be surfaced rather than dropped to zero.
    hashes = [o.get("statement_hash") for o in obligations]
    valid_hashes = bool(hashes) and all(isinstance(h, str) and h for h in hashes)
    hash_set = set(hashes) if valid_hashes else set()
    in_scope_counts = Counter(
        rung.strip()
        for h, rung in data.items()
        if h in hash_set and rung.strip()
    )
    if (not valid_hashes
            or set(hashes) != set(data) or len(set(hashes)) != len(hashes)
            or any(not rung.strip() for rung in data.values())):
        return {
            "state": "incomplete",
            "counts": dict(sorted(in_scope_counts.items())),
            "smt_winner_count": in_scope_counts.get("smt", 0),
        }
    counts = Counter(data.values())
    return {
        "state": "readable",
        "counts": dict(sorted(counts.items())),
        "smt_winner_count": counts.get("smt", 0),
    }


def module_entry(repo_root, results_dir, mod):
    elf_rel = f"crates/noble-pcc-elf-core/src/{mod}.rs"
    core_rel = f"crates/noble-pcc-core/src/{mod}.rs"
    rel = elf_rel if os.path.isfile(os.path.join(repo_root, elf_rel)) else core_rel
    src_path = os.path.join(repo_root, rel)
    src = read_text(src_path) if os.path.isfile(src_path) else ""
    spec_fns = re.findall(r"\b(?:pub\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+([A-Za-z0-9_]+)", src)
    proof_fns = re.findall(r"\b(?:pub\s+)?proof\s+fn\s+([A-Za-z0-9_]+)", src)
    exec_fns = re.findall(r"(?m)^(?:pub\s+)?fn\s+([A-Za-z0-9_]+)", src)
    const_names = declared_const_names(src)

    meta_path = os.path.join(results_dir, f"{mod}.meta.json")
    entry = {
        "module": mod,
        "module_path": rel,
        "artifacts_present": os.path.isfile(meta_path),
        "source_counts": {
            "spec_fns": len(spec_fns),
            "proof_fns": len(proof_fns),
            "exec_fns": len(exec_fns),
        },
        "lowering_exit_code": None,
        "gen_exit_code": None,
        "check_exit_code": None,
        "audit_exit_code": None,
        "lowered_functions": 0,
        "zero_obligation_consts": 0,
        "obligation_bearing_functions": 0,
        "refused_functions": 0,
        "total_obligations": 0,
        "passed_obligations": 0,
        "failed_obligations": 0,
        "audited_verified_functions_count": 0,
        "audited_verified_obligations_count": 0,
        "functions_with_obligations": 0,
        "audit_passed": False,
        "check_complete": False,
        "rung_hints_state": "absent",
        "smt_rung_winner_obligations": 0,
        "rung_winner_counts": {},
        "verified_functions": [],
        "unverified_functions": [],
        "refusals": [],
        "coverage_ok": False,
        "coverage_failures": [],
    }

    if not os.path.isfile(meta_path):
        entry["coverage_failures"].append("missing_module_artifacts")
        return entry

    try:
        meta = load_json(meta_path)
        mod_dir = meta["mod_dir"]
    except (OSError, json.JSONDecodeError, KeyError, TypeError):
        entry["coverage_failures"].append("invalid_module_metadata")
        entry["coverage_ok"] = False
        return entry
    if meta.get("module") != mod:
        entry["coverage_failures"].append("module_identity_mismatch")
    entry["lowering_exit_code"] = opt_int(meta.get("lowering_exit"))
    entry["gen_exit_code"] = opt_int(meta.get("gen_exit"))
    entry["check_exit_code"] = opt_int(meta.get("check_exit"))
    entry["audit_exit_code"] = opt_int(meta.get("audit_exit"))

    mod_ir = os.path.join(mod_dir, f"{mod}.ir.sexp")
    if os.path.isfile(mod_ir):
        ir_text = read_text(mod_ir, errors="replace")
        entry["lowered_functions"] = len(re.findall(r"\(function \(id ", ir_text))
        empty_consts = [
            name for name in EMPTY_BODY_IR_FN_RE.findall(ir_text) if name in const_names
        ]
        entry["zero_obligation_consts"] = len(empty_consts)
        entry["obligation_bearing_functions"] = max(
            0, entry["lowered_functions"] - entry["zero_obligation_consts"]
        )
        entry["refused_functions"] = len(re.findall(r"\(refused \(id ", ir_text))

    manifest_path = os.path.join(mod_dir, "gen", f"{mod}.json")
    check_path = os.path.join(mod_dir, "check.json")
    obligations = []
    if os.path.isfile(manifest_path) and os.path.isfile(check_path):
        manifest = load_json(manifest_path)
        obligations = manifest.get("obligations", [])
        refused = manifest.get("refused", [])
        entry["refusals"] = [
            {"function": r.get("function"), "reason": r.get("reason")}
            for r in refused
        ]

        check_complete, failed_obls, failed_ns_reasons = parse_check_json(check_path)
        names = {o["name"] for o in obligations}
        if (not failed_obls.issubset(names) or len(names) != len(obligations)
                or any(not isinstance(n, str) or not n.strip() for n in names)):
            check_complete = False
        entry["check_complete"] = check_complete

        by_fn = defaultdict(lambda: [0, 0])
        for obligation in obligations:
            namespace = obligation["namespace"]
            by_fn[namespace][0] += 1
            if (not check_complete) or (obligation["name"] in failed_obls):
                by_fn[namespace][1] += 1

        entry["total_obligations"] = len(obligations)
        entry["functions_with_obligations"] = len(by_fn)
        if check_complete:
            entry["failed_obligations"] = len(failed_obls)
            entry["passed_obligations"] = len(obligations) - len(failed_obls)
        else:
            entry["failed_obligations"] = len(obligations)
            entry["passed_obligations"] = 0

        verified_fns = []
        unverified_fns = []
        verified_obls_sum = 0
        for fn in sorted(by_fn):
            total, failed = by_fn[fn]
            if failed == 0:
                verified_fns.append({"function": fn, "obligations": total})
                verified_obls_sum += total
            else:
                unverified_fns.append(
                    {
                        "function": fn,
                        "passed_obligations": total - failed,
                        "total_obligations": total,
                        "failed_obligations": failed,
                        "reasons": failed_ns_reasons.get(fn, ["check incomplete"]),
                    }
                )

        audit_ok = len(verified_fns) > 0 and entry["audit_exit_code"] == 0
        entry["audit_passed"] = audit_ok
        if audit_ok:
            entry["audited_verified_functions_count"] = len(verified_fns)
            entry["audited_verified_obligations_count"] = verified_obls_sum
            entry["verified_functions"] = verified_fns
        else:
            for verified in verified_fns:
                unverified_fns.append(
                    {
                        "function": verified["function"],
                        "passed_obligations": verified["obligations"],
                        "total_obligations": verified["obligations"],
                        "failed_obligations": 0,
                        "reasons": ["#vrml_audit (--twin-check) failed"],
                    }
                )
        entry["unverified_functions"] = sorted(unverified_fns, key=lambda x: x["function"])

    hints = read_rung_hints(mod_dir, obligations)
    entry["rung_hints_state"] = hints["state"]
    entry["smt_rung_winner_obligations"] = hints["smt_winner_count"]
    entry["rung_winner_counts"] = hints["counts"]

    failures = entry["coverage_failures"]
    if entry["lowering_exit_code"] != 0:
        failures.append("lowering_failed")
    if entry["lowered_functions"] == 0:
        failures.append("no_lowered_functions")
    if entry["gen_exit_code"] != 0:
        failures.append("vc_generation_failed")
    if entry["check_exit_code"] != 0:
        failures.append("kernel_check_failed")
    if not entry["check_complete"]:
        failures.append("kernel_check_incomplete")
    if entry["audit_exit_code"] != 0:
        failures.append("twin_audit_failed")
    if entry["total_obligations"] == 0:
        failures.append("empty_obligation_coverage")
    if entry["failed_obligations"] > 0:
        failures.append("failed_obligations")
    if entry["audited_verified_functions_count"] == 0:
        failures.append("no_audited_functions")
    if entry["obligation_bearing_functions"] != entry["functions_with_obligations"]:
        failures.append("incomplete_function_coverage")
    if entry["audited_verified_obligations_count"] != entry["total_obligations"]:
        failures.append("unaudited_obligations")
    if entry["refused_functions"] > 0 or entry["refusals"]:
        failures.append("refused_functions")
    entry["coverage_ok"] = not failures
    return entry


def build_report(
    repo_root,
    results_dir,
    target_modules,
    *,
    toolchain,
    frontend_exit,
    whole_lowering_exit,
    whole_ir_path,
):
    target_modules = [m for m in target_modules if m]
    entries = [module_entry(repo_root, results_dir, mod) for mod in target_modules]

    reported = [e["module"] for e in entries if e["artifacts_present"]]
    missing = [m for m in target_modules if m not in reported]
    unexpected = sorted(
        name[: -len(".meta.json")]
        for name in os.listdir(results_dir)
        if name.endswith(".meta.json")
        and name[: -len(".meta.json")] not in target_modules
    )
    duplicates = sorted({m for m in target_modules if target_modules.count(m) > 1})
    roster_complete = not missing and not unexpected and not duplicates

    whole_lowered = 0
    whole_refused = 0
    if os.path.isfile(whole_ir_path):
        ir_src = read_text(whole_ir_path, errors="replace")
        whole_lowered = len(re.findall(r"\(function \(id ", ir_src))
        whole_refused = len(re.findall(r"\(refused \(id ", ir_src))

    coverage_modules = [e["module"] for e in entries if e["coverage_ok"]]
    failed_modules = [e["module"] for e in entries if not e["coverage_ok"]]
    measured_modules = [
        e["module"] for e in entries if e["coverage_ok"] and e["rung_hints_state"] == "readable"
    ]
    unmeasured_modules = [
        e["module"] for e in entries if e["coverage_ok"] and e["rung_hints_state"] != "readable"
    ]
    smt_winners = sum(e["smt_rung_winner_obligations"] for e in entries if e["coverage_ok"])
    rung_counts = Counter()
    for entry in entries:
        if entry["coverage_ok"]:
            rung_counts.update(entry["rung_winner_counts"])

    if smt_winners > 0:
        provenance_status = "measured_smt_discharge"
        z3_used = True
    elif (
        roster_complete and coverage_modules
        and len(coverage_modules) == len(entries)
        and not unmeasured_modules
        and measured_modules
    ):
        provenance_status = "measured_no_smt_discharge"
        z3_used = None
    else:
        provenance_status = "unknown"
        z3_used = None

    total_obligations = sum(e["total_obligations"] for e in entries)
    passed_obligations = sum(e["passed_obligations"] for e in entries)
    failed_obligations = sum(e["failed_obligations"] for e in entries)
    audited_functions = sum(e["audited_verified_functions_count"] for e in entries)
    audited_obligations = sum(e["audited_verified_obligations_count"] for e in entries)

    frontend_ok = frontend_exit == 0
    whole_ok = whole_lowering_exit == 0 and whole_lowered > 0 and whole_refused == 0
    all_modules_ok = bool(entries) and not failed_modules
    all_target_verified = bool(
        toolchain.get("ready")
        and frontend_ok
        and whole_ok
        and roster_complete
        and all_modules_ok
        and total_obligations > 0
        and failed_obligations == 0
        and audited_obligations == total_obligations
        and all(e["audit_passed"] for e in entries)
    )

    if not toolchain.get("ready"):
        status = "blocked_toolchain_unbuilt"
    elif not frontend_ok:
        status = "frontend_failed"
    elif not roster_complete:
        status = "module_roster_mismatch"
    elif not whole_ok:
        status = "whole_crate_lowering_failed"
    elif not all_modules_ok:
        status = "module_coverage_failed"
    elif all_target_verified:
        status = "fully_verified_lean4_kernel_checked"
    elif audited_functions > 0 and all(e["audit_passed"] for e in entries):
        status = "partial_verified_lean4_kernel_checked"
    else:
        status = "check_or_audit_failed"

    return {
        "schema": SCHEMA_V3,
        "status": status,
        "all_target_modules_fully_verified": all_target_verified,
        "module_roster": {
            "expected": target_modules,
            "reported": reported,
            "missing": missing,
            "unexpected": unexpected,
            "duplicates": duplicates,
            "complete": roster_complete,
        },
        "audit_passed": audited_functions > 0 and all(e["audit_passed"] for e in entries),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        # Legacy key retained for consumers that still read it.  `true` is a
        # measured observation (an `smt` rung discharged an audited
        # obligation); `null` means unknown.  It is never `false`: absence of
        # an smt *winner* does not prove no solver search ran.
        "z3_used_for_lean_verified_obligations": z3_used,
        "lean_verified_obligation_solver_provenance": {
            "status": provenance_status,
            "allowed_statuses": list(PROVENANCE_KNOWN_STATUSES),
            "measurement": "vermilion.vrml_check.rung_hints",
            "measurement_path": ".vermilion/rung-hints.json",
            "smt_rung_winner_obligations": smt_winners,
            "rung_winner_counts": dict(sorted(rung_counts.items())),
            "modules_measured": measured_modules,
            "modules_unmeasured": unmeasured_modules,
            "limitations": (
                "vrml_check records only the rung that discharged each verified "
                "obligation. A non-winning smt attempt is not observed, so this "
                "report never claims that Z3/cvc5 was unused; `smt (trust := false)` "
                "proofs are kernel-rechecked and no solver-trust claim is made."
            ),
        },
        "vermilion_toolchain": {
            "discovered_layout": toolchain.get("layout"),
            "toolchain_ready": bool(toolchain.get("ready")),
            "expected_vermilion_rev": toolchain.get("expected_rev"),
            "observed_vermilion_rev": toolchain.get("observed_rev") or None,
            "revision_verified": bool(toolchain.get("revision_verified")),
            "allow_unpinned_vermilion": bool(toolchain.get("allow_unpinned")),
            "budgets": toolchain.get("budgets", {}),
        },
        "whole_crate_lowering": {
            "frontend_exit_code": frontend_exit,
            "lowering_exit_code": whole_lowering_exit,
            "lowered_functions": whole_lowered,
            "refused_functions": whole_refused,
        },
        "target_summary": {
            "target_modules": len(entries),
            "modules_coverage_ok": len(coverage_modules),
            "modules_coverage_failed": len(failed_modules),
            "lowered_functions": sum(e["lowered_functions"] for e in entries),
            "zero_obligation_consts": sum(e["zero_obligation_consts"] for e in entries),
            "obligation_bearing_functions": sum(
                e["obligation_bearing_functions"] for e in entries
            ),
            "refused_functions": sum(e["refused_functions"] for e in entries),
            "functions_with_obligations": sum(
                e["functions_with_obligations"] for e in entries
            ),
            "total_obligations": total_obligations,
            "passed_obligations": passed_obligations,
            "failed_obligations": failed_obligations,
            "audited_verified_functions_count": audited_functions,
            "audited_verified_obligations_count": audited_obligations,
        },
        "modules": entries,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", required=True)
    parser.add_argument("--results-dir", required=True)
    parser.add_argument("--modules", required=True)
    parser.add_argument("--toolchain-ready", default="0")
    parser.add_argument("--layout", default="none")
    parser.add_argument("--frontend-exit", default="")
    parser.add_argument("--whole-lowering-exit", default="")
    parser.add_argument("--whole-ir", required=True)
    parser.add_argument("--expected-vermilion-rev", default="")
    parser.add_argument("--observed-vermilion-rev", default="")
    parser.add_argument("--revision-verified", default="0")
    parser.add_argument("--allow-unpinned-vermilion", default="0")
    parser.add_argument("--rung-budget", default="0")
    parser.add_argument("--saturate-budget", default="0")
    parser.add_argument("--smt-budget", default="0")
    parser.add_argument("--smt-timeout", default="0")
    args = parser.parse_args(argv)

    toolchain = {
        "ready": args.toolchain_ready == "1",
        "layout": args.layout,
        "expected_rev": args.expected_vermilion_rev,
        "observed_rev": args.observed_vermilion_rev,
        "revision_verified": args.revision_verified == "1",
        "allow_unpinned": args.allow_unpinned_vermilion == "1",
        "budgets": {
            "rung_budget": int(args.rung_budget),
            "saturate_budget": int(args.saturate_budget),
            "smt_budget": int(args.smt_budget),
            "smt_timeout_secs": int(args.smt_timeout),
        },
    }
    report = build_report(
        args.repo_root,
        args.results_dir,
        args.modules.split(","),
        toolchain=toolchain,
        frontend_exit=opt_int(args.frontend_exit),
        whole_lowering_exit=opt_int(args.whole_lowering_exit),
        whole_ir_path=args.whole_ir,
    )
    if not toolchain["ready"]:
        report["vermilion_toolchain"]["note"] = (
            "Build `nix build .#vermilion` in brittonr/vermilion or pass "
            "--vermilion-root <dir> to run live VIR -> S-expr -> Lean 4 + #vrml_audit discharge."
        )
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
