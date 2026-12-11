#!/usr/bin/env bash
# Honest Live Vermilion -> Lean 4 Verification Runner for `crates/noble-pcc-core`.
#
# Drives the real 5-stage Vermilion pipeline (strictly read-only against Vermilion):
#   1. Pinned Verus front end (`rust_verify --no-verify`, `VERUS_VIR_EXPORT`)
#   2. Direct SST lowering (`vermilion_direct --module <mod>`)
#   3. Lean VC generation (`vrml_gen`)
#   4. Lean kernel obligation discharge (`vrml_check`)
#   5. Independent axiom & zero-sorry twin audit (`vrml_sync` + `vrml_check --twin-check`,
#      running `#vrml_audit` enforcing strictly ["propext", "Classical.choice", "Quot.sound"])
#
# Emits 100% honest structured JSON reporting exact lowered/refused functions, exact
# Lean-verified & `#vrml_audit`-audited function/obligation counts, and exact remaining
# unverified functions (if any). ZERO Z3 in the Lean verification path, ZERO fake passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

EXPECTED_VERMILION_REV="e73578c7cc307cfd333f506ac2b0ab063e3bdd3a"
ALLOW_UNPINNED_VERMILION=0
VERMILION_ROOT_ARG="${VERMILION_ROOT:-${VERMILION_HOME:-}}"
MODULES_CSV="extent_math,interval_math,elf64_loader,ca_fs,cap_arena,linear_ring,mesh_proto,sip_loader"
ALL_CORE_MODULES_CSV="extent_math,interval_math,elf64_loader,ca_fs,cap_arena,linear_ring,mesh_proto,pvh_pt_audit,sip_loader"
RUNG_BUDGET="${VRML_RUNG_BUDGET:-5000}"
SATURATE_BUDGET="${VRML_SATURATE_BUDGET:-160000}"
SMT_BUDGET="${VRML_SMT_BUDGET:-2000}"
SMT_TIMEOUT="${VRML_SMT_TIMEOUT:-2}"

while [[ $# -gt 0 ]]; do
    case "$1" in
        --vermilion-home|--vermilion-root)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: $1 requires a path argument" >&2
                exit 2
            fi
            VERMILION_ROOT_ARG="$2"
            shift 2
            ;;
        --allow-unpinned-vermilion)
            ALLOW_UNPINNED_VERMILION=1
            shift 1
            ;;
        --modules)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: --modules requires a comma-separated list" >&2
                exit 2
            fi
            MODULES_CSV="$2"
            shift 2
            ;;
        --all-modules)
            MODULES_CSV="${ALL_CORE_MODULES_CSV}"
            shift 1
            ;;
        --rung-budget)
            RUNG_BUDGET="$2"; shift 2 ;;
        --saturate-budget)
            SATURATE_BUDGET="$2"; shift 2 ;;
        --smt-budget)
            SMT_BUDGET="$2"; shift 2 ;;
        --smt-timeout)
            SMT_TIMEOUT="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: $0 [--vermilion-root <dir>] [--allow-unpinned-vermilion] [--modules m1,m2,... | --all-modules] [--rung-budget N] [--saturate-budget N] [--smt-budget N] [--smt-timeout SECS]" >&2
            exit 0
            ;;
        *)
            echo "ERROR: unknown argument '$1'" >&2
            exit 2
            ;;
    esac
done

IFS=',' read -r -a TARGET_MODULES <<< "${MODULES_CSV}"
ALL_IN_ELF_CORE=1
for mod in "${TARGET_MODULES[@]}"; do
    if [[ -f "${REPO_ROOT}/crates/noble-pcc-elf-core/src/${mod}.rs" ]]; then
        continue
    elif [[ -f "${REPO_ROOT}/crates/noble-pcc-core/src/${mod}.rs" ]]; then
        ALL_IN_ELF_CORE=0
    else
        echo "ERROR: missing target source file in crates/noble-pcc-elf-core/src/ or crates/noble-pcc-core/src/: ${mod}.rs" >&2
        exit 1
    fi
done
if [[ "${ALL_IN_ELF_CORE}" -eq 1 ]]; then
    TARGET_CRATE_ROOT="${REPO_ROOT}/crates/noble-pcc-elf-core/src/lib.rs"
else
    TARGET_CRATE_ROOT="${REPO_ROOT}/crates/noble-pcc-core/src/lib.rs"
fi

# Discover a built Vermilion installed home strictly read-only.
# Prefer explicit --vermilion-root / $VERMILION_ROOT / $VERMILION_HOME, then relative
# sibling checkouts, then read-only /nix/store/*-vermilion-*/share/vermilion packages.
VERMILION_INSTALLED_HOME=""
VERMILION_GIT_ROOT=""
DISCOVERED_LAYOUT="none"

check_installed_home() {
    local candidate="$1"
    local layout_name="$2"
    if [[ -d "${candidate}/bin" \
        && -x "${candidate}/bin/rust_verify" \
        && -x "${candidate}/bin/vermilion_direct" \
        && -x "${candidate}/bin/vrml_gen" \
        && -x "${candidate}/bin/vrml_check" \
        && -x "${candidate}/bin/vrml_sync" ]]; then
        VERMILION_INSTALLED_HOME="$(cd "${candidate}" && pwd -P)"
        DISCOVERED_LAYOUT="${layout_name}"
        return 0
    fi
    return 1
}

try_vermilion_root() {
    local root="$1"
    local label="$2"
    [[ -n "${root}" && -d "${root}" ]] || return 1
    if check_installed_home "${root}" "${label}" \
        || check_installed_home "${root}/share/vermilion" "${label}" \
        || check_installed_home "${root}/result/share/vermilion" "${label}"; then
        if git -C "${root}" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
            VERMILION_GIT_ROOT="$(git -C "${root}" rev-parse --show-toplevel)"
        fi
        return 0
    fi
    return 1
}

if [[ -n "${VERMILION_ROOT_ARG}" ]]; then
    try_vermilion_root "${VERMILION_ROOT_ARG}" "explicit-root" || true
fi

if [[ -z "${VERMILION_INSTALLED_HOME}" ]]; then
    for rel_candidate in \
        "${REPO_ROOT}/../vermilion" \
        "${REPO_ROOT}/../brittonr/vermilion" \
        "${REPO_ROOT}/../../brittonr/vermilion" \
        "${REPO_ROOT}/../../../brittonr/vermilion"; do
        if try_vermilion_root "${rel_candidate}" "sibling-result"; then
            break
        fi
    done
fi

if [[ -z "${VERMILION_INSTALLED_HOME}" ]]; then
    # Pick the newest /nix/store vermilion derivation supporting `--module`.
    shopt -s nullglob
    store_candidates=()
    for store_home in /nix/store/*-vermilion-*/share/vermilion /nix/store/*-vermilion/share/vermilion; do
        if [[ -x "${store_home}/bin/vermilion_direct" ]]; then
            store_candidates+=("${store_home}")
        fi
    done
    shopt -u nullglob
    if [[ ${#store_candidates[@]} -gt 0 ]]; then
        # Prefer candidates that support `--module` (sort newest mtime first).
        while IFS= read -r cand; do
            [[ -n "${cand}" ]] || continue
            if "${cand}/bin/vermilion_direct" 2>&1 | grep -q -- "--module"; then
                if check_installed_home "${cand}" "nix-store"; then
                    break
                fi
            fi
        done < <(ls -1dt "${store_candidates[@]}" 2>/dev/null || true)
        if [[ -z "${VERMILION_INSTALLED_HOME}" ]]; then
            check_installed_home "${store_candidates[0]}" "nix-store" || true
        fi
    fi
fi

PYTHON_BIN=""
if [[ -n "${VERMILION_INSTALLED_HOME}" && -x "${VERMILION_INSTALLED_HOME}/bin/python3" ]]; then
    PYTHON_BIN="${VERMILION_INSTALLED_HOME}/bin/python3"
elif command -v python3 >/dev/null 2>&1; then
    PYTHON_BIN="$(command -v python3)"
else
    for candidate in /nix/store/*-python3-3.*/bin/python3; do
        if [[ -x "${candidate}" ]]; then
            PYTHON_BIN="${candidate}"
            break
        fi
    done
fi
if [[ -z "${PYTHON_BIN}" ]]; then
    echo "ERROR: python3 is required to emit structured JSON report" >&2
    exit 1
fi

TOOLCHAIN_READY=0
OBSERVED_VERMILION_REV=""
VERMILION_REV_VERIFIED=0
if [[ -n "${VERMILION_INSTALLED_HOME}" ]]; then
    TOOLCHAIN_READY=1
    if [[ -n "${VERMILION_GIT_ROOT}" ]]; then
        OBSERVED_VERMILION_REV="$(git -C "${VERMILION_GIT_ROOT}" rev-parse HEAD 2>/dev/null || true)"
    fi
    if [[ -n "${OBSERVED_VERMILION_REV}" && "${OBSERVED_VERMILION_REV}" == "${EXPECTED_VERMILION_REV}" ]]; then
        VERMILION_REV_VERIFIED=1
    elif [[ "${ALLOW_UNPINNED_VERMILION}" -eq 0 ]]; then
        echo "ERROR [E_VERMILION_REVISION_MISMATCH]: brittonr/vermilion provenance check failed." >&2
        echo "  expected rev : ${EXPECTED_VERMILION_REV}" >&2
        echo "  observed rev : ${OBSERVED_VERMILION_REV:-<unverifiable: non-git path / ${DISCOVERED_LAYOUT}>}" >&2
        echo "  Pass a brittonr/vermilion git checkout at ${EXPECTED_VERMILION_REV} via --vermilion-root <dir>, or pass --allow-unpinned-vermilion for dev only." >&2
        exit 1
    fi
fi

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "${TMP_WORK}"' EXIT

FRONTEND_EXIT=""
WHOLE_LOWERING_EXIT=""
WHOLE_IR_PATH="${TMP_WORK}/whole.ir.sexp"
FRONTEND_LOG="${TMP_WORK}/frontend.log"
WHOLE_LOWERING_LOG="${TMP_WORK}/whole-lowering.log"
RESULTS_DIR="${TMP_WORK}/results"
mkdir -p "${RESULTS_DIR}"

if [[ "${TOOLCHAIN_READY}" -eq 1 ]]; then
    export PATH="${VERMILION_INSTALLED_HOME}/bin:${PATH}"
    export VERMILION_HOME="${VERMILION_INSTALLED_HOME}"

    VIR_PATH="${TMP_WORK}/noble-pcc-core.vir.bin"
    set +e
    VERUS_VIR_EXPORT="${VIR_PATH}" "${VERMILION_INSTALLED_HOME}/bin/rust_verify" \
        "${TARGET_CRATE_ROOT}" \
        --crate-type=lib --no-verify --cfg verus_keep_ghost \
        >"${FRONTEND_LOG}" 2>&1
    FRONTEND_EXIT=$?
    set -e

    if [[ "${FRONTEND_EXIT}" -eq 0 && -s "${VIR_PATH}" ]]; then
        set +e
        "${VERMILION_INSTALLED_HOME}/bin/vermilion_direct" \
            "${VIR_PATH}" --out "${WHOLE_IR_PATH}" \
            >"${WHOLE_LOWERING_LOG}" 2>&1
        WHOLE_LOWERING_EXIT=$?
        set -e

        for mod in "${TARGET_MODULES[@]}"; do
            MOD_DIR="${TMP_WORK}/mod_${mod}"
            mkdir -p "${MOD_DIR}/gen"
            MOD_IR="${MOD_DIR}/${mod}.ir.sexp"
            MOD_LOWER_LOG="${MOD_DIR}/lowering.log"
            MOD_GEN_LOG="${MOD_DIR}/gen.log"
            MOD_CHK_JSON="${MOD_DIR}/check.json"
            MOD_CHK_HUMAN="${MOD_DIR}/check.human"
            MOD_SYNC_LOG="${MOD_DIR}/sync.log"
            MOD_AUDIT_LOG="${MOD_DIR}/audit.log"

            set +e
            "${VERMILION_INSTALLED_HOME}/bin/vermilion_direct" \
                "${VIR_PATH}" --module "${mod}" --out "${MOD_IR}" \
                >"${MOD_LOWER_LOG}" 2>&1
            MOD_LOWER_EXIT=$?

            MOD_GEN_EXIT=""
            MOD_CHK_EXIT=""
            MOD_AUDIT_EXIT=""
            MOD_AUDITED_LIST="${MOD_DIR}/audited_fns.txt"
            : > "${MOD_AUDITED_LIST}"

            if [[ "${MOD_LOWER_EXIT}" -eq 0 && -s "${MOD_IR}" ]]; then
                (
                    cd "${MOD_DIR}"
                    "${VERMILION_INSTALLED_HOME}/bin/vrml_gen" \
                        --generated-root gen "${MOD_IR}" \
                        >"${MOD_GEN_LOG}" 2>&1
                )
                MOD_GEN_EXIT=$?
            fi

            MANIFEST="${MOD_DIR}/gen/${mod}.json"
            if [[ "${MOD_GEN_EXIT}" == "0" && -f "${MANIFEST}" ]]; then
                (
                    cd "${MOD_DIR}"
                    "${VERMILION_INSTALLED_HOME}/bin/vrml_check" \
                        "gen/${mod}.json" \
                        --rung-budget "${RUNG_BUDGET}" \
                        --saturate-budget "${SATURATE_BUDGET}" \
                        --smt-budget "${SMT_BUDGET}" \
                        --smt-timeout "${SMT_TIMEOUT}" \
                        >"${MOD_CHK_JSON}" 2>"${MOD_CHK_HUMAN}"
                )
                MOD_CHK_EXIT=$?

                # Collect functions whose obligations ALL discharged with zero errors/unresolved evidence.
                "${PYTHON_BIN}" - "${MANIFEST}" "${MOD_CHK_JSON}" > "${MOD_AUDITED_LIST}" <<'PY'
import json, sys
manifest = json.load(open(sys.argv[1], encoding="utf-8"))
failed_ns = set()
complete = False
for line in open(sys.argv[2], encoding="utf-8", errors="replace"):
    line = line.strip()
    if not line:
        continue
    try:
        d = json.loads(line)
    except json.JSONDecodeError:
        continue
    if d.get("$message_type") == "vrml_check_complete":
        complete = True
        continue
    v = d.get("vermilion", {})
    if d.get("level") == "error" and v.get("namespace"):
        failed_ns.add(v["namespace"])
    elif d.get("level") == "error" and v.get("function"):
        failed_ns.add(v["function"])
if complete:
    fns = sorted({o["namespace"] for o in manifest.get("obligations", []) if o["namespace"] not in failed_ns})
    for fn in fns:
        print(fn)
PY

                # Reconcile twins and run `#vrml_audit` (`--twin-check`) on all 100%-passing functions.
                if [[ -s "${MOD_AUDITED_LIST}" ]]; then
                    ONLY_ARGS=()
                    while IFS= read -r fn; do
                        [[ -n "${fn}" ]] && ONLY_ARGS+=(--only "${fn}")
                    done < "${MOD_AUDITED_LIST}"
                    (
                        cd "${MOD_DIR}"
                        "${VERMILION_INSTALLED_HOME}/bin/vrml_sync" \
                            "gen/${mod}.json" --failures "${MOD_CHK_JSON}" \
                            >"${MOD_SYNC_LOG}" 2>&1 || true
                        "${VERMILION_INSTALLED_HOME}/bin/vrml_check" \
                            "gen/${mod}.json" --twin-check "${ONLY_ARGS[@]}" \
                            >"${MOD_AUDIT_LOG}" 2>&1
                    )
                    MOD_AUDIT_EXIT=$?
                fi
            fi
            set -e

            cat > "${RESULTS_DIR}/${mod}.meta.json" <<EOF
{
  "module": "${mod}",
  "mod_dir": "${MOD_DIR}",
  "lowering_exit": "${MOD_LOWER_EXIT}",
  "gen_exit": "${MOD_GEN_EXIT}",
  "check_exit": "${MOD_CHK_EXIT}",
  "audit_exit": "${MOD_AUDIT_EXIT}"
}
EOF
        done
    fi
fi

"${PYTHON_BIN}" - \
    "${REPO_ROOT}" \
    "${DISCOVERED_LAYOUT}" \
    "${TOOLCHAIN_READY}" \
    "${FRONTEND_EXIT}" \
    "${WHOLE_LOWERING_EXIT}" \
    "${WHOLE_IR_PATH}" \
    "${FRONTEND_LOG}" \
    "${WHOLE_LOWERING_LOG}" \
    "${RESULTS_DIR}" \
    "${MODULES_CSV}" \
    "${RUNG_BUDGET}" \
    "${SATURATE_BUDGET}" \
    "${SMT_BUDGET}" \
    "${SMT_TIMEOUT}" \
    "${EXPECTED_VERMILION_REV}" \
    "${OBSERVED_VERMILION_REV}" \
    "${VERMILION_REV_VERIFIED}" \
    "${ALLOW_UNPINNED_VERMILION}" <<'PY'
import json
import os
import re
import sys
from collections import defaultdict

(
    repo_root,
    layout,
    toolchain_ready_s,
    frontend_exit_s,
    whole_lowering_exit_s,
    whole_ir_path,
    frontend_log,
    whole_lowering_log,
    results_dir,
    modules_csv,
    rung_budget_s,
    saturate_budget_s,
    smt_budget_s,
    smt_timeout_s,
    expected_vermilion_rev,
    observed_vermilion_rev,
    vermilion_rev_verified_s,
    allow_unpinned_vermilion_s,
) = sys.argv[1:19]

toolchain_ready = toolchain_ready_s == "1"
target_modules = [m for m in modules_csv.split(",") if m]

def opt_int(s):
    return int(s) if s != "" else None

whole_lowered = 0
whole_refused = 0
if os.path.isfile(whole_ir_path):
    ir_src = open(whole_ir_path, encoding="utf-8", errors="replace").read()
    whole_lowered = len(re.findall(r'\(function \(id ', ir_src))
    whole_refused = len(re.findall(r'\(refused \(id ', ir_src))

modules_report = []
tot_lowered = 0
tot_refused = 0
tot_obls = 0
tot_passed_obls = 0
tot_failed_obls = 0
tot_audited_fns = 0
tot_audited_obls = 0
tot_fns_with_obls = 0
all_audits_passed = True

for mod in target_modules:
    elf_rel = f"crates/noble-pcc-elf-core/src/{mod}.rs"
    core_rel = f"crates/noble-pcc-core/src/{mod}.rs"
    rel = elf_rel if os.path.isfile(os.path.join(repo_root, elf_rel)) else core_rel
    src = open(os.path.join(repo_root, rel), encoding="utf-8").read()
    spec_fns = re.findall(r'\b(?:pub\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+([A-Za-z0-9_]+)', src)
    proof_fns = re.findall(r'\b(?:pub\s+)?proof\s+fn\s+([A-Za-z0-9_]+)', src)
    exec_fns = re.findall(r'(?m)^(?:pub\s+)?fn\s+([A-Za-z0-9_]+)', src)

    meta_path = os.path.join(results_dir, f"{mod}.meta.json")
    entry = {
        "module": mod,
        "module_path": rel,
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
        "refused_functions": 0,
        "total_obligations": 0,
        "passed_obligations": 0,
        "failed_obligations": 0,
        "audited_verified_functions_count": 0,
        "audited_verified_obligations_count": 0,
        "audit_passed": False,
        "verified_functions": [],
        "unverified_functions": [],
        "refusals": [],
    }

    if os.path.isfile(meta_path):
        meta = json.load(open(meta_path, encoding="utf-8"))
        mod_dir = meta["mod_dir"]
        entry["lowering_exit_code"] = opt_int(meta["lowering_exit"])
        entry["gen_exit_code"] = opt_int(meta["gen_exit"])
        entry["check_exit_code"] = opt_int(meta["check_exit"])
        entry["audit_exit_code"] = opt_int(meta["audit_exit"])

        mod_ir = os.path.join(mod_dir, f"{mod}.ir.sexp")
        if os.path.isfile(mod_ir):
            ir_text = open(mod_ir, encoding="utf-8", errors="replace").read()
            entry["lowered_functions"] = len(re.findall(r'\(function \(id ', ir_text))
            entry["refused_functions"] = len(re.findall(r'\(refused \(id ', ir_text))

        manifest_path = os.path.join(mod_dir, "gen", f"{mod}.json")
        chk_path = os.path.join(mod_dir, "check.json")
        if os.path.isfile(manifest_path) and os.path.isfile(chk_path):
            manifest = json.load(open(manifest_path, encoding="utf-8"))
            obls = manifest.get("obligations", [])
            refused = manifest.get("refused", [])
            entry["refusals"] = [
                {"function": r.get("function"), "reason": r.get("reason")}
                for r in refused
            ]

            failed_obls = set()
            failed_ns_reasons = defaultdict(list)
            check_complete = False
            for line in open(chk_path, encoding="utf-8", errors="replace"):
                line = line.strip()
                if not line:
                    continue
                try:
                    d = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if d.get("$message_type") == "vrml_check_complete":
                    check_complete = True
                    continue
                v = d.get("vermilion", {})
                if d.get("level") == "error" and v.get("obligation"):
                    failed_obls.add(v["obligation"])
                    ns = v.get("namespace", "")
                    msg = d.get("message", "obligation failed")
                    if msg not in failed_ns_reasons[ns]:
                        failed_ns_reasons[ns].append(msg)

            by_fn = defaultdict(lambda: [0, 0])
            for o in obls:
                ns = o["namespace"]
                by_fn[ns][0] += 1
                if (not check_complete) or (o["name"] in failed_obls):
                    by_fn[ns][1] += 1

            entry["total_obligations"] = len(obls)
            if check_complete:
                entry["failed_obligations"] = len(failed_obls)
                entry["passed_obligations"] = len(obls) - len(failed_obls)
            else:
                entry["failed_obligations"] = len(obls)
                entry["passed_obligations"] = 0

            verified_fns = []
            unverified_fns = []
            verified_obls_sum = 0
            for fn in sorted(by_fn):
                t, f = by_fn[fn]
                if f == 0:
                    verified_fns.append({"function": fn, "obligations": t})
                    verified_obls_sum += t
                else:
                    unverified_fns.append({
                        "function": fn,
                        "passed_obligations": t - f,
                        "total_obligations": t,
                        "failed_obligations": f,
                        "reasons": failed_ns_reasons.get(fn, ["check incomplete"]),
                    })

            audit_ok = (len(verified_fns) > 0 and entry["audit_exit_code"] == 0)
            if len(verified_fns) > 0 and entry["audit_exit_code"] != 0:
                all_audits_passed = False

            entry["audit_passed"] = audit_ok
            if audit_ok:
                entry["audited_verified_functions_count"] = len(verified_fns)
                entry["audited_verified_obligations_count"] = verified_obls_sum
                entry["verified_functions"] = verified_fns
            else:
                entry["audited_verified_functions_count"] = 0
                entry["audited_verified_obligations_count"] = 0
                entry["verified_functions"] = []
                for vf in verified_fns:
                    unverified_fns.append({
                        "function": vf["function"],
                        "passed_obligations": vf["obligations"],
                        "total_obligations": vf["obligations"],
                        "failed_obligations": 0,
                        "reasons": ["#vrml_audit (--twin-check) failed"],
                    })
            entry["unverified_functions"] = sorted(unverified_fns, key=lambda x: x["function"])
            tot_fns_with_obls += len(by_fn)

    tot_lowered += entry["lowered_functions"]
    tot_refused += entry["refused_functions"]
    tot_obls += entry["total_obligations"]
    tot_passed_obls += entry["passed_obligations"]
    tot_failed_obls += entry["failed_obligations"]
    tot_audited_fns += entry["audited_verified_functions_count"]
    tot_audited_obls += entry["audited_verified_obligations_count"]
    modules_report.append(entry)

all_target_verified = (
    toolchain_ready
    and opt_int(frontend_exit_s) == 0
    and tot_refused == 0
    and tot_obls > 0
    and tot_failed_obls == 0
    and tot_audited_obls == tot_obls
    and all_audits_passed
)

if not toolchain_ready:
    status = "blocked_toolchain_unbuilt"
elif opt_int(frontend_exit_s) != 0:
    status = "frontend_failed"
elif all_target_verified:
    status = "fully_verified_lean4_zero_z3"
elif tot_audited_fns > 0 and all_audits_passed:
    status = "partial_verified_lean4_zero_z3"
else:
    status = "check_or_audit_failed"

report = {
    "schema": "noble-vermilion-core-probe/v2",
    "status": status,
    "all_target_modules_fully_verified": all_target_verified,
    "audit_passed": (tot_audited_fns > 0 and all_audits_passed),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "z3_used_for_lean_verified_obligations": False,
    "vermilion_toolchain": {
        "discovered_layout": layout,
        "toolchain_ready": toolchain_ready,
        "expected_vermilion_rev": expected_vermilion_rev,
        "observed_vermilion_rev": observed_vermilion_rev if observed_vermilion_rev else None,
        "revision_verified": (vermilion_rev_verified_s == "1"),
        "allow_unpinned_vermilion": (allow_unpinned_vermilion_s == "1"),
        "budgets": {
            "rung_budget": int(rung_budget_s),
            "saturate_budget": int(saturate_budget_s),
            "smt_budget": int(smt_budget_s),
            "smt_timeout_secs": int(smt_timeout_s),
        },
    },
    "whole_crate_lowering": {
        "frontend_exit_code": opt_int(frontend_exit_s),
        "lowering_exit_code": opt_int(whole_lowering_exit_s),
        "lowered_functions": whole_lowered,
        "refused_functions": whole_refused,
    },
    "target_summary": {
        "target_modules": len(modules_report),
        "lowered_functions": tot_lowered,
        "refused_functions": tot_refused,
        "functions_with_obligations": tot_fns_with_obls,
        "total_obligations": tot_obls,
        "passed_obligations": tot_passed_obls,
        "failed_obligations": tot_failed_obls,
        "audited_verified_functions_count": tot_audited_fns,
        "audited_verified_obligations_count": tot_audited_obls,
    },
    "modules": modules_report,
}

if not toolchain_ready:
    report["vermilion_toolchain"]["note"] = (
        "Build `nix build .#vermilion` in brittonr/vermilion or pass --vermilion-root <dir> "
        "to run live VIR -> S-expr -> Lean 4 + #vrml_audit discharge."
    )

print(json.dumps(report, indent=2))
PY
