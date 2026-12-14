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
# Emits honest structured JSON (schema `noble-vermilion-core-probe/v3`) requiring exact
# module membership, successful phases and non-empty audited coverage for every requested
# module before `all_target_modules_fully_verified` can be true. Solver provenance is
# measured from `vrml_check`'s per-obligation winning-rung sidecar: an `smt` discharge is
# reported as `z3_used=true`; otherwise it is explicitly `null` (unknown), NEVER inferred
# `false`. ZERO fake passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

EXPECTED_VERMILION_REV="e73578c7cc307cfd333f506ac2b0ab063e3bdd3a"
ALLOW_UNPINNED_VERMILION=0
VERMILION_ROOT_ARG="${VERMILION_ROOT:-${VERMILION_HOME:-}}"
MODULES_CSV="wx_hotswap_core,admission_core,linked_window_core,npkg_header_core,extent_math,interval_math,elf64_loader,ca_fs,cap_arena,linear_ring,mesh_proto,sip_loader"
ALL_CORE_MODULES_CSV="wx_hotswap_core,admission_core,linked_window_core,npkg_header_core,extent_math,interval_math,elf64_loader,ca_fs,cap_arena,linear_ring,mesh_proto,pvh_pt_audit,sip_loader"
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
            mkdir -p "${MOD_DIR}/gen" "${MOD_DIR}/work/generated"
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
                        --generated-root work/generated "${MOD_IR}" \
                        >"${MOD_GEN_LOG}" 2>&1
                )
                MOD_GEN_EXIT=$?
            fi

            MANIFEST_REL="work/generated/${mod}.json"
            if [[ -f "${MOD_DIR}/${MANIFEST_REL}" ]]; then
                cp "${MOD_DIR}/${MANIFEST_REL}" "${MOD_DIR}/gen/${mod}.json"
            elif [[ -f "${MOD_DIR}/gen/${mod}.json" ]]; then
                MANIFEST_REL="gen/${mod}.json"
            fi
            MANIFEST="${MOD_DIR}/${MANIFEST_REL}"
            if [[ "${MOD_GEN_EXIT}" == "0" && -f "${MANIFEST}" ]]; then
                (
                    cd "${MOD_DIR}"
                    "${VERMILION_INSTALLED_HOME}/bin/vrml_check" \
                        "${MANIFEST_REL}" \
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
                            "${MANIFEST_REL}" --failures "${MOD_CHK_JSON}" \
                            >"${MOD_SYNC_LOG}" 2>&1 &&
                        "${VERMILION_INSTALLED_HOME}/bin/vrml_check" \
                            "${MANIFEST_REL}" --twin-check "${ONLY_ARGS[@]}" \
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

"${PYTHON_BIN}" "${SCRIPT_DIR}/lib/vermilion_core_report.py" \
    --repo-root "${REPO_ROOT}" \
    --results-dir "${RESULTS_DIR}" \
    --modules "${MODULES_CSV}" \
    --toolchain-ready "${TOOLCHAIN_READY}" \
    --layout "${DISCOVERED_LAYOUT}" \
    --frontend-exit "${FRONTEND_EXIT}" \
    --whole-lowering-exit "${WHOLE_LOWERING_EXIT}" \
    --whole-ir "${WHOLE_IR_PATH}" \
    --expected-vermilion-rev "${EXPECTED_VERMILION_REV}" \
    --observed-vermilion-rev "${OBSERVED_VERMILION_REV}" \
    --revision-verified "${VERMILION_REV_VERIFIED}" \
    --allow-unpinned-vermilion "${ALLOW_UNPINNED_VERMILION}" \
    --rung-budget "${RUNG_BUDGET}" \
    --saturate-budget "${SATURATE_BUDGET}" \
    --smt-budget "${SMT_BUDGET}" \
    --smt-timeout "${SMT_TIMEOUT}"
