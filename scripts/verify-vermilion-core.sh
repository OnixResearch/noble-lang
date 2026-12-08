#!/usr/bin/env bash
# Honest Vermilion Core Verification Probe for `crates/noble-pcc-core`.
#
# Checks whether `crates/noble-pcc-core/src/{interval_math,extent_math,elf64_loader}.rs`
# can be ingested by Vermilion's local toolchain (strictly read-only against Vermilion),
# runs the real pipeline if built/available, and prints a structured JSON report of
# verified obligations vs exact toolchain/fragment gaps — ZERO workarounds, ZERO fake passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
VERMILION_HOME="${VERMILION_HOME:-/home/brittonr/git/brittonr/vermilion}"

while [[ $# -gt 0 ]]; do
    case "$1" in
        --vermilion-home)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: --vermilion-home requires a path argument" >&2
                exit 2
            fi
            VERMILION_HOME="$2"
            shift 2
            ;;
        -h|--help)
            echo "Usage: $0 [--vermilion-home <dir>]" >&2
            exit 0
            ;;
        *)
            echo "ERROR: unknown argument '$1'" >&2
            exit 2
            ;;
    esac
done

PYTHON_BIN=""
if command -v python3 >/dev/null 2>&1; then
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

TARGETS=(
    "crates/noble-pcc-core/src/interval_math.rs"
    "crates/noble-pcc-core/src/extent_math.rs"
    "crates/noble-pcc-core/src/elf64_loader.rs"
)

for rel in "${TARGETS[@]}"; do
    if [[ ! -f "${REPO_ROOT}/${rel}" ]]; then
        echo "ERROR: missing target source file: ${REPO_ROOT}/${rel}" >&2
        exit 1
    fi
done

# Discover built Vermilion toolchain binaries strictly read-only (NEVER builds or mutates VERMILION_HOME).
VERUS_FORK_BIN=""
VERMILION_DIRECT_BIN=""
VRML_GEN_BIN=""
VRML_CHECK_BIN=""
DISCOVERED_LAYOUT="none"

if [[ -d "${VERMILION_HOME}/bin" ]]; then
    DISCOVERED_LAYOUT="installed-home"
    [[ -x "${VERMILION_HOME}/bin/rust_verify" ]] && VERUS_FORK_BIN="${VERMILION_HOME}/bin/rust_verify"
    [[ -x "${VERMILION_HOME}/bin/vermilion_direct" ]] && VERMILION_DIRECT_BIN="${VERMILION_HOME}/bin/vermilion_direct"
    [[ -x "${VERMILION_HOME}/bin/vrml_gen" ]] && VRML_GEN_BIN="${VERMILION_HOME}/bin/vrml_gen"
    [[ -x "${VERMILION_HOME}/bin/vrml_check" ]] && VRML_CHECK_BIN="${VERMILION_HOME}/bin/vrml_check"
elif [[ -d "${VERMILION_HOME}" ]]; then
    DISCOVERED_LAYOUT="source-checkout"
    [[ -x "${VERMILION_HOME}/.verus-checkout/source/target-verus/release/rust_verify" ]] && \
        VERUS_FORK_BIN="${VERMILION_HOME}/.verus-checkout/source/target-verus/release/rust_verify"
    [[ -x "${VERMILION_HOME}/crates/vermilion_direct/target/release/vermilion_direct" ]] && \
        VERMILION_DIRECT_BIN="${VERMILION_HOME}/crates/vermilion_direct/target/release/vermilion_direct"
    [[ -x "${VERMILION_HOME}/.lake/build/bin/vrml_gen" ]] && \
        VRML_GEN_BIN="${VERMILION_HOME}/.lake/build/bin/vrml_gen"
    if [[ -x "${VERMILION_HOME}/target/release/vrml_check" ]]; then
        VRML_CHECK_BIN="${VERMILION_HOME}/target/release/vrml_check"
    elif [[ -x "${VERMILION_HOME}/target/debug/vrml_check" ]]; then
        VRML_CHECK_BIN="${VERMILION_HOME}/target/debug/vrml_check"
    fi
fi

# Fallback: check read-only /nix/store for a pre-built vermilion package if checkout has no local build.
if [[ -z "${VERUS_FORK_BIN}" || -z "${VERMILION_DIRECT_BIN}" || -z "${VRML_GEN_BIN}" || -z "${VRML_CHECK_BIN}" ]]; then
    for store_dir in /nix/store/*-vermilion-*/bin /nix/store/*-vermilion/bin; do
        if [[ -x "${store_dir}/rust_verify" && -x "${store_dir}/vermilion_direct" && -x "${store_dir}/vrml_gen" && -x "${store_dir}/vrml_check" ]]; then
            DISCOVERED_LAYOUT="nix-store"
            VERUS_FORK_BIN="${store_dir}/rust_verify"
            VERMILION_DIRECT_BIN="${store_dir}/vermilion_direct"
            VRML_GEN_BIN="${store_dir}/vrml_gen"
            VRML_CHECK_BIN="${store_dir}/vrml_check"
            break
        fi
    done
fi

TOOLCHAIN_READY=0
if [[ -n "${VERUS_FORK_BIN}" && -n "${VERMILION_DIRECT_BIN}" && -n "${VRML_GEN_BIN}" && -n "${VRML_CHECK_BIN}" ]]; then
    TOOLCHAIN_READY=1
fi

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "${TMP_WORK}"' EXIT

LIVE_FRONTEND_EXIT=""
LIVE_LOWERING_EXIT=""
LIVE_GEN_EXIT=""
LIVE_CHECK_EXIT=""
LIVE_FRONTEND_LOG="${TMP_WORK}/frontend.log"
LIVE_LOWERING_LOG="${TMP_WORK}/lowering.log"
LIVE_IR_PATH="${TMP_WORK}/noble-pcc-core-ir.sexp"
LIVE_VIR_PATH="${TMP_WORK}/noble-pcc-core-vir.bin"

if [[ "${TOOLCHAIN_READY}" -eq 1 ]]; then
    set +e
    VERUS_VIR_EXPORT="${LIVE_VIR_PATH}" "${VERUS_FORK_BIN}" \
        "${REPO_ROOT}/crates/noble-pcc-core/src/lib.rs" \
        --crate-type=lib --no-verify \
        >"${LIVE_FRONTEND_LOG}" 2>&1
    LIVE_FRONTEND_EXIT=$?
    if [[ "${LIVE_FRONTEND_EXIT}" -eq 0 && -f "${LIVE_VIR_PATH}" ]]; then
        "${VERMILION_DIRECT_BIN}" "${LIVE_VIR_PATH}" --out "${LIVE_IR_PATH}" \
            >"${LIVE_LOWERING_LOG}" 2>&1
        LIVE_LOWERING_EXIT=$?
    fi
    set -e
fi

"${PYTHON_BIN}" - \
    "${REPO_ROOT}" \
    "${VERMILION_HOME}" \
    "${DISCOVERED_LAYOUT}" \
    "${TOOLCHAIN_READY}" \
    "${VERUS_FORK_BIN}" \
    "${VERMILION_DIRECT_BIN}" \
    "${VRML_GEN_BIN}" \
    "${VRML_CHECK_BIN}" \
    "${LIVE_FRONTEND_EXIT}" \
    "${LIVE_LOWERING_EXIT}" \
    "${LIVE_FRONTEND_LOG}" \
    "${LIVE_LOWERING_LOG}" \
    "${LIVE_IR_PATH}" <<'PY'
import json
import os
import re
import sys

(
    repo_root,
    vermilion_home,
    layout,
    toolchain_ready_s,
    verus_fork_bin,
    vermilion_direct_bin,
    vrml_gen_bin,
    vrml_check_bin,
    live_frontend_exit,
    live_lowering_exit,
    live_frontend_log,
    live_lowering_log,
    live_ir_path,
) = sys.argv[1:14]

toolchain_ready = toolchain_ready_s == "1"
checkout_exists = os.path.isdir(vermilion_home)

# Inspect Vermilion's flake.nix & Vstd/Registry.lean strictly read-only.
pinned_verus_fork_rev = None
flake_path = os.path.join(vermilion_home, "flake.nix")
if os.path.isfile(flake_path):
    flake_src = open(flake_path, encoding="utf-8").read()
    m = re.search(r'github:ilyasergey/verus/([0-9a-f]{40})', flake_src)
    if m:
        pinned_verus_fork_rev = m.group(1)

vstd_spec_fns_mirrored = 0
registry_path = os.path.join(vermilion_home, "lean", "Vermilion", "Vstd", "Registry.lean")
if os.path.isfile(registry_path):
    reg_src = open(registry_path, encoding="utf-8").read()
    vstd_spec_fns_mirrored = len(re.findall(r'"vstd::[^"]+"', reg_src))

target_rel_paths = [
    "crates/noble-pcc-core/src/interval_math.rs",
    "crates/noble-pcc-core/src/extent_math.rs",
    "crates/noble-pcc-core/src/elf64_loader.rs",
]

modules = []
total_spec_fns = 0
total_proof_fns = 0
total_exec_fns = 0
all_gap_codes = []

for rel in target_rel_paths:
    full = os.path.join(repo_root, rel)
    src = open(full, encoding="utf-8").read()
    spec_fns = re.findall(r'\b(?:pub\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+([A-Za-z0-9_]+)', src)
    proof_fns = re.findall(r'\b(?:pub\s+)?proof\s+fn\s+([A-Za-z0-9_]+)', src)
    exec_fns = re.findall(r'(?m)^(?:pub\s+)?fn\s+([A-Za-z0-9_]+)', src)
    total_spec_fns += len(spec_fns)
    total_proof_fns += len(proof_fns)
    total_exec_fns += len(exec_fns)

    supported_constructs = []
    fragment_gaps = []

    if re.search(r'\bverus!\s*\{', src):
        supported_constructs.append("verus_macro_spec_and_proof_items")
    if re.search(r'\bSeq<', src):
        supported_constructs.append("vstd_seq_spec_carrier")
    if re.search(r'\bforall\||\bexists\|', src):
        supported_constructs.append("quantifiers_forall_exists")
    if re.search(r'\bwhile\b', src):
        supported_constructs.append("while_loops_with_invariants_and_decreases")
    if "by (bit_vector)" in src:
        supported_constructs.append("isolated_bit_vector_queries")
    if re.search(r'&\[', src):
        supported_constructs.append("immutable_slice_seq_view")

    # Detect concrete ingestion & fragment gaps honestly from source.
    if "verus_spec(" in src or "verus_verify" in src:
        fragment_gaps.append({
            "code": "GAP_VERUS_SPEC_ATTR_NO_STD_SUBMODULE",
            "severity": "ingestion_blocker",
            "detail": (
                "Module uses single-source `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` / "
                "`verus_verify` attributes as a `#![no_std]` submodule of `crates/noble-pcc-core/src/lib.rs`; "
                "Vermilion's `vrml run` checks `^use vstd::` on standalone files and expects whole-crate "
                "`lib.rs` elaboration via its pinned Verus fork (`VERUS_VIR_EXPORT`)."
            ),
        })
    if re.search(r'&mut\s+\[', src):
        fragment_gaps.append({
            "code": "GAP_MUTABLE_SLICE_INDEX_WRITE",
            "severity": "fragment_gap",
            "detail": (
                "Function parameter uses `&mut [T]` with in-place slice element writes "
                "(`merge_sorted_intervals_in_place`); Vermilion M3 covers immutable slices `&[T]` "
                "and `Vec<T>` push/pop mutation, not in-place `&mut [T]` slice writes."
            ),
        })
    if re.search(r'\.checked_(?:add|sub|mul)\(', src):
        fragment_gaps.append({
            "code": "GAP_CORE_CHECKED_ARITH_SPECS",
            "severity": "fragment_gap",
            "detail": (
                "Executable functions rely on `u64::checked_add` / `checked_sub` / `checked_mul` "
                "external specs, which are not mirrored in Vermilion's `Vstd/Registry.lean`."
            ),
        })
    if re.search(r'\.wrapping_(?:add|mul)\(', src):
        fragment_gaps.append({
            "code": "GAP_CORE_WRAPPING_ARITH_SPECS",
            "severity": "fragment_gap",
            "detail": (
                "Executable hash routines rely on `u32::wrapping_add` / `wrapping_mul` external specs "
                "and bit-level shift/mask lemmas requiring Vermilion.Bits proof twins."
            ),
        })
    if "u128" in src:
        fragment_gaps.append({
            "code": "GAP_U128_WIDENING_BITVEC",
            "severity": "proof_twin_required",
            "detail": (
                "Uses `u128` widening arithmetic for overflow-free multiplication bounds; requires "
                "verification of 128-bit clip/range lowering and nonlinear/omega Lean proof discharge."
            ),
        })

    for g in fragment_gaps:
        if g["code"] not in all_gap_codes:
            all_gap_codes.append(g["code"])

    modules.append({
        "module_path": rel,
        "spec_fn_count": len(spec_fns),
        "proof_fn_count": len(proof_fns),
        "exec_fn_count": len(exec_fns),
        "total_items": len(spec_fns) + len(proof_fns) + len(exec_fns),
        "supported_constructs": supported_constructs,
        "fragment_gaps": fragment_gaps,
    })

missing_binaries = []
if not verus_fork_bin:
    missing_binaries.append("rust_verify (ilyasergey/verus fork with VERUS_VIR_EXPORT hook)")
if not vermilion_direct_bin:
    missing_binaries.append("vermilion_direct")
if not vrml_gen_bin:
    missing_binaries.append("vrml_gen")
if not vrml_check_bin:
    missing_binaries.append("vrml_check")

if not toolchain_ready:
    all_gap_codes.insert(0, "GAP_VERMILION_TOOLCHAIN_NOT_BUILT_LOCALLY")

live_probe = {
    "executed": toolchain_ready,
    "frontend_exit_code": int(live_frontend_exit) if live_frontend_exit != "" else None,
    "lowering_exit_code": int(live_lowering_exit) if live_lowering_exit != "" else None,
    "lowered_functions": 0,
    "refused_functions": 0,
    "verified_obligations": 0,
    "frontend_log_excerpt": "",
    "lowering_log_excerpt": "",
}

if toolchain_ready:
    if os.path.isfile(live_frontend_log):
        live_probe["frontend_log_excerpt"] = open(live_frontend_log, encoding="utf-8", errors="replace").read()[:2000]
    if os.path.isfile(live_lowering_log):
        live_probe["lowering_log_excerpt"] = open(live_lowering_log, encoding="utf-8", errors="replace").read()[:2000]
    if os.path.isfile(live_ir_path):
        ir_src = open(live_ir_path, encoding="utf-8", errors="replace").read()
        live_probe["lowered_functions"] = len(re.findall(r'\(function\s+', ir_src))
        live_probe["refused_functions"] = len(re.findall(r'\(refused\s+', ir_src))

status = (
    "live_probe_completed"
    if toolchain_ready
    else "probe_blocked_toolchain_unbuilt"
)

report = {
    "schema": "noble-vermilion-core-probe/v1",
    "status": status,
    "vermilion_verified": False,
    "z3_eliminated": False,
    "vermilion_toolchain": {
        "checkout_present": checkout_exists,
        "discovered_layout": layout,
        "toolchain_ready": toolchain_ready,
        "pinned_verus_fork_rev": pinned_verus_fork_rev,
        "vstd_registry_entries": vstd_spec_fns_mirrored,
        "missing_binaries": missing_binaries,
        "note": (
            "Noble's pinned Verus (octet-production-verus-0.2026.05.17.e479cce) does not carry "
            "Vermilion's VERUS_VIR_EXPORT hook; build `nix build .#vermilion` in brittonr/vermilion "
            "to enable live VIR -> S-expr -> Lean discharge."
        ),
    },
    "target_summary": {
        "target_modules": len(modules),
        "total_spec_fns": total_spec_fns,
        "total_proof_fns": total_proof_fns,
        "total_exec_fns": total_exec_fns,
        "verified_obligations": live_probe["verified_obligations"],
        "unique_gap_codes": all_gap_codes,
    },
    "live_probe": live_probe,
    "modules": modules,
}

print(json.dumps(report, indent=2))
PY
