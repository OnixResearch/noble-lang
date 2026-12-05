#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

VERUS_BIN="${VERUS_BIN:-/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce/bin/verus}"
CORE_SRC_DIR="${REPO_ROOT}/crates/noble-pcc-core/src"
CORE_LIB_RS="${CORE_SRC_DIR}/lib.rs"

if [[ ! -x "${VERUS_BIN}" ]]; then
    echo "ERROR: pinned Verus binary not executable: ${VERUS_BIN}" >&2
    exit 1
fi

if [[ ! -f "${CORE_LIB_RS}" ]]; then
    echo "ERROR: missing noble-pcc-core crate root: ${CORE_LIB_RS}" >&2
    exit 1
fi

# Fail-closed static hygiene audit over all crates/noble-pcc-core/src/*.rs files:
# forbid assume(, admit(, external_body, unsafe keyword, and #[allow / #![allow.
shopt -s nullglob
rs_files=("${CORE_SRC_DIR}"/*.rs)
if [[ ${#rs_files[@]} -eq 0 ]]; then
    echo "ERROR: no Rust source files found in ${CORE_SRC_DIR}" >&2
    exit 1
fi

for f in "${rs_files[@]}"; do
    # Strip // line comments before scanning code lines.
    stripped="$(sed 's|//.*||' "${f}")"
    if grep -nE '(\bassume[[:space:]]*\(|\badmit[[:space:]]*\(|\bexternal_body\b|\bunsafe\b|#!?\[[[:space:]]*allow\b)' <<<"${stripped}"; then
        echo "ERROR: forbidden Verus bypass / unsafe / #[allow] token found in ${f}" >&2
        exit 1
    fi
done

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noble-verus-out.XXXXXX")"
trap 'rm -rf "${OUT_DIR}"' EXIT

set +e
VERUS_OUTPUT="$("${VERUS_BIN}" --crate-type=lib --out-dir "${OUT_DIR}" "${CORE_LIB_RS}" 2>&1)"
VERUS_EXIT=$?
set -e

printf '%s\n' "${VERUS_OUTPUT}"

if [[ ${VERUS_EXIT} -ne 0 ]]; then
    echo "ERROR: Verus verification exited with status ${VERUS_EXIT}" >&2
    exit "${VERUS_EXIT}"
fi

SUMMARY_LINE="$(grep -E 'verification results:: [0-9]+ verified, [0-9]+ errors' <<<"${VERUS_OUTPUT}" | tail -n 1 || true)"
if [[ -z "${SUMMARY_LINE}" ]]; then
    echo "ERROR: Verus output missing 'verification results:: <N> verified, <M> errors' summary" >&2
    exit 1
fi

VERIFIED_COUNT="$(sed -E 's/.*verification results:: ([0-9]+) verified, ([0-9]+) errors.*/\1/' <<<"${SUMMARY_LINE}")"
ERROR_COUNT="$(sed -E 's/.*verification results:: ([0-9]+) verified, ([0-9]+) errors.*/\2/' <<<"${SUMMARY_LINE}")"

if [[ "${ERROR_COUNT}" != "0" ]]; then
    echo "ERROR: Verus reported ${ERROR_COUNT} errors (must be 0)" >&2
    exit 1
fi

if [[ "${VERIFIED_COUNT}" -le 0 ]]; then
    echo "ERROR: Verus verified 0 items (expected > 0)" >&2
    exit 1
fi
