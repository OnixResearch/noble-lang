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

if ! command -v jq >/dev/null 2>&1; then
    echo "ERROR: jq is required to parse Verus JSON output" >&2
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
JSON_OUT="${OUT_DIR}/verus.json"

set +e
"${VERUS_BIN}" --no-cheating --output-json --time-expanded --crate-type=lib --out-dir "${OUT_DIR}" "${CORE_LIB_RS}" >"${JSON_OUT}"
VERUS_EXIT=$?
set -e

if [[ ${VERUS_EXIT} -ne 0 ]]; then
    cat "${JSON_OUT}" >&2
    echo "ERROR: Verus verification exited with status ${VERUS_EXIT}" >&2
    exit "${VERUS_EXIT}"
fi

ENTIRE_CRATE="$(jq -r '."verification-results"."is-verifying-entire-crate"' "${JSON_OUT}")"
SUCCESS="$(jq -r '."verification-results".success' "${JSON_OUT}")"
ERROR_COUNT="$(jq -r '."verification-results".errors' "${JSON_OUT}")"
VERIFIED_COUNT="$(jq -r '."verification-results".verified' "${JSON_OUT}")"

echo "Verus JSON summary: entire_crate=${ENTIRE_CRATE} success=${SUCCESS} verified=${VERIFIED_COUNT} errors=${ERROR_COUNT}"

if [[ "${ENTIRE_CRATE}" != "true" ]]; then
    echo "ERROR: Verus did not verify entire crate (is-verifying-entire-crate=${ENTIRE_CRATE})" >&2
    exit 1
fi

if [[ "${SUCCESS}" != "true" ]]; then
    echo "ERROR: Verus verification-results.success is ${SUCCESS} (expected true)" >&2
    exit 1
fi

if [[ "${ERROR_COUNT}" != "0" ]]; then
    echo "ERROR: Verus reported ${ERROR_COUNT} errors (must be 0)" >&2
    exit 1
fi

if [[ "${VERIFIED_COUNT}" -lt 257 ]]; then
    echo "ERROR: Verus verified ${VERIFIED_COUNT} items (expected >= 257)" >&2
    exit 1
fi

REQUIRED_FUNCS=(
    "lib::elf64_loader::parse_elf64_header"
    "lib::elf64_loader::validate_pt_load_geometry"
    "lib::elf64_loader::validate_pvh_physical_placement"
    "lib::elf64_loader::find_containing_pt_load"
    "lib::interval_math::merge_sorted_intervals_in_place"
    "lib::interval_math::validate_canonical_intervals"
    "lib::extent_math::lemma_half_open_disjoint_iff"
    "lib::extent_math::lemma_u128_stride_mul_no_overflow"
    "lib::linear_ring::init_linear_ring"
    "lib::linear_ring::ring_try_produce"
    "lib::linear_ring::ring_try_consume"
    "lib::linear_ring::validate_ring_ownership"
    "lib::cap_arena::validate_arena_table_disjoint"
    "lib::cap_arena::transfer_arena_ownership"
    "lib::cap_arena::delegate_cap_handle"
    "lib::ca_fs::validate_superblock"
    "lib::ca_fs::validate_cafs_extents"
    "lib::ca_fs::plan_append_extent"
    "lib::mesh_proto::encode_mesh_header"
    "lib::mesh_proto::decode_mesh_header"
    "lib::mesh_proto::delegate_mesh_capability"
    "lib::sip_loader::validate_sip_contract"
    "lib::sip_loader::validate_sip_admission"
    "lib::sip_loader::check_hotswap_subsumption"
    "lib::sip_loader::transition_migration_state"
)

for fn_name in "${REQUIRED_FUNCS[@]}"; do
    STATUS="$(jq -r --arg fn "${fn_name}" '
        if (."func-details" | has($fn)) then
            if ((."func-details"[$fn].failed_proof_notes // []) | length) == 0 then
                "ok"
            else
                "failed_notes"
            end
        else
            "missing"
        end
    ' "${JSON_OUT}")"
    if [[ "${STATUS}" != "ok" ]]; then
        echo "ERROR: required Verus obligation '${fn_name}' check failed (${STATUS})" >&2
        exit 1
    fi
done

echo "PASS: Verus verified ${VERIFIED_COUNT} items (0 errors) and all ${#REQUIRED_FUNCS[@]} named production obligations."
