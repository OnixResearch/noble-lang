#!/usr/bin/env bash
# Pinned Verus gate plus independent reviewed-property pins. The aggregate proof can
# stay green after a postcondition is weakened, so `scripts/verus-reviewed-properties.json`
# pins every named obligation's reviewed signature/attributes/requires/ensures/decreases/
# invariant/recommends surface. Any drift fails closed until deliberately re-reviewed.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

# Pinned immutable Verus + Rust 1.95.0 sysroot tool closure.
PINNED_VERUS_ROOT="/nix/store/01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce"
PINNED_RUST_SYSROOT="/nix/store/ksynhkxwbvcw2mq1sshj3q6h0zylwnb3-rust-default-1.95.0"
PINNED_VERUS_BIN="${PINNED_VERUS_ROOT}/bin/verus"
PINNED_VERUS_LIBEXEC="${PINNED_VERUS_ROOT}/libexec/verus"

# Exact SHA-256 digests of the wrapper, real driver, verifier, solver, rustup shim,
# vstd/builtin libraries, macro shared objects, and pinned Rust 1.95.0 compiler closure.
declare -A PINNED_CLOSURE_SHA256=(
    ["${PINNED_VERUS_BIN}"]="e97fca26f0e211aa1680f867f07c25e1650c6fc97a05facc1288e57867918a4a"
    ["${PINNED_VERUS_LIBEXEC}/verus"]="2de519fd8ea7324907f9648ae854bffc645bcaa99ca38c16dd6abb1a15353d30"
    ["${PINNED_VERUS_LIBEXEC}/rust_verify"]="57997c535f322ab3d82c557986c92ffe0f2589f03f706aee21a64bdb09a01e5c"
    ["${PINNED_VERUS_LIBEXEC}/z3"]="5748c782fcd0225c6e5f2145359204b5ac4c3c572fdb6841b312de2e8d47ad12"
    ["${PINNED_VERUS_LIBEXEC}/rustup"]="205eab09fad051a7828556aea586e7e0ad1b4c75eb898e5dc0fc1783784f8520"
    ["${PINNED_VERUS_LIBEXEC}/libvstd.rlib"]="dccbec88914b1805769454cf52e90eef7f0620dcaa795adce61f0ff6b7216835"
    ["${PINNED_VERUS_LIBEXEC}/vstd.vir"]="49cedee5b952c796a9291967b5a0e23544456e8efd2edb1b4d1af08a28b1cc68"
    ["${PINNED_VERUS_LIBEXEC}/libverus_builtin.rlib"]="e2d25264f811e6cc72d874480844b86b69f69bc69d5918fb90feaee4e08ec2e0"
    ["${PINNED_VERUS_LIBEXEC}/libverus_builtin_macros.so"]="0ef472e6d3e923fdd89a7ab4c75fda473f10503439e65ccc69b52c4895b47aef"
    ["${PINNED_VERUS_LIBEXEC}/libverus_state_machines_macros.so"]="2718d812b9dfdb34b6da37a5fd8572badf452e0350c4222ad2dfb5263db62558"
    ["${PINNED_RUST_SYSROOT}/bin/rustc"]="e87db02f49d7483be0af7f5aae9cc9a32147b769f8cd65410ff8c301e80a3184"
    ["${PINNED_RUST_SYSROOT}/lib/librustc_driver-6108105cd7e839cf.so"]="8d428cc4d88fc5976688e78e3c56e497c1abec1ea6b637c07cddba6202ebc0da"
    ["${PINNED_RUST_SYSROOT}/lib/libLLVM.so.22.1-rust-1.95.0-stable"]="55fbaa8304cf3ad5c4c1b7cc62af92d2215c6558c97cb577211c0941f2dbb10b"
)

ALLOW_UNPINNED=0
while [[ $# -gt 0 ]]; do
    case "$1" in
        --allow-unpinned-verus)
            ALLOW_UNPINNED=1
            shift
            ;;
        *)
            echo "ERROR: unknown argument '$1' (supported: --allow-unpinned-verus)" >&2
            exit 2
            ;;
    esac
done

CORE_SRC_DIR="${REPO_ROOT}/crates/noble-pcc-core/src"
CORE_LIB_RS="${CORE_SRC_DIR}/lib.rs"

if [[ ! -f "${CORE_LIB_RS}" ]]; then
    echo "ERROR: missing noble-pcc-core crate root: ${CORE_LIB_RS}" >&2
    exit 1
fi

for req_tool in jq sha256sum readlink env python3; do
    if ! command -v "${req_tool}" >/dev/null 2>&1; then
        echo "ERROR: required tool '${req_tool}' not found in PATH" >&2
        exit 1
    fi
done

if [[ "${ALLOW_UNPINNED}" -eq 0 ]]; then
    if [[ -n "${VERUS_BIN+x}" ]]; then
        echo "ERROR [E_VERUS_UNPINNED_OVERRIDE_FORBIDDEN]: VERUS_BIN env override is forbidden in release mode; pass --allow-unpinned-verus for unpinned diagnostics only" >&2
        exit 1
    fi
    if [[ -n "${VERUS_Z3_PATH+x}" ]]; then
        echo "ERROR [E_VERUS_UNPINNED_OVERRIDE_FORBIDDEN]: VERUS_Z3_PATH env override is forbidden in release mode; pass --allow-unpinned-verus for unpinned diagnostics only" >&2
        exit 1
    fi

    # Verify every artifact in the immutable Verus + Rust 1.95.0 closure:
    # anchored inside /nix/store/ and exact SHA-256 digest match.
    for artifact in "${!PINNED_CLOSURE_SHA256[@]}"; do
        expected_sha="${PINNED_CLOSURE_SHA256[${artifact}]}"
        if [[ ! -r "${artifact}" ]]; then
            echo "ERROR [E_VERUS_CLOSURE_MISSING]: missing pinned closure artifact: ${artifact}" >&2
            exit 1
        fi
        resolved="$(readlink -f "${artifact}")"
        if [[ "${resolved}" != /nix/store/* || ! -f "${resolved}" ]]; then
            echo "ERROR [E_VERUS_CLOSURE_UNANCHORED]: closure artifact '${artifact}' resolved outside /nix/store/ ('${resolved}')" >&2
            exit 1
        fi
        actual_sha="$(sha256sum "${resolved}" | awk '{print $1}')"
        if [[ "${actual_sha}" != "${expected_sha}" ]]; then
            echo "ERROR [E_VERUS_CLOSURE_SHA256_MISMATCH]: ${artifact}: expected ${expected_sha}, got ${actual_sha}" >&2
            exit 1
        fi
    done

    if [[ ! -x "${PINNED_VERUS_BIN}" || ! -x "${PINNED_VERUS_LIBEXEC}/verus" || ! -x "${PINNED_VERUS_LIBEXEC}/rust_verify" || ! -x "${PINNED_VERUS_LIBEXEC}/z3" ]]; then
        echo "ERROR [E_VERUS_CLOSURE_NOT_EXECUTABLE]: pinned Verus closure binaries are not executable" >&2
        exit 1
    fi
    ACTIVE_VERUS_BIN="${PINNED_VERUS_BIN}"
else
    ACTIVE_VERUS_BIN="${VERUS_BIN:-${PINNED_VERUS_BIN}}"
    echo "[UNPINNED-DIAGNOSTIC] Running with --allow-unpinned-verus (${ACTIVE_VERUS_BIN}) — NOT RELEASE ELIGIBLE" >&2
    if [[ ! -x "${ACTIVE_VERUS_BIN}" ]]; then
        echo "ERROR: unpinned Verus binary not executable: ${ACTIVE_VERUS_BIN}" >&2
        exit 1
    fi
fi

# Fail-closed static hygiene audit over all crates/noble-pcc-core/src/*.rs files:
# forbid assume(, admit(, external_body, assume_specification, external_fn_specification,
# external_type_specification, verifier::external, unsafe keyword, and #[allow / #![allow.
shopt -s nullglob
rs_files=("${CORE_SRC_DIR}"/*.rs "${REPO_ROOT}/crates/noble-pcc-elf-core/src"/*.rs)
if [[ ${#rs_files[@]} -eq 0 ]]; then
    echo "ERROR: no Rust source files found in ${CORE_SRC_DIR}" >&2
    exit 1
fi

for f in "${rs_files[@]}"; do
    # Strip // line comments and /* ... */ block comments before scanning code lines.
    if command -v python3 >/dev/null 2>&1; then
        stripped="$(python3 - "${f}" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
src = re.sub(r'/\*.*?\*/', '', src, flags=re.S)
src = re.sub(r'//[^\n]*', '', src)
sys.stdout.write(src)
PY
)"
    else
        stripped="$(sed 's|//.*||' "${f}")"
    fi
    if grep -nE '(\bassume[[:space:]]*\(|\badmit[[:space:]]*\(|\bexternal_body\b|\bassume_specification\b|\bexternal_fn_specification\b|\bexternal_type_specification\b|verifier::external\b|\bunsafe\b|#!?\[[[:space:]]*allow\b)' <<<"${stripped}"; then
        echo "ERROR: forbidden Verus bypass / unsafe / #[allow] token found in ${f}" >&2
        exit 1
    fi
done

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noble-verus-out.XXXXXX")"
trap 'rm -rf "${OUT_DIR}"' EXIT
JSON_OUT="${OUT_DIR}/verus.json"
set +e
if [[ "${ALLOW_UNPINNED}" -eq 0 ]]; then
    # Scrubbed environment: strips ambient PATH, LD_PRELOAD, LD_LIBRARY_PATH, RUSTFLAGS, VERUS_*.
    env -i \
        PATH="${PINNED_VERUS_LIBEXEC}:${PINNED_RUST_SYSROOT}/bin" \
        LD_LIBRARY_PATH="${PINNED_RUST_SYSROOT}/lib" \
        VERUS_Z3_PATH="${PINNED_VERUS_LIBEXEC}/z3" \
        HOME="${OUT_DIR}" \
        TMPDIR="${OUT_DIR}" \
        "${ACTIVE_VERUS_BIN}" --no-cheating --output-json --time-expanded --crate-type=lib --out-dir "${OUT_DIR}" "${CORE_LIB_RS}" >"${JSON_OUT}"
    VERUS_EXIT=$?
else
    "${ACTIVE_VERUS_BIN}" --no-cheating --output-json --time-expanded --crate-type=lib --out-dir "${OUT_DIR}" "${CORE_LIB_RS}" >"${JSON_OUT}"
    VERUS_EXIT=$?
fi
set -e

if [[ ${VERUS_EXIT} -ne 0 ]]; then
    cat "${JSON_OUT}" >&2
    echo "ERROR: Verus verification exited with status ${VERUS_EXIT}" >&2
    exit "${VERUS_EXIT}"
fi

ENTIRE_CRATE="$(jq -r '."verification-results"."is-verifying-entire-crate"' "${JSON_OUT}")"
SUCCESS="$(jq -r '."verification-results".success' "${JSON_OUT}")"
ENCOUNTERED_ERR="$(jq -r '."verification-results"."encountered-error"' "${JSON_OUT}")"
ENCOUNTERED_VIR_ERR="$(jq -r '."verification-results"."encountered-vir-error"' "${JSON_OUT}")"
ERROR_COUNT="$(jq -r '."verification-results".errors' "${JSON_OUT}")"
VERIFIED_COUNT="$(jq -r '."verification-results".verified' "${JSON_OUT}")"

echo "Verus JSON summary: entire_crate=${ENTIRE_CRATE} success=${SUCCESS} verified=${VERIFIED_COUNT} errors=${ERROR_COUNT} encountered_error=${ENCOUNTERED_ERR} encountered_vir_error=${ENCOUNTERED_VIR_ERR}"

if [[ "${ENTIRE_CRATE}" != "true" ]]; then
    echo "ERROR: Verus did not verify entire crate (is-verifying-entire-crate=${ENTIRE_CRATE})" >&2
    exit 1
fi

if [[ "${SUCCESS}" != "true" || "${ENCOUNTERED_ERR}" != "false" || "${ENCOUNTERED_VIR_ERR}" != "false" ]]; then
    echo "ERROR: Verus verification did not cleanly succeed (success=${SUCCESS}, encountered_error=${ENCOUNTERED_ERR}, encountered_vir_error=${ENCOUNTERED_VIR_ERR})" >&2
    exit 1
fi

if [[ "${ERROR_COUNT}" != "0" ]]; then
    echo "ERROR: Verus reported ${ERROR_COUNT} errors (must be 0)" >&2
    exit 1
fi

if [[ "${VERIFIED_COUNT}" -lt 500 ]]; then
    echo "ERROR: Verus verified ${VERIFIED_COUNT} items (expected >= 500)" >&2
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
    "lib::pvh_pt_audit::audit_r5_boot_image"
    "lib::pvh_pt_audit::audit_r5_embedded_page_tables"
    "lib::pvh_pt_audit::collect_and_validate_pt_loads"
    "lib::pvh_pt_audit::check_static_sections"
    "lib::pvh_pt_audit::scan_pt_note_stream"
    "lib::pvh_pt_audit::find_unique_xen_phys32_note"
    "lib::pvh_pt_audit::resolve_file_backed_table_page"
    "lib::pvh_pt_audit::require_file_backed_rx_range"
    "lib::pvh_pt_audit::walk_pt_level"
    "lib::pvh_pt_audit::walk_pd_level"
    "lib::pvh_pt_audit::walk_pdpt_level"
    "lib::pvh_pt_audit::walk_pml4_root"
    "lib::pvh_pt_audit::check_no_writable_exec_aliases"
    "lib::pvh_pt_audit::translate_4k_page"
    "lib::pvh_pt_audit::check_r5_required_exec_translations"
    "lib::pvh_pt_audit::lemma_va_indices_bounds"
    "lib::pvh_pt_audit::lemma_pte_addr_4k_bounds"
    "lib::pvh_pt_audit::lemma_pte_addr_2m_bounds"
    "lib::pvh_pt_audit::lemma_same_4k_page_indices"
    "lib::pvh_pt_audit::lemma_r5_rx_page_aligned_canonical"
    "lib::pvh_pt_audit::lemma_elf_static_pvh_loads_from_bound"
    "lib::pvh_pt_audit::lemma_unique_pt_load_file_backing_rec"
    "lib::pvh_pt_audit::lemma_global_wx_and_zero_writable_alias"
    "lib::pvh_pt_audit::is_valid_static_pvh_boot_layout"
    "lib::pvh_pt_audit::check_layout_exec_file_backing"
    "lib::pvh_pt_audit::check_interval_exec_translations"
    "lib::pvh_pt_audit::check_layout_exec_translations"
    "lib::pvh_pt_audit::audit_static_pvh_embedded_page_tables"
    "lib::pvh_pt_audit::audit_static_pvh_boot_image"
    "lib::pvh_pt_audit::lemma_low_ram_page_aligned_canonical"
    "lib::pvh_pt_audit::lemma_exec_byte_in_exec_pages"
    "lib::pvh_pt_audit::lemma_valid_layout_exec_pages_disjoint_from_guard"
    "lib::pvh_pt_audit::lemma_r5_boot_layout_valid"
    "lib::pvh_pt_audit::lemma_r5_composed_boot_layout_valid"
    "lib::pvh_pt_audit::lemma_r5_boot_layout_equiv_r5_exec"
    "lib::pvh_pt_audit::lemma_va_from_indices_2m"
    "lib::pvh_pt_audit::lemma_va_from_indices_4k"
    "lib::pvh_pt_audit::check_exec_leaves_covered_by_layout"
    "lib::pvh_pt_audit::lemma_exact_exec_page_closure"
    "lib::admission_core::required_props_for_profile"
    "lib::admission_core::admit_policy_decision"
    "lib::admission_core::check_nested_leakage_monotonicity"
    "lib::admission_core::check_witness_leakage_coherence"
    "lib::admission_core::checked_bound_add_u64"
    "lib::admission_core::checked_bound_mul_u64"
    "lib::admission_core::checked_bound_eval_affine"
    "lib::admission_core::lemma_required_props_monotone"
    "lib::admission_core::lemma_release_rejects_bounded_domain"
    "lib::admission_core::lemma_nested_leakage_monotone_transitive"
    "lib::linked_window_core::validate_callee_placement_window"
    "lib::linked_window_core::check_composed_stack_budget"
    "lib::linked_window_core::check_inclusive_step_sum"
    "lib::linked_window_core::lemma_placement_window_pointwise_subset"
    "lib::npkg_header_core::validate_npkg_header_geometry"
    "lib::npkg_header_core::validate_npkg_v2_slice_entry"
    "lib::npkg_header_core::validate_npkg_file_sections_disjoint"
    "lib::npkg_header_core::lemma_npkg_header_geometry_contained"
    "lib::npkg_header_core::lemma_npkg_v2_slice_entry_contained"
    "lib::wx_hotswap_core::wx_begin_stage"
    "lib::wx_hotswap_core::wx_seal_rx_after_verify"
    "lib::wx_hotswap_core::wx_mark_tlb_flushed"
    "lib::wx_hotswap_core::wx_commit_hotswap"
    "lib::wx_hotswap_core::wx_can_execute"
    "lib::wx_hotswap_core::lemma_wx_hotswap_monotone_generation"
    "lib::wx_hotswap_core::lemma_wx_never_writable_and_executable"
    "lib::wx_hotswap_core::lemma_wx_revoked_cannot_execute"
    "lib::nld1_nfat_core::nld1_effective_wire_cap"
    "lib::nld1_nfat_core::parse_nld1_header_envelope"
    "lib::nld1_nfat_core::validate_nld1_table_bounds"
    "lib::nld1_nfat_core::parse_and_validate_nld1_header"
    "lib::nld1_nfat_core::validate_nld1_section_layout"
    "lib::nld1_nfat_core::validate_nld1_cursor_advance"
    "lib::nld1_nfat_core::validate_nld1_stream_exhaustion"
    "lib::nld1_nfat_core::validate_nld1_contiguous_sections"
    "lib::nld1_nfat_core::parse_nfat_header"
    "lib::nld1_nfat_core::parse_nfat_slice_record"
    "lib::nld1_nfat_core::validate_nfat_slice_table"
    "lib::nld1_nfat_core::validate_nfat_directory_strict_16"
    "lib::nld1_nfat_core::check_zero_byte_span"
    "lib::nld1_nfat_core::verify_nfat_slice_table_and_zero_gaps"
    "lib::nld1_nfat_core::lemma_nld1_envelope_partition_disjoint"
    "lib::nld1_nfat_core::lemma_nld1_section_layout_disjoint_and_exhaustive"
    "lib::nld1_nfat_core::lemma_nld1_contiguous_ends_monotone_pair"
    "lib::nld1_nfat_core::lemma_nld1_contiguous_sections_pairwise_disjoint"
    "lib::nld1_nfat_core::lemma_nfat_dir_end_aligned16"
    "lib::nld1_nfat_core::lemma_nfat_increasing_pair_disjoint"
    "lib::nld1_nfat_core::lemma_nfat_slices_pairwise_disjoint"
    "lib::nld1_nfat_core::lemma_nfat_slice_sum_bounded"
    "lib::nld1_nfat_core::lemma_nfat_outside_slices_in_some_gap"
    "lib::nld1_nfat_core::lemma_nfat_strict16_implies_align8"
    "lib::store_link_core::align_up_16_u64"
    "lib::store_link_core::parse_contract_id256"
    "lib::store_link_core::contract_id256_eq"
    "lib::store_link_core::validate_nsto_layout_bounds"
    "lib::store_link_core::parse_nsto_header"
    "lib::store_link_core::parse_nsto_entry_record"
    "lib::store_link_core::validate_nsto_entry_record"
    "lib::store_link_core::validate_nsto_entry_table"
    "lib::store_link_core::validate_nsto_contract_ids_unique"
    "lib::store_link_core::validate_x86_trampoline_jmp_rel32"
    "lib::store_link_core::validate_a64_trampoline_b_imm26"
    "lib::store_link_core::validate_nsto_trampolines"
    "lib::store_link_core::validate_nsto_zero_padding_gap"
    "lib::store_link_core::validate_x86_code_gap"
    "lib::store_link_core::validate_a64_code_gap"
    "lib::store_link_core::validate_nsto_code_gaps"
    "lib::store_link_core::validate_base_region"
    "lib::store_link_core::validate_base_table_disjoint_wx"
    "lib::store_link_core::resolve_base_table_slot_addr"
    "lib::store_link_core::check_entry_hotswap_subsumption"
    "lib::store_link_core::check_nsto_hotswap_subsumption"
    "lib::store_link_core::lemma_a64_b_encoding_roundtrip"
    "lib::store_link_core::lemma_nsto_table_end_aligned16"
    "lib::store_link_core::lemma_nsto_layout_partition_disjoint"
    "lib::store_link_core::lemma_nsto_entries_increasing_pair_disjoint"
    "lib::store_link_core::lemma_nsto_trampolines_and_bodies_disjoint"
    "lib::store_link_core::lemma_x86_trampoline_direct_target_and_no_indirect_gadget"
    "lib::store_link_core::lemma_a64_trampoline_direct_target_and_brk_guard"
    "lib::store_link_core::lemma_base_table_4k_page_disjoint"
    "lib::store_link_core::lemma_base_slot_addr_in_region"
    "lib::store_link_core::lemma_hotswap_subsumption_reflexive"
    "lib::store_link_core::lemma_hotswap_subsumption_transitive"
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

REVIEWED_JSON="${OUT_DIR}/reviewed-properties.json"

# Independent reviewed-property pins: the aggregate proof below can pass after
# a postcondition is weakened, so the exact reviewed contract surface is pinned
# separately and any drift is a review event, not an automatic pass.
REVIEWED_PINS="${REPO_ROOT}/scripts/verus-reviewed-properties.json"
if [[ ! -f "${REVIEWED_PINS}" ]]; then
    echo "ERROR [E_VERUS_REVIEWED_PROPERTY_PINS_MISSING]: missing ${REVIEWED_PINS}" >&2
    exit 1
fi
REQUIRE_ARGS=()
for fn_name in "${REQUIRED_FUNCS[@]}"; do
    REQUIRE_ARGS+=(--require "${fn_name}")
done
set +e
python3 "${SCRIPT_DIR}/verus-reviewed-properties.py" check \
    --repo-root "${REPO_ROOT}" \
    --pins "${REVIEWED_PINS}" \
    "${REQUIRE_ARGS[@]}" > "${REVIEWED_JSON}"
REVIEWED_EXIT=$?
set -e
if [[ ${REVIEWED_EXIT} -ne 0 ]]; then
    cat "${REVIEWED_JSON}" >&2
    case "${REVIEWED_EXIT}" in
        10) echo "ERROR [E_VERUS_REVIEWED_ROSTER_INCOMPLETE]: add reviewed-property pins for every required production obligation" >&2 ;;
        11) echo "ERROR [E_VERUS_REVIEWED_ROSTER_UNEXPECTED]: remove stale reviewed-property pins or restore the reviewed roster" >&2 ;;
        12) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_DRIFT]: reviewed Verus contract surface changed; re-review the clauses and deliberately update ${REVIEWED_PINS}" >&2 ;;
        13) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE]: cannot extract a reviewed contract for a required obligation" >&2 ;;
        *) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_CHECK_FAILED]: reviewed-property checker exited ${REVIEWED_EXIT}" >&2 ;;
    esac
    exit 1
fi

if [[ "${ALLOW_UNPINNED}" -eq 1 ]]; then
    echo "PASS [UNPINNED-DIAGNOSTIC]: Verus verified ${VERIFIED_COUNT} items (0 errors), all ${#REQUIRED_FUNCS[@]} named obligations, and ${#REQUIRED_FUNCS[@]} reviewed-property pins (UNPINNED — NOT RELEASE ELIGIBLE)."
else
    echo "PASS [PINNED-CLOSURE]: Verus verified ${VERIFIED_COUNT} items (0 errors), ${#PINNED_CLOSURE_SHA256[@]} pinned closure artifacts, all ${#REQUIRED_FUNCS[@]} named production obligations, and ${#REQUIRED_FUNCS[@]} independent reviewed-property pins."
fi
