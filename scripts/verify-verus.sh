#!/usr/bin/env bash
# Pinned Verus gate plus independent reviewed-property pins. The aggregate proof can
# stay green after a postcondition, spec helper, or security constant is weakened, so
# `scripts/verus-reviewed-properties.json` pins every named obligation's reviewed
# signature/attributes/requires/ensures/decreases/invariant/recommends surface PLUS
# every production `spec fn` body and `pub const` declaration. Any drift fails closed
# until deliberately re-reviewed.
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
ELF_CORE_SRC_DIR="${REPO_ROOT}/crates/noble-pcc-elf-core/src"
ELF_CORE_LIB_RS="${ELF_CORE_SRC_DIR}/lib.rs"

if [[ ! -f "${CORE_LIB_RS}" ]]; then
    echo "ERROR: missing noble-pcc-core crate root: ${CORE_LIB_RS}" >&2
    exit 1
fi

for req_tool in jq sha256sum readlink env python3 find; do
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

# Fail-closed static hygiene audit recursively over ALL Rust sources in
# crates/noble-pcc-core/src and crates/noble-pcc-elf-core/src:
# 1. Rust-aware comment/string lexing (nested /* ... */, raw strings, char literals, lifetimes)
#    forbidding assume(, admit(, external_body, assume_specification, external_fn_specification,
#    external_type_specification, verifier::external, verifier::axiom, axiom fn, unsafe, and #[allow.
# 2. Module-list parity check asserting every module in noble-pcc-elf-core/src/lib.rs is
#    included in noble-pcc-core/src/lib.rs under #[cfg(verus_keep_ghost)].
# 3. Forbid not(verus_keep_ghost) outside #[cfg(test)] / #[cfg(all(test, not(verus_keep_ghost)))]
#    test modules and the `pub use noble_pcc_elf_core::{...};` re-export in noble-pcc-core/src/lib.rs.
declare -a rs_files=()
while IFS= read -r -d '' f; do
    rs_files+=("${f}")
done < <(
    if [[ -d "${ELF_CORE_SRC_DIR}" ]]; then
        find "${CORE_SRC_DIR}" "${ELF_CORE_SRC_DIR}" -type f -name '*.rs' -print0
    else
        find "${CORE_SRC_DIR}" -type f -name '*.rs' -print0
    fi
)
if [[ ${#rs_files[@]} -eq 0 ]]; then
    echo "ERROR: no Rust source files found in ${CORE_SRC_DIR}" >&2
    exit 1
fi

for f in "${rs_files[@]}"; do
    stripped="$(python3 "${SCRIPT_DIR}/verus-reviewed-properties.py" strip-comments --blank-strings "${f}")"
    if grep -nE '(\bassume\b|\badmit\b|\bexternal_body\b|\bassume_specification\b|\bexternal_fn_specification\b|\bexternal_type_specification\b|\bexternal\b|verifier::axiom\b|\baxiom[[:space:]]+((proof|broadcast)[[:space:]]+)?fn\b|\bunsafe\b|\bmacro_rules\b|\binclude\b|#!?\[[[:space:]]*(allow|expect)\b)' <<<"${stripped}"; then
        echo "ERROR [E_VERUS_FORBIDDEN_TOKEN]: forbidden Verus bypass / axiom / unsafe / macro_rules / include / #[allow] / #[expect] token found in ${f}" >&2
        exit 1
    fi
done

# Module-list parity check, recursive boolean `#[cfg(...)]` Verus-bypass audit,
# and `#[path = "..."]` module-redirection ban.
python3 - "${SCRIPT_DIR}" "${REPO_ROOT}" "${ALLOW_UNPINNED}" "${rs_files[@]}" <<'PY'
import importlib.util
import os
import re
import sys

script_dir, repo_root, allow_unpinned = sys.argv[1], sys.argv[2], int(sys.argv[3])
rs_files = sys.argv[4:]

spec = importlib.util.spec_from_file_location(
    "vrp", os.path.join(script_dir, "verus-reviewed-properties.py")
)
vrp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vrp)

core_lib = os.path.normpath(os.path.join(repo_root, "crates", "noble-pcc-core", "src", "lib.rs"))
elf_core_lib = os.path.normpath(os.path.join(repo_root, "crates", "noble-pcc-elf-core", "src", "lib.rs"))

# 1. Module-list parity check: every `pub mod <m>;` in noble-pcc-elf-core MUST be wired in noble-pcc-core.
if allow_unpinned == 0 and not os.path.isfile(elf_core_lib):
    print(f"ERROR [E_VERUS_MODULE_PARITY]: missing {elf_core_lib}", file=sys.stderr)
    sys.exit(1)

if os.path.isfile(elf_core_lib):
    elf_src = vrp.strip_comments(open(elf_core_lib, encoding="utf-8").read())
    elf_mods = sorted(set(re.findall(r"^\s*pub\s+mod\s+(\w+)\s*;", elf_src, re.M)))
    if not elf_mods:
        print(f"ERROR [E_VERUS_MODULE_PARITY]: no pub mod declarations found in {elf_core_lib}", file=sys.stderr)
        sys.exit(1)
    core_src = vrp.strip_comments(open(core_lib, encoding="utf-8").read())
    wired = {}
    for path_m, mod_name in re.findall(
        r'#\[cfg\(\s*verus_keep_ghost\s*\)\]\s*#\[path\s*=\s*"([^"]+)"\]\s*pub\s+mod\s+(\w+)\s*;',
        core_src,
        re.S,
    ):
        wired[mod_name] = path_m
    missing_mods = [
        m for m in elf_mods
        if wired.get(m) != f"../../noble-pcc-elf-core/src/{m}.rs"
    ]
    if missing_mods:
        print(
            "ERROR [E_VERUS_MODULE_PARITY]: noble-pcc-elf-core modules missing Verus wiring in "
            f"noble-pcc-core/src/lib.rs: {missing_mods}",
            file=sys.stderr,
        )
        sys.exit(1)

# 2. Exact recursive boolean `#[cfg(...)]` / `#[cfg_attr(...)]` / `cfg!(...)` Verus-bypass audit
#    and `#[path = "..."]` module-redirection ban.
_CFG_TOK_RE = re.compile(r"\s*(?:([(),=])|\"[^\"]*\"|([A-Za-z_][A-Za-z0-9_:]*))")


def _tokenize_cfg(expr_str):
    tokens = []
    pos = 0
    n = len(expr_str)
    while pos < n:
        if expr_str[pos].isspace():
            pos += 1
            continue
        m = _CFG_TOK_RE.match(expr_str, pos)
        if m is None:
            return None
        tok = m.group(1) or m.group(2) or m.group(0).strip()
        tokens.append(tok)
        pos = m.end()
    return tokens


def _parse_cfg_expr(tokens, idx):
    if idx >= len(tokens):
        return None, idx
    name = tokens[idx]
    if name in ("(", ")", ",", "="):
        return None, idx
    idx += 1
    if idx < len(tokens) and tokens[idx] == "(":
        idx += 1
        args = []
        while idx < len(tokens) and tokens[idx] != ")":
            sub, idx = _parse_cfg_expr(tokens, idx)
            if sub is None:
                return None, idx
            args.append(sub)
            if idx < len(tokens) and tokens[idx] == ",":
                idx += 1
        if idx >= len(tokens) or tokens[idx] != ")":
            return None, idx
        idx += 1
        if name == "not":
            if len(args) != 1:
                return None, idx
            return ("not", args[0]), idx
        if name in ("all", "any"):
            return (name, args), idx
        return ("atom", f"{name}(...)"), idx
    if idx + 1 < len(tokens) and tokens[idx] == "=":
        val = tokens[idx + 1]
        idx += 2
        return ("atom", f"{name}={val}"), idx
    if name == "verus_keep_ghost":
        return ("ghost",), idx
    if name == "test":
        return ("test",), idx
    return ("atom", name), idx


def _collect_atoms(node, atoms):
    kind = node[0]
    if kind == "atom":
        atoms.add(node[1])
    elif kind == "not":
        _collect_atoms(node[1], atoms)
    elif kind in ("all", "any"):
        for ch in node[1]:
            _collect_atoms(ch, atoms)


def _eval_cfg(node, ghost, is_test, env):
    kind = node[0]
    if kind == "ghost":
        return ghost
    if kind == "test":
        return is_test
    if kind == "atom":
        return env.get(node[1], False)
    if kind == "not":
        return not _eval_cfg(node[1], ghost, is_test, env)
    if kind == "all":
        return all(_eval_cfg(ch, ghost, is_test, env) for ch in node[1])
    if kind == "any":
        return any(_eval_cfg(ch, ghost, is_test, env) for ch in node[1])
    return False


def _cfg_predicate_bypasses_verus(pred_str):
    if "verus_keep_ghost" not in pred_str:
        return False
    tokens = _tokenize_cfg(pred_str)
    if not tokens:
        return True
    node, end_idx = _parse_cfg_expr(tokens, 0)
    if node is None or end_idx != len(tokens):
        return True  # fail closed on unparseable cfg mentioning verus_keep_ghost
    atoms = set()
    _collect_atoms(node, atoms)
    if len(atoms) > 12:
        return True
    atom_list = sorted(atoms)
    for mask in range(1 << len(atom_list)):
        env = {name: bool((mask >> bit) & 1) for bit, name in enumerate(atom_list)}
        if _eval_cfg(node, False, False, env) and not _eval_cfg(node, True, False, env):
            return True
    return False


allowed_reexport_re = re.compile(
    r"#\[cfg\(\s*not\s*\(\s*verus_keep_ghost\s*\)\s*\)\]\s*pub\s+use\s+noble_pcc_elf_core::\{[^}]*\}\s*;",
    re.S,
)
allowed_path_mod_re = re.compile(
    r'#\[cfg\(\s*verus_keep_ghost\s*\)\]\s*#\[path\s*=\s*"\.\./\.\./noble-pcc-elf-core/src/(\w+)\.rs"\]\s*pub\s+mod\s+\1\s*;',
    re.S,
)
cfg_open_re = re.compile(r"#!?\[\s*(cfg_attr|cfg)\s*\(|\bcfg\s*!\s*\(")
path_attr_re = re.compile(r"#!?\[\s*path\s*=|\bcfg_attr\s*\([^)]*,\s*path\s*=")

for path in rs_files:
    norm_path = os.path.normpath(path)
    raw = open(norm_path, encoding="utf-8").read()
    # Blank out test modules first (covers `#[cfg(all(test, not(verus_keep_ghost)))] mod tests { ... }`)
    src_no_test, stripped = vrp.strip_test_modules(raw)
    # In noble-pcc-core/src/lib.rs only, allow the single `pub use noble_pcc_elf_core::{...};` re-export
    # and the exact elf-core `#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/<m>.rs"] pub mod <m>;` items.
    if norm_path == core_lib:
        stripped = allowed_reexport_re.sub(
            lambda m: "".join("\n" if c == "\n" else " " for c in m.group(0)),
            stripped,
        )
        src_no_test = allowed_path_mod_re.sub(
            lambda m: "".join("\n" if c == "\n" else " " for c in m.group(0)),
            src_no_test,
        )
        stripped = allowed_path_mod_re.sub(
            lambda m: "".join("\n" if c == "\n" else " " for c in m.group(0)),
            stripped,
        )
    for m in path_attr_re.finditer(src_no_test):
        line_no = src_no_test.count("\n", 0, m.start()) + 1
        print(
            f"ERROR [E_VERUS_PATH_REDIRECT_FORBIDDEN]: forbidden `#[path = ...]` module redirection "
            f"at {norm_path}:{line_no}",
            file=sys.stderr,
        )
        sys.exit(1)
    for m in cfg_open_re.finditer(stripped):
        open_paren = m.end() - 1
        try:
            close_paren = vrp._find_matching_delim(stripped, open_paren, "(", ")")
        except Exception:
            close_paren = len(stripped) - 1
        inner = stripped[open_paren + 1 : close_paren]
        if m.group(1) == "cfg_attr":
            # Predicate is the first top-level comma-separated argument
            depth = 0
            pred_end = len(inner)
            for idx, ch in enumerate(inner):
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth -= 1
                elif ch == "," and depth == 0:
                    pred_end = idx
                    break
            pred = inner[:pred_end]
        else:
            pred = inner
        if _cfg_predicate_bypasses_verus(pred):
            line_no = stripped.count("\n", 0, m.start()) + 1
            print(
                f"ERROR [E_VERUS_CFG_BYPASS_FORBIDDEN]: forbidden Verus-bypassing cfg predicate "
                f"`{pred.strip()}` outside test module or noble_pcc_elf_core re-export at {norm_path}:{line_no}",
                file=sys.stderr,
            )
            sys.exit(1)
PY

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

if [[ "${VERIFIED_COUNT}" -lt 949 ]]; then
    echo "ERROR: Verus verified ${VERIFIED_COUNT} items (expected >= 949)" >&2
    exit 1
fi

REQUIRED_FUNCS=(
    "lib::elf64_loader::read_u16_le"
    "lib::elf64_loader::read_u32_le"
    "lib::elf64_loader::read_u64_le"
    "lib::elf64_loader::parse_elf64_header"
    "lib::elf64_loader::validate_pt_load_geometry"
    "lib::elf64_loader::validate_pvh_physical_placement"
    "lib::elf64_loader::find_containing_pt_load"
    "lib::elf64_loader::elf_sysv_hash"
    "lib::elf64_loader::elf_gnu_hash"
    "lib::elf64_loader::validate_static_pvh_phdr_and_shdr"
    "lib::elf64_loader::validate_dynamic_carrier_header_and_pt_loads"
    "lib::dag_scc_core::validate_ind_block_membership"
    "lib::dag_scc_core::validate_quot_eq_single_ctor"
    "lib::dag_scc_core::is_valid_delta_str_segment"
    "lib::dag_scc_core::is_valid_struct_proj_target"
    "lib::dag_scc_core::lemma_valid_str_seg_never_hash_digits"
    "lib::bound_dominance_core::prove_affine_dominates_domain"
    "lib::bound_dominance_core::prove_affine_no_u64_overflow"
    "lib::bound_dominance_core::prove_nested_siblings_non_overlapping"
    "lib::interval_math::range_end_checked"
    "lib::interval_math::ranges_disjoint_checked"
    "lib::interval_math::ensure_ranges_disjoint"
    "lib::interval_math::merge_sorted_intervals_in_place"
    "lib::interval_math::validate_canonical_intervals"
    "lib::interval_math::point_in_canonical"
    "lib::interval_math::interval_contained_in_canonical"
    "lib::interval_math::compute_unverified_exec_bytes"
    "lib::interval_math::check_monotonic_unverified_gate"
    "lib::interval_math::lemma_canonical_pairwise_separated_pair"
    "lib::interval_math::lemma_canonical_pairwise_separated"
    "lib::interval_math::lemma_canonical_sum_bounded"
    "lib::interval_math::lemma_sorted_lo_monotonic"
    "lib::interval_math::lemma_canonical_interval_containment_equiv"
    "lib::interval_math::lemma_unverified_monotonic"
    "lib::extent_math::is_valid_pow2_align"
    "lib::extent_math::checked_nonnegative_i64"
    "lib::extent_math::half_open_ranges_disjoint"
    "lib::extent_math::check_ptr_nonnull_aligned_nowrap"
    "lib::extent_math::checked_const_access_end_bytes"
    "lib::extent_math::checked_loop_iter_extent_bytes"
    "lib::extent_math::checked_monotone_loop_acc_extent_bytes"
    "lib::extent_math::checked_stack_arena_range"
    "lib::extent_math::check_three_region_call_geometry"
    "lib::extent_math::lemma_half_open_disjoint_iff"
    "lib::extent_math::lemma_u128_stride_mul_no_overflow"
    "lib::extent_math::lemma_unbounded_constants_exact"
    "lib::extent_math::lemma_standard_pow2_aligns_valid"
    "lib::extent_math::lemma_loop_iter_exact_bound"
    "lib::extent_math::lemma_monotone_acc_le_step"
    "lib::extent_math::lemma_monotone_loop_acc_exact_bound"
    "lib::extent_math::lemma_three_region_valid_implies_pointwise_safety"
    "lib::linear_ring::init_linear_ring"
    "lib::linear_ring::ring_in_flight"
    "lib::linear_ring::ring_try_produce"
    "lib::linear_ring::ring_try_consume"
    "lib::linear_ring::validate_ring_ownership"
    "lib::linear_ring::lemma_owner_conservation"
    "lib::linear_ring::lemma_mask_in_bounds"
    "lib::linear_ring::lemma_wrapping_in_flight_produce"
    "lib::linear_ring::lemma_wrapping_in_flight_consume"
    "lib::linear_ring::lemma_full_cycle_preserves_conservation"
    "lib::cap_arena::attenuate_rights"
    "lib::cap_arena::validate_arena_table_disjoint"
    "lib::cap_arena::transfer_arena_ownership"
    "lib::cap_arena::lookup_cap_handle"
    "lib::cap_arena::delegate_cap_handle"
    "lib::cap_arena::revoke_cap_handle"
    "lib::cap_arena::scheme_kind_eq"
    "lib::cap_arena::validate_scheme_registry"
    "lib::cap_arena::lookup_scheme_provider"
    "lib::cap_arena::validate_cap_and_scheme_consistency"
    "lib::cap_arena::lemma_cap_right_constants_exact"
    "lib::cap_arena::lemma_attenuate_rights_monotone"
    "lib::cap_arena::lemma_delegate_rights_subset"
    "lib::cap_arena::lemma_valid_arena_table_unique_owner"
    "lib::cap_arena::lemma_transfer_preserves_arena_count"
    "lib::ca_fs::blocks_for_bytes"
    "lib::ca_fs::validate_superblock"
    "lib::ca_fs::validate_cafs_extents"
    "lib::ca_fs::plan_append_extent"
    "lib::ca_fs::lemma_append_disjoint_from_committed"
    "lib::mesh_proto::mesh_op_from_u8"
    "lib::mesh_proto::mesh_op_to_u8"
    "lib::mesh_proto::encode_mesh_header"
    "lib::mesh_proto::decode_mesh_header"
    "lib::mesh_proto::delegate_mesh_capability"
    "lib::mesh_proto::check_mesh_delegation_attenuated"
    "lib::mesh_proto::lemma_mesh_op_roundtrip"
    "lib::mesh_proto::lemma_mesh_header_roundtrip"
    "lib::mesh_proto::lemma_mesh_decode_canonical"
    "lib::mesh_proto::lemma_mesh_delegate_attenuates"
    "lib::mesh_proto::lemma_mesh_delegate_chain_subset"
    "lib::sip_loader::validate_sip_contract"
    "lib::sip_loader::validate_sip_admission"
    "lib::sip_loader::check_hotswap_subsumption"
    "lib::sip_loader::transition_migration_state"
    "lib::sip_loader::lemma_sip_arena_flags_exact"
    "lib::sip_loader::lemma_admitted_arenas_extend_valid_table"
    "lib::sip_loader::lemma_hotswap_subsumption_reflexive"
    "lib::sip_loader::lemma_hotswap_subsumption_transitive"
    "lib::sip_loader::lemma_no_skip_freeze"
    "lib::sip_loader::lemma_post_transfer_step_closed"
    "lib::sip_loader::lemma_no_split_brain_after_transfer"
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
    "lib::pvh_pt_audit::audit_static_pvh_boot_image_strict_ro_pt"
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
    "lib::admission_core::check_witness_leakage_coherence_full"
    "lib::admission_core::checked_bound_add_u64"
    "lib::admission_core::checked_bound_mul_u64"
    "lib::admission_core::checked_bound_eval_affine"
    "lib::admission_core::validate_stack_bound_against_evidence"
    "lib::admission_core::validate_receipt_bound_authority_coupling"
    "lib::admission_core::validate_proof_commit_offline_gate"
    "lib::admission_core::lemma_required_props_monotone"
    "lib::admission_core::lemma_release_rejects_bounded_domain"
    "lib::admission_core::lemma_nested_leakage_monotone_transitive"
    "lib::admission_core::lemma_witness_leakage_coherent_full_implies_basic"
    "lib::linked_window_core::validate_callee_placement_window"
    "lib::linked_window_core::check_composed_stack_budget"
    "lib::linked_window_core::check_inclusive_step_sum"
    "lib::linked_window_core::lemma_placement_window_pointwise_subset"
    "lib::npkg_header_core::validate_npkg_header_geometry"
    "lib::npkg_header_core::validate_npkg_v2_slice_entry"
    "lib::npkg_header_core::validate_npkg_file_sections_disjoint"
    "lib::npkg_header_core::lemma_npkg_header_geometry_contained"
    "lib::npkg_header_core::lemma_npkg_v2_slice_entry_contained"
    "lib::wx_hotswap_core::WxPageSlot::base_vaddr"
    "lib::wx_hotswap_core::WxPageSlot::num_pages"
    "lib::wx_hotswap_core::WxPageSlot::code_len"
    "lib::wx_hotswap_core::WxPageSlot::generation"
    "lib::wx_hotswap_core::WxPageSlot::perm"
    "lib::wx_hotswap_core::WxPageSlot::admission_verified"
    "lib::wx_hotswap_core::WxPageSlot::bytes_hash_matched"
    "lib::wx_hotswap_core::WxPageSlot::tlb_flushed"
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
    "lib::nld1_nfat_core::validate_nld1_base_decl_count"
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
    "lib::store_link_core::parse_nsto_dep_record"
    "lib::store_link_core::check_hotswap_dep_not_evicted"
    "lib::store_link_core::validate_nsto_dep_graph_acyclic"
    "lib::store_link_core::lemma_topological_rank_implies_no_directed_cycle"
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
    "lib::text_early_cutoff::Blake3HasherNoStd::default"
    "lib::text_early_cutoff::Blake3HasherNoStd::new"
    "lib::text_early_cutoff::Blake3HasherNoStd::update"
    "lib::text_early_cutoff::Blake3HasherNoStd::finalize"
    "lib::text_early_cutoff::TextManifestDigestV1::compute"
    "lib::text_early_cutoff::TextManifestDigestV1::from_text_and_manifest_digest"
    "lib::text_early_cutoff::TextManifestDigestV1::from_digests"
    "lib::text_early_cutoff::TextManifestDigestV1::verify_integrity"
    "lib::text_early_cutoff::blake3_hash_nostd"
    "lib::text_early_cutoff::compute_text_manifest_digest"
    "lib::text_early_cutoff::text_manifest_digest_from_text_and_manifest_digest"
    "lib::text_early_cutoff::text_manifest_digest_from_digests"
    "lib::text_early_cutoff::verify_text_manifest_digest_integrity"
    "lib::text_early_cutoff::evaluate_floating_npkg_cutoff"
    "lib::text_early_cutoff::evaluate_floating_npkg_cutoff_from_bytes"
    "lib::hss_state_core::validate_hss_leaf_cursor"
    "lib::hss_state_core::advance_hss_leaf_cursor"
    "lib::hss_state_core::verify_journal_matches_cursor"
    "lib::hss_state_core::verify_child_cache_matches_l0"
    "lib::hss_state_core::lemma_hss_cursor_bijection"
    "lib::hss_state_core::lemma_hss_lex_strict_order"
    "lib::hss_state_core::lemma_hss_sequence_strictly_increasing"
    "lib::egress_core::normalize_posix_path_segments"
    "lib::egress_core::classify_sensitive_normalized_path"
    "lib::egress_core::is_sensitive_normalized_path"
    "lib::egress_core::has_url_authority_at_sign"
    "lib::egress_core::invisible_utf8_confusable_len_at"
    "lib::egress_core::strip_invisible_utf8_confusables"
    "lib::egress_core::lemma_normalized_has_no_dot_segments"
    "lib::egress_core::lemma_url_authority_at_sign_catches_userinfo"
    "lib::egress_core::lemma_strip_invisible_utf8_skips_soft_hyphen"
    "lib::dossier_gate_core::check_mutation_kill_gate"
    "lib::dossier_gate_core::check_upper_bound_grade_subsumption"
    "lib::dossier_gate_core::check_float_mode_subsumption"
    "lib::dossier_gate_core::check_sparse_grade_subsumption"
    "lib::dossier_gate_core::lemma_sparse_grade_subsumption_reflexive"
    "lib::dossier_gate_core::lemma_sparse_grade_subsumption_transitive"
    "lib::canonical_encode_core::encode_lp_frame"
    "lib::canonical_encode_core::decode_lp_frame"
    "lib::canonical_encode_core::encode_lp_pair"
    "lib::canonical_encode_core::lemma_lp_frame_roundtrip_with_suffix"
    "lib::canonical_encode_core::lemma_lp_frame_roundtrip"
    "lib::canonical_encode_core::lemma_lp_frame_injective"
    "lib::canonical_encode_core::lemma_lp_pair_injective"
)

# Assert 100% of top-level production `pub fn`s across all verified modules are listed in REQUIRED_FUNCS.
python3 - "${SCRIPT_DIR}" "${REPO_ROOT}" "${REQUIRED_FUNCS[@]}" <<'PY'
import importlib.util
import os
import re
import sys

script_dir, repo_root = sys.argv[1], sys.argv[2]
required_set = set(sys.argv[3:])

spec = importlib.util.spec_from_file_location(
    "vrp", os.path.join(script_dir, "verus-reviewed-properties.py")
)
vrp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vrp)

modules = vrp.discover_modules(repo_root)
pub_fn_re = re.compile(r"^pub(?:\([^)]*\))?\s+(?:const\s+)?fn\s+(\w+)\b", re.M)
missing = []
for mod, path in sorted(modules.items()):
    raw = open(path, encoding="utf-8").read()
    _, stripped = vrp.strip_test_modules(raw)
    for m in pub_fn_re.finditer(stripped):
        key = f"lib::{mod}::{m.group(1)}"
        if key not in required_set:
            missing.append(key)
if missing:
    print(
        f"ERROR [E_VERUS_PUB_FN_OMITTED]: production pub fn(s) missing from REQUIRED_FUNCS: {missing}",
        file=sys.stderr,
    )
    sys.exit(1)
PY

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
# a postcondition, spec helper, or security constant is weakened, so the exact
# reviewed contract surface + spec fn bodies + pub consts are pinned separately
# and any drift is a review event, not an automatic pass.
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
        10) echo "ERROR [E_VERUS_REVIEWED_ROSTER_INCOMPLETE]: add reviewed-property pins for every required production obligation / spec fn / const" >&2 ;;
        11) echo "ERROR [E_VERUS_REVIEWED_ROSTER_UNEXPECTED]: remove stale reviewed-property pins or restore the reviewed roster" >&2 ;;
        12) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_DRIFT]: reviewed Verus contract surface / spec fn / const changed; re-review and deliberately update ${REVIEWED_PINS}" >&2 ;;
        13) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_UNEXTRACTABLE]: cannot extract a reviewed contract for a required obligation" >&2 ;;
        *) echo "ERROR [E_VERUS_REVIEWED_PROPERTY_CHECK_FAILED]: reviewed-property checker exited ${REVIEWED_EXIT}" >&2 ;;
    esac
    exit 1
fi

SPEC_COUNT="$(jq -r '.reviewed_spec_fns' "${REVIEWED_JSON}")"
CONST_COUNT="$(jq -r '.reviewed_consts' "${REVIEWED_JSON}")"

# Strict `syn` + `proc_macro2` AST-based Verus hygiene, module-parity, and pin gate.
AST_AUDIT_JSON="${OUT_DIR}/verus-ast-audit.json"
set +e
if [[ -n "${NOBLE_CI_GATES_BIN:-}" && -x "${NOBLE_CI_GATES_BIN}" ]]; then
    "${NOBLE_CI_GATES_BIN}" verus-ast-audit \
        --repo-root "${REPO_ROOT}" \
        --pins "${REVIEWED_PINS}" \
        --strict-pin-tokens > "${AST_AUDIT_JSON}"
    AST_EXIT=$?
elif command -v cargo >/dev/null 2>&1; then
    cargo run --quiet --offline --manifest-path "${REPO_ROOT}/Cargo.toml" -p noble-ci-gates -- \
        verus-ast-audit \
        --repo-root "${REPO_ROOT}" \
        --pins "${REVIEWED_PINS}" \
        --strict-pin-tokens > "${AST_AUDIT_JSON}"
    AST_EXIT=$?
elif [[ -x "${REPO_ROOT}/target/release/noble-ci-gates" ]]; then
    "${REPO_ROOT}/target/release/noble-ci-gates" verus-ast-audit \
        --repo-root "${REPO_ROOT}" \
        --pins "${REVIEWED_PINS}" \
        --strict-pin-tokens > "${AST_AUDIT_JSON}"
    AST_EXIT=$?
elif [[ -x "${REPO_ROOT}/target/debug/noble-ci-gates" ]]; then
    "${REPO_ROOT}/target/debug/noble-ci-gates" verus-ast-audit \
        --repo-root "${REPO_ROOT}" \
        --pins "${REVIEWED_PINS}" \
        --strict-pin-tokens > "${AST_AUDIT_JSON}"
    AST_EXIT=$?
else
    echo "ERROR [E_VERUS_AST_AUDIT_MISSING]: neither NOBLE_CI_GATES_BIN nor cargo nor target/*/noble-ci-gates is available" >&2
    exit 1
fi
set -e
if [[ ${AST_EXIT} -ne 0 ]]; then
    cat "${AST_AUDIT_JSON}" >&2
    echo "ERROR [E_VERUS_AST_AUDIT_FAILED]: noble-ci-gates verus-ast-audit (strict mode) exited ${AST_EXIT}" >&2
    exit 1
fi
AST_STATUS="$(jq -r '.status' "${AST_AUDIT_JSON}")"
AST_TRUNCATED="$(jq -r '.legacy_python_truncated_pins | length' "${AST_AUDIT_JSON}")"
if [[ "${AST_STATUS}" != "pass" || "${AST_TRUNCATED}" != "0" ]]; then
    cat "${AST_AUDIT_JSON}" >&2
    echo "ERROR [E_VERUS_AST_AUDIT_FAILED]: verus-ast-audit status=${AST_STATUS}, legacy_python_truncated_pins=${AST_TRUNCATED}" >&2
    exit 1
fi

if [[ "${ALLOW_UNPINNED}" -eq 1 ]]; then
    echo "PASS [UNPINNED-DIAGNOSTIC]: Verus verified ${VERIFIED_COUNT} items (0 errors), all ${#REQUIRED_FUNCS[@]} named obligations, ${#REQUIRED_FUNCS[@]} reviewed-property pins + ${SPEC_COUNT} spec_fns + ${CONST_COUNT} consts, and strict verus-ast-audit (0 truncated pins) (UNPINNED — NOT RELEASE ELIGIBLE)."
else
    echo "PASS [PINNED-CLOSURE]: Verus verified ${VERIFIED_COUNT} items (0 errors), ${#PINNED_CLOSURE_SHA256[@]} pinned closure artifacts, all ${#REQUIRED_FUNCS[@]} named production obligations, ${#REQUIRED_FUNCS[@]} independent reviewed-property pins + ${SPEC_COUNT} spec_fns + ${CONST_COUNT} consts, and strict verus-ast-audit (0 truncated pins)."
fi
