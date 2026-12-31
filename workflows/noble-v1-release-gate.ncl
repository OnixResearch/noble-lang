# Typed Lattice DAG: Noble `v1.0` Production-Readiness Release Certification Gate
#
# Chains four parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed release gate on one clean commit (`r[V1GATE-CI-01]`):
#   0. `verify-verus`               : `cargo --offline xtask verify-verus` (13 pinned closure hashes,
#                                     16,275+ verified across 6 TCB crates, 0 errors, 7,406/7,406
#                                     pinned obligations, strict verus-ast-audit)
#                                     + Vermilion 49-module roster parity check
#   1. `hygiene-posix-ledger`       : `check-tcb-hygiene` (23/23, zero-headroom ratchet ledger)
#                                     + `ratchet-scorecard --check-monotonic-against origin/main`
#                                     + `readme --check`
#                                     + `check-zero-posix` (7/7)
#                                     + `check-tcb-rule-ledger` (0 errors)
#                                     + `lean-core-uniqueness` (0 violations)
#                                     + `lap-constructor-audit` (0 violations)
#   2. `diff-fuzz-and-spec-verified`: `diff-fuzz-5-verifiers --seed 53 --cases 250` (250/250, 0 divergences)
#                                     + `.npkg` v3 / `release_bundle_spec_verified` / `wasm_t2_admission`
#                                     + `noble-spec-dossier` (11/11 standards)
#                                     + `shared_ra_tests` (68/68 corpus + 6,000 Zen 5 PROT_NONE)
#                                     + `vc_cert_solver_tests` (live Lean 4.35 LIA/CC/Bitmask lifting)
#                                     + UCM/store/QUIC prod suites (`noble-store-core`, `ucm_cli_e2e`,
#                                       `ucm_prove_test_cli_e2e`, `ucm_iroh_p2p_e2e`, `ucm_cache_sync_e2e`,
#                                       `ucm_remote_compute_e2e`, `ucm_ops_lan_execd_e2e`, `ucm_quic_scale_soak_e2e`)
#   3. `flake-vein-and-cairn`       : clean-tree check (`REQUIRE_CLEAN_TREE=1`)
#                                     + `nix eval --offline .#checks.x86_64-linux` (>= 72 checks)
#                                     + `vein --check-schema-drift --fail-on-schema-drift` (0 TCB drift)
#                                     + `cairn doctor --root . --json` (`validation_issue_count == 0`)
#
# Validate:
#   nickel typecheck workflows/noble-v1-release-gate.ncl
#   lattice import workflows/noble-v1-release-gate.ncl
# Run:
#   lattice run noble-v1-release-gate --allow-local-effects --env REQUIRE_CLEAN_TREE=1
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let gate_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
  { key = "REQUIRE_CLEAN_TREE", value = "1" },
  { key = "VEIN_BIN", value = "vein" },
  { key = "CAIRN_BIN", value = "cairn" },
  { key = "NIX_BIN", value = "nix" },
  { key = "VEIN_CONFIG", value = ".vein.toml" },
  {
    key = "TCB_CRATES",
    value = "crates/noble-pcc-elf-core crates/noble-pcc-core crates/noble-verify-core crates/noble-witness-check crates/noble-ssa-ast crates/noble-pcc",
  },
  {
    key = "TOOL_CRATES",
    value = "tools/noble-execd tools/noble-human-signer tools/noble-iroh-store tools/noble-pack",
  },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id gate_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-v1-release-gate",
      description = "Unified clean-tree Noble v1.1.1 production-readiness release certification DAG chaining Verus 16,275+ pinned closure (7,406/7,406 obligations), 23/23 TCB hygiene, monotonic ratchet-scorecard, readme --check, 7/7 Zero-POSIX, rule ledger, lean-core-uniqueness, LAP audit, 250/250 5-verifier diff-fuzz, spec_verified .npkg v3 / standards / FastVC / UCM store & Iroh QUIC suites, 72+ Nix flake checks, Vein zero-drift, and Cairn doctor.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-30T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "verify-verus" 0 0 0,
      shared.shell_node 1 "hygiene-posix-ledger" 0 1 4,
      shared.shell_node 2 "diff-fuzz-and-spec-verified" 0 2 8,
      shared.shell_node 3 "flake-vein-and-cairn" 0 3 12,
      shared.merge_node
        4
        "collect-release-gates"
        1
        1
        [
          shared.port 20 "verus_gate" "any",
          shared.port 21 "hygiene_gate" "any",
          shared.port 22 "diff_fuzz_gate" "any",
          shared.port 23 "flake_vein_gate" "any",
        ]
        24,
      shared.shell_node 5 "evaluate-release-gate" 2 1 30,
      shared.condition_node 6 "release-gate" 3 1 40 41 42,
      shared.shell_node 7 "release-pass" 4 0 50,
      shared.shell_node 8 "release-fail" 4 2 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 9 22,
      shared.edge 13 23,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Verus pinned closure + Vermilion 49-module roster parity.
      run_stage 0 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        RUST_OUT="$("$NIX_BIN" eval --raw --offline .#packages.x86_64-linux.rust 2>/dev/null || true)"
        if [ -n "$RUST_OUT" ] && [ -x "$RUST_OUT/bin/cargo" ]; then
          export PATH="$RUST_OUT/bin:$PATH"
        fi
        cargo --offline xtask verify-verus >&2
        cargo test --offline -p xtask --lib -- vermilion >&2
        printf 'verus-gate-ok\n'
      "%,

      # Stage 1: TCB hygiene (23/23), monotonic ratchet scorecard, README sync, Zero-POSIX (7/7), rule ledger, Lean uniqueness, LAP audit.
      run_stage 1 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        RUST_OUT="$("$NIX_BIN" eval --raw --offline .#packages.x86_64-linux.rust 2>/dev/null || true)"
        if [ -n "$RUST_OUT" ] && [ -x "$RUST_OUT/bin/cargo" ]; then
          export PATH="$RUST_OUT/bin:$PATH"
        fi
        cargo --offline xtask check-tcb-hygiene >&2
        cargo --offline xtask ratchet-scorecard --check-monotonic-against origin/main >&2
        cargo --offline xtask readme --check >&2
        cargo --offline xtask check-zero-posix >&2
        cargo run --offline -p noble-ci-gates -- check-tcb-rule-ledger >&2
        cargo run --offline -p noble-ci-gates -- lean-core-uniqueness >&2
        cargo run --offline -p noble-ci-gates -- lap-constructor-audit >&2
        printf 'hygiene-gate-ok\n'
      "%,

      # Stage 2: 5-verifier diff-fuzz (250/250), .npkg v3 & spec_verified bundles, standards dossiers, shared_ra, FastVC, and UCM/store/QUIC prod suites.
      run_stage 2 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        RUST_OUT="$("$NIX_BIN" eval --raw --offline .#packages.x86_64-linux.rust 2>/dev/null || true)"
        if [ -n "$RUST_OUT" ] && [ -x "$RUST_OUT/bin/cargo" ]; then
          export PATH="$RUST_OUT/bin:$PATH"
        fi
        BUN_OUT="$("$NIX_BIN" eval --raw --offline .#packages.x86_64-linux.bun 2>/dev/null || true)"
        if [ -n "$BUN_OUT" ] && [ -x "$BUN_OUT/bin/bun" ]; then
          export PATH="$BUN_OUT/bin:$PATH"
        fi
        if [ -z "${NOBLE_TOOLCHAIN_DIR:-}" ] && [ -f pins/verifier-toolchain.json ]; then
          NOBLE_TOOLCHAIN_DIR="$(jq -r '.nix_store_prefix' pins/verifier-toolchain.json)"
          export NOBLE_TOOLCHAIN_DIR
        fi
        if [ -n "${NOBLE_TOOLCHAIN_DIR:-}" ] && [ -d "${NOBLE_TOOLCHAIN_DIR%/}/bin" ]; then
          export NOBLE_LEAN_BIN_DIR="${NOBLE_TOOLCHAIN_DIR%/}/bin"
          export PATH="$NOBLE_LEAN_BIN_DIR:$PATH"
        fi
        cargo build --offline --release -p noble-witness-check >&2
        cargo --offline xtask diff-fuzz-5-verifiers --seed 53 --cases 250 >&2
        cargo test --offline -p noble-witness-check --test npkg_v3_and_release_defaults --test keyless_artifact_pins --test npkg_conformance_v1 --test witness_check_cli >&2
        cargo test --offline -p noble-spec-dossier >&2
        cargo test --offline -p noble-lower --test shared_ra_tests --test vc_cert_solver_tests --test superopt_portfolio_zen5_e2e --test pvh_v12_c_shell_burndown >&2
        cargo test --offline -p noble-ssa --test effect_handlers_e2e --test lexical_borrow_e2e --test par_split_mut_e2e --test structured_frontend_e2e >&2
        cargo test --offline -p noble-verify-core --test bytearray_reflect_e2e >&2
        cargo test --offline -p noble-store-core >&2
        if [ -z "${NOBLE_Z3_BIN:-}" ]; then
          if command -v z3 >/dev/null 2>&1; then
            NOBLE_Z3_BIN="$(command -v z3)"
          elif [ -n "${VERUS_Z3_PATH:-}" ] && [ -x "${VERUS_Z3_PATH}" ]; then
            NOBLE_Z3_BIN="${VERUS_Z3_PATH}"
          elif command -v verus >/dev/null 2>&1; then
            VERUS_CAND="$(dirname "$(command -v verus)")/../libexec/verus/z3"
            if [ -x "$VERUS_CAND" ]; then
              NOBLE_Z3_BIN="$VERUS_CAND"
            fi
          fi
          if [ -z "${NOBLE_Z3_BIN:-}" ]; then
            Z3_OUT="$("$NIX_BIN" eval --raw --offline .#packages.x86_64-linux.z3 2>/dev/null || true)"
            if [ -n "$Z3_OUT" ] && [ -x "$Z3_OUT/bin/z3" ]; then
              NOBLE_Z3_BIN="$Z3_OUT/bin/z3"
            fi
          fi
          if [ -n "${NOBLE_Z3_BIN:-}" ]; then
            export NOBLE_Z3_BIN
          fi
        fi
        cargo test --offline -p noble-tools --test ucm_cli_e2e --test ucm_prove_test_cli_e2e --test ucm_lsp_e2e --test stdlib_ffi_stage0_crosscheck_e2e --test z3_contract_oracle_e2e --test evolve_cli_e2e >&2
        cargo test --offline --manifest-path tools/noble-pack/Cargo.toml >&2
        cargo test --offline --manifest-path tools/noble-execd/Cargo.toml --test exec_json_receipt_e2e >&2
        cargo test --offline --manifest-path tools/noble-verify-abi/Cargo.toml --test admit_open_v3_e2e >&2
        cargo test --offline --manifest-path tools/noble-iroh-store/Cargo.toml --test ucm_iroh_p2p_e2e --test ucm_cache_sync_e2e --test ucm_remote_compute_e2e --test ucm_ops_lan_execd_e2e --test ucm_quic_scale_soak_e2e --test ucm_execd_tailscale_integration_e2e --test ucm_iroh_native_multiplex_e2e --test fleet_dogfood_v12_e2e >&2
        printf 'diff-fuzz-gate-ok\n'
      "%,

      # Stage 3: Clean-tree guard, 72+ Nix flake checks, Vein zero-schema-drift, and Cairn doctor (0 validation issues).
      run_stage 3 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ "${REQUIRE_CLEAN_TREE:-1}" = "1" ]; then
          DIRTY="$(git status --porcelain)"
          if [ -n "$DIRTY" ]; then
            echo "ERROR: dirty working tree rejected under REQUIRE_CLEAN_TREE=1:" >&2
            printf '%s\n' "$DIRTY" >&2
            exit 2
          fi
        fi
        RAW_CHECKS="$("$NIX_BIN" eval --offline .#checks.x86_64-linux --apply 'c: builtins.length (builtins.attrNames c)')"
        case "$RAW_CHECKS" in
          *[!0-9]*|"")
            CHECK_COUNT="$(printf '%s\n' "$RAW_CHECKS" | grep -o '= <CODE>;' | wc -l | tr -d '[:space:]')"
            ;;
          *)
            CHECK_COUNT="$RAW_CHECKS"
            ;;
        esac
        if [ "$CHECK_COUNT" -lt 75 ]; then
          echo "ERROR: expected >= 75 Nix flake checks, got $CHECK_COUNT" >&2
          exit 2
        fi
        SCRATCH="$(mktemp -d)"
        trap 'rm -rf "$SCRATCH"' EXIT
        # shellcheck disable=SC2086
        "$VEIN_BIN" --config "$VEIN_CONFIG" --exclude "**/*_bench.c" --json --check-schema-drift --fail-on-schema-drift $TCB_CRATES $TOOL_CRATES > "$SCRATCH/schema-drift.json"
        "$CAIRN_BIN" doctor --root . > "$SCRATCH/cairn-doctor.json"
        DRIFTED="$(jq -r '(.report // .).drifted_groups // -1' "$SCRATCH/schema-drift.json")"
        SCHEMAS="$(jq -r '(.report // .).schemas_extracted // 0' "$SCRATCH/schema-drift.json")"
        if [ "$DRIFTED" != "0" ]; then
          echo "ERROR: Vein schema drift non-zero: $DRIFTED" >&2
          exit 2
        fi
        ISSUES="$(jq -r '.validation_issue_count // -1' "$SCRATCH/cairn-doctor.json")"
        if [ "$ISSUES" != "0" ]; then
          echo "ERROR: Cairn validation_issue_count non-zero: $ISSUES" >&2
          exit 2
        fi
        echo "flake_checks_ok count=$CHECK_COUNT vein_schemas=$SCHEMAS vein_drifted_groups=0 cairn_validation_issues=0" >&2
        printf 'flake-vein-gate-ok\n'
      "%,

      # Stage 4: Native Lattice Merge collecting all four release gates.
      shared.merge_config 4 ["verus_gate", "hygiene_gate", "diff_fuzz_gate", "flake_vein_gate"],

      # Stage 5: Fail-closed gate evaluator verifying all 4 sentinels.
      run_stage 5 120 true m%%"
        set -eu
        MERGED="$(cat)"
        for token in verus-gate-ok hygiene-gate-ok diff-fuzz-gate-ok flake-vein-gate-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf '{"verdict":"GATE_FAIL","missing":"%s","passed":false}\n' "$token"
            exit 0
          fi
        done
        printf '{"verdict":"GATE_PASS","detail":"all_4_v1_release_gates_verified","passed":true}\n'
      "%%,

      # Stage 6: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 6 shared.fail_closed_branches,

      # Stage 7: Commit-bound v1.0 release certification PASS summary.
      run_stage 7 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-v1-release-gate/v1","status":"PASS","git_commit":"%s","verdict":"all_v1_release_gates_passed"}\n' "$HEAD_SHA"
      "%%,

      # Stage 8: Fail-closed denial terminal node.
      run_stage 8 60 true m%"
        set -eu
        echo "v1-release-gate-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
