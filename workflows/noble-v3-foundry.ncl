# Typed Lattice DAG: Noble v3.0 Pillar #1 — Autonomous `noble-foundry` Closed Loop
# & RFC / FIPS / SP-800 Standards End-to-End `.npkg` v3 Bridge.
#
# Chains two parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   0. `spec-dossier-foundry-bridge` : `noble-spec-dossier` `foundry_bridge` verifying all 11/11
#                                      canonical RFC/FIPS/SP-800 dossiers (`mutation_kill_rate_bps == 10_000`,
#                                      pinned `NobleStandardsSpecLib.lean` theorems, fail-closed negative controls)
#   1. `iroh-foundry-daemon-e2e`     : `noble-iroh-store` `foundry_daemon` live multi-round autonomous
#                                      tournament + 4 KiB `bao-tree` chunk-#0 packet-#1 tamper rejection +
#                                      consumer-bound `#![no_std]` `NoStdLeanKernel` CIC replay +
#                                      `SpecHandle(FrozenSpecId)` W^X hot-swap via `RevocableExecMemoryPort`
#                                      (`active_rx_region_count == 1`, zero RX leaks) + 77-attack rejection
#                                      across ALL 11/11 canonical RFC/FIPS/SP-800/ITU-T standards via
#                                      `foundry-run --standard all` (real code-bound x86-64 ISA-refinement
#                                      proofs, including BLAKE3 473 B AVX2 -> 427 B AVX-512 EVEX hot-swap),
#                                      while unknown standards refuse fail-closed with
#                                      `E_FOUNDRY_NO_CODE_BOUND_PROOFS`
#
# Validate:
#   nickel typecheck workflows/noble-v3-foundry.ncl
#   lattice --data-dir "$HOME/.cache/noble-v3-lattice-foundry" import workflows/noble-v3-foundry.ncl
# Run:
#   lattice --data-dir "$HOME/.cache/noble-v3-lattice-foundry" run noble-v3-foundry --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let foundry_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id foundry_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-v3-foundry",
      description = "Noble v3.0 Pillar #1 typed Lattice DAG validating the 11/11 RFC/FIPS/SP-800 Dossier-to-Foundry Frozen Contract Bridge and the live zero-trust autonomous noble-foundry closed loop (4 KiB bao-tree, NoStdLeanKernel CIC replay, SpecMarketIndex Pareto tournament, SpecHandle W^X hot-swap, 7-attack fail-closed suite over code-bound proofs, and BLAKE3 hash-chained audit ledger).",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-17T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "spec-dossier-foundry-bridge" 0 0 0,
      shared.shell_node 1 "iroh-foundry-daemon-e2e" 0 1 4,
      shared.merge_node
        2
        "collect-foundry-gates"
        1
        0
        [
          shared.port 20 "dossier_bridge_gate" "any",
          shared.port 21 "foundry_daemon_gate" "any",
        ]
        24,
      shared.shell_node 3 "evaluate-foundry-gate" 2 0 30,
      shared.condition_node 4 "foundry-gate" 3 0 40 41 42,
      shared.shell_node 5 "foundry-pass" 4 0 50,
      shared.shell_node 6 "foundry-fail" 4 1 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Verify 11/11 canonical RFC/FIPS/SP-800 standards dossiers via `foundry_bridge`.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-foundry}"
        cargo --offline test -p noble-spec-dossier -- foundry_bridge >&2
        cargo --offline test -p noble-spec-dossier --test standards_spec_binding >&2
        printf 'dossier-foundry-bridge-11-of-11-ok\n'
      "%,

      # Stage 1: Verify live autonomous foundry closed loop across ALL 11/11 canonical standards (77/77 attacks rejected), W^X hot-swap & fail-closed CLI refusal.
      run_stage 1 1200 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-foundry}"
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml -- foundry_daemon >&2
        # Real code-bound x86-64 ISA-refinement Foundry cycle across ALL 11/11 canonical standards (77 fail-closed attacks).
        CLI_OUT="$(cargo --offline run --release --quiet --manifest-path tools/noble-iroh-store/Cargo.toml --bin noble-iroh-store -- foundry-run --standard all --repo-root .)"
        printf '%s\n' "$CLI_OUT" | grep -Fq '"standards_verified": 11'
        printf '%s\n' "$CLI_OUT" | grep -Fq '"total_attacks_rejected": 77'
        printf '%s\n' "$CLI_OUT" | grep -Fq '"all_isa_refinement_replayed": true'
        # Unknown/unproved standards must still refuse fail-closed.
        if CLI_ERR="$(cargo --offline run --release --quiet --manifest-path tools/noble-iroh-store/Cargo.toml --bin noble-iroh-store -- foundry-run --standard unknown_unproved_std --repo-root . 2>&1)"; then
          printf 'foundry-run unexpectedly succeeded for unknown_unproved_std without code-bound proofs\n' >&2
          exit 1
        fi
        printf '%s\n' "$CLI_ERR" | grep -Fq 'E_FOUNDRY_NO_CODE_BOUND_PROOFS'
        # Compositional .nsto DAG linking + zero-reproof BLAKE3 leaf hot-swap (473 B AVX2 -> 427 B AVX-512 EVEX).
        DAG_TMP="$(mktemp -d "${TMPDIR:-/tmp}/noble-v3-dag-XXXXXX")"
        trap 'rm -rf "$DAG_TMP"' EXIT
        DAG_OUT="$(cargo --offline run --release --quiet --manifest-path tools/noble-iroh-store/Cargo.toml --bin noble-iroh-store -- hotswap-leaf --store-dir "$DAG_TMP" --repo-root . --standard blake3 --json)"
        printf '%s\n' "$DAG_OUT" | grep -Fq '"parent_reproved": false'
        printf '%s\n' "$DAG_OUT" | grep -Fq '"early_cutoff": "caller_admitted_under_tighter_callee"'
        printf '%s\n' "$DAG_OUT" | grep -Fq '"verus_zero_reproof_hotswap_verified": true'
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml --test composed_blake3_dag_hotswap_e2e >&2
        printf 'iroh-foundry-daemon-e2e-ok\n'
      "%,

      # Stage 2: Native Lattice Merge collecting both foundry verification stages.
      shared.merge_config 2 ["dossier_bridge_gate", "foundry_daemon_gate"],

      # Stage 3: Fail-closed gate evaluator verifying both sentinels.
      run_stage 3 120 true m%"
        set -eu
        MERGED="$(cat)"
        for token in dossier-foundry-bridge-11-of-11-ok iroh-foundry-daemon-e2e-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf 'GATE_FAIL missing=%s\n' "$token"
            exit 0
          fi
        done
        printf 'GATE_PASS all_noble_v3_foundry_gates_verified\n'
      "%,

      # Stage 4: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 4 shared.fail_closed_branches,

      # Stage 5: Commit-bound PASS summary.
      run_stage 5 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-v3-foundry-gate/v1","status":"PASS","git_commit":"%s","standards_verified":11,"attacks_rejected":77,"verdict":"all_noble_v3_foundry_gates_passed"}\n' "$HEAD_SHA"
      "%%,

      # Stage 6: Fail-closed denial terminal node.
      run_stage 6 60 true m%"
        set -eu
        echo "noble-v3-foundry-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
