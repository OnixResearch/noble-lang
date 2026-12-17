# Typed Lattice DAG: Noble v2.0 Pillar #5 — Content-Addressed `spec_id` Superoptimization Market,
# 4 KiB `bao-tree` Incremental Streaming Verification, and Generation-Preserving Live W^X Hot-Swap.
#
# Chains three parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   0. `store-core-spec-market`        : `noble-store-core` `spec_market` tournament, canonical
#                                        LMS/HSS signing-message binding, subtype non-widening,
#                                        dev-key rejection, rollback & `#![no_std]` check
#   1. `iroh-store-bao-superopt-market`: `noble-iroh-store` 4 KiB `bao_stream_verify` (O(log N)
#                                        packet-#1 1-bit tamper rejection, lazy slot allocation,
#                                        sparse slice proofs), `superopt_market` cache-safe
#                                        eviction/rollback, and hardened `bao_cli_tests`
#   2. `embed-spec-hotswap`            : `noble-embed` `SpecHandle(FrozenSpecId)` live W^X hot-swap
#                                        (`1 -> 2`, `< 2 ms` single `NLD1` replay, 8-vector tamper/
#                                        non-widening rejection, zero leaked RX regions, monotonic
#                                        atomic rollback `2 -> 3 -> 4`) & `#![no_std]` check
#
# Validate:
#   nickel typecheck workflows/noble-spec-superopt-market.ncl
#   lattice import workflows/noble-spec-superopt-market.ncl
# Run:
#   lattice run noble-spec-superopt-market --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let market_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id market_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-spec-superopt-market",
      description = "End-to-end Noble v2.0 Pillar #5 DAG verifying zero-trust spec_id superoptimization market admission, 4 KiB bao-tree streaming tamper rejection, and SpecHandle live W^X hot-swap with sub-2ms NLD1 replay and atomic rollback.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-17T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "store-core-spec-market" 0 0 0,
      shared.shell_node 1 "iroh-store-bao-superopt-market" 0 1 4,
      shared.shell_node 2 "embed-spec-hotswap" 0 2 8,
      shared.merge_node
        3
        "collect-market-gates"
        1
        1
        [
          shared.port 20 "store_core_gate" "any",
          shared.port 21 "iroh_market_gate" "any",
          shared.port 22 "embed_hotswap_gate" "any",
        ]
        24,
      shared.shell_node 4 "evaluate-market-gate" 2 1 30,
      shared.condition_node 5 "market-gate" 3 1 40 41 42,
      shared.shell_node 6 "market-pass" 4 0 50,
      shared.shell_node 7 "market-fail" 4 2 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 9 22,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Zero-trust `#![no_std]` spec_id market core + Pareto/subtype tournament.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-market}"
        cargo --offline test -p noble-store-core -- spec_market >&2
        cargo --offline check --no-default-features -p noble-store-core --lib >&2
        printf 'store-core-market-ok\n'
      "%,

      # Stage 1: 4 KiB bao-tree streaming verification + permissionless superopt market store + CLI.
      run_stage 1 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-market}"
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml -- bao_stream_verify >&2
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml -- superopt_market >&2
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml --bin noble-iroh-store -- bao_cli_tests >&2
        printf 'iroh-market-ok\n'
      "%,

      # Stage 2: Generation-preserving SpecHandle(FrozenSpecId) live W^X hot-swap & rollback.
      run_stage 2 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-market}"
        cargo --offline test --release -p noble-embed --lib -- spec_hotswap >&2
        cargo --offline check --no-default-features -p noble-embed --lib >&2
        printf 'embed-hotswap-ok\n'
      "%,

      # Stage 3: Native Lattice Merge collecting all three verification stages.
      shared.merge_config 3 ["store_core_gate", "iroh_market_gate", "embed_hotswap_gate"],

      # Stage 4: Fail-closed gate evaluator verifying all 3 sentinels.
      run_stage 4 120 true m%"
        set -eu
        MERGED="$(cat)"
        for token in store-core-market-ok iroh-market-ok embed-hotswap-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf 'GATE_FAIL missing=%s\n' "$token"
            exit 0
          fi
        done
        printf 'GATE_PASS all_3_spec_superopt_market_gates_verified\n'
      "%,

      # Stage 5: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 5 shared.fail_closed_branches,

      # Stage 6: Commit-bound PASS summary.
      run_stage 6 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-spec-superopt-market/v1","status":"PASS","git_commit":"%s","verdict":"all_spec_superopt_market_gates_passed"}\n' "$HEAD_SHA"
      "%%,

      # Stage 7: Fail-closed denial terminal node.
      run_stage 7 60 true m%"
        set -eu
        echo "noble-spec-superopt-market-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
