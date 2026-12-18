# Typed Lattice DAG: Noble Production Foundry Fleet —
# Pinned `(spec_id, contract_id, abi_id)` Gossip Admission + Live Multi-Peer Iroh QUIC
# Foundry-to-`/store/index.json` Static-Mirror Bridge Verification Gate.
#
# Chains two parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   0. `gossip-spec-contract-admission` : `noble-iroh-store` `gossip_mesh` + `store_bridge`
#                                         unit & live QUIC pinned `(spec_id, contract_id, abi_id)`
#                                         admission + quarantine + strike rejection suite
#   1. `foundry-to-store-bridge-e2e`    : live multi-peer Iroh QUIC `foundry_bridge_e2e`
#                                         (autonomous foundry tournament -> pinned gossip admission ->
#                                         `/store/index.json` `noble-content-store/v1` bridge export ->
#                                         CLI parity -> spoofed spec/contract & corrupt blob rejection)
#
# Validate:
#   nickel typecheck workflows/noble-foundry-fleet.ncl
#   lattice --data-dir "$HOME/.cache/noble-lattice-foundry-fleet" import workflows/noble-foundry-fleet.ncl
# Run:
#   lattice --data-dir "$HOME/.cache/noble-lattice-foundry-fleet" run noble-foundry-fleet --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let fleet_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id fleet_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-foundry-fleet",
      description = "Noble production foundry fleet typed Lattice DAG validating pinned (spec_id, contract_id, abi_id) gossip_mesh admission, live multi-peer Iroh QUIC foundry-to-static-mirror /store/index.json bridge export (noble-content-store/v1), and fail-closed spoofed-identity and corrupt-blob negative controls.",
      created = "2026-12-18T00:00:00Z",
      modified = "2026-12-18T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "gossip-spec-contract-admission" 0 0 0,
      shared.shell_node 1 "foundry-to-store-bridge-e2e" 0 1 4,
      shared.merge_node
        2
        "collect-fleet-gates"
        1
        0
        [
          shared.port 20 "gossip_admission_gate" "any",
          shared.port 21 "foundry_bridge_e2e_gate" "any",
        ]
        24,
      shared.shell_node 3 "evaluate-fleet-gate" 2 0 30,
      shared.condition_node 4 "fleet-gate" 3 0 40 41 42,
      shared.shell_node 5 "fleet-pass" 4 0 50,
      shared.shell_node 6 "fleet-fail" 4 1 54,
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
      # Stage 0: Run `gossip_mesh` pinned `(spec_id, contract_id, abi_id)` admission & `store_bridge` suites.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-foundry-fleet}"
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml --lib gossip_mesh >&2
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml --lib store_bridge >&2
        printf 'gossip-spec-contract-admission-ok\n'
      "%,

      # Stage 1: Run live multi-peer Iroh QUIC `foundry_bridge_e2e` (foundry tournament -> gossip -> /store/index.json -> tamper rejection).
      run_stage 1 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-foundry-fleet}"
        cargo --offline test --manifest-path tools/noble-iroh-store/Cargo.toml --test foundry_bridge_e2e >&2
        printf 'foundry-to-store-bridge-e2e-ok\n'
      "%,

      # Stage 2: Native Lattice Merge collecting both fleet verification stages.
      shared.merge_config 2 ["gossip_admission_gate", "foundry_bridge_e2e_gate"],

      # Stage 3: Fail-closed gate evaluator verifying both stage sentinels.
      run_stage 3 120 true m%"
        set -eu
        MERGED="$(cat)"
        for token in gossip-spec-contract-admission-ok foundry-to-store-bridge-e2e-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf 'GATE_FAIL missing=%s\n' "$token"
            exit 0
          fi
        done
        printf 'GATE_PASS all_noble_foundry_fleet_gates_verified\n'
      "%,

      # Stage 4: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 4 shared.fail_closed_branches,

      # Stage 5: Commit-bound PASS summary.
      run_stage 5 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-foundry-fleet-gate/v1","status":"PASS","git_commit":"%s","verdict":"all_noble_foundry_fleet_gates_passed"}\n' "$HEAD_SHA"
      "%%,

      # Stage 6: Fail-closed denial terminal node.
      run_stage 6 60 true m%"
        set -eu
        echo "noble-foundry-fleet-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
