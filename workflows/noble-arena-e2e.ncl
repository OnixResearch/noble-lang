# Typed Lattice DAG: Noble Arena E2E Verification Gate.
#
# Builds `noble-arena` once in `--release --offline`, fans out 3 verification arms in
# parallel (live Rust E2E suite, headless `noble-arena run-demo` receipt generation, and
# `noble-lang.org/arena/` static site + XSS/CSP/verbatim-byte verification), merges all
# arms through a native Lattice `merge` node, and routes through a fail-closed `condition`
# PASS/FAIL gate.
#
# Topology:
#   0. `build-arena`          : `cargo --offline build --release --manifest-path tools/noble-arena/Cargo.toml`
#         |
#         +---> 1. `arena-e2e-tests`     (real .npkg v3 CIC replay, 3 Blue-AI hot-swaps, 9 Red-AI attacks, 2-way Iroh QUIC teleport, HTTP+SSE)
#         +---> 2. `arena-run-demo`      (`noble-arena run-demo --json` -> BLAKE3-sealed E2E receipt)
#         +---> 3. `arena-web-hud-verify` (`bun tools/site.mjs build` + `bun test tools/site.test.mjs` for `/arena/`)
#                   |
#                   v
#   4. `collect-arena-gates`  (native Lattice Merge)
#                   |
#                   v
#   5. `evaluate-arena-gate`  (verifies all 3 sentinels + zero-breach/zero-loss/integrity-ok receipt fields)
#                   |
#                   v
#   6. `arena-gate`           (native Lattice Condition: GATE_PASS vs GATE_FAIL)
#          |                  |
#          v                  v
#   7. `arena-pass`    8. `arena-fail`
#
# Validate:
#   nickel typecheck workflows/noble-arena-e2e.ncl
#   lattice --data-dir "$HOME/.cache/noble-lattice-arena-e2e" import workflows/noble-arena-e2e.ncl
# Run:
#   lattice --data-dir "$HOME/.cache/noble-lattice-arena-e2e" run noble-arena-e2e --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let arena_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
  { key = "NIX_ENFORCE_NO_NATIVE", value = "0" },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id arena_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-arena-e2e",
      description = "Typed Lattice DAG verifying Noble Arena E2E: live Pure .nssa SQLite .npkg v3, NoStdLeanKernel CIC replay, 3 Blue-AI hot-swaps, 9 Red-AI Ring-0 attacks, 2-way Iroh QUIC World teleport, HTTP/SSE server, and /arena/ web HUD.",
      created = "2026-12-19T00:00:00Z",
      modified = "2026-12-19T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "build-arena" 0 0 0,
      shared.shell_node 1 "arena-e2e-tests" 1 0 4,
      shared.shell_node 2 "arena-run-demo" 1 1 8,
      shared.shell_node 3 "arena-web-hud-verify" 1 2 12,
      shared.merge_node
        4
        "collect-arena-gates"
        2
        0
        [
          shared.port 20 "e2e_tests_gate" "any",
          shared.port 21 "run_demo_gate" "any",
          shared.port 22 "web_hud_gate" "any",
        ]
        24,
      shared.shell_node 5 "evaluate-arena-gate" 3 0 30,
      shared.condition_node 6 "arena-gate" 4 0 40 41 42,
      shared.shell_node 7 "arena-pass" 5 0 50,
      shared.shell_node 8 "arena-fail" 5 1 54,
    ],
    edges = [
      shared.edge 1 4,
      shared.edge 1 8,
      shared.edge 1 12,
      shared.edge 5 20,
      shared.edge 9 21,
      shared.edge 13 22,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Build `noble-arena` binary + E2E tests once in `--release --offline`.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-arena-e2e-target}"
        OUT_DIR="${NOBLE_ARENA_OUT_DIR:-$CARGO_TARGET_DIR/arena-e2e-artifacts}"
        mkdir -p "$OUT_DIR"
        cargo --offline build --release --manifest-path tools/noble-arena/Cargo.toml >&2
        cargo --offline test --release --no-run --manifest-path tools/noble-arena/Cargo.toml >&2
        printf 'build-arena-ok\n'
      "%,

      # Stage 1: Run full live Rust E2E suite (real .npkg v3 CIC replay, hot-swaps, red-team, Iroh QUIC teleport, HTTP+SSE).
      run_stage 1 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-arena-e2e-target}"
        cargo --offline test --release --manifest-path tools/noble-arena/Cargo.toml -- --nocapture >&2
        printf 'arena-e2e-tests-ok\n'
      "%,

      # Stage 2: Execute headless `noble-arena run-demo --json` and save BLAKE3-sealed E2E receipt.
      run_stage 2 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-arena-e2e-target}"
        OUT_DIR="${NOBLE_ARENA_OUT_DIR:-$CARGO_TARGET_DIR/arena-e2e-artifacts}"
        BIN="$CARGO_TARGET_DIR/release/noble-arena"
        "$BIN" run-demo --json --out "$OUT_DIR/arena-demo-receipt.json" >&2
        printf 'arena-run-demo-ok\n'
      "%,

      # Stage 3: Build static site and run `tools/site.test.mjs` verifying `/arena/` HTTP, zero XSS, CSP, and verbatim Lean bytes.
      run_stage 3 180 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-arena-e2e-target}"
        OUT_DIR="${NOBLE_ARENA_OUT_DIR:-$CARGO_TARGET_DIR/arena-e2e-artifacts}"
        BUN_BIN="${NOBLE_BUN_BIN:-bun}"
        "$BUN_BIN" tools/site.mjs build --out "$OUT_DIR/site-dist" --revision arena-e2e >&2
        "$BUN_BIN" test tools/site.test.mjs >&2
        printf 'arena-web-hud-verify-ok\n'
      "%,

      # Stage 4: Native Lattice Merge collecting all 3 parallel verification arms.
      shared.merge_config 4 ["e2e_tests_gate", "run_demo_gate", "web_hud_gate"],

      # Stage 5: Fail-closed gate evaluator checking sentinels and live receipt invariants.
      run_stage 5 120 true m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-arena-e2e-target}"
        OUT_DIR="${NOBLE_ARENA_OUT_DIR:-$CARGO_TARGET_DIR/arena-e2e-artifacts}"
        BUN_BIN="${NOBLE_BUN_BIN:-bun}"
        MERGED="$(cat)"

        for token in arena-e2e-tests-ok arena-run-demo-ok arena-web-hud-verify-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf 'GATE_FAIL missing_sentinel=%s\n' "$token"
            exit 0
          fi
        done

        RECEIPT="$OUT_DIR/arena-demo-receipt.json"
        if [ ! -f "$RECEIPT" ]; then
          printf 'GATE_FAIL missing_receipt=%s\n' "$RECEIPT"
          exit 0
        fi

        if ! "$BUN_BIN" -e '
          const fs = require("node:fs");
          const r = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
          const m = r.final_state.metrics;
          const p = r.final_state.active_package;
          const ok =
            r.schema === "noble-arena-demo-receipt/v1" &&
            p.admitted === true &&
            p.spec_verified === true &&
            p.statement_bound === true &&
            p.live_replayed === true &&
            m.breaches === 0 &&
            m.dropped_queries === 0 &&
            m.lost_commits === 0 &&
            m.blocked_attacks >= 9 &&
            m.total_teleports >= 2 &&
            m.sqlite_integrity_check === "ok" &&
            m.vdbe_speedup_vs_sqlite3 > 1.0 &&
            m.avx512_scan_gbps > 50.0;
          if (!ok) {
            console.error("RECEIPT_INVARIANT_FAILED", JSON.stringify({ p, m }));
            process.exit(1);
          }
        ' "$RECEIPT" >&2; then
          printf 'GATE_FAIL receipt_invariant_failed\n'
          exit 0
        fi

        printf 'GATE_PASS noble_arena_e2e_all_gates_verified\n'
      "%,

      # Stage 6: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 6 shared.fail_closed_branches,

      # Stage 7: Commit-bound PASS summary.
      run_stage 7 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-arena-e2e-gate/v1","status":"PASS","git_commit":"%s","verdict":"noble_arena_e2e_verified"}\n' "$HEAD_SHA"
      "%%,

      # Stage 8: Fail-closed denial terminal node.
      run_stage 8 60 true m%"
        set -eu
        echo "noble-arena-e2e-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
