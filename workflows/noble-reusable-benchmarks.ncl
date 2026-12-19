# Typed Lattice DAG: Noble Reusable Benchmark Suite & Fail-Closed Regression Gate.
#
# Builds `noble-bench-suite` once in `--release --offline`, fans out all 4 benchmark suites
# in parallel, merges all 4 receipts through a native Lattice `merge` node, evaluates parity
# and optional baseline regression thresholds via `noble-bench-suite compare`, and routes
# through a native Lattice `condition` fail-closed PASS/FAIL gate.
#
# Topology:
#   0. `build-bench-suite`    : `cargo --offline build --release --manifest-path tools/noble-bench-suite/Cargo.toml`
#         |
#         +---> 1. `bench-nostd`        (Suite 1: mechanical #![no_std]->.nssa vs Rust -O3, >=200k calls/kernel)
#         +---> 2. `bench-dogfood-scan` (Suite 2: .nssa TCB hygiene scanner vs Rust UTF-8 across 46 TCB .rs files)
#         +---> 3. `bench-sqlite-ca`    (Suite 3: NobleSQLite 5-bench race vs libsqlite3 + DogfoodSqliteArtifactIndex)
#         +---> 4. `bench-ring`         (Suite 4: Zero-VM-exit shared SPSC ring, >=100k msgs)
#                   |
#                   v
#   5. `collect-bench-receipts` (native Lattice Merge)
#                   |
#                   v
#   6. `evaluate-bench-gate`    (verifies sentinels + receipts + fail-closed `compare` regression gate)
#                   |
#                   v
#   7. `bench-gate`             (native Lattice Condition: GATE_PASS vs GATE_FAIL)
#          |                    |
#          v                    v
#   8. `bench-pass`      9. `bench-fail`
#
# Validate:
#   nickel typecheck workflows/noble-reusable-benchmarks.ncl
#   lattice --data-dir "$HOME/.cache/noble-lattice-reusable-bench" import workflows/noble-reusable-benchmarks.ncl
# Run:
#   lattice --data-dir "$HOME/.cache/noble-lattice-reusable-bench" run noble-reusable-benchmarks --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let bench_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
  { key = "NIX_ENFORCE_NO_NATIVE", value = "0" },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id bench_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-reusable-benchmarks",
      description = "Typed Lattice DAG running all 4 reusable Noble benchmark suites in parallel (mechanical #![no_std]->.nssa, dogfood TCB hygiene scanner, NobleSQLite .npkg v3 + CA index, zero-VM-exit shared SPSC ring) into a native merge + condition fail-closed parity and regression gate.",
      created = "2026-12-19T00:00:00Z",
      modified = "2026-12-19T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "build-bench-suite" 0 0 0,
      shared.shell_node 1 "bench-nostd" 1 0 4,
      shared.shell_node 2 "bench-dogfood-scan" 1 1 8,
      shared.shell_node 3 "bench-sqlite-ca" 1 2 12,
      shared.shell_node 4 "bench-ring" 1 3 16,
      shared.merge_node
        5
        "collect-bench-receipts"
        2
        0
        [
          shared.port 20 "nostd_gate" "any",
          shared.port 21 "dogfood_scan_gate" "any",
          shared.port 22 "sqlite_ca_gate" "any",
          shared.port 23 "ring_gate" "any",
        ]
        24,
      shared.shell_node 6 "evaluate-bench-gate" 3 0 30,
      shared.condition_node 7 "bench-gate" 4 0 40 41 42,
      shared.shell_node 8 "bench-pass" 5 0 50,
      shared.shell_node 9 "bench-fail" 5 1 54,
    ],
    edges = [
      shared.edge 1 4,
      shared.edge 1 8,
      shared.edge 1 12,
      shared.edge 1 16,
      shared.edge 5 20,
      shared.edge 9 21,
      shared.edge 13 22,
      shared.edge 17 23,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Build `noble-bench-suite` once in `--release --offline` so parallel arms share zero lock contention.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        mkdir -p "${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        cargo --offline build --release --manifest-path tools/noble-bench-suite/Cargo.toml >&2
        printf 'build-bench-suite-ok\n'
      "%,

      # Stage 1: Bench Suite 1 — Mechanically converted `#![no_std]` Rust -> `.nssa` vs Rust `-O3`.
      run_stage 1 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        OUT_DIR="${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        BIN="$CARGO_TARGET_DIR/release/noble-bench-suite"
        "$BIN" run --suite nostd --json "$OUT_DIR/nostd.json" --markdown "$OUT_DIR/nostd.md" >&2
        printf 'bench-nostd-ok\n'
      "%,

      # Stage 2: Bench Suite 2 — Noble Dogfood TCB Hygiene Scanner (`noble_hygiene_scan.nssa` + `noble_alpha_hash_prep.nssa`).
      run_stage 2 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        OUT_DIR="${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        BIN="$CARGO_TARGET_DIR/release/noble-bench-suite"
        "$BIN" run --suite dogfood-scan --json "$OUT_DIR/dogfood-scan.json" --markdown "$OUT_DIR/dogfood-scan.md" >&2
        printf 'bench-dogfood-scan-ok\n'
      "%,

      # Stage 3: Bench Suite 3 — NobleSQLite `.npkg` v3 5-bench race vs `libsqlite3` + Dogfood CA store index.
      run_stage 3 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        OUT_DIR="${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        BIN="$CARGO_TARGET_DIR/release/noble-bench-suite"
        "$BIN" run --suite sqlite-ca --json "$OUT_DIR/sqlite-ca.json" --markdown "$OUT_DIR/sqlite-ca.md" >&2
        printf 'bench-sqlite-ca-ok\n'
      "%,

      # Stage 4: Bench Suite 4 — Zero-VM-exit shared-memory SPSC ring (`noble_embed::shared_ring_io`).
      run_stage 4 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        OUT_DIR="${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        BIN="$CARGO_TARGET_DIR/release/noble-bench-suite"
        "$BIN" run --suite ring --json "$OUT_DIR/ring.json" --markdown "$OUT_DIR/ring.md" >&2
        printf 'bench-ring-ok\n'
      "%,

      # Stage 5: Native Lattice Merge collecting all 4 parallel benchmark suite stages.
      shared.merge_config 5 ["nostd_gate", "dogfood_scan_gate", "sqlite_ca_gate", "ring_gate"],

      # Stage 6: Fail-closed parity & regression gate evaluator.
      run_stage 6 120 true m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-reusable-benchmarks}"
        OUT_DIR="${NOBLE_BENCH_OUT_DIR:-$CARGO_TARGET_DIR/reusable-bench-receipts}"
        BIN="$CARGO_TARGET_DIR/release/noble-bench-suite"
        MAX_REG="${NOBLE_BENCH_MAX_REGRESSION_PCT:-25.0}"
        MERGED="$(cat)"

        for token in bench-nostd-ok bench-dogfood-scan-ok bench-sqlite-ca-ok bench-ring-ok; do
          if ! printf '%s\n' "$MERGED" | grep -Fq -- "$token"; then
            printf 'GATE_FAIL missing_sentinel=%s\n' "$token"
            exit 0
          fi
        done

        for suite in nostd dogfood-scan sqlite-ca ring; do
          CURR="$OUT_DIR/$suite.json"
          if [ ! -f "$CURR" ]; then
            printf 'GATE_FAIL missing_receipt=%s\n' "$suite"
            exit 0
          fi
          BASE="$CURR"
          if [ -n "${NOBLE_BENCH_BASELINE_DIR:-}" ] && [ -f "$NOBLE_BENCH_BASELINE_DIR/$suite.json" ]; then
            BASE="$NOBLE_BENCH_BASELINE_DIR/$suite.json"
          fi
          if ! "$BIN" compare "$BASE" "$CURR" --max-regression-pct "$MAX_REG" >/dev/null 2>&1; then
            printf 'GATE_FAIL E_BENCH_REGRESSION suite=%s\n' "$suite"
            exit 0
          fi
        done

        printf 'GATE_PASS all_4_noble_reusable_bench_suites_verified\n'
      "%,

      # Stage 7: Native Lattice Condition routing PASS vs FAIL.
      shared.condition_config 7 shared.fail_closed_branches,

      # Stage 8: Commit-bound PASS summary.
      run_stage 8 60 true m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        HEAD_SHA="$(git rev-parse --short=12 HEAD)"
        printf '{"schema":"noble-reusable-benchmarks-gate/v1","status":"PASS","git_commit":"%s","verdict":"all_4_noble_reusable_bench_suites_passed"}\n' "$HEAD_SHA"
      "%%,

      # Stage 9: Fail-closed denial terminal node.
      run_stage 9 60 true m%"
        set -eu
        echo "noble-reusable-benchmarks-denied" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
