# Native Lattice Typed Nickel Workflow DAG for Wave 15 Goose-Inspired
# Honest Flat-Data & `checkfree` Benchmark Suite:
#   1. `records_var` (10,000 mixed Dot 1B / Circle 9B / Rect 17B inline stream vs
#      fixed 24B padded array vs idiomatic malloc pointer-per-record array)
#   2. `relptr_bst` (256-node 12B position-independent relative-link BST insert +
#      zero-copy `from_bytes` + 10,000 lookups vs 24B malloc pointer BST + 1-bit tamper tests)
#   3. `csr_bfs` (1,024-node / 4,096-edge CSR graph ingress validation + `checkfree` BFS vs
#      defensive per-edge `checked` BFS across Noble regalloc, Clang -O2, Clang -O3 -march=native)
#
# Topology:
#   build_bench_tools (Node 0: builds `noble-goose-bench` CLI + `noble-lower` if needed)
#         |
#         v
#   build_noble_goose_so (Node 1: compiles `--nssa-dir` via `noble-lower compile-store-world-regalloc
#                         --canonical-linked-pcc` into `libnoble_goose.so`, or stages `--noble-so` override)
#         |  \
#         |   +---> run_goose_flat_bench (Node 2: compiles C99 -O2 & -O3 -march=native + Zen 5 harness,
#         |   |       runs bit-equiv + 1-bit tamper checks + interleaved round-robin >= 30 samples)
#         v   v
#   merge_goose_artifacts (Merge, Node 3)
#         |
#         v
#   summarize_and_gate (Node 4: pure Rust Goose-style win/near_tie/loss + geomean + fail-closed gates)
#         |
#         v
#   gate_bench_verdict (Condition, Node 5)
#      |                               |
#  [all_passed]                    [denied]
#      v                               v
# emit_bench_verdict (Node 6)   fail_closed_bench_denied (Node 7)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER fabricates Lean PCC `ReleaseReceipt`s.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#   - Enforces all_bit_equiv == true, all_tamper_rejected == true, min_samples >= 30,
#     and memory_compactness_verified == true across all 31 benchmark entries.
#
# Usage:
#   nickel typecheck workflows/noble-goose-bench.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-goose-bench.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-goose-bench
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-goose-bench --allow-local-effects --output json

let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let ConditionBranch = { label | String, predicate | String } in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  timeout_secs | Number,
  pipe_stdin | Bool,
  condition_branches | Array ConditionBranch | optional,
  merge_policy | String | optional,
  merge_required_inputs | Array String | optional,
} in
let Meta = { name | String, description | String, created | String, modified | String } in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

let shell_node = fun node_id node_label first_port column row =>
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports = [ { id = first_port, label = "stdin", type_tag = "string" } ],
    output_ports = [
      { id = first_port + 1, label = "stdout", type_tag = "string" },
      { id = first_port + 2, label = "stderr", type_tag = "string" },
      { id = first_port + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in

let merge_node = fun node_id node_label first_port input_labels column row =>
  let n = std.array.length input_labels in
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports =
      std.array.map_with_index
        (fun i input => { id = first_port + i, label = input, type_tag = "any" })
        input_labels,
    output_ports = [ { id = first_port + n, label = "merged", type_tag = "any" } ],
  }
in

let condition_node = fun node_id node_label first_port branch_labels column row =>
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports = [ { id = first_port, label = "in", type_tag = "string" } ],
    output_ports =
      std.array.map_with_index
        (fun i lbl => { id = first_port + 1 + i, label = lbl, type_tag = "string" })
        branch_labels,
  }
in

let base_config = fun nid => {
  node_id = nid,
  command = "",
  cwd = [],
  env = [],
  timeout_secs = 120,
  pipe_stdin = true,
} in

let shell = fun nid timeout cmd =>
  base_config nid & { kind = "shell", timeout_secs | force = timeout, command | force = cmd }
in

let merge = fun nid policy inputs =>
  base_config nid & { kind = "merge", merge_policy = policy, merge_required_inputs = inputs }
in

let condition = fun nid branches =>
  base_config nid & { kind = "condition", condition_branches = branches }
in

let prologue =
  "set -eu; "
  ++ "REPO=\"${NOBLE_REPO_ROOT:-$PWD}\"; cd \"$REPO\"; "
  ++ "OUT_ROOT=\"${NOBLE_GOOSE_OUT_DIR:-target/noble-goose-bench-run}\"; "
  ++ "CLANG=\"${NOBLE_CLANG_BIN:-clang}\"; "
  ++ "NSSA_DIR=\"${NOBLE_GOOSE_NSSA_DIR:-tools/noble-goose-bench/nssa}\"; "
  ++ "NOBLE_SO_OVERRIDE=\"${NOBLE_GOOSE_NOBLE_SO:-}\"; "
  ++ "SAMPLES=\"${NOBLE_GOOSE_SAMPLES:-40}\"; "
  ++ "WARMUPS=\"${NOBLE_GOOSE_WARMUPS:-5}\"; "
  ++ "PIN_CPU=\"${NOBLE_GOOSE_CPU:-2}\"; "
  ++ "mkdir -p \"$OUT_ROOT/bin\" \"$OUT_ROOT/dist\" \"$OUT_ROOT/bench\"; "
  ++ "BENCH_BIN=\"${NOBLE_GOOSE_CLI_BIN:-$OUT_ROOT/bin/noble-goose-bench}\"; "
  ++ "LOWER_BIN=\"${NOBLE_LOWER_BIN:-$OUT_ROOT/bin/noble-lower}\"; "
in

let build_bench_tools_cmd =
  prologue
  ++ "if [ ! -x \"$BENCH_BIN\" ]; then "
  ++ "  cargo build --offline --release "
  ++ "    --manifest-path tools/noble-goose-bench/Cargo.toml "
  ++ "    --target-dir \"$OUT_ROOT/target-bench\"; "
  ++ "  cp \"$OUT_ROOT/target-bench/release/noble-goose-bench\" \"$BENCH_BIN\"; "
  ++ "fi; "
  ++ "if [ -z \"$NOBLE_SO_OVERRIDE\" ] && [ ! -x \"$LOWER_BIN\" ]; then "
  ++ "  cargo build --offline --release "
  ++ "    -p noble-lower --bin noble-lower "
  ++ "    --target-dir \"$OUT_ROOT/target-lower\"; "
  ++ "  cp \"$OUT_ROOT/target-lower/release/noble-lower\" \"$LOWER_BIN\"; "
  ++ "fi; "
  ++ "echo \"build_bench_tools:pass\""
in

let build_noble_goose_so_cmd =
  prologue
  ++ "if [ -n \"$NOBLE_SO_OVERRIDE\" ]; then "
  ++ "  \"$BENCH_BIN\" build-noble-so "
  ++ "    --noble-so \"$NOBLE_SO_OVERRIDE\" "
  ++ "    --out-dir \"$OUT_ROOT/dist\" "
  ++ "    --manifest-out \"$OUT_ROOT/noble-goose-build.json\"; "
  ++ "else "
  ++ "  \"$BENCH_BIN\" build-noble-so "
  ++ "    --noble-lower-bin \"$LOWER_BIN\" "
  ++ "    --nssa-dir \"$NSSA_DIR\" "
  ++ "    --out-dir \"$OUT_ROOT/dist\" "
  ++ "    --manifest-out \"$OUT_ROOT/noble-goose-build.json\"; "
  ++ "fi"
in

let run_goose_flat_bench_cmd =
  prologue
  ++ "\"$BENCH_BIN\" run-bench "
  ++ "  --noble-so \"$OUT_ROOT/dist/libnoble_goose.so\" "
  ++ "  --clang-bin \"$CLANG\" "
  ++ "  --ref-c tools/noble-goose-bench/ref_goose_kernels.c "
  ++ "  --harness-c tools/noble-goose-bench/zen5_goose_bench.c "
  ++ "  --samples \"$SAMPLES\" "
  ++ "  --warmups \"$WARMUPS\" "
  ++ "  --cpu \"$PIN_CPU\" "
  ++ "  --out-dir \"$OUT_ROOT/bench\" "
  ++ "  --receipt-out \"$OUT_ROOT/goose-bench-raw.json\""
in

let summarize_and_gate_cmd =
  prologue
  ++ "\"$BENCH_BIN\" summarize-and-gate "
  ++ "  --build-json \"$OUT_ROOT/noble-goose-build.json\" "
  ++ "  --bench-json \"$OUT_ROOT/goose-bench-raw.json\" "
  ++ "  --out-json \"$OUT_ROOT/goose-bench-verdict.json\" "
  ++ "  --out-md \"$OUT_ROOT/goose-bench-summary.md\""
in

let emit_bench_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/goose-bench-verdict.json\"; "
  ++ "test -f \"$OUT_ROOT/goose-bench-summary.md\"; "
  ++ "cat \"$OUT_ROOT/goose-bench-summary.md\"; "
  ++ "echo \"noble-goose-bench:PASS\""
in

let fail_closed_bench_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble Goose flat-data benchmark gate denied; inspect $OUT_ROOT/goose-bench-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-goose-bench",
    description = "Wave 15 Goose-Inspired Honest Flat-Data & checkfree Benchmark DAG: (0) build_bench_tools -> (1) build_noble_goose_so (compiles records_var, relptr_bst, csr_validate, csr_bfs_checkfree, csr_bfs_checked .nssa via noble-lower compile-store-world-regalloc --canonical-linked-pcc or stages Stage-2 --noble-so override) -> (2) run_goose_flat_bench (single-core pinned AMD Zen 5 interleaved round-robin >= 30 samples + bit-equiv + 1-bit tamper rejection + exact memory footprint accounting vs Clang -O2 & -O3 -march=native) -> native Merge -> pure Rust summarize_and_gate (win/near_tie/loss + geomeans + fail-closed gates) -> native Condition gate.",
    created = "2026-12-10T14:55:00Z",
    modified = "2026-12-10T14:55:00Z",
  },
  nodes = [
    shell_node 0 "build_bench_tools" 0 0 0,
    shell_node 1 "build_noble_goose_so" 4 1 0,
    shell_node 2 "run_goose_flat_bench" 8 2 0,
    merge_node 3 "merge_goose_artifacts" 12 [
      "build_noble_goose_so",
      "run_goose_flat_bench",
    ] 3 0,
    shell_node 4 "summarize_and_gate" 15 4 0,
    condition_node 5 "gate_bench_verdict" 19 ["all_passed", "denied"] 5 0,
    shell_node 6 "emit_bench_verdict" 22 6 0,
    shell_node 7 "fail_closed_bench_denied" 26 6 1,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 8 },
    { source = 5, target = 12 },
    { source = 9, target = 13 },
    { source = 14, target = 15 },
    { source = 16, target = 19 },
    { source = 20, target = 22 },
    { source = 21, target = 26 },
  ],
  configs = [
    shell 0 300 build_bench_tools_cmd,
    shell 1 120 build_noble_goose_so_cmd,
    shell 2 240 run_goose_flat_bench_cmd,
    merge 3 "collect" [
      "build_noble_goose_so",
      "run_goose_flat_bench",
    ],
    shell 4 60 summarize_and_gate_cmd,
    condition 5 [
      { label = "all_passed", predicate = "contains:noble-goose-bench:all-passed" },
      { label = "denied", predicate = "contains:noble-goose-bench:denied" },
    ],
    shell 6 30 emit_bench_verdict_cmd,
    shell 7 15 fail_closed_bench_denied_cmd,
  ],
} | Workflow
)
