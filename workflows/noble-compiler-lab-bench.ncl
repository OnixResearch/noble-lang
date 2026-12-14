# Native Lattice Typed Nickel Workflow DAG for Wave 14 Repeatable
# Multi-Compiler Benchmarking (`OnixResearch/compiler-lab` + Live AMD Zen 5
# `libnoble_crypto.so` vs `clang -O2` & `clang -O3 -march=native`):
#
# Topology:
#   build_libnoble_crypto (Node 0: builds `noble-compiler-lab-bench` CLI +
#                          `libnoble_crypto.so` with 0 unverified RX bytes)
#         |
#         +---> run_compiler_lab_nssa_bench (Node 1: Arm A — `compiler-lab`
#         |       `noble-ssa-diff` + fault-control + `compiler-lab benchmark`)
#         |
#         +---> run_zen5_crypto_so_bench (Node 2: Arm B — 7 proved kernels in
#         |       `libnoble_crypto.so` vs `clang -O2` & `clang -O3 -march=native`,
#         |       56 bit-for-bit equiv checks + >= 30 raw samples/kernel)
#         |            |                     |
#         +------------+---------------------+
#                      |
#                      v
#             merge_bench_arms (Merge, Node 3)
#                      |
#                      v
#             summarize_and_gate (Node 4: deterministic Rust gate evaluator)
#                      |
#                      v
#             gate_bench_verdict (Condition, Node 5)
#                |                               |
#          [all_passed]                       [denied]
#                v                               v
#    emit_bench_verdict (Node 6)      fail_closed_bench_denied (Node 7)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER fabricates Lean PCC `ReleaseReceipt`s.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#   - Enforces 0 differential mismatches, 0 unverified RX bytes, complete raw
#     sample arrays (>= 30 samples/kernel), and valid `compiler-lab` receipts.
#
# Usage:
#   nickel typecheck workflows/noble-compiler-lab-bench.ncl
#   nickel export workflows/noble-compiler-lab-bench.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-compiler-lab-bench.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-compiler-lab-bench
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-compiler-lab-bench --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_BENCH_OUT_DIR:-artifacts/noble-compiler-lab-bench}\"; "
  ++ "TOOLS_BIN=\"${NOBLE_TOOLS_BIN:-target/release/noble-tools}\"; "
  ++ "CLANG=\"${NOBLE_CLANG_BIN:-clang}\"; "
  ++ "COMPILER_LAB=\"${NOBLE_BENCH_COMPILER_LAB_BIN:-compiler-lab}\"; "
  ++ "SAMPLES=\"${NOBLE_BENCH_SAMPLES:-40}\"; "
  ++ "WARMUPS=\"${NOBLE_BENCH_WARMUPS:-5}\"; "
  ++ "PIN_CPU=\"${NOBLE_BENCH_CPU:-2}\"; "
  ++ "CLAB_SAMPLES=\"${NOBLE_BENCH_CLAB_SAMPLES:-5}\"; "
  ++ "JIT_SAMPLES=\"${NOBLE_BENCH_JIT_SAMPLES:-10}\"; "
  ++ "mkdir -p \"$OUT_ROOT/bin\" \"$OUT_ROOT/dist\"; "
  ++ "BENCH_BIN=\"${NOBLE_BENCH_CLI_BIN:-$OUT_ROOT/bin/noble-compiler-lab-bench}\"; "
in

let build_libnoble_crypto_cmd =
  prologue
  ++ "if [ ! -x \"$BENCH_BIN\" ]; then "
  ++ "  cargo build --offline --release "
  ++ "    --manifest-path tools/noble-compiler-lab-bench/Cargo.toml "
  ++ "    --target-dir \"$OUT_ROOT/target-bench\"; "
  ++ "  cp \"$OUT_ROOT/target-bench/release/noble-compiler-lab-bench\" \"$BENCH_BIN\"; "
  ++ "fi; "
  ++ "\"$TOOLS_BIN\" crypto-so build --out-dir \"$OUT_ROOT/dist\" "
  ++ "> \"$OUT_ROOT/build-so.json\"; "
  ++ "echo \"build_libnoble_crypto:pass\""
in

let run_compiler_lab_nssa_bench_cmd =
  prologue
  ++ "\"$BENCH_BIN\" run-compiler-lab-nssa "
  ++ "  --compiler-lab-bin \"$COMPILER_LAB\" "
  ++ "  --corpus tools/noble-compiler-lab-bench/nssa0_corpus.jsonl "
  ++ "  --clang-bin \"$CLANG\" "
  ++ "  --bench-samples \"$CLAB_SAMPLES\" "
  ++ "  --jit-bench-samples \"$JIT_SAMPLES\" "
  ++ "  --out-dir \"$OUT_ROOT/arm-a\" "
  ++ "  --receipt-out \"$OUT_ROOT/compiler-lab-nssa-receipt.json\""
in

let run_zen5_crypto_so_bench_cmd =
  prologue
  ++ "\"$BENCH_BIN\" run-zen5-crypto-so "
  ++ "  --so-dir \"$OUT_ROOT/dist\" "
  ++ "  --clang-bin \"$CLANG\" "
  ++ "  --ref-c tools/noble-compiler-lab-bench/ref_crypto_kernels.c "
  ++ "  --harness-c tools/noble-compiler-lab-bench/zen5_crypto_so_bench.c "
  ++ "  --samples \"$SAMPLES\" "
  ++ "  --warmups \"$WARMUPS\" "
  ++ "  --cpu \"$PIN_CPU\" "
  ++ "  --out-dir \"$OUT_ROOT/arm-b\" "
  ++ "  --receipt-out \"$OUT_ROOT/zen5-crypto-so-bench.json\""
in

let summarize_and_gate_cmd =
  prologue
  ++ "\"$BENCH_BIN\" summarize-and-gate "
  ++ "  --build-so-json \"$OUT_ROOT/build-so.json\" "
  ++ "  --compiler-lab-json \"$OUT_ROOT/compiler-lab-nssa-receipt.json\" "
  ++ "  --zen5-bench-json \"$OUT_ROOT/zen5-crypto-so-bench.json\" "
  ++ "  --out-json \"$OUT_ROOT/benchmark-gate-verdict.json\""
in

let emit_bench_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/benchmark-gate-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/benchmark-gate-verdict.json\"; "
  ++ "echo \"noble-compiler-lab-bench:PASS\""
in

let fail_closed_bench_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble compiler-lab benchmark gate denied; inspect $OUT_ROOT/benchmark-gate-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-compiler-lab-bench",
    description = "Wave 15 Repeatable Multi-Compiler Benchmark DAG: (0) build_libnoble_crypto (builds noble-compiler-lab-bench CLI + 9-kernel 13,864 B libnoble_crypto.so with 0 unverified RX bytes) -> parallel (1) run_compiler_lab_nssa_bench (Arm A: OnixResearch/compiler-lab noble-ssa-diff + fault-control + compiler-lab benchmark CLIF/C raw samples) & (2) run_zen5_crypto_so_bench (Arm B: live AMD Zen 5 benchmark of 9 rows across 7 Lean-proved libnoble_crypto.so kernels including cached-zeta ML-KEM/ML-DSA NTT vs clang -O2 and clang -O3 -march=native with 72 bit-for-bit equiv checks & >= 30 raw samples/kernel) -> native Merge -> compiled Rust summarize_and_gate -> native Condition fail-closed gate.",
    created = "2026-12-10T05:55:00Z",
    modified = "2026-12-10T05:55:00Z",
  },
  nodes = [
    shell_node 0 "build_libnoble_crypto" 0 0 0,
    shell_node 1 "run_compiler_lab_nssa_bench" 4 1 0,
    shell_node 2 "run_zen5_crypto_so_bench" 8 1 1,
    merge_node 3 "merge_bench_arms" 12 [
      "build_libnoble_crypto",
      "run_compiler_lab_nssa_bench",
      "run_zen5_crypto_so_bench",
    ] 2 0,
    shell_node 4 "summarize_and_gate" 16 3 0,
    condition_node 5 "gate_bench_verdict" 20 ["all_passed", "denied"] 4 0,
    shell_node 6 "emit_bench_verdict" 23 5 0,
    shell_node 7 "fail_closed_bench_denied" 27 5 1,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 1, target = 12 },
    { source = 5, target = 13 },
    { source = 9, target = 14 },
    { source = 15, target = 16 },
    { source = 17, target = 20 },
    { source = 21, target = 23 },
    { source = 22, target = 27 },
  ],
  configs = [
    shell 0 180 build_libnoble_crypto_cmd,
    shell 1 240 run_compiler_lab_nssa_bench_cmd,
    shell 2 240 run_zen5_crypto_so_bench_cmd,
    merge 3 "collect" [
      "build_libnoble_crypto",
      "run_compiler_lab_nssa_bench",
      "run_zen5_crypto_so_bench",
    ],
    shell 4 60 summarize_and_gate_cmd,
    condition 5 [
      { label = "all_passed", predicate = "contains:noble-compiler-lab-bench:all-passed" },
      { label = "denied", predicate = "contains:noble-compiler-lab-bench:denied" },
    ],
    shell 6 30 emit_bench_verdict_cmd,
    shell 7 15 fail_closed_bench_denied_cmd,
  ],
} | Workflow
)
