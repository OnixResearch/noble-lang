# Native Lattice Typed Nickel Workflow DAG for Wave 14 Verified Multi-Core
# Share-Nothing Authenticated Crypto Worker Pipeline (AMD Zen 5 Silicon):
#
# Topology:
#   extract_and_build (Node 0: extracts all 6 verbatim Lean-proved x86-64 kernels
#                      via tools/noble-smp-crypto-pipeline/extract_bytes.mjs and
#                      compiles smp_crypto_pipeline_bench.c with -std=c99 -O2 -Wall -Wextra -Werror -pthread)
#        |
#        +---> run_1core_vs_4core_zen5_bench (Node 1: >= 120,000 live packets, 1-core vs 4-core vs 6-core async TSO)
#        |
#        +---> verify_tamper_zero_wipe (Node 2: 128/128 1-bit tag flips + 5 bad-header + SPSC negative controls)
#        |                   |
#        +-------------------+
#                  |
#                  v
#         merge_pipeline_gates (Merge, Node 3)
#                  |
#                  v
#         evaluate_pipeline_verdict (Node 4: deterministic receipt validator)
#                  |
#                  v
#         gate_pipeline_verdict (Condition, Node 5)
#            |                               |
#      [all_passed]                      [denied]
#            v                               v
#   emit_verdict (Node 6)         fail_closed_denied (Node 7)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER fabricates Lean PCC `ReleaseReceipt`s.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#   - Executes ONLY verbatim Lean-proved x86-64 bytes extracted from verification/gpu-lower/proofs/.
#
# Usage:
#   nickel typecheck workflows/noble-smp-crypto-pipeline.ncl
#   nickel export workflows/noble-smp-crypto-pipeline.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-smp-crypto-pipeline.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-smp-crypto-pipeline
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-smp-crypto-pipeline --allow-local-effects --output json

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
  timeout_secs = 60,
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
  ++ "OUT_ROOT=\"${NOBLE_SMP_OUT_DIR:-artifacts/noble-smp-crypto-pipeline}\"; "
  ++ "NWT_BIN=\"${NOBLE_WORKFLOW_TOOLS_BIN:-noble-workflow-tools}\"; "
  ++ "if ! command -v \"$NWT_BIN\" >/dev/null 2>&1; then "
  ++ "  if [ -x \"$REPO/target/release/noble-workflow-tools\" ]; then NWT_BIN=\"$REPO/target/release/noble-workflow-tools\"; "
  ++ "  elif [ -x \"$REPO/target/debug/noble-workflow-tools\" ]; then NWT_BIN=\"$REPO/target/debug/noble-workflow-tools\"; fi; "
  ++ "fi; "
  ++ "CC_BIN=\"${NOBLE_CC_BIN:-clang}\"; "
  ++ "PACKETS=\"${NOBLE_SMP_PACKETS:-120000}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
  ++ "BIN=\"$OUT_ROOT/smp_crypto_pipeline_bench\"; "
in

let extract_and_build_cmd =
  prologue
  ++ "\"$NWT_BIN\" extract-bytes smp-crypto "
  ++ "  \"$OUT_ROOT/smp_crypto_pipeline_bytes.h\" --repo-root \"$REPO\" > \"$OUT_ROOT/extract-receipt.json\"; "
  ++ "\"$CC_BIN\" -std=c99 -O2 -Wall -Wextra -Werror -pthread "
  ++ "  -I\"$OUT_ROOT\" "
  ++ "  tools/noble-smp-crypto-pipeline/smp_crypto_pipeline_bench.c "
  ++ "  -o \"$BIN\"; "
  ++ "cat \"$OUT_ROOT/extract-receipt.json\""
in

let run_bench_cmd =
  prologue
  ++ "\"$BIN\" --mode bench --packets \"$PACKETS\" > \"$OUT_ROOT/bench-receipt.json\"; "
  ++ "cat \"$OUT_ROOT/bench-receipt.json\""
in

let verify_tamper_cmd =
  prologue
  ++ "\"$BIN\" --mode tamper-check > \"$OUT_ROOT/tamper-receipt.json\"; "
  ++ "cat \"$OUT_ROOT/tamper-receipt.json\""
in

let evaluate_verdict_cmd =
  prologue
  ++ "\"$NWT_BIN\" smp-crypto-verdict \"$OUT_ROOT\""
in

let emit_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/pipeline-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/pipeline-verdict.json\"; "
  ++ "echo \"noble-smp-crypto-pipeline:PASS\""
in

let fail_closed_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble SMP crypto pipeline gate denied; inspect $OUT_ROOT/pipeline-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-smp-crypto-pipeline",
    description = "Wave 15 Verified Multi-Core Share-Nothing Authenticated Crypto Worker Pipeline: extracts 6 verbatim Lean 4.35 triple-kernel-proved x86-64 kernels (8,673 B, -69.0% vs Wave 14) and compiles W^X + PROT_NONE + 4 KiB poisoned-stack AMD Zen 5 harness -> parallel 1-core vs 4-core vs 6-core async TSO scaling benchmark (>= 120,000 packets) and exhaustive 128-bit 1-bit tamper zero-wipe verification -> native Merge -> verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T06:25:00Z",
    modified = "2026-12-10T06:25:00Z",
  },
  nodes = [
    shell_node 0 "extract_and_build" 0 0 0,
    shell_node 1 "run_1core_vs_4core_zen5_bench" 4 1 0,
    shell_node 2 "verify_tamper_zero_wipe" 8 1 1,
    merge_node 3 "merge_pipeline_gates" 12 [
      "run_1core_vs_4core_zen5_bench",
      "verify_tamper_zero_wipe",
    ] 2 1,
    shell_node 4 "evaluate_pipeline_verdict" 15 3 1,
    condition_node 5 "gate_pipeline_verdict" 19 ["all_passed", "denied"] 4 1,
    shell_node 6 "emit_verdict" 22 5 0,
    shell_node 7 "fail_closed_denied" 26 5 2,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 5, target = 12 },
    { source = 9, target = 13 },
    { source = 14, target = 15 },
    { source = 16, target = 19 },
    { source = 20, target = 22 },
    { source = 21, target = 26 },
  ],
  configs = [
    shell 0 60 extract_and_build_cmd,
    shell 1 120 run_bench_cmd,
    shell 2 60 verify_tamper_cmd,
    merge 3 "collect" [
      "run_1core_vs_4core_zen5_bench",
      "verify_tamper_zero_wipe",
    ],
    shell 4 30 evaluate_verdict_cmd,
    condition 5 [
      { label = "all_passed", predicate = "contains:noble-smp-crypto-verdict:all_passed" },
      { label = "denied", predicate = "contains:noble-smp-crypto-verdict:denied" },
    ],
    shell 6 15 emit_verdict_cmd,
    shell 7 15 fail_closed_denied_cmd,
  ],
} | Workflow
)
