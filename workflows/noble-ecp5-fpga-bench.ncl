# Native Lattice Typed Nickel Workflow DAG for Live Physical Lattice ECP5
# LFE5U-25F (`ULX3S`) 100x Hardware Benchmark Suite & Cross-Fabric Comparison.
#
# Topology:
#   simulate (Node 0: Icarus Verilog 13.0 4-kernel + RFC 8439 KAT + cycle-counter TB)
#   synth_pnr_pack (Node 1: Yosys 0.70 + nextpnr-ecp5 + ecppack --compress)
#         |                             |
#         +--------------+--------------+
#                        |
#                        v
#           merge_rtl_artifacts (Merge, Node 2)
#                        |
#                        v
#           live_sram_bench (Node 3: SRAM-VOLATILE ONLY openFPGALoader -b ulx3s +
#                            256 live silicon parity vectors + 25 MHz bursts + Zen 5)
#                        |
#                        v
#           report (Node 4: compose host-path-free T1_RTL_HARDWARE receipt JSON)
#                        |
#                        v
#           gate_bench_verdict (Condition, Node 5)
#                 |                         |
#             [passed]                   [denied]
#                 v                         v
#       emit_bench_pass (Node 6)   fail_closed_denied (Node 7)
#
# Soundness & Hardware Safety Invariants:
#   - SRAM-VOLATILE ONLY (`openFPGALoader -b ulx3s`, NEVER `-f` or SPI flash).
#   - Strictly `ObservedRun` (`verification_tier: "T1_RTL_HARDWARE"`, `execution_admitted: false`).
#   - Zero host-local `/home/` paths in workflow or committed receipts.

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
  ++ "OUT_DIR=\"${NOBLE_ECP5_OUT:-artifacts/noble-ecp5-fpga-bench}\"; "
  ++ "RECEIPT=\"${NOBLE_ECP5_RECEIPT:-tools/noble-rtl/receipts/ecp5-100x-benchmark-receipt.json}\"; "
  ++ "mkdir -p \"$OUT_DIR\"; "
  ++ "BENCH_CMD=\"${NOBLE_ECP5_BENCH_BIN:-cargo run --offline --release -p noble-workflow-tools --example ecp5_live_bench --}\"; "
in

let simulate_cmd =
  prologue
  ++ "$BENCH_CMD simulate --out-dir \"$OUT_DIR\"; "
  ++ "echo \"ECP5_STAGE_SIM_OK\""
in

let synth_pnr_pack_cmd =
  prologue
  ++ "$BENCH_CMD synth-pnr-pack --out-dir \"$OUT_DIR\"; "
  ++ "echo \"ECP5_STAGE_SYNTH_OK\""
in

let live_sram_bench_cmd =
  prologue
  ++ "merged=$(cat); "
  ++ "for tag in ECP5_STAGE_SIM_OK ECP5_STAGE_SYNTH_OK; do "
  ++ "  case \"$merged\" in *\"$tag\"*) ;; *) echo \"ECP5_BENCH_DENIED missing $tag\"; exit 0;; esac; "
  ++ "done; "
  ++ "$BENCH_CMD live-sram-bench --out-dir \"$OUT_DIR\"; "
  ++ "echo \"ECP5_STAGE_LIVE_OK\""
in

let report_cmd =
  prologue
  ++ "prev=$(cat); "
  ++ "case \"$prev\" in *ECP5_STAGE_LIVE_OK*) ;; *) echo \"ECP5_BENCH_DENIED live stage failed\"; exit 0;; esac; "
  ++ "$BENCH_CMD report --out-dir \"$OUT_DIR\" --receipt \"$RECEIPT\""
in

let emit_pass_cmd =
  prologue
  ++ "cat; echo \"NOBLE_ECP5_100X_WORKFLOW_PASS\""
in

let fail_closed_cmd =
  prologue
  ++ "cat >&2; echo \"NOBLE_ECP5_100X_WORKFLOW_DENIED\" >&2; exit 1"
in

(
{
  meta = {
    name = "noble-ecp5-fpga-bench",
    description = "Live physical Lattice ECP5 LFE5U-25F (ULX3S) 4-kernel RTL simulation, Yosys/nextpnr-ecp5/ecppack synthesis, SRAM-only silicon parity & 25 MHz cycle-WCET bursts, and AMD Zen 5 cross-fabric comparison.",
    created = "2026-12-15T00:00:00Z",
    modified = "2026-12-15T00:00:00Z",
  },
  nodes = [
    shell_node 0 "simulate" 0 0 0,
    shell_node 1 "synth_pnr_pack" 4 0 1,
    merge_node 2 "merge_rtl_artifacts" 8 [ "sim", "bitstream" ] 1 0,
    shell_node 3 "live_sram_bench" 11 2 0,
    shell_node 4 "report" 15 3 0,
    condition_node 5 "gate_bench_verdict" 19 [ "passed", "denied" ] 4 0,
    shell_node 6 "emit_bench_pass" 22 5 0,
    shell_node 7 "fail_closed_denied" 26 5 1,
  ],
  edges = [
    { source = 1, target = 8 },
    { source = 5, target = 9 },
    { source = 10, target = 11 },
    { source = 12, target = 15 },
    { source = 16, target = 19 },
    { source = 20, target = 22 },
    { source = 21, target = 26 },
  ],
  configs = [
    shell 0 300 simulate_cmd,
    shell 1 600 synth_pnr_pack_cmd,
    merge 2 "collect" [ "sim", "bitstream" ],
    shell 3 600 live_sram_bench_cmd,
    shell 4 120 report_cmd,
    condition 5 [
      { label = "passed", predicate = "contains:ECP5_BENCH_REPORT_WRITTEN status=PASS" },
      { label = "denied", predicate = "contains:ECP5_BENCH_DENIED" },
    ],
    shell 6 60 emit_pass_cmd,
    shell 7 60 fail_closed_cmd,
  ],
} | Workflow
)
