# Native Lattice Typed Nickel Workflow DAG for Wave 53 Track C Live Physical
# Lattice ECP5 LFE5U-25F (`ULX3S`) v3 Crystal-Locked `EHXPLLL` Split-Bitstream
# Full-Die Spatial Crypto & PQC + `DP16KD` EBR BRAM Host-Streaming + Direct
# `.nssa -> Golden Verilog` Yosys `equiv_induct` Benchmark Suite.
#
# Architecture (3 Dedicated Per-Kernel Bitstreams, Crystal-Locked EHXPLLL on G2,
# 2x DP16KD EBR Host-Streaming Each, <=180s P&R via router1, ~1.5s SRAM Swap):
#   1. `ulx3s_noble_chacha20_12lane_v3_top` (12x II=1 ChaCha20 QR, 192 B/cyc, EHXPLLL 100.0 MHz, 2x DP16KD)
#   2. `ulx3s_noble_mlkem_9lane_v3_top`     (9x II=1 FIPS 203 ML-KEM NTT, 27/28 MULT18X18D DSP = 96.43%, EHXPLLL 125.0 MHz, 2x DP16KD)
#   3. `ulx3s_noble_blake3_8lane_v3_top`    (8x II=1 BLAKE3 G CSA, 128 B/cyc, EHXPLLL 100.0 MHz, 2x DP16KD)
#
# Topology:
#   rtl_lap_equiv (Node 0)   simulate (Node 1)   synth_pnr_pack (Node 2)
#         |                         |                      |
#         +-------------------------+----------------------+
#                                   |
#                                   v
#                   merge_verified_artifacts (Merge, Node 3)
#                                   |
#                                   v
#                   live_sram_bench (Node 4: 3x SRAM-VOLATILE SWAP ONLY +
#                    EHXPLLL LOCK + 192 live silicon parity + 48 live DP16KD EBR
#                    host-streamed vectors + high-freq crystal bursts + Zen 5)
#                                   |
#                                   v
#                   report (Node 5: content-addressed T1_RTL_HARDWARE receipt)
#                                   |
#                                   v
#                   gate_spatial_verdict (Condition, Node 6)
#                         |                         |
#                     [passed]                   [denied]
#                         v                         v
#               emit_spatial_pass (Node 7)   fail_closed_denied (Node 8)
#
# Hardware Safety & Soundness Invariants:
#   - SRAM-VOLATILE ONLY (`openFPGALoader -b ulx3s`, NEVER `-f` or SPI flash).
#   - Mandatory hard 180s timeout + `--router router1 --seed 1` on every `nextpnr-ecp5` run.
#   - Strictly `ObservedRun` (`verification_tier: "T1_RTL_HARDWARE"`, `execution_admitted: false`).
#   - Content-addressed BLAKE3 receipts with zero host-local `/home/` paths.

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
  ++ "OUT_DIR=\"${NOBLE_ECP5_W53_OUT:-artifacts/noble-ecp5-spatial-bench}\"; "
  ++ "RECEIPT=\"${NOBLE_ECP5_W53_RECEIPT:-tools/noble-rtl/receipts/ecp5-w53-spatial-v3-receipt.json}\"; "
  ++ "mkdir -p \"$OUT_DIR\"; "
  ++ "if [ -n \"${NOBLE_ECP5_SPATIAL_BIN:-}\" ]; then "
  ++ "  BENCH_CMD=\"$NOBLE_ECP5_SPATIAL_BIN\"; "
  ++ "elif [ -x \"${CARGO_TARGET_DIR:-target}/release/examples/ecp5_spatial_bench\" ]; then "
  ++ "  BENCH_CMD=\"${CARGO_TARGET_DIR:-target}/release/examples/ecp5_spatial_bench\"; "
  ++ "else "
  ++ "  BENCH_CMD=\"nix develop --offline --command cargo run --offline --release -p noble-workflow-tools --example ecp5_spatial_bench --\"; "
  ++ "fi; "
in

let equiv_cmd =
  prologue
  ++ "$BENCH_CMD rtl-lap-equiv --out-dir \"$OUT_DIR\""
in

let simulate_cmd =
  prologue
  ++ "$BENCH_CMD simulate --out-dir \"$OUT_DIR\""
in

let synth_pnr_pack_cmd =
  prologue
  ++ "$BENCH_CMD synth-pnr-pack --out-dir \"$OUT_DIR\""
in

let live_sram_bench_cmd =
  prologue
  ++ "merged=$(cat); "
  ++ "for tag in ECP5_W53_STAGE_EQUIV_OK ECP5_W53_STAGE_SIM_OK ECP5_W53_STAGE_SYNTH_OK; do "
  ++ "  case \"$merged\" in *\"$tag\"*) ;; *) echo \"ECP5_W53_BENCH_DENIED missing $tag\"; exit 0;; esac; "
  ++ "done; "
  ++ "$BENCH_CMD live-sram-bench --out-dir \"$OUT_DIR\""
in

let report_cmd =
  prologue
  ++ "prev=$(cat); "
  ++ "case \"$prev\" in *ECP5_W53_STAGE_LIVE_OK*) ;; *) echo \"ECP5_W53_BENCH_DENIED live stage failed\"; exit 0;; esac; "
  ++ "$BENCH_CMD report --out-dir \"$OUT_DIR\" --receipt \"$RECEIPT\""
in

let emit_pass_cmd =
  prologue
  ++ "cat; echo \"NOBLE_ECP5_W53_SPATIAL_WORKFLOW_PASS\""
in

let fail_closed_cmd =
  prologue
  ++ "cat >&2; echo \"NOBLE_ECP5_W53_SPATIAL_WORKFLOW_DENIED\" >&2; exit 1"
in

(
{
  meta = {
    name = "noble-ecp5-spatial-bench",
    description = "Wave 53 Track C crystal-locked EHXPLLL split-bitstream live physical Lattice ECP5 LFE5U-25F (ULX3S) 12-lane ChaCha20 QR + 9-lane DSP (27/28 MULT18X18D) ML-KEM NTT + 8-lane BLAKE3 G spatial fabrics, DP16KD EBR host streaming, direct .nssa -> Golden Verilog Yosys equiv_induct, 3x SRAM-only silicon swap & bursts, and AMD Zen 5 cross-fabric comparison.",
    created = "2026-12-15T00:00:00Z",
    modified = "2026-12-16T00:00:00Z",
  },
  nodes = [
    shell_node 0 "rtl_lap_equiv" 0 0 0,
    shell_node 1 "simulate" 4 0 1,
    shell_node 2 "synth_pnr_pack" 8 0 2,
    merge_node 3 "merge_verified_artifacts" 12 [ "equiv", "sim", "bitstream" ] 1 1,
    shell_node 4 "live_sram_bench" 16 2 1,
    shell_node 5 "report" 20 3 1,
    condition_node 6 "gate_spatial_verdict" 24 [ "passed", "denied" ] 4 1,
    shell_node 7 "emit_spatial_pass" 27 5 0,
    shell_node 8 "fail_closed_denied" 31 5 2,
  ],
  edges = [
    { source = 1, target = 12 },
    { source = 5, target = 13 },
    { source = 9, target = 14 },
    { source = 15, target = 16 },
    { source = 17, target = 20 },
    { source = 21, target = 24 },
    { source = 25, target = 27 },
    { source = 26, target = 31 },
  ],
  configs = [
    shell 0 300 equiv_cmd,
    shell 1 300 simulate_cmd,
    shell 2 900 synth_pnr_pack_cmd,
    merge 3 "collect" [ "equiv", "sim", "bitstream" ],
    shell 4 600 live_sram_bench_cmd,
    shell 5 120 report_cmd,
    condition 6 [
      { label = "passed", predicate = "contains:ECP5_W53_REPORT_WRITTEN status=PASS" },
      { label = "denied", predicate = "contains:ECP5_W53_BENCH_DENIED" },
    ],
    shell 7 60 emit_pass_cmd,
    shell 8 60 fail_closed_cmd,
  ],
} | Workflow
)
