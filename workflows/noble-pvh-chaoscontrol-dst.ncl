# Native Lattice Typed Nickel Workflow DAG for Bare-Metal 72 KiB Zero-C11
# Pure Noble OS Static-PVH Deterministic KVM Replay & Tamper Campaign (Wave 16):
#
# Topology:
#   build_and_verify_pvh (Node 0: builds `noble-dst-ctl` + 72 KiB zero-C11 Pure Noble OS
#                         Static-PVH ELF64 via `noble-lower build-pure-noble-os`, runs
#                         Verus `audit_static_pvh_boot_image` + `noble-pcc verify-static-pvh-entry`)
#        |
#        +---> run_pvh_tamper_neg_control (Node 1: 1-bit RX tamper + W+X PT_LOAD tamper
#        |                                 + mapped stack guard-page PTE tamper fail-closed)
#        |
#        +---> run_pvh_kvm_replay (Node 2: paired same-seed live deterministic KVM boot
#        |                         via `chaoscontrol-pvh-run`, 13-command interactive COM1
#        |                         session including ERR_HOTSWAP_ESCALATION / ERR_CAP_DENIED /
#        |                         ERR_SIP_TRANSFERRED / shutdown + snapshot/restore replay)
#        |            |
#        +------------+
#                     |
#                     v
#            merge_pvh_dst_gates (Merge, Node 3)
#                     |
#                     v
#            evaluate_pvh_dst_verdict (Node 4: compiled Rust `noble-dst-ctl pvh-evaluate-verdict`)
#                     |
#                     v
#            gate_pvh_dst_verdict (Condition, Node 5)
#               |                                |
#         [all_passed]                       [denied]
#               v                                v
#   emit_pvh_dst_verdict (Node 6)   fail_closed_pvh_dst_denied (Node 7)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER fabricates Lean PCC `ReleaseReceipt`s.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#   - Every stage delegates directly to compiled Rust CLIs (`noble-dst-ctl`, `noble-lower`,
#     `noble-pcc`, and upstream `chaoscontrol-pvh-run`).
#
# Usage:
#   nickel typecheck workflows/noble-pvh-chaoscontrol-dst.ncl
#   nickel export workflows/noble-pvh-chaoscontrol-dst.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-pvh-chaoscontrol-dst.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-pvh-chaoscontrol-dst
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-pvh-chaoscontrol-dst --allow-local-effects --output json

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
  ++ "CC_REPO=\"${CHAOSCONTROL_REPO:-../chaoscontrol}\"; "
  ++ "OUT_ROOT=\"${NOBLE_PVH_DST_OUT_DIR:-artifacts/noble-pvh-chaoscontrol-dst}\"; "
  ++ "NOBLE_LOWER=\"${NOBLE_LOWER_BIN:-noble-lower}\"; "
  ++ "NOBLE_PCC=\"${NOBLE_PCC_BIN:-noble-pcc}\"; "
  ++ "PVH_RUNNER=\"${NOBLE_PVH_RUNNER_BIN:-chaoscontrol-pvh-run}\"; "
  ++ "SEED=\"${NOBLE_PVH_DST_SEED:-1337}\"; "
  ++ "MEMORY_MB=\"${NOBLE_PVH_DST_MEMORY_MB:-16}\"; "
  ++ "MAX_EXITS=\"${NOBLE_PVH_DST_MAX_EXITS:-100000}\"; "
  ++ "mkdir -p \"$OUT_ROOT/bin\"; "
  ++ "CTL_BIN=\"${NOBLE_DST_CTL_BIN:-$OUT_ROOT/bin/noble-dst-ctl}\"; "
  ++ "ELF_OUT=\"$OUT_ROOT/pure-noble-os.elf\"; "
in

let build_and_verify_pvh_cmd =
  prologue
  ++ "if [ ! -x \"$CTL_BIN\" ]; then "
  ++ "  PATCH_ARG=\"patch.crates-io.chaoscontrol-sdk.path=\\\"$CC_REPO/crates/chaoscontrol-sdk\\\"\"; "
  ++ "  cargo build --offline --release --manifest-path tools/noble-chaoscontrol-dst/Cargo.toml "
  ++ "    --bin noble-dst-ctl --target-dir \"$OUT_ROOT/target-host\" --config \"$PATCH_ARG\"; "
  ++ "  cp \"$OUT_ROOT/target-host/release/noble-dst-ctl\" \"$CTL_BIN\"; "
  ++ "fi; "
  ++ "\"$CTL_BIN\" pvh-build-verify "
  ++ "  --noble-lower \"$NOBLE_LOWER\" "
  ++ "  --noble-pcc \"$NOBLE_PCC\" "
  ++ "  --elf-out \"$ELF_OUT\" "
  ++ "  --receipt-out \"$OUT_ROOT/pvh-build-verify-receipt.json\""
in

let run_pvh_tamper_neg_control_cmd =
  prologue
  ++ "\"$CTL_BIN\" pvh-tamper-neg-control "
  ++ "  --noble-pcc \"$NOBLE_PCC\" "
  ++ "  --elf \"$ELF_OUT\" "
  ++ "  --build-receipt \"$OUT_ROOT/pvh-build-verify-receipt.json\" "
  ++ "  --out-dir \"$OUT_ROOT/tamper-neg-control\" "
  ++ "  --receipt-out \"$OUT_ROOT/pvh-tamper-neg-control-receipt.json\""
in

let run_pvh_kvm_replay_cmd =
  prologue
  ++ "\"$CTL_BIN\" pvh-run-replay "
  ++ "  --pvh-runner \"$PVH_RUNNER\" "
  ++ "  --elf \"$ELF_OUT\" "
  ++ "  --build-receipt \"$OUT_ROOT/pvh-build-verify-receipt.json\" "
  ++ "  --out-dir \"$OUT_ROOT/kvm-replay\" "
  ++ "  --seed \"$SEED\" "
  ++ "  --memory-mb \"$MEMORY_MB\" "
  ++ "  --max-exits \"$MAX_EXITS\" "
  ++ "  --receipt-out \"$OUT_ROOT/pvh-replay-receipt.json\""
in

let evaluate_pvh_verdict_cmd =
  prologue
  ++ "OUT=$(\"$CTL_BIN\" pvh-evaluate-verdict "
  ++ "  --build-json \"$OUT_ROOT/pvh-build-verify-receipt.json\" "
  ++ "  --tamper-json \"$OUT_ROOT/pvh-tamper-neg-control-receipt.json\" "
  ++ "  --replay-json \"$OUT_ROOT/pvh-replay-receipt.json\" "
  ++ "  --out-json \"$OUT_ROOT/pvh-dst-verdict.json\"); "
  ++ "echo \"noble-pvh-dst-verdict:$OUT\""
in

let emit_pvh_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/pvh-dst-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/pvh-dst-verdict.json\"; "
  ++ "echo \"noble-pvh-chaoscontrol-dst:PASS\""
in

let fail_closed_pvh_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Pure Noble OS Static-PVH ChaosControl DST gate denied; inspect $OUT_ROOT/pvh-dst-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-pvh-chaoscontrol-dst",
    description = "Wave 16 Bare-Metal 72 KiB Zero-C11 Pure Noble OS Static-PVH Deterministic KVM Replay & Tamper Campaign: builds & audits Static-PVH ELF64 via noble-lower + Verus noble-pcc-core + noble-pcc verify-static-pvh-entry -> parallel fail-closed 1-bit RX / W+X PT_LOAD / guard-page tamper negative controls and paired same-seed deterministic KVM replay + interactive COM1 session + snapshot/restore replay via chaoscontrol-pvh-run -> native Merge -> compiled Rust verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T18:05:00Z",
    modified = "2026-12-10T18:05:00Z",
  },
  nodes = [
    shell_node 0 "build_and_verify_pvh" 0 0 0,
    shell_node 1 "run_pvh_tamper_neg_control" 4 1 0,
    shell_node 2 "run_pvh_kvm_replay" 8 1 2,
    merge_node 3 "merge_pvh_dst_gates" 12 [
      "run_pvh_tamper_neg_control",
      "run_pvh_kvm_replay",
    ] 2 1,
    shell_node 4 "evaluate_pvh_dst_verdict" 15 3 1,
    condition_node 5 "gate_pvh_dst_verdict" 19 ["all_passed", "denied"] 4 1,
    shell_node 6 "emit_pvh_dst_verdict" 22 5 0,
    shell_node 7 "fail_closed_pvh_dst_denied" 26 5 2,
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
    shell 0 300 build_and_verify_pvh_cmd,
    shell 1 120 run_pvh_tamper_neg_control_cmd,
    shell 2 300 run_pvh_kvm_replay_cmd,
    merge 3 "collect" [
      "run_pvh_tamper_neg_control",
      "run_pvh_kvm_replay",
    ],
    shell 4 30 evaluate_pvh_verdict_cmd,
    condition 5 [
      { label = "all_passed", predicate = "contains:noble-pvh-dst-verdict:all_passed" },
      { label = "denied", predicate = "contains:noble-pvh-dst-verdict:denied" },
    ],
    shell 6 30 emit_pvh_verdict_cmd,
    shell 7 15 fail_closed_pvh_denied_cmd,
  ],
} | Workflow
)
