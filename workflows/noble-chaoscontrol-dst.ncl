# Native Lattice Typed Nickel Workflow DAG for Noble Deterministic Simulation
# Testing (DST) via ChaosControl KVM (Wave 13):
#
# Topology:
#   build_guest (Node 0: builds host `noble-dst-ctl` + static musl `noble-dst-guest`,
#                packages reproducible gzipped cpio initrd + 16 MiB raw VirtIO-Blk disk)
#        |
#        +---> run_chaoscontrol_explore (Node 1: clean deterministic KVM exploration)
#        |
#        +---> run_planted_bug_neg_control (Node 2: planted bug catch + deterministic reproduce)
#        |
#        +---> verify_deterministic_replay (Node 3: paired same-seed replay digest equality)
#        |            |                    |
#        +------------+--------------------+
#                     |
#                     v
#            merge_dst_gates (Merge, Node 4)
#                     |
#                     v
#            evaluate_dst_verdict (Node 5: compiled Rust `noble-dst-ctl evaluate-verdict`)
#                     |
#                     v
#            gate_dst_verdict (Condition, Node 6)
#               |                                |
#         [all_passed]                       [denied]
#               v                                v
#   emit_dst_verdict (Node 7)       fail_closed_dst_denied (Node 8)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER fabricates Lean PCC `ReleaseReceipt`s.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#   - Every stage delegates directly to compiled Rust CLIs (`noble-dst-ctl` + `chaoscontrol-explore`).
#
# Usage:
#   nickel typecheck workflows/noble-chaoscontrol-dst.ncl
#   nickel export workflows/noble-chaoscontrol-dst.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-chaoscontrol-dst.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-chaoscontrol-dst
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-chaoscontrol-dst --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_DST_OUT_DIR:-artifacts/noble-chaoscontrol-dst}\"; "
  ++ "EXPLORE_BIN=\"${NOBLE_DST_EXPLORE_BIN:-chaoscontrol-explore}\"; "
  ++ "KERNEL=\"${NOBLE_DST_KERNEL:?NOBLE_DST_KERNEL must point to ChaosControl vmlinux}\"; "
  ++ "SEED=\"${NOBLE_DST_SEED:-42}\"; "
  ++ "ROUNDS=\"${NOBLE_DST_ROUNDS:-6}\"; "
  ++ "BRANCHES=\"${NOBLE_DST_BRANCHES:-4}\"; "
  ++ "TICKS=\"${NOBLE_DST_TICKS:-800}\"; "
  ++ "BOOTSTRAP=\"${NOBLE_DST_BOOTSTRAP_BUDGET:-20000}\"; "
  ++ "MEMORY_MB=\"${NOBLE_DST_MEMORY_MB:-128}\"; "
  ++ "MODE=\"${NOBLE_DST_MODE:-hybrid}\"; "
  ++ "NEG_BUG=\"${NOBLE_DST_NEG_BUG:-skip_receipt_check}\"; "
  ++ "mkdir -p \"$OUT_ROOT/bin\"; "
  ++ "CTL_BIN=\"${NOBLE_DST_CTL_BIN:-$OUT_ROOT/bin/noble-dst-ctl}\"; "
in

let build_guest_cmd =
  prologue
  ++ "PATCH_ARG=\"patch.crates-io.chaoscontrol-sdk.path=\\\"$CC_REPO/crates/chaoscontrol-sdk\\\"\"; "
  ++ "if [ ! -x \"$CTL_BIN\" ]; then "
  ++ "  cargo build --offline --release --manifest-path tools/noble-chaoscontrol-dst/Cargo.toml "
  ++ "    --bin noble-dst-ctl --target-dir \"$OUT_ROOT/target-host\" --config \"$PATCH_ARG\"; "
  ++ "  cp \"$OUT_ROOT/target-host/release/noble-dst-ctl\" \"$CTL_BIN\"; "
  ++ "fi; "
  ++ "GUEST_BIN=\"${NOBLE_DST_GUEST_BIN:-$OUT_ROOT/bin/noble-dst-guest}\"; "
  ++ "if [ ! -x \"$GUEST_BIN\" ]; then "
  ++ "  MUSL_CARGO=\"${NOBLE_DST_MUSL_CARGO:-cargo}\"; "
  ++ "  MUSL_LINKER=\"${NOBLE_DST_MUSL_LINKER:-x86_64-unknown-linux-musl-gcc}\"; "
  ++ "  CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER=\"$MUSL_LINKER\" "
  ++ "  RUSTFLAGS=\"-C target-feature=+crt-static\" "
  ++ "  \"$MUSL_CARGO\" build --offline --release --target x86_64-unknown-linux-musl "
  ++ "    --manifest-path tools/noble-chaoscontrol-dst/Cargo.toml "
  ++ "    --bin noble-dst-guest --target-dir \"$OUT_ROOT/target-musl\" --config \"$PATCH_ARG\"; "
  ++ "  cp \"$OUT_ROOT/target-musl/x86_64-unknown-linux-musl/release/noble-dst-guest\" \"$GUEST_BIN\"; "
  ++ "fi; "
  ++ "\"$CTL_BIN\" build-initrd "
  ++ "  --guest-bin \"$GUEST_BIN\" "
  ++ "  --out \"$OUT_ROOT/noble-dst-initrd.gz\" "
  ++ "  --disk-out \"$OUT_ROOT/noble-dst-disk.img\" "
  ++ "  --disk-mib 16 "
  ++ "  --receipt-out \"$OUT_ROOT/initrd-receipt.json\""
in

let run_explore_cmd =
  prologue
  ++ "\"$CTL_BIN\" run-explore "
  ++ "  --explore-bin \"$EXPLORE_BIN\" "
  ++ "  --kernel \"$KERNEL\" "
  ++ "  --initrd \"$OUT_ROOT/noble-dst-initrd.gz\" "
  ++ "  --disk \"$OUT_ROOT/noble-dst-disk.img\" "
  ++ "  --out-dir \"$OUT_ROOT/explore-clean\" "
  ++ "  --seed \"$SEED\" "
  ++ "  --rounds \"$ROUNDS\" "
  ++ "  --branches \"$BRANCHES\" "
  ++ "  --ticks \"$TICKS\" "
  ++ "  --bootstrap-budget \"$BOOTSTRAP\" "
  ++ "  --memory-mb \"$MEMORY_MB\" "
  ++ "  --mode \"$MODE\" "
  ++ "  --receipt-out \"$OUT_ROOT/explore-receipt.json\""
in

let run_neg_control_cmd =
  prologue
  ++ "\"$CTL_BIN\" run-neg-control "
  ++ "  --explore-bin \"$EXPLORE_BIN\" "
  ++ "  --kernel \"$KERNEL\" "
  ++ "  --initrd \"$OUT_ROOT/noble-dst-initrd.gz\" "
  ++ "  --disk \"$OUT_ROOT/noble-dst-disk.img\" "
  ++ "  --out-dir \"$OUT_ROOT/neg-control\" "
  ++ "  --bug \"$NEG_BUG\" "
  ++ "  --seed \"$SEED\" "
  ++ "  --rounds 3 "
  ++ "  --branches 2 "
  ++ "  --ticks 600 "
  ++ "  --bootstrap-budget \"$BOOTSTRAP\" "
  ++ "  --memory-mb \"$MEMORY_MB\" "
  ++ "  --mode \"$MODE\" "
  ++ "  --receipt-out \"$OUT_ROOT/neg-control-receipt.json\""
in

let verify_replay_cmd =
  prologue
  ++ "\"$CTL_BIN\" verify-replay "
  ++ "  --explore-bin \"$EXPLORE_BIN\" "
  ++ "  --kernel \"$KERNEL\" "
  ++ "  --initrd \"$OUT_ROOT/noble-dst-initrd.gz\" "
  ++ "  --disk \"$OUT_ROOT/noble-dst-disk.img\" "
  ++ "  --out-dir \"$OUT_ROOT/replay-check\" "
  ++ "  --seed 1337 "
  ++ "  --rounds 3 "
  ++ "  --branches 2 "
  ++ "  --ticks 500 "
  ++ "  --bootstrap-budget \"$BOOTSTRAP\" "
  ++ "  --memory-mb \"$MEMORY_MB\" "
  ++ "  --mode \"$MODE\" "
  ++ "  --receipt-out \"$OUT_ROOT/replay-receipt.json\""
in

let evaluate_verdict_cmd =
  prologue
  ++ "OUT=$(\"$CTL_BIN\" evaluate-verdict "
  ++ "  --explore-json \"$OUT_ROOT/explore-receipt.json\" "
  ++ "  --neg-json \"$OUT_ROOT/neg-control-receipt.json\" "
  ++ "  --replay-json \"$OUT_ROOT/replay-receipt.json\" "
  ++ "  --out-json \"$OUT_ROOT/dst-verdict.json\"); "
  ++ "echo \"noble-dst-verdict:$OUT\""
in

let emit_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/dst-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/dst-verdict.json\"; "
  ++ "echo \"noble-chaoscontrol-dst:PASS\""
in

let fail_closed_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble ChaosControl DST gate denied; inspect $OUT_ROOT/dst-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-chaoscontrol-dst",
    description = "Wave 13 Noble Deterministic Simulation Testing (DST) via ChaosControl KVM: builds static musl noble-dst-guest (Verus noble-pcc-core ca_fs/cap_arena/linear_ring/elf64_loader + dual-bank VirtIO-Blk Receipt-Gated Atomic Slot Table) and initrd -> parallel clean KVM exploration, planted-bug negative control + deterministic reproduce, and paired same-seed deterministic replay verification -> native Merge -> compiled Rust verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T04:45:00Z",
    modified = "2026-12-10T04:45:00Z",
  },
  nodes = [
    shell_node 0 "build_guest" 0 0 0,
    shell_node 1 "run_chaoscontrol_explore" 4 1 0,
    shell_node 2 "run_planted_bug_neg_control" 8 1 1,
    shell_node 3 "verify_deterministic_replay" 12 1 2,
    merge_node 4 "merge_dst_gates" 16 [
      "run_chaoscontrol_explore",
      "run_planted_bug_neg_control",
      "verify_deterministic_replay",
    ] 2 1,
    shell_node 5 "evaluate_dst_verdict" 20 3 1,
    condition_node 6 "gate_dst_verdict" 24 ["all_passed", "denied"] 4 1,
    shell_node 7 "emit_dst_verdict" 27 5 0,
    shell_node 8 "fail_closed_dst_denied" 31 5 2,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 1, target = 12 },
    { source = 5, target = 16 },
    { source = 9, target = 17 },
    { source = 13, target = 18 },
    { source = 19, target = 20 },
    { source = 21, target = 24 },
    { source = 25, target = 27 },
    { source = 26, target = 31 },
  ],
  configs = [
    shell 0 300 build_guest_cmd,
    shell 1 600 run_explore_cmd,
    shell 2 600 run_neg_control_cmd,
    shell 3 600 verify_replay_cmd,
    merge 4 "collect" [
      "run_chaoscontrol_explore",
      "run_planted_bug_neg_control",
      "verify_deterministic_replay",
    ],
    shell 5 30 evaluate_verdict_cmd,
    condition 6 [
      { label = "all_passed", predicate = "contains:noble-dst-verdict:all_passed" },
      { label = "denied", predicate = "contains:noble-dst-verdict:denied" },
    ],
    shell 7 30 emit_verdict_cmd,
    shell 8 15 fail_closed_denied_cmd,
  ],
} | Workflow
)
