# Native Lattice Typed Nickel Workflow DAG for Noble Step 3:
# Blind AI-Synthesized Composed NVMe Queue Replacement (Candidate A vs Blind AI Impl B).
#
# Topology (2 parallel candidate lanes + Merge + cross-A/B invariant & negative-control gate):
#   cand-a-synth-check -> cand-a-build-pvh-elf -> cand-a-admit-triple-kernel -> cand-a-post-admission-kvm --\
#                                                                                                             +--> join-candidates (Merge) -> cross-ab-invariants-and-negative-controls
#   cand-b-synth-check -> cand-b-build-pvh-elf -> cand-b-admit-triple-kernel -> cand-b-post-admission-kvm --/
#
# Usage:
#   nickel typecheck workflows/step3-build-admit-kvm.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/step3-build-admit-kvm.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-step3-build-admit-kvm
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-step3-build-admit-kvm --allow-local-effects --output json
#
# Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.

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

let prologue =
  "set -eu; "
  ++ "REPO=\"${NOBLE_REPO_ROOT:-$PWD}\"; cd \"$REPO\"; "
  ++ "OUT_ROOT=\"${NOBLE_STEP3_OUT_DIR:-artifacts/step3}\"; "
  ++ "PCC=\"${NOBLE_PCC_LEGACY_BIN:-target/release/noble-pcc-legacy}\"; "
  ++ "LOWER=\"${NOBLE_LOWER_BIN:-target/release/noble-lower}\"; "
  ++ "SYNTH=\"${NOBLE_SYNTH_CHECK_BIN:-target/release/noble-synth-check}\"; "
in

let mk_synth_cmd = fun cid ssa =>
  prologue
  ++ "mkdir -p \"$OUT_ROOT/" ++ cid ++ "\"; "
  ++ "test -x \"$SYNTH\"; "
  ++ "strings \"$SYNTH\" > \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; "
  ++ "if grep -qE 'os_nvme_queue_v2_exec|p_sq_cdw0|m_sq' \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; then exit 1; fi; "
  ++ "rm -f \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; "
  ++ "\"$SYNTH\" --ssa \"" ++ ssa ++ "\" --cases 10000 --json > \"$OUT_ROOT/" ++ cid ++ "/synth-check.json\"; "
  ++ "echo \"" ++ cid ++ ":synth-ok\""
in

let mk_build_cmd = fun cid ssa =>
  prologue
  ++ "mkdir -p \"$OUT_ROOT/" ++ cid ++ "\"; "
  ++ "\"$LOWER\" build-pure-noble-os --r5-hw-composed "
  ++ "--nvme-queue-ssa \"" ++ ssa ++ "\" "
  ++ "--out \"$OUT_ROOT/" ++ cid ++ "/r5-hw-composed.elf\" "
  ++ "> \"$OUT_ROOT/" ++ cid ++ "/build-receipt.json\"; "
  ++ "echo \"" ++ cid ++ ":build-ok\""
in

let mk_admit_cmd = fun cid ssa =>
  prologue
  ++ "mkdir -p \"$OUT_ROOT/" ++ cid ++ "\"; "
  ++ "if [ -n \"${NOBLE_OLEAN_DIR:-}\" ]; then "
  ++ "\"$PCC\" verify-release-profile --profile r5-hw-authorized-nvme-submit "
  ++ "--elf \"$OUT_ROOT/" ++ cid ++ "/r5-hw-composed.elf\" "
  ++ "--candidate-nvme-ssa \"" ++ ssa ++ "\" "
  ++ "--olean-dir \"$NOBLE_OLEAN_DIR\" --require-live-replay "
  ++ "> \"$OUT_ROOT/" ++ cid ++ "/admission-receipt.json\"; "
  ++ "else "
  ++ "\"$PCC\" verify-release-profile --profile r5-hw-authorized-nvme-submit "
  ++ "--elf \"$OUT_ROOT/" ++ cid ++ "/r5-hw-composed.elf\" "
  ++ "--candidate-nvme-ssa \"" ++ ssa ++ "\" --require-live-replay "
  ++ "> \"$OUT_ROOT/" ++ cid ++ "/admission-receipt.json\"; "
  ++ "fi; "
  ++ "echo \"" ++ cid ++ ":admit-ok\""
in

let mk_kvm_cmd = fun cid ssa =>
  prologue
  ++ "if [ -n \"${NOBLE_OLEAN_DIR:-}\" ]; then "
  ++ "bash scripts/test-r5-composed-nvme-kvm.sh "
  ++ "--profile r5-hw-authorized-nvme-submit "
  ++ "--candidate-nvme-ssa \"" ++ ssa ++ "\" "
  ++ "--elf \"$OUT_ROOT/" ++ cid ++ "/r5-hw-composed.elf\" "
  ++ "--admitted-receipt \"$OUT_ROOT/" ++ cid ++ "/admission-receipt.json\" "
  ++ "--noble-pcc-bin \"$PCC\" "
  ++ "--olean-dir \"$NOBLE_OLEAN_DIR\" "
  ++ "--replay-admission --verify-tamper-control "
  ++ "--out-json \"$OUT_ROOT/" ++ cid ++ "/kvm-observed-run.json\"; "
  ++ "else "
  ++ "bash scripts/test-r5-composed-nvme-kvm.sh "
  ++ "--profile r5-hw-authorized-nvme-submit "
  ++ "--candidate-nvme-ssa \"" ++ ssa ++ "\" "
  ++ "--elf \"$OUT_ROOT/" ++ cid ++ "/r5-hw-composed.elf\" "
  ++ "--admitted-receipt \"$OUT_ROOT/" ++ cid ++ "/admission-receipt.json\" "
  ++ "--noble-pcc-bin \"$PCC\" "
  ++ "--replay-admission --verify-tamper-control "
  ++ "--out-json \"$OUT_ROOT/" ++ cid ++ "/kvm-observed-run.json\"; "
  ++ "fi; "
  ++ "echo \"" ++ cid ++ ":kvm-and-tamper-ok\""
in

let cross_ab_cmd =
  prologue
  ++ "python3 scripts/step3-check-cross-ab.py "
  ++ "--out-root \"$OUT_ROOT\" "
  ++ "--pcc-bin \"$PCC\""
in

(
{
  meta = {
    name = "noble-step3-build-admit-kvm",
    description = "Noble Step 3 Day-30 North Star DAG: parallel synth-check -> build-pvh-elf -> triple-kernel r5-hw-authorized-nvme-submit admission -> post-admission QEMU KVM + 1-bit tamper control for Candidate A (os_nvme_queue_v2.nssa) and Blind Cross-Family AI Impl B (os_nvme_queue_v2_ai_b.nssa), joined via native Merge into cross-A/B invariant and crossed-artifact negative controls.",
    created = "2026-12-07T05:55:00Z",
    modified = "2026-12-07T21:10:00Z",
  },
  nodes = [
    shell_node 0 "cand-a-synth-check" 0 0 0,
    shell_node 1 "cand-a-build-pvh-elf" 4 1 0,
    shell_node 2 "cand-a-admit-triple-kernel" 8 2 0,
    shell_node 3 "cand-a-post-admission-kvm" 12 3 0,
    shell_node 4 "cand-b-synth-check" 16 0 1,
    shell_node 5 "cand-b-build-pvh-elf" 20 1 1,
    shell_node 6 "cand-b-admit-triple-kernel" 24 2 1,
    shell_node 7 "cand-b-post-admission-kvm" 28 3 1,
    merge_node 8 "join-candidates" 32 ["cand_a", "cand_b"] 4 0,
    shell_node 9 "cross-ab-invariants-and-negative-controls" 35 5 0,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 8 },
    { source = 9, target = 12 },
    { source = 17, target = 20 },
    { source = 21, target = 24 },
    { source = 25, target = 28 },
    { source = 13, target = 32 },
    { source = 29, target = 33 },
    { source = 34, target = 35 },
  ],
  configs = [
    shell 0 30 (mk_synth_cmd "candidate-a" "kernels/os/os_nvme_queue_v2.nssa"),
    shell 1 120 (mk_build_cmd "candidate-a" "kernels/os/os_nvme_queue_v2.nssa"),
    shell 2 2400 (mk_admit_cmd "candidate-a" "kernels/os/os_nvme_queue_v2.nssa"),
    shell 3 2400 (mk_kvm_cmd "candidate-a" "kernels/os/os_nvme_queue_v2.nssa"),
    shell 4 30 (mk_synth_cmd "candidate-b" "kernels/os/os_nvme_queue_v2_ai_b.nssa"),
    shell 5 120 (mk_build_cmd "candidate-b" "kernels/os/os_nvme_queue_v2_ai_b.nssa"),
    shell 6 2400 (mk_admit_cmd "candidate-b" "kernels/os/os_nvme_queue_v2_ai_b.nssa"),
    shell 7 2400 (mk_kvm_cmd "candidate-b" "kernels/os/os_nvme_queue_v2_ai_b.nssa"),
    merge 8 "collect" ["cand_a", "cand_b"],
    shell 9 1200 cross_ab_cmd,
  ],
} | Workflow
)
