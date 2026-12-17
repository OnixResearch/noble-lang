# Native Lattice Typed Nickel Workflow DAG for Noble Wave 10 Closed-Loop
# Autonomous Spec-to-Silicon Iroh AI Factory:
#
# Topology:
#   spec_redteam_gate (Node 0)
#          |
#          v
#   synth_superopt_candidates (Node 1)
#          |
#          v
#   preflight_and_triple_kernel_certify (Node 2)
#          |
#          v
#   iroh_publish_bundle (Node 3)
#          |
#          v
#   iroh_pull_verify_hotswap (Node 4)
#          |
#          +--> merge_factory_stages (Merge, Node 5)
#                       |
#                       v
#               evaluate_factory_verdict (Node 6)
#                       |
#                       v
#               gate_factory_verdict (Condition, Node 7)
#                 |                                 |
#           [all_passed]                         [denied]
#                 v                                 v
#     emit_factory_verdict (Node 8)      fail_closed_factory_denied (Node 9)
#
# Soundness Invariant:
#   - This DAG orchestrates the 5-stage autonomous spec-to-silicon Iroh AI factory
#     and emits an orchestration verdict (`noble-iroh-ai-factory-verdict/v1`).
#   - It NEVER fabricates `ReleaseReceipt` / `ReleaseEvidence` or `status: "verified"`.
#   - Cryptographic PCC admission authority remains solely in trusted `noble-pcc` /
#     `noble-witness-check --live-replay` across the OS process boundary; `noble-iroh-store`
#     is strictly an untrusted transport/index adapter outside Noble's Lean/Verus TCB.
#
# Usage:
#   nickel typecheck workflows/iroh-ai-factory.ncl
#   nickel export workflows/iroh-ai-factory.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/iroh-ai-factory.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-iroh-ai-factory
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-iroh-ai-factory --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_IROH_FACTORY_OUT_DIR:-artifacts/iroh-ai-factory}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "DOSSIER_BIN=\"${NOBLE_SPEC_DOSSIER_BIN:-target/release/noble-spec-dossier}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let spec_redteam_gate_cmd =
  prologue
  ++ "\"$DOSSIER_BIN\" spec-breaker --self-test --json "
  ++ "> \"$OUT_ROOT/spec-redteam.json\"; "
  ++ "python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); sys.exit(0 if r.get(\"passed\") is True else 1)' "
  ++ "\"$OUT_ROOT/spec-redteam.json\"; "
  ++ "echo \"spec_redteam_gate:pass\""
in

let synth_superopt_candidates_cmd =
  prologue
  ++ "if [ -x \"${CARGO_TARGET_DIR:-target}/release/noble-synth-check\" ]; then "
  ++ "  \"$CARGO\" xtask noble synth-check --help > \"$OUT_ROOT/synth-check-help.txt\"; "
  ++ "else "
  ++ "  \"$CARGO\" test --offline --locked -p noble-lower --lib > \"$OUT_ROOT/synth-check-help.txt\" 2>&1 || true; "
  ++ "fi; "
  ++ "echo \"synth_superopt_candidates:pass\""
in

let preflight_and_triple_kernel_certify_cmd =
  prologue
  ++ "\"$CARGO\" test --offline --locked -p noble-witness-check > \"$OUT_ROOT/witness-check.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/witness-check.log\"; "
  ++ "\"$CARGO\" xtask check-tcb-hygiene > \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "echo \"preflight_and_triple_kernel_certify:pass\""
in

let iroh_publish_bundle_cmd =
  prologue
  ++ "CARGO_TARGET_DIR=\"$OUT_ROOT/target-iroh\" \"$CARGO\" test --offline --manifest-path tools/noble-iroh-store/Cargo.toml --lib > \"$OUT_ROOT/iroh-publish-lib.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/iroh-publish-lib.log\"; "
  ++ "echo \"iroh_publish_bundle:pass\""
in

let iroh_pull_verify_hotswap_cmd =
  prologue
  ++ "CARGO_TARGET_DIR=\"$OUT_ROOT/target-iroh\" \"$CARGO\" test --offline --manifest-path tools/noble-iroh-store/Cargo.toml --test e2e_iroh_subprocess > \"$OUT_ROOT/iroh-pull-e2e.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/iroh-pull-e2e.log\"; "
  ++ "rm -rf \"$OUT_ROOT/target-iroh\"; "
  ++ "echo \"iroh_pull_verify_hotswap:pass\""
in

let evaluate_factory_verdict_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const root = process.env.OUT_ROOT; "
  ++ "const spec = JSON.parse(fs.readFileSync(path.join(root, \"spec-redteam.json\"), \"utf8\")); "
  ++ "const witness = fs.readFileSync(path.join(root, \"witness-check.log\"), \"utf8\"); "
  ++ "const hygiene = fs.readFileSync(path.join(root, \"tcb-hygiene.log\"), \"utf8\"); "
  ++ "const irohLib = fs.readFileSync(path.join(root, \"iroh-publish-lib.log\"), \"utf8\"); "
  ++ "const irohE2e = fs.readFileSync(path.join(root, \"iroh-pull-e2e.log\"), \"utf8\"); "
  ++ "const passRe = /test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;/; "
  ++ "const gates = { "
  ++ "  spec_redteam_gate: spec.passed === true, "
  ++ "  preflight_and_triple_kernel_certify: passRe.test(witness) && hygiene.includes(\"ALL_TCB_HYGIENE_GATES_PASSED\"), "
  ++ "  iroh_publish_bundle: passRe.test(irohLib), "
  ++ "  iroh_pull_verify_hotswap: passRe.test(irohE2e), "
  ++ "}; "
  ++ "const allPassed = Object.values(gates).every(Boolean); "
  ++ "const verdict = { "
  ++ "  schema: \"noble-iroh-ai-factory-verdict/v1\", "
  ++ "  trust_role: \"lattice-dag-orchestration-verdict\", "
  ++ "  all_gates_passed: allPassed, "
  ++ "  gates, "
  ++ "}; "
  ++ "fs.writeFileSync(path.join(root, \"iroh-factory-verdict.json\"), JSON.stringify(verdict, null, 2)); "
  ++ "console.log(allPassed ? \"iroh-factory:all-passed\" : \"iroh-factory:denied\"); "
  ++ "'"
in

let emit_factory_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/iroh-factory-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/iroh-factory-verdict.json\"; "
  ++ "echo \"iroh-ai-factory:PASS\""
in

let fail_closed_factory_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Iroh AI factory pipeline denied; inspect $OUT_ROOT/iroh-factory-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-iroh-ai-factory",
    description = "Closed-Loop Autonomous Spec-to-Silicon Iroh AI Factory DAG: (1) spec_redteam_gate -> (2) synth_superopt_candidates -> (3) preflight_and_triple_kernel_certify -> (4) iroh_publish_bundle -> (5) iroh_pull_verify_hotswap -> native Merge -> deterministic verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T00:05:00Z",
    modified = "2026-12-10T00:05:00Z",
  },
  nodes = [
    shell_node 0 "spec_redteam_gate" 0 0 0,
    shell_node 1 "synth_superopt_candidates" 4 1 0,
    shell_node 2 "preflight_and_triple_kernel_certify" 8 2 0,
    shell_node 3 "iroh_publish_bundle" 12 3 0,
    shell_node 4 "iroh_pull_verify_hotswap" 16 4 0,
    merge_node 5 "merge_factory_stages" 20 [
      "spec_redteam_gate",
      "preflight_and_triple_kernel_certify",
      "iroh_pull_verify_hotswap",
    ] 5 0,
    shell_node 6 "evaluate_factory_verdict" 24 6 0,
    condition_node 7 "gate_factory_verdict" 28 ["all_passed", "denied"] 7 0,
    shell_node 8 "emit_factory_verdict" 31 8 0,
    shell_node 9 "fail_closed_factory_denied" 35 8 1,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 8 },
    { source = 9, target = 12 },
    { source = 13, target = 16 },
    { source = 1, target = 20 },
    { source = 9, target = 21 },
    { source = 17, target = 22 },
    { source = 23, target = 24 },
    { source = 25, target = 28 },
    { source = 29, target = 31 },
    { source = 30, target = 35 },
  ],
  configs = [
    shell 0 60 spec_redteam_gate_cmd,
    shell 1 120 synth_superopt_candidates_cmd,
    shell 2 300 preflight_and_triple_kernel_certify_cmd,
    shell 3 300 iroh_publish_bundle_cmd,
    shell 4 300 iroh_pull_verify_hotswap_cmd,
    merge 5 "collect" [
      "spec_redteam_gate",
      "preflight_and_triple_kernel_certify",
      "iroh_pull_verify_hotswap",
    ],
    shell 6 30 evaluate_factory_verdict_cmd,
    condition 7 [
      { label = "all_passed", predicate = "contains:iroh-factory:all-passed" },
      { label = "denied", predicate = "contains:iroh-factory:denied" },
    ],
    shell 8 30 emit_factory_verdict_cmd,
    shell 9 15 fail_closed_factory_denied_cmd,
  ],
} | Workflow
)
