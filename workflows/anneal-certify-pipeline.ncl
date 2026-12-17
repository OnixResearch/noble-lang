# Native Lattice Typed Nickel Workflow DAG for Noble AI-Native Anneal+Noble Certification Pipeline:
# Zero-Human-`.nssa` Boundary Gate Orchestration across Spec-Breaker, MCP/Skills Confinement,
# TCB Hygiene, Witness-Checker + Anneal Pre-Flight Boundary, and Vermilion Kernel-Checked Core Verification with Measured No-SMT-Discharge Provenance.
#
# Topology:
#   spec_break (Node 0) -----------------------+
#   mcp_and_skills_gate (Node 1) --------------+
#   tcb_hygiene_gate (Node 2) -----------------+--> merge_boundary_verdict (Merge, Node 5)
#   preflight_and_witness_gate (Node 3) -------+            |
#   vermilion_zero_z3_core_gate (Node 4) ------+            v
#                                                evaluate_boundary_verdict (Node 6)
#                                                           |
#                                                           v
#                                                gate_boundary_verdict (Condition, Node 7)
#                                                  |                                 |
#                                            [all_passed]                         [denied]
#                                                  v                                 v
#                                      emit_certified_verdict (Node 8)   fail_closed_boundary_denied (Node 9)
#
# Soundness Invariant:
#   - This DAG orchestrates independent verification gates and emits a structured orchestration
#     verdict (`noble-anneal-certify-pipeline-verdict/v1`, `trust_role: "lattice-dag-orchestration-verdict"`).
#   - It NEVER fabricates `ReleaseReceipt` / `ReleaseEvidence` or `independent_kernel_verified: true`.
#   - Cryptographic PCC admission authority remains solely in trusted `noble-pcc` (Lean 4.35 +
#     `nanoda_bin` 8 MiB stack + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`)
#     and pinned Verus (`400/400`) + Vermilion `#vrml_audit` (`680/680` kernel-checked core, measured no-SMT-discharge provenance).
#
# Usage:
#   nickel typecheck workflows/anneal-certify-pipeline.ncl
#   nickel export workflows/anneal-certify-pipeline.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/anneal-certify-pipeline.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-anneal-certify-pipeline
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-anneal-certify-pipeline --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_ANNEAL_OUT_DIR:-artifacts/anneal-certify}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "DOSSIER_BIN=\"${NOBLE_SPEC_DOSSIER_BIN:-target/release/noble-spec-dossier}\"; "
  ++ "TOOLS_BIN=\"${NOBLE_TOOLS_BIN:-target/release/noble-tools}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let spec_break_cmd =
  prologue
  ++ "\"$DOSSIER_BIN\" spec-breaker --self-test --json "
  ++ "> \"$OUT_ROOT/spec-break.json\"; "
  ++ "python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); sys.exit(0 if r.get(\"passed\") is True else 1)' "
  ++ "\"$OUT_ROOT/spec-break.json\"; "
  ++ "echo \"spec_break:pass\""
in

let mcp_and_skills_cmd =
  prologue
  ++ "\"$TOOLS_BIN\" mcp-server --self-test > \"$OUT_ROOT/mcp-server-test.json\"; "
  ++ "\"$CARGO\" xtask noble skill list > \"$OUT_ROOT/skill-list.txt\"; "
  ++ "python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); sys.exit(0 if r.get(\"passed\") is True and r.get(\"assertions_passed\", 0) >= 101 and r.get(\"skills_verified\") == 4 else 1)' "
  ++ "\"$OUT_ROOT/mcp-server-test.json\"; "
  ++ "echo \"mcp_and_skills_gate:pass\""
in

let tcb_hygiene_cmd =
  prologue
  ++ "\"$CARGO\" xtask check-tcb-hygiene > \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "echo \"tcb_hygiene_gate:pass\""
in

let preflight_and_witness_cmd =
  prologue
  ++ "\"$CARGO\" tree --locked -p noble-witness-check --depth 2 > \"$OUT_ROOT/witness-check-tree.txt\"; "
  ++ "if grep -qE 'noble-lower|noble-research|noble-pcc-legacy|noble-embed' \"$OUT_ROOT/witness-check-tree.txt\"; then "
  ++ "  echo \"FAIL: noble-witness-check pulled forbidden compiler/legacy/embed dependency\" >&2; exit 1; "
  ++ "fi; "
  ++ "\"$CARGO\" test --locked -p noble-witness-check > \"$OUT_ROOT/witness-check-test.log\"; "
  ++ "\"$CARGO\" test --locked -p noble-pcc --test anneal_preflight_boundary > \"$OUT_ROOT/anneal-preflight-test.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/witness-check-test.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/anneal-preflight-test.log\"; "
  ++ "echo \"preflight_and_witness_gate:pass\""
in

let vermilion_zero_z3_core_cmd =
  prologue
  ++ "if [ -n \"${NOBLE_VERMILION_ROOT:-}\" ]; then "
  ++ "  \"$CARGO\" xtask verify-vermilion-core --vermilion-root \"$NOBLE_VERMILION_ROOT\" > \"$OUT_ROOT/vermilion-core.json\"; "
  ++ "else "
  ++ "  \"$CARGO\" xtask verify-vermilion-core > \"$OUT_ROOT/vermilion-core.json\"; "
  ++ "fi; "
  ++ "\"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const r = JSON.parse(fs.readFileSync(process.argv[1], \"utf8\")); "
  ++ "const s = r.target_summary || {}; "
  ++ "const p = r.lean_verified_obligation_solver_provenance || {}; "
  ++ "const ok = r.schema === \"noble-vermilion-core-probe/v3\" "
  ++ "  && r.all_target_modules_fully_verified === true "
  ++ "  && r.status === \"fully_verified_lean4_kernel_checked\" "
  ++ "  && r.module_roster && r.module_roster.complete === true "
  ++ "  && r.module_roster.expected && r.module_roster.expected.length >= 8 "
  ++ "  && p.status === \"measured_no_smt_discharge\" "
  ++ "  && p.smt_rung_winner_obligations === 0 "
  ++ "  && r.z3_used_for_lean_verified_obligations === null "
  ++ "  && s.failed_obligations === 0 "
  ++ "  && s.total_obligations >= 680 "
  ++ "  && s.audited_verified_obligations_count === s.total_obligations "
  ++ "  && s.audited_verified_functions_count >= 57; "
  ++ "if (!ok) { console.error(\"FAIL: Vermilion core gate did not reach 680/680 with complete roster and measured no-SMT-discharge provenance\"); process.exit(1); } "
  ++ "' \"$OUT_ROOT/vermilion-core.json\"; "
  ++ "echo \"vermilion_zero_z3_core_gate:pass\""
in

let evaluate_boundary_verdict_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const root = process.env.OUT_ROOT; "
  ++ "const spec = JSON.parse(fs.readFileSync(path.join(root, \"spec-break.json\"), \"utf8\")); "
  ++ "const mcp = JSON.parse(fs.readFileSync(path.join(root, \"mcp-server-test.json\"), \"utf8\")); "
  ++ "const hygieneLog = fs.readFileSync(path.join(root, \"tcb-hygiene.log\"), \"utf8\"); "
  ++ "const witnessTree = fs.readFileSync(path.join(root, \"witness-check-tree.txt\"), \"utf8\"); "
  ++ "const witnessTest = fs.readFileSync(path.join(root, \"witness-check-test.log\"), \"utf8\"); "
  ++ "const preflightTest = fs.readFileSync(path.join(root, \"anneal-preflight-test.log\"), \"utf8\"); "
  ++ "const vermilion = JSON.parse(fs.readFileSync(path.join(root, \"vermilion-core.json\"), \"utf8\")); "
  ++ "const vs = vermilion.target_summary || {}; "
  ++ "const vp = vermilion.lean_verified_obligation_solver_provenance || {}; "
  ++ "const gates = { "
  ++ "  spec_break: spec.passed === true, "
  ++ "  mcp_and_skills_gate: mcp.passed === true && mcp.assertions_passed >= 101 && mcp.skills_verified === 4, "
  ++ "  tcb_hygiene_gate: hygieneLog.includes(\"ALL_TCB_HYGIENE_GATES_PASSED\"), "
  ++ "  preflight_and_witness_gate: !/noble-lower|noble-research|noble-pcc-legacy|noble-embed/.test(witnessTree) "
  ++ "    && /test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;/.test(witnessTest) "
  ++ "    && /test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;/.test(preflightTest), "
  ++ "  vermilion_kernel_checked_gate: vermilion.all_target_modules_fully_verified === true "
  ++ "    && vermilion.status === \"fully_verified_lean4_kernel_checked\" "
  ++ "    && vermilion.module_roster && vermilion.module_roster.complete === true "
  ++ "    && vermilion.module_roster.expected && vermilion.module_roster.expected.length >= 8 "
  ++ "    && vp.status === \"measured_no_smt_discharge\" "
  ++ "    && vp.smt_rung_winner_obligations === 0 "
  ++ "    && vermilion.z3_used_for_lean_verified_obligations === null "
  ++ "    && vs.failed_obligations === 0 "
  ++ "    && vs.total_obligations >= 680 "
  ++ "    && vs.audited_verified_obligations_count === vs.total_obligations, "
  ++ "}; "
  ++ "const allPassed = Object.values(gates).every(Boolean); "
  ++ "const verdict = { "
  ++ "  schema: \"noble-anneal-certify-pipeline-verdict/v1\", "
  ++ "  trust_role: \"lattice-dag-orchestration-verdict\", "
  ++ "  all_gates_passed: allPassed, "
  ++ "  gates, "
  ++ "  mcp_assertions_passed: mcp.assertions_passed, "
  ++ "  vermilion_audited_obligations: vs.audited_verified_obligations_count, "
  ++ "  vermilion_total_obligations: vs.total_obligations, "
  ++ "  vermilion_audited_functions: vs.audited_verified_functions_count, "
  ++ "  z3_used_for_lean_verified_obligations: vermilion.z3_used_for_lean_verified_obligations, "
  ++ "  solver_provenance_status: vp.status, "
  ++ "  smt_rung_winner_obligations: vp.smt_rung_winner_obligations, "
  ++ "}; "
  ++ "fs.writeFileSync(path.join(root, \"anneal-boundary-verdict.json\"), JSON.stringify(verdict, null, 2)); "
  ++ "console.log(allPassed ? \"anneal-boundary:all-passed\" : \"anneal-boundary:denied\"); "
  ++ "'"
in

let emit_certified_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/anneal-boundary-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/anneal-boundary-verdict.json\"; "
  ++ "echo \"anneal-certify-pipeline:PASS\""
in

let fail_closed_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Anneal+Noble boundary certification pipeline denied; inspect $OUT_ROOT/anneal-boundary-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-anneal-certify-pipeline",
    description = "Noble AI-Native Anneal+Noble Certification Pipeline DAG: parallel fail-closed gates (1) adversarial spec-breaker self-test, (2) 101-assertion MCP & 4-skill confinement gate, (3) 10/10 TCB hygiene & prod_loc ratchet, (4) standalone zero-compiler-dep noble-witness-check + Anneal <1ms Option B pre-flight & BoundaryAuditLedger gate, and (5) 100% kernel-checked Vermilion noble-pcc-core gate (680/680 obligations, 57/57 functions) with measured no-SMT-discharge provenance -> native Merge -> deterministic verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-09T16:45:00Z",
    modified = "2026-12-09T16:45:00Z",
  },
  nodes = [
    shell_node 0 "spec_break" 0 0 0,
    shell_node 1 "mcp_and_skills_gate" 4 0 1,
    shell_node 2 "tcb_hygiene_gate" 8 0 2,
    shell_node 3 "preflight_and_witness_gate" 12 0 3,
    shell_node 4 "vermilion_zero_z3_core_gate" 16 0 4,
    merge_node 5 "merge_boundary_verdict" 20 [
      "spec_break",
      "mcp_and_skills_gate",
      "tcb_hygiene_gate",
      "preflight_and_witness_gate",
      "vermilion_zero_z3_core_gate",
    ] 1 2,
    shell_node 6 "evaluate_boundary_verdict" 26 2 2,
    condition_node 7 "gate_boundary_verdict" 30 ["all_passed", "denied"] 3 2,
    shell_node 8 "emit_certified_verdict" 33 4 1,
    shell_node 9 "fail_closed_boundary_denied" 37 4 3,
  ],
  edges = [
    { source = 1, target = 20 },
    { source = 5, target = 21 },
    { source = 9, target = 22 },
    { source = 13, target = 23 },
    { source = 17, target = 24 },
    { source = 25, target = 26 },
    { source = 27, target = 30 },
    { source = 31, target = 33 },
    { source = 32, target = 37 },
  ],
  configs = [
    shell 0 60 spec_break_cmd,
    shell 1 60 mcp_and_skills_cmd,
    shell 2 60 tcb_hygiene_cmd,
    shell 3 300 preflight_and_witness_cmd,
    shell 4 900 vermilion_zero_z3_core_cmd,
    merge 5 "collect" [
      "spec_break",
      "mcp_and_skills_gate",
      "tcb_hygiene_gate",
      "preflight_and_witness_gate",
      "vermilion_zero_z3_core_gate",
    ],
    shell 6 30 evaluate_boundary_verdict_cmd,
    condition 7 [
      { label = "all_passed", predicate = "contains:anneal-boundary:all-passed" },
      { label = "denied", predicate = "contains:anneal-boundary:denied" },
    ],
    shell 8 30 emit_certified_verdict_cmd,
    shell 9 15 fail_closed_denied_cmd,
  ],
} | Workflow
)
