# Native Lattice Typed Nickel Workflow DAG for Verified AI Agent MCP Firewall
# & Kernel-Checked Vermilion `noble-pcc-core` Assurance Gate (measured no-SMT-discharge provenance) (Wave 21+ Track 6):
#
# Topology:
#   verus_core_check (Node 0) ----------------------+
#   vermilion_zero_z3_check (Node 1) ---------------+
#   firewall_adversarial_and_octet (Node 2) --------+--> merge_firewall_gates (Merge, Node 4)
#   pcc_core_unit_tests (Node 3) -------------------+                 |
#                                                                     v
#                                                        evaluate_firewall_verdict (Node 5)
#                                                                     |
#                                                                     v
#                                                          gate_firewall_verdict (Condition, Node 6)
#                                                            |                              |
#                                                      [all_passed]                      [denied]
#                                                            v                              v
#                                                emit_firewall_verdict (Node 7)   fail_closed_denied (Node 8)
#
# Soundness Invariant:
#   - Orchestrates independent Verus (`cargo xtask verify-verus`), Kernel-checked Vermilion Lean 4 + `#vrml_audit`
#     (`cargo xtask verify-vermilion-core`) with measured no-SMT-discharge provenance, `noble-pcc-core` unit tests, and `noble-agent-firewall`
#     16-test adversarial exploit suite + `cargo-octet` static check.
#   - NEVER fabricates `ReleaseReceipt` / `VerifiedPolicyBundle` or bypasses `noble-witness-check`.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#
# Usage:
#   nickel typecheck workflows/noble-agent-firewall-e2e.ncl
#   nickel export workflows/noble-agent-firewall-e2e.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-agent-firewall-e2e.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-agent-firewall-e2e
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-agent-firewall-e2e --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_FIREWALL_OUT_DIR:-artifacts/noble-agent-firewall-e2e}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "OCTET=\"${NOBLE_OCTET_BIN:-cargo-octet}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let verus_core_check_cmd =
  prologue
  ++ "\"$CARGO\" xtask verify-verus > \"$OUT_ROOT/verus-core.log\" 2>&1; "
  ++ "grep -q \"errors=0\" \"$OUT_ROOT/verus-core.log\"; "
  ++ "echo \"verus_core_check:pass\""
in

let vermilion_zero_z3_check_cmd =
  prologue
  ++ "VRML_ARGS=\"--modules extent_math,interval_math,elf64_loader,ca_fs,cap_arena,linear_ring,mesh_proto,sip_loader\"; "
  ++ "if [ -n \"${VERMILION_ROOT:-}\" ]; then "
  ++ "  \"$CARGO\" xtask verify-vermilion-core --vermilion-root \"$VERMILION_ROOT\" $VRML_ARGS > \"$OUT_ROOT/vermilion-core.json\"; "
  ++ "else "
  ++ "  \"$CARGO\" xtask verify-vermilion-core $VRML_ARGS > \"$OUT_ROOT/vermilion-core.json\"; "
  ++ "fi; "
  ++ "\"$BUN\" -e 'const fs=require(\"node:fs\"); const r=JSON.parse(fs.readFileSync(process.argv[1],\"utf8\")); "
  ++ "const p=r.lean_verified_obligation_solver_provenance||{}; const s=r.target_summary||{}; "
  ++ "const ok=r.schema===\"noble-vermilion-core-probe/v3\" && r.all_target_modules_fully_verified===true "
  ++ "&& r.status===\"fully_verified_lean4_kernel_checked\" && r.module_roster && r.module_roster.complete===true "
  ++ "&& r.module_roster.expected && r.module_roster.expected.length===8 "
  ++ "&& p.status===\"measured_no_smt_discharge\" && p.smt_rung_winner_obligations===0 "
  ++ "&& r.z3_used_for_lean_verified_obligations===null && s.refused_functions===0 "
  ++ "&& s.total_obligations>0 && s.audited_verified_obligations_count===s.total_obligations; "
  ++ "if(!ok){console.error(\"FAIL: Vermilion probe is not complete kernel-checked coverage with measured no-SMT-discharge provenance\");process.exit(1);}' "
  ++ "\"$OUT_ROOT/vermilion-core.json\"; "
  ++ "echo \"vermilion_zero_z3_check:pass\""
in

let firewall_adversarial_and_octet_cmd =
  prologue
  ++ "\"$CARGO\" test --offline --manifest-path tools/noble-agent-firewall/Cargo.toml "
  ++ "> \"$OUT_ROOT/firewall-e2e.log\" 2>&1; "
  ++ "(cd tools/noble-agent-firewall && \"$OCTET\" check) "
  ++ "> \"$OUT_ROOT/firewall-octet.log\" 2>&1; "
  ++ "if grep -rnE '^[[:space:]]*#\\[allow\\(' tools/noble-agent-firewall/src/ tools/noble-agent-firewall/tests/; then "
  ++ "  echo 'FAIL: #[allow(...)] forbidden in noble-agent-firewall' >&2; exit 1; "
  ++ "fi; "
  ++ "echo \"firewall_adversarial_and_octet:pass\""
in

let pcc_core_unit_tests_cmd =
  prologue
  ++ "\"$CARGO\" test --offline -p noble-pcc-core > \"$OUT_ROOT/pcc-core-tests.log\" 2>&1; "
  ++ "echo \"pcc_core_unit_tests:pass\""
in

let evaluate_firewall_verdict_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const root = process.env.OUT_ROOT; "
  ++ "const verusLog = fs.readFileSync(path.join(root, \"verus-core.log\"), \"utf8\"); "
  ++ "const vrml = JSON.parse(fs.readFileSync(path.join(root, \"vermilion-core.json\"), \"utf8\")); "
  ++ "const vp = vrml.lean_verified_obligation_solver_provenance || {}; "
  ++ "const fwLog = fs.readFileSync(path.join(root, \"firewall-e2e.log\"), \"utf8\"); "
  ++ "const coreLog = fs.readFileSync(path.join(root, \"pcc-core-tests.log\"), \"utf8\"); "
  ++ "const verusMatch = verusLog.match(/verified=(\\d+)\\s+errors=0/); "
  ++ "const verusVerified = verusMatch ? Number(verusMatch[1]) : 0; "
  ++ "const fwMatch = fwLog.match(/test result: ok\\. (\\d+) passed; 0 failed/g) || []; "
  ++ "const fwPassed = fwMatch.reduce((acc, m) => acc + Number(m.match(/(\\d+) passed/)[1]), 0); "
  ++ "const gates = { "
  ++ "  verus_core_400: verusVerified >= 400 && verusLog.includes(\"PASS [PINNED-CLOSURE]\"), "
  ++ "  vermilion_kernel_checked_measured_no_smt: vrml.schema === \"noble-vermilion-core-probe/v3\" && vrml.all_target_modules_fully_verified === true && vrml.status === \"fully_verified_lean4_kernel_checked\" && vrml.module_roster && vrml.module_roster.complete === true && vrml.module_roster.expected && vrml.module_roster.expected.length === 8 && vp.status === \"measured_no_smt_discharge\" && vp.smt_rung_winner_obligations === 0 && vrml.z3_used_for_lean_verified_obligations === null && vrml.target_summary.refused_functions === 0 && vrml.target_summary.audited_verified_obligations_count === vrml.target_summary.total_obligations, "
  ++ "  firewall_e2e_16: fwPassed >= 16 && !fwLog.includes(\"FAILED\"), "
  ++ "  pcc_core_unit_tests: coreLog.includes(\"test result: ok.\") && !coreLog.includes(\"FAILED\"), "
  ++ "}; "
  ++ "const allPassed = Object.values(gates).every(Boolean); "
  ++ "const verdict = { "
  ++ "  schema: \"noble-agent-firewall-e2e-verdict/v2\", "
  ++ "  trust_role: \"lattice-dag-orchestration-verdict\", "
  ++ "  verus_verified_items: verusVerified, "
  ++ "  vermilion_status: vrml.status, "
  ++ "  vermilion_audited_functions: vrml.target_summary.audited_verified_functions_count, "
  ++ "  vermilion_audited_obligations: vrml.target_summary.audited_verified_obligations_count, "
  ++ "  vermilion_total_obligations: vrml.target_summary.total_obligations, "
  ++ "  vermilion_solver_provenance_status: vp.status, "
  ++ "  vermilion_smt_rung_winner_obligations: vp.smt_rung_winner_obligations, "
  ++ "  firewall_adversarial_tests_passed: fwPassed, "
  ++ "  all_gates_passed: allPassed, "
  ++ "  gates, "
  ++ "}; "
  ++ "fs.writeFileSync(path.join(root, \"firewall-gate-verdict.json\"), JSON.stringify(verdict, null, 2) + \"\\n\"); "
  ++ "console.log(allPassed ? \"agent-firewall-e2e:all-passed\" : \"agent-firewall-e2e:denied\"); "
  ++ "'"
in

let emit_firewall_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/firewall-gate-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/firewall-gate-verdict.json\"; "
  ++ "echo \"noble-agent-firewall-e2e:PASS\""
in

let fail_closed_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: noble-agent-firewall E2E gate denied; inspect $OUT_ROOT/firewall-gate-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-agent-firewall-e2e",
    description = "Wave 21+ Track 6 Typed Lattice DAG: parallel Verus 400+/0-error core check, kernel-checked Vermilion Lean 4 + #vrml_audit check across 8 noble-pcc-core modules with measured no-SMT-discharge provenance, noble-pcc-core unit tests, and noble-agent-firewall 16-test adversarial exploit + cargo-octet gate -> native Merge -> deterministic verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-11T03:15:00Z",
    modified = "2026-12-11T03:15:00Z",
  },
  nodes = [
    shell_node 0 "verus_core_check" 0 0 0,
    shell_node 1 "vermilion_zero_z3_check" 4 0 1,
    shell_node 2 "firewall_adversarial_and_octet" 8 0 2,
    shell_node 3 "pcc_core_unit_tests" 12 0 3,
    merge_node 4 "merge_firewall_gates" 16 [
      "verus_core_check",
      "vermilion_zero_z3_check",
      "firewall_adversarial_and_octet",
      "pcc_core_unit_tests",
    ] 1 1,
    shell_node 5 "evaluate_firewall_verdict" 21 2 1,
    condition_node 6 "gate_firewall_verdict" 25 ["all_passed", "denied"] 3 1,
    shell_node 7 "emit_firewall_verdict" 28 4 0,
    shell_node 8 "fail_closed_denied" 32 4 2,
  ],
  edges = [
    { source = 1, target = 16 },
    { source = 5, target = 17 },
    { source = 9, target = 18 },
    { source = 13, target = 19 },
    { source = 20, target = 21 },
    { source = 22, target = 25 },
    { source = 26, target = 28 },
    { source = 27, target = 32 },
  ],
  configs = [
    shell 0 300 verus_core_check_cmd,
    shell 1 900 vermilion_zero_z3_check_cmd,
    shell 2 180 firewall_adversarial_and_octet_cmd,
    shell 3 120 pcc_core_unit_tests_cmd,
    merge 4 "collect" [
      "verus_core_check",
      "vermilion_zero_z3_check",
      "firewall_adversarial_and_octet",
      "pcc_core_unit_tests",
    ],
    shell 5 30 evaluate_firewall_verdict_cmd,
    condition 6 [
      { label = "all_passed", predicate = "contains:agent-firewall-e2e:all-passed" },
      { label = "denied", predicate = "contains:agent-firewall-e2e:denied" },
    ],
    shell 7 30 emit_firewall_verdict_cmd,
    shell 8 15 fail_closed_denied_cmd,
  ],
} | Workflow
)
