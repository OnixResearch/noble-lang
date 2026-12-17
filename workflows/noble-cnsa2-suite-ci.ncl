# Native Lattice Typed Nickel Workflow DAG for Wave 12+ CNSA 2.0 Suite &
# TCB Assurance CI Pipeline (`noble-cnsa2-suite-ci`):
#
# Topology:
#                     prepare_ci_run (Node 0)
#       +-------------+----------+----------+-------------+
#       |             |          |          |             |
#       v             v          v          v             v
#  tcb_hygiene  tcb_rule_   release_   noble_witness  noble_iroh_
#   (Node 1)    ledger (2)  claims (3) _check_tests(4) store_chaos(5)
#       |             |          |          |             |
#       +-------------+----------+----------+-------------+
#                                |
#                                v
#                  merge_cnsa2_ci_gates (Merge, Node 6)
#                                |
#                                v
#                 evaluate_cnsa2_ci_verdict (Node 7)
#                                |
#                                v
#                 gate_cnsa2_ci_verdict (Condition, Node 8)
#                   |                                   |
#             [all_passed]                           [denied]
#                   v                                   v
#       emit_cnsa2_ci_verdict (Node 9)    fail_closed_cnsa2_ci_denied (Node 10)
#
# Soundness Invariant:
#   - This DAG orchestrates the 5 parallel Wave 12+ CNSA 2.0 + TCB assurance gates
#     and emits an orchestration verdict (`noble-cnsa2-suite-ci-verdict/v1`).
#   - It NEVER fabricates `ReleaseReceipt` / `ReleaseEvidence` or `status: "verified"`.
#   - All cryptographic PCC / LMS / ELF64 / TCB verification authority remains solely
#     inside trusted Rust/Lean/Verus checkers across explicit OS process boundaries.
#
# Usage:
#   nickel typecheck workflows/noble-cnsa2-suite-ci.ncl
#   nickel export workflows/noble-cnsa2-suite-ci.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-cnsa2-suite-ci.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-cnsa2-suite-ci
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-cnsa2-suite-ci --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_CNSA2_CI_OUT_DIR:-artifacts/noble-cnsa2-suite-ci}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let prepare_ci_run_cmd =
  prologue
  ++ "rm -f \"$OUT_ROOT/tcb-hygiene.log\" "
  ++ "\"$OUT_ROOT/tcb-rule-ledger.json\" "
  ++ "\"$OUT_ROOT/release-claims.json\" "
  ++ "\"$OUT_ROOT/witness-check-tests.log\" "
  ++ "\"$OUT_ROOT/iroh-store-chaos.log\" "
  ++ "\"$OUT_ROOT/cnsa2-suite-ci-verdict.json\"; "
  ++ "echo \"prepare_ci_run:ready\""
in

let tcb_hygiene_cmd =
  prologue
  ++ "\"$CARGO\" xtask check-tcb-hygiene > \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "echo \"tcb_hygiene:pass\""
in

let tcb_rule_ledger_cmd =
  prologue
  ++ "\"$CARGO\" run --locked --offline --release -p noble-ci-gates --bin noble-ci-gates -- check-tcb-rule-ledger > \"$OUT_ROOT/tcb-rule-ledger.json\"; "
  ++ "echo \"tcb_rule_ledger:pass\""
in

let release_claims_cmd =
  prologue
  ++ "\"$CARGO\" run --locked --offline --release -p noble-ci-gates --bin noble-ci-gates -- verify-release-claims --check-only > \"$OUT_ROOT/release-claims.json\"; "
  ++ "echo \"release_claims:pass\""
in

let noble_witness_check_tests_cmd =
  prologue
  ++ "\"$CARGO\" test --locked -p noble-witness-check > \"$OUT_ROOT/witness-check-tests.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/witness-check-tests.log\"; "
  ++ "echo \"noble_witness_check_tests:pass\""
in

let noble_iroh_store_chaos_cmd =
  prologue
  ++ "\"$CARGO\" test --manifest-path tools/noble-iroh-store/Cargo.toml > \"$OUT_ROOT/iroh-store-chaos.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/iroh-store-chaos.log\"; "
  ++ "echo \"noble_iroh_store_chaos:pass\""
in

let evaluate_cnsa2_ci_verdict_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const root = process.env.OUT_ROOT; "
  ++ "const hygiene = fs.readFileSync(path.join(root, \"tcb-hygiene.log\"), \"utf8\"); "
  ++ "const ledger = JSON.parse(fs.readFileSync(path.join(root, \"tcb-rule-ledger.json\"), \"utf8\")); "
  ++ "const claims = JSON.parse(fs.readFileSync(path.join(root, \"release-claims.json\"), \"utf8\")); "
  ++ "const witnessLog = fs.readFileSync(path.join(root, \"witness-check-tests.log\"), \"utf8\"); "
  ++ "const irohLog = fs.readFileSync(path.join(root, \"iroh-store-chaos.log\"), \"utf8\"); "
  ++ "const parseCargoSummary = (txt) => { "
  ++ "  const matches = [...txt.matchAll(/test result: (ok|FAILED)\\. (\\d+) passed; (\\d+) failed; (\\d+) ignored;/g)]; "
  ++ "  let passed = 0; let failed = 0; let ignored = 0; let allOk = matches.length > 0; "
  ++ "  for (const m of matches) { "
  ++ "    if (m[1] !== \"ok\") allOk = false; "
  ++ "    passed += Number(m[2]); failed += Number(m[3]); ignored += Number(m[4]); "
  ++ "  } "
  ++ "  return { suites: matches.length, passed, failed, ignored, ok: allOk && passed > 0 && failed === 0 && ignored === 0 }; "
  ++ "}; "
  ++ "const witnessStats = parseCargoSummary(witnessLog); "
  ++ "const irohStats = parseCargoSummary(irohLog); "
  ++ "const chaosTests = [ "
  ++ "  \"chaos_1_byzantine_peer_flood_and_honest_upgrade_over_three_node_quic ... ok\", "
  ++ "  \"chaos_2_monotonicity_under_concurrent_downgrade_over_three_node_quic ... ok\", "
  ++ "  \"chaos_3_crash_recovery_and_torn_slot_resilience_over_three_node_quic ... ok\", "
  ++ "  \"chaos_4_multi_abi_isolation_over_three_node_quic ... ok\", "
  ++ "]; "
  ++ "const allChaosOk = chaosTests.every((t) => irohLog.includes(t)); "
  ++ "const gates = { "
  ++ "  tcb_hygiene: hygiene.includes(\"ALL_TCB_HYGIENE_GATES_PASSED\"), "
  ++ "  tcb_rule_ledger: ledger.status === \"passed\" && ledger.tcb_lock_verified === true && ledger.rules_verified > 0, "
  ++ "  release_claims: claims.status === \"passed\" && claims.mode === \"check-only\", "
  ++ "  noble_witness_check_tests: witnessStats.ok, "
  ++ "  noble_iroh_store_chaos: irohStats.ok && allChaosOk, "
  ++ "}; "
  ++ "const allPassed = Object.values(gates).every(Boolean); "
  ++ "const verdict = { "
  ++ "  schema: \"noble-cnsa2-suite-ci-verdict/v1\", "
  ++ "  trust_role: \"lattice-dag-orchestration-verdict\", "
  ++ "  all_gates_passed: allPassed, "
  ++ "  gates, "
  ++ "  metrics: { "
  ++ "    rules_verified: ledger.rules_verified, "
  ++ "    bedrock_total_prod_loc: ledger.bedrock_total_prod_loc, "
  ++ "    witness_check_tests_passed: witnessStats.passed, "
  ++ "    iroh_store_tests_passed: irohStats.passed, "
  ++ "    chaos_scenarios_verified: chaosTests.length, "
  ++ "  }, "
  ++ "}; "
  ++ "fs.writeFileSync(path.join(root, \"cnsa2-suite-ci-verdict.json\"), JSON.stringify(verdict, null, 2) + \"\\n\"); "
  ++ "console.log(allPassed ? \"cnsa2-suite-ci:all-passed\" : \"cnsa2-suite-ci:denied\"); "
  ++ "'"
in

let emit_cnsa2_ci_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/cnsa2-suite-ci-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/cnsa2-suite-ci-verdict.json\"; "
  ++ "echo \"noble-cnsa2-suite-ci:PASS\""
in

let fail_closed_cnsa2_ci_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: CNSA 2.0 suite CI pipeline denied; inspect $OUT_ROOT/cnsa2-suite-ci-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-cnsa2-suite-ci",
    description = "Wave 12+ CNSA 2.0 + TCB Assurance CI DAG: parallel fan-out across (1) tcb_hygiene, (2) tcb_rule_ledger, (3) release_claims, (4) noble_witness_check_tests, and (5) noble_iroh_store_chaos (live 3-node QUIC Byzantine chaos + O_NOFOLLOW hardening) -> native Merge -> deterministic verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T04:30:00Z",
    modified = "2026-12-10T04:30:00Z",
  },
  nodes = [
    shell_node 0 "prepare_ci_run" 0 0 2,
    shell_node 1 "tcb_hygiene" 4 1 0,
    shell_node 2 "tcb_rule_ledger" 8 1 1,
    shell_node 3 "release_claims" 12 1 2,
    shell_node 4 "noble_witness_check_tests" 16 1 3,
    shell_node 5 "noble_iroh_store_chaos" 20 1 4,
    merge_node 6 "merge_cnsa2_ci_gates" 24 [
      "tcb_hygiene",
      "tcb_rule_ledger",
      "release_claims",
      "noble_witness_check_tests",
      "noble_iroh_store_chaos",
    ] 2 2,
    shell_node 7 "evaluate_cnsa2_ci_verdict" 30 3 2,
    condition_node 8 "gate_cnsa2_ci_verdict" 34 ["all_passed", "denied"] 4 2,
    shell_node 9 "emit_cnsa2_ci_verdict" 37 5 1,
    shell_node 10 "fail_closed_cnsa2_ci_denied" 41 5 3,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 1, target = 12 },
    { source = 1, target = 16 },
    { source = 1, target = 20 },
    { source = 5, target = 24 },
    { source = 9, target = 25 },
    { source = 13, target = 26 },
    { source = 17, target = 27 },
    { source = 21, target = 28 },
    { source = 29, target = 30 },
    { source = 31, target = 34 },
    { source = 35, target = 37 },
    { source = 36, target = 41 },
  ],
  configs = [
    shell 0 30 prepare_ci_run_cmd,
    shell 1 60 tcb_hygiene_cmd,
    shell 2 60 tcb_rule_ledger_cmd,
    shell 3 300 release_claims_cmd,
    shell 4 300 noble_witness_check_tests_cmd,
    shell 5 300 noble_iroh_store_chaos_cmd,
    merge 6 "collect" [
      "tcb_hygiene",
      "tcb_rule_ledger",
      "release_claims",
      "noble_witness_check_tests",
      "noble_iroh_store_chaos",
    ],
    shell 7 30 evaluate_cnsa2_ci_verdict_cmd,
    condition 8 [
      { label = "all_passed", predicate = "contains:cnsa2-suite-ci:all-passed" },
      { label = "denied", predicate = "contains:cnsa2-suite-ci:denied" },
    ],
    shell 9 30 emit_cnsa2_ci_verdict_cmd,
    shell 10 15 fail_closed_cnsa2_ci_denied_cmd,
  ],
} | Workflow
)
