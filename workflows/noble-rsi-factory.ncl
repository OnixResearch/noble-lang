# Native Lattice Typed Nickel Workflow DAG for Noble's 4-Stage Verified
# Recursive Self-Improvement (RSI) Factory (Wave 17):
#
# Topology:
#   stage1_fast_kill (Node 0: <50 ms live Zen 5 PROT_NONE + poisoned-stack +
#                     ABI callee-saved canary screen, >= 1,000 differential inputs)
#          |
#          v
#   gate_fast_kill (Condition, Node 1)
#      |                                    |
#   [passed]                             [killed]
#      |                                    v
#      |                       fail_closed_fast_kill_denied (Node 9: verdict.json
#      |                        promoted=false, killed_at_stage=1, exit 1;
#      |                        Stages 2-4 NEVER execute!)
#      v
#   stage2_verify_and_subsume (Node 2: frozen v2 behavioral dossier check +
#                              M1 preconditionImplies / checkSubsumption +
#                              single-kernel .npkg pack + trusted zero-unsafe
#                              noble-witness-check verify-npkg)
#      |               \
#      |                +---------------------------------+
#      v                                                  |
#   stage3_zen5_bench (Node 3: quiet-CPU pinned           |
#                      interleaved A/B Zen 5 bench        |
#                      enforcing Pareto speedup & stack)  |
#      |                                                  |
#      +-----------------------+--------------------------+
#                              |
#                              v
#                     merge_rsi_gates (Merge, Node 4)
#                              |
#                              v
#                     evaluate_rsi_verdict (Node 5)
#                              |
#                              v
#                     gate_promotion (Condition, Node 6)
#                        |                          |
#                    [promote]                   [denied]
#                        v                          v
#        stage4_promote_and_log (Node 7)   fail_closed_rsi_denied (Node 8)
#        (atomic slot swap + append-only   (verdict.json promoted=false,
#         ledger.jsonl + noble-pack         killed_at_stage=2|3, exit 1)
#         sql-export SQLite catalog)
#
# Soundness Invariant:
#   - Strictly outside Noble's TCB; NEVER mutates a frozen spec_id/dossier or
#     fabricates Lean PCC ReleaseReceipts.
#   - Precondition subsumption authority stays in `tools/noble-spec-dossier/dossier.mjs`
#     (`preconditionImplies` / `checkSubsumption`); binary container & receipt
#     verification authority stays in trusted zero-unsafe `noble-witness-check verify-npkg`.
#   - Zero host-local absolute paths; all inputs/outputs are repo-relative or env-configured.
#
# Usage:
#   nickel typecheck workflows/noble-rsi-factory.ncl
#   nickel export workflows/noble-rsi-factory.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-rsi-factory.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-rsi-factory
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-rsi-factory --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_RSI_OUT_DIR:-artifacts/noble-rsi-factory}\"; "
  ++ "SLOT_DIR=\"${NOBLE_RSI_SLOT_DIR:-$OUT_ROOT/slot}\"; "
  ++ "LEDGER_PATH=\"${NOBLE_RSI_LEDGER_PATH:-$OUT_ROOT/ledger.jsonl}\"; "
  ++ "BASELINE=\"${NOBLE_RSI_BASELINE:-wave15_poly1305_mac}\"; "
  ++ "CANDIDATE=\"${NOBLE_RSI_CANDIDATE:-wave16_poly1305_fast}\"; "
  ++ "NWT=\"${NOBLE_WORKFLOW_TOOLS_BIN:-noble-workflow-tools}\"; "
  ++ "if ! command -v \"$NWT\" >/dev/null 2>&1; then "
  ++ "  if [ -x \"$REPO/target/release/noble-workflow-tools\" ]; then NWT=\"$REPO/target/release/noble-workflow-tools\"; "
  ++ "  elif [ -x \"$REPO/target/debug/noble-workflow-tools\" ]; then NWT=\"$REPO/target/debug/noble-workflow-tools\"; fi; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let stage1_fast_kill_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage1-fast-kill "
  ++ "--out-dir \"$OUT_ROOT\" --baseline \"$BASELINE\" --candidate \"$CANDIDATE\""
in

let stage2_verify_and_subsume_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage2-verify-subsume "
  ++ "--out-dir \"$OUT_ROOT\" --baseline \"$BASELINE\" --candidate \"$CANDIDATE\""
in

let stage3_zen5_bench_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage3-zen5-bench "
  ++ "--out-dir \"$OUT_ROOT\" --baseline \"$BASELINE\" --candidate \"$CANDIDATE\""
in

let evaluate_rsi_verdict_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory evaluate-verdict --out-dir \"$OUT_ROOT\""
in

let stage4_promote_and_log_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage4-promote-and-log "
  ++ "--out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\""
in

let fail_closed_rsi_denied_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage-deny --out-dir \"$OUT_ROOT\""
in

let fail_closed_fast_kill_denied_cmd =
  prologue
  ++ "\"$NWT\" rsi-factory stage-deny --out-dir \"$OUT_ROOT\" --stage 1"
in

(
{
  meta = {
    name = "noble-rsi-factory",
    description = "Wave 17 4-Stage Typed Lattice RSI Factory DAG: (1) <50ms live AMD Zen 5 PROT_NONE + poisoned-stack + ABI canary fast-kill screen -> native Condition short-circuiting buggy candidates before packaging -> (2) frozen v2 behavioral dossier + M1 preconditionImplies subsumption + single-kernel .npkg pack + trusted zero-unsafe noble-witness-check verify-npkg -> (3) quiet-CPU interleaved Zen 5 Pareto benchmark -> native Merge -> deterministic evaluator -> native Condition fail-closed gate -> (4) atomic slot promotion + append-only ledger.jsonl + noble-pack sql-export SQLite catalog.",
    created = "2026-12-10T23:30:00Z",
    modified = "2026-12-10T23:30:00Z",
  },
  nodes = [
    shell_node 0 "stage1_fast_kill" 0 0 1,
    condition_node 1 "gate_fast_kill" 4 ["passed", "killed"] 1 1,
    shell_node 2 "stage2_verify_and_subsume" 7 2 0,
    shell_node 3 "stage3_zen5_bench" 11 3 0,
    merge_node 4 "merge_rsi_gates" 15 [
      "stage2_verify_and_subsume",
      "stage3_zen5_bench",
    ] 4 0,
    shell_node 5 "evaluate_rsi_verdict" 18 5 0,
    condition_node 6 "gate_promotion" 22 ["promote", "denied"] 6 0,
    shell_node 7 "stage4_promote_and_log" 25 7 0,
    shell_node 8 "fail_closed_rsi_denied" 29 7 1,
    shell_node 9 "fail_closed_fast_kill_denied" 33 2 2,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 7 },
    { source = 6, target = 33 },
    { source = 8, target = 11 },
    { source = 8, target = 15 },
    { source = 12, target = 16 },
    { source = 17, target = 18 },
    { source = 19, target = 22 },
    { source = 23, target = 25 },
    { source = 24, target = 29 },
  ],
  configs = [
    shell 0 60 stage1_fast_kill_cmd,
    condition 1 [
      { label = "passed", predicate = "contains:rsi-stage1:passed" },
      { label = "killed", predicate = "contains:rsi-stage1:killed:" },
    ],
    shell 2 120 stage2_verify_and_subsume_cmd,
    shell 3 120 stage3_zen5_bench_cmd,
    merge 4 "collect" [
      "stage2_verify_and_subsume",
      "stage3_zen5_bench",
    ],
    shell 5 30 evaluate_rsi_verdict_cmd,
    condition 6 [
      { label = "promote", predicate = "contains:rsi-verdict:promote" },
      { label = "denied", predicate = "contains:rsi-verdict:denied:" },
    ],
    shell 7 60 stage4_promote_and_log_cmd,
    shell 8 30 fail_closed_rsi_denied_cmd,
    shell 9 30 fail_closed_fast_kill_denied_cmd,
  ],
} | Workflow
)
