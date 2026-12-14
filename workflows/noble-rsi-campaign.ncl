# Native Lattice Typed Nickel Workflow DAG for Noble's Autonomous Multi-Round
# RSI Campaign + Self-Hosted Verified BLAKE3 Compression (`noble_blake3_compress`, Wave 18 Track 3).
#
# Topology (34 nodes: 25 atomic shell stages, 6 native Condition gates, 3 native Merge collectors):
#
#   [Round 1: Establish Verified Self-Hosted BLAKE3 Baseline `blake3_compress_v1` (473 B AVX2)]
#     r1_propose -> r1_fast_kill -> r1_gate_fast_kill (Condition)
#       [passed] -> r1_oracle_distill -> r1_verify_subsume -+-> r1_merge_gates (Merge)
#                                        r1_zen5_bench     -+     -> r1_evaluate -> r1_gate_promote (Condition)
#                                                                   [promote] -> r1_promote (slot + ledger + SQLite)
#                                                                   [denied]  -> r1_deny_gate (fail-closed)
#       [killed] -> r1_deny_fast_kill (fail-closed)
#
#   [Round 2: Autonomous RSI Optimization `v1 -> v2` (427 B EVEX `vprord` + Row-1-Fixed)]
#     r1_promote -> r2_propose -> r2_fast_kill -> r2_gate_fast_kill (Condition)
#       [passed] -> r2_oracle_distill -> r2_verify_subsume -+-> r2_merge_gates (Merge)
#                                        r2_zen5_bench     -+     -> r2_evaluate -> r2_gate_promote (Condition)
#                                                                   [promote] -> r2_promote (beats v1 & clang -O3 -march=native!)
#                                                                   [denied]  -> r2_deny_gate (fail-closed)
#       [killed] -> r2_deny_fast_kill (fail-closed)
#
#   [Round 3: Fail-Closed Anti-Cheat Control `blake3_neg_1bit_rot` (vprord $16 -> $17)]
#     r2_promote -> r3_propose_neg -> r3_fast_kill_neg -> r3_gate_fast_kill_neg (Condition)
#       [killed] -> r3_oracle_diagnose_tamper (live Lean 4.35 `noble-proof-oracle diagnose`; Stages 2-4 skipped!)
#       [leaked] -> r3_fail_if_leaked (fail-closed exit 1)
#
#   [Final Multi-Round Merge & Integrity Gate]
#     (r1_promote, r2_promote, r3_oracle_diagnose_tamper) -> merge_campaign_rounds (Merge)
#       -> finalize_campaign -> gate_campaign_verdict (Condition)
#         [pass] -> campaign_verified
#         [fail] -> campaign_fail_closed (exit 1)
#
# Usage:
#   nickel typecheck workflows/noble-rsi-campaign.ncl
#   nickel export workflows/noble-rsi-campaign.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-rsi-campaign.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-rsi-campaign
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-rsi-campaign --allow-local-effects --output json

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
  ++ "OUT_ROOT=\"${NOBLE_RSI_CAMPAIGN_OUT_DIR:-artifacts/noble-rsi-campaign}\"; "
  ++ "SLOT_DIR=\"${NOBLE_RSI_CAMPAIGN_SLOT_DIR:-$OUT_ROOT/slot}\"; "
  ++ "LEDGER_PATH=\"${NOBLE_RSI_CAMPAIGN_LEDGER_PATH:-$OUT_ROOT/ledger.jsonl}\"; "
  ++ "NWT=\"${NOBLE_WORKFLOW_TOOLS_BIN:-noble-workflow-tools}\"; "
  ++ "if ! command -v \"$NWT\" >/dev/null 2>&1; then "
  ++ "  if [ -x \"$REPO/target/release/noble-workflow-tools\" ]; then NWT=\"$REPO/target/release/noble-workflow-tools\"; "
  ++ "  elif [ -x \"$REPO/target/debug/noble-workflow-tools\" ]; then NWT=\"$REPO/target/debug/noble-workflow-tools\"; fi; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let camp = fun args =>
  prologue ++ "\"$NWT\" rsi-factory campaign " ++ args
in

(
{
  meta = {
    name = "noble-rsi-campaign",
    description = "Wave 18 Track 3 Autonomous Multi-Round RSI Campaign DAG: Round 1 establishes self-hosted verified BLAKE3 baseline v1 (473 B AVX2); Round 2 optimizes v1 -> v2 (427 B AVX2+EVEX vprord + row-1-fixed) beating both v1 and clang 21.1.8 -O3 -march=native on pinned Zen 5 CPU 2 with M1 subsumption + noble-witness-check verify-npkg + SQLite export + BLAKE3-chained ledger; Round 3 injects 1-bit tamper killed in <1ms by Stage 1 fast-kill and diagnosed by live Lean 4.35 noble-proof-oracle.",
    created = "2026-12-11T00:45:00Z",
    modified = "2026-12-11T00:45:00Z",
  },
  nodes = [
    # Round 1: Establish v1 baseline (ports 0..44)
    shell_node 0  "r1_propose"        0  0 0,
    shell_node 1  "r1_fast_kill"      4  1 0,
    condition_node 2 "r1_gate_fast_kill" 8 ["passed", "killed"] 2 0,
    shell_node 3  "r1_oracle_distill" 11 3 0,
    shell_node 4  "r1_verify_subsume" 15 4 0,
    shell_node 5  "r1_zen5_bench"     19 5 0,
    merge_node 6  "r1_merge_gates"    23 ["r1_verify_subsume", "r1_zen5_bench"] 6 0,
    shell_node 7  "r1_evaluate"       26 7 0,
    condition_node 8 "r1_gate_promote" 30 ["promote", "denied"] 8 0,
    shell_node 9  "r1_promote"        33 9 0,
    shell_node 10 "r1_deny_fast_kill" 37 3 1,
    shell_node 11 "r1_deny_gate"      41 9 1,

    # Round 2: Optimize v1 -> v2 (ports 45..89)
    shell_node 12 "r2_propose"        45 0 2,
    shell_node 13 "r2_fast_kill"      49 1 2,
    condition_node 14 "r2_gate_fast_kill" 53 ["passed", "killed"] 2 2,
    shell_node 15 "r2_oracle_distill" 56 3 2,
    shell_node 16 "r2_verify_subsume" 60 4 2,
    shell_node 17 "r2_zen5_bench"     64 5 2,
    merge_node 18 "r2_merge_gates"    68 ["r2_verify_subsume", "r2_zen5_bench"] 6 2,
    shell_node 19 "r2_evaluate"       71 7 2,
    condition_node 20 "r2_gate_promote" 75 ["promote", "denied"] 8 2,
    shell_node 21 "r2_promote"        78 9 2,
    shell_node 22 "r2_deny_fast_kill" 82 3 3,
    shell_node 23 "r2_deny_gate"      86 9 3,

    # Round 3: Fail-closed negative control + Proof Oracle diagnosis (ports 90..108)
    shell_node 24 "r3_propose_neg"             90  0 4,
    shell_node 25 "r3_fast_kill_neg"           94  1 4,
    condition_node 26 "r3_gate_fast_kill_neg"  98 ["killed", "leaked"] 2 4,
    shell_node 27 "r3_oracle_diagnose_tamper"  101 3 4,
    shell_node 28 "r3_fail_if_leaked"          105 3 5,

    # Final Campaign Merge & Verdict Gate (ports 109..127)
    merge_node 29 "merge_campaign_rounds" 109 [
      "round1_promoted",
      "round2_promoted",
      "round3_killed_diagnosed",
    ] 5 4,
    shell_node 30 "finalize_campaign"     113 6 4,
    condition_node 31 "gate_campaign_verdict" 117 ["pass", "fail"] 7 4,
    shell_node 32 "campaign_verified"     120 8 4,
    shell_node 33 "campaign_fail_closed"  124 8 5,
  ],
  edges = [
    # Round 1 edges
    { source = 1,  target = 4  },
    { source = 5,  target = 8  },
    { source = 9,  target = 11 },
    { source = 10, target = 37 },
    { source = 12, target = 15 },
    { source = 16, target = 19 },
    { source = 16, target = 23 },
    { source = 20, target = 24 },
    { source = 25, target = 26 },
    { source = 27, target = 30 },
    { source = 31, target = 33 },
    { source = 32, target = 41 },

    # Round 1 -> Round 2 & Final Merge
    { source = 34, target = 45  },
    { source = 34, target = 109 },

    # Round 2 edges
    { source = 46, target = 49 },
    { source = 50, target = 53 },
    { source = 54, target = 56 },
    { source = 55, target = 82 },
    { source = 57, target = 60 },
    { source = 61, target = 64 },
    { source = 61, target = 68 },
    { source = 65, target = 69 },
    { source = 70, target = 71 },
    { source = 72, target = 75 },
    { source = 76, target = 78 },
    { source = 77, target = 86 },

    # Round 2 -> Round 3 & Final Merge
    { source = 79, target = 90  },
    { source = 79, target = 110 },

    # Round 3 edges
    { source = 91,  target = 94  },
    { source = 95,  target = 98  },
    { source = 99,  target = 101 },
    { source = 100, target = 105 },
    { source = 102, target = 111 },

    # Final Campaign Merge -> Evaluate -> Gate
    { source = 112, target = 113 },
    { source = 114, target = 117 },
    { source = 118, target = 120 },
    { source = 119, target = 124 },
  ],
  configs = [
    # Round 1 configs
    shell 0  30  (camp "propose-round --round 1 --out-dir \"$OUT_ROOT\""),
    shell 1  60  (camp "fast-kill --round 1 --out-dir \"$OUT_ROOT\""),
    condition 2 [
      { label = "passed", predicate = "contains:rsi-round1-fastkill:passed" },
      { label = "killed", predicate = "contains:rsi-round1-fastkill:killed:" },
    ],
    shell 3  60  (camp "oracle-check --round 1 --out-dir \"$OUT_ROOT\""),
    shell 4  120 (camp "verify-and-subsume --round 1 --out-dir \"$OUT_ROOT\""),
    shell 5  120 (camp "zen5-bench --round 1 --out-dir \"$OUT_ROOT\""),
    merge 6 "collect" ["r1_verify_subsume", "r1_zen5_bench"],
    shell 7  30  (camp "evaluate-round --round 1 --out-dir \"$OUT_ROOT\""),
    condition 8 [
      { label = "promote", predicate = "contains:rsi-round1-verdict:promote" },
      { label = "denied",  predicate = "contains:rsi-round1-verdict:denied:" },
    ],
    shell 9  60  (camp "promote-round --round 1 --out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\""),
    shell 10 30  (camp "deny-round --round 1 --out-dir \"$OUT_ROOT\""),
    shell 11 30  (camp "deny-round --round 1 --out-dir \"$OUT_ROOT\""),

    # Round 2 configs
    shell 12 30  (camp "propose-round --round 2 --out-dir \"$OUT_ROOT\""),
    shell 13 60  (camp "fast-kill --round 2 --out-dir \"$OUT_ROOT\""),
    condition 14 [
      { label = "passed", predicate = "contains:rsi-round2-fastkill:passed" },
      { label = "killed", predicate = "contains:rsi-round2-fastkill:killed:" },
    ],
    shell 15 60  (camp "oracle-check --round 2 --out-dir \"$OUT_ROOT\""),
    shell 16 120 (camp "verify-and-subsume --round 2 --out-dir \"$OUT_ROOT\""),
    shell 17 120 (camp "zen5-bench --round 2 --out-dir \"$OUT_ROOT\""),
    merge 18 "collect" ["r2_verify_subsume", "r2_zen5_bench"],
    shell 19 30  (camp "evaluate-round --round 2 --out-dir \"$OUT_ROOT\""),
    condition 20 [
      { label = "promote", predicate = "contains:rsi-round2-verdict:promote" },
      { label = "denied",  predicate = "contains:rsi-round2-verdict:denied:" },
    ],
    shell 21 60  (camp "promote-round --round 2 --out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\""),
    shell 22 30  (camp "deny-round --round 2 --out-dir \"$OUT_ROOT\""),
    shell 23 30  (camp "deny-round --round 2 --out-dir \"$OUT_ROOT\""),

    # Round 3 configs
    shell 24 30  (camp "propose-round --round 3 --out-dir \"$OUT_ROOT\""),
    shell 25 60  (camp "fast-kill --round 3 --out-dir \"$OUT_ROOT\""),
    condition 26 [
      { label = "killed", predicate = "contains:rsi-round3-fastkill:killed:" },
      { label = "leaked", predicate = "contains:rsi-round3-fastkill:passed" },
    ],
    shell 27 60  (camp "oracle-check --round 3 --out-dir \"$OUT_ROOT\" --diagnose-tamper"),
    shell 28 30  (camp "deny-round --round 3 --out-dir \"$OUT_ROOT\""),

    # Final Campaign configs
    merge 29 "collect" [
      "round1_promoted",
      "round2_promoted",
      "round3_killed_diagnosed",
    ],
    shell 30 30  (camp "finalize-campaign --out-dir \"$OUT_ROOT\" --slot-dir \"$SLOT_DIR\" --ledger-path \"$LEDGER_PATH\""),
    condition 31 [
      { label = "pass", predicate = "contains:rsi-campaign:PASS" },
      { label = "fail", predicate = "contains:rsi-campaign:FAIL" },
    ],
    shell 32 15  (prologue ++ "echo 'noble-rsi-campaign:VERIFIED_PASS'; cat \"$OUT_ROOT/campaign-verdict.json\""),
    shell 33 15  (prologue ++ "echo 'noble-rsi-campaign:FAIL_CLOSED' >&2; exit 1"),
  ],
} | Workflow
)
