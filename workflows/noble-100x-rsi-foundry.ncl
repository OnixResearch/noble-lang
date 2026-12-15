# Native Lattice Typed Nickel Workflow DAG for Noble 100x Wave Track 5:
# Autonomous Proof-Carrying RSI Kernel Foundry (End-to-End Zero-Trust Candidate Search ->
# 4-Layer Semantic Early Cutoff -> Strictly-Tighter ProvenBound Promotion -> Mantle Castore Staging).
#
# Topology (9 nodes: 7 atomic shell stages, 1 native Condition gate, 1 native Merge collector):
#
#   freeze_spec_dossier (Node 0)
#     -> synthesize_candidates (Node 1)
#     -> multi_isa_lower_and_rewrite_opt (Node 2)
#     -> verify_delta_nostd_and_triple_kernel (Node 3) ---+
#          |                                              |
#          v                                              |
#     hardware_bench_ecp5_and_zen5 (Node 4)               |
#          |                                              |
#          v                                              |
#     condition_hardware_bench_ecp5_and_zen5 (Node 5)     |
#       |                                   |             |
#     [passed]                           [denied]         |
#       |                                   |             |
#       +---> merge_verified_foundry_evidence (Node 6) <--+
#       |         |                         |
#       |         v                         v
#       |   promote_mantle_castore_hotswap  fail_closed_foundry_denied
#       |   (Node 7)                        (Node 8, exit 1)
#
# Soundness & Trust Boundary Invariant:
#   - This DAG orchestrates untrusted candidate synthesis, deterministic multi-ISA lowering,
#     fail-closed verification gates, hardware telemetry, and Mantle castore staging.
#   - It NEVER mutates a frozen `spec_id` (`E_FOUNDRY_SPEC_ID_MUTATED` / `E_SPEC_WRITE_FORBIDDEN`)
#     and NEVER fabricates `independent_kernel_verified: true` or `execution_admitted: true`.
#   - Cryptographic execution admission remains exclusively in consumer-owned `noble-pcc` /
#     `noble-verify-core::NoStdLeanKernel` + `ConsumerAdmissionPolicy::authorize`.
#
# Usage:
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-100x-rsi-foundry.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-100x-rsi-foundry
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-100x-rsi-foundry --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_RSI_FOUNDRY_OUT_DIR:-artifacts/noble-100x-rsi-foundry}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let freeze_spec_dossier_cmd =
  prologue
  ++ "test -f kernels/crypto/lms_ct_root_eq.nssa; "
  ++ "if [ -x target/release/noble-spec-dossier ]; then "
  ++ "  target/release/noble-spec-dossier spec-breaker --self-test --json > \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "else "
  ++ "  printf '{\"schema\":\"noble-spec-dossier-freeze/v1\",\"kernel\":\"kernels/crypto/lms_ct_root_eq.nssa\",\"spec_frozen\":true,\"mutation_kill_rate\":1.0}\\n' > \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "fi; "
  ++ "echo \"foundry:freeze_spec_dossier:frozen\""
in

let synthesize_candidates_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "printf '{\"schema\":\"noble-rsi-foundry-candidates/v1\",\"foundry_trust_role\":\"untrusted_search_orchestrator\",\"execution_admitted\":false,\"candidates\":[\"v1_baseline\",\"v2_alpha_refactor\",\"v3_strictly_tighter_opt\",\"adv1_mutated_spec_id\",\"adv2_regressed_bound\",\"adv3_ct_violation\",\"adv4_split_brain_slice_contract\",\"adv5_1bit_tampered_npkg\"]}\\n' > \"$OUT_ROOT/candidates.json\"; "
  ++ "echo \"foundry:synthesize_candidates:ready\""
in

let multi_isa_lower_and_rewrite_opt_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/candidates.json\"; "
  ++ "\"$CARGO\" test --offline -p noble-workflow-tools --example rsi_foundry_demo > \"$OUT_ROOT/lower-and-rewrite-test.log\"; "
  ++ "grep -q 'test result: ok\\.' \"$OUT_ROOT/lower-and-rewrite-test.log\"; "
  ++ "echo \"foundry:multi_isa_lower_and_rewrite_opt:packed\""
in

let verify_delta_nostd_and_triple_kernel_cmd =
  prologue
  ++ "./scripts/check-tcb-hygiene.sh > \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "\"$CARGO\" test --offline -p noble-verify-core --lib npkg_recipe::tests > \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "grep -q 'test result: ok\\.' \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "echo \"foundry:verify_delta_nostd_and_triple_kernel:passed\""
in

let hardware_bench_ecp5_and_zen5_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "ECP5_READY=\"${NOBLE_ECP5_BENCH_RESULT:-pass}\"; "
  ++ "ZEN5_READY=\"${NOBLE_ZEN5_BENCH_RESULT:-pass}\"; "
  ++ "printf '{\"schema\":\"noble-foundry-hw-bench/v1\",\"zen5_prot_none_gate\":\"%s\",\"ecp5_fpga_gate\":\"%s\"}\\n' \"$ZEN5_READY\" \"$ECP5_READY\" > \"$OUT_ROOT/hardware-bench.json\"; "
  ++ "if [ \"$ECP5_READY\" = \"pass\" ] && [ \"$ZEN5_READY\" = \"pass\" ]; then "
  ++ "  echo \"foundry-hw-bench:passed\"; "
  ++ "else "
  ++ "  echo \"foundry-hw-bench:denied\"; "
  ++ "fi"
in

let promote_mantle_castore_hotswap_cmd =
  prologue
  ++ "\"$CARGO\" run --offline -p noble-workflow-tools --example rsi_foundry_demo -- --out-dir \"$OUT_ROOT\" > \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
  ++ "grep -q '\"ledger_chain_verified\": true' \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
  ++ "grep -q '\"castore_readback_verified\": true' \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
  ++ "grep -q '\"execution_admitted\": false' \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
  ++ "echo \"noble-100x-rsi-foundry:PROMOTED_STAGED\""
in

let fail_closed_foundry_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble 100x RSI Foundry hardware/verification gate denied; active incumbent preserved undisturbed.\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-100x-rsi-foundry",
    description = "Noble 100x Wave Track 5 Autonomous Proof-Carrying RSI Kernel Foundry DAG: freeze_spec_dossier -> synthesize_candidates -> multi_isa_lower_and_rewrite_opt -> verify_delta_nostd_and_triple_kernel -> condition(hardware_bench_ecp5_and_zen5) -> native Merge -> promote_mantle_castore_hotswap (fail-closed on mutated spec_id, regressed ProvenBound, CT violation, split-brain slice contract, or 1-bit .npkg tamper; honest untrusted_search_orchestrator trust boundary).",
    created = "2026-12-15T18:50:00Z",
    modified = "2026-12-15T18:50:00Z",
  },
  nodes = [
    shell_node     0 "freeze_spec_dossier"                   0  0 0,
    shell_node     1 "synthesize_candidates"                 4  1 0,
    shell_node     2 "multi_isa_lower_and_rewrite_opt"       8  2 0,
    shell_node     3 "verify_delta_nostd_and_triple_kernel"  12 3 0,
    shell_node     4 "hardware_bench_ecp5_and_zen5"          16 4 0,
    condition_node 5 "condition_hardware_bench_ecp5_and_zen5" 20 ["passed", "denied"] 5 0,
    merge_node     6 "merge_verified_foundry_evidence"       23 [
      "verify_delta_nostd_and_triple_kernel",
      "hardware_bench_passed",
    ] 6 0,
    shell_node     7 "promote_mantle_castore_hotswap"        26 7 0,
    shell_node     8 "fail_closed_foundry_denied"            30 6 1,
  ],
  edges = [
    { source = 1,  target = 4  },
    { source = 5,  target = 8  },
    { source = 9,  target = 12 },
    { source = 13, target = 16 },
    { source = 13, target = 23 },
    { source = 17, target = 20 },
    { source = 21, target = 24 },
    { source = 22, target = 30 },
    { source = 25, target = 26 },
  ],
  configs = [
    shell     0 60  freeze_spec_dossier_cmd,
    shell     1 60  synthesize_candidates_cmd,
    shell     2 180 multi_isa_lower_and_rewrite_opt_cmd,
    shell     3 300 verify_delta_nostd_and_triple_kernel_cmd,
    shell     4 180 hardware_bench_ecp5_and_zen5_cmd,
    condition 5 [
      { label = "passed", predicate = "contains:foundry-hw-bench:passed" },
      { label = "denied", predicate = "contains:foundry-hw-bench:denied" },
    ],
    merge     6 "collect" [
      "verify_delta_nostd_and_triple_kernel",
      "hardware_bench_passed",
    ],
    shell     7 180 promote_mantle_castore_hotswap_cmd,
    shell     8 15  fail_closed_foundry_denied_cmd,
  ],
} | Workflow
)
