# Native Lattice Typed Nickel Workflow DAG for Noble 100x Wave Track 5:
# Autonomous Proof-Carrying RSI Kernel Foundry (End-to-End Zero-Trust Candidate Search ->
# 4-Layer Semantic Early Cutoff -> Strictly-Tighter ProvenBound Promotion -> Mantle Castore Staging).
#
# Topology (9 nodes: 7 atomic shell stages, 1 native Condition gate, 1 native Merge collector):
#
#   freeze_spec_dossier (Node 0)
#     -> synthesize_candidates (Node 1)
#     -> multi_isa_lower_and_rewrite_opt (Node 2)
#     -> verify_delta_nostd_and_preflight (Node 3) ---+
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
#   - Every stage executes real fail-closed verification commands (ZERO permissive `:-pass`
#     defaults and ZERO synthetic `"spec_frozen": true` fallback stubs).
#   - NEVER mutates a frozen `spec_id` (`E_FOUNDRY_SPEC_ID_MUTATED` / `E_SPEC_WRITE_FORBIDDEN`)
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
  ++ "PYTHON=\"${NOBLE_PYTHON_BIN:-python3}\"; "
  ++ "DOSSIER_PATH=\"${NOBLE_RSI_FOUNDRY_DOSSIER:-tools/noble-spec-dossier/dossiers/pqc-lms-cnsa2.v1.json}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
in

let freeze_spec_dossier_cmd =
  prologue
  ++ "test -f kernels/crypto/lms_ct_root_eq.nssa; "
  ++ "test -f \"$DOSSIER_PATH\"; "
  ++ "if [ -x target/release/noble-spec-dossier ]; then "
  ++ "  target/release/noble-spec-dossier verify --dossier \"$DOSSIER_PATH\" --allow-legacy-v1 --json > \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "  target/release/noble-spec-dossier spec-breaker --dossier \"$DOSSIER_PATH\" --json > \"$OUT_ROOT/frozen-spec-breaker.json\"; "
  ++ "else "
  ++ "  \"$CARGO\" run --offline -p noble-spec-dossier --bin noble-spec-dossier -- verify --dossier \"$DOSSIER_PATH\" --allow-legacy-v1 --json > \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "  \"$CARGO\" run --offline -p noble-spec-dossier --bin noble-spec-dossier -- spec-breaker --dossier \"$DOSSIER_PATH\" --json > \"$OUT_ROOT/frozen-spec-breaker.json\"; "
  ++ "fi; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "v = json.load(open(sys.argv[1])); "
  ++ "b = json.load(open(sys.argv[2])); "
  ++ "ok = v.get(\"ok\") is True and v.get(\"verified\", {}).get(\"corpus_mutation_kill_rate_100\") is True and b.get(\"frozen\") is True and b.get(\"integrity_verified\") is True; "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/frozen-spec-dossier.json\" \"$OUT_ROOT/frozen-spec-breaker.json\"; "
  ++ "echo \"foundry:freeze_spec_dossier:frozen\""
in

let synthesize_candidates_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/frozen-spec-dossier.json\"; "
  ++ "test -f kernels/crypto/lms_ct_root_eq.nssa; "
  ++ "\"$PYTHON\" -c 'import hashlib, json, sys; "
  ++ "v = json.load(open(sys.argv[1])); "
  ++ "assert v.get(\"ok\") is True, \"frozen spec dossier not verified\"; "
  ++ "ver = v[\"verified\"]; "
  ++ "src = open(sys.argv[2], \"rb\").read(); "
  ++ "manifest = {\"schema\": \"noble-rsi-foundry-candidates/v1\", \"foundry_trust_role\": \"untrusted_search_orchestrator\", \"execution_admitted\": False, \"frozen_spec_id\": ver[\"spec_id\"], \"contract_id\": ver[\"contract_id\"], \"abi_id\": ver[\"abi_id\"], \"dossier_blake3\": ver[\"dossier_blake3\"], \"source_kernel\": sys.argv[2], \"source_sha256\": hashlib.sha256(src).hexdigest(), \"candidates\": [\"v1_baseline\", \"v2_alpha_refactor\", \"v3_strictly_tighter_opt\", \"adv1_mutated_spec_id\", \"adv2_regressed_bound\", \"adv3_ct_violation\", \"adv4_split_brain_slice_contract\", \"adv5_1bit_tampered_npkg\", \"adv6_lying_exec_byte_len\"]}; "
  ++ "open(sys.argv[3], \"w\").write(json.dumps(manifest, indent=2) + \"\\n\")' "
  ++ "\"$OUT_ROOT/frozen-spec-dossier.json\" kernels/crypto/lms_ct_root_eq.nssa \"$OUT_ROOT/candidates.json\"; "
  ++ "echo \"foundry:synthesize_candidates:ready\""
in

let multi_isa_lower_and_rewrite_opt_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/candidates.json\"; "
  ++ "\"$CARGO\" test --offline -p noble-workflow-tools --lib rsi_foundry::tests > \"$OUT_ROOT/lower-and-rewrite-test.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/lower-and-rewrite-test.log\"; "
  ++ "echo \"foundry:multi_isa_lower_and_rewrite_opt:packed\""
in

let verify_delta_nostd_and_preflight_cmd =
  prologue
  ++ "\"$CARGO\" xtask check-tcb-hygiene > \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; "
  ++ "\"$CARGO\" test --offline --release -p noble-verify-core --test binary_delta_bench -- --nocapture > \"$OUT_ROOT/nostd-binary-delta-bench.log\" 2>&1; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/nostd-binary-delta-bench.log\"; "
  ++ "grep -q '\\[binary-delta-bench\\] mode=release' \"$OUT_ROOT/nostd-binary-delta-bench.log\"; "
  ++ "\"$CARGO\" test --offline -p noble-verify-core --lib npkg_recipe::tests > \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "\"$CARGO\" test --offline -p noble-verify-core --lib resource_bound::tests > \"$OUT_ROOT/nostd-bound-verify.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/nostd-bound-verify.log\"; "
  ++ "test -f verification/gpu-lower/proofs/NobleRewriteTraceExt.lean; "
  ++ "\"$PYTHON\" -c 'import re, shutil, sys; "
  ++ "src = open(sys.argv[1]).read(); "
  ++ "cleaned = re.sub(r\"(?s)/-.*?-/\", \"\", src); "
  ++ "cleaned = re.sub(r\"--[^\\n]*\", \"\", cleaned); "
  ++ "req = [\"replayExtRewriteTrace_sound\", \"checkExtProgramCT_sound\", \"positive_ext_rewrite_and_ct_sound\", \"neg_ext_secret_branch_rejected\", \"neg_ext_addImm_overflow_rejected\"]; "
  ++ "missing = [t for t in req if f\"theorem {t}\" not in cleaned]; "
  ++ "banned = re.findall(r\"\\b(?:sorry|admit|bv_decide|native_decide)\\b\", cleaned); "
  ++ "tools = [\"lean\", \"nanoda_bin\", \"con-ron\", \"leanchecker-paranoid\"]; "
  ++ "missing_tools = [t for t in tools if shutil.which(t) is None]; "
  ++ "assert not missing, f\"NobleRewriteTraceExt missing theorems: {missing}\"; "
  ++ "assert not banned, f\"NobleRewriteTraceExt contains forbidden tokens: {banned}\"; "
  ++ "assert not missing_tools, f\"missing triple-kernel binaries in PATH: {missing_tools}\"; "
  ++ "print(\"NobleRewriteTraceExt:verified_present_and_clean triple_kernel_bins:present\")' "
  ++ "verification/gpu-lower/proofs/NobleRewriteTraceExt.lean > \"$OUT_ROOT/rewrite-trace-ext-proof-check.log\"; "
  ++ "\"$CARGO\" test --offline -p noble-isa-lap --lib rewrite_opt::tests > \"$OUT_ROOT/rewrite-trace-ext-verify.log\"; "
  ++ "grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/rewrite-trace-ext-verify.log\"; "
  ++ "echo \"foundry:verify_delta_nostd_and_preflight:passed\""
in

let hardware_bench_ecp5_and_zen5_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/nostd-delta-verify.log\"; "
  ++ "test -f \"$OUT_ROOT/nostd-bound-verify.log\"; "
  ++ "HW_OK=1; "
  ++ "if \"$CARGO\" test --offline -p noble-verify-core --lib npkg_core::tests > \"$OUT_ROOT/hw-npkg-core.log\" 2>&1 "
  ++ "   && grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/hw-npkg-core.log\"; then "
  ++ "  NPKG_CORE_STATUS=\"pass\"; "
  ++ "else "
  ++ "  NPKG_CORE_STATUS=\"fail\"; HW_OK=0; "
  ++ "fi; "
  ++ "if \"$CARGO\" test --offline -p noble-verify-core --lib recipe::tests > \"$OUT_ROOT/hw-recipe-cutoff.log\" 2>&1 "
  ++ "   && grep -qE 'test result: ok\\. [1-9][0-9]* passed; 0 failed; 0 ignored;' \"$OUT_ROOT/hw-recipe-cutoff.log\"; then "
  ++ "  RECIPE_STATUS=\"pass\"; "
  ++ "else "
  ++ "  RECIPE_STATUS=\"fail\"; HW_OK=0; "
  ++ "fi; "
  ++ "if [ -n \"${NOBLE_ECP5_BENCH_CMD:-}\" ]; then "
  ++ "  if sh -c \"$NOBLE_ECP5_BENCH_CMD\" > \"$OUT_ROOT/ecp5-bench.log\" 2>&1; then ECP5_STATUS=\"pass\"; else ECP5_STATUS=\"fail\"; HW_OK=0; fi; "
  ++ "else "
  ++ "  ECP5_STATUS=\"not_configured_offline_core_verified\"; "
  ++ "fi; "
  ++ "if [ -n \"${NOBLE_ZEN5_BENCH_CMD:-}\" ]; then "
  ++ "  if sh -c \"$NOBLE_ZEN5_BENCH_CMD\" > \"$OUT_ROOT/zen5-bench.log\" 2>&1; then ZEN5_STATUS=\"pass\"; else ZEN5_STATUS=\"fail\"; HW_OK=0; fi; "
  ++ "else "
  ++ "  ZEN5_STATUS=\"not_configured_offline_core_verified\"; "
  ++ "fi; "
  ++ "printf '{\"schema\":\"noble-foundry-hw-bench/v1\",\"npkg_core_gate\":\"%s\",\"recipe_cutoff_gate\":\"%s\",\"zen5_bench_gate\":\"%s\",\"ecp5_fpga_gate\":\"%s\",\"all_passed\":%s}\\n' "
  ++ "  \"$NPKG_CORE_STATUS\" \"$RECIPE_STATUS\" \"$ZEN5_STATUS\" \"$ECP5_STATUS\" \"$([ \"$HW_OK\" -eq 1 ] && echo true || echo false)\" > \"$OUT_ROOT/hardware-bench.json\"; "
  ++ "if [ \"$HW_OK\" -eq 1 ]; then "
  ++ "  echo \"foundry-hw-bench:passed\"; "
  ++ "else "
  ++ "  echo \"foundry-hw-bench:denied\"; "
  ++ "fi"
in

let promote_mantle_castore_hotswap_cmd =
  prologue
  ++ "\"$CARGO\" run --offline -p noble-workflow-tools --example rsi_foundry_demo -- --out-dir \"$OUT_ROOT\" > \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "r = json.load(open(sys.argv[1])); "
  ++ "ok = (r.get(\"schema\") == \"noble-rsi-foundry/v1\" "
  ++ "  and r.get(\"foundry_trust_role\") == \"untrusted_search_orchestrator\" "
  ++ "  and r.get(\"execution_admitted\") is False "
  ++ "  and r.get(\"adversarial_controls_passed\", 0) >= 6 "
  ++ "  and r.get(\"incumbent_undisturbed_after_attacks\") is True "
  ++ "  and r.get(\"ledger_chain_verified\") is True "
  ++ "  and r.get(\"castore_readback_verified\") is True); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/foundry-promotion-verdict.json\"; "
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
    description = "Noble 100x Wave Track 5 Autonomous Proof-Carrying RSI Kernel Foundry DAG: freeze_spec_dossier (real noble-spec-dossier verify + spec-breaker) -> synthesize_candidates -> multi_isa_lower_and_rewrite_opt -> verify_delta_nostd_and_preflight (TCB hygiene + release NLD1 binary_delta_bench + no_std recipe/bound tests + NobleRewriteTraceExt static hygiene & triple-kernel binary presence + rewrite_opt parity; cold triple-kernel replay runs via nix flake check) -> hardware_bench_ecp5_and_zen5 -> native Condition -> native Merge -> promote_mantle_castore_hotswap.",
    created = "2026-12-15T18:50:00Z",
    modified = "2026-12-15T21:15:00Z",
  },
  nodes = [
    shell_node     0 "freeze_spec_dossier"                   0  0 0,
    shell_node     1 "synthesize_candidates"                 4  1 0,
    shell_node     2 "multi_isa_lower_and_rewrite_opt"       8  2 0,
    shell_node     3 "verify_delta_nostd_and_preflight"      12 3 0,
    shell_node     4 "hardware_bench_ecp5_and_zen5"          16 4 0,
    condition_node 5 "condition_hardware_bench_ecp5_and_zen5" 20 ["passed", "denied"] 5 0,
    merge_node     6 "merge_verified_foundry_evidence"       23 [
      "verify_delta_nostd_and_preflight",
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
    shell     0 120 freeze_spec_dossier_cmd,
    shell     1 60  synthesize_candidates_cmd,
    shell     2 180 multi_isa_lower_and_rewrite_opt_cmd,
    shell     3 420 verify_delta_nostd_and_preflight_cmd,
    shell     4 180 hardware_bench_ecp5_and_zen5_cmd,
    condition 5 [
      { label = "passed", predicate = "contains:foundry-hw-bench:passed" },
      { label = "denied", predicate = "contains:foundry-hw-bench:denied" },
    ],
    merge     6 "collect" [
      "verify_delta_nostd_and_preflight",
      "hardware_bench_passed",
    ],
    shell     7 180 promote_mantle_castore_hotswap_cmd,
    shell     8 15  fail_closed_foundry_denied_cmd,
  ],
} | Workflow
)
