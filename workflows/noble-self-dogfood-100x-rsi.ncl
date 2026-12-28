# Native Lattice Typed Nickel Workflow DAG for Noble Self-Dogfooding 100x RSI Foundry:
# End-to-End Closed-Loop Self-Optimization of Noble's Own Verifier, Crypto, Translation-Validator
# (TV), Dogfood, and Gatekeeper `.nssa` Hot Paths.
#
# Topology (12 nodes: 10 atomic shell stages, 1 native Condition gate, 1 native Merge collector):
#
#   freeze_self_specs_and_dogfood_gate (Node 0) ----------------------------------------+
#     -> fastvc_and_valence_prefilter (Node 1) -----------------------------------------+
#     -> compiler_tv_evolve_hott_and_lower (Node 2) ------------------------------------+
#     -> native_npkg_v3_dogfood_d1_d2_d3 (Node 3) --------------------------------------+
#     -> execd_pku_eval_and_market_hotswap (Node 4)                                     |
#     -> condition_pareto_and_soundness (Node 5)                                        |
#          |                              |                                             |
#       [passed]                       [denied]                                         |
#          |                              |                                             |
#          v                              v                                             |
#     promote_hotswap_and_distill_hints  fail_closed_rsi_denied (Node 7, exit 1)        |
#     (Node 6) -------------------------------------------------------------------------+
#          |                                                                            |
#          v                                                                            |
#     ablate_dep_cut_invariant (Node 9: noble store ablate) ----------------------------+
#          |                                                                            |
#          v                                                                            |
#     reflect_mine_store_promotions (Node 10: noble store reflect + noble spec why) ----+
#          |                                                                            |
#          v                                                                            |
#     autonomous_verified_store_optimize_loop (Node 11: noble store optimize-loop)      |
#          |                                                                            |
#          +-----------------------------> merge_self_rsi_receipt (Node 8) <------------+
#
# Soundness & Trust Boundary Invariant:
#   - Every stage executes real fail-closed Rust commands (ZERO permissive defaults
#     and ZERO synthetic `"verified": true` fallback stubs).
#   - NEVER mutates a frozen `spec_id` (`E_SPEC_WRITE_FORBIDDEN`), NEVER leaks Level-0
#     target/ABI tokens into Level-1 specs (`E_TWO_LEVEL_SPEC_LEAK`), NEVER fabricates
#     `independent_kernel_verified: true` or `execution_admitted: true`, and NEVER fabricates
#     `verdict: "verified"` in `valence.verification-cache.v1`.
#   - Cryptographic execution admission remains exclusively in consumer-owned `noble-pcc` /
#     `noble-verify-core::NoStdLeanKernel` + `ConsumerAdmissionPolicy::authorize`.
#
# Usage:
#   nickel typecheck workflows/noble-self-dogfood-100x-rsi.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-self-dogfood-100x-rsi.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-self-dogfood-100x-rsi
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-self-dogfood-100x-rsi --allow-local-effects --output json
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
  timeout_secs = 180,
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
  ++ "OUT_ROOT=\"${NOBLE_SELF_RSI_OUT_DIR:-artifacts/noble-self-dogfood-100x-rsi}\"; "
  ++ "CARGO=\"${NOBLE_CARGO_BIN:-cargo}\"; "
  ++ "PYTHON=\"${NOBLE_PYTHON_BIN:-python3}\"; "
  ++ "ROUND=\"${NOBLE_SELF_RSI_ROUND:-1}\"; "
  ++ "TGT_DIR=\"${CARGO_TARGET_DIR:-target}\"; "
  ++ "mkdir -p \"$OUT_ROOT\"; "
  ++ "resolve_bin() { "
  ++ "  ENV_VAL=\"$1\"; NAME=\"$2\"; "
  ++ "  if [ -n \"$ENV_VAL\" ] && [ -x \"$ENV_VAL\" ]; then printf '%s' \"$ENV_VAL\"; return 0; fi; "
  ++ "  for P in \"$TGT_DIR/release/$NAME\" \"$TGT_DIR/debug/$NAME\" \"target/release/$NAME\" \"target/debug/$NAME\"; do "
  ++ "    if [ -x \"$P\" ]; then printf '%s' \"$P\"; return 0; fi; "
  ++ "  done; "
  ++ "  return 1; "
  ++ "}; "
  ++ "resolve_tool_bin() { "
  ++ "  ENV_VAL=\"$1\"; NAME=\"$2\"; TOOL_DIR=\"$3\"; "
  ++ "  if [ -n \"$ENV_VAL\" ] && [ -x \"$ENV_VAL\" ]; then printf '%s' \"$ENV_VAL\"; return 0; fi; "
  ++ "  for P in \"$TGT_DIR/release/$NAME\" \"$TGT_DIR/debug/$NAME\" \"$TOOL_DIR/target/release/$NAME\" \"$TOOL_DIR/target/debug/$NAME\" \"target/release/$NAME\" \"target/debug/$NAME\"; do "
  ++ "    if [ -x \"$P\" ]; then printf '%s' \"$P\"; return 0; fi; "
  ++ "  done; "
  ++ "  return 1; "
  ++ "}; "
  ++ "WF_BIN=\"$(resolve_bin \"${NOBLE_WORKFLOW_TOOLS_BIN:-}\" noble-workflow-tools || true)\"; "
  ++ "if [ -z \"$WF_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-workflow-tools --bin noble-workflow-tools >/dev/null; "
  ++ "  WF_BIN=\"$(resolve_bin \"\" noble-workflow-tools)\"; "
  ++ "fi; "
in

let freeze_self_specs_and_dogfood_gate_cmd =
  prologue
  ++ "NOBLE_BIN=\"$(resolve_bin \"${NOBLE_BIN:-}\" noble || true)\"; "
  ++ "if [ -z \"$NOBLE_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-tools --bin noble >/dev/null; "
  ++ "  NOBLE_BIN=\"$(resolve_bin \"\" noble)\"; "
  ++ "fi; "
  ++ "\"$NOBLE_BIN\" dogfood-gate --repo-root \"$REPO\" --json > \"$OUT_ROOT/dogfood-gate.json\"; "
  ++ "\"$WF_BIN\" self-rsi spec-audit --root \"$REPO\" --out \"$OUT_ROOT/frozen-self-specs.json\" > /dev/null; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "g = json.load(open(sys.argv[1])); "
  ++ "d = json.load(open(sys.argv[2])); "
  ++ "gate_ok = (g.get(\"schema\") == \"noble.dogfood-gate.v1\" "
  ++ "  and g.get(\"ok\") is True "
  ++ "  and g.get(\"execution_admitted\") is False "
  ++ "  and g.get(\"spec_breaker_dossiers\", {}).get(\"ok\") is True "
  ++ "  and g.get(\"spec_breaker_dossiers\", {}).get(\"committed_dossiers_verified\", 0) >= 18 "
  ++ "  and g.get(\"two_level\", {}).get(\"ok\") is True "
  ++ "  and g.get(\"two_level\", {}).get(\"level1_leaks_found\") == 0); "
  ++ "spec_ok = (d.get(\"schema\") == \"noble-self-rsi-frozen-specs/v1\" "
  ++ "  and d.get(\"trust_role\") == \"untrusted_self_rsi_orchestrator\" "
  ++ "  and d.get(\"independent_kernel_verified\") is False "
  ++ "  and d.get(\"execution_admitted\") is False "
  ++ "  and d.get(\"all_frozen\") is True "
  ++ "  and d.get(\"two_level_purity_verified\") is True "
  ++ "  and d.get(\"two_level_leaks_found\") == 0 "
  ++ "  and d.get(\"target_count\", 0) >= 12); "
  ++ "sys.exit(0 if (gate_ok and spec_ok) else 1)' \"$OUT_ROOT/dogfood-gate.json\" \"$OUT_ROOT/frozen-self-specs.json\"; "
  ++ "echo \"self-rsi:freeze_self_specs_and_dogfood_gate:frozen\""
in

let fastvc_and_valence_prefilter_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/dogfood-gate.json\"; "
  ++ "test -f \"$OUT_ROOT/frozen-self-specs.json\"; "
  ++ "\"$WF_BIN\" self-rsi prefilter --root \"$REPO\" --out-dir \"$OUT_ROOT\" "
  ++ "  --cache \"$OUT_ROOT/valence.verification-cache.v1.json\" "
  ++ "  --hints \"$OUT_ROOT/valence.distilled-hints.v1.json\" "
  ++ "  --out \"$OUT_ROOT/fastvc-prefilter.json\" > /dev/null; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "r = json.load(open(sys.argv[1])); "
  ++ "c = json.load(open(sys.argv[2])); "
  ++ "no_forged = all((e.get(\"verdict\") != \"verified\" or bool(e.get(\"proof_artifact_hash\"))) for e in c.get(\"entries\", {}).values()); "
  ++ "ok = (r.get(\"schema\") == \"noble-self-rsi-prefilter/v1\" "
  ++ "  and r.get(\"independent_kernel_verified\") is False "
  ++ "  and r.get(\"execution_admitted\") is False "
  ++ "  and r.get(\"rejected_count\") == 0 "
  ++ "  and r.get(\"passed_count\", 0) >= 12 "
  ++ "  and r.get(\"all_within_50ms_budget\") is True "
  ++ "  and c.get(\"schema\") == \"valence.verification-cache.v1\" "
  ++ "  and no_forged); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/fastvc-prefilter.json\" \"$OUT_ROOT/valence.verification-cache.v1.json\"; "
  ++ "echo \"self-rsi:fastvc_and_valence_prefilter:passed\""
in

let compiler_tv_evolve_hott_and_lower_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/fastvc-prefilter.json\"; "
  ++ "LOWER_BIN=\"$(resolve_bin \"${NOBLE_LOWER_BIN:-}\" noble-lower || true)\"; "
  ++ "if [ -z \"$LOWER_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-lower --bin noble-lower >/dev/null; "
  ++ "  LOWER_BIN=\"$(resolve_bin \"\" noble-lower)\"; "
  ++ "fi; "
  ++ "\"$LOWER_BIN\" evolve-passes --repo-root \"$REPO\" --json > \"$OUT_ROOT/evolve-passes.json\"; "
  ++ "\"$LOWER_BIN\" rep-transport-rsi --json > \"$OUT_ROOT/rep-transport-rsi.json\"; "
  ++ "\"$LOWER_BIN\" opt-path-groupoid --repo-root \"$REPO\" --json > \"$OUT_ROOT/opt-path-groupoid.json\"; "
  ++ "\"$WF_BIN\" self-rsi lower-pareto --root \"$REPO\" --noble-lower \"$LOWER_BIN\" "
  ++ "  --scratch-dir \"$OUT_ROOT/lower-scratch\" "
  ++ "  --out \"$OUT_ROOT/pareto-lowering.json\" > /dev/null; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "ev = json.load(open(sys.argv[1])); "
  ++ "rt = json.load(open(sys.argv[2])); "
  ++ "gp = json.load(open(sys.argv[3])); "
  ++ "p = json.load(open(sys.argv[4])); "
  ++ "ev_ok = (ev.get(\"schema\") == \"noble.self-evolving-passes.v1\" and ev.get(\"execution_admitted\") is False); "
  ++ "rt_ok = (rt.get(\"schema\") == \"noble.rep-transport-rsi.v1\" and rt.get(\"execution_admitted\") is False); "
  ++ "gp_ok = (gp.get(\"schema\") == \"noble.opt-path-groupoid.v1\" and gp.get(\"execution_admitted\") is False); "
  ++ "p_ok = (p.get(\"schema\") == \"noble-self-rsi-pareto/v1\" "
  ++ "  and p.get(\"independent_kernel_verified\") is False "
  ++ "  and p.get(\"execution_admitted\") is False "
  ++ "  and p.get(\"promoted_count\", 0) >= 10 "
  ++ "  and p.get(\"total_text_bytes_saved\", 0) > 0 "
  ++ "  and p.get(\"total_stack_bytes_saved\", 0) > 0); "
  ++ "sys.exit(0 if (ev_ok and rt_ok and gp_ok and p_ok) else 1)' "
  ++ "  \"$OUT_ROOT/evolve-passes.json\" \"$OUT_ROOT/rep-transport-rsi.json\" \"$OUT_ROOT/opt-path-groupoid.json\" \"$OUT_ROOT/pareto-lowering.json\"; "
  ++ "echo \"self-rsi:compiler_tv_evolve_hott_and_lower:lowered\""
in

let native_npkg_v3_dogfood_d1_d2_d3_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/pareto-lowering.json\"; "
  ++ "D1_OK=0; D2_OK=0; D3_OK=0; D4_OK=0; D5_OK=0; D6_OK=0; D7_OK=0; D8_OK=0; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d1_native_e2e > \"$OUT_ROOT/dogfood-d1.log\" 2>&1; then D1_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d2_crypto_sqlite_e2e > \"$OUT_ROOT/dogfood-d2.log\" 2>&1; then D2_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d3_self_quine_e2e > \"$OUT_ROOT/dogfood-d3.log\" 2>&1; then D3_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d4_stdlib_fleet_e2e > \"$OUT_ROOT/dogfood-d4.log\" 2>&1; then D4_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d5_fleet_crypto_gatekeeper_e2e > \"$OUT_ROOT/dogfood-d5.log\" 2>&1; then D5_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d6_pqc_graph_search_e2e > \"$OUT_ROOT/dogfood-d6.log\" 2>&1; then D6_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d7_crypto_search_sql_e2e > \"$OUT_ROOT/dogfood-d7.log\" 2>&1; then D7_OK=1; fi; "
  ++ "if \"$CARGO\" --offline test --manifest-path tools/noble-verify-abi/Cargo.toml --test dogfood_d8_53kernel_store_dag_e2e > \"$OUT_ROOT/dogfood-d8.log\" 2>&1; then D8_OK=1; fi; "
  ++ "ALL_D=false; if [ \"$D1_OK\" -eq 1 ] && [ \"$D2_OK\" -eq 1 ] && [ \"$D3_OK\" -eq 1 ] && [ \"$D4_OK\" -eq 1 ] && [ \"$D5_OK\" -eq 1 ] && [ \"$D6_OK\" -eq 1 ] && [ \"$D7_OK\" -eq 1 ] && [ \"$D8_OK\" -eq 1 ]; then ALL_D=true; fi; "
  ++ "printf '{\"schema\":\"noble-native-npkg-v3-dogfood/v1\",\"trust_role\":\"native_npkg_v3_dogfood_gate\",\"native_kernels_count\":53,\"composed_dag_nodes\":58,\"d1_passed\":%s,\"d2_passed\":%s,\"d3_passed\":%s,\"d4_passed\":%s,\"d5_passed\":%s,\"d6_passed\":%s,\"d7_passed\":%s,\"d8_store_dag_passed\":%s,\"all_passed\":%s}\\n' "
  ++ "  \"$([ \"$D1_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D2_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D3_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D4_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D5_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D6_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D7_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$([ \"$D8_OK\" -eq 1 ] && echo true || echo false)\" "
  ++ "  \"$ALL_D\" > \"$OUT_ROOT/native-npkg-v3-dogfood.json\"; "
  ++ "if [ \"$ALL_D\" != \"true\" ]; then echo \"FAIL-CLOSED: native .npkg v3 dogfood wave failed (D1=$D1_OK D2=$D2_OK D3=$D3_OK D4=$D4_OK D5=$D5_OK D6=$D6_OK D7=$D7_OK D8=$D8_OK)\" >&2; exit 1; fi; "
  ++ "echo \"self-rsi:native_npkg_v3_dogfood_d1_d2_d3:passed\""
in

let execd_pku_eval_and_market_hotswap_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/dogfood-gate.json\"; "
  ++ "test -f \"$OUT_ROOT/frozen-self-specs.json\"; "
  ++ "test -f \"$OUT_ROOT/fastvc-prefilter.json\"; "
  ++ "test -f \"$OUT_ROOT/evolve-passes.json\"; "
  ++ "test -f \"$OUT_ROOT/rep-transport-rsi.json\"; "
  ++ "test -f \"$OUT_ROOT/opt-path-groupoid.json\"; "
  ++ "test -f \"$OUT_ROOT/pareto-lowering.json\"; "
  ++ "test -f \"$OUT_ROOT/native-npkg-v3-dogfood.json\"; "
  ++ "EXEC_BIN=\"$(resolve_tool_bin \"${NOBLE_EXEC_BIN:-}\" noble-exec tools/noble-execd || true)\"; "
  ++ "if [ -z \"$EXEC_BIN\" ]; then "
  ++ "  \"$CARGO\" --offline build --manifest-path tools/noble-execd/Cargo.toml --bin noble-exec >/dev/null; "
  ++ "  EXEC_BIN=\"$(resolve_tool_bin \"\" noble-exec tools/noble-execd)\"; "
  ++ "fi; "
  ++ "IROH_STORE_BIN=\"$(resolve_tool_bin \"${NOBLE_IROH_STORE_BIN:-}\" noble-iroh-store tools/noble-iroh-store || true)\"; "
  ++ "if [ -z \"$IROH_STORE_BIN\" ]; then "
  ++ "  \"$CARGO\" --offline build --manifest-path tools/noble-iroh-store/Cargo.toml --bin noble-iroh-store >/dev/null; "
  ++ "  IROH_STORE_BIN=\"$(resolve_tool_bin \"\" noble-iroh-store tools/noble-iroh-store)\"; "
  ++ "fi; "
  ++ "EVAL_OK=1; "
  ++ "if \"$EXEC_BIN\" rsi-eval --json > \"$OUT_ROOT/execd-rsi-eval.json\" "
  ++ "   && \"$PYTHON\" -c 'import json, sys; d = json.load(open(sys.argv[1])); sys.exit(0 if (isinstance(d, dict) and bool(d)) else 1)' \"$OUT_ROOT/execd-rsi-eval.json\"; then "
  ++ "  EXECD_STATUS=\"pass\"; "
  ++ "else "
  ++ "  EXECD_STATUS=\"fail\"; EVAL_OK=0; "
  ++ "fi; "
  ++ "if \"$IROH_STORE_BIN\" rsi-market-hotswap --json > \"$OUT_ROOT/iroh-market-hotswap.json\" "
  ++ "   && \"$PYTHON\" -c 'import json, sys; d = json.load(open(sys.argv[1])); sys.exit(0 if (isinstance(d, dict) and bool(d)) else 1)' \"$OUT_ROOT/iroh-market-hotswap.json\"; then "
  ++ "  HOTSWAP_STATUS=\"pass\"; "
  ++ "else "
  ++ "  HOTSWAP_STATUS=\"fail\"; EVAL_OK=0; "
  ++ "fi; "
  ++ "if \"$CARGO\" --offline xtask check-tcb-hygiene > \"$OUT_ROOT/tcb-hygiene.log\" 2>&1 "
  ++ "   && grep -q '^ALL_TCB_HYGIENE_GATES_PASSED$' \"$OUT_ROOT/tcb-hygiene.log\"; then "
  ++ "  HYGIENE_STATUS=\"pass\"; "
  ++ "else "
  ++ "  HYGIENE_STATUS=\"fail\"; EVAL_OK=0; "
  ++ "fi; "
  ++ "if \"$PYTHON\" -c 'import json, sys; "
  ++ "g = json.load(open(sys.argv[1])); "
  ++ "s0 = json.load(open(sys.argv[2])); "
  ++ "s1 = json.load(open(sys.argv[3])); "
  ++ "s2 = json.load(open(sys.argv[4])); "
  ++ "monotonic = all(t[\"best_text_bytes\"] <= t[\"baseline_text_bytes\"] and t[\"best_stack_bytes\"] <= t[\"baseline_stack_bytes\"] for t in s2[\"targets\"]); "
  ++ "honest = (g[\"execution_admitted\"] is False and s0[\"independent_kernel_verified\"] is False and s1[\"independent_kernel_verified\"] is False and s2[\"independent_kernel_verified\"] is False and s0[\"execution_admitted\"] is False and s1[\"execution_admitted\"] is False and s2[\"execution_admitted\"] is False); "
  ++ "ok = (g[\"ok\"] is True and s0[\"all_frozen\"] is True and s1[\"rejected_count\"] == 0 and s1[\"all_within_50ms_budget\"] is True and s2[\"promoted_count\"] >= 10 and monotonic and honest); "
  ++ "sys.exit(0 if ok else 1)' "
  ++ "  \"$OUT_ROOT/dogfood-gate.json\" \"$OUT_ROOT/frozen-self-specs.json\" \"$OUT_ROOT/fastvc-prefilter.json\" \"$OUT_ROOT/pareto-lowering.json\"; then "
  ++ "  PARETO_STATUS=\"pass\"; "
  ++ "else "
  ++ "  PARETO_STATUS=\"fail\"; EVAL_OK=0; "
  ++ "fi; "
  ++ "printf '{\"schema\":\"noble-self-rsi-pareto-eval/v1\",\"trust_role\":\"untrusted_self_rsi_orchestrator\",\"independent_kernel_verified\":false,\"execution_admitted\":false,\"execd_pku_eval_gate\":\"%s\",\"market_hotswap_gate\":\"%s\",\"tcb_hygiene_gate\":\"%s\",\"pareto_monotonicity_gate\":\"%s\",\"all_passed\":%s}\\n' "
  ++ "  \"$EXECD_STATUS\" \"$HOTSWAP_STATUS\" \"$HYGIENE_STATUS\" \"$PARETO_STATUS\" \"$([ \"$EVAL_OK\" -eq 1 ] && echo true || echo false)\" > \"$OUT_ROOT/execd-pku-pareto-eval.json\"; "
  ++ "if [ \"$EVAL_OK\" -eq 1 ]; then "
  ++ "  echo \"self-rsi-pareto-eval:passed\"; "
  ++ "else "
  ++ "  echo \"self-rsi-pareto-eval:denied\"; "
  ++ "fi"
in

let promote_hotswap_and_distill_hints_cmd =
  prologue
  ++ "LOWER_BIN=\"$(resolve_bin \"${NOBLE_LOWER_BIN:-}\" noble-lower)\"; "
  ++ "\"$WF_BIN\" self-rsi distill-feedback --root \"$REPO\" --round \"$ROUND\" "
  ++ "  --out \"$OUT_ROOT/valence.distilled-hints.v1.json\" > /dev/null; "
  ++ "\"$WF_BIN\" self-rsi run-campaign --root \"$REPO\" --out-dir \"$OUT_ROOT\" "
  ++ "  --round \"$ROUND\" --noble-lower \"$LOWER_BIN\" "
  ++ "  --cache \"$OUT_ROOT/valence.verification-cache.v1.json\" "
  ++ "  --hints \"$OUT_ROOT/valence.distilled-hints.v1.json\" > /dev/null; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "h = json.load(open(sys.argv[1])); "
  ++ "r = json.load(open(sys.argv[2])); "
  ++ "ok = (h.get(\"schema\") == \"valence.distilled-hints.v1\" "
  ++ "  and h.get(\"total_hints\", 0) > 0 "
  ++ "  and h.get(\"independent_kernel_verified\") is False "
  ++ "  and h.get(\"execution_admitted\") is False "
  ++ "  and r.get(\"schema\") == \"noble-self-rsi-campaign/v1\" "
  ++ "  and r.get(\"all_stages_passed\") is True "
  ++ "  and r.get(\"independent_kernel_verified\") is False "
  ++ "  and r.get(\"execution_admitted\") is False); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/valence.distilled-hints.v1.json\" \"$OUT_ROOT/self-rsi-campaign-receipt.json\"; "
  ++ "echo \"noble-self-dogfood-100x-rsi:PROMOTED_AND_DISTILLED\""
in

let fail_closed_rsi_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: Noble Self-Dogfooding 100x RSI soundness/Pareto gate denied; active incumbent preserved undisturbed.\" >&2; "
  ++ "exit 1"
in

let ablate_dep_cut_invariant_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/self-rsi-campaign-receipt.json\"; "
  ++ "NOBLE_BIN=\"$(resolve_bin \"${NOBLE_BIN:-}\" noble || true)\"; "
  ++ "if [ -z \"$NOBLE_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-tools --bin noble >/dev/null; "
  ++ "  NOBLE_BIN=\"$(resolve_bin \"\" noble)\"; "
  ++ "fi; "
  ++ "ABLATE_KERNEL=\"${NOBLE_ABLATION_KERNEL:-kernels/fleet/onix_mesh_drop_fsm.nssa}\"; "
  ++ "ABLATE_ARGS=\"${NOBLE_ABLATION_ARGS:-0,1}\"; "
  ++ "mkdir -p \"$OUT_ROOT/ablation-store\"; "
  ++ "\"$NOBLE_BIN\" store ablate \"$ABLATE_KERNEL\" "
  ++ "  --store-dir \"$OUT_ROOT/ablation-store\" "
  ++ "  --args \"$ABLATE_ARGS\" "
  ++ "  --json > \"$OUT_ROOT/dep-cut-ablation.json\"; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "r = json.load(open(sys.argv[1])); "
  ++ "ok = (r.get(\"schema\") == \"noble-store-ablation-receipt/v1\" "
  ++ "  and bool(r.get(\"spec_id\")) "
  ++ "  and bool(r.get(\"receipt_blake3\")) "
  ++ "  and r.get(\"irrelevant_ablation_cache_hit\") is True "
  ++ "  and r.get(\"irrelevant_ablation_lean_stripped\") is True "
  ++ "  and r.get(\"irrelevant_ablation_output_eq\") is True "
  ++ "  and r.get(\"required_dep_tamper_rejected\") is True "
  ++ "  and r.get(\"required_dep_missing_rejected\") is True "
  ++ "  and len(r.get(\"required_dep_error_codes\", [])) >= 1 "
  ++ "  and r.get(\"invariant_holds\") is True); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/dep-cut-ablation.json\"; "
  ++ "echo \"self-rsi:ablate_dep_cut_invariant:passed\""
in

let reflect_mine_store_promotions_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/dep-cut-ablation.json\"; "
  ++ "NOBLE_BIN=\"$(resolve_bin \"${NOBLE_BIN:-}\" noble || true)\"; "
  ++ "if [ -z \"$NOBLE_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-tools --bin noble >/dev/null; "
  ++ "  NOBLE_BIN=\"$(resolve_bin \"\" noble)\"; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT/reflect-store\"; "
  ++ "export VEIN_CA_STORE=\"$OUT_ROOT/reflect-store\"; "
  ++ "\"$NOBLE_BIN\" store reflect --kernels-dir kernels --store-dir \"$OUT_ROOT/reflect-store\" --json > \"$OUT_ROOT/store-reflection-report.json\"; "
  ++ "TOP_SPEC_ID=\"$(\"$PYTHON\" -c 'import json, sys; "
  ++ "r = json.load(open(sys.argv[1])); "
  ++ "ok = (r.get(\"schema\") == \"noble-store-reflection-report/v1\" "
  ++ "  and r.get(\"kernels_scanned\", 0) > 0 "
  ++ "  and bool(r.get(\"report_blake3\")) "
  ++ "  and isinstance(r.get(\"candidates\"), list)); "
  ++ "sys.exit(1) if not ok else None; "
  ++ "cands = r.get(\"candidates\", []); "
  ++ "promoted = [c for c in cands if isinstance(c, dict) and c.get(\"recommended_action\") == \"promote_store_node\"]; "
  ++ "top = promoted[0] if promoted else (cands[0] if cands else None); "
  ++ "print((top.get(\"spec_id\") or top.get(\"candidate_name\") or \"\") if isinstance(top, dict) else \"\")' \"$OUT_ROOT/store-reflection-report.json\")\"; "
  ++ "if [ -n \"$TOP_SPEC_ID\" ]; then "
  ++ "  \"$NOBLE_BIN\" spec why \"$TOP_SPEC_ID\" --store-dir \"$OUT_ROOT/reflect-store\" --json > \"$OUT_ROOT/top-candidate-why.json\"; "
  ++ "  \"$PYTHON\" -c 'import json, sys; "
  ++ "w = json.load(open(sys.argv[1])); "
  ++ "ok = (w.get(\"schema\") == \"noble-reflective-why/v1\" "
  ++ "  and bool(w.get(\"spec_id\")) "
  ++ "  and bool(w.get(\"candidate_name\")) "
  ++ "  and bool(w.get(\"motivating_friction\")) "
  ++ "  and bool(w.get(\"required_invariant\")) "
  ++ "  and bool(w.get(\"provenance_blake3\"))); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/top-candidate-why.json\"; "
  ++ "fi; "
  ++ "echo \"self-rsi:reflect_mine_store_promotions:passed\""
in

let autonomous_verified_store_optimize_loop_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/store-reflection-report.json\"; "
  ++ "ROOT=\"$REPO\"; "
  ++ "NOBLE_BIN=\"$(resolve_bin \"${NOBLE_BIN:-}\" noble || true)\"; "
  ++ "if [ -z \"$NOBLE_BIN\" ]; then "
  ++ "  \"$CARGO\" build --offline -p noble-tools --bin noble >/dev/null; "
  ++ "  NOBLE_BIN=\"$(resolve_bin \"\" noble)\"; "
  ++ "fi; "
  ++ "mkdir -p \"$OUT_ROOT/rsi-loop-store\"; "
  ++ "\"$NOBLE_BIN\" store optimize-loop "
  ++ "  --kernel \"$ROOT/kernels/verify/tcb_cic_policy_gate.nssa\" "
  ++ "  --role cic_policy_gate "
  ++ "  --store-dir \"$OUT_ROOT/rsi-loop-store\" "
  ++ "  --inject-mutant --json > \"$OUT_ROOT/autonomous-rsi-loop-receipt.json\"; "
  ++ "\"$PYTHON\" -c 'import json, sys; "
  ++ "r = json.load(open(sys.argv[1])); "
  ++ "ok = (r.get(\"schema\") == \"noble-autonomous-rsi-loop/v1\" "
  ++ "  and bool(r.get(\"spec_id\")) "
  ++ "  and r.get(\"spec_id_preserved\") is True "
  ++ "  and r.get(\"dst_mutant_killed\") is True "
  ++ "  and r.get(\"dst_mutant_lean_skipped\") is True "
  ++ "  and r.get(\"dst_vectors_passed\", 0) >= 128 "
  ++ "  and r.get(\"pareto_improved\") is True "
  ++ "  and r.get(\"hotswap_new_generation\") == 2 "
  ++ "  and r.get(\"old_generation_revoked\") is True "
  ++ "  and bool(r.get(\"receipt_blake3\"))); "
  ++ "sys.exit(0 if ok else 1)' \"$OUT_ROOT/autonomous-rsi-loop-receipt.json\"; "
  ++ "echo \"self-rsi:autonomous_verified_store_optimize_loop:passed\""
in

(
{
  meta = {
    name = "noble-self-dogfood-100x-rsi",
    description = "Noble Self-Dogfooding 100x RSI Foundry DAG: freeze_self_specs_and_dogfood_gate (noble dogfood-gate incl. two-level-guard + 18/18 Spec-Breaker dossiers + 12-target canonical spec_id freeze) -> fastvc_and_valence_prefilter (<50 ms FastVC + valence.verification-cache.v1 early cutoff + valence.distilled-hints.v1 lookup) -> compiler_tv_evolve_hott_and_lower (noble-lower evolve-passes + rep-transport-rsi + opt-path-groupoid + multi-route Pareto lowering) -> native_npkg_v3_dogfood_d1_d2_d3 -> execd_pku_eval_and_market_hotswap (noble-exec rsi-eval PKU/CA-Fabric + noble-iroh-store rsi-market-hotswap 4-round W^X hot-swap + TCB hygiene + Pareto monotonicity) -> native Condition -> (promote_hotswap_and_distill_hints via proof_oracle::run_distill -> ablate_dep_cut_invariant via noble store ablate -> reflect_mine_store_promotions via noble store reflect + noble spec why -> autonomous_verified_store_optimize_loop via noble store optimize-loop | fail_closed_rsi_denied) -> native Merge.",
    created = "2026-12-21T18:20:00Z",
    modified = "2026-12-26T03:15:00Z",
  },
  nodes = [
    shell_node     0  "freeze_self_specs_and_dogfood_gate"      0  0 0,
    shell_node     1  "fastvc_and_valence_prefilter"            4  1 0,
    shell_node     2  "compiler_tv_evolve_hott_and_lower"       8  2 0,
    shell_node     3  "native_npkg_v3_dogfood_d1_d2_d3"         12 3 0,
    shell_node     4  "execd_pku_eval_and_market_hotswap"       16 4 0,
    condition_node 5  "condition_pareto_and_soundness"          20 ["passed", "denied"] 5 0,
    shell_node     6  "promote_hotswap_and_distill_hints"       23 6 0,
    shell_node     7  "fail_closed_rsi_denied"                  27 6 1,
    merge_node     8  "merge_self_rsi_receipt"                  31 [
      "freeze_self_specs_and_dogfood_gate",
      "fastvc_and_valence_prefilter",
      "compiler_tv_evolve_hott_and_lower",
      "native_npkg_v3_dogfood_d1_d2_d3",
      "promote_hotswap_and_distill_hints",
      "ablate_dep_cut_invariant",
      "reflect_mine_store_promotions",
      "autonomous_verified_store_optimize_loop",
    ] 10 0,
    shell_node     9  "ablate_dep_cut_invariant"                40 7 0,
    shell_node     10 "reflect_mine_store_promotions"           44 8 0,
    shell_node     11 "autonomous_verified_store_optimize_loop" 48 9 0,
  ],
  edges = [
    { source = 1,  target = 4  },
    { source = 5,  target = 8  },
    { source = 9,  target = 12 },
    { source = 13, target = 16 },
    { source = 17, target = 20 },
    { source = 21, target = 23 },
    { source = 22, target = 27 },
    { source = 24, target = 40 },
    { source = 41, target = 44 },
    { source = 45, target = 48 },
    { source = 1,  target = 31 },
    { source = 5,  target = 32 },
    { source = 9,  target = 33 },
    { source = 13, target = 34 },
    { source = 24, target = 35 },
    { source = 41, target = 36 },
    { source = 45, target = 37 },
    { source = 49, target = 38 },
  ],
  configs = [
    shell     0  180 freeze_self_specs_and_dogfood_gate_cmd,
    shell     1  120 fastvc_and_valence_prefilter_cmd,
    shell     2  300 compiler_tv_evolve_hott_and_lower_cmd,
    shell     3  540 native_npkg_v3_dogfood_d1_d2_d3_cmd,
    shell     4  360 execd_pku_eval_and_market_hotswap_cmd,
    condition 5  [
      { label = "passed", predicate = "contains:self-rsi-pareto-eval:passed" },
      { label = "denied", predicate = "contains:self-rsi-pareto-eval:denied" },
    ],
    shell     6  240 promote_hotswap_and_distill_hints_cmd,
    shell     7  15  fail_closed_rsi_denied_cmd,
    merge     8  "collect" [
      "freeze_self_specs_and_dogfood_gate",
      "fastvc_and_valence_prefilter",
      "compiler_tv_evolve_hott_and_lower",
      "native_npkg_v3_dogfood_d1_d2_d3",
      "promote_hotswap_and_distill_hints",
      "ablate_dep_cut_invariant",
      "reflect_mine_store_promotions",
      "autonomous_verified_store_optimize_loop",
    ],
    shell     9  300 ablate_dep_cut_invariant_cmd,
    shell     10 180 reflect_mine_store_promotions_cmd,
    shell     11 300 autonomous_verified_store_optimize_loop_cmd,
  ],
} | Workflow
)
