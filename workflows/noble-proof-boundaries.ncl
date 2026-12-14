# Local regression checks only. Never produces a release receipt.
let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number, label | String, x | Number, y | Number,
  input_ports | Array Port, output_ports | Array Port,
} in
let Config = {
  node_id | Number, kind | String, command | String, cwd | Array String,
  env | Array { key | String, value | String }, timeout_secs | Number, pipe_stdin | Bool,
  merge_policy | String | optional, merge_required_inputs | Array String | optional,
  condition_branches | Array { label | String, predicate | String } | optional,
} in
let Workflow = {
  meta | { name | String, description | String, created | String, modified | String },
  nodes | Array Node, edges | Array { source | Number, target | Number }, configs | Array Config,
} in
let port = fun n name ty => { id = n, label = name, type_tag = ty } in
let node = fun n name col row inputs outputs => {
  id = n, label = name, x = col * 28, y = row * 10, input_ports = inputs, output_ports = outputs,
} in
let shell = fun n name col row p => node n name col row [port p "stdin" "string"]
  [port (p+1) "stdout" "string", port (p+2) "stderr" "string", port (p+3) "exit" "exitcode"] in
let config = fun n ty cmd => {
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = 900, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
let bunTests = fun path =>
  "(bun test --reporter=junit --reporter-outfile=\"$log.xml\" " ++ path ++
  " && python3 -c 'import sys, xml.etree.ElementTree as ET; [print(t.attrib[\"name\"]) for t in ET.parse(sys.argv[1]).iter(\"testcase\") if not any(t.find(k) is not None for k in (\"skipped\",\"failure\",\"error\"))]' \"$log.xml\" && rm -f \"$log.xml\")"
in
let check = fun cmd markers tag =>
  "umask 077; log=$(mktemp \"${NOBLE_GATE_LOG_DIR:-/tmp}/" ++ tag ++ ".XXXXXX\"); "
  ++ "if ! " ++ cmd ++ " >\"$log\" 2>&1; then cat \"$log\" >&2; exit 1; fi; "
  ++ "cat \"$log\" >&2; for m in " ++ markers ++ "; do "
  ++ "grep -Fq -- \"$m\" \"$log\" || { echo missing:\"$m\" >&2; exit 1; }; done; "
  ++ "if [ -z \"${NOBLE_GATE_LOG_DIR:-}\" ]; then rm -f \"$log\"; fi; echo " ++ tag
in
({
  meta = { name = "noble-proof-boundaries", description = "Checks proof authority, caller verdicts, native slices, legacy leaf refusals and coverage.",
    created = "2026-12-12T00:00:00Z", modified = "2026-12-12T00:00:00Z" },
  nodes = [
    shell 0 "authority" 0 0 0,
    shell 1 "package" 0 1 4,
    shell 2 "leaf" 0 2 8,
    shell 3 "execd" 0 3 12,
    shell 4 "firewall" 0 4 16,
    shell 5 "relay" 0 5 20,
    shell 6 "route" 0 6 24,
    shell 7 "embed" 0 7 28,
    shell 8 "pack" 0 8 32,
    shell 9 "transport" 0 9 36,
    shell 10 "tcb" 0 10 40,
    shell 11 "reports" 0 11 44,
    shell 12 "ruleledger" 0 12 48,
    node 13 "collect" 1 1 [port 52 "authority" "any", port 53 "package" "any", port 54 "leaf" "any", port 55 "execd" "any", port 56 "firewall" "any", port 57 "relay" "any", port 58 "route" "any", port 59 "embed" "any", port 60 "pack" "any", port 61 "transport" "any", port 62 "tcb" "any", port 63 "reports" "any", port 64 "ruleledger" "any"] [port 65 "merged" "any"],
    shell 14 "coverage" 2 1 66,
    node 15 "gate" 3 1 [port 70 "in" "string"] [port 71 "pass" "string", port 72 "fail" "string"],
    shell 16 "success" 4 0 73, shell 17 "failure" 4 2 77,
  ],
  edges = [
    { source = 1, target = 52 },
    { source = 5, target = 53 },
    { source = 9, target = 54 },
    { source = 13, target = 55 },
    { source = 17, target = 56 },
    { source = 21, target = 57 },
    { source = 25, target = 58 },
    { source = 29, target = 59 },
    { source = 33, target = 60 },
    { source = 37, target = 61 },
    { source = 41, target = 62 },
    { source = 45, target = 63 },
    { source = 49, target = 64 },
    { source = 65, target = 66 }, { source = 67, target = 70 },
    { source = 71, target = 73 }, { source = 72, target = 77 },
  ],
  configs = [
    run 0 (check "cargo test --locked --offline -p noble-pcc --lib --test anneal_preflight_boundary --test option_b_facade -- --format pretty"
      "'consumer_stmt_builder_derives_store_world_and_regalloc_asts_without_caller_ast ... ok' 'h1_behavioral_spec_binding_and_verification_depth_controls ... ok' 'vermilion_summary_rejects_vacuous_or_partial_all_target_modules_fully_verified ... ok'" "authority-ok"),
    run 1 (check "cargo test --locked --offline -p noble-witness-check --lib --test witness_check_cli --test keyless_artifact_pins -- --format pretty"
      "'package_matching_the_consumer_pins_is_authenticated_not_admitted ... ok' 'c1_redefined_prog_backdoor_rejected_fail_closed ... ok' 'verify_npkg_positive_static_and_live_triple_kernel_replay_plus_all_tamper_controls ... ok'" "package-ok"),
    run 2 (check "(cargo test --locked --offline -p noble-pcc-legacy --lib -- --format pretty leaf_ entry_pre_inhabitation_check && cargo test --locked --offline -p noble-pcc-legacy --lib -- --ignored --exact --format pretty pcc_regalloc_cli::tests::leaf_release_custody_is_refused_before_certification)"
      "'leaf_accepts_ram_memory_and_refuses_volatile_with_exact_diagnostic ... ok' 'entry_pre_inhabitation_check_matches_lean_constructive_rules ... ok' 'leaf_regalloc_release_obligation_is_refused_with_exact_diagnostic ... ok' 'leaf_release_custody_is_refused_before_certification ... ok'" "leaf-ok"),
    run 3 (check "cargo test --locked --offline --manifest-path tools/noble-execd/Cargo.toml --lib --test execd_e2e -- --format pretty"
      "'e2e_library_admit_rpc_and_non_exec_library_rejected_for_exec ... ok'" "execd-ok"),
    run 4 (check "cargo test --locked --offline --manifest-path tools/noble-agent-firewall/Cargo.toml --test firewall_e2e --test redteam_audit -- --format pretty"
      "'test_16_noble_execd_library_admit_rpc_integration ... ok'" "firewall-ok"),
    run 5 (check "cargo test --locked --offline --manifest-path tools/noble-iroh-store/Cargo.toml --lib -- --format pretty witness_adapter"
      "'no_spec_proof_or_missing_summary_never_installs ... ok'" "relay-ok"),
    run 6 (check "cargo test --locked --offline -p noble-ci-gates --lib route_binding -- --format pretty"
      "'another_lowering_symbol_or_allocation_cannot_fill_linked_coverage_slot ... ok'" "route-ok"),
    run 7 (check "cargo test --locked --offline -p noble-embed --test keyless_offset_pins --test wave22_redteam_audit -- --format pretty"
      "'v2_receipts_declaration_and_null_spec_ids_never_elevate ... ok'" "embed-ok"),
    run 8 (check "cargo test --locked --offline --manifest-path tools/noble-pack/Cargo.toml --lib --test npkg_integration -- --format pretty"
      "'authenticated_bytes_declarations_and_verdict_downgrades ... ok' 'test_fat_multi_isa_pack_dispatch_and_negative_controls ... ok'" "pack-ok"),
    run 9 (check (bunTests "tools/noble-release/prepare-bundle-artifacts.test.mjs")
      "'evidence transport refuses a receipt the CLI does not rederive' 'standalone export replay is statement_checked and never verified'" "transport-ok"),
    run 10 (check "bash scripts/check-tcb-hygiene.sh"
      "ALL_TCB_HYGIENE_GATES_PASSED" "tcb-ok"),
    run 11 (check "python3 -B -m unittest discover -v -s scripts/tests"
      "test_failed_lowering_beside_successful_module_is_not_full_verification test_weakened_postcondition_fails_even_when_aggregate_passes OK" "reports-ok"),
    run 12 (check "cargo run --locked --offline -p noble-ci-gates --bin noble-ci-gates -- check-tcb-rule-ledger"
      "'\"tcb_lock_verified\":true'" "ruleledger-ok"),
    (config 13 "merge" "") & { merge_policy = "collect", merge_required_inputs = ["authority", "package", "leaf", "execd", "firewall", "relay", "route", "embed", "pack", "transport", "tcb", "reports", "ruleledger"] },
    run 14 "result=$(cat); for tag in authority-ok package-ok leaf-ok execd-ok firewall-ok relay-ok route-ok embed-ok pack-ok transport-ok tcb-ok reports-ok ruleledger-ok; do case \"$result\" in *\"$tag\"*) ;; *) echo missing; exit 0;; esac; done; echo complete",
    (config 15 "condition" "") & { condition_branches = [
      { label = "pass", predicate = "contains:complete" }, { label = "fail", predicate = "contains:missing" },
    ] },
    run 16 "echo 'noble-proof-boundaries passed'",
    run 17 "echo 'missing evidence' >&2; exit 1",
  ],
} | Workflow)
