# Native Lattice Typed Nickel Workflow DAG for Noble Generic AI Synthesis Funnel:
# Adversarial Spec-Breaker Audit -> Parallel `noble-synth-check --dossier` Fast-Filtering
# -> Native Merge + Pareto Selection -> Native Condition Gate -> Fail-Closed `noble-pcc` Triple-Kernel Verification.
#
# Topology:
#                                       +-> cand-a-synth-check --\
#   spec-breaker-audit (Node 0) --------+                         +--> join-synth-candidates (Merge, Node 3)
#                                       +-> cand-b-synth-check --/          |
#                                                                           v
#                                                                pareto-select-candidate (Node 4)
#                                                                           |
#                                                                           v
#                                                                gate-pareto-selected (Condition, Node 5)
#                                                                  |                            |
#                                                            [selected]                    [rejected]
#                                                                  v                            v
#                                                    pcc-triple-kernel-verify (Node 6)   fail-closed-no-passing-candidate (Node 7)
#
# Soundness Invariant:
#   - `spec-breaker.mjs` and `noble-synth-check --dossier` are strictly untrusted pre-screening filters.
#   - ONLY Node 6 (`noble-pcc verify-store-world-pcc --independent-kernel`, Lean 4.35 + `nanoda_bin`
#     8 MiB stack + `con-ron` + `leanchecker-paranoid --fresh`) can emit an admitted verification receipt.
#
# Usage:
#   nickel typecheck workflows/generic-synth-spec-breaker.ncl
#   nickel export workflows/generic-synth-spec-breaker.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/generic-synth-spec-breaker.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-generic-synth-spec-breaker
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-generic-synth-spec-breaker --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_FUNNEL_OUT_DIR:-artifacts/synth-funnel}\"; "
  ++ "DOSSIER=\"${NOBLE_DOSSIER:-tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "DOSSIER_BIN=\"${NOBLE_SPEC_DOSSIER_BIN:-target/release/noble-spec-dossier}\"; "
  ++ "SYNTH=\"${NOBLE_SYNTH_CHECK_BIN:-target/release/noble-synth-check}\"; "
  ++ "LOWER=\"${NOBLE_LOWER_BIN:-target/release/noble-lower}\"; "
  ++ "PCC=\"${NOBLE_PCC_BIN:-target/release/noble-pcc}\"; "
in

let spec_breaker_cmd =
  prologue
  ++ "mkdir -p \"$OUT_ROOT\"; "
  ++ "MAX_SCORE=\"${NOBLE_SPEC_BREAKER_MAX_SCORE:-25}\"; "
  ++ "\"$DOSSIER_BIN\" spec-breaker "
  ++ "--dossier \"$DOSSIER\" --max-score \"$MAX_SCORE\" --json "
  ++ "> \"$OUT_ROOT/spec-breaker-report.json\"; "
  ++ "echo \"spec-breaker:pass\""
in

let mk_cand_synth_cmd = fun cid env_var default_ssa =>
  prologue
  ++ "SSA=\"${" ++ env_var ++ ":-" ++ default_ssa ++ "}\"; "
  ++ "mkdir -p \"$OUT_ROOT/" ++ cid ++ "\"; "
  ++ "test -x \"$SYNTH\"; "
  ++ "strings \"$SYNTH\" > \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; "
  ++ "if grep -qE 'os_nvme_queue_v2_exec|p_sq_cdw0|m_sq' \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; then exit 1; fi; "
  ++ "rm -f \"$OUT_ROOT/" ++ cid ++ "/synth-strings.txt\"; "
  ++ "RC=0; \"$SYNTH\" --dossier \"$DOSSIER\" --ssa \"$SSA\" --json "
  ++ "> \"$OUT_ROOT/" ++ cid ++ "/synth-check.json\" || RC=$?; "
  ++ "printf '%s\\n' \"$SSA\" > \"$OUT_ROOT/" ++ cid ++ "/ssa-path.txt\"; "
  ++ "echo \"" ++ cid ++ ":rc=$RC\""
in

let pareto_select_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const outRoot = process.env.OUT_ROOT; "
  ++ "const cands = [\"cand-a\", \"cand-b\"]; "
  ++ "const passing = []; "
  ++ "const rejected = []; "
  ++ "for (const cid of cands) { "
  ++ "  const repPath = path.join(outRoot, cid, \"synth-check.json\"); "
  ++ "  const ssaPath = fs.readFileSync(path.join(outRoot, cid, \"ssa-path.txt\"), \"utf8\").trim(); "
  ++ "  const rep = JSON.parse(fs.readFileSync(repPath, \"utf8\")); "
  ++ "  if (rep.passed === true) { passing.push({ cid, ssa_path: ssaPath, ...rep }); } "
  ++ "  else { rejected.push({ cid, ssa_path: ssaPath, category: rep.category, error_code: rep.error_code, repair_hint: rep.repair_hint }); } "
  ++ "} "
  ++ "passing.sort((a, b) => (a.static_stack_bytes - b.static_stack_bytes) || (a.compiled_bytes_len - b.compiled_bytes_len) || String(a.canonical_ssa_blake3).localeCompare(String(b.canonical_ssa_blake3))); "
  ++ "const winner = passing[0] || null; "
  ++ "const sel = { schema: \"noble-pareto-selection/v1\", trust_role: \"untrusted-pre-screening-filter\", selected: winner, passing_count: passing.length, rejected }; "
  ++ "fs.writeFileSync(path.join(outRoot, \"pareto-selection.json\"), JSON.stringify(sel, null, 2)); "
  ++ "console.log(winner ? \"pareto:selected:\" + winner.cid : \"pareto:none\"); "
  ++ "'"
in

let pcc_verify_cmd =
  prologue
  ++ "mkdir -p \"$OUT_ROOT/pcc\"; "
  ++ "WIN_SSA=$(\"$BUN\" -e 'const s = JSON.parse(require(\"node:fs\").readFileSync(process.argv[1], \"utf8\")); if (!s.selected) process.exit(1); console.log(s.selected.ssa_path);' \"$OUT_ROOT/pareto-selection.json\"); "
  ++ "WIN_SYM=$(\"$BUN\" -e 'const s = JSON.parse(require(\"node:fs\").readFileSync(process.argv[1], \"utf8\")); if (!s.selected) process.exit(1); console.log(s.selected.entry_symbol);' \"$OUT_ROOT/pareto-selection.json\"); "
  ++ "\"$LOWER\" compile-store-world "
  ++ "--ssa \"$WIN_SSA\" "
  ++ "--out-elf \"$OUT_ROOT/pcc/winner.sw.so\" "
  ++ "--out-witness \"$OUT_ROOT/pcc/winner.sw.witness.json\" "
  ++ "> \"$OUT_ROOT/pcc/compile-receipt.json\"; "
  ++ "if [ -n \"${NOBLE_OLEAN_DIR:-}\" ]; then "
  ++ "\"$PCC\" verify-store-world-pcc "
  ++ "--ssa \"$WIN_SSA\" "
  ++ "--elf \"$OUT_ROOT/pcc/winner.sw.so\" "
  ++ "--witness \"$OUT_ROOT/pcc/winner.sw.witness.json\" "
  ++ "--elf-symbol \"$WIN_SYM\" "
  ++ "--olean-dir \"$NOBLE_OLEAN_DIR\" --independent-kernel "
  ++ "> \"$OUT_ROOT/pcc/pcc-receipt.json\"; "
  ++ "else "
  ++ "\"$PCC\" verify-store-world-pcc "
  ++ "--ssa \"$WIN_SSA\" "
  ++ "--elf \"$OUT_ROOT/pcc/winner.sw.so\" "
  ++ "--witness \"$OUT_ROOT/pcc/winner.sw.witness.json\" "
  ++ "--elf-symbol \"$WIN_SYM\" --independent-kernel "
  ++ "> \"$OUT_ROOT/pcc/pcc-receipt.json\"; "
  ++ "fi; "
  ++ "echo \"pcc:triple-kernel-verified\""
in

let fail_closed_rejected_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: zero candidates passed noble-synth-check; inspect $OUT_ROOT/pareto-selection.json for AI repair diagnostics\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-generic-synth-spec-breaker",
    description = "Noble Generic 100x AI-Native Synthesis Funnel DAG: (1) Adversarial Spec-Breaker dossier red-team audit -> (2) parallel noble-synth-check --dossier fast-filtering with structured AI repair diagnostics -> (3) native Merge + deterministic Pareto selection on (static_stack_bytes, compiled_bytes_len) -> (4) native Condition gate routing only passing winners into fail-closed noble-pcc triple-kernel Lean 4.35 verification.",
    created = "2026-12-08T18:45:00Z",
    modified = "2026-12-08T18:45:00Z",
  },
  nodes = [
    shell_node 0 "spec-breaker-audit" 0 0 1,
    shell_node 1 "cand-a-synth-check" 4 1 0,
    shell_node 2 "cand-b-synth-check" 8 1 2,
    merge_node 3 "join-synth-candidates" 12 ["cand_a", "cand_b"] 2 1,
    shell_node 4 "pareto-select-candidate" 15 3 1,
    condition_node 5 "gate-pareto-selected" 19 ["selected", "rejected"] 4 1,
    shell_node 6 "pcc-triple-kernel-verify" 22 5 0,
    shell_node 7 "fail-closed-no-passing-candidate" 26 5 2,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 5, target = 12 },
    { source = 9, target = 13 },
    { source = 14, target = 15 },
    { source = 16, target = 19 },
    { source = 20, target = 22 },
    { source = 21, target = 26 },
  ],
  configs = [
    shell 0 60 spec_breaker_cmd,
    shell 1 30 (mk_cand_synth_cmd "cand-a" "NOBLE_CAND_A_SSA" "kernels/gatekeeper/mcp_egress_filter.nssa"),
    shell 2 30 (mk_cand_synth_cmd "cand-b" "NOBLE_CAND_B_SSA" "kernels/gatekeeper/mcp_egress_filter.nssa"),
    merge 3 "collect" ["cand_a", "cand_b"],
    shell 4 30 pareto_select_cmd,
    condition 5 [
      { label = "selected", predicate = "contains:pareto:selected" },
      { label = "rejected", predicate = "contains:pareto:none" },
    ],
    shell 6 1800 pcc_verify_cmd,
    shell 7 15 fail_closed_rejected_cmd,
  ],
} | Workflow
)
