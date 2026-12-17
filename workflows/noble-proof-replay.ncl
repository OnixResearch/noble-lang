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
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = if n == 5 then 21600 else 3600, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
let check = fun cmd markers tag =>
  "umask 077; log=$(mktemp \"${NOBLE_GATE_LOG_DIR:-/tmp}/" ++ tag ++ ".XXXXXX\"); "
  ++ "if ! " ++ cmd ++ " >\"$log\" 2>&1; then cat \"$log\" >&2; exit 1; fi; "
  ++ "cat \"$log\" >&2; for m in " ++ markers ++ "; do "
  ++ "grep -Fq -- \"$m\" \"$log\" || { echo missing:\"$m\" >&2; exit 1; }; done; "
  ++ "if [ -z \"${NOBLE_GATE_LOG_DIR:-}\" ]; then rm -f \"$log\"; fi; echo " ++ tag
in
({
  meta = { name = "noble-proof-replay", description = "Replays signed targets and proof roots. Requires pinned tools, bwrap, Bun and nightly Cargo.",
    created = "2026-12-12T00:00:00Z", modified = "2026-12-12T00:00:00Z" },
  nodes = [
    shell 11 "compiler" 0 6 46,
    shell 0 "receipt" 0 0 0,
    shell 1 "facade" 0 1 4,
    shell 2 "roots" 0 2 8,
    shell 3 "parser" 0 3 12,
    shell 4 "verus" 0 4 16,
    shell 5 "lean" 0 5 20,
    node 6 "collect" 1 1 [port 24 "receipt" "any", port 25 "facade" "any", port 26 "roots" "any", port 27 "parser" "any", port 28 "verus" "any", port 29 "lean" "any"] [port 30 "merged" "any"],
    shell 7 "coverage" 2 1 31,
    node 8 "gate" 3 1 [port 35 "in" "string"] [port 36 "pass" "string", port 37 "fail" "string"],
    shell 9 "success" 4 0 38, shell 10 "failure" 4 2 42,
  ],
  edges = [
    { source = 47, target = 12 },
    { source = 1, target = 24 },
    { source = 5, target = 25 },
    { source = 9, target = 26 },
    { source = 13, target = 27 },
    { source = 17, target = 28 },
    { source = 21, target = 29 },
    { source = 30, target = 31 }, { source = 32, target = 35 },
    { source = 36, target = 38 }, { source = 37, target = 42 },
  ],
  configs = [
    run 11 "cargo build --locked --offline -p noble-lower -p noble-ci-gates --bins >&2; echo compiler-built",
    run 0 (check "cargo test --locked --offline -p noble-witness-check --test witness_check_cli -- --format pretty --ignored --exact live_certified_symbol_round_trip_requires_receipt_export_and_entry_witness"
      "'live_certified_symbol_round_trip_requires_receipt_export_and_entry_witness ... ok'" "receipt-ok"),
    run 1 (check "cargo test --locked --offline -p noble-pcc --test option_b_facade -- --ignored --format pretty --exact live_option_b_facade_certifies_and_revalidates_receipt"
      "'live_option_b_facade_certifies_and_revalidates_receipt ... ok'" "facade-ok"),
    run 2 (check "cargo test --locked --offline -p noble-pcc --test reflective_parse_byte_proof --test aarch64_blake3_t1_proof -- --nocapture"
      "'W23-REFL-PARSE NEG-CONTROLS PASS' 'W23-AARCH64-T1 PASS'" "roots-ok"),
    run 3 ("test \"$(cat)\" = compiler-built; " ++ check "\"${CARGO_TARGET_DIR:-target}/debug/noble-ci-gates\" check-full-parser-refinement --check --strict-release-claim --strict-route-ledger --noble-lower \"${CARGO_TARGET_DIR:-target}/debug/noble-lower\""
      "'PASS (execution agreement)'" "parser-ok"),
    run 4 (check "cargo --locked --offline xtask verify-verus"
      "'PASS [PINNED-CLOSURE]'" "verus-ok"),
    run 5 (check "cargo --locked --offline xtask verify-pqc-ci --mode proof-boundaries"
      "'PASS: PQC-CI proof-boundaries mode' 'NobleByteLevenshtein verified' 'NoblePackedLevenshtein verified' 'NobleBlocksLevenshtein verified' 'NobleFullParserExecution verified' 'NobleProtocolExecution verified' 'NobleProtocolVectors verified' 'NobleProtocolComplete verified' 'NobleCtComposition verified'" "lean-ok"),
    (config 6 "merge" "") & { merge_policy = "collect", merge_required_inputs = ["receipt", "facade", "roots", "parser", "verus", "lean"] },
    run 7 "result=$(cat); for tag in receipt-ok facade-ok roots-ok parser-ok verus-ok lean-ok; do case \"$result\" in *\"$tag\"*) ;; *) echo missing; exit 0;; esac; done; echo complete",
    (config 8 "condition" "") & { condition_branches = [
      { label = "pass", predicate = "contains:complete" }, { label = "fail", predicate = "contains:missing" },
    ] },
    run 9 "echo 'noble-proof-replay passed'",
    run 10 "echo 'missing evidence' >&2; exit 1",
  ],
} | Workflow)
