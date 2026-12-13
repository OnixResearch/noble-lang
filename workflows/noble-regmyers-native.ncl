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
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs | default = 3600, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
({
  meta = { name = "noble-regmyers-native", description = "Bind the regalloc and superoptimized Myers and regalloc literal_find translation-validation proofs to the measured ELFs and location reports. No release receipt.",
    created = "2026-12-15T00:00:00Z", modified = "2026-12-15T00:00:00Z" },
  nodes = [
    shell 0 "lower" 0 0 0, shell 1 "proof" 0 1 4,
    node 2 "collect" 1 0 [port 8 "binary" "any", port 9 "lean" "any"] [port 10 "merged" "any"],
    shell 3 "bind" 2 0 11,
    node 4 "gate" 3 0 [port 15 "in" "string"] [port 16 "pass" "string", port 17 "fail" "string"],
    shell 5 "success" 4 0 18, shell 6 "failure" 4 1 22,
  ],
  edges = [
    { source = 1, target = 8 }, { source = 5, target = 9 }, { source = 10, target = 11 },
    { source = 12, target = 15 }, { source = 16, target = 18 }, { source = 17, target = 22 },
  ],
  configs = [
    run 0 m%"
      umask 077
      out="${NOBLE_REGMYERS_OUT:?}"
      mkdir "$out"
      "${NOBLE_LOWER_BIN:?}" compile-store-world-regalloc --ssa kernels/search/levenshtein.nssa \
        --out-elf "$out/regmyers.so" --out-bin "$out/regmyers.bin" \
        --out-locations "$out/regmyers.locations.json" >"$out/lower.json"
      "${NOBLE_LOWER_BIN:?}" compile-store-world-regalloc --ssa kernels/search/literal_find.nssa \
        --out-elf "$out/litfind.so" --out-bin "$out/litfind.bin" \
        --out-locations "$out/litfind.locations.json" >"$out/litfind.lower.json"
      "${NOBLE_LOWER_BIN:?}" compile-store-world-superopt --ssa kernels/search/levenshtein.nssa \
        --out-elf "$out/supmyers.so" --out-bin "$out/supmyers.bin" \
        --out-locations "$out/supmyers.locations.json" >"$out/supmyers.lower.json"
      echo binary-ready
    "%,
    # Twenty-six triple-kernel module checks with fresh paranoid replay take over an hour.
    (run 1 m%"
      umask 077
      out="${NOBLE_REGMYERS_OUT:?}.lean"
      mkdir "$out"
      if ! bash scripts/verify-pqc-ci.sh --mode regmyers-native >"$out/replay.log" 2>&1; then
        cat "$out/replay.log" >&2; exit 1
      fi
      grep -Fq 'PASS: PQC-CI regmyers-native mode (26/26 modules' "$out/replay.log"
      grep -Fxq 'RegMyers interpreter: 52 plain runs, 8 refusals' "$out/replay.log"
      grep -Fxq '  [generator] NobleRegMyersBytes and NobleRegMyersSource regenerate byte-identically' "$out/replay.log"
      grep -Fxq '  [generator] NobleSupMyersBytes and NobleSupMyersSource regenerate byte-identically' "$out/replay.log"
      grep -Fxq '  [generator] NobleLitFindBytes and NobleLitFindSource regenerate byte-identically' "$out/replay.log"
      echo proof-ready
    "%) & { timeout_secs = 10800 },
    (config 2 "merge" "") & { merge_policy = "collect", merge_required_inputs = ["binary", "lean"] },
    run 3 m%"
      merged=$(cat)
      for tag in binary-ready proof-ready; do
        case "$merged" in *"$tag"*) ;; *) echo missing; exit 0;; esac
      done
      python3 verification/levenshtein/bind-regmyers.py "${NOBLE_REGMYERS_OUT:?}"
    "%,
    (config 4 "condition" "") & { condition_branches = [
      { label = "pass", predicate = "contains:exact executable PT_LOAD" },
      { label = "fail", predicate = "contains:missing" },
    ] },
    run 5 "echo 'Myers and literal_find translation validation replay passed'",
    run 6 "echo 'missing evidence' >&2; exit 1",
  ],
} | Workflow)
