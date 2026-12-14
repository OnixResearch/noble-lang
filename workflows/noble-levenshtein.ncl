# Linux AMD64; supply NOBLE_LEV_OUT (fresh absolute path), NOBLE_LOWER_BIN
# and a PATH containing bun and clang. No signing, admission or release step.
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
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = 180, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; o=\"${NOBLE_LEV_OUT:?need fresh output directory}\"; " ++ cmd) in
let build = fun n name src backend => run n (
  "\"${NOBLE_LOWER_BIN:-target/release/noble-lower}\" compile-store-world-" ++ backend
  ++ " --ssa kernels/search/levenshtein" ++ src ++ ".nssa --out-elf \"$o/" ++ name ++ ".so\""
  ++ " --out-bin \"$o/" ++ name ++ ".bin\" > \"$o/" ++ name ++ ".json\" || { cat \"$o/" ++ name ++ ".json\" >&2; exit 1; }; echo " ++ name) in
let arms = ["scalar_ra", "scalar_so", "myers_ra", "myers_so", "driver"] in
({
  meta = { name = "noble-levenshtein", description = "Guard and time four Noble distance binaries against byte DP and translated paste baselines",
    created = "2026-12-12T00:00:00Z", modified = "2026-12-12T00:00:00Z" },
  nodes = [
    shell 0 "spec" 0 0 0,
    shell 1 "scalar_ra" 1 0 4, shell 2 "scalar_so" 1 1 8,
    shell 3 "myers_ra" 1 2 12, shell 4 "myers_so" 1 3 16,
    shell 5 "driver" 1 4 20,
    node 6 "collect" 2 1 (std.array.map_with_index (fun i name => port (24+i) name "any") arms) [port 29 "merged" "any"],
    shell 7 "guard_and_measure" 3 1 30, shell 8 "summarize" 4 1 34,
    node 9 "gate" 5 1 [port 38 "in" "string"] [port 39 "pass" "string", port 40 "fail" "string"],
    shell 10 "chart" 6 0 41, shell 11 "deny" 6 2 45,
    shell 12 "results" 7 0 49,
  ],
  edges = [
    { source = 1, target = 4 }, { source = 1, target = 8 }, { source = 1, target = 12 },
    { source = 1, target = 16 }, { source = 1, target = 20 },
    { source = 5, target = 24 }, { source = 9, target = 25 }, { source = 13, target = 26 },
    { source = 17, target = 27 }, { source = 21, target = 28 },
    { source = 29, target = 30 }, { source = 31, target = 34 }, { source = 35, target = 38 },
    { source = 39, target = 41 }, { source = 40, target = 45 }, { source = 42, target = 49 },
  ],
  configs = [
    run 0 "umask 077; mkdir -- \"$o\"; bun tools/noble-spec-dossier/freeze-levenshtein-dossier.mjs --check-only",
    build 1 "scalar_ra" "_scalar" "regalloc", build 2 "scalar_so" "_scalar" "superopt",
    build 3 "myers_ra" "" "regalloc", build 4 "myers_so" "" "superopt",
    run 5 ("NIX_ENFORCE_NO_NATIVE=0 clang -std=c11 -O3 -march=native -Wall -Wextra -Werror "
      ++ "verification/levenshtein/bench.c verification/levenshtein/reference.c -ldl -o \"$o/bench\"; echo driver"),
    (config 6 "merge" "") & { merge_policy = "collect", merge_required_inputs = arms },
    run 7 ("ulimit -c 0; \"$o/bench\" \"$o/scalar_ra.so\" \"$o/scalar_so.so\" \"$o/myers_ra.so\" \"$o/myers_so.so\" "
      ++ "> \"$o/samples.csv\"; echo measured"),
    run 8 "if \"${NOBLE_WORKFLOW_TOOLS_BIN:-target/release/noble-workflow-tools}\" levenshtein-report \"$o\"; then echo complete; else echo denied; fi",
    (config 9 "condition" "") & { condition_branches = [
      { label = "pass", predicate = "contains:complete" }, { label = "fail", predicate = "contains:denied" },
    ] },
    run 10 "\"${NOBLE_WORKFLOW_TOOLS_BIN:-target/release/noble-workflow-tools}\" levenshtein-balls \"$o/report.json\" > \"$o/balls.html\"; echo rendered",
    run 11 "echo 'incomplete Levenshtein evidence' >&2; exit 1",
    run 12 "cat \"$o/report.json\"",
  ],
} | Workflow)
