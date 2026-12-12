# Local integration only, never a proof receipt. Requires nightly Cargo with rust-src
# and cached dependencies. Run from the repo root or set NOBLE_REPO_ROOT.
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
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = 300, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
let tests = fun opts names marker =>
  "log=$(cargo test --offline --locked -p noble-embed " ++ opts ++ " -- --format pretty) || { echo \"$log\" >&2; exit 1; }; "
  ++ "echo \"$log\" >&2; "
  ++ "for name in " ++ names ++ "; do printf '%s\\n' \"$log\" | grep -Fq \"$name ... ok\" || exit 1; done; "
  ++ "echo " ++ marker
in
({
  meta = {
    name = "noble-embed-integration",
    description = "Hosted ELF, keyless and LMS checks; portable admission and bare-metal builds.",
    created = "2026-12-12T00:00:00Z", modified = "2026-12-12T00:00:00Z",
  },
  nodes = [
    shell 0 "hosted" 0 0 0,
    shell 1 "portable" 0 1 4,
    shell 2 "bare_metal" 0 2 8,
    node 3 "collect" 1 1 [port 12 "hosted" "any", port 13 "portable" "any", port 14 "bare_metal" "any"] [port 15 "merged" "any"],
    shell 4 "coverage" 2 1 16,
    node 5 "gate" 3 1 [port 20 "in" "string"] [port 21 "passed" "string", port 22 "missing" "string"],
    shell 6 "success" 4 0 23,
    shell 7 "failure" 4 2 27,
  ],
  edges = [
    { source = 1, target = 12 }, { source = 5, target = 13 }, { source = 9, target = 14 },
    { source = 15, target = 16 }, { source = 17, target = 20 },
    { source = 21, target = 23 }, { source = 22, target = 27 },
  ],
  configs = [
    run 0 (tests "--lib --test keyless_offset_pins --test loader_view_dynsym --test boundary_envelope_lms --test wave22_redteam_audit --example verify_release_bundle"
      "identical_symbol_bytes_at_shifted_offsets_are_rejected every_export_must_be_reachable_through_dt_hash release_style_envelope_is_admitted_under_the_pinned_key redteam_p0_keyless_pinned_spec_never_exposes_unpinned_sibling_slices" "hosted-ok"),
    run 1 (tests "--no-default-features --all-targets" "nostd_zero_posix_npkg_admission_via_hexagonal_ports" "portable-ok"),
    run 2 "cargo check --offline --locked -Z build-std=core,alloc --no-default-features -p noble-embed --lib --target x86_64-unknown-none --target aarch64-unknown-none; echo bare-metal-ok",
    (config 3 "merge" "") & { merge_policy = "collect", merge_required_inputs = ["hosted", "portable", "bare_metal"] },
    run 4 "result=$(cat); for tag in hosted-ok portable-ok bare-metal-ok; do case \"$result\" in *\"$tag\"*) ;; *) echo missing; exit 0;; esac; done; echo passed",
    (config 5 "condition" "") & { condition_branches = [
      { label = "passed", predicate = "contains:passed" }, { label = "missing", predicate = "contains:missing" },
    ] },
    run 6 "echo 'noble-embed integration passed'",
    run 7 "echo 'missing noble-embed integration evidence' >&2; exit 1",
  ],
} | Workflow)
