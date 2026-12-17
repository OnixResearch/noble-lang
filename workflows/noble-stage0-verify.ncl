# Typed Lattice Nickel DAG for Noble's minimal M2-Planet-compatible ISO C89
# independent .npkg + SP 800-208 LMS/HSS + NLD1 verifier (`tools/noble-stage0-check/`).
#
# Pipeline:
#   1. build_freestanding     : -ffreestanding -nostdlib -std=c89 -Wall -Wextra -Werror -pedantic
#   2. build_cli              : standalone C89 CLI build + v1/v2 .npkg fixture smoke check
#   3. run_parity_suite       : BLAKE3/FIPS 202 KATs + LMS/HSS + 24/24 .npkg parity + ELF W^X + 22 NLD1 negatives
#   4. verify_reproducible_hash : two independent deterministic builds hashed via self-hosted blake3
#   5. collect (merge) -> coverage -> gate (condition) -> success / failure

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
  [port (p + 1) "stdout" "string", port (p + 2) "stderr" "string", port (p + 3) "exit" "exitcode"] in
let config = fun n ty cmd => {
  node_id = n, kind = ty, command = cmd, cwd = [], env = [], timeout_secs = 600, pipe_stdin = true,
} in
let run = fun n cmd => config n "shell" ("set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd) in
({
  meta = {
    name = "noble-stage0-verify",
    description = "Compiles tools/noble-stage0-check/ under strict ISO C89 (freestanding + CLI), runs full BLAKE3/FIPS202/LMS/HSS/.npkg/NLD1 parity & negative controls, and verifies reproducible build digests.",
    created = "2026-12-17T00:00:00Z",
    modified = "2026-12-17T00:00:00Z",
  },
  nodes = [
    shell 0 "build_freestanding" 0 0 0,
    shell 1 "build_cli" 0 1 4,
    shell 2 "run_parity_suite" 0 2 8,
    shell 3 "verify_reproducible_hash" 1 1 12,
    node 4 "collect" 2 1 [
      port 16 "freestanding" "any",
      port 17 "cli" "any",
      port 18 "parity" "any",
      port 19 "repro" "any",
    ] [port 20 "merged" "any"],
    shell 5 "coverage" 3 1 21,
    node 6 "gate" 4 1 [port 25 "in" "string"] [port 26 "pass" "string", port 27 "fail" "string"],
    shell 7 "success" 5 0 28,
    shell 8 "failure" 5 2 32,
  ],
  edges = [
    { source = 5, target = 12 },
    { source = 1, target = 16 },
    { source = 5, target = 17 },
    { source = 9, target = 18 },
    { source = 13, target = 19 },
    { source = 20, target = 21 },
    { source = 22, target = 25 },
    { source = 26, target = 28 },
    { source = 27, target = 32 },
  ],
  configs = [
    run 0 (
      "cc=\"${NOBLE_CC:-clang}\"; nm_bin=\"${NOBLE_NM:-nm}\"; tmpdir=$(mktemp -d); trap 'rm -rf \"$tmpdir\"' EXIT; "
      ++ "NIX_HARDENING_ENABLE=\"\" \"$cc\" -ffreestanding -nostdlib -fno-stack-protector -fno-builtin "
      ++ "-c -std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c -o \"$tmpdir/core.o\" >&2; "
      ++ "undef=$(\"$nm_bin\" -u \"$tmpdir/core.o\"); "
      ++ "if [ -n \"$undef\" ]; then echo \"freestanding core.o has undefined symbols: $undef\" >&2; exit 1; fi; "
      ++ "echo freestanding-ok"
    ),
    run 1 (
      "cc=\"${NOBLE_CC:-clang}\"; tmpdir=$(mktemp -d); trap 'rm -rf \"$tmpdir\"' EXIT; "
      ++ "\"$cc\" -std=c89 -Wall -Wextra -Werror -pedantic -O2 "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c -o \"$tmpdir/nld1_stage0_check\" >&2; "
      ++ "\"$tmpdir/nld1_stage0_check\" npkg tests/npkg-conformance-v1/fixtures/v1_single_isa.npkg "
      ++ "--pin-spec d864021e229aedd71714f7861ac8e5cc1b1a146af5d3e97d06eff2d17b4486f6 "
      ++ "--pin-exec f8dc9be8f5771559ca1637c88d08a86a7fc03f65f022216b77dcaba9340e5e76 "
      ++ "--pin-artifact 7600696c41a2cde078607b7934f6fffd086a924d2f1e71f4c93e5a6811be8c87 >&2; "
      ++ "if \"$tmpdir/nld1_stage0_check\" npkg tests/npkg-conformance-v1/fixtures/v2_fat_multi_isa.npkg >/dev/null 2>&1; then "
      ++ "echo 'unauthenticated npkg CLI must fail closed by default' >&2; exit 1; fi; "
      ++ "\"$tmpdir/nld1_stage0_check\" npkg tests/npkg-conformance-v1/fixtures/v2_fat_multi_isa.npkg "
      ++ "--pin-spec 97043c7cc965c00f3d50aaea9751616bce1dace8c657a687dc4143e7c10ecd26 "
      ++ "--pin-exec e18b1a27c79c75d05271b5d264ea8690a06411ee20117696e6d7ae4019cb73ee "
      ++ "--pin-artifact ccd4eecc61c60150871f3578986d8bf79baa7dd566820e9a17ee1e9ad1e8f9cf >&2; "
      ++ "\"$tmpdir/nld1_stage0_check\" npkg tests/npkg-conformance-v1/fixtures/v2_fat_multi_isa.npkg "
      ++ "--insecure-structural-only >&2; "
      ++ "echo cli-ok"
    ),
    run 2 (
      "cc=\"${NOBLE_CC:-clang}\"; tmpdir=$(mktemp -d); trap 'rm -rf \"$tmpdir\"' EXIT; "
      ++ "\"$cc\" -std=c89 -Wall -Wextra -Werror -pedantic -O2 -DSTAGE0_NO_MAIN "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c "
      ++ "tools/noble-stage0-check/test_stage0_parity.c -o \"$tmpdir/test_stage0_parity\" >&2; "
      ++ "out=$(\"$tmpdir/test_stage0_parity\" tests/npkg-conformance-v1); "
      ++ "echo \"$out\" >&2; "
      ++ "case \"$out\" in *STAGE0_PARITY_PASSED*failed=0*) ;; *) echo parity-failed >&2; exit 1;; esac; "
      ++ "echo parity-ok"
    ),
    run 3 (
      "test \"$(cat)\" = cli-ok; "
      ++ "cc=\"${NOBLE_CC:-clang}\"; tmpdir=$(mktemp -d); trap 'rm -rf \"$tmpdir\"' EXIT; "
      ++ "NIX_HARDENING_ENABLE=\"\" \"$cc\" -ffreestanding -nostdlib -fno-stack-protector -fno-builtin "
      ++ "-frandom-seed=noble-stage0-v1 -c -std=c89 -Wall -Wextra -Werror -pedantic -O2 -DSTAGE0_FREESTANDING "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c -o \"$tmpdir/build_a.o\" >&2; "
      ++ "NIX_HARDENING_ENABLE=\"\" \"$cc\" -ffreestanding -nostdlib -fno-stack-protector -fno-builtin "
      ++ "-frandom-seed=noble-stage0-v1 -c -std=c89 -Wall -Wextra -Werror -pedantic -O2 -DSTAGE0_FREESTANDING "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c -o \"$tmpdir/build_b.o\" >&2; "
      ++ "\"$cc\" -std=c89 -Wall -Wextra -Werror -pedantic -O2 "
      ++ "tools/noble-stage0-check/nld1_stage0_check.c -o \"$tmpdir/hasher\" >&2; "
      ++ "ha=$(\"$tmpdir/hasher\" blake3 \"$tmpdir/build_a.o\"); "
      ++ "hb=$(\"$tmpdir/hasher\" blake3 \"$tmpdir/build_b.o\"); "
      ++ "echo \"repro_blake3_a=$ha repro_blake3_b=$hb\" >&2; "
      ++ "test -n \"$ha\" && test \"$ha\" = \"$hb\"; "
      ++ "echo repro-ok"
    ),
    (config 4 "merge" "") & {
      merge_policy = "collect",
      merge_required_inputs = ["freestanding", "cli", "parity", "repro"],
    },
    run 5 (
      "result=$(cat); "
      ++ "for tag in freestanding-ok cli-ok parity-ok repro-ok; do "
      ++ "case \"$result\" in *\"$tag\"*) ;; *) echo missing; exit 0;; esac; "
      ++ "done; echo complete"
    ),
    (config 6 "condition" "") & {
      condition_branches = [
        { label = "pass", predicate = "contains:complete" },
        { label = "fail", predicate = "contains:missing" },
      ],
    },
    run 7 "echo 'noble-stage0-verify passed'",
    run 8 "echo 'noble-stage0-verify missing required evidence' >&2; exit 1",
  ],
} | Workflow)
