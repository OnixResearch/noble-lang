# Native Lattice Typed Nickel Workflow DAG for Production `libnoble_crypto.so`
# Release Verification (Wave 13: 9 Lean-Proved Kernels, 0 Unverified RX Bytes,
# Multi-Symbol `--symbol-receipts` `ReleaseReceipt` Admission):
#
# Topology:
#   build_so (Node 0)
#          |
#          v
#   verify_package_so (Node 1)
#          |
#          +---> zen5_prot_none_fuzz (Node 2)
#          |
#          +---> iroh_bundle_hotswap (Node 3)
#          |            |             |
#          +------------+-------------+
#                       |
#                       v
#              merge_release_gates (Merge, Node 4)
#                       |
#                       v
#              evaluate_release_verdict (Node 5)
#                       |
#                       v
#              gate_release_verdict (Condition, Node 6)
#                 |                                 |
#           [all_passed]                         [denied]
#                 v                                 v
#     emit_release_verdict (Node 7)      fail_closed_release_denied (Node 8)
#
# Soundness Invariant:
#   - This DAG orchestrates the 4-stage `libnoble_crypto.so` release pipeline and
#     emits an orchestration verdict (`noble-crypto-so-release-verdict/v1`).
#   - It NEVER fabricates `ReleaseReceipt` / `ReleaseEvidence` or `status: "verified"`.
#   - Static ELF64 + LMS verification authority remains solely in trusted
#     `noble-witness-check verify-package-so` across the OS process boundary.
#
# Usage:
#   nickel typecheck workflows/noble-crypto-so-release.ncl
#   nickel export workflows/noble-crypto-so-release.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-crypto-so-release.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-crypto-so-release
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-crypto-so-release --allow-local-effects --output json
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
  ++ "OUT_ROOT=\"${NOBLE_CRYPTO_SO_OUT_DIR:-artifacts/noble-crypto-so-release}\"; "
  ++ "BUN=\"${NOBLE_BUN_BIN:-bun}\"; "
  ++ "CLANG=\"${NOBLE_CLANG_BIN:-clang}\"; "
  ++ "mkdir -p \"$OUT_ROOT/dist\"; "
in

let build_so_cmd =
  prologue
  ++ "\"$BUN\" tools/noble-crypto-so/build-so.mjs --out-dir \"$OUT_ROOT/dist\" "
  ++ "> \"$OUT_ROOT/build-so.json\"; "
  ++ "echo \"build_so:pass\""
in

let verify_package_so_cmd =
  prologue
  ++ "\"$BUN\" tools/noble-crypto-so/verify-and-smoke.mjs "
  ++ "--stage verify-package-so --live-replay --so-dir \"$OUT_ROOT/dist\" "
  ++ "--out-json \"$OUT_ROOT/verify-package-so.json\" > /dev/null; "
  ++ "echo \"verify_package_so:pass\""
in

let zen5_prot_none_fuzz_cmd =
  prologue
  ++ "\"$CLANG\" -std=c99 -O2 -Wall -Wextra -Werror "
  ++ "tools/noble-crypto-so/zen5_prot_none_fuzz.c -ldl -o \"$OUT_ROOT/zen5_prot_none_fuzz\"; "
  ++ "\"$OUT_ROOT/zen5_prot_none_fuzz\" \"$OUT_ROOT/dist/libnoble_crypto.so\" "
  ++ "> \"$OUT_ROOT/zen5-fuzz.json\"; "
  ++ "echo \"zen5_prot_none_fuzz:pass\""
in

let iroh_bundle_hotswap_cmd =
  prologue
  ++ "\"$BUN\" tools/noble-crypto-so/iroh-bundle-hotswap.mjs "
  ++ "--out-json \"$OUT_ROOT/iroh-hotswap.json\" > /dev/null; "
  ++ "echo \"iroh_bundle_hotswap:pass\""
in

let evaluate_release_verdict_cmd =
  prologue
  ++ "OUT_ROOT=\"$OUT_ROOT\" \"$BUN\" -e ' "
  ++ "const fs = require(\"node:fs\"); "
  ++ "const path = require(\"node:path\"); "
  ++ "const root = process.env.OUT_ROOT; "
  ++ "const built = JSON.parse(fs.readFileSync(path.join(root, \"build-so.json\"), \"utf8\")); "
  ++ "const pkg = JSON.parse(fs.readFileSync(path.join(root, \"verify-package-so.json\"), \"utf8\")); "
  ++ "const fuzz = JSON.parse(fs.readFileSync(path.join(root, \"zen5-fuzz.json\"), \"utf8\")); "
  ++ "const iroh = JSON.parse(fs.readFileSync(path.join(root, \"iroh-hotswap.json\"), \"utf8\")); "
  ++ "const gates = { "
  ++ "  build_so: built.kernel_count === 9 && built.unverified_rx_bytes === 0 && built.trailing_padding_bytes === 0, "
  ++ "  verify_package_so: pkg.passed === true && pkg.positive_verdict.admitted === false && pkg.positive_verdict.unverified_text_bytes === 0 && pkg.positive_verdict.wx_clean === true && pkg.multisymbol_admitted_verdict.status === \"offline_symbol_receipts_format_validated\" && pkg.multisymbol_admitted_verdict.admitted === false && pkg.multisymbol_admitted_verdict.verified === false && pkg.multisymbol_admitted_verdict.live_replayed === false && pkg.multisymbol_admitted_verdict.symbol_receipts.verified_symbol_count === 9 && pkg.multisymbol_admitted_verdict.symbol_receipts.all_exported_symbols_bound === true && pkg.live_replayed_verdict.status === \"verified_live_replayed\" && pkg.live_replayed_verdict.admitted === true && pkg.live_replayed_verdict.verified === true && pkg.live_replayed_verdict.live_replayed === true && pkg.live_replayed_verdict.independent_kernel_verified === true && pkg.live_replayed_verdict.verification_mode === \"live_option_b_dual_kernel_replayed\" && pkg.live_replayed_verdict.unverified_text_bytes === 0 && pkg.live_replayed_verdict.symbol_receipts.verified_symbol_count === 9 && pkg.live_replayed_verdict.symbol_receipts.all_exported_symbols_bound === true && pkg.live_replayed_verdict.symbol_receipts.nanoda_stack_size_bytes === 8388608 && pkg.negative_controls.require_replayed_rejected === true && pkg.negative_controls.missing_symbol_receipt_rejected === true && pkg.negative_controls.one_bit_pf_x_tamper_rejected === true && pkg.negative_controls.resigned_symbol_slice_tamper_rejected === true && pkg.negative_controls.bad_nanoda_stack_rejected === true && pkg.negative_controls.unverified_receipt_flag_rejected === true && pkg.negative_controls.wrong_trust_model_rejected === true && pkg.negative_controls.dynsym_ifunc_resigned_witness_check_rejected === true && pkg.negative_controls.export_path_traversal_rejected === true && pkg.negative_controls.ndjson_one_bit_tamper_rejected === true && pkg.negative_controls.unpinned_kernel_binary_rejected === true, "
  ++ "  zen5_prot_none_fuzz: fuzz.passed === true && fuzz.total_live_calls >= 9500 && fuzz.mismatches === 0 && fuzz.sigsegv === 0 && fuzz.callee_saved_clobbers === 0 && fuzz.canary_violations === 0 && fuzz.per_kernel_calls.noble_sha3_sponge_absorb_pad > 0, "
  ++ "  iroh_bundle_hotswap: iroh.passed === true && iroh.tamper_rejected_before_swap === true && iroh.atomic_hotswap_verified === true && iroh.live_iroh_quic.quic_candidates_seen === 1, "
  ++ "}; "
  ++ "const allPassed = Object.values(gates).every(Boolean); "
  ++ "const verdict = { "
  ++ "  schema: \"noble-crypto-so-release-verdict/v1\", "
  ++ "  trust_role: \"lattice-dag-orchestration-verdict\", "
  ++ "  git_commit: built.git_commit, "
  ++ "  abi_id: built.abi_id, "
  ++ "  so_blake3: built.so_blake3, "
  ++ "  kernel_count: built.kernel_count, "
  ++ "  text_len_bytes: built.text_len_bytes, "
  ++ "  unverified_rx_bytes: built.unverified_rx_bytes, "
  ++ "  max_stack_bound_bytes: built.max_stack_bound_bytes, "
  ++ "  multisymbol_receipts_admitted: pkg.live_replayed_verdict.admitted, "
  ++ "  multisymbol_receipts_verified_count: pkg.live_replayed_verdict.symbol_receipts.verified_symbol_count, "
  ++ "  live_replayed: pkg.live_replayed_verdict.live_replayed, "
  ++ "  independent_kernel_verified: pkg.live_replayed_verdict.independent_kernel_verified, "
  ++ "  live_replayed_symbol_count: pkg.live_replayed_verdict.symbol_receipts.verified_symbol_count, "
  ++ "  zen5_total_live_calls: fuzz.total_live_calls, "
  ++ "  all_gates_passed: allPassed, "
  ++ "  gates, "
  ++ "}; "
  ++ "fs.writeFileSync(path.join(root, \"release-gate-verdict.json\"), JSON.stringify(verdict, null, 2) + \"\\n\"); "
  ++ "console.log(allPassed ? \"crypto-so-release:all-passed\" : \"crypto-so-release:denied\"); "
  ++ "'"
in

let emit_release_verdict_cmd =
  prologue
  ++ "test -f \"$OUT_ROOT/release-gate-verdict.json\"; "
  ++ "cat \"$OUT_ROOT/release-gate-verdict.json\"; "
  ++ "echo \"noble-crypto-so-release:PASS\""
in

let fail_closed_release_denied_cmd =
  prologue
  ++ "echo \"FAIL-CLOSED: libnoble_crypto.so release pipeline denied; inspect $OUT_ROOT/release-gate-verdict.json\" >&2; "
  ++ "exit 1"
in

(
{
  meta = {
    name = "noble-crypto-so-release",
    description = "Production 9-kernel libnoble_crypto.so Release DAG (Wave 14): (1) build_so (0 unverified RX bytes, exact Lean stack bounds including noble_sha3_sponge_absorb_pad) -> (2) verify_package_so (noble-witness-check detached + offline 9-symbol --symbol-receipts + LIVE 9-symbol Option B --require-replayed via pinned nanoda_bin 8 MiB + con-ron --verified --jobs=1 + leanchecker-paranoid --fresh emitting verified_live_replayed/live_replayed=true/independent_kernel_verified=true + all tamper controls) -> parallel (3) zen5_prot_none_fuzz (>= 9,500 live Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack calls across 9 kernels) & (4) iroh_bundle_hotswap (live Iroh QUIC publish/pull + atomic hot-swap) -> native Merge -> deterministic verdict evaluator -> native Condition fail-closed gate.",
    created = "2026-12-10T02:35:00Z",
    modified = "2026-12-10T05:55:00Z",
  },
  nodes = [
    shell_node 0 "build_so" 0 0 0,
    shell_node 1 "verify_package_so" 4 1 0,
    shell_node 2 "zen5_prot_none_fuzz" 8 2 0,
    shell_node 3 "iroh_bundle_hotswap" 12 2 1,
    merge_node 4 "merge_release_gates" 16 [
      "verify_package_so",
      "zen5_prot_none_fuzz",
      "iroh_bundle_hotswap",
    ] 3 0,
    shell_node 5 "evaluate_release_verdict" 20 4 0,
    condition_node 6 "gate_release_verdict" 24 ["all_passed", "denied"] 5 0,
    shell_node 7 "emit_release_verdict" 27 6 0,
    shell_node 8 "fail_closed_release_denied" 31 6 1,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 8 },
    { source = 5, target = 12 },
    { source = 5, target = 16 },
    { source = 9, target = 17 },
    { source = 13, target = 18 },
    { source = 19, target = 20 },
    { source = 21, target = 24 },
    { source = 25, target = 27 },
    { source = 26, target = 31 },
  ],
  configs = [
    shell 0 60 build_so_cmd,
    shell 1 240 verify_package_so_cmd,
    shell 2 180 zen5_prot_none_fuzz_cmd,
    shell 3 180 iroh_bundle_hotswap_cmd,
    merge 4 "collect" [
      "verify_package_so",
      "zen5_prot_none_fuzz",
      "iroh_bundle_hotswap",
    ],
    shell 5 30 evaluate_release_verdict_cmd,
    condition 6 [
      { label = "all_passed", predicate = "contains:crypto-so-release:all-passed" },
      { label = "denied", predicate = "contains:crypto-so-release:denied" },
    ],
    shell 7 30 emit_release_verdict_cmd,
    shell 8 15 fail_closed_release_denied_cmd,
  ],
} | Workflow
)
