# Native Lattice Typed Nickel Workflow DAG for Pinned Triple-Kernel 76-Kernel
# Corpus Closure & Annotation-Driven VCGen Certification (`noble-corpus-pcc`):
#
# Topology:
#                        prepare_corpus_pcc (Node 0)
#          +------------------+------------------+------------------+
#          |                  |                  |                  |
#          v                  v                  v                  v
#  corpus_76_bridge   modular_4_triple   must_reject_6      vcgen_discharge
#     (Node 1)           (Node 2)          (Node 3)            (Node 4)
#          |                  |                  |                  |
#          +------------------+------------------+------------------+
#                                       |
#                                       v
#                        merge_corpus_pcc_gates (Merge, Node 5)
#                                       |
#                                       v
#                       evaluate_corpus_pcc_verdict (Node 6)
#                                       |
#                                       v
#                        gate_corpus_pcc_verdict (Condition, Node 7)
#                          |                                   |
#                       [pass]                              [fail]
#                          v                                   v
#              emit_corpus_pcc_pass (Node 8)    fail_closed_corpus_pcc_denied (Node 9)
#
# Soundness Invariant:
#   - Orchestrates pinned triple-kernel verification (`lean4.35+nanoda-8MB+con-ron+leanchecker-paranoid`)
#     across the 76-kernel corpus with `0` resource skips (`keccak_f1600`, `lms_verify`,
#     `mcp_json_egress_gatekeeper`, `http1_req_parse` verified via modular `call_sw` /
#     `NobleCorpusModularBridge.lean` under strict 8,388,608 B `nanoda_bin` stack) and `6/6`
#     explicit must-reject fail-closed controls.
#   - NEVER synthesizes `ReleaseReceipt`, `ReleaseEvidence`, or `status: "verified"` inside the DAG.
#   - All cryptographic proof-checking authority remains solely inside trusted Lean 4.35,
#     `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, `noble-witness-check`, and `noble-ci-gates`.
#
# Usage:
#   nickel typecheck workflows/noble-corpus-pcc.ncl
#   nickel export workflows/noble-corpus-pcc.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-corpus-pcc.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-corpus-pcc
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-corpus-pcc --allow-local-effects --output json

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

let condition_node = fun node_id node_label first_port branches column row =>
  {
    id = node_id,
    label = node_label,
    x = column * 28,
    y = row * 10,
    input_ports = [ { id = first_port, label = "in", type_tag = "string" } ],
    output_ports =
      std.array.map_with_index
        (fun i br => { id = first_port + 1 + i, label = br, type_tag = "string" })
        branches,
  }
in

let shell_cfg = fun nid cmd timeout =>
  {
    node_id = nid,
    kind = "shell",
    command = "set -eu; cd \"${NOBLE_REPO_ROOT:-$PWD}\"; " ++ cmd,
    cwd = [],
    env = [],
    timeout_secs = timeout,
    pipe_stdin = true,
  }
in

({
  meta = {
    name = "noble-corpus-pcc",
    description = "Pinned triple-kernel 76-kernel corpus PCC closure (0 resource skips via modular call_sw/NobleCorpusModularBridge under strict 8 MiB nanoda_bin stack, 6/6 must-reject controls, and annotation-driven @pre/@post/@inv VCGen discharge).",
    created = "2026-12-17T00:00:00Z",
    modified = "2026-12-17T00:00:00Z",
  },
  nodes = [
    shell_node 0 "prepare_corpus_pcc" 0 0 1,
    shell_node 1 "corpus_76_regalloc_bridge" 4 1 0,
    shell_node 2 "modular_4_kernels_triple_kernel" 8 1 1,
    shell_node 3 "baseline_manifest_must_reject_6" 12 1 2,
    shell_node 4 "vcgen_native_refine_discharge" 16 1 3,
    merge_node 5 "merge_corpus_pcc_gates" 20 [ "corpus76", "modular4", "mustreject6", "vcgen" ] 2 1,
    shell_node 6 "evaluate_corpus_pcc_verdict" 25 3 1,
    condition_node 7 "gate_corpus_pcc_verdict" 29 [ "pass", "fail" ] 4 1,
    shell_node 8 "emit_corpus_pcc_pass" 32 5 0,
    shell_node 9 "fail_closed_corpus_pcc_denied" 36 5 2,
  ],
  edges = [
    # Node 0 stdout (port 1) fans out to all 4 parallel verification lanes
    { source = 1, target = 4 },
    { source = 1, target = 8 },
    { source = 1, target = 12 },
    { source = 1, target = 16 },
    # All 4 lanes feed into native Merge Node 5 (ports 20..23)
    { source = 5, target = 20 },
    { source = 9, target = 21 },
    { source = 13, target = 22 },
    { source = 17, target = 23 },
    # Merge output (port 24) -> verdict evaluator (port 25) -> Condition gate (port 29)
    { source = 24, target = 25 },
    { source = 26, target = 29 },
    # Condition branches: pass (port 30) -> Node 8 (port 32), fail (port 31) -> Node 9 (port 36)
    { source = 30, target = 32 },
    { source = 31, target = 36 },
  ],
  configs = [
    shell_cfg 0 m%"
      cargo build --locked --offline -p noble-lower -p noble-ci-gates -p noble-witness-check --bins >&2
      echo corpus-tools-ready
    "% 1800,

    shell_cfg 1 m%"
      test "$(cat)" = "corpus-tools-ready"
      cargo test --locked --offline -p noble-lower --test native_refine_corpus_coverage -- --nocapture >&2
      cargo test --locked --offline -p noble-lower --lib >&2
      echo corpus76-ok
    "% 1800,

    shell_cfg 2 m%"
      test "$(cat)" = "corpus-tools-ready"
      umask 077
      workdir=$(mktemp -d)
      trap 'rm -rf "$workdir"' EXIT
      export LEAN_PATH="$workdir"
      if [ -n "${NOBLE_LEAN_OLEAN_DIR:-}" ] && [ -d "${NOBLE_LEAN_OLEAN_DIR}" ]; then
        cp -n "${NOBLE_LEAN_OLEAN_DIR}"/*.olean "$workdir/" 2>/dev/null || true
      fi
      for mod in \
        NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64CallLinkSem \
        X86_64StoreWorldSem X86_64RegAllocSem X86_64ScalarSuperoptSem \
        NobleNativeMachine NobleBoundedBreakSem NobleNativeMemory NobleRegionMachine \
        NobleNativeSym NobleNativeRefine NobleNativeRefineSound NobleNativeRefineMem \
        NobleNativeRefinePath NobleNativeRefineWalk NobleNativeRefineExt \
        NobleNativeRefineExt2 NobleCorpusModularBridge; do
        if [ ! -f "$workdir/${mod}.olean" ] || [ "$mod" = "NobleCorpusModularBridge" ]; then
          lean -R verification/gpu-lower/proofs -o "$workdir/${mod}.olean" "verification/gpu-lower/proofs/${mod}.lean" >&2
        fi
      done
      # Triple-kernel check on NobleCorpusModularBridge under strict 8 MiB nanoda_bin stack:
      leanexport NobleCorpusModularBridge -- \
        NobleCorpusModularBridge.keccak_f1600_modular_e2e \
        NobleCorpusModularBridge.lms_verify_modular_e2e \
        NobleCorpusModularBridge.mcp_gatekeeper_modular_e2e \
        NobleCorpusModularBridge.http1_req_parse_modular_e2e \
        NobleCorpusModularBridge.corpus76_zero_skips_complete \
        NobleCorpusModularBridge.neg1_monolithic_exceeds_nanoda_8mib \
        NobleCorpusModularBridge.neg2_lms_stack_headroom_overflow_faults \
        NobleCorpusModularBridge.neg3_mcp_ro_footprint_tamper_rejected \
        > "$workdir/bridge.ndjson"
      cat > "$workdir/nanoda_8mb.json" <<EOF
{
  "export_file_path": "$workdir/bridge.ndjson",
  "use_stdin": false,
  "num_threads": 1,
  "stack_size_bytes": 8388608,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF
      (ulimit -s 8192; nanoda_bin "$workdir/nanoda_8mb.json") >&2
      con-ron --verified --jobs=1 "$workdir/bridge.ndjson" >&2
      leanchecker-paranoid --fresh --from-export --verbose "$workdir/bridge.ndjson" >&2
      "${CARGO_TARGET_DIR:-target}/debug/noble-ci-gates" lean-core-uniqueness >&2
      echo modular4-ok
    "% 3600,

    shell_cfg 3 m%"
      test "$(cat)" = "corpus-tools-ready"
      "${CARGO_TARGET_DIR:-target}/debug/noble-ci-gates" baseline-manifest --check >&2
      echo mustreject6-ok
    "% 1800,

    shell_cfg 4 m%"
      test "$(cat)" = "corpus-tools-ready"
      cargo test --locked --offline -p noble-verify-core --lib >&2
      cargo test --locked --offline -p noble-witness-check --test native_refine_pipeline -- --nocapture >&2
      cargo --locked --offline xtask check-zero-posix >&2
      echo vcgen-ok
    "% 3600,

    {
      node_id = 5,
      kind = "merge",
      command = "",
      cwd = [],
      env = [],
      timeout_secs = 60,
      pipe_stdin = true,
      merge_policy = "collect",
      merge_required_inputs = [ "corpus76", "modular4", "mustreject6", "vcgen" ],
    },

    shell_cfg 6 m%"
      merged=$(cat)
      for tag in corpus76-ok modular4-ok mustreject6-ok vcgen-ok; do
        case "$merged" in
          *"$tag"*) ;;
          *) echo "corpus-pcc-missing:$tag"; exit 0 ;;
        esac
      done
      echo corpus-pcc-complete
    "% 120,

    {
      node_id = 7,
      kind = "condition",
      command = "",
      cwd = [],
      env = [],
      timeout_secs = 60,
      pipe_stdin = true,
      condition_branches = [
        { label = "pass", predicate = "contains:corpus-pcc-complete" },
        { label = "fail", predicate = "contains:corpus-pcc-missing" },
      ],
    },

    shell_cfg 8 m%"
      printf '{"schema":"noble-corpus-pcc-workflow-verdict/v1","status":"orchestration_passed","trust_model":"lean4.35+nanoda-8MB+con-ron+leanchecker-paranoid","corpus_kernels":76,"resource_skips":0,"must_reject_controls":6,"receipt_fabricated":false}\n'
    "% 60,

    shell_cfg 9 m%"
      echo "FAIL-CLOSED: noble-corpus-pcc missing required triple-kernel or must-reject evidence" >&2
      exit 1
    "% 60,
  ],
} | Workflow)
