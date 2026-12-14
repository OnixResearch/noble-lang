# Native Lattice Typed Nickel Workflow DAG for Noble Phase 2 Commercial Wedge Prototype:
# Fixed-Offset Wire Byte Prefilter (`mcp_egress_filter`).
#
# Topology:
#   freeze-dossier-check -> package-so (regalloc, unverified-build-artifact) -> verify-manifest -> pcc-store-world-sibling-verify
#
# Honest Artifact Boundary:
#   - `package-so` emits regalloc `mcp_egress_filter.so` tagged `"admission_status": "unverified-build-artifact"`
#     in `boundary-manifest.json` (X86_64RegAllocSem does not yet model `buf.load.u8`).
#   - `pcc-store-world-sibling-verify` compiles and PCC-certifies the baseline StoreWorld sibling
#     `mcp_egress_filter.sw.so` via `noble-pcc verify-store-world-pcc --independent-kernel`.
#
# Usage:
#   nickel typecheck workflows/phase2-gatekeeper-package.ncl
#   nickel export workflows/phase2-gatekeeper-package.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/phase2-gatekeeper-package.ncl
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-phase2-gatekeeper-package
#   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-phase2-gatekeeper-package --allow-local-effects --output json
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

let prologue =
  "set -eu; "
  ++ "REPO=\"${NOBLE_REPO_ROOT:-$PWD}\"; cd \"$REPO\"; "
  ++ "OUT_DIR=\"${NOBLE_PHASE2_OUT_DIR:-artifacts/phase2-gatekeeper}\"; "
  ++ "DOSSIER_BIN=\"${NOBLE_SPEC_DOSSIER_BIN:-target/release/noble-spec-dossier}\"; "
  ++ "PKG=\"${NOBLE_PACKAGE_BIN:-target/release/noble-package}\"; "
  ++ "LOWER=\"${NOBLE_LOWER_BIN:-target/release/noble-lower}\"; "
  ++ "PCC=\"${NOBLE_PCC_BIN:-target/release/noble-pcc}\"; "
  ++ "SSA=\"kernels/gatekeeper/mcp_egress_filter.nssa\"; "
  ++ "DOSSIER=\"tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json\"; "
in

let freeze_dossier_check_cmd =
  prologue
  ++ "mkdir -p \"$OUT_DIR\"; "
  ++ "\"$DOSSIER_BIN\" verify --dossier \"$DOSSIER\" --allow-legacy-v1 --json "
  ++ "> \"$OUT_DIR/dossier-check.json\"; "
  ++ "echo \"phase2:dossier-check-ok\""
in

let package_so_cmd =
  prologue
  ++ "mkdir -p \"$OUT_DIR/bundle\"; "
  ++ "\"$PKG\" build --ssa \"$SSA\" --dossier \"$DOSSIER\" --out-dir \"$OUT_DIR/bundle\" "
  ++ "> \"$OUT_DIR/package-build.json\"; "
  ++ "echo \"phase2:package-so-ok\""
in

let verify_manifest_cmd =
  prologue
  ++ "\"$PKG\" verify-manifest --bundle-dir \"$OUT_DIR/bundle\" "
  ++ "> \"$OUT_DIR/manifest-verify.json\"; "
  ++ "echo \"phase2:verify-manifest-ok\""
in

let pcc_store_world_verify_cmd =
  prologue
  ++ "\"$LOWER\" compile-store-world "
  ++ "--ssa \"$SSA\" "
  ++ "--out-elf \"$OUT_DIR/bundle/mcp_egress_filter.sw.so\" "
  ++ "--out-witness \"$OUT_DIR/bundle/mcp_egress_filter.sw.witness.json\" "
  ++ "> \"$OUT_DIR/sw-compile.json\"; "
  ++ "if [ -n \"${NOBLE_OLEAN_DIR:-}\" ]; then "
  ++ "\"$PCC\" verify-store-world-pcc "
  ++ "--ssa \"$SSA\" "
  ++ "--elf \"$OUT_DIR/bundle/mcp_egress_filter.sw.so\" "
  ++ "--witness \"$OUT_DIR/bundle/mcp_egress_filter.sw.witness.json\" "
  ++ "--elf-symbol mcp_egress_filter "
  ++ "--olean-dir \"$NOBLE_OLEAN_DIR\" --independent-kernel "
  ++ "> \"$OUT_DIR/pcc-store-world-receipt.json\"; "
  ++ "else "
  ++ "\"$PCC\" verify-store-world-pcc "
  ++ "--ssa \"$SSA\" "
  ++ "--elf \"$OUT_DIR/bundle/mcp_egress_filter.sw.so\" "
  ++ "--witness \"$OUT_DIR/bundle/mcp_egress_filter.sw.witness.json\" "
  ++ "--elf-symbol mcp_egress_filter --independent-kernel "
  ++ "> \"$OUT_DIR/pcc-store-world-receipt.json\"; "
  ++ "fi; "
  ++ "echo \"phase2:pcc-store-world-verify-ok\""
in

(
{
  meta = {
    name = "noble-phase2-gatekeeper-package",
    description = "Noble Phase 2 Prototype DAG: frozen 4-layer fixed-offset prefilter dossier check -> noble-package regalloc PIC ELF64 .so (explicitly unverified-build-artifact until X86_64RegAllocSem supports buf.load.u8) -> boundary-package/v1 manifest & W^X check -> independent noble-pcc verify-store-world-pcc certification of baseline StoreWorld sibling mcp_egress_filter.sw.so.",
    created = "2026-12-08T00:15:00Z",
    modified = "2026-12-08T12:52:00Z",
  },
  nodes = [
    shell_node 0 "freeze-dossier-check" 0 0 0,
    shell_node 1 "package-so" 4 1 0,
    shell_node 2 "verify-manifest" 8 2 0,
    shell_node 3 "pcc-store-world-sibling-verify" 12 3 0,
  ],
  edges = [
    { source = 1, target = 4 },
    { source = 5, target = 8 },
    { source = 9, target = 12 },
  ],
  configs = [
    shell 0 60 freeze_dossier_check_cmd,
    shell 1 120 package_so_cmd,
    shell 2 60 verify_manifest_cmd,
    shell 3 1800 pcc_store_world_verify_cmd,
  ],
} | Workflow
)
