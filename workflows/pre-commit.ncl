# OnixResearch/noble-lang unified diff-routed concurrent pre-commit DAG (Lattice).
#
# Auto-discovered and executed by `lattice pre-commit` (the sole hook installed in
# `.git/hooks/pre-commit` via `cargo xtask install-hooks`). Consolidates every Noble
# pre-commit gate into one typed Lattice Nickel DAG:
#   - In-process `lattice pre-commit hygiene` (host paths, lockfile SSH, secrets, vault policy)
#   - In-process `lattice pre-commit classify` diff-routing:
#       * `*.rs`                                             -> `vein pre-commit` + scoped fixpoint
#                                                               Vein (`xtask pre-commit-vein-fixpoint`)
#                                                               + `cargo-octet guard` + Gate 17
#                                                               (`check-admission-binding`)
#       * `*.rs`, `docs/ratchet-ledger.json`, `workflows/*.ncl` -> Gate 22 monotonic ratchet
#                                                               (`ratchet-scorecard --check-monotonic-against HEAD`)
#       * `*.nssa`                                           -> shift-left `noble guard-nssa --fastvc`
#       * `docs/vault/*.adoc`                                -> Mneme vault hygiene check
#
# Validate:  lattice import --check workflows/pre-commit.ncl
# Lint:      lattice lint --strict workflows/pre-commit.ncl
# Simulate:  lattice sim --all-branches workflows/pre-commit.ncl
let common = import "./lib/common.ncl" in
let Workflow = common.Workflow in
let port = common.port in

let root_shell_node = fun nid node_label px py => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [],
  output_ports = [
    port (nid * 10 + 1) "stdout" "string",
    port (nid * 10 + 2) "stderr" "string",
    port (nid * 10 + 3) "exit" "exitcode",
  ],
} in

let routed_shell_node = fun nid node_label px py => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [
    port (nid * 10) "stdin" "string",
  ],
  output_ports = [
    port (nid * 10 + 1) "stdout" "string",
    port (nid * 10 + 2) "stderr" "string",
    port (nid * 10 + 3) "exit" "exitcode",
  ],
} in

let route_node = fun nid node_label px py branch_label => {
  id = nid,
  label = node_label,
  x = px,
  y = py,
  input_ports = [
    port (nid * 10) "value" "string",
  ],
  output_ports = [
    port (nid * 10 + 1) branch_label "string",
  ],
} in

let shell_cfg = fun nid timeout cmd =>
  common.shell_config nid [] timeout false cmd
in

let route_cfg = fun nid branch_label pred =>
  common.condition_config nid [
    { label = branch_label, predicate = pred },
  ]
in

let classify = 1 in
let hygiene = 2 in
let route_rust = 3 in
let route_ratchet = 4 in
let route_nssa = 5 in
let route_vault = 6 in
let check_vein_rust = 10 in
let check_ratchet = 11 in
let check_nssa = 12 in
let check_vault = 13 in
let merge_settled = 20 in

let xtask_dispatch_fn = m%"
run_xtask() {
  XTASK_BIN=""
  if ! git diff --cached --name-only -- xtask/ | grep -q .; then
    if [ -n "${CARGO_TARGET_DIR:-}" ] && [ -x "${CARGO_TARGET_DIR}/debug/xtask" ]; then
      XTASK_BIN="${CARGO_TARGET_DIR}/debug/xtask"
    elif [ -x "./target/debug/xtask" ]; then
      XTASK_BIN="./target/debug/xtask"
    fi
  fi
  if [ -n "$XTASK_BIN" ]; then
    "$XTASK_BIN" "$@"
  else
    cargo --offline run --quiet -p xtask -- "$@"
  fi
}
"% in

(
  {
    meta = {
      name = "noble-pre-commit",
      description = "Unified diff-routed concurrent Lattice pre-commit DAG for OnixResearch/noble-lang: hygiene shield, vein pre-commit + scoped fixpoint Vein convergence/scorecard, Octet guard, Gate 17 admission binding, Gate 22 monotonic ratchet, shift-left .nssa FastVC guard, and Mneme vault hygiene.",
      created = "2026-12-29T00:00:00Z",
      modified = "2026-12-29T00:00:00Z",
    },
    nodes = [
      root_shell_node classify "classify-staged" 0 180,
      root_shell_node hygiene "hygiene-shield" 0 0,
      route_node route_rust "route-rust" 220 120 "run_rust",
      route_node route_ratchet "route-ratchet" 220 240 "run_ratchet",
      route_node route_nssa "route-nssa" 220 360 "run_nssa",
      route_node route_vault "route-vault" 220 480 "run_vault",
      routed_shell_node check_vein_rust "vein-fixpoint-and-rust-gates" 480 120,
      routed_shell_node check_ratchet "ratchet-monotonic-gate" 480 240,
      routed_shell_node check_nssa "guard-nssa-fastvc-gate" 480 360,
      routed_shell_node check_vault "mneme-vault-hygiene-gate" 480 480,
      {
        id = merge_settled,
        label = "merge-pre-commit-settled",
        x = 760,
        y = 180,
        input_ports = [
          port 200 "hygiene" "string",
          port 201 "vein_fixpoint_rust" "string",
          port 202 "ratchet" "string",
          port 203 "nssa" "string",
          port 204 "vault" "string",
        ],
        output_ports = [
          port 209 "merged" "string",
        ],
      },
    ],
    edges = [
      common.edge (classify * 10 + 1) (route_rust * 10),
      common.edge (classify * 10 + 1) (route_ratchet * 10),
      common.edge (classify * 10 + 1) (route_nssa * 10),
      common.edge (classify * 10 + 1) (route_vault * 10),
      common.edge (route_rust * 10 + 1) (check_vein_rust * 10),
      common.edge (route_ratchet * 10 + 1) (check_ratchet * 10),
      common.edge (route_nssa * 10 + 1) (check_nssa * 10),
      common.edge (route_vault * 10 + 1) (check_vault * 10),
      common.edge (hygiene * 10 + 1) 200,
      common.edge (check_vein_rust * 10 + 1) 201,
      common.edge (check_ratchet * 10 + 1) 202,
      common.edge (check_nssa * 10 + 1) 203,
      common.edge (check_vault * 10 + 1) 204,
    ],
    configs = [
      shell_cfg
        classify
        30
        "lattice pre-commit classify --rule rust=*.rs --rule ratchet=*.rs,docs/ratchet-ledger.json,workflows/*.ncl --rule nssa=*.nssa --rule vault=docs/vault/*.adoc",
      shell_cfg
        hygiene
        30
        "lattice pre-commit hygiene --ban-host-paths --ban-lock-ssh --ban-secrets --check-vault-policy",
      route_cfg route_rust "run_rust" "json_eq:/has_rust=true",
      route_cfg route_ratchet "run_ratchet" "json_eq:/has_ratchet=true",
      route_cfg route_nssa "run_nssa" "json_eq:/has_nssa=true",
      route_cfg route_vault "run_vault" "json_eq:/has_vault=true",
      shell_cfg
        check_vein_rust
        300
        (
          "set -eu\n"
          ++ xtask_dispatch_fn
          ++ "\n"
          ++ m%"
if ! command -v vein >/dev/null 2>&1; then
  echo "pre-commit: vein not found on PATH (required for fixpoint Vein gate)" >&2
  exit 1
fi
vein pre-commit
run_xtask pre-commit-vein-fixpoint
if command -v cargo-octet >/dev/null 2>&1; then
  tmp_dir="$(mktemp -d)"
  trap 'rm -rf "$tmp_dir"' EXIT
  git -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMT -- '*.rs' > "$tmp_dir/rs_files"
  checked=0
  while IFS= read -r rel; do
    [ -n "$rel" ] || continue
    blob="$tmp_dir/blob.rs"
    git show ":$rel" > "$blob"
    cargo-octet guard "$rel" --stdin --fail-on-errors < "$blob"
    checked=$((checked + 1))
  done < "$tmp_dir/rs_files"
  echo "octet-guard: PASS ($checked staged .rs file(s))"
fi
run_xtask check-admission-binding
"%
        ),
      shell_cfg
        check_ratchet
        120
        (
          "set -eu\n"
          ++ xtask_dispatch_fn
          ++ "\nrun_xtask ratchet-scorecard --check-monotonic-against HEAD\n"
        ),
      shell_cfg
        check_nssa
        120
        m%"
set -eu
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT
git -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMR -- '*.nssa' > "$tmp_dir/nssa_files"
if [ ! -s "$tmp_dir/nssa_files" ]; then
  echo "guard-nssa: 0 staged .nssa files"
  exit 0
fi
NOBLE_BIN=""
if [ -n "${CARGO_TARGET_DIR:-}" ] && [ -x "${CARGO_TARGET_DIR}/debug/noble" ]; then
  NOBLE_BIN="${CARGO_TARGET_DIR}/debug/noble"
elif [ -x "./target/debug/noble" ]; then
  NOBLE_BIN="./target/debug/noble"
fi
while IFS= read -r rel; do
  [ -n "$rel" ] || continue
  if [ -n "$NOBLE_BIN" ]; then
    "$NOBLE_BIN" guard-nssa --fastvc "$rel"
  else
    cargo --offline run --quiet -p noble-tools --bin noble -- guard-nssa --fastvc "$rel"
  fi
done < "$tmp_dir/nssa_files"
"%,
      shell_cfg
        check_vault
        60
        (
          "set -eu\n"
          ++ xtask_dispatch_fn
          ++ "\nrun_xtask sync-mneme-vault --check-hygiene-only\n"
        ),
      {
        node_id = merge_settled,
        kind = "merge",
        command = "",
        cwd = [],
        env = [],
        timeout_secs = 60,
        pipe_stdin = false,
        merge_policy = "settled",
        merge_required_inputs = [
          "hygiene",
          "vein_fixpoint_rust",
          "ratchet",
          "nssa",
          "vault",
        ],
      },
    ],
  } | Workflow
)
