# OnixResearch/noble-lang unified diff-routed concurrent pre-commit DAG (Lattice).
#
# Auto-discovered and executed by `lattice pre-commit --fix` (the sole hook installed in
# `.git/hooks/pre-commit` via `cargo xtask install-hooks`). Consolidates every Noble
# pre-commit gate into one typed Lattice Nickel DAG:
#   - In-process `lattice pre-commit hygiene` (host paths, lockfile SSH, secrets, vault policy)
#   - In-process `lattice pre-commit classify` diff-routing:
#       * `*.rs`, `.vein.toml`                                     -> `vein pre-commit` + `--apply-only` fixpoint
#                                                                     Vein (`xtask pre-commit-vein-fixpoint --apply-only`)
#                                                                     + fail-closed `cargo-octet guard` + staged-worktree
#                                                                     `vein-staged-scorecard-gate` (`--check` + scorecard)
#       * `*.rs`, `Cargo.toml`, `:/Cargo.toml`, all 10 Gate 17
#         non-Rust exts (`*.c/.h/.cc/.cpp/.hpp/.py/.ts/.js/.mjs/.go`)
#         + `*.S/.s/.asm`                                          -> Gate 17 (`check-admission-binding`,
#                                                                     staged shadow worktree)
#       * `*.rs`, `docs/ratchet-ledger.json`, `workflows/:.ncl`,
#         `tools/`, `scripts/`, `Cargo.toml`, `:/Cargo.toml`,
#         `*.mjs/.sh/.py`                                          -> Gate 22 monotonic ratchet
#                                                                     (`ratchet-scorecard --check-monotonic-against HEAD`,
#                                                                     staged shadow worktree)
#       * `*.nssa`                                                 -> shift-left `noble guard-nssa --stdin --fastvc`
#                                                                     (exact staged blob, staged shadow worktree)
#       * `docs/vault/:.adoc`                                      -> Mneme vault hygiene check
#                                                                     (staged shadow worktree)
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

let shell_cfg = fun nid env_vars timeout cmd =>
  common.shell_config nid env_vars timeout false cmd
in

let staged_worktree_env = [
  { key = "LATTICE_STAGED_WORKTREE", value = "1" },
] in

let route_cfg = fun nid branch_label pred =>
  common.condition_config nid [
    { label = branch_label, predicate = pred },
  ]
in

let classify = 1 in
let hygiene = 2 in
let route_rust = 3 in
let route_admission = 4 in
let route_ratchet = 5 in
let route_nssa = 6 in
let route_vault = 7 in
let check_vein_rust = 10 in
let check_admission = 11 in
let check_ratchet = 12 in
let check_nssa = 13 in
let check_vault = 14 in
let check_vein_staged = 15 in
let merge_settled = 20 in

(
  {
    meta = {
      name = "noble-pre-commit",
      description = "Unified diff-routed concurrent Lattice pre-commit DAG for OnixResearch/noble-lang: hygiene shield, vein pre-commit + scoped fixpoint Vein convergence/scorecard + fail-closed Octet guard, staged-worktree Gate 17 admission binding, staged-worktree Gate 22 monotonic ratchet, staged-blob .nssa FastVC guard, and staged-worktree Mneme vault hygiene.",
      created = "2026-12-29T00:00:00Z",
      modified = "2026-12-29T00:00:00Z",
    },
    nodes = [
      root_shell_node classify "classify-staged" 0 180,
      root_shell_node hygiene "hygiene-shield" 0 0,
      route_node route_rust "route-rust" 220 120 "run_rust",
      route_node route_admission "route-admission" 220 220 "run_admission",
      route_node route_ratchet "route-ratchet" 220 320 "run_ratchet",
      route_node route_nssa "route-nssa" 220 420 "run_nssa",
      route_node route_vault "route-vault" 220 520 "run_vault",
      routed_shell_node check_vein_rust "vein-fixpoint-and-rust-gates" 480 80,
      routed_shell_node check_vein_staged "vein-staged-scorecard-gate" 480 160,
      routed_shell_node check_admission "admission-binding-gate" 480 240,
      routed_shell_node check_ratchet "ratchet-monotonic-gate" 480 320,
      routed_shell_node check_nssa "guard-nssa-fastvc-gate" 480 420,
      routed_shell_node check_vault "mneme-vault-hygiene-gate" 480 520,
      {
        id = merge_settled,
        label = "merge-pre-commit-settled",
        x = 760,
        y = 220,
        input_ports = [
          port 200 "hygiene" "string",
          port 201 "vein_fixpoint_rust" "string",
          port 202 "admission" "string",
          port 203 "ratchet" "string",
          port 204 "nssa" "string",
          port 205 "vault" "string",
          port 206 "vein_staged_scorecard" "string",
        ],
        output_ports = [
          port 209 "merged" "string",
        ],
      },
    ],
    edges = [
      common.edge (classify * 10 + 1) (route_rust * 10),
      common.edge (classify * 10 + 1) (route_admission * 10),
      common.edge (classify * 10 + 1) (route_ratchet * 10),
      common.edge (classify * 10 + 1) (route_nssa * 10),
      common.edge (classify * 10 + 1) (route_vault * 10),
      common.edge (route_rust * 10 + 1) (check_vein_rust * 10),
      common.edge (route_rust * 10 + 1) (check_vein_staged * 10),
      common.edge (route_admission * 10 + 1) (check_admission * 10),
      common.edge (route_ratchet * 10 + 1) (check_ratchet * 10),
      common.edge (route_nssa * 10 + 1) (check_nssa * 10),
      common.edge (route_vault * 10 + 1) (check_vault * 10),
      common.edge (hygiene * 10 + 1) 200,
      common.edge (check_vein_rust * 10 + 1) 201,
      common.edge (check_admission * 10 + 1) 202,
      common.edge (check_ratchet * 10 + 1) 203,
      common.edge (check_nssa * 10 + 1) 204,
      common.edge (check_vault * 10 + 1) 205,
      common.edge (check_vein_staged * 10 + 1) 206,
    ],
    configs = [
      shell_cfg
        classify
        []
        30
        "lattice pre-commit classify --rule rust=*.rs,.vein.toml --rule admission=*.rs,Cargo.toml,:/Cargo.toml,*.c,*.h,*.cc,*.cpp,*.hpp,*.py,*.ts,*.js,*.mjs,*.go,*.S,*.s,*.asm --rule ratchet=*.rs,docs/ratchet-ledger.json,workflows/:.ncl,tools/,scripts/,Cargo.toml,:/Cargo.toml,*.mjs,*.sh,*.py --rule nssa=*.nssa --rule vault=docs/vault/:.adoc",
      shell_cfg
        hygiene
        []
        30
        "lattice pre-commit hygiene --ban-host-paths --ban-lock-ssh --ban-secrets --check-vault-policy",
      route_cfg route_rust "run_rust" "json_eq:/has_rust=true",
      route_cfg route_admission "run_admission" "json_eq:/has_admission=true",
      route_cfg route_ratchet "run_ratchet" "json_eq:/has_ratchet=true",
      route_cfg route_nssa "run_nssa" "json_eq:/has_nssa=true",
      route_cfg route_vault "run_vault" "json_eq:/has_vault=true",
      shell_cfg
        check_vein_rust
        []
        300
        m%"
set -eu
if ! command -v vein >/dev/null 2>&1; then
  echo "pre-commit: vein not found on PATH (required for fixpoint Vein gate)" >&2
  exit 1
fi
if ! command -v cargo-octet >/dev/null 2>&1; then
  echo "pre-commit: cargo-octet not found on PATH" >&2
  exit 1
fi
vein pre-commit
cargo --offline run --quiet -p xtask -- pre-commit-vein-fixpoint --apply-only
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT
export NOBLE_OCTET_TMP="$tmp_dir"
git -c core.quotepath=false -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMT -z -- '*.rs' > "$tmp_dir/rs_files.nul"
if [ -s "$tmp_dir/rs_files.nul" ]; then
  xargs -0 -r -n 1 sh -eu -c '
    rel="$1"
    blob="$NOBLE_OCTET_TMP/blob.rs"
    git show ":$rel" > "$blob"
    case "$rel" in
      -*) target="./$rel" ;;
      *) target="$rel" ;;
    esac
    cargo-octet guard "$target" --stdin --fail-on-errors < "$blob"
  ' _ < "$tmp_dir/rs_files.nul"
fi
echo "octet-guard: PASS"
"%,
      shell_cfg
        check_vein_staged
        staged_worktree_env
        300
        m%"
set -eu
if ! command -v vein >/dev/null 2>&1; then
  echo "pre-commit: vein not found on PATH (required for staged Vein scorecard gate)" >&2
  exit 1
fi
cargo --offline run --quiet -p xtask -- pre-commit-vein-fixpoint --check
"%,
      shell_cfg
        check_admission
        staged_worktree_env
        120
        m%"
set -eu
cargo --offline run --quiet -p xtask -- check-admission-binding
"%,
      shell_cfg
        check_ratchet
        staged_worktree_env
        120
        m%"
set -eu
cargo --offline run --quiet -p xtask -- ratchet-scorecard --check-monotonic-against HEAD
"%,
      shell_cfg
        check_nssa
        staged_worktree_env
        120
        m%"
set -eu
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT
export NOBLE_NSSA_TMP="$tmp_dir"
git -c core.quotepath=false -c diff.renames=false diff --cached --name-only --no-renames --diff-filter=ACMT -z -- '*.nssa' > "$tmp_dir/nssa_files.nul"
if [ ! -s "$tmp_dir/nssa_files.nul" ]; then
  echo "guard-nssa: 0 staged .nssa files"
  exit 0
fi
xargs -0 -r -n 1 sh -eu -c '
  rel="$1"
  blob="$NOBLE_NSSA_TMP/blob.nssa"
  git show ":$rel" > "$blob"
  cargo --offline run --quiet -p noble-tools --bin noble -- guard-nssa --stdin --file "$rel" --fastvc < "$blob"
' _ < "$tmp_dir/nssa_files.nul"
"%,
      shell_cfg
        check_vault
        staged_worktree_env
        60
        m%"
set -eu
cargo --offline run --quiet -p xtask -- sync-mneme-vault --check-hygiene-only
"%,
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
          "admission",
          "ratchet",
          "nssa",
          "vault",
          "vein_staged_scorecard",
        ],
      },
    ],
  } | Workflow
)
