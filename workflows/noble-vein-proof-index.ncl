# Typed Lattice DAG: Noble Verified Lean 4.35 + Verus Fleet Proof Index
#
# Builds Noble's verified Verus + Lean 4.35 fleet index strictly in an isolated
# `mktemp -d` scratch directory (cleaned up via trap) so that
# `verification/gpu-lower/proofs/` strictly retains `0` stray `.olean` files (Hygiene Gate 5).
#
# DAG topology (native `merge` + `condition` fail-closed gate):
#   0: `rust-verus-index`   -> builds Verus leaf-crate index across `noble-pcc-{elf-,}core`
#   1: `lean-elab-index`    -> builds unified Verus + Lean (+ NSSA `@inv`, C headers, Go SDK)
#                              fleet index (`verified-fleet-index.json`) strictly read-only
#                              against `$LEAN_PROOFS_DIR` (`0` stray `.olean`s)
#   2: `verify-zero-oleans` -> enforces Gate 5 (`0` `.olean` files in `verification/gpu-lower/proofs/`)
#   3: `collect-index`      -> native Lattice `merge`
#   4: `evaluate-index-gate`-> fail-closed completeness (`verus-fleet-index.json` +
#                              `verified-fleet-index.json` JSON validity) + zero-`.olean` evaluator
#   5: `index-gate`         -> native Lattice `condition` (`GATE_PASS` / `GATE_FAIL`)
#   6: `index-pass` / 7: `index-fail`
#
# Validate:
#   nickel typecheck workflows/noble-vein-proof-index.ncl
#   lattice import workflows/noble-vein-proof-index.ncl
# Run:
#   lattice run noble-vein-proof-index --allow-local-effects --env VEIN_BIN="vein"
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let index_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "NOBLE_REPO_ROOT", value = "." },
  { key = "VEIN_CONFIG", value = ".vein.toml" },
  { key = "VEIN_INDEX_OUT", value = "target/vein-proof-index" },
  { key = "VEIN_REQUIRE_HEAD", value = "1" },
  { key = "VERUS_CORES", value = "crates/noble-pcc-elf-core crates/noble-pcc-core" },
  { key = "LEAN_PROOFS_DIR", value = "verification/gpu-lower/proofs" },
  { key = "NSSA_KERNELS_DIR", value = "kernels" },
  { key = "C_HEADERS_DIR", value = "tools/noble-pack/include" },
  { key = "GO_SDK_DIR", value = "examples/sdk-go" },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id index_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-vein-proof-index",
      description = "Isolated Verus + Lean 4.35 fleet proof index builder enforcing zero stray .olean files in verification/gpu-lower/proofs/.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-17T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "rust-verus-index" 0 0 0,
      shared.shell_node 1 "lean-elab-index" 0 1 4,
      shared.shell_node 2 "verify-zero-oleans" 0 2 8,
      shared.merge_node
        3
        "collect-index"
        1
        1
        [
          shared.port 20 "rust_index" "any",
          shared.port 21 "lean_index" "any",
          shared.port 22 "zero_oleans" "any",
        ]
        23,
      shared.shell_node 4 "evaluate-index-gate" 2 1 30,
      shared.condition_node 5 "index-gate" 3 1 40 41 42,
      shared.shell_node 6 "index-pass" 4 0 50,
      shared.shell_node 7 "index-fail" 4 2 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 9 22,
      shared.edge 23 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Build Verus leaf-crate fleet index across `noble-pcc-elf-core` and `noble-pcc-core`.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_INDEX_OUT"
        # shellcheck disable=SC2086
        "$VEIN_BIN" --config "$VEIN_CONFIG" --build-fleet-index "$VEIN_INDEX_OUT/verus-fleet-index.json" $VERUS_CORES
        test -s "$VEIN_INDEX_OUT/verus-fleet-index.json"
        printf 'rust-index-ok\n'
      "%,

      # Stage 1: Isolated Lean 4.35 + Verus fleet indexing strictly under a fresh `mktemp -d` scratch dir.
      run_stage 1 1200 false m%%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_INDEX_OUT"
        SCRATCH_DIR="$(mktemp -d)"
        trap 'rm -rf "$SCRATCH_DIR"' EXIT
        rm -f "$VEIN_INDEX_OUT/verified-fleet-index.json"
        HELP="$("$VEIN_BIN" --help 2>&1 || true)"
        if printf '%s\n' "$HELP" | grep -Fq -- "nssa, c, go"; then
          # Build unified Verus + Lean + NSSA (`@inv` templates) + C + Go fleet index strictly
          # reading `$LEAN_PROOFS_DIR` read-only (`0` stray `.olean`s).
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --lang all --blocks --build-fleet-index "$SCRATCH_DIR/verified-fleet-index.json" $VERUS_CORES "$LEAN_PROOFS_DIR" "$NSSA_KERNELS_DIR" "$C_HEADERS_DIR" "$GO_SDK_DIR"
          mv "$SCRATCH_DIR/verified-fleet-index.json" "$VEIN_INDEX_OUT/verified-fleet-index.json"
        elif printf '%s\n' "$HELP" | grep -Fq -- "--lang" && printf '%s\n' "$HELP" | grep -Fq -- "lean"; then
          if [ "${VEIN_REQUIRE_HEAD:-1}" = "1" ]; then
            echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks nssa, c, go frontends" >&2
            exit 2
          fi
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --lang rust,lean --build-fleet-index "$SCRATCH_DIR/verified-fleet-index.json" $VERUS_CORES "$LEAN_PROOFS_DIR"
          mv "$SCRATCH_DIR/verified-fleet-index.json" "$VEIN_INDEX_OUT/verified-fleet-index.json"
        else
          if [ "${VEIN_REQUIRE_HEAD:-1}" = "1" ]; then
            echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks Lean fleet-index support" >&2
            exit 2
          fi
          echo "ERROR: $VEIN_BIN lacks Lean fleet-index support; cannot produce verified-fleet-index.json" >&2
          exit 2
        fi
        test -s "$VEIN_INDEX_OUT/verified-fleet-index.json"
        printf 'lean-index-ok\n'
      "%%,

      # Stage 2: Gate 5 invariant — strictly zero `.olean` files inside `verification/gpu-lower/proofs/`.
      run_stage 2 120 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        OLEAN_COUNT="$(find "$LEAN_PROOFS_DIR" -type f -name '*.olean' | wc -l | tr -d ' ')"
        if [ "$OLEAN_COUNT" -ne 0 ]; then
          echo "ERROR: found $OLEAN_COUNT stray .olean file(s) in $LEAN_PROOFS_DIR" >&2
          exit 1
        fi
        printf 'zero-oleans-ok\n'
      "%,

      # Stage 3: Native Lattice Merge collecting all three index/hygiene verdicts.
      shared.merge_config 3 ["rust_index", "lean_index", "zero_oleans"],

      # Stage 4: Fail-closed gate evaluator verifying all required tokens, non-empty valid JSON
      # artifacts (`verus-fleet-index.json` AND `verified-fleet-index.json`), and zero `.olean`s.
      run_stage 4 120 true m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        MERGED="$(cat)"
        for tag in rust-index-ok lean-index-ok zero-oleans-ok; do
          case "$MERGED" in
            *"$tag"*) ;;
            *) printf '{"verdict":"GATE_FAIL:missing=%s","passed":false}\n' "$tag"; exit 0 ;;
          esac
        done
        OLEAN_COUNT="$(find "$LEAN_PROOFS_DIR" -type f -name '*.olean' | wc -l | tr -d ' ')"
        if [ "$OLEAN_COUNT" -ne 0 ]; then
          printf '{"verdict":"GATE_FAIL:stray_oleans=%s","passed":false}\n' "$OLEAN_COUNT"
          exit 0
        fi
        validate_json() {
          f="$1"
          if [ ! -s "$f" ]; then
            return 1
          fi
          if command -v jq >/dev/null 2>&1; then
            jq -e 'type == "object" or type == "array"' "$f" >/dev/null 2>&1
          elif command -v python3 >/dev/null 2>&1; then
            python3 -c 'import json, sys; v = json.load(open(sys.argv[1], encoding="utf-8")); assert isinstance(v, (dict, list))' "$f" >/dev/null 2>&1
          else
            return 1
          fi
        }
        if ! validate_json "$VEIN_INDEX_OUT/verus-fleet-index.json"; then
          printf '{"verdict":"GATE_FAIL:missing_or_invalid_verus_fleet_index","passed":false}\n'
          exit 0
        fi
        if ! validate_json "$VEIN_INDEX_OUT/verified-fleet-index.json"; then
          printf '{"verdict":"GATE_FAIL:missing_or_invalid_verified_fleet_index","passed":false}\n'
          exit 0
        fi
        printf '{"verdict":"GATE_PASS","passed":true}\n'
      "%,

      # Stage 5: Native Lattice Condition branching on GATE_PASS vs GATE_FAIL.
      shared.condition_config 5 shared.fail_closed_branches,

      # Stage 6: Success terminal node.
      run_stage 6 60 true "echo 'noble-vein-proof-index passed'",

      # Stage 7: Fail-closed terminal node.
      run_stage 7 60 true "echo 'noble-vein-proof-index failed: missing index artifact or stray .olean' >&2; exit 1",
    ],
  }
) | Workflow
