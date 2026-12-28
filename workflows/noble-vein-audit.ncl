# Typed Lattice DAG: Noble Vein Proof-Carrying Drift & Architecture Audit
#
# Chains four parallel Vein audit stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   1. `semantic-drift`     : `--find-semantic-drift --fail-on-weaker-drift --sarif`
#                             (+ `--respect-kiln-claims`, optional `--diff-base` & `--emit-mneme`
#                             on `vein 9841e63+`; falls back to `--find-algo-equiv` on legacy pin
#                             unless `VEIN_REQUIRE_HEAD=1`)
#   2. `schema-drift`       : `--check-schema-drift --fail-on-schema-drift` across TCB crates + tools
#                             (+ 5-SDK Rust/C/Python/TypeScript/Go cross-language schema-drift audit
#                             when `vein` supports `nssa,c,go`)
#   3. `rust-nickel-drift`  : `--check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift
#                             --emit-lean-certs` (+ `--verify-triple-kernel` strict 8 MiB `nanoda_bin`
#                             + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` when
#                             supported by `vein`, plus optional standalone `VEIN_TRIPLE_KERNEL_TARGETS`)
#   4. `arch-audit`         : `--audit-arch` FCIS pure-core carving & dependency coupling audit
#
# Validate:
#   nickel typecheck workflows/noble-vein-audit.ncl
#   lattice import workflows/noble-vein-audit.ncl
# Run:
#   lattice run noble-vein-audit --allow-local-effects --env VEIN_BIN="vein"
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "NOBLE_REPO_ROOT", value = "." },
  { key = "VEIN_CONFIG", value = ".vein.toml" },
  { key = "VEIN_AUDIT_OUT", value = "target/vein-audit" },
  { key = "VEIN_REQUIRE_HEAD", value = "0" },
  { key = "VEIN_DIFF_BASE", value = "" },
  { key = "VEIN_MNEME_OUT", value = "" },
  { key = "VEIN_FAIL_ON_SDK_DRIFT", value = "0" },
  { key = "VEIN_TRIPLE_KERNEL_TARGETS", value = "" },
  {
    key = "TCB_CRATES",
    value = "crates/noble-pcc-elf-core crates/noble-pcc-core crates/noble-verify-core crates/noble-witness-check crates/noble-ssa-ast crates/noble-pcc",
  },
  {
    key = "TOOL_CRATES",
    value = "tools/noble-execd tools/noble-human-signer tools/noble-iroh-store tools/noble-pack",
  },
  {
    key = "SDK_PATHS",
    value = "crates/noble-verify-core tools/noble-pack/include examples/sdk-bun examples/sdk-go",
  },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id audit_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-vein-audit",
      description = "Fail-closed Vein semantic drift, cross-language schema drift, Rust<->Nickel contract drift, and FCIS architecture audit across Noble TCB crates and standalone tools.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-17T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "semantic-drift" 0 0 0,
      shared.shell_node 1 "schema-drift" 0 1 4,
      shared.shell_node 2 "rust-nickel-drift" 0 2 8,
      shared.shell_node 3 "arch-audit" 0 3 12,
      shared.merge_node
        4
        "collect-audits"
        1
        1
        [
          shared.port 20 "semantic_drift" "any",
          shared.port 21 "schema_drift" "any",
          shared.port 22 "rust_nickel_drift" "any",
          shared.port 23 "arch_audit" "any",
        ]
        24,
      shared.shell_node 5 "evaluate-audit-gate" 2 1 30,
      shared.condition_node 6 "audit-gate" 3 1 40 41 42,
      shared.shell_node 7 "audit-pass" 4 0 50,
      shared.shell_node 8 "audit-fail" 4 2 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 9 22,
      shared.edge 13 23,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Semantic drift (`vein 9841e63+`) or algorithmic equivalence probe.
      run_stage 0 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_AUDIT_OUT"
        HELP="$("$VEIN_BIN" --help 2>&1 || true)"
        if printf '%s\n' "$HELP" | grep -Fq -- "--find-semantic-drift"; then
          EXTRA_ARGS=""
          if printf '%s\n' "$HELP" | grep -Fq -- "--respect-kiln-claims"; then
            EXTRA_ARGS="$EXTRA_ARGS --respect-kiln-claims"
          fi
          if [ -n "${VEIN_DIFF_BASE:-}" ] && printf '%s\n' "$HELP" | grep -Fq -- "--diff-base"; then
            EXTRA_ARGS="$EXTRA_ARGS --diff-base $VEIN_DIFF_BASE"
          fi
          if [ -n "${VEIN_MNEME_OUT:-}" ] && printf '%s\n' "$HELP" | grep -Fq -- "--emit-mneme"; then
            EXTRA_ARGS="$EXTRA_ARGS --emit-mneme $VEIN_MNEME_OUT"
          fi
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --find-semantic-drift --fail-on-weaker-drift --sarif $EXTRA_ARGS $TCB_CRATES $TOOL_CRATES > "$VEIN_AUDIT_OUT/semantic-drift.sarif"
        else
          if [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
            echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks --find-semantic-drift" >&2
            exit 2
          fi
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --json --find-algo-equiv $TCB_CRATES > "$VEIN_AUDIT_OUT/algo-equiv.json"
        fi
        printf 'semantic-drift-ok\n'
      "%,

      # Stage 1: Cross-language schema drift gate (fail-closed on any drifted TCB/tool schema group,
      # plus 5-SDK Rust/C/Python/TypeScript/Go schema-drift report when `vein` supports `nssa,c,go`).
      run_stage 1 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_AUDIT_OUT"
        HELP="$("$VEIN_BIN" --help 2>&1 || true)"
        # shellcheck disable=SC2086
        "$VEIN_BIN" --config "$VEIN_CONFIG" --exclude "**/*_bench.c" --json --check-schema-drift --fail-on-schema-drift $TCB_CRATES $TOOL_CRATES > "$VEIN_AUDIT_OUT/schema-drift.json"
        if printf '%s\n' "$HELP" | grep -Fq -- "nssa, c, go"; then
          SDK_FAIL_FLAG=""
          if [ "${VEIN_FAIL_ON_SDK_DRIFT:-0}" = "1" ]; then
            SDK_FAIL_FLAG="--fail-on-schema-drift"
          fi
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --json --check-schema-drift $SDK_FAIL_FLAG $SDK_PATHS > "$VEIN_AUDIT_OUT/schema-drift-5sdk.json"
        elif [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
          echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks nssa, c, go frontends" >&2
          exit 2
        fi
        printf 'schema-drift-ok\n'
      "%,

      # Stage 2: Rust <-> Nickel contract drift + `--verify-triple-kernel` (strict 8 MiB `nanoda_bin`
      # + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`), or Nickel seam scan on legacy pin.
      run_stage 2 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_AUDIT_OUT"
        HELP="$("$VEIN_BIN" --help 2>&1 || true)"
        if printf '%s\n' "$HELP" | grep -Fq -- "--check-rust-nickel-drift"; then
          EXTRA_ARGS=""
          if printf '%s\n' "$HELP" | grep -Fq -- "--respect-kiln-claims"; then
            EXTRA_ARGS="$EXTRA_ARGS --respect-kiln-claims"
          fi
          if [ -n "${VEIN_DIFF_BASE:-}" ] && printf '%s\n' "$HELP" | grep -Fq -- "--diff-base"; then
            EXTRA_ARGS="$EXTRA_ARGS --diff-base $VEIN_DIFF_BASE"
          fi
          if printf '%s\n' "$HELP" | grep -Fq -- "--verify-triple-kernel"; then
            EXTRA_ARGS="$EXTRA_ARGS --verify-triple-kernel"
          elif [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
            echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks --verify-triple-kernel" >&2
            exit 2
          fi
          # shellcheck disable=SC2086
          "$VEIN_BIN" --config "$VEIN_CONFIG" --check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift --emit-lean-certs "$VEIN_AUDIT_OUT/RustNickelEquivCerts.lean" --json $EXTRA_ARGS $TCB_CRATES workflows > "$VEIN_AUDIT_OUT/rust-nickel-drift.json"
          if [ -n "${VEIN_TRIPLE_KERNEL_TARGETS:-}" ] && printf '%s\n' "$HELP" | grep -Fq -- "--verify-triple-kernel"; then
            # shellcheck disable=SC2086
            "$VEIN_BIN" --verify-triple-kernel --json $VEIN_TRIPLE_KERNEL_TARGETS > "$VEIN_AUDIT_OUT/triple-kernel-audit.json"
          fi
        else
          if [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
            echo "ERROR: VEIN_REQUIRE_HEAD=1 but $VEIN_BIN lacks --check-rust-nickel-drift" >&2
            exit 2
          fi
          "$VEIN_BIN" --config "$VEIN_CONFIG" --json --lang nickel --include-same-repo workflows > "$VEIN_AUDIT_OUT/nickel-seams.json"
        fi
        printf 'rust-nickel-drift-ok\n'
      "%,

      # Stage 3: FCIS pure-core carving & architectural coupling audit (`--audit-arch`).
      run_stage 3 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        mkdir -p "$VEIN_AUDIT_OUT"
        # shellcheck disable=SC2086
        "$VEIN_BIN" --config "$VEIN_CONFIG" --json --audit-arch $TCB_CRATES $TOOL_CRATES > "$VEIN_AUDIT_OUT/arch-audit.json"
        test -s "$VEIN_AUDIT_OUT/arch-audit.json"
        printf 'arch-audit-ok\n'
      "%,

      # Stage 4: Native Lattice Merge collecting all four audit verdicts.
      shared.merge_config 4 ["semantic_drift", "schema_drift", "rust_nickel_drift", "arch_audit"],

      # Stage 5: Fail-closed gate evaluator verifying all 4 stage tokens, whitespace-insensitive
      # JSON validity of all 4 stage artifacts, zero schema drift, and `VEIN_REQUIRE_HEAD=1` compliance.
      run_stage 5 120 true m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        MERGED="$(cat)"
        for tag in semantic-drift-ok schema-drift-ok rust-nickel-drift-ok arch-audit-ok; do
          case "$MERGED" in
            *"$tag"*) ;;
            *) printf '{"verdict":"GATE_FAIL:missing=%s","passed":false}\n' "$tag"; exit 0 ;;
          esac
        done

        validate_json_file() {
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

        check_zero_schema_drift() {
          f="$1"
          if [ ! -s "$f" ]; then
            return 1
          fi
          if command -v jq >/dev/null 2>&1; then
            jq -e '((.report.drifted_groups // .drifted_groups) | type == "number") and ((.report.drifted_groups // .drifted_groups) == 0)' "$f" >/dev/null 2>&1
          elif command -v python3 >/dev/null 2>&1; then
            python3 -c 'import json, sys; d = json.load(open(sys.argv[1], encoding="utf-8")); rep = d.get("report", d); dg = rep.get("drifted_groups"); assert isinstance(dg, int) and dg == 0' "$f" >/dev/null 2>&1
          else
            return 1
          fi
        }

        # Stage 0 artifact check (`semantic-drift.sarif` required under VEIN_REQUIRE_HEAD=1, else `algo-equiv.json` allowed)
        if [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
          if ! validate_json_file "$VEIN_AUDIT_OUT/semantic-drift.sarif"; then
            printf '{"verdict":"GATE_FAIL:require_head_missing_semantic_drift_sarif","passed":false}\n'
            exit 0
          fi
        else
          if ! validate_json_file "$VEIN_AUDIT_OUT/semantic-drift.sarif" && ! validate_json_file "$VEIN_AUDIT_OUT/algo-equiv.json"; then
            printf '{"verdict":"GATE_FAIL:missing_or_invalid_stage0_artifact","passed":false}\n'
            exit 0
          fi
        fi

        # Stage 1 artifact check (`schema-drift.json` valid JSON with drifted_groups == 0; plus 5-SDK under VEIN_REQUIRE_HEAD=1)
        if ! check_zero_schema_drift "$VEIN_AUDIT_OUT/schema-drift.json"; then
          printf '{"verdict":"GATE_FAIL:schema_drift_nonzero_or_invalid_json","passed":false}\n'
          exit 0
        fi
        if [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
          if ! validate_json_file "$VEIN_AUDIT_OUT/schema-drift-5sdk.json"; then
            printf '{"verdict":"GATE_FAIL:require_head_missing_schema_drift_5sdk","passed":false}\n'
            exit 0
          fi
          if [ "${VEIN_FAIL_ON_SDK_DRIFT:-0}" = "1" ] && ! check_zero_schema_drift "$VEIN_AUDIT_OUT/schema-drift-5sdk.json"; then
            printf '{"verdict":"GATE_FAIL:sdk_schema_drift_nonzero","passed":false}\n'
            exit 0
          fi
        fi

        # Stage 2 artifact check (`rust-nickel-drift.json` required under VEIN_REQUIRE_HEAD=1, else `nickel-seams.json` allowed)
        if [ "${VEIN_REQUIRE_HEAD:-0}" = "1" ]; then
          if ! validate_json_file "$VEIN_AUDIT_OUT/rust-nickel-drift.json"; then
            printf '{"verdict":"GATE_FAIL:require_head_missing_rust_nickel_drift","passed":false}\n'
            exit 0
          fi
        else
          if ! validate_json_file "$VEIN_AUDIT_OUT/rust-nickel-drift.json" && ! validate_json_file "$VEIN_AUDIT_OUT/nickel-seams.json"; then
            printf '{"verdict":"GATE_FAIL:missing_or_invalid_stage2_artifact","passed":false}\n'
            exit 0
          fi
        fi

        # Stage 3 artifact check (`arch-audit.json` valid JSON)
        if ! validate_json_file "$VEIN_AUDIT_OUT/arch-audit.json"; then
          printf '{"verdict":"GATE_FAIL:missing_or_invalid_arch_audit","passed":false}\n'
          exit 0
        fi

        printf '{"verdict":"GATE_PASS","passed":true}\n'
      "%,

      # Stage 6: Native Lattice Condition branching on GATE_PASS vs GATE_FAIL.
      shared.condition_config 6 shared.fail_closed_branches,

      # Stage 7: Success terminal node.
      run_stage 7 60 true "echo 'noble-vein-audit passed'",

      # Stage 8: Fail-closed terminal node.
      run_stage 8 60 true "echo 'noble-vein-audit failed: drift or missing audit evidence' >&2; exit 1",
    ],
  }
) | Workflow
