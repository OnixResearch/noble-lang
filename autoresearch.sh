#!/usr/bin/env bash
# Noble Terrane-Inspired Autoresearch Metric Harness (`autoresearch.sh`).
#
# Measures live, ungameable metrics directly from on-disk Lean proofs, Rust TCB
# sources, and live AMD Zen 5 machine-code execution (zero hardcoded constants):
#   - METRIC poly1305_median_ns=<measured>
#   - METRIC noble_pcc_prod_loc=<measured>
#   - METRIC total_optb_rust_tcb_prod_loc=<measured>
#   - METRIC crypto_so_total_text_bytes=<measured>
#   - METRIC canonical_lean_proof_files=<measured>
#
# Run `./autoresearch.checks.sh` alongside this script as the fail-closed
# correctness and TCB anti-cheating gate.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"
export LC_ALL=C

resolve_bin() {
  local name="$1"
  local env_val="${2:-}"
  shift 2
  if [[ -n "$env_val" && -x "$env_val" ]]; then
    printf '%s\n' "$env_val"
    return 0
  fi
  if command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
    return 0
  fi
  local cand
  for cand in "$@"; do
    if [[ -x "$cand" ]]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  echo "ERROR: required binary '$name' not found in PATH or pinned Nix store" >&2
  return 1
}

BUN_BIN="$(resolve_bin bun "${NOBLE_BUN_BIN:-}" \
  /nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun)"
if [[ -n "${NOBLE_CLANG_BIN:-}" && -x "${NOBLE_CLANG_BIN}" ]]; then
  CLANG_BIN="${NOBLE_CLANG_BIN}"
elif [[ -x /nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang ]]; then
  CLANG_BIN="/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang"
else
  CLANG_BIN="$(resolve_bin cc "" /run/current-system/sw/bin/clang)"
fi

PIN_CPU="${NOBLE_RSI_PIN_CPU:-2}"
BENCH_SAMPLES="${NOBLE_AUTORESEARCH_SAMPLES:-61}"
BENCH_ITERS="${NOBLE_AUTORESEARCH_ITERS:-2000}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noble-autoresearch-XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# 1. Measure live Zen 5 Poly1305 latency directly from Lean-extracted machine bytes
export NOBLE_CLANG_BIN="$CLANG_BIN"
BENCH_JSON="$TMP_DIR/poly1305-bench.json"
"$BUN_BIN" tools/noble-rsi-factory/stage3-zen5-bench.mjs \
  --out-dir "$TMP_DIR/rsi" \
  --baseline wave15_poly1305_mac \
  --candidate wave16_poly1305_fast \
  --msg-len 1024 \
  --samples "$BENCH_SAMPLES" \
  --iters "$BENCH_ITERS" \
  --pin-cpu "$PIN_CPU" >/dev/null
cp "$TMP_DIR/rsi/stage3-zen5-bench.json" "$BENCH_JSON"

# 2. Measure live Option B Rust TCB production LOC via scripts/tcb-footprint-report.mjs
TCB_JSON="$TMP_DIR/tcb-footprint.json"
"$BUN_BIN" scripts/tcb-footprint-report.mjs --json > "$TCB_JSON"

# 3. Extract live 9-kernel libnoble_crypto.so PF_X byte total from on-disk Lean proofs
#    and count canonical Lean proof files in verification/gpu-lower/proofs/*.lean
METRICS_OUT="$("$BUN_BIN" -e '
  import fs from "node:fs";
  import path from "node:path";
  import { KERNEL_SPECS, extractLeanChunks } from "./tools/noble-crypto-so/build-so.mjs";

  const bench = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
  const tcb = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));

  if (!bench.passed || !bench.pareto) {
    console.error("FAIL: Poly1305 Zen 5 benchmark failed Pareto check");
    process.exit(1);
  }

  let cryptoSoTextBytes = 0;
  for (const spec of KERNEL_SPECS) {
    const bytes = extractLeanChunks(path.resolve(spec.leanPath), spec.defName);
    cryptoSoTextBytes += bytes.length;
  }

  const proofsDir = path.resolve("verification/gpu-lower/proofs");
  const canonicalLeanFiles = fs
    .readdirSync(proofsDir)
    .filter((f) => f.endsWith(".lean"))
    .length;

  const noblePccProdLoc = tcb.option_b_receipt_dependencies.rust_crates.noble_pcc.prod_loc;
  const totalOptbRustTcbProdLoc =
    tcb.option_b_receipt_dependencies.totals.option_b_rust_tcb_with_ssa_subset_prod_loc;

  console.log(`# Noble Autoresearch Live Measurements (Zen 5 CPU ${bench.bench.pinned_cpu}, 1024B Poly1305)`);
  console.log(`#   Wave 15 baseline: ${bench.pareto.baseline_median_ns} ns median / ${bench.pareto.baseline_p10_ns} ns p10 (${bench.pareto.baseline_size_bytes} B, ${bench.pareto.baseline_stack_bytes} B stack)`);
  console.log(`#   Wave 16 fast:     ${bench.pareto.candidate_median_ns} ns median / ${bench.pareto.candidate_p10_ns} ns p10 (${bench.pareto.candidate_size_bytes} B, ${bench.pareto.candidate_stack_bytes} B stack, ${bench.pareto.speedup_x.toFixed(2)}x speedup)`);
  console.log(`METRIC poly1305_median_ns=${bench.pareto.candidate_median_ns}`);
  console.log(`METRIC noble_pcc_prod_loc=${noblePccProdLoc}`);
  console.log(`METRIC total_optb_rust_tcb_prod_loc=${totalOptbRustTcbProdLoc}`);
  console.log(`METRIC crypto_so_total_text_bytes=${cryptoSoTextBytes}`);
  console.log(`METRIC canonical_lean_proof_files=${canonicalLeanFiles}`);
' "$BENCH_JSON" "$TCB_JSON")"

printf '%s\n' "$METRICS_OUT"
