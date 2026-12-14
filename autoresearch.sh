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

resolve_rust_bin() {
  local name="$1"
  local env_val="${2:-}"
  if [[ -n "$env_val" && -x "$env_val" ]]; then
    printf '%s\n' "$env_val"
    return 0
  fi
  local cand
  for cand in \
    "$ROOT/target/release/$name" \
    "$ROOT/target/debug/$name" \
    "${CARGO_TARGET_DIR:-}/release/$name" \
    "${HOME}/.cargo-target/release/$name"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  if command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
    return 0
  fi
  echo "ERROR: required Rust binary '$name' not found (build with cargo build --release)" >&2
  return 1
}

CI_GATES_BIN="$(resolve_rust_bin noble-ci-gates "${NOBLE_CI_GATES_BIN:-}")"
TOOLS_BIN="$(resolve_rust_bin noble-tools "${NOBLE_TOOLS_BIN:-}")"
WF_TOOLS_BIN="$(resolve_rust_bin noble-workflow-tools "${NOBLE_WORKFLOW_TOOLS_BIN:-}")"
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
"$WF_TOOLS_BIN" rsi-factory stage3-zen5-bench \
  --out-dir "$TMP_DIR/rsi" \
  --baseline wave15_poly1305_mac \
  --candidate wave16_poly1305_fast \
  --msg-len 1024 \
  --samples "$BENCH_SAMPLES" \
  --iters "$BENCH_ITERS" \
  --pin-cpu "$PIN_CPU" >/dev/null
cp "$TMP_DIR/rsi/stage3-zen5-bench.json" "$BENCH_JSON"

# 2. Measure live Option B Rust TCB production LOC via `noble-ci-gates tcb-footprint-report`
TCB_JSON="$TMP_DIR/tcb-footprint.json"
"$CI_GATES_BIN" tcb-footprint-report --json > "$TCB_JSON"

# 3. Extract live libnoble_crypto.so PF_X byte total via `noble-tools crypto-so inspect-chunks`
#    and count canonical Lean proof files in verification/gpu-lower/proofs/*.lean
CHUNKS_JSON="$TMP_DIR/crypto-so-chunks.json"
"$TOOLS_BIN" crypto-so inspect-chunks > "$CHUNKS_JSON"

python3 - "$BENCH_JSON" "$TCB_JSON" "$CHUNKS_JSON" <<'PY'
import json, os, sys

bench = json.load(open(sys.argv[1], "r", encoding="utf-8"))
tcb = json.load(open(sys.argv[2], "r", encoding="utf-8"))
chunks = json.load(open(sys.argv[3], "r", encoding="utf-8"))

if not bench.get("passed") or not bench.get("pareto"):
    sys.stderr.write("FAIL: Poly1305 Zen 5 benchmark failed Pareto check\n")
    sys.exit(1)

crypto_so_text_bytes = sum(int(k["bytes"]) for k in chunks.get("kernels", []))
canonical_lean_files = sum(
    1 for f in os.listdir("verification/gpu-lower/proofs") if f.endswith(".lean")
)

optb = tcb["option_b_receipt_dependencies"]
noble_pcc_prod_loc = optb["rust_crates"]["noble_pcc"]["prod_loc"]
total_optb_rust_tcb_prod_loc = optb["totals"]["option_b_live_rust_tcb_prod_loc"]

p = bench["pareto"]
print(f"# Noble Autoresearch Live Measurements (Zen 5 CPU {bench['bench']['pinned_cpu']}, 1024B Poly1305)")
print(f"#   Wave 15 baseline: {p['baseline_median_ns']} ns median / {p['baseline_p10_ns']} ns p10 ({p['baseline_size_bytes']} B, {p['baseline_stack_bytes']} B stack)")
print(f"#   Wave 16 fast:     {p['candidate_median_ns']} ns median / {p['candidate_p10_ns']} ns p10 ({p['candidate_size_bytes']} B, {p['candidate_stack_bytes']} B stack, {p['speedup_x']:.2f}x speedup)")
print(f"METRIC poly1305_median_ns={p['candidate_median_ns']}")
print(f"METRIC noble_pcc_prod_loc={noble_pcc_prod_loc}")
print(f"METRIC total_optb_rust_tcb_prod_loc={total_optb_rust_tcb_prod_loc}")
print(f"METRIC crypto_so_total_text_bytes={crypto_so_text_bytes}")
print(f"METRIC canonical_lean_proof_files={canonical_lean_files}")
PY
