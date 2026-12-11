#!/usr/bin/env bash
# Reproducible Live AMD Zen 5 PROT_NONE Guard-Page + Poisoned-Stack + Callee-Saved-Canary
# Silicon Parity Runner for all 9 CNSA 2.0 pure-.nssa PQC kernels (18 SW + regalloc binaries).
#
# Usage:
#   tools/pqc-silicon-harness/run-all.sh [--noble-lower <PATH>] [--cc <CC>] [--build-dir <DIR>]
set -euo pipefail

HARNESS_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$HARNESS_DIR/../.." && pwd)"

NOBLE_LOWER=""
CC_BIN="${CC:-}"
BUILD_DIR=""
CLEANUP_BUILD_DIR=0

while [ $# -gt 0 ]; do
  case "$1" in
    --noble-lower)
      NOBLE_LOWER="${2:?--noble-lower requires a path}"
      shift 2
      ;;
    --cc)
      CC_BIN="${2:?--cc requires a compiler path}"
      shift 2
      ;;
    --build-dir)
      BUILD_DIR="${2:?--build-dir requires a directory path}"
      shift 2
      ;;
    -h|--help)
      echo "Usage: $0 [--noble-lower <PATH>] [--cc <CC>] [--build-dir <DIR>]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [ -z "$NOBLE_LOWER" ]; then
  if [ -x "$REPO_ROOT/target/release/noble-lower" ]; then
    NOBLE_LOWER="$REPO_ROOT/target/release/noble-lower"
  elif command -v noble-lower >/dev/null 2>&1; then
    NOBLE_LOWER="$(command -v noble-lower)"
  else
    echo "ERROR: noble-lower not found; pass --noble-lower <PATH> or build target/release/noble-lower" >&2
    exit 1
  fi
fi

if [ -z "$CC_BIN" ]; then
  if command -v clang >/dev/null 2>&1; then
    CC_BIN="$(command -v clang)"
  elif command -v cc >/dev/null 2>&1; then
    CC_BIN="$(command -v cc)"
  else
    echo "ERROR: C compiler not found; set CC or pass --cc <CC>" >&2
    exit 1
  fi
fi

if [ -z "$BUILD_DIR" ]; then
  BUILD_DIR="$(mktemp -d "${TMPDIR:-/var/tmp}/noble-pqc-silicon.XXXXXX")"
  CLEANUP_BUILD_DIR=1
else
  mkdir -p "$BUILD_DIR"
fi

cleanup() {
  if [ "$CLEANUP_BUILD_DIR" -eq 1 ] && [ -n "$BUILD_DIR" ]; then
    rm -rf "$BUILD_DIR"
  fi
}
trap cleanup EXIT

KERNELS=(
  keccak_f1600
  lms_verify
  lms_ct_root_eq
  mlkem1024_ntt
  mlkem1024_poly
  mlkem1024_ct_select
  ml_dsa87_ntt
  ml_dsa87_poly
  ml_dsa87_verify_gate
  mlkem1024_acvp_codec
  mldsa87_acvp_codec
  blake3_streaming_tree
)

echo "[pqc-silicon] Compiling ${#KERNELS[@]} pure .nssa kernels (SW + regalloc = 24 x86-64 ELF64 .so)..."
for k in "${KERNELS[@]}"; do
  "$NOBLE_LOWER" compile-store-world \
    --ssa "$REPO_ROOT/kernels/crypto/${k}.nssa" \
    --out-elf "$BUILD_DIR/${k}_sw.so" \
    --out-bin "$BUILD_DIR/${k}_sw.bin" \
    --out-json "$BUILD_DIR/${k}_sw.json" >/dev/null
  "$NOBLE_LOWER" compile-store-world-regalloc \
    --ssa "$REPO_ROOT/kernels/crypto/${k}.nssa" \
    --out-elf "$BUILD_DIR/${k}_ra.so" \
    --out-bin "$BUILD_DIR/${k}_ra.bin" \
    --out-json "$BUILD_DIR/${k}_ra.json" >/dev/null
done

echo "[pqc-silicon] Building PROT_NONE + poisoned-stack silicon harnesses with $CC_BIN..."
"$CC_BIN" -O2 -Wall -Wextra -shared -fPIC -o "$BUILD_DIR/libzen5_guard.so" "$HARNESS_DIR/zen5_guard.c" -ldl
"$CC_BIN" -O2 -Wall -Wextra -o "$BUILD_DIR/mlkem1024_parity" "$HARNESS_DIR/mlkem1024_parity.c" -ldl
"$CC_BIN" -O2 -Wall -Wextra -o "$BUILD_DIR/mldsa87_parity" "$HARNESS_DIR/mldsa87_parity.c" -ldl
"$CC_BIN" -O2 -Wall -Wextra -o "$BUILD_DIR/acvp_streaming_parity" "$HARNESS_DIR/acvp_streaming_parity.c" -ldl

echo "[pqc-silicon] Running Track 1 (FIPS 202 Keccak/SHA-3/SHAKE256 + SP 800-208 LMS)..."
T1_JSON="$(python3 "$HARNESS_DIR/keccak_lms_parity.py" --build-dir "$BUILD_DIR")"
echo "$T1_JSON"

echo "[pqc-silicon] Running Track 2 (FIPS 203 ML-KEM-1024 + aliasing/scrub regressions)..."
T2_JSON="$("$BUILD_DIR/mlkem1024_parity" "$BUILD_DIR")"
echo "$T2_JSON"

echo "[pqc-silicon] Running Track 3 (FIPS 204 ML-DSA-87 + hint/norm regressions)..."
T3_JSON="$("$BUILD_DIR/mldsa87_parity" "$BUILD_DIR")"
echo "$T3_JSON"

echo "[pqc-silicon] Running Track 4 (FIPS 203/204 ACVP Codecs + Multi-Chunk Streaming BLAKE3)..."
T4_JSON="$("$BUILD_DIR/acvp_streaming_parity" "$BUILD_DIR")"
echo "$T4_JSON"

python3 - "$T1_JSON" "$T2_JSON" "$T3_JSON" "$T4_JSON" <<'PY'
import json, sys

t1, t2, t3, t4 = [json.loads(arg) for arg in sys.argv[1:5]]
total_calls = t1["total_calls"] + t2["total_calls"] + t3["total_calls"] + t4["total_calls"]
mismatches = t1["mismatches"] + t2["mismatches"] + t3["mismatches"] + t4["mismatches"]
clobbers = t1["abi_clobbers"] + t2["abi_clobbers"] + t3["abi_clobbers"] + t4["abi_clobbers"]
assert t1["status"] == "PASS" and t2["status"] == "PASS" and t3["status"] == "PASS" and t4["status"] == "PASS"
assert mismatches == 0 and clobbers == 0

summary = {
    "status": "PASS",
    "kernels_compiled": 12,
    "elf64_binaries_tested": 24,
    "total_live_prot_none_calls": total_calls,
    "track1_keccak_lms_calls": t1["total_calls"],
    "track2_mlkem1024_calls": t2["total_calls"],
    "track3_mldsa87_calls": t3["total_calls"],
    "track4_acvp_streaming_calls": t4["total_calls"],
    "mismatches": mismatches,
    "sigsegv": 0,
    "abi_clobbers": clobbers,
    "audit_regressions": {
        "mlkem_ct_select_aliasing_calls": t2["alias_regression_calls"],
        "mlkem_decode12_scrub_calls": t2["decode12_scrub_regression_calls"],
        "mldsa_usehint_invalid_hint_calls": t3["usehint_invalid_regression_calls"],
        "mldsa_checknorm_coeff_geq_q_calls": t3["checknorm_geq_regression_calls"],
        "acvp_streaming_negative_controls": t4["negative_controls_passed"],
    },
}
print(json.dumps(summary, indent=2))
PY
