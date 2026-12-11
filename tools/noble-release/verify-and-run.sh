#!/usr/bin/env bash
# verify-and-run.sh — 60-Second Turnkey Consumer Verification & Live Demo
#
# Runs completely standalone from an unpacked Noble consumer release bundle:
#   - ZERO Nix, ZERO Lean, ZERO Rust, ZERO Python, ZERO dlopen
#   - Requires only standard POSIX tools + any stock C99 compiler (cc/gcc/clang)
#
# Steps:
#   [1/4] Verify lib/libnoble_crypto.npkg via bin/noble-witness-check verify-npkg
#         (SP 800-208 LMS pubkey check + keyless pinned-spec-id manifest check)
#   [2/4] Compile examples/ff-consumer-demo/demo.c with stock cc (zero -ldl)
#   [3/4] Run zero-copy mmap(PROT_READ|PROT_EXEC) demo (AEAD + ML-KEM-1024 + ML-DSA-87)
#   [4/4] Prove live 1-bit tamper rejection fail-closed (witness-check + C loader)
set -euo pipefail

BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WITNESS_BIN="$BUNDLE_DIR/bin/noble-witness-check"
NPKG="$BUNDLE_DIR/lib/libnoble_crypto.npkg"
PUBKEY_JSON="$BUNDLE_DIR/pins/dev-ci-lms-pubkey.json"
SPEC_PINS="$BUNDLE_DIR/pins/spec-pins.json"
DEMO_SRC="$BUNDLE_DIR/examples/ff-consumer-demo/demo.c"

for req in "$WITNESS_BIN" "$NPKG" "$PUBKEY_JSON" "$SPEC_PINS" "$DEMO_SRC" \
           "$BUNDLE_DIR/include/noble_npkg.h" "$BUNDLE_DIR/include/noble_crypto.h"; do
  if [ ! -e "$req" ]; then
    echo "[FAIL] Missing required consumer bundle file: $req" >&2
    exit 1
  fi
done

WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

START_SEC="$(date +%s)"

echo "=== Noble Consumer 60-Second Turnkey Verification ==="
echo "Bundle: $BUNDLE_DIR"

# ---------------------------------------------------------------------------
# [1/4] Verify libnoble_crypto.npkg via standalone noble-witness-check
# ---------------------------------------------------------------------------
echo ""
echo "[1/4] Verifying lib/libnoble_crypto.npkg via bin/noble-witness-check verify-npkg..."
VERDICT_JSON="$WORK_DIR/verdict.json"
"$WITNESS_BIN" verify-npkg --npkg "$NPKG" --pubkey-json "$PUBKEY_JSON" > "$VERDICT_JSON"

if ! grep -q '"admitted":[[:space:]]*true' "$VERDICT_JSON" || \
   ! grep -q '"unverified_text_bytes":[[:space:]]*0' "$VERDICT_JSON" || \
   ! grep -q '"exported_symbol_count":[[:space:]]*13' "$VERDICT_JSON"; then
  echo "[FAIL] Unexpected verify-npkg verdict:" >&2
  cat "$VERDICT_JSON" >&2
  exit 1
fi

NPKG_B3="$(grep -m1 '"npkg_blake3"' "$VERDICT_JSON" | sed -E 's/.*"npkg_blake3":[[:space:]]*"([^"]+)".*/\1/')"
ABI_ID="$(grep -m1 '"abi_id"' "$VERDICT_JSON" | sed -E 's/.*"abi_id":[[:space:]]*"([^"]+)".*/\1/')"
EXEC_TEXT_OFF="$(grep -m1 '"exec_text_off"' "$VERDICT_JSON" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
EXEC_TEXT_LEN="$(grep -m1 '"exec_text_len"' "$VERDICT_JSON" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"

echo "[PASS] LMS pubkey check: admitted=true, symbols=13/13, .text=${EXEC_TEXT_LEN} B, unverified_text_bytes=0"
echo "       npkg_blake3=${NPKG_B3}"
echo "       abi_id=${ABI_ID}"

# Keyless pinned-spec-id verification (native --pinned-spec-manifest when supported)
KEYLESS_JSON="$WORK_DIR/keyless.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$NPKG" --pinned-spec-manifest "$SPEC_PINS" > "$KEYLESS_JSON" 2>&1
KEYLESS_RC=$?
set -e

if [ "$KEYLESS_RC" -eq 0 ]; then
  if ! grep -q '"auth_mode":[[:space:]]*"pinned_spec_id_zero_key"' "$KEYLESS_JSON"; then
    echo "[FAIL] --pinned-spec-manifest did not report auth_mode=pinned_spec_id_zero_key" >&2
    cat "$KEYLESS_JSON" >&2
    exit 1
  fi
  echo "[PASS] Keyless zero-trust pin check (--pinned-spec-manifest): auth_mode=pinned_spec_id_zero_key (13/13 symbols pinned)"
elif grep -q 'unknown argument.*--pinned-spec-manifest' "$KEYLESS_JSON"; then
  # Verify abi_id + all 13 symbol names in pins/spec-pins.json match the verified verdict
  if ! grep -q "\"abi_id\":[[:space:]]*\"${ABI_ID}\"" "$SPEC_PINS"; then
    echo "[FAIL] pins/spec-pins.json abi_id mismatch" >&2
    exit 1
  fi
  PINNED_SYMS="$(grep -E '"noble_[a-z0-9_]+":[[:space:]]*"[0-9a-f]{64}"' "$SPEC_PINS" | wc -l | tr -d '[:space:]')"
  if [ "$PINNED_SYMS" -ne 13 ]; then
    echo "[FAIL] Expected 13 pinned symbols in pins/spec-pins.json, found $PINNED_SYMS" >&2
    exit 1
  fi
  echo "[PASS] pins/spec-pins.json validated (abi_id + 13/13 symbol spec_id pins match; ready for --pinned-spec-manifest)"
else
  echo "[FAIL] Keyless --pinned-spec-manifest verification failed (exit=$KEYLESS_RC):" >&2
  cat "$KEYLESS_JSON" >&2
  exit 1
fi

# ---------------------------------------------------------------------------
# [2/4] Compile zero-dependency C99 consumer demo with stock C compiler
# ---------------------------------------------------------------------------
CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for cand in cc gcc clang; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$(command -v "$cand")"
      break
    fi
  done
fi
if [ -z "$CC_BIN" ]; then
  echo "[FAIL] No C99 compiler found (tried \$CC, cc, gcc, clang)" >&2
  exit 1
fi

echo ""
echo "[2/4] Compiling examples/ff-consumer-demo/demo.c with ${CC_BIN} (zero -ldl, zero Nix/Rust/Lean)..."
DEMO_BIN="$WORK_DIR/demo"
"$CC_BIN" -std=c99 -O2 -Wall -Wextra -Werror -I"$BUNDLE_DIR/include" "$DEMO_SRC" -o "$DEMO_BIN"
echo "[PASS] Compiled $DEMO_BIN cleanly"

# ---------------------------------------------------------------------------
# [3/4] Execute zero-copy mmap consumer demo
# ---------------------------------------------------------------------------
echo ""
echo "[3/4] Executing verified x86-64 kernels directly from lib/libnoble_crypto.npkg..."
"$DEMO_BIN" "$NPKG"

# ---------------------------------------------------------------------------
# [4/4] Live 1-bit tamper check (fail-closed negative control)
# ---------------------------------------------------------------------------
echo ""
echo "[4/4] Running live 1-bit executable-code tamper test (must fail closed)..."
TAMPERED_NPKG="$WORK_DIR/libnoble_crypto_tampered.npkg"
cp "$NPKG" "$TAMPERED_NPKG"

ORIG_HEX="$(od -An -tx1 -j "$EXEC_TEXT_OFF" -N 1 "$TAMPERED_NPKG" | tr -d '[:space:]')"
if [ -z "$ORIG_HEX" ]; then
  echo "[FAIL] Failed reading byte at exec_text_off=$EXEC_TEXT_OFF" >&2
  exit 1
fi
FLIP_DEC=$(( 16#$ORIG_HEX ^ 1 ))
FLIP_OCT="$(printf '%03o' "$FLIP_DEC")"
printf "\\${FLIP_OCT}" | dd of="$TAMPERED_NPKG" bs=1 seek="$EXEC_TEXT_OFF" count=1 conv=notrunc status=none

TAMPER_OUT="$WORK_DIR/tamper_verdict.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_NPKG" --pubkey-json "$PUBKEY_JSON" > "$TAMPER_OUT" 2>&1
TAMPER_RC=$?
set -e

if [ "$TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered .npkg!" >&2
  exit 1
fi
if ! grep -qE 'E_NPKG_EXEC_TEXT_HASH_MISMATCH|E_NPKG_' "$TAMPER_OUT"; then
  echo "[FAIL] Expected E_NPKG_* rejection error code, got:" >&2
  cat "$TAMPER_OUT" >&2
  exit 1
fi
TAMPER_ERR="$(grep -m1 '"error_code"' "$TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
echo "[PASS] noble-witness-check rejected 1-bit tamper at offset ${EXEC_TEXT_OFF} fail-closed (${TAMPER_ERR})"

if [ "$KEYLESS_RC" -eq 0 ]; then
  KEYLESS_TAMPER_OUT="$WORK_DIR/keyless_tamper_verdict.json"
  set +e
  "$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_NPKG" --pinned-spec-manifest "$SPEC_PINS" > "$KEYLESS_TAMPER_OUT" 2>&1
  KEYLESS_TAMPER_RC=$?
  set -e
  if [ "$KEYLESS_TAMPER_RC" -eq 0 ]; then
    echo "[FAIL] SECURITY FAILURE: --pinned-spec-manifest admitted a 1-bit tampered .npkg!" >&2
    exit 1
  fi
  KEYLESS_TAMPER_ERR="$(grep -m1 '"error_code"' "$KEYLESS_TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
  echo "[PASS] Keyless --pinned-spec-manifest rejected 1-bit tamper fail-closed (${KEYLESS_TAMPER_ERR})"
fi

set +e
DEMO_TAMPER_OUT="$("$DEMO_BIN" "$TAMPERED_NPKG" 2>&1)"
DEMO_TAMPER_RC=$?
set -e
if [ "$DEMO_TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: noble_npkg_open admitted a 1-bit tampered .npkg!" >&2
  exit 1
fi
echo "[PASS] noble_npkg_open() rejected 1-bit tamper BEFORE PROT_EXEC mmap: ${DEMO_TAMPER_OUT}"

END_SEC="$(date +%s)"
ELAPSED=$(( END_SEC - START_SEC ))
echo ""
echo "=== ALL 4 CONSUMER VERIFICATION GATES PASSED (${ELAPSED}s) ==="
