#!/usr/bin/env bash
# verify-and-run.sh — 60-Second Turnkey Consumer Verification & Live Demo
#
# Runs completely standalone from an unpacked Noble consumer release bundle:
#   - ZERO Nix, ZERO Lean, ZERO Rust, ZERO Python, ZERO dlopen
#   - Requires only standard POSIX tools + any stock C99 compiler (cc/gcc/clang)
#
# Default Mode (live replay, r[RELDEF-DEFAULT-01], r[RELDEF-KEYS-01], r[NPKGV3-LOADER-01]):
#   - Replays embedded `.npkg` v3 / bundled `NLD1` CIC proofs via `#![no_std]` NoStdLeanKernel
#     by default (`noble-witness-check verify-npkg --release`). The CLI carries no consumer
#     statements or code bindings, so the honest verdict is
#     `status=replayed_unbound_unadmitted`, `admitted=false`: replay checks the proofs, but
#     nothing here ties them to the shipped bytes (audit C1/C2). `spec_verified` needs a
#     consumer policy with code bindings (`verify_npkg_v3_with_lms_code_bound`).
#   - Base checkpoint pin (audit N3): set NOBLE_BASE_CLOSURE_BLAKE3 to the base closure digest
#     from a source you trust. The `proofs/base-checkpoint.ndjson` shipped in this tarball
#     only protects against corruption, not against whoever built the tarball.
#   - Refuses unreplayed auth by default (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`) unless
#     explicit `--allow-unreplayed-auth-only` is passed (which stamps `admitted=false`).
#   - Refuses CI dev LMS keys (`DEV_CI_LMS_PUBKEY_BLAKE3`) fail-closed (`E_RELEASE_DEV_KEY_FORBIDDEN`)
#     in release profiles.
#
# Steps:
#   [1/6] Verify lib/libnoble_crypto.npkg via bin/noble-witness-check verify-npkg
#   [2/6] Verify lib/libnoble_parse.npkg via bin/noble-witness-check verify-npkg
#   [3/6] Verify multi-ISA fat lib/libnoble_crypto_fat.npkg via bin/noble-pack inspect-isa
#   [4/6] Compile examples/ff-consumer-demo/demo.c with stock cc (zero -ldl)
#   [5/6] Check all 3 shipped .npkg bundles with the C loader's integrity check. Steps 1 and 2
#         report admitted=false, so by default NOTHING IS EXECUTED (audit F2). Only with
#         --run-unadmitted-demo does the demo map the code read+execute and run its
#         known-answer tests, labelled as unadmitted code.
#   [6/6] Prove live fail-closed rejections: 1-bit .npkg tamper + 1-bit .nld1/proof_table tamper
#         + dev-key refusal (`E_RELEASE_DEV_KEY_FORBIDDEN`) + default unreplayed refusal
set -euo pipefail

ALLOW_UNREPLAYED_AUTH_ONLY=0
RUN_UNADMITTED_DEMO=0
CUSTOM_PUBKEY_JSON=""
CUSTOM_BASE_NDJSON=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --allow-unreplayed-auth-only)
      ALLOW_UNREPLAYED_AUTH_ONLY=1
      shift
      ;;
    --run-unadmitted-demo)
      RUN_UNADMITTED_DEMO=1
      shift
      ;;
    --pubkey-json)
      CUSTOM_PUBKEY_JSON="${2:-}"
      shift 2
      ;;
    --base-ndjson)
      CUSTOM_BASE_NDJSON="${2:-}"
      shift 2
      ;;
    -h|--help)
      echo "Usage: $0 [--allow-unreplayed-auth-only] [--run-unadmitted-demo] [--pubkey-json <path>] [--base-ndjson <path>]"
      exit 0
      ;;
    *)
      echo "[FAIL] Unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WITNESS_BIN="$BUNDLE_DIR/bin/noble-witness-check"
PACK_BIN="$BUNDLE_DIR/bin/noble-pack"
CRYPTO_NPKG="$BUNDLE_DIR/lib/libnoble_crypto.npkg"
PARSE_NPKG="$BUNDLE_DIR/lib/libnoble_parse.npkg"
FAT_NPKG="$BUNDLE_DIR/lib/libnoble_crypto_fat.npkg"
ROOT_PUBKEY_JSON="$BUNDLE_DIR/pins/root-h10x10-pubkey.json"
DEV_PUBKEY_JSON="$BUNDLE_DIR/pins/dev-ci-lms-pubkey.json"
SPEC_PINS="$BUNDLE_DIR/pins/spec-pins.json"
PARSE_SPEC_PINS="$BUNDLE_DIR/pins/parse-spec-pins.json"
DEMO_SRC="$BUNDLE_DIR/examples/ff-consumer-demo/demo.c"
PROOFS_DIR="$BUNDLE_DIR/proofs"

if [ -n "$CUSTOM_PUBKEY_JSON" ]; then
  PUBKEY_JSON="$CUSTOM_PUBKEY_JSON"
elif [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ] && [ -e "$ROOT_PUBKEY_JSON" ]; then
  PUBKEY_JSON="$ROOT_PUBKEY_JSON"
else
  PUBKEY_JSON="$DEV_PUBKEY_JSON"
fi

if [ -n "$CUSTOM_BASE_NDJSON" ]; then
  BASE_NDJSON="$CUSTOM_BASE_NDJSON"
elif [ -e "$PROOFS_DIR/base-checkpoint.ndjson" ]; then
  BASE_NDJSON="$PROOFS_DIR/base-checkpoint.ndjson"
elif [ -e "$PROOFS_DIR/base-checkpoint.nld1" ]; then
  BASE_NDJSON="$PROOFS_DIR/base-checkpoint.nld1"
else
  BASE_NDJSON=""
fi

for req in "$WITNESS_BIN" "$PACK_BIN" "$CRYPTO_NPKG" "$PARSE_NPKG" "$FAT_NPKG" \
           "$PUBKEY_JSON" "$SPEC_PINS" "$PARSE_SPEC_PINS" "$DEMO_SRC" \
           "$BUNDLE_DIR/include/noble_npkg.h" \
           "$BUNDLE_DIR/include/noble_crypto.h" \
           "$BUNDLE_DIR/include/noble_parse.h"; do
  if [ ! -e "$req" ]; then
    echo "[FAIL] Missing required consumer bundle file: $req" >&2
    exit 1
  fi
done

if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ] && [ -z "$BASE_NDJSON" ]; then
  echo "[FAIL] E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: missing proofs/base-checkpoint.ndjson for mandatory live NLD1 replay (pass --allow-unreplayed-auth-only to explicitly run non-replayed auth with admitted=false)" >&2
  exit 1
fi

# Consumer pin for the base checkpoint closure (audit N3).
BASE_PIN_ARGS=()
if [ -n "${NOBLE_BASE_CLOSURE_BLAKE3:-}" ]; then
  BASE_PIN_ARGS=(--base-closure-blake3 "$NOBLE_BASE_CLOSURE_BLAKE3")
elif [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  echo "[WARN] NOBLE_BASE_CLOSURE_BLAKE3 is not set: the in-tarball base checkpoint is unpinned and protects against corruption only" >&2
fi

WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

START_SEC="$(date +%s)"

echo "=== Noble Consumer 60-Second Turnkey Verification ==="
echo "Bundle: $BUNDLE_DIR"
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  echo "Mode:   live replay (DEFAULT: mandatory #![no_std] NLD1 CIC replay + prod key custody; admitted=false without consumer code bindings)"
else
  echo "Mode:   authenticated_unreplayed (EXPLICIT --allow-unreplayed-auth-only; admitted=false)"
fi

flip_bit_at() {
  local file="$1"
  local off="$2"
  local orig_hex
  orig_hex="$(od -An -tx1 -j "$off" -N 1 "$file" | tr -d '[:space:]')"
  if [ -z "$orig_hex" ]; then
    echo "[FAIL] Failed reading byte at offset=$off in $file" >&2
    exit 1
  fi
  local flip_dec=$(( 16#$orig_hex ^ 1 ))
  local flip_oct
  flip_oct="$(printf '%03o' "$flip_dec")"
  printf "\\${flip_oct}" | dd of="$file" bs=1 seek="$off" count=1 conv=notrunc status=none
}

# Every exec_text byte is unverified while admitted=false (audit F7: the checker used to report 0).
require_all_text_unverified() {
  local verdict="$1" label="$2" len unverified
  len="$(grep -m1 '"exec_text_len"' "$verdict" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
  unverified="$(grep -m1 '"unverified_text_bytes"' "$verdict" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
  if [ -z "$len" ] || [ "$unverified" != "$len" ]; then
    echo "[FAIL] ${label}: unverified_text_bytes=${unverified:-missing} must equal exec_text_len=${len:-missing} while admitted=false" >&2
    exit 1
  fi
}

# Symbol coverage is measured, not assumed (audit F7): bytes outside every symbol span
# (alignment padding, for example) are reported, not required to be 0. Prints the count;
# fails if it is missing or larger than exec_text.
measured_uncovered_text_bytes() {
  local verdict="$1" label="$2" len uncovered
  len="$(grep -m1 '"exec_text_len"' "$verdict" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
  uncovered="$(grep -m1 '"uncovered_text_bytes"' "$verdict" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
  if [ -z "$len" ] || [ -z "$uncovered" ] || [ "$uncovered" -gt "$len" ]; then
    echo "[FAIL] ${label}: uncovered_text_bytes=${uncovered:-missing} must be a count no larger than exec_text_len=${len:-missing}" >&2
    exit 1
  fi
  printf '%s' "$uncovered"
}

# ---------------------------------------------------------------------------
# [1/6] Verify libnoble_crypto.npkg via standalone noble-witness-check
# ---------------------------------------------------------------------------
echo ""
echo "[1/6] Verifying lib/libnoble_crypto.npkg (14 symbols) via bin/noble-witness-check verify-npkg..."
CRYPTO_VERDICT="$WORK_DIR/crypto_verdict.json"
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  CRYPTO_NLD1_ARGS=()
  if [ -d "$PROOFS_DIR/libnoble_crypto" ]; then
    CRYPTO_NLD1_ARGS=(--nld1-dir "$PROOFS_DIR/libnoble_crypto")
  fi
  CRYPTO_AUTH_ARGS=(--pinned-spec-manifest "$SPEC_PINS")
  if [ -n "$CUSTOM_PUBKEY_JSON" ] || [ -e "$ROOT_PUBKEY_JSON" ]; then
    CRYPTO_AUTH_ARGS=(--pubkey-json "$PUBKEY_JSON")
  fi
  "$WITNESS_BIN" verify-npkg --release --npkg "$CRYPTO_NPKG" "${CRYPTO_AUTH_ARGS[@]}" \
    --base-ndjson "$BASE_NDJSON" "${BASE_PIN_ARGS[@]}" "${CRYPTO_NLD1_ARGS[@]}" > "$CRYPTO_VERDICT"
  # Replayed and authenticated, honestly unadmitted: no consumer statements or code bindings.
  if ! grep -q '"status":[[:space:]]*"replayed_unbound_unadmitted"' "$CRYPTO_VERDICT" || \
     ! grep -q '"live_replayed":[[:space:]]*true' "$CRYPTO_VERDICT" || \
     ! grep -q '"admitted":[[:space:]]*false' "$CRYPTO_VERDICT" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*14' "$CRYPTO_VERDICT" || \
     ! grep -q '"replayed_symbol_count":[[:space:]]*14' "$CRYPTO_VERDICT"; then
    echo "[FAIL] Unexpected libnoble_crypto.npkg replay verdict:" >&2
    cat "$CRYPTO_VERDICT" >&2
    exit 1
  fi
else
  "$WITNESS_BIN" verify-npkg --allow-unreplayed-auth-only --npkg "$CRYPTO_NPKG" --pubkey-json "$PUBKEY_JSON" > "$CRYPTO_VERDICT"
  if ! grep -q '"status":[[:space:]]*"authenticated_unreplayed"' "$CRYPTO_VERDICT" || \
     ! grep -q '"authenticated":[[:space:]]*true' "$CRYPTO_VERDICT" || \
     ! grep -q '"admitted":[[:space:]]*false' "$CRYPTO_VERDICT" || \
     ! grep -q '"verified":[[:space:]]*false' "$CRYPTO_VERDICT" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*14' "$CRYPTO_VERDICT" || \
     ! grep -q '"verified_symbol_count":[[:space:]]*0' "$CRYPTO_VERDICT"; then
    echo "[FAIL] Unexpected libnoble_crypto.npkg LMS verdict:" >&2
    cat "$CRYPTO_VERDICT" >&2
    exit 1
  fi
fi

CRYPTO_B3="$(grep -m1 '"npkg_blake3"' "$CRYPTO_VERDICT" | sed -E 's/.*"npkg_blake3":[[:space:]]*"([^"]+)".*/\1/')"
CRYPTO_ABI_ID="$(grep -m1 '"abi_id"' "$CRYPTO_VERDICT" | sed -E 's/.*"abi_id":[[:space:]]*"([^"]+)".*/\1/')"
CRYPTO_EXEC_OFF="$(grep -m1 '"exec_text_off"' "$CRYPTO_VERDICT" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
CRYPTO_EXEC_LEN="$(grep -m1 '"exec_text_len"' "$CRYPTO_VERDICT" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
require_all_text_unverified "$CRYPTO_VERDICT" "libnoble_crypto.npkg"
CRYPTO_UNCOVERED="$(measured_uncovered_text_bytes "$CRYPTO_VERDICT" "libnoble_crypto.npkg")" || exit 1

if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  echo "[PASS] libnoble_crypto.npkg live NLD1 replay: 14/14 symbols replayed, .text=${CRYPTO_EXEC_LEN} B, uncovered_text_bytes=${CRYPTO_UNCOVERED} (outside every symbol span), unverified_text_bytes=${CRYPTO_EXEC_LEN} (status=replayed_unbound_unadmitted: not bound to the bytes, admitted=false)"
else
  echo "[PASS] libnoble_crypto.npkg LMS authentication: status=authenticated_unreplayed, admitted=false, bytes 14/14 authenticated, .text=${CRYPTO_EXEC_LEN} B, uncovered_text_bytes=${CRYPTO_UNCOVERED} (outside every symbol span), unverified_text_bytes=${CRYPTO_EXEC_LEN}"
fi
echo "       npkg_blake3=${CRYPTO_B3}"
echo "       abi_id=${CRYPTO_ABI_ID}"

CRYPTO_KEYLESS="$WORK_DIR/crypto_keyless.json"
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  "$WITNESS_BIN" verify-npkg --release --npkg "$CRYPTO_NPKG" --pinned-spec-manifest "$SPEC_PINS" \
    --base-ndjson "$BASE_NDJSON" "${BASE_PIN_ARGS[@]}" > "$CRYPTO_KEYLESS"
  if ! grep -q '"auth_mode":[[:space:]]*"pinned_spec_id_zero_key"' "$CRYPTO_KEYLESS" || \
     ! grep -q '"status":[[:space:]]*"replayed_unbound_unadmitted"' "$CRYPTO_KEYLESS" || \
     ! grep -q '"admitted":[[:space:]]*false' "$CRYPTO_KEYLESS" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*14' "$CRYPTO_KEYLESS" || \
     ! grep -q '"replayed_symbol_count":[[:space:]]*14' "$CRYPTO_KEYLESS"; then
    echo "[FAIL] Unexpected libnoble_crypto.npkg keyless replay verdict:" >&2
    cat "$CRYPTO_KEYLESS" >&2
    exit 1
  fi
else
  "$WITNESS_BIN" verify-npkg --allow-unreplayed-auth-only --npkg "$CRYPTO_NPKG" --pinned-spec-manifest "$SPEC_PINS" > "$CRYPTO_KEYLESS"
  if ! grep -q '"auth_mode":[[:space:]]*"pinned_spec_id_zero_key"' "$CRYPTO_KEYLESS" || \
     ! grep -q '"status":[[:space:]]*"authenticated_unreplayed"' "$CRYPTO_KEYLESS" || \
     ! grep -q '"admitted":[[:space:]]*false' "$CRYPTO_KEYLESS" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*14' "$CRYPTO_KEYLESS" || \
     ! grep -q '"verified_symbol_count":[[:space:]]*0' "$CRYPTO_KEYLESS" || \
     ! grep -q '"pinned_spec_ids":[[:space:]]*null' "$CRYPTO_KEYLESS"; then
    echo "[FAIL] Unexpected libnoble_crypto.npkg keyless verdict:" >&2
    cat "$CRYPTO_KEYLESS" >&2
    exit 1
  fi
fi
require_all_text_unverified "$CRYPTO_KEYLESS" "libnoble_crypto.npkg keyless"
measured_uncovered_text_bytes "$CRYPTO_KEYLESS" "libnoble_crypto.npkg keyless" > /dev/null || exit 1
echo "[PASS] libnoble_crypto.npkg keyless BLAKE3 pin check (--pinned-spec-manifest): 14/14 symbols pinned"

# ---------------------------------------------------------------------------
# [2/6] Verify libnoble_parse.npkg via standalone noble-witness-check
# ---------------------------------------------------------------------------
echo ""
echo "[2/6] Verifying lib/libnoble_parse.npkg (3 zero-CVE parsers) via bin/noble-witness-check verify-npkg..."
PARSE_VERDICT="$WORK_DIR/parse_verdict.json"
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  PARSE_NLD1_ARGS=()
  if [ -d "$PROOFS_DIR/libnoble_parse" ]; then
    PARSE_NLD1_ARGS=(--nld1-dir "$PROOFS_DIR/libnoble_parse")
  fi
  PARSE_AUTH_ARGS=(--pinned-spec-manifest "$PARSE_SPEC_PINS")
  if [ -n "$CUSTOM_PUBKEY_JSON" ] || [ -e "$ROOT_PUBKEY_JSON" ]; then
    PARSE_AUTH_ARGS=(--pubkey-json "$PUBKEY_JSON")
  fi
  "$WITNESS_BIN" verify-npkg --release --npkg "$PARSE_NPKG" "${PARSE_AUTH_ARGS[@]}" \
    --base-ndjson "$BASE_NDJSON" "${BASE_PIN_ARGS[@]}" "${PARSE_NLD1_ARGS[@]}" > "$PARSE_VERDICT"
  # Replayed and authenticated, honestly unadmitted: no consumer statements or code bindings.
  if ! grep -q '"status":[[:space:]]*"replayed_unbound_unadmitted"' "$PARSE_VERDICT" || \
     ! grep -q '"live_replayed":[[:space:]]*true' "$PARSE_VERDICT" || \
     ! grep -q '"admitted":[[:space:]]*false' "$PARSE_VERDICT" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*3' "$PARSE_VERDICT" || \
     ! grep -q '"replayed_symbol_count":[[:space:]]*3' "$PARSE_VERDICT"; then
    echo "[FAIL] Unexpected libnoble_parse.npkg replay verdict:" >&2
    cat "$PARSE_VERDICT" >&2
    exit 1
  fi
else
  "$WITNESS_BIN" verify-npkg --allow-unreplayed-auth-only --npkg "$PARSE_NPKG" --pubkey-json "$PUBKEY_JSON" > "$PARSE_VERDICT"
  if ! grep -q '"status":[[:space:]]*"authenticated_unreplayed"' "$PARSE_VERDICT" || \
     ! grep -q '"authenticated":[[:space:]]*true' "$PARSE_VERDICT" || \
     ! grep -q '"admitted":[[:space:]]*false' "$PARSE_VERDICT" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*3' "$PARSE_VERDICT" || \
     ! grep -q '"verified_symbol_count":[[:space:]]*0' "$PARSE_VERDICT"; then
    echo "[FAIL] Unexpected libnoble_parse.npkg LMS verdict:" >&2
    cat "$PARSE_VERDICT" >&2
    exit 1
  fi
fi

PARSE_B3="$(grep -m1 '"npkg_blake3"' "$PARSE_VERDICT" | sed -E 's/.*"npkg_blake3":[[:space:]]*"([^"]+)".*/\1/')"
PARSE_EXEC_OFF="$(grep -m1 '"exec_text_off"' "$PARSE_VERDICT" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
PARSE_EXEC_LEN="$(grep -m1 '"exec_text_len"' "$PARSE_VERDICT" | sed -E 's/[^0-9]*([0-9]+).*/\1/')"
require_all_text_unverified "$PARSE_VERDICT" "libnoble_parse.npkg"
PARSE_UNCOVERED="$(measured_uncovered_text_bytes "$PARSE_VERDICT" "libnoble_parse.npkg")" || exit 1

if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  echo "[PASS] libnoble_parse.npkg live NLD1 replay: 3/3 symbols replayed, .text=${PARSE_EXEC_LEN} B, uncovered_text_bytes=${PARSE_UNCOVERED} (outside every symbol span), unverified_text_bytes=${PARSE_EXEC_LEN} (status=replayed_unbound_unadmitted: not bound to the bytes, admitted=false)"
else
  echo "[PASS] libnoble_parse.npkg LMS authentication: status=authenticated_unreplayed, admitted=false, bytes 3/3 authenticated, .text=${PARSE_EXEC_LEN} B, uncovered_text_bytes=${PARSE_UNCOVERED} (outside every symbol span), unverified_text_bytes=${PARSE_EXEC_LEN}"
fi
echo "       npkg_blake3=${PARSE_B3}"

PARSE_KEYLESS="$WORK_DIR/parse_keyless.json"
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  "$WITNESS_BIN" verify-npkg --release --npkg "$PARSE_NPKG" --pinned-spec-manifest "$PARSE_SPEC_PINS" \
    --base-ndjson "$BASE_NDJSON" "${BASE_PIN_ARGS[@]}" > "$PARSE_KEYLESS"
  if ! grep -q '"auth_mode":[[:space:]]*"pinned_spec_id_zero_key"' "$PARSE_KEYLESS" || \
     ! grep -q '"status":[[:space:]]*"replayed_unbound_unadmitted"' "$PARSE_KEYLESS" || \
     ! grep -q '"admitted":[[:space:]]*false' "$PARSE_KEYLESS" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*3' "$PARSE_KEYLESS" || \
     ! grep -q '"replayed_symbol_count":[[:space:]]*3' "$PARSE_KEYLESS"; then
    echo "[FAIL] Unexpected libnoble_parse.npkg keyless replay verdict:" >&2
    cat "$PARSE_KEYLESS" >&2
    exit 1
  fi
else
  "$WITNESS_BIN" verify-npkg --allow-unreplayed-auth-only --npkg "$PARSE_NPKG" --pinned-spec-manifest "$PARSE_SPEC_PINS" > "$PARSE_KEYLESS"
  if ! grep -q '"auth_mode":[[:space:]]*"pinned_spec_id_zero_key"' "$PARSE_KEYLESS" || \
     ! grep -q '"status":[[:space:]]*"authenticated_unreplayed"' "$PARSE_KEYLESS" || \
     ! grep -q '"admitted":[[:space:]]*false' "$PARSE_KEYLESS" || \
     ! grep -q '"exported_symbol_count":[[:space:]]*3' "$PARSE_KEYLESS" || \
     ! grep -q '"verified_symbol_count":[[:space:]]*0' "$PARSE_KEYLESS" || \
     ! grep -q '"pinned_spec_ids":[[:space:]]*null' "$PARSE_KEYLESS"; then
    echo "[FAIL] Unexpected libnoble_parse.npkg keyless verdict:" >&2
    cat "$PARSE_KEYLESS" >&2
    exit 1
  fi
fi
require_all_text_unverified "$PARSE_KEYLESS" "libnoble_parse.npkg keyless"
measured_uncovered_text_bytes "$PARSE_KEYLESS" "libnoble_parse.npkg keyless" > /dev/null || exit 1
echo "[PASS] libnoble_parse.npkg keyless BLAKE3 pin check (pins/parse-spec-pins.json): 3/3 symbols pinned"

# ---------------------------------------------------------------------------
# [3/6] Verify Multi-ISA Fat libnoble_crypto_fat.npkg via noble-pack inspect-isa
# ---------------------------------------------------------------------------
echo ""
echo "[3/6] Verifying 4-ISA Multi-ISA Fat lib/libnoble_crypto_fat.npkg via bin/noble-pack inspect-isa..."
FAT_HOST_JSON="$WORK_DIR/fat_host.json"
"$PACK_BIN" inspect-isa "$FAT_NPKG" --detect-host > "$FAT_HOST_JSON"
if ! grep -q '"is_fat_multi_isa":[[:space:]]*true' "$FAT_HOST_JSON"; then
  echo "[FAIL] Expected is_fat_multi_isa=true in libnoble_crypto_fat.npkg" >&2
  cat "$FAT_HOST_JSON" >&2
  exit 1
fi
HOST_SELECTED_ISA="$(grep -m1 '"selected_isa_profile"' "$FAT_HOST_JSON" | sed -E 's/.*"selected_isa_profile":[[:space:]]*"([^"]+)".*/\1/')"
FAT_SPEC_ID="$(grep -m1 '"spec_id"' "$FAT_HOST_JSON" | sed -E 's/.*"spec_id":[[:space:]]*"([^"]+)".*/\1/')"

EXPECTED_AARCH64_BLAKE3="9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a"
for isa_prof in x86_64-avx512vl x86_64-avx2 aarch64-neon wasm32; do
  ISA_OUT="$WORK_DIR/fat_${isa_prof}.json"
  "$PACK_BIN" inspect-isa "$FAT_NPKG" --host-isa "$isa_prof" > "$ISA_OUT"
  if ! grep -q "\"selected_isa_profile\":[[:space:]]*\"${isa_prof}\"" "$ISA_OUT"; then
    echo "[FAIL] inspect-isa --host-isa ${isa_prof} did not select ${isa_prof}" >&2
    cat "$ISA_OUT" >&2
    exit 1
  fi
  if [ "$isa_prof" = "aarch64-neon" ]; then
    if ! grep -q "\"declared_verification_tier\":[[:space:]]*\"AUTHENTICATED_BYTES\"" "$ISA_OUT" || \
       ! grep -q "\"exec_blake3\":[[:space:]]*\"${EXPECTED_AARCH64_BLAKE3}\"" "$ISA_OUT" || \
       ! grep -q "\"size_bytes\":[[:space:]]*448" "$ISA_OUT"; then
      echo "[FAIL] aarch64-neon slice in libnoble_crypto_fat.npkg failed AUTHENTICATED_BYTES / 448 B / BLAKE3 pin check" >&2
      cat "$ISA_OUT" >&2
      exit 1
    fi
  fi
done
echo "[PASS] libnoble_crypto_fat.npkg integrity: 4 ISA slices (declared AUTHENTICATED_BYTES; aarch64-neon 448 B BLAKE3 pinned; no proof verdict)"
echo "       host_selected_isa=${HOST_SELECTED_ISA}, shared spec_id=${FAT_SPEC_ID}"
echo "       aarch64-neon exec_blake3=${EXPECTED_AARCH64_BLAKE3}"

# ---------------------------------------------------------------------------
# [4/6] Compile zero-dependency C99 consumer demo with stock C compiler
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
echo "[4/6] Compiling examples/ff-consumer-demo/demo.c with ${CC_BIN} (zero -ldl, zero Nix/Rust/Lean)..."
DEMO_BIN="$WORK_DIR/demo"
"$CC_BIN" -std=c99 -O2 -Wall -Wextra -Werror -I"$BUNDLE_DIR/include" "$DEMO_SRC" -o "$DEMO_BIN"
echo "[PASS] Compiled $DEMO_BIN cleanly"

# ---------------------------------------------------------------------------
# [5/6] C loader integrity check of ALL 3 shipped .npkg bundles. Steps 1 and 2 reported
#       admitted=false, so nothing runs unless --run-unadmitted-demo asks for it (audit F2).
# ---------------------------------------------------------------------------
echo ""
if [ "$RUN_UNADMITTED_DEMO" -eq 1 ]; then
  echo "[5/6] --run-unadmitted-demo: executing UNADMITTED kernels from all 3 shipped .npkg bundles"
  echo "      (integrity checked and replayed, but admitted=false: the proofs are not bound to these bytes)..."
  "$DEMO_BIN" --run-unadmitted "$CRYPTO_NPKG" "$PARSE_NPKG" "$FAT_NPKG"
else
  echo "[5/6] Checking all 3 shipped .npkg bundles with the C loader (nothing is executed: admitted=false)..."
  "$DEMO_BIN" "$CRYPTO_NPKG" "$PARSE_NPKG" "$FAT_NPKG"
  echo "[INFO] Kernels not executed. Pass --run-unadmitted-demo to run them as unadmitted code."
fi

# ---------------------------------------------------------------------------
# [6/6] Live 1-bit tamper checks on crypto, parse, AND fat .npkg (fail-closed)
# ---------------------------------------------------------------------------
echo ""
echo "[6/6] Running live 1-bit executable-code tamper tests (all must fail closed)..."

# 6a. 1-bit tamper on libnoble_crypto.npkg
TAMPERED_CRYPTO="$WORK_DIR/libnoble_crypto_tampered.npkg"
cp "$CRYPTO_NPKG" "$TAMPERED_CRYPTO"
flip_bit_at "$TAMPERED_CRYPTO" "$CRYPTO_EXEC_OFF"

TAMPER_OUT="$WORK_DIR/crypto_tamper_verdict.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_CRYPTO" --pubkey-json "$PUBKEY_JSON" > "$TAMPER_OUT" 2>&1
TAMPER_RC=$?
set -e
if [ "$TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered libnoble_crypto.npkg!" >&2
  exit 1
fi
TAMPER_ERR="$(grep -m1 '"error_code"' "$TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
echo "[PASS] crypto LMS verify-npkg rejected 1-bit tamper at offset ${CRYPTO_EXEC_OFF} (${TAMPER_ERR})"

KEYLESS_TAMPER_OUT="$WORK_DIR/crypto_keyless_tamper.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_CRYPTO" --pinned-spec-manifest "$SPEC_PINS" > "$KEYLESS_TAMPER_OUT" 2>&1
KEYLESS_TAMPER_RC=$?
set -e
if [ "$KEYLESS_TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: --pinned-spec-manifest admitted a 1-bit tampered libnoble_crypto.npkg!" >&2
  exit 1
fi
KEYLESS_TAMPER_ERR="$(grep -m1 '"error_code"' "$KEYLESS_TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
echo "[PASS] crypto keyless --pinned-spec-manifest rejected 1-bit tamper (${KEYLESS_TAMPER_ERR})"

set +e
"$DEMO_BIN" "$TAMPERED_CRYPTO" > /dev/null 2>&1
DEMO_TAMPER_RC=$?
"$DEMO_BIN" --run-unadmitted "$TAMPERED_CRYPTO" > /dev/null 2>&1
DEMO_TAMPER_RUN_RC=$?
set -e
if [ "$DEMO_TAMPER_RC" -eq 0 ] || [ "$DEMO_TAMPER_RUN_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: the C loader accepted a 1-bit tampered libnoble_crypto.npkg!" >&2
  exit 1
fi
echo "[PASS] noble_npkg_check_integrity() and noble_npkg_open_unadmitted() rejected 1-bit tampered libnoble_crypto.npkg BEFORE PROT_EXEC mmap"

# 6b. 1-bit tamper on libnoble_parse.npkg
TAMPERED_PARSE="$WORK_DIR/libnoble_parse_tampered.npkg"
cp "$PARSE_NPKG" "$TAMPERED_PARSE"
flip_bit_at "$TAMPERED_PARSE" "$PARSE_EXEC_OFF"

PARSE_TAMPER_OUT="$WORK_DIR/parse_tamper_verdict.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_PARSE" --pubkey-json "$PUBKEY_JSON" > "$PARSE_TAMPER_OUT" 2>&1
PARSE_TAMPER_RC=$?
set -e
if [ "$PARSE_TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: noble-witness-check admitted a 1-bit tampered libnoble_parse.npkg!" >&2
  exit 1
fi
PARSE_TAMPER_ERR="$(grep -m1 '"error_code"' "$PARSE_TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
echo "[PASS] parse LMS verify-npkg rejected 1-bit tamper at offset ${PARSE_EXEC_OFF} (${PARSE_TAMPER_ERR})"

PARSE_KEYLESS_TAMPER_OUT="$WORK_DIR/parse_keyless_tamper.json"
set +e
"$WITNESS_BIN" verify-npkg --npkg "$TAMPERED_PARSE" --pinned-spec-manifest "$PARSE_SPEC_PINS" > "$PARSE_KEYLESS_TAMPER_OUT" 2>&1
PARSE_KEYLESS_TAMPER_RC=$?
set -e
if [ "$PARSE_KEYLESS_TAMPER_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: parse --pinned-spec-manifest admitted a 1-bit tampered libnoble_parse.npkg!" >&2
  exit 1
fi
PARSE_KEYLESS_TAMPER_ERR="$(grep -m1 '"error_code"' "$PARSE_KEYLESS_TAMPER_OUT" | sed -E 's/.*"error_code":[[:space:]]*"([^"]+)".*/\1/')"
echo "[PASS] parse keyless --pinned-spec-manifest rejected 1-bit tamper (${PARSE_KEYLESS_TAMPER_ERR})"

set +e
"$DEMO_BIN" --parse-only "$TAMPERED_PARSE" > /dev/null 2>&1
PARSE_DEMO_TAMPER_RC=$?
"$DEMO_BIN" --run-unadmitted --parse-only "$TAMPERED_PARSE" > /dev/null 2>&1
PARSE_DEMO_TAMPER_RUN_RC=$?
set -e
if [ "$PARSE_DEMO_TAMPER_RC" -eq 0 ] || [ "$PARSE_DEMO_TAMPER_RUN_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: the C loader accepted a 1-bit tampered libnoble_parse.npkg!" >&2
  exit 1
fi
echo "[PASS] noble_npkg_check_integrity() and noble_npkg_open_unadmitted() rejected 1-bit tampered libnoble_parse.npkg BEFORE PROT_EXEC mmap"

# 6c. 1-bit tamper on libnoble_crypto_fat.npkg (exec_text section starts at 4096-byte page boundary)
TAMPERED_FAT="$WORK_DIR/libnoble_crypto_fat_tampered.npkg"
cp "$FAT_NPKG" "$TAMPERED_FAT"
flip_bit_at "$TAMPERED_FAT" 4096

set +e
"$PACK_BIN" inspect-isa "$TAMPERED_FAT" --detect-host > /dev/null 2>&1
FAT_INSP_TAMPER_RC=$?
"$DEMO_BIN" --fat-only "$TAMPERED_FAT" > /dev/null 2>&1
FAT_DEMO_TAMPER_RC=$?
"$DEMO_BIN" --run-unadmitted --fat-only "$TAMPERED_FAT" > /dev/null 2>&1
FAT_DEMO_TAMPER_RUN_RC=$?
set -e
if [ "$FAT_INSP_TAMPER_RC" -eq 0 ] || [ "$FAT_DEMO_TAMPER_RC" -eq 0 ] || [ "$FAT_DEMO_TAMPER_RUN_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: 1-bit tampered libnoble_crypto_fat.npkg was accepted!" >&2
  exit 1
fi
echo "[PASS] libnoble_crypto_fat.npkg 1-bit tamper rejected fail-closed by noble-pack inspect-isa, noble_npkg_check_integrity() AND noble_npkg_open_unadmitted()"

# 6d. Default unreplayed refusal (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`)
UNREPLAYED_REFUSE_OUT="$WORK_DIR/unreplayed_refuse.json"
set +e
"$WITNESS_BIN" verify-npkg --release --npkg "$CRYPTO_NPKG" --pubkey-json "$PUBKEY_JSON" > "$UNREPLAYED_REFUSE_OUT" 2>&1
UNREPLAYED_RC=$?
set -e
if [ "$UNREPLAYED_RC" -eq 0 ]; then
  echo "[FAIL] SECURITY FAILURE: --release without base-ndjson/proof replay was admitted!" >&2
  exit 1
fi
echo "[PASS] --release without proof replay rejected fail-closed (E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT)"

# 6e. Dev CI LMS key refusal in release profile (`E_RELEASE_DEV_KEY_FORBIDDEN`)
if [ -e "$DEV_PUBKEY_JSON" ] && [ -n "$BASE_NDJSON" ]; then
  DEVKEY_REFUSE_OUT="$WORK_DIR/devkey_refuse.json"
  set +e
  "$WITNESS_BIN" verify-npkg --release --npkg "$CRYPTO_NPKG" --pubkey-json "$DEV_PUBKEY_JSON" \
    --base-ndjson "$BASE_NDJSON" > "$DEVKEY_REFUSE_OUT" 2>&1
  DEVKEY_RC=$?
  set -e
  if [ "$DEVKEY_RC" -eq 0 ] || ! grep -q "E_RELEASE_DEV_KEY_FORBIDDEN" "$DEVKEY_REFUSE_OUT"; then
    echo "[FAIL] SECURITY FAILURE: --release did not reject DEV_CI_LMS_PUBKEY_BLAKE3 with E_RELEASE_DEV_KEY_FORBIDDEN!" >&2
    cat "$DEVKEY_REFUSE_OUT" >&2
    exit 1
  fi
  echo "[PASS] --release rejected dev CI LMS key fail-closed (E_RELEASE_DEV_KEY_FORBIDDEN)"
fi

# 6f. 1-bit .nld1 / embedded proof_table tamper refusal in live replay mode
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ]; then
  TAMPERED_PROOF="$WORK_DIR/libnoble_crypto_proof_tampered.npkg"
  cp "$CRYPTO_NPKG" "$TAMPERED_PROOF"
  FILE_SZ="$(wc -c < "$TAMPERED_PROOF" | tr -d '[:space:]')"
  flip_bit_at "$TAMPERED_PROOF" $(( FILE_SZ - 1 ))
  PROOF_TAMPER_OUT="$WORK_DIR/proof_tamper.json"
  set +e
  "$WITNESS_BIN" verify-npkg --release --npkg "$TAMPERED_PROOF" "${CRYPTO_AUTH_ARGS[@]}" \
    --base-ndjson "$BASE_NDJSON" > "$PROOF_TAMPER_OUT" 2>&1
  PROOF_TAMPER_RC=$?
  set -e
  if [ "$PROOF_TAMPER_RC" -eq 0 ]; then
    echo "[FAIL] SECURITY FAILURE: 1-bit tampered embedded proof_table/.nld1 was admitted!" >&2
    exit 1
  fi
  echo "[PASS] 1-bit tampered embedded proof_table/.nld1 rejected fail-closed"
fi

# 6g. Pinned NOBLE_BASE_CLOSURE_BLAKE3 mismatch refusal (audit N3 negative control)
if [ "$ALLOW_UNREPLAYED_AUTH_ONLY" -eq 0 ] && [ -n "${NOBLE_BASE_CLOSURE_BLAKE3:-}" ]; then
  BAD_BASE_PIN="0000000000000000000000000000000000000000000000000000000000000000"
  if [ "$NOBLE_BASE_CLOSURE_BLAKE3" = "$BAD_BASE_PIN" ]; then
    BAD_BASE_PIN="ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
  fi
  BASE_PIN_REFUSE_OUT="$WORK_DIR/base_pin_refuse.json"
  set +e
  "$WITNESS_BIN" verify-npkg --release --npkg "$CRYPTO_NPKG" "${CRYPTO_AUTH_ARGS[@]}" \
    --base-ndjson "$BASE_NDJSON" --base-closure-blake3 "$BAD_BASE_PIN" > "$BASE_PIN_REFUSE_OUT" 2>&1
  BASE_PIN_RC=$?
  set -e
  if [ "$BASE_PIN_RC" -eq 0 ] || ! grep -q "E_NPKG_V3_BASE_CLOSURE_MISMATCH" "$BASE_PIN_REFUSE_OUT"; then
    echo "[FAIL] SECURITY FAILURE: mismatched --base-closure-blake3 was not rejected with E_NPKG_V3_BASE_CLOSURE_MISMATCH!" >&2
    cat "$BASE_PIN_REFUSE_OUT" >&2
    exit 1
  fi
  echo "[PASS] mismatched --base-closure-blake3 rejected fail-closed (E_NPKG_V3_BASE_CLOSURE_MISMATCH)"
fi

END_SEC="$(date +%s)"
ELAPSED=$(( END_SEC - START_SEC ))
echo ""
echo "=== ALL 6 CONSUMER VERIFICATION GATES PASSED (${ELAPSED}s) ==="
