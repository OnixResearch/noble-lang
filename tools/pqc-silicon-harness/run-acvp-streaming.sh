#!/usr/bin/env bash
# Reproducible Live AMD Zen 5 PROT_NONE Guard-Page + Poisoned-Stack (0xA5A5A5A5DEADBEEF)
# + Callee-Saved-Canary Silicon Parity Runner for Track 4 ACVP Codec & Streaming BLAKE3 Kernels
# (3 pure-.nssa kernels x SW/regalloc = 6 x86-64 ELF64 .so binaries).
#
# Usage:
#   tools/pqc-silicon-harness/run-acvp-streaming.sh [--noble-lower <PATH>] [--cc <CC>] [--build-dir <DIR>]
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
  elif [ -x "${CARGO_TARGET_DIR:-$HOME/.cargo-target}/release/noble-lower" ]; then
    NOBLE_LOWER="${CARGO_TARGET_DIR:-$HOME/.cargo-target}/release/noble-lower"
  elif command -v noble-lower >/dev/null 2>&1; then
    NOBLE_LOWER="$(command -v noble-lower)"
  else
    echo "ERROR: noble-lower not found; pass --noble-lower <PATH>" >&2
    exit 1
  fi
fi

if [ -z "$CC_BIN" ]; then
  if [ -x "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang" ]; then
    CC_BIN="/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang"
  elif command -v clang >/dev/null 2>&1; then
    CC_BIN="$(command -v clang)"
  elif command -v cc >/dev/null 2>&1; then
    CC_BIN="$(command -v cc)"
  else
    echo "ERROR: C compiler not found; set CC or pass --cc <CC>" >&2
    exit 1
  fi
fi

if [ -z "$BUILD_DIR" ]; then
  BUILD_DIR="$(mktemp -d "${TMPDIR:-/var/tmp}/noble-acvp-silicon.XXXXXX")"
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
  mlkem1024_acvp_codec
  mldsa87_acvp_codec
  blake3_streaming_tree
)

echo "[acvp-silicon] Compiling ${#KERNELS[@]} pure .nssa kernels (SW + regalloc = 6 x86-64 ELF64 .so)..."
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

echo "[acvp-silicon] Building PROT_NONE + poisoned-stack (0xA5A5A5A5DEADBEEF) harness with $CC_BIN..."
"$CC_BIN" -O2 -Wall -Wextra -o "$BUILD_DIR/acvp_streaming_parity" "$HARNESS_DIR/acvp_streaming_parity.c" -ldl

echo "[acvp-silicon] Running Track 4 (FIPS 203/204 ACVP Codecs + Multi-Chunk Streaming BLAKE3)..."
"$BUILD_DIR/acvp_streaming_parity" "$BUILD_DIR"
