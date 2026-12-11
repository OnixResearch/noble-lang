#!/usr/bin/env bash
# build-consumer-bundle.sh — Reproducible Noble x86_64-linux Consumer Tarball Builder
#
# Builds a self-contained, zero-Nix / zero-Lean / zero-Rust consumer tarball:
#   <out-dir>/noble-<version>-x86_64-linux-consumer.tar.gz + BLAKE3SUMS
#
# Contents:
#   - lib/libnoble_crypto.npkg       (14 symbols, 12,967 B .text, 0 B unverified RX)
#   - bin/noble-witness-check        (standalone zero-compiler-dep PCC verifier)
#   - include/{noble_npkg.h,noble_crypto.h}
#   - pins/{spec-pins.json,dev-ci-lms-pubkey.json}
#   - examples/ff-consumer-demo/{demo.c,Makefile,README.md}
#   - verify-and-run.sh              (60-second turnkey verify + compile + run + tamper test)
#
# Usage:
#   ./tools/noble-release/build-consumer-bundle.sh [--out-dir <DIR>] [--version <VER>]
#       [--witness-bin <PATH>] [--pack-bin <PATH>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

OUT_DIR="$REPO_ROOT/dist"
VERSION="v0.1-alpha"
WITNESS_BIN=""
PACK_BIN=""

while [ $# -gt 0 ]; do
  case "$1" in
    --out-dir)
      OUT_DIR="$2"
      shift 2
      ;;
    --version)
      VERSION="$2"
      shift 2
      ;;
    --witness-bin)
      WITNESS_BIN="$2"
      shift 2
      ;;
    --pack-bin)
      PACK_BIN="$2"
      shift 2
      ;;
    --help|-h)
      sed -n '2,20p' "$0"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

BUN_BIN="${NOBLE_BUN_BIN:-$(command -v bun 2>/dev/null || true)}"
if [ -z "$BUN_BIN" ] || [ ! -x "$BUN_BIN" ]; then
  echo "ERROR: 'bun' not found on PATH (run inside 'nix develop' or set NOBLE_BUN_BIN)" >&2
  exit 1
fi

CARGO_BIN="${NOBLE_CARGO_BIN:-$(command -v cargo 2>/dev/null || true)}"

resolve_cargo_target_dir() {
  if [ -n "${CARGO_TARGET_DIR:-}" ]; then
    printf '%s\n' "$CARGO_TARGET_DIR"
    return 0
  fi
  local meta
  meta="$("$CARGO_BIN" metadata --format-version 1 --no-deps --offline --manifest-path "$REPO_ROOT/Cargo.toml" 2>/dev/null || true)"
  local parsed
  parsed="$(printf '%s' "$meta" | sed -nE 's/.*"target_directory":"([^"]+)".*/\1/p')"
  if [ -n "$parsed" ]; then
    printf '%s\n' "$parsed"
  else
    printf '%s\n' "$REPO_ROOT/target"
  fi
}

if [ -z "$WITNESS_BIN" ]; then
  if [ -z "$CARGO_BIN" ] || [ ! -x "$CARGO_BIN" ]; then
    echo "ERROR: 'cargo' not found on PATH (run inside 'nix develop' or pass --witness-bin)" >&2
    exit 1
  fi
  echo "[1/4] Building release noble-witness-check..."
  (cd "$REPO_ROOT" && "$CARGO_BIN" build --offline --locked --release -p noble-witness-check)
  TARGET_DIR="$(resolve_cargo_target_dir)"
  WITNESS_BIN="$TARGET_DIR/release/noble-witness-check"
fi
if [ ! -x "$WITNESS_BIN" ]; then
  echo "ERROR: noble-witness-check binary not executable: $WITNESS_BIN" >&2
  exit 1
fi

if [ -z "$PACK_BIN" ]; then
  if [ -z "$CARGO_BIN" ] || [ ! -x "$CARGO_BIN" ]; then
    echo "ERROR: 'cargo' not found on PATH (run inside 'nix develop' or pass --pack-bin)" >&2
    exit 1
  fi
  echo "[2/4] Building release noble-pack..."
  TARGET_DIR="$(resolve_cargo_target_dir)"
  PACK_TARGET_DIR="$TARGET_DIR/noble-pack"
  (cd "$REPO_ROOT" && "$CARGO_BIN" build --offline --locked --release --manifest-path tools/noble-pack/Cargo.toml --target-dir "$PACK_TARGET_DIR")
  PACK_BIN="$PACK_TARGET_DIR/release/noble-pack"
fi
if [ ! -x "$PACK_BIN" ]; then
  echo "ERROR: noble-pack binary not executable: $PACK_BIN" >&2
  exit 1
fi

WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

BUNDLE_NAME="noble-${VERSION}-x86_64-linux-consumer"
STAGE_DIR="$WORK_DIR/$BUNDLE_NAME"
mkdir -p "$STAGE_DIR/bin" "$STAGE_DIR/include" "$STAGE_DIR/lib" "$STAGE_DIR/pins" "$STAGE_DIR/examples/ff-consumer-demo"

echo "[3/4] Building fresh 14-symbol libnoble_crypto.npkg + pins/spec-pins.json..."
ARTIFACT_META="$("$BUN_BIN" "$SCRIPT_DIR/prepare-bundle-artifacts.mjs" \
  --stage-dir "$STAGE_DIR" \
  --witness-bin "$WITNESS_BIN" \
  --pack-bin "$PACK_BIN")"

install -m 0755 "$WITNESS_BIN" "$STAGE_DIR/bin/noble-witness-check"
if command -v strip >/dev/null 2>&1; then
  strip --strip-unneeded "$STAGE_DIR/bin/noble-witness-check" 2>/dev/null || true
fi

install -m 0644 "$REPO_ROOT/tools/noble-pack/include/noble_npkg.h" "$STAGE_DIR/include/noble_npkg.h"
install -m 0644 "$REPO_ROOT/tools/noble-crypto-so/include/noble_crypto.h" "$STAGE_DIR/include/noble_crypto.h"
install -m 0644 "$REPO_ROOT/examples/ff-consumer-demo/demo.c" "$STAGE_DIR/examples/ff-consumer-demo/demo.c"
install -m 0644 "$REPO_ROOT/examples/ff-consumer-demo/Makefile" "$STAGE_DIR/examples/ff-consumer-demo/Makefile"
install -m 0644 "$REPO_ROOT/examples/ff-consumer-demo/README.md" "$STAGE_DIR/examples/ff-consumer-demo/README.md"
install -m 0755 "$SCRIPT_DIR/verify-and-run.sh" "$STAGE_DIR/verify-and-run.sh"

# Normalize timestamps inside staging directory for deterministic archive packaging
find "$STAGE_DIR" -exec touch -h -d '2026-01-01T00:00:00Z' {} + 2>/dev/null || true

mkdir -p "$OUT_DIR"
TARBALL_NAME="${BUNDLE_NAME}.tar.gz"
TARBALL_PATH="$OUT_DIR/$TARBALL_NAME"

echo "[4/4] Packaging reproducible tarball: $TARBALL_PATH"
if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
  tar --sort=name \
      --mtime='UTC 2026-01-01 00:00:00' \
      --owner=0 --group=0 --numeric-owner \
      -cf - -C "$WORK_DIR" "$BUNDLE_NAME" | gzip -n -9 > "$TARBALL_PATH"
else
  tar -cf - -C "$WORK_DIR" "$BUNDLE_NAME" | gzip -n -9 > "$TARBALL_PATH"
fi

if command -v b3sum >/dev/null 2>&1; then
  (cd "$OUT_DIR" && b3sum "$TARBALL_NAME" > BLAKE3SUMS)
else
  TARBALL_B3_HEX="$("$BUN_BIN" "$SCRIPT_DIR/prepare-bundle-artifacts.mjs" --blake3-file "$TARBALL_PATH")"
  printf '%s  %s\n' "$TARBALL_B3_HEX" "$TARBALL_NAME" > "$OUT_DIR/BLAKE3SUMS"
fi

TARBALL_BYTES="$(wc -c < "$TARBALL_PATH" | tr -d '[:space:]')"
TARBALL_BLAKE3="$(awk '{print $1}' "$OUT_DIR/BLAKE3SUMS")"

echo ""
echo "Consumer release bundle ready:"
echo "  tarball: $TARBALL_PATH"
echo "  size:    ${TARBALL_BYTES} bytes"
echo "  blake3:  ${TARBALL_BLAKE3}"
echo "  sums:    $OUT_DIR/BLAKE3SUMS"
echo "$ARTIFACT_META"
