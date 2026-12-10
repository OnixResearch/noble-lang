#!/usr/bin/env bash
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
LEAN_PROOF="$REPO_ROOT/verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean"

BUN_BIN="${BUN:-/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun}"
CC_BIN="${CC:-/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang}"
TRANSFERS="${1:-2000000}"
PROD_CPU="${2:-0}"
CONS_CPU="${3:-2}"

TMP_DIR="$(mktemp -d /tmp/noble-smp-spsc-bench.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

"$BUN_BIN" "$BENCH_DIR/extract_bytes.mjs" "$LEAN_PROOF" "$TMP_DIR/smp_spsc_bytes.h"
"$CC_BIN" -std=c99 -O2 -Wall -Wextra -Werror -pthread \
  -I"$TMP_DIR" \
  "$BENCH_DIR/smp_tso_spsc_bench.c" \
  -o "$TMP_DIR/smp_tso_spsc_bench"

"$TMP_DIR/smp_tso_spsc_bench" "$TRANSFERS" "$PROD_CPU" "$CONS_CPU"
