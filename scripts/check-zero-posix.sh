#!/usr/bin/env bash
set -euo pipefail

# Compile-time proof-by-construction gate ensuring ALL 9 Noble FCIS (#![no_std])
# Hexagonal functional cores + freestanding C99 .npkg core compile cleanly on
# zero-POSIX bare-metal targets with ZERO libc/nix/rustix/errno/POSIX deps.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

check_tree_zero_posix() {
  local label="$1"
  shift
  local out
  out="$(cargo tree --offline --frozen "$@")"
  if printf '%s\n' "$out" | grep -qE '\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]'; then
    echo "FAIL [$label]: forbidden POSIX/OS crate detected in #![no_std] dependency tree:" >&2
    printf '%s\n' "$out" | grep -E '\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]' >&2
    exit 1
  fi
  echo "  PASS [$label]: zero libc/nix/rustix/errno/signal-hook/uds"
}

echo "=== [1/7] Workspace #![no_std]+alloc cores (6 crates) on x86_64-unknown-none, aarch64-unknown-none & riscv64gc-unknown-none-elf ==="
for tgt in x86_64-unknown-none aarch64-unknown-none riscv64gc-unknown-none-elf; do
  cargo check --offline --frozen -Z build-std=core,alloc --no-default-features --target "$tgt" \
    -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core -p noble-store-core -p noble-embed
  echo "  PASS: workspace 6 #![no_std] crates on $tgt"
done

echo "=== [2/7] Standalone FCIS #![no_std]+alloc tool cores (4 tools) on x86_64-unknown-none & aarch64-unknown-none ==="
for manifest in \
  tools/noble-pack/Cargo.toml \
  tools/noble-execd/Cargo.toml \
  tools/noble-human-signer/Cargo.toml \
  tools/noble-agent-firewall/Cargo.toml; do
  for tgt in x86_64-unknown-none aarch64-unknown-none; do
    cargo check --offline --frozen -Z build-std=core,alloc --no-default-features \
      --manifest-path "$manifest" --lib --target "$tgt"
  done
  echo "  PASS: $manifest on x86_64-unknown-none & aarch64-unknown-none"
done

echo "=== [3/7] Zero-POSIX Cargo dependency tree ban (all 10 #![no_std] crates/tools) ==="
check_tree_zero_posix "workspace-6" --no-default-features \
  -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core -p noble-store-core -p noble-embed
check_tree_zero_posix "noble-pack" --no-default-features --manifest-path tools/noble-pack/Cargo.toml
check_tree_zero_posix "noble-execd" --no-default-features --manifest-path tools/noble-execd/Cargo.toml
check_tree_zero_posix "noble-human-signer" --no-default-features --manifest-path tools/noble-human-signer/Cargo.toml
check_tree_zero_posix "noble-agent-firewall" --no-default-features --manifest-path tools/noble-agent-firewall/Cargo.toml

echo "=== [4/7] Freestanding C99 noble_npkg_core.h + bare-metal port (3 zero-POSIX targets) ==="
FS_CLANG="${NOBLE_FREESTANDING_CLANG:-/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang}"
if [ ! -x "$FS_CLANG" ]; then
  echo "FAIL: unwrapped freestanding clang not found at $FS_CLANG (set NOBLE_FREESTANDING_CLANG)" >&2
  exit 1
fi
for tgt in x86_64-unknown-none aarch64-unknown-none wasm32-unknown-unknown; do
  "$FS_CLANG" -ffreestanding -nostdlib -std=c99 -Wall -Wextra -Werror \
    -DNOBLE_FREESTANDING_TEST -Itools/noble-pack/include \
    -target "$tgt" -c examples/ff-consumer-demo/test_freestanding_npkg.c -o /dev/null
  echo "  PASS: $tgt (-ffreestanding -nostdlib -std=c99 -Werror)"
done

echo "=== [5/7] Pure #![no_std] core unit tests (--no-default-features) ==="
cargo test --offline --frozen --no-default-features -p noble-verify-core -p noble-store-core -p noble-embed --lib
cargo test --offline --frozen --no-default-features --manifest-path tools/noble-pack/Cargo.toml --lib
cargo test --offline --frozen --no-default-features --manifest-path tools/noble-execd/Cargo.toml --lib
cargo test --offline --frozen --no-default-features --manifest-path tools/noble-human-signer/Cargo.toml --lib

echo "=== [6/7] Zero-POSIX Hexagonal MCP Firewall port tests (--no-default-features) ==="
cargo test --offline --frozen --no-default-features --manifest-path tools/noble-agent-firewall/Cargo.toml --test zero_posix_ports

echo "=== [7/7] All 10 FCIS #![no_std] cores + 3-target freestanding C99 verified ==="
echo "ALL_ZERO_POSIX_COMPILE_GATES_PASSED"
