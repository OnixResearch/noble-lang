#!/usr/bin/env bash
set -euo pipefail

# Compile-time proof-by-construction gate ensuring Noble's core verification,
# SSA AST/Merkle, ELF64 loader-view, .npkg container, and MCP firewall logic
# never regress into POSIX, libc, or host OS dependencies.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== [1/5] Bare-metal Rust #![no_std] + alloc (x86_64-unknown-none) ==="
cargo check --offline -Z build-std=core,alloc --target x86_64-unknown-none \
  -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core

echo "=== [2/5] Bare-metal Rust #![no_std] + alloc (aarch64-unknown-none) ==="
cargo check --offline -Z build-std=core,alloc --target aarch64-unknown-none \
  -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core

echo "=== [3/5] Zero-POSIX Cargo dependency tree ban ==="
TREE_OUT="$(cargo tree --offline -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core)"
if printf '%s\n' "$TREE_OUT" | grep -qE '\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]'; then
  echo "FAIL: forbidden POSIX/OS crate detected in #![no_std] core dependency tree:" >&2
  printf '%s\n' "$TREE_OUT" | grep -E '\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]' >&2
  exit 1
fi
echo "PASS: zero libc/nix/rustix/errno/signal-hook/uds in #![no_std] core crates"

echo "=== [4/5] Freestanding C99 noble_npkg_core.h + bare-metal port (3 zero-POSIX targets) ==="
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

echo "=== [5/5] Zero-POSIX Hexagonal MCP Firewall (--no-default-features) ==="
cargo check --offline --no-default-features --manifest-path tools/noble-agent-firewall/Cargo.toml --lib
cargo test --offline --no-default-features --manifest-path tools/noble-agent-firewall/Cargo.toml --test zero_posix_ports

echo "ALL_ZERO_POSIX_COMPILE_GATES_PASSED"
