#!/usr/bin/env bash
# Noble Terrane-Inspired Fail-Closed Correctness & Anti-Cheating Gate (`autoresearch.checks.sh`).
#
# Runs all 5 mandatory TCB, ledger, static-lint, verifier, and spec-dossier gates:
#   1. ./scripts/check-tcb-hygiene.sh (12/12)
#   2. cargo run --offline --locked -p noble-ci-gates --bin noble-ci-gates -- check-tcb-rule-ledger (31/31)
#   3. cargo-octet check (0 errors)
#   4. cargo test --offline --locked -p noble-witness-check
#   5. cargo run --offline --locked -p noble-spec-dossier -- verify-all --allow-legacy-v1 --json
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"
export LC_ALL=C

prepend_if_dir() {
  if [[ -d "$1" ]]; then
    PATH="$1:$PATH"
  fi
}

# Ensure pinned Nix toolchain dirs are on PATH in clean non-interactive shells
if ! command -v python3 >/dev/null 2>&1; then
  for d in /nix/store/*-python3-3.13.*-env/bin /nix/store/*-python3-3.14.*-env/bin /nix/store/*-python3-3.*/bin; do
    if [[ -x "$d/python3" ]]; then
      prepend_if_dir "$d"
      break
    fi
  done
fi
if ! command -v bun >/dev/null 2>&1; then
  prepend_if_dir /nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin
fi
if ! command -v lean >/dev/null 2>&1; then
  prepend_if_dir /nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin
fi
if ! command -v cargo >/dev/null 2>&1; then
  for d in \
    /nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin \
    /nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin \
    "${HOME}/.rustup/toolchains/nightly-2026-03-21-x86_64-unknown-linux-gnu/bin"; do
    if [[ -x "$d/cargo" ]]; then
      prepend_if_dir "$d"
      break
    fi
  done
fi
export PATH

# Use worktree-local target dir by default to avoid build-dir lock contention across agents
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target}"

echo "=== [1/5] TCB Hygiene & Production-LOC Ratchet ==="
./scripts/check-tcb-hygiene.sh

echo "=== [2/5] TCB Rule Ledger & Bedrock Lock (31/31) ==="
LEDGER_OUT="$(cargo run --offline --locked -p noble-ci-gates --bin noble-ci-gates -- check-tcb-rule-ledger)"
echo "$LEDGER_OUT"
python3 -c '
import json, sys
r = json.loads(sys.argv[1])
if r.get("status") != "passed" or r.get("rules_verified") != 31 or r.get("tcb_lock_verified") is not True:
    sys.stderr.write("FAIL: TCB rule ledger did not achieve 31/31 passed\n")
    sys.exit(1)
' "$LEDGER_OUT"

echo "=== [3/5] cargo-octet Static Policy Gate (0 Errors) ==="
OCTET_OUT="$(cargo-octet check 2>&1)"
echo "$OCTET_OUT"
if ! printf '%s\n' "$OCTET_OUT" | grep -qE '^Errors:[[:space:]]+0$'; then
  echo "FAIL: cargo-octet check did not report Errors: 0" >&2
  exit 1
fi

echo "=== [4/5] Standalone Zero-Compiler-Dep Verifier Tests (noble-witness-check) ==="
cargo test --offline --locked -p noble-witness-check

echo "=== [5/5] 4-Layer Spec Dossier & M1 Subsumption Verification ==="
cargo run --offline --locked -p noble-spec-dossier -- verify-all --allow-legacy-v1 --json

echo "=== AUTORESEARCH_CHECKS_ALL_PASSED (5/5) ==="
