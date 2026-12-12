#!/usr/bin/env bash
# Diagnostic check of ONE Lean proof module against an already-built base .olean directory:
# compile it (output outside the repository), then require every `theorem` it declares to
# depend only on `propext`, `Classical.choice` and `Quot.sound`.
#
# This uses whatever Lean binary it is given and Lean's own kernel only. It is NOT the
# release-custody triple-kernel replay (`nanoda_bin`, `con-ron`, `leanchecker-paranoid`).
#
# Usage:
#   scripts/lean-diagnostic-module-check.sh --lean-bin <lean> --olean-dir <dir> \
#       --module <Module> [--expect-theorems <n>]
set -euo pipefail

lean_bin="" olean_dir="" module="" expect=""
while [ $# -gt 0 ]; do
  case "$1" in
    --lean-bin) lean_bin="$2"; shift 2 ;;
    --olean-dir) olean_dir="$2"; shift 2 ;;
    --module) module="$2"; shift 2 ;;
    --expect-theorems) expect="$2"; shift 2 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done
if [ -z "$lean_bin" ] || [ -z "$olean_dir" ] || [ -z "$module" ]; then
  echo "usage: $0 --lean-bin <lean> --olean-dir <dir> --module <Module> [--expect-theorems <n>]" >&2
  exit 2
fi

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
proofs_dir="$repo_root/verification/gpu-lower/proofs"
src="$proofs_dir/$module.lean"
[ -f "$src" ] || { echo "missing $src" >&2; exit 2; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

echo "[lean-diagnostic] compiling $module"
LEAN_PATH="$olean_dir" "$lean_bin" -R "$proofs_dir" -o "$work/$module.olean" "$src"

# Top-level theorems of the module's namespace (the module must declare `namespace <Module>`).
mapfile -t theorems < <(grep -E '^theorem [A-Za-z0-9_]+' "$src" | awk '{print $2}')
if [ "${#theorems[@]}" -eq 0 ]; then
  echo "ERROR: $module declares no top-level theorem" >&2
  exit 1
fi
if [ -n "$expect" ] && [ "${#theorems[@]}" -ne "$expect" ]; then
  echo "ERROR: $module declares ${#theorems[@]} theorems, expected $expect" >&2
  exit 1
fi

{
  echo "import $module"
  for t in "${theorems[@]}"; do echo "#print axioms $module.$t"; done
} > "$work/Audit.lean"
audit="$(LEAN_PATH="$olean_dir:$work" "$lean_bin" "$work/Audit.lean" 2>&1 | tr '\n' ' ')"

# Every report must be present, and no axiom outside the permitted three may appear anywhere.
for t in "${theorems[@]}"; do
  if ! printf '%s' "$audit" | grep -q "'$module.$t' depends on axioms:\|'$module.$t' does not depend on any axioms"; then
    echo "ERROR: no axiom report for $module.$t" >&2
    printf '%s\n' "$audit" >&2
    exit 1
  fi
done
used="$(printf '%s' "$audit" | grep -oE 'depends on axioms: \[[^]]*\]' | sed -E 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u)"
for ax in $used; do
  case "$ax" in
    propext|Classical.choice|Quot.sound) ;;
    *) echo "ERROR: $module uses unpermitted axiom \`$ax\`" >&2; exit 1 ;;
  esac
done
echo "[lean-diagnostic] $module: ${#theorems[@]} theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}"
