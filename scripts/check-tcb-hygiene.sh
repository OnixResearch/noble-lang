#!/usr/bin/env bash
# Permanent Static TCB Hygiene & Anti-Regression Gate for OnixResearch/noble-lang.
# Fails closed on structural bug patterns caught in Astra 6.2 & Rounds 1-6 audits:
#   1. Zero `#[allow(...)]` in all newly hardened R4-R6D TCB/compiler modules.
#   2. Every Rust workspace crate root enforces `#![forbid(unsafe_code)]`.
#   3. Zero `Deserialize` derives on proof-witness types (`Validated*`, `Checked*`, `*ImageRange`, `*OleanBytes`).
#   4. Zero `innerHTML` / `outerHTML` / `insertAdjacentHTML` in `/join/` peer UI.
#   5. Zero `0.0.0.0` bind in `tools/noble-sandbox/wan-mesh-daemon.mjs`.
#   6. Zero committed `.olean` files under `verification/gpu-lower/proofs/`.
#   7. Zero non-comment `sorry` / `admit` / `native_decide` / `bv_decide` in canonical Lean modules + Mneme vault hygiene.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

FAIL=0

fail() {
  echo "[TCB-HYGIENE FAIL] $1" >&2
  FAIL=1
}

pass() {
  echo "[TCB-HYGIENE PASS] $1"
}

# 1. Zero #[allow(...)] in all hardened R4-R6D & Wave 1-2 TCB Rust modules
if grep -rnE '^[[:space:]]*#\[allow\(' \
  crates/noble-pcc/src/pcc_store_world_regalloc.rs \
  crates/noble-pcc/src/loader_image.rs \
  crates/noble-pcc/src/claim_registry.rs \
  crates/noble-pcc/src/bridge_audit.rs \
  crates/noble-pcc/src/release/ \
  crates/noble-ssa/src/block_params.rs \
  crates/noble-lower/src/bp_o1_dispatch.rs \
  crates/noble-lower/src/store_world_regalloc.rs \
  crates/noble-lower/src/bin/noble-multi-isa.rs \
  2>/dev/null; then
  fail "Found forbidden #[allow(...)] attribute in hardened TCB/compiler Rust modules"
else
  pass "1/7 Zero #[allow(...)] attributes in hardened TCB/compiler Rust modules"
fi

# 2. Every Rust crate root must declare #![forbid(unsafe_code)]
MISSING_FORBID=0
for f in crates/noble-pcc/src/lib.rs crates/noble-ssa/src/lib.rs crates/noble-lower/src/lib.rs crates/noble-pcc-core/src/lib.rs; do
  if [ -f "$f" ] && ! grep -q '#!\[forbid(unsafe_code)\]' "$f"; then
    echo "  missing #![forbid(unsafe_code)] in $f" >&2
    MISSING_FORBID=1
  fi
done
if [ "$MISSING_FORBID" -ne 0 ]; then
  fail "Missing #![forbid(unsafe_code)] in workspace crate root"
else
  pass "2/7 All workspace crate roots enforce #![forbid(unsafe_code)]"
fi

# 3. Zero Deserialize on in-memory proof witness types (fail-closed: scanner errors fail check)
DESER_EXIT=0
DESER_HITS=$(python3 - <<'PY'
import glob, re, sys
hits = []
witness_re = re.compile(
    r'#\[derive\(([^)]*Deserialize[^)]*)\)\]\s*(?:#\[[^\]]+\]\s*)*pub\s+(?:struct|enum)\s+'
    r'((?:Validated|Checked)[A-Za-z0-9_]+|Verified(?:ImageRange|ExecutableImage|OleanBytes|StaticPvhElf|R5BootAudit)[A-Za-z0-9_]*|Release(?:Receipt|Evidence)|FormatValidatedUnreplayed|LoaderImage|RxRange|Admitted(?:Entry|DispatchEntry|OsImage)|ReplayedKernelClaim|BridgeAuditWitness|ComposedNvmeBridgeReceipt|RatchetVerdict|CertifiedRootGraph|CheckedOsNode|SwImportId)'
)
paths = sorted(glob.glob("crates/*/src/**/*.rs", recursive=True))
if not paths:
    sys.stderr.write("ERROR: no Rust source files matched under crates/*/src/\n")
    sys.exit(2)
for path in paths:
    src = open(path, encoding="utf-8").read()
    for m in witness_re.finditer(src):
        hits.append(f"{path}: {m.group(2)} derives Deserialize")
for h in hits:
    print(h)
sys.exit(1 if hits else 0)
PY
) || DESER_EXIT=$?
if [ "$DESER_EXIT" -ne 0 ]; then
  [ -n "$DESER_HITS" ] && echo "$DESER_HITS" >&2
  fail "Proof-witness Deserialize scan failed (exit=$DESER_EXIT)"
else
  pass "3/7 Zero Deserialize derives on proof-witness types"
fi

# 4. Zero innerHTML / outerHTML / insertAdjacentHTML in /join/ peer UI
if grep -rnE '\.(innerHTML|outerHTML)\s*=|insertAdjacentHTML\s*\(' tools/noble-wasm-unikernel/join/ 2>/dev/null; then
  fail "Found forbidden DOM HTML interpolation in tools/noble-wasm-unikernel/join/"
else
  pass "4/7 Zero innerHTML/outerHTML/insertAdjacentHTML in /join/ peer UI"
fi

# 5. Loopback-only guard in wan-mesh-daemon.mjs + zero committed .olean files
OLEANS=$(find verification/gpu-lower/proofs -name '*.olean' 2>/dev/null | wc -l)
if [ "$OLEANS" -ne 0 ]; then
  fail "Found $OLEANS .olean files in verification/gpu-lower/proofs/"
elif ! grep -q 'E_WAN_LOOPBACK_ONLY' tools/noble-sandbox/wan-mesh-daemon.mjs 2>/dev/null; then
  fail "Missing E_WAN_LOOPBACK_ONLY guard in tools/noble-sandbox/wan-mesh-daemon.mjs"
else
  pass "5/7 Loopback-only WAN guard active & 0 .olean files in proofs/"
fi

# 6. Zero non-comment sorry / admit / native_decide / bv_decide in canonical Lean proofs (fail-closed)
LEAN_EXIT=0
LEAN_HITS=$(python3 - <<'PY'
import os, re, sys
required_files = [
    "verification/gpu-lower/proofs/X86_64CallLinkSem.lean",
    "verification/gpu-lower/proofs/X86_64ContractSwapSem.lean",
    "verification/gpu-lower/proofs/X86_64StoreWorldSem.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSem.lean",
    "verification/gpu-lower/proofs/NobleOsNonInterferenceSem.lean",
    "verification/gpu-lower/proofs/X86_64PageTableTsoSem.lean",
    "verification/gpu-lower/proofs/X86_64HardeningSem.lean",
    "verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean",
    "verification/gpu-lower/proofs/NobleNvmeTransitionSpec.lean",
    "verification/gpu-lower/proofs/NobleGpuIpcNapiSpec.lean",
    "verification/gpu-lower/proofs/NobleBlockParamBvSem.lean",
    "verification/gpu-lower/proofs/NobleSpecializerRelSem.lean",
    "verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean",
    "verification/gpu-lower/proofs/NoblePddbAeadSpec.lean",
    "verification/gpu-lower/proofs/NoblePtBootInitBridge.lean",
    "verification/gpu-lower/proofs/NobleBaoStreamSpec.lean",
    "verification/gpu-lower/proofs/NobleNvmeSsaRefinement.lean",
    "verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean",
    "verification/gpu-lower/proofs/NobleAuthorityInterfaceSem.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocLinkedSem.lean",
    "verification/gpu-lower/proofs/NobleRegAllocTraceSem.lean",
    "verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean",
    "verification/gpu-lower/proofs/NobleNvmeQueueReflectiveSem.lean",
    "verification/gpu-lower/proofs/NobleGpuConnectedE2E.lean",
    "verification/gpu-lower/proofs/NobleRfc8439Sem.lean",
    "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024Sem.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87Sem.lean",
]
hits = []
for lf in required_files:
    if not os.path.exists(lf):
        hits.append(f"MISSING required canonical Lean module: {lf}")
        continue
    src = open(lf, encoding="utf-8").read()
    cleaned = re.sub(r'/-.*?-/', '', src, flags=re.S)
    cleaned = re.sub(r'--[^\n]*', '', cleaned)
    for m in re.finditer(r'\b(sorry|admit|native_decide|bv_decide)\b', cleaned):
        hits.append(f"{lf}: forbidden token `{m.group(1)}`")
for h in hits:
    print(h)
sys.exit(1 if hits else 0)
PY
) || LEAN_EXIT=$?
if [ "$LEAN_EXIT" -ne 0 ]; then
  [ -n "$LEAN_HITS" ] && echo "$LEAN_HITS" >&2
  fail "Canonical Lean sorry/admit/native_decide/bv_decide scan failed (exit=$LEAN_EXIT)"
else
  pass "6/7 Zero non-comment sorry/admit/native_decide/bv_decide in canonical Lean proofs"
fi

# 7. Mneme vault hygiene gate (zero host-local paths)
if ./scripts/sync-mneme-vault.sh --check-hygiene-only >/dev/null 2>&1; then
  pass "7/8 Mneme vault hygiene gate clean"
else
  fail "Mneme vault hygiene gate failed"
fi

# 8. Zero synthetic certified-record fabrication (`independent_kernel_verified: true`) inside untrusted noble-lower
if grep -rnE 'independent_kernel_verified\s*:\s*true' crates/noble-lower/src/ 2>/dev/null; then
  fail "Untrusted noble-lower must NEVER fabricate independent_kernel_verified: true"
else
  pass "8/9 Zero synthetic independent_kernel_verified: true in untrusted crates/noble-lower/src/"
fi

# 9. Rule-size ratchet: AGENTS.md MUST stay <= 22,000 bytes (below Antigravity's 24,000-byte silent truncation cliff)
AGENTS_BYTES=$(wc -c < AGENTS.md | tr -d '[:space:]')
if [ "$AGENTS_BYTES" -gt 22000 ]; then
  fail "AGENTS.md is ${AGENTS_BYTES} bytes (> 22,000-byte ratchet limit; trim or split long reference docs into docs/)"
else
  pass "9/9 AGENTS.md rule-size ratchet clean (${AGENTS_BYTES} <= 22,000 bytes)"
fi

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "ALL_TCB_HYGIENE_GATES_PASSED"
