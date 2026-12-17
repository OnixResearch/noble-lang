#!/usr/bin/env bash
# Permanent Static TCB Hygiene & Anti-Regression Gate for OnixResearch/noble-lang.
# Fails closed on structural bug patterns caught in Astra 6.2 & Rounds 1-6 audits:
#   1. Zero `#[allow(...)]` in all newly hardened R4-R6D, PQC LMS, SpecProfileManifest, and noble-pcc-core TCB modules.
#   2. Every Rust workspace crate root enforces `#![forbid(unsafe_code)]`.
#   3. Zero `Deserialize` derives on proof-witness types (`Validated*`, `Checked*`, `Verified*`, `Release*`, etc.).
#   4. Zero `innerHTML` / `outerHTML` / `insertAdjacentHTML` in `/join/` peer UI.
#   5. Zero `0.0.0.0` bind in `tools/noble-sandbox/wan-mesh-daemon.mjs` + zero committed `.olean` files.
#   6. Zero non-comment `sorry` / `admit` / `native_decide` / `bv_decide` in canonical Lean modules.
#   7. Mneme vault hygiene gate (zero host-local paths).
#   8. Zero synthetic `independent_kernel_verified: true` in untrusted `crates/noble-lower/src/`.
#   9. Rule-size ratchet: `AGENTS.md` <= 22,000 bytes.
#  10. Downward production-LOC ceiling ratchet on `crates/noble-pcc/src/` (one-way TCB shrinkage ceiling).
#  11. Zero-POSIX Core & Freestanding C99 enforcement.
#  12. JavaScript stop-adding ratchet & website-closure containment (`<= 29` tracked `.mjs` files).
#  13. Hardcoded `/nix/store/<hash>-...` pure-sandbox anti-regression ratchet across `crates/**/*.rs`.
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

# 1. Zero #[allow(...)] across ALL of crates/noble-pcc/src/ plus hardened Wave 1-16 TCB/test/tool Rust modules
if grep -rnE '^[[:space:]]*#\[allow\(' \
  crates/noble-pcc/src/ \
  crates/noble-pcc/tests/mlkem1024_option_b_proof.rs \
  crates/noble-pcc/tests/mlkem1024_poly_option_b_proof.rs \
  crates/noble-pcc/tests/mldsa87_option_b_proof.rs \
  crates/noble-pcc/tests/mldsa87_poly_option_b_proof.rs \
  crates/noble-pcc/tests/keccak_f1600_option_b_proof.rs \
  crates/noble-pcc/tests/poly1305_option_b_proof.rs \
  crates/noble-pcc/tests/poly1305_fast_byte_proof.rs \
  crates/noble-pcc/tests/option_b_facade.rs \
  crates/noble-pcc/tests/option_b_linked_callee_proof.rs \
  crates/noble-pcc/tests/ct_leakage_and_isa_conformance.rs \
  crates/noble-pcc/tests/anneal_preflight_boundary.rs \
  crates/noble-pcc/tests/kernel_arena_exploits.rs \
  crates/noble-pcc/tests/mean_bean_polyglot_probe.rs \
  crates/noble-pcc/tests/option_b_streaming_ndjson.rs \
  crates/noble-pcc/tests/option_b_delta_cache.rs \
  crates/noble-pcc/tests/chacha20_poly1305_e2e_proof.rs \
  crates/noble-pcc/tests/cnsa2_e2e_composed_proofs.rs \
  crates/noble-pcc/tests/sha3_shake_e2e_proof.rs \
  crates/noble-pcc/tests/cnsa2_channel_e2e_proof.rs \
  crates/noble-pcc/tests/smp_tso_spsc_e2e_proof.rs \
  crates/noble-pcc/tests/smp_crypto_pipeline_e2e_proof.rs \
  tools/noble-iroh-store/src/ \
  tools/noble-iroh-store/tests/ \
  tools/noble-chaoscontrol-dst/src/ \
  tools/noble-compiler-lab-bench/src/ \
  tools/noble-human-signer/src/ \
  tools/noble-pack/src/ \
  tools/noble-agent-firewall/src/ \
  crates/noble-pcc-elf-core/src/ \
  crates/noble-pcc-core/src/ \
  crates/noble-verify-core/src/ \
  crates/noble-ssa-ast/src/ \
  crates/noble-witness-check/src/ \
  crates/noble-ssa/src/block_params.rs \
  crates/noble-ssa/src/sw_merkle_bridge.rs \
  crates/noble-embed/src/ \
  crates/noble-research/src/ \
  crates/noble-ci-gates/src/ \
  crates/noble-spec-dossier/src/ \
  crates/noble-spec-dossier/tests/ \
  crates/noble-tools/src/ \
  crates/noble-tools/tests/ \
  crates/noble-store-core/src/ \
  crates/noble-store-core/tests/ \
  crates/noble-workflow-tools/src/ \
  crates/noble-workflow-tools/tests/ \
  crates/noble-lower/src/bp_o1_dispatch.rs \
  crates/noble-lower/src/store_world_regalloc.rs \
  crates/noble-lower/src/store_world_superopt.rs \
  crates/noble-lower/src/store_world_emit.rs \
  crates/noble-lower/src/nssa_call_emit.rs \
  crates/noble-lower/src/avx2_emit.rs \
  crates/noble-lower/src/literal_find_avx2.rs \
  crates/noble-lower/src/x86_typed.rs \
  crates/noble-lower/tests/x86_typed_differential.rs \
  crates/noble-lower/src/bin/noble-multi-isa.rs \
  2>/dev/null; then
  fail "Found forbidden #[allow(...)] attribute in hardened TCB/compiler Rust modules"
else
  pass "1/13 Zero #[allow(...)] attributes in hardened TCB/compiler Rust modules"
fi

# 2. Every Rust crate root must declare #![forbid(unsafe_code)]
MISSING_FORBID=0
for f in crates/noble-pcc/src/lib.rs crates/noble-witness-check/src/lib.rs crates/noble-witness-check/src/main.rs crates/noble-ssa-ast/src/lib.rs crates/noble-ssa/src/lib.rs crates/noble-lower/src/lib.rs crates/noble-pcc-elf-core/src/lib.rs crates/noble-pcc-core/src/lib.rs crates/noble-embed/src/lib.rs crates/noble-research/src/lib.rs crates/noble-ci-gates/src/lib.rs crates/noble-ci-gates/src/main.rs crates/noble-spec-dossier/src/lib.rs crates/noble-spec-dossier/src/main.rs crates/noble-tools/src/lib.rs crates/noble-tools/src/main.rs crates/noble-workflow-tools/src/lib.rs crates/noble-workflow-tools/src/main.rs crates/noble-store-core/src/lib.rs; do
  if [ -f "$f" ] && ! grep -q '#!\[forbid(unsafe_code)\]' "$f"; then
    echo "  missing #![forbid(unsafe_code)] in $f" >&2
    MISSING_FORBID=1
  fi
done
if [ "$MISSING_FORBID" -ne 0 ]; then
  fail "Missing #![forbid(unsafe_code)] in workspace crate root"
else
  pass "2/13 All workspace crate roots enforce #![forbid(unsafe_code)]"
fi

# 3. Zero Deserialize on in-memory proof witness types (fail-closed: scanner errors fail check)
DESER_EXIT=0
DESER_HITS=$(python3 - <<'PY'
import glob, re, sys
hits = []
witness_re = re.compile(
    r'#\[derive\(([^)]*Deserialize[^)]*)\)\]\s*(?:#\[[^\]]+\]\s*)*pub\s+(?:struct|enum)\s+'
    r'((?:Validated|Checked)[A-Za-z0-9_]+|Verified(?:ImageRange|ExecutableImage|OleanBytes|StaticPvhElf|R5BootAudit|SpecProfileManifest|LmsDossierApproval|LmsReceiptSignature|LmsSignature|ContractBinding|PccAdmission|BoundaryLedger|WitnessCheck|ManifestWitness|ReceiptWitness|PackageSoWitness|OptionBExportWitness)[A-Za-z0-9_]*|Release(?:Receipt|Evidence)|FormatValidatedUnreplayed|LoaderImage|RxRange|Admitted(?:Entry|DispatchEntry|OsImage|CalleeOlean)|ReplayedKernelClaim|BridgeAuditWitness|ComposedNvmeBridgeReceipt|RatchetVerdict|CertifiedRootGraph|CheckedOsNode|SwImportId|BoundaryAuditLedger|OfflineBoundaryAuditReport|PreflightReport)'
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
  pass "3/13 Zero Deserialize derives on proof-witness types"
fi

# 4. Zero innerHTML / outerHTML / insertAdjacentHTML in /join/ peer UI
if grep -rnE '\.(innerHTML|outerHTML)\s*=|insertAdjacentHTML\s*\(' tools/noble-wasm-unikernel/join/ 2>/dev/null; then
  fail "Found forbidden DOM HTML interpolation in tools/noble-wasm-unikernel/join/"
else
  pass "4/13 Zero innerHTML/outerHTML/insertAdjacentHTML in /join/ peer UI"
fi

# 5. Loopback-only guard in crates/noble-workflow-tools/src/sandbox.rs + zero committed .olean files
OLEANS=$(find verification/gpu-lower/proofs -name '*.olean' 2>/dev/null | wc -l)
if [ "$OLEANS" -ne 0 ]; then
  fail "Found $OLEANS .olean files in verification/gpu-lower/proofs/"
elif ! grep -q 'E_WAN_LOOPBACK_ONLY' crates/noble-workflow-tools/src/sandbox.rs 2>/dev/null; then
  fail "Missing E_WAN_LOOPBACK_ONLY guard in crates/noble-workflow-tools/src/sandbox.rs"
else
  pass "5/13 Loopback-only WAN guard active & 0 .olean files in proofs/"
fi

# 6. Zero non-comment sorry / admit / native_decide / bv_decide in canonical Lean proofs (fail-closed)
LEAN_EXIT=0
LEAN_HITS=$(python3 - <<'PY'
import glob, os, re, sys
required_files = [
    "verification/gpu-lower/proofs/X86_64MemSem.lean",
    "verification/gpu-lower/proofs/X86_64LoopInv.lean",
    "verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean",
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
    "verification/gpu-lower/proofs/NobleOptionBTactics.lean",
    "verification/gpu-lower/proofs/NobleRfc8439LoopByteProof.lean",
    "verification/gpu-lower/proofs/NobleRfc8439FullAlgByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024PolyFullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87PolyFullByteProof.lean",
    "verification/gpu-lower/proofs/NobleKeccakF1600FullByteProof.lean",
    "verification/gpu-lower/proofs/NoblePoly1305FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleReflectiveRingSem.lean",
    "verification/gpu-lower/proofs/NobleChaCha20Poly1305E2E.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024E2E.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87E2E.lean",
    "verification/gpu-lower/proofs/NobleSha3ShakeE2E.lean",
    "verification/gpu-lower/proofs/NobleCnsa2ChannelE2E.lean",
    "verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean",
    "verification/gpu-lower/proofs/NobleSmpCryptoPipelineE2E.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSuperoptSem.lean",
    "verification/gpu-lower/proofs/NobleBaseDefs.lean",
    "verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean",
    "verification/gpu-lower/proofs/NobleReflectiveCertDemo.lean",
    "verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean",
    "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    "verification/gpu-lower/proofs/NobleFullParserRefinement.lean",
    "verification/gpu-lower/proofs/NobleProtocolSuccess.lean",
    "verification/gpu-lower/proofs/NobleFullParserExecution.lean",
    "verification/gpu-lower/proofs/NobleProtocolExecution.lean",
    "verification/gpu-lower/proofs/NobleProtocolVectors.lean",
    "verification/gpu-lower/proofs/NobleCtCfgEdge.lean",
    "verification/gpu-lower/proofs/NobleCtNonCall.lean",
    "verification/gpu-lower/proofs/NobleCtCallReturn.lean",
    "verification/gpu-lower/proofs/NobleCtComposition.lean",
    "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    "verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean",
    "verification/gpu-lower/proofs/X86_64FlagSafety.lean",
    "verification/gpu-lower/proofs/NobleRegionBridge.lean",
    "verification/gpu-lower/proofs/X86_64InclusiveAccounting.lean",
    "verification/gpu-lower/proofs/NobleLeakageContract.lean",
    "verification/gpu-lower/proofs/NobleRewriteTrace.lean",
    "verification/gpu-lower/proofs/NobleNssaVcGen.lean",
    "verification/gpu-lower/proofs/NobleModelMigrations.lean",
    "verification/gpu-lower/proofs/NobleE2ESpecToBytes.lean",
    "verification/gpu-lower/proofs/NobleProofChainAlgebra.lean",
    "verification/gpu-lower/proofs/NobleZeroTrustAutoOpt.lean",
    "verification/gpu-lower/proofs/NobleSystemMasterE2E.lean",
    "verification/gpu-lower/proofs/NobleFullParserUniversal.lean",
    "verification/gpu-lower/proofs/NobleLitFindFirstMatch.lean",
    "verification/gpu-lower/proofs/NobleAeadUniversalE2E.lean",
    "verification/gpu-lower/proofs/NobleCnsa2UniversalChannelE2E.lean",
    "verification/gpu-lower/proofs/Aarch64EncodingDiff.lean",
    "verification/gpu-lower/proofs/Aarch64LowerRefinement.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt.lean",
    "verification/gpu-lower/proofs/NobleRewriteTraceSem.lean",
    "verification/gpu-lower/proofs/NobleRewriteTraceExt.lean",
    "verification/gpu-lower/proofs/StoreLinkedBaseSem.lean",
    "verification/gpu-lower/proofs/NobleCompanionLinkSoundSem.lean",
    "verification/gpu-lower/proofs/NobleOsRolesLoopSoundSem.lean",
    "verification/gpu-lower/proofs/NobleAffineConservationSem.lean",
    "verification/gpu-lower/proofs/NobleAeadStreamingUniversal.lean",
    "verification/gpu-lower/proofs/NobleFullParserRelocatable.lean",
    "verification/gpu-lower/proofs/NobleRoPtImmutabilitySem.lean",
]
hits = []
required_set = set(required_files)
for lf in required_files:
    if not os.path.exists(lf):
        hits.append(f"MISSING required canonical Lean module: {lf}")
# [R2-P3-10] Keep flake.nix mkLeanTripleKernelCheck root modules and check-tcb-hygiene.sh required_files in sync
if not os.path.exists("flake.nix"):
    hits.append("MISSING flake.nix for Lean triple-kernel sync check")
else:
    flake_src = open("flake.nix", encoding="utf-8").read()
    flake_tk_mods = sorted(set(re.findall(r'name\s*=\s*"([A-Z][A-Za-z0-9_]+)"\s*;', flake_src)))
    if not flake_tk_mods:
        hits.append("E_FLAKE_SYNC: zero mkLeanTripleKernelCheck modules found in flake.nix")
    for mod in flake_tk_mods:
        rel_path = f"verification/gpu-lower/proofs/{mod}.lean"
        if rel_path not in required_set:
            hits.append(
                f"E_FLAKE_HYGIENE_DRIFT: flake.nix mkLeanTripleKernelCheck module `{mod}` missing from check-tcb-hygiene.sh required_files"
            )
    tk_defs = sorted(set(re.findall(r'^\s*([a-z0-9-]+)\s*=\s*mkLeanTripleKernelCheck\b', flake_src, re.MULTILINE)))
    checks_match = re.search(r'checks\.\$\{system\}\s*=\s*\{(.*?)\n\s*\};', flake_src, re.S)
    if not checks_match:
        hits.append("E_FLAKE_SYNC: could not locate checks.${system} block in flake.nix")
    else:
        checks_body = checks_match.group(1)
        for tk_attr in tk_defs:
            if not re.search(rf'\b{re.escape(tk_attr)}\b', checks_body):
                hits.append(
                    f"E_FLAKE_CHECK_UNEXPORTED: `{tk_attr}` defined via mkLeanTripleKernelCheck is missing from checks.${{system}}"
                )
all_proof_files = sorted(set(required_files) | set(glob.glob("verification/gpu-lower/proofs/*.lean")))
if len(all_proof_files) < len(required_files):
    hits.append(f"UNEXPECTEDLY FEW Lean proof files: {len(all_proof_files)}")
for lf in all_proof_files:
    if not os.path.exists(lf):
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
  pass "6/13 Zero non-comment sorry/admit/native_decide/bv_decide across ALL Lean proofs in verification/gpu-lower/proofs/"
fi

# 7. Mneme vault hygiene gate (zero host-local paths)
if ./scripts/sync-mneme-vault.sh --check-hygiene-only >/dev/null 2>&1; then
  pass "7/13 Mneme vault hygiene gate clean"
else
  fail "Mneme vault hygiene gate failed"
fi

# 8. Zero synthetic certified-record fabrication (`independent_kernel_verified: true`) inside untrusted noble-lower or noble-research
if grep -rnE 'independent_kernel_verified\s*:\s*true' crates/noble-lower/src/ crates/noble-research/src/ 2>/dev/null; then
  fail "Untrusted noble-lower/noble-research must NEVER fabricate independent_kernel_verified: true"
else
  pass "8/13 Zero synthetic independent_kernel_verified: true in untrusted crates/noble-lower/src/ and crates/noble-research/src/"
fi

# 9. Rule-size ratchet: AGENTS.md MUST stay <= 22,000 bytes (below Antigravity's 24,000-byte silent truncation cliff)
AGENTS_BYTES=$(wc -c < AGENTS.md | tr -d '[:space:]')
if [ "$AGENTS_BYTES" -gt 22000 ]; then
  fail "AGENTS.md is ${AGENTS_BYTES} bytes (> 22,000-byte ratchet limit; trim or split long reference docs into docs/)"
else
  pass "9/13 AGENTS.md rule-size ratchet clean (${AGENTS_BYTES} <= 22,000 bytes)"
fi

# 10. Downward production-LOC ceiling ratchet on `crates/noble-pcc/src/` (one-way TCB shrinkage ceiling;
#     excludes `#[cfg(test)]` items via Rust-aware comment/string/raw-string lexing;
#     shrunk from 112,171 -> 110,257 (Wave 2) -> 90,046 (Wave 3) -> 69,818 (Wave 4) -> 43,469 (Wave 5)
#     -> 44,992 (Wave 6) -> 45,156 (Wave 6 audit) -> 45,127 (Wave 8) -> 45,109 (Wave 10)
#     -> 43,144 (Wave 11 Phase 5) -> 37,458 (Wave 12 Phase 6 + P1-1 closure)
#     -> 28,065 (Wave 13 Phase 7 TCB diet) -> 28,009 (Wave 14 Octet Tier 1 TCB deny)
#     -> 15,035 (Wave 15 Phase 8 Option-B-only TCB consolidation)
#     -> 17,269 (Wave 16 Soundness Closure + Carbon Gate P1-1..P1-4: C1/C2 consumer statement builder + statement_authority receipt binding + H1 depth binding + M5 2-level SP 800-208 HSS/LMS; net -94,902 / -84.60% from Wave 1)
#     -> 17,659 (Wave 17 Track 1: parallel triple-kernel replay + content-addressed verified base `.olean` stage `base_olean_stage.rs` (348 prod LOC); net -94,512 / -84.26% from Wave 1)
#     -> 17,654 (Wave 21 integrated: `pcc_elf.rs` FCIS split + `noble-pcc-elf-core` extraction + multi-closure `BaseExportCheckpointCache` in `delta_export.rs`; net -94,517 / -84.26% from Wave 1)
#     -> 16,733 (Wave 24 Zero-POSIX Core: extracted `#![no_std]` `noble-verify-core` SP 800-208 LMS/HSS + `.npkg` binary container verifier out of `noble-pcc`; net -95,438 / -85.08% from Wave 1)
#     -> 16,463 (Zero-Proof-Loss Cleanup Wave: deduplicated `pqc_lms` facade & hex helpers onto `noble-verify-core`; net -95,708 / -85.32% from Wave 1))
PCC_LOC_CEILING=16463
PCC_LOC_EXIT=0
PCC_LOC_SUMMARY=$(python3 - "$PCC_LOC_CEILING" <<'PY'
import glob, sys

ceiling = int(sys.argv[1])

def count_prod_loc(src: str) -> tuple[int, int]:
    n = len(src)
    code_chars = list(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == '/' and i + 1 < n and src[i + 1] == '/':
            while i < n and src[i] != '\n':
                code_chars[i] = ' '
                i += 1
            continue
        if ch == '/' and i + 1 < n and src[i + 1] == '*':
            depth = 1
            code_chars[i] = ' '
            code_chars[i + 1] = ' '
            i += 2
            while i < n and depth > 0:
                if src[i] == '/' and i + 1 < n and src[i + 1] == '*':
                    depth += 1
                    code_chars[i] = ' '
                    code_chars[i + 1] = ' '
                    i += 2
                elif src[i] == '*' and i + 1 < n and src[i + 1] == '/':
                    depth -= 1
                    code_chars[i] = ' '
                    code_chars[i + 1] = ' '
                    i += 2
                else:
                    if src[i] != '\n':
                        code_chars[i] = ' '
                    i += 1
            continue
        if ch == 'r' or (ch == 'b' and i + 1 < n and src[i + 1] == 'r'):
            j = i + (2 if ch == 'b' else 1)
            hashes = 0
            while j < n and src[j] == '#':
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                if i == 0 or not (src[i - 1].isalnum() or src[i - 1] == '_'):
                    for k in range(i, j + 1):
                        code_chars[k] = ' '
                    i = j + 1
                    end_seq = '"' + ('#' * hashes)
                    end_pos = src.find(end_seq, i)
                    stop = n if end_pos == -1 else end_pos + len(end_seq)
                    for k in range(i, stop):
                        if src[k] != '\n':
                            code_chars[k] = ' '
                    i = stop
                    continue
        if ch == '"':
            code_chars[i] = ' '
            i += 1
            while i < n:
                c = src[i]
                if c == '\\' and i + 1 < n:
                    if src[i] != '\n':
                        code_chars[i] = ' '
                    if src[i + 1] != '\n':
                        code_chars[i + 1] = ' '
                    i += 2
                elif c == '"':
                    code_chars[i] = ' '
                    i += 1
                    break
                else:
                    if c != '\n':
                        code_chars[i] = ' '
                    i += 1
            continue
        if ch == "'" and i + 2 < n:
            if src[i + 1] == '\\':
                k = i + 2
                while k < n and src[k] != '\n' and src[k] != "'":
                    k += 1
                if k < n and src[k] == "'":
                    for m in range(i, k + 1):
                        code_chars[m] = ' '
                    i = k + 1
                    continue
            elif src[i + 2] == "'":
                code_chars[i] = ' '
                code_chars[i + 1] = ' '
                code_chars[i + 2] = ' '
                i += 3
                continue
        i += 1

    clean_lines = "".join(code_chars).splitlines()
    raw_lines = src.splitlines()
    total = len(raw_lines)
    prod = 0
    in_cfg_test = False
    awaiting_item = False
    brace_depth = 0
    for clean in clean_lines:
        cs = clean.strip()
        if not in_cfg_test and not awaiting_item:
            if cs.startswith("#[cfg(test)]"):
                awaiting_item = True
                continue
            prod += 1
            continue
        opens = clean.count("{")
        closes = clean.count("}")
        if awaiting_item:
            if opens > 0:
                in_cfg_test = True
                awaiting_item = False
                brace_depth = opens - closes
                if brace_depth <= 0:
                    in_cfg_test = False
                    brace_depth = 0
            elif cs.endswith(";"):
                awaiting_item = False
        elif in_cfg_test:
            brace_depth += opens - closes
            if brace_depth <= 0:
                in_cfg_test = False
                brace_depth = 0
    return total, prod

paths = sorted(glob.glob("crates/noble-pcc/src/**/*.rs", recursive=True))
if not paths:
    sys.stderr.write("ERROR: no Rust source files matched under crates/noble-pcc/src/\n")
    sys.exit(2)

total_loc = 0
prod_loc = 0
for p in paths:
    t, pr = count_prod_loc(open(p, encoding="utf-8").read())
    total_loc += t
    prod_loc += pr

print(f"prod_loc={prod_loc} <= ceiling={ceiling} (total_loc={total_loc}, files={len(paths)})")
sys.exit(1 if prod_loc > ceiling else 0)
PY
) || PCC_LOC_EXIT=$?
if [ "$PCC_LOC_EXIT" -ne 0 ]; then
  [ -n "$PCC_LOC_SUMMARY" ] && echo "  $PCC_LOC_SUMMARY" >&2
  fail "noble-pcc production-LOC ceiling ratchet exceeded (exit=$PCC_LOC_EXIT; ceiling=${PCC_LOC_CEILING})"
else
  pass "10/13 noble-pcc production-LOC ceiling ratchet clean (${PCC_LOC_SUMMARY})"
fi

# 11. Zero-POSIX Core & Freestanding C99 enforcement (Wave 24):
#     - Zero POSIX/OS imports in #![no_std] Rust core crates & zero-POSIX firewall core modules
#     - Zero POSIX/libc headers in freestanding C99 noble_npkg_core.h & noble_npkg_port_baremetal.h
#     - Zero libc/nix/rustix/errno/signal-hook/uds in cargo tree for #![no_std] core crates
#     - Multi-target freestanding C99 compile check (x86_64-unknown-none, aarch64-unknown-none, wasm32-unknown-unknown)
ZERO_POSIX_EXIT=0
ZERO_POSIX_OUT=$(python3 - <<'PY'
import glob, re, sys

errors = []

rust_core_globs = [
    "crates/noble-pcc-elf-core/src/**/*.rs",
    "crates/noble-pcc-core/src/**/*.rs",
    "crates/noble-ssa-ast/src/**/*.rs",
    "crates/noble-verify-core/src/**/*.rs",
    "crates/noble-store-core/src/core.rs",
    "crates/noble-store-core/src/storage_port.rs",
    "crates/noble-embed/src/baremetal_hotswap.rs",
    "tools/noble-pack/src/elf.rs",
    "tools/noble-pack/src/format.rs",
    "tools/noble-pack/src/isa.rs",
    "tools/noble-pack/src/ports.rs",
    "tools/noble-execd/src/error.rs",
    "tools/noble-execd/src/ports.rs",
    "tools/noble-execd/src/rpc/protocol.rs",
    "tools/noble-human-signer/src/ports.rs",
    "tools/noble-agent-firewall/src/error.rs",
    "tools/noble-agent-firewall/src/strict_json.rs",
    "tools/noble-agent-firewall/src/egress.rs",
    "tools/noble-agent-firewall/src/engine.rs",
    "tools/noble-agent-firewall/src/ports.rs",
]
rust_forbidden = re.compile(
    r'\b(std::os::unix|libc::|std::fs::|std::net::|std::process::|Command::new)\b|#\[\s*cfg\s*\(\s*unix\s*\)\s*\]'
)

def strip_cfg_test_and_comments(src: str) -> str:
    # Remove line comments and anything after #[cfg(test)] mod tests { ... }
    lines = []
    in_test = False
    depth = 0
    for line in src.splitlines():
        s = line.strip()
        if not in_test and (s.startswith("#[cfg(test)]") or s.startswith("#[cfg(all(test,")):
            in_test = True
            depth = 0
            continue
        if in_test:
            depth += line.count("{") - line.count("}")
            if depth <= 0 and ("}" in line or s.endswith(";")):
                in_test = False
            continue
        code = re.sub(r'//.*$', '', line)
        lines.append(code)
    return "\n".join(lines)

rust_files = []
for g in rust_core_globs:
    rust_files.extend(sorted(glob.glob(g, recursive=True)))
for rf in rust_files:
    prod = strip_cfg_test_and_comments(open(rf, encoding="utf-8").read())
    for m in rust_forbidden.finditer(prod):
        errors.append(f"{rf}: forbidden POSIX/OS token `{m.group(0)}` in zero-POSIX core")

c_headers = [
    "tools/noble-pack/include/noble_npkg_core.h",
    "tools/noble-pack/include/noble_npkg_port_baremetal.h",
]
c_forbidden = re.compile(
    r'^\s*#\s*include\s*<(unistd|fcntl|sys/mman|sys/stat|sys/auxv|stdlib|string|errno|cpuid|immintrin)\.h>',
    re.MULTILINE,
)
for hf in c_headers:
    src = open(hf, encoding="utf-8").read()
    for m in c_forbidden.finditer(src):
        errors.append(f"{hf}: forbidden hosted/POSIX header `{m.group(0).strip()}`")

for e in errors:
    print(e)
sys.exit(1 if errors else 0)
PY
) || ZERO_POSIX_EXIT=$?
if [ "$ZERO_POSIX_EXIT" -ne 0 ]; then
  [ -n "$ZERO_POSIX_OUT" ] && echo "$ZERO_POSIX_OUT" >&2
  fail "Zero-POSIX core source/header scan failed (exit=$ZERO_POSIX_EXIT)"
else
  TREE_FORBIDDEN=""
  if command -v cargo >/dev/null 2>&1; then
    TREE_OUT=$(cargo tree --offline --frozen --no-default-features -p noble-pcc-elf-core -p noble-pcc-core -p noble-ssa-ast -p noble-verify-core -p noble-store-core 2>&1 || true)
    TREE_FORBIDDEN=$(printf '%s\n' "$TREE_OUT" | grep -E '\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]' || true)
  fi
  if [ -n "$TREE_FORBIDDEN" ]; then
    echo "$TREE_FORBIDDEN" >&2
    fail "Zero-POSIX cargo tree dependency ban violated"
  else
    FS_CLANG="${NOBLE_FREESTANDING_CLANG:-/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang}"
    if [ -x "$FS_CLANG" ] && [ -f "examples/ff-consumer-demo/test_freestanding_npkg.c" ]; then
      FS_OK=1
      for tgt in x86_64-unknown-none aarch64-unknown-none wasm32-unknown-unknown; do
        if ! "$FS_CLANG" -ffreestanding -nostdlib -std=c99 -Wall -Wextra -Werror \
            -DNOBLE_FREESTANDING_TEST -Itools/noble-pack/include \
            -target "$tgt" -c examples/ff-consumer-demo/test_freestanding_npkg.c -o /dev/null 2>&1; then
          FS_OK=0
        fi
      done
      if [ "$FS_OK" -ne 1 ]; then
        fail "Freestanding C99 zero-POSIX compile failed on x86_64/aarch64/wasm32"
      else
        pass "11/13 Zero-POSIX core source/header/tree ban & 3-target freestanding C99 compile clean"
      fi
    else
      pass "11/13 Zero-POSIX core source/header/tree ban clean"
    fi
  fi
fi

# 12. JavaScript stop-adding ratchet & website-closure containment:
#     tracked `*.mjs` file count MUST NOT exceed 29 AND every tracked `.mjs` file MUST appear in `docs/website-js-closure.json`.
MJS_CEILING=29
MJS_EXIT=0
MJS_SUMMARY=$(python3 - "$MJS_CEILING" <<'PY'
import json, subprocess, sys

ceiling = int(sys.argv[1])
closure = json.load(open("docs/website-js-closure.json", encoding="utf-8"))
if closure.get("schema") != "noble-website-js-closure/v1":
    sys.stderr.write("ERROR: unexpected docs/website-js-closure.json schema\n")
    sys.exit(2)
allowed = {item["path"] for item in closure.get("files", [])}
tracked = sorted(
    line.strip()
    for line in subprocess.check_output(["git", "ls-files", "*.mjs"], text=True).splitlines()
    if line.strip()
)
outside = [p for p in tracked if p not in allowed]
if len(tracked) > ceiling:
    sys.stderr.write(
        f"E_MJS_RATCHET_EXCEEDED: tracked .mjs file count is {len(tracked)} (> {ceiling})\n"
    )
    sys.exit(1)
if outside:
    sys.stderr.write(
        f"E_MJS_OUTSIDE_WEBSITE_CLOSURE: {len(outside)} tracked .mjs file(s) outside docs/website-js-closure.json: {', '.join(outside)}\n"
    )
    sys.exit(1)
print(f"{len(tracked)} <= {ceiling} tracked .mjs files; 100% inside docs/website-js-closure.json ({len(allowed)} entries)")
PY
) || MJS_EXIT=$?
if [ "$MJS_EXIT" -ne 0 ]; then
  fail "JavaScript stop-adding / website-closure ratchet failed (exit=$MJS_EXIT)"
else
  pass "12/13 JavaScript stop-adding & website-closure ratchet clean (${MJS_SUMMARY})"
fi

# 13. Hardcoded `/nix/store/<hash>-...` pure-sandbox anti-regression ratchet across `crates/**/*.rs` (Wave 53):
#     - Unconditionally bans host-specific POSIX/coreutils/shell `/nix/store/` paths anywhere in `crates/`
#       (use PATH or env vars so pure Nix sandboxes never fail with ENOENT).
#     - Enforces zero hardcoded `/nix/store/<hash>-...` literals in `crates/noble-pcc/src/` (all pins come from
#       `pins/verifier-toolchain.json` via `build.rs`).
#     - Locks down all existing legacy/pinned-toolchain `/nix/store/<hash>-...` literals behind an explicit
#       per-file count ratchet so NO new file and NO count increase can silently break pure-sandbox builds.
NIX_STORE_EXIT=0
NIX_STORE_SUMMARY=$(python3 - <<'PY'
import glob, re, sys

# Strip Rust // line comments and nested /* ... */ block comments while preserving string literals.
def strip_rust_comments(src: str) -> str:
    n = len(src)
    out = []
    i = 0
    while i < n:
        ch = src[i]
        if ch == '/' and i + 1 < n and src[i + 1] == '/':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if ch == '/' and i + 1 < n and src[i + 1] == '*':
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == '/' and i + 1 < n and src[i + 1] == '*':
                    depth += 1
                    i += 2
                elif src[i] == '*' and i + 1 < n and src[i + 1] == '/':
                    depth -= 1
                    i += 2
                else:
                    if src[i] == '\n':
                        out.append('\n')
                    i += 1
            continue
        if ch == 'r' or (ch == 'b' and i + 1 < n and src[i + 1] == 'r'):
            j = i + (2 if ch == 'b' else 1)
            hashes = 0
            while j < n and src[j] == '#':
                hashes += 1
                j += 1
            if j < n and src[j] == '"' and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == '_')):
                end_seq = '"' + ('#' * hashes)
                end_pos = src.find(end_seq, j + 1)
                stop = n if end_pos == -1 else end_pos + len(end_seq)
                out.append(src[i:stop])
                i = stop
                continue
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == '\\' and j + 1 < n:
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(src[i:j])
            i = j
            continue
        out.append(ch)
        i += 1
    return "".join(out)

# Explicit downward-only allowlist of existing pinned-toolchain / legacy-fallback files and max hit counts.
# Do NOT add new entries or bump counts; prefer env vars (`NOBLE_*_BIN`), `PATH`, or `pins/*.json`.
ALLOWLIST_MAX_COUNTS = {
    "crates/noble-ci-gates/src/full_parser_refinement.rs": 1,
    "crates/noble-lower/src/build_ffi.rs": 3,
    "crates/noble-lower/src/certify_pipeline.rs": 12,
    "crates/noble-lower/src/lower_noble_native.rs": 3,
    "crates/noble-lower/src/package_so.rs": 2,
    "crates/noble-lower/src/store_world_regalloc.rs": 2,
    "crates/noble-lower/src/store_world_superopt.rs": 3,
    "crates/noble-lower/src/unikernel.rs": 2,
    "crates/noble-lower/src/unikernel_blk.rs": 2,
    "crates/noble-lower/src/unikernel_mesh.rs": 2,
    "crates/noble-lower/src/unikernel_net.rs": 1,
    "crates/noble-lower/src/unikernel_os.rs": 1,
    "crates/noble-lower/src/unikernel_resp.rs": 2,
    "crates/noble-lower/tests/aarch64_typed_differential.rs": 1,
    "crates/noble-lower/tests/superopt_crypto_bench.rs": 2,
    "crates/noble-lower/tests/x86_typed_differential.rs": 1,
    "crates/noble-pcc/tests/blake3_fast_byte_proof.rs": 1,
    "crates/noble-pcc/tests/bounded_break_e2e_proof.rs": 1,
    "crates/noble-pcc/tests/chacha20_simd_byte_proof.rs": 1,
    "crates/noble-pcc/tests/checkfree_csr_bfs_e2e_proof.rs": 2,
    "crates/noble-pcc/tests/ct_leakage_and_isa_conformance.rs": 1,
    "crates/noble-pcc/tests/e2e_connected_chain.rs": 1,
    "crates/noble-pcc/tests/mldsa87_option_b_proof.rs": 1,
    "crates/noble-pcc/tests/mlkem1024_option_b_proof.rs": 1,
    "crates/noble-pcc/tests/ntt_avx2_simd_byte_proof.rs": 2,
    "crates/noble-pcc/tests/ntt_fast_regalloc_byte_proof.rs": 2,
    "crates/noble-pcc/tests/option_b_delta_cache.rs": 1,
    "crates/noble-pcc/tests/option_b_streaming_ndjson.rs": 1,
    "crates/noble-pcc/tests/packed_relptr_e2e_proof.rs": 1,
    "crates/noble-pcc/tests/poly1305_fast_byte_proof.rs": 1,
    "crates/noble-pcc/tests/reflective_parse_byte_proof.rs": 1,
    "crates/noble-pcc/tests/sha3_keccak_fast_byte_proof.rs": 1,
    "crates/noble-pcc/tests/whole_protocol_crypto_byte_proof.rs": 1,
    "crates/noble-research/src/certify.rs": 1,
    "crates/noble-research/src/lsp_server.rs": 2,
    "crates/noble-research/tests/rewrite_trace_gate.rs": 1,
    "crates/noble-tools/src/crypto_so.rs": 2,
    "crates/noble-tools/src/release_bundle.rs": 4,
    "crates/noble-verify-core/src/lean_kernel_nostd.rs": 1,
    "crates/noble-verify-core/src/option_b_dag.rs": 1,
    "crates/noble-verify-core/tests/binary_delta_bench.rs": 1,
}

store_path_re = re.compile(r'/nix/store/[0-9a-z]{32}-[A-Za-z0-9._+-]+(?:/[A-Za-z0-9._+/=-]*)?')
forbidden_posix_re = re.compile(
    r'coreutils|/bin/(sleep|sh|bash|env|cat|true|false|ls|rm|cp|mv|mkdir|chmod)\b'
)

paths = sorted(glob.glob("crates/**/*.rs", recursive=True))
if not paths:
    sys.stderr.write("ERROR: no Rust source files matched under crates/\n")
    sys.exit(2)

errors = []
total_hits = 0
matched_files = 0
for path in paths:
    code = strip_rust_comments(open(path, encoding="utf-8").read())
    matches = store_path_re.findall(code)
    if not matches:
        continue
    matched_files += 1
    total_hits += len(matches)
    for hit in matches:
        if forbidden_posix_re.search(hit):
            errors.append(
                f"{path}: forbidden hardcoded POSIX/coreutils Nix store path `{hit}` (use PATH instead)"
            )
    if path.startswith("crates/noble-pcc/src/"):
        errors.append(
            f"{path}: forbidden hardcoded /nix/store/<hash>-... in TCB crates/noble-pcc/src/ (read pins/verifier-toolchain.json via build.rs)"
        )
    elif path not in ALLOWLIST_MAX_COUNTS:
        errors.append(
            f"{path}: {len(matches)} new hardcoded /nix/store/<hash>-... literal(s) outside allowlist (first: `{matches[0]}`); use env vars or PATH"
        )
    elif len(matches) > ALLOWLIST_MAX_COUNTS[path]:
        errors.append(
            f"{path}: hardcoded /nix/store/<hash>-... count increased ({len(matches)} > ceiling {ALLOWLIST_MAX_COUNTS[path]}); use env vars or PATH"
        )

if errors:
    for e in errors:
        sys.stderr.write(f"E_HARDCODED_NIX_STORE: {e}\n")
    sys.exit(1)

print(
    f"0 unallowlisted /nix/store/<hash> paths, 0 in crates/noble-pcc/src/, "
    f"0 POSIX/coreutils store paths ({total_hits} <= {sum(ALLOWLIST_MAX_COUNTS.values())} legacy/pinned hits across {matched_files}/{len(ALLOWLIST_MAX_COUNTS)} allowlisted files)"
)
PY
) || NIX_STORE_EXIT=$?
if [ "$NIX_STORE_EXIT" -ne 0 ]; then
  fail "Hardcoded /nix/store/ pure-sandbox ratchet failed (exit=$NIX_STORE_EXIT)"
else
  pass "13/13 Hardcoded /nix/store/ pure-sandbox ratchet clean (${NIX_STORE_SUMMARY})"
fi

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "ALL_TCB_HYGIENE_GATES_PASSED"
