#!/usr/bin/env bash
# CNSA 2.0 Post-Quantum Cryptography CI Verification Gate (P1-4).
#
# Modes:
#   --mode hosted [--noble-lower <PATH>]
#       1. Compiles all 9 CNSA 2.0 PQC `.nssa` kernels via BOTH
#          `noble-lower compile-store-world` AND `noble-lower compile-store-world-regalloc`
#          into a temporary build directory (cleaned up via trap).
#       2. Dynamically parses the embedded byte-chunk literals (`lmsCtRootEqChunks`,
#          `mlkemCtSelectChunks`, `mlDsa87VerifyGateChunks`) directly from
#          `verification/gpu-lower/proofs/Noble{PqcLms,MlKem1024,MlDsa87}Sem.lean`
#          and asserts exact byte-for-byte equality against `compile-store-world --out-bin`.
#
#   --mode lean-triple-kernel [--lean-bin-dir <DIR>]
#       1. Compiles the exact transitive Lean import closure plus all 3 CNSA 2.0 PQC
#          Lean modules (`NoblePqcLmsSem`, `NobleMlKem1024Sem`, `NobleMlDsa87Sem`)
#          into an out-of-tree temp build directory (`$RUNNER_TEMP` or `/var/tmp`) so
#          ZERO `.olean` files ever touch the repository.
#       2. Audits `#print axioms` on every exported theorem (`⊆ {propext, Classical.choice, Quot.sound}`).
#       3. Exports ONLY the module's exported `theorem` declarations via `leanexport <Mod> -- <thms>`
#          and verifies them across ALL 3 independent kernels:
#            - `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`,
#              `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`)
#            - `con-ron --verified --jobs=1`
#            - `leanchecker-paranoid --fresh --verbose <Mod>`
#
#   --mode proof-boundaries [--lean-bin-dir <DIR>]
#       Same checks for parser, BLAKE3, linked execution, leakage and byte distance.
#   --mode byte-levenshtein [--lean-bin-dir <DIR>]
#       Only the byte edit, 64-bit word and algorithm proofs, plus native test vectors.
#   --mode blocks-native [--lean-bin-dir <DIR>]
#       Scalar Blocks execution proofs and interpreter. Bind the actual binary
#       with workflows/noble-blocks-native.ncl, not this node alone.
#   --mode myers-native [--lean-bin-dir <DIR>]
#       Myers execution proofs over generated step equations, interpreter probes,
#       and byte-identical regeneration of the generated modules. Bind the actual
#       binary with workflows/noble-myers-native.ncl, not this node alone.
#   --mode regmyers-native [--lean-bin-dir <DIR>]
#       Translation validation on the contract-parametric region machine: the
#       regalloc Myers execution proof against the lowering's source program,
#       the source program's distance proof, interpreter probes, the
#       superoptimized Myers build against the same source proof, the regalloc
#       literal_find refinement under the same validator, and byte-identical
#       regeneration of the generated modules. Bind the actual binaries and
#       location reports with workflows/noble-regmyers-native.ncl.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MODE=""
NOBLE_LOWER="${NOBLE_LOWER_BIN:-$ROOT/target/release/noble-lower}"
LEAN_BIN_DIR="${NOBLE_LEAN_BIN_DIR:-/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin}"

usage() {
  cat >&2 <<'EOF'
Usage: scripts/verify-pqc-ci.sh --mode <hosted|lean-triple-kernel|proof-boundaries|byte-levenshtein|blocks-native|myers-native|regmyers-native> [--noble-lower <PATH>] [--lean-bin-dir <DIR>]
EOF
  exit 2
}

while [ $# -gt 0 ]; do
  case "$1" in
    --mode)
      [ $# -ge 2 ] || usage
      MODE="$2"
      shift 2
      ;;
    --noble-lower)
      [ $# -ge 2 ] || usage
      NOBLE_LOWER="$2"
      shift 2
      ;;
    --lean-bin-dir)
      [ $# -ge 2 ] || usage
      LEAN_BIN_DIR="$2"
      shift 2
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      usage
      ;;
  esac
done

if [ -z "$MODE" ]; then
  echo "ERROR: --mode is required" >&2
  usage
fi

TMP_BASE="${RUNNER_TEMP:-/var/tmp}"
mkdir -p "$TMP_BASE"
WORK_DIR="$(mktemp -d "${TMP_BASE}/noble-pqc-ci-${MODE}.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

run_hosted() {
  if [ ! -x "$NOBLE_LOWER" ]; then
    echo "ERROR: noble-lower binary not executable at: $NOBLE_LOWER" >&2
    exit 1
  fi

  local kernels=(
    keccak_f1600
    lms_verify
    lms_ct_root_eq
    mlkem1024_ntt
    mlkem1024_poly
    mlkem1024_ct_select
    ml_dsa87_ntt
    ml_dsa87_poly
    ml_dsa87_verify_gate
  )

  echo "=== [PQC-CI hosted] Compiling all ${#kernels[@]} CNSA 2.0 PQC kernels (store-world + regalloc) ==="
  for k in "${kernels[@]}"; do
    local ssa="$ROOT/kernels/crypto/${k}.nssa"
    if [ ! -f "$ssa" ]; then
      echo "ERROR: missing PQC kernel source: $ssa" >&2
      exit 1
    fi
    local sw_bin="$WORK_DIR/${k}.sw.bin"
    local ra_bin="$WORK_DIR/${k}.ra.bin"
    "$NOBLE_LOWER" compile-store-world --ssa "$ssa" --out-bin "$sw_bin" > "$WORK_DIR/${k}.sw.json"
    "$NOBLE_LOWER" compile-store-world-regalloc --ssa "$ssa" --out-bin "$ra_bin" > "$WORK_DIR/${k}.ra.json"
    local sw_sz ra_sz
    sw_sz="$(wc -c < "$sw_bin" | tr -d '[:space:]')"
    ra_sz="$(wc -c < "$ra_bin" | tr -d '[:space:]')"
    if [ "$sw_sz" -le 0 ] || [ "$ra_sz" -le 0 ]; then
      echo "ERROR: empty compiled output for $k (sw=${sw_sz}B, ra=${ra_sz}B)" >&2
      exit 1
    fi
    echo "  [OK] ${k}.nssa -> store-world=${sw_sz}B, regalloc=${ra_sz}B"
  done

  echo "=== [PQC-CI hosted] Asserting exact byte-for-byte equality with Lean embedded chunks ==="
  python3 - "$ROOT" "$WORK_DIR" <<'PY'
import hashlib, os, re, sys

root, work_dir = sys.argv[1], sys.argv[2]

checks = [
    ("verification/gpu-lower/proofs/NoblePqcLmsSem.lean", "lmsCtRootEqChunks", "lms_ct_root_eq.sw.bin"),
    ("verification/gpu-lower/proofs/NobleMlKem1024Sem.lean", "mlkemCtSelectChunks", "mlkem1024_ct_select.sw.bin"),
    ("verification/gpu-lower/proofs/NobleMlDsa87Sem.lean", "mlDsa87VerifyGateChunks", "ml_dsa87_verify_gate.sw.bin"),
]

def strip_lean_comments(src: str) -> str:
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    src = re.sub(r'--[^\n]*', '', src)
    return src

def parse_chunks_bytes(lean_path: str, def_name: str) -> bytes:
    with open(lean_path, encoding="utf-8") as f:
        cleaned = strip_lean_comments(f.read())
    pat = re.compile(rf'\bdef\s+{re.escape(def_name)}\s*:\s*List\s*\(\s*List\s+UInt8\s*\)\s*:=', re.M)
    m = pat.search(cleaned)
    if not m:
        raise SystemExit(f"ERROR: failed to find `def {def_name} : List (List UInt8) :=` in {lean_path}")
    i = m.end()
    while i < len(cleaned) and cleaned[i].isspace():
        i += 1
    if i >= len(cleaned) or cleaned[i] != '[':
        raise SystemExit(f"ERROR: expected '[' after `def {def_name}` in {lean_path}")
    depth = 0
    start = i
    end = None
    while i < len(cleaned):
        ch = cleaned[i]
        if ch == '[':
            depth += 1
        elif ch == ']':
            depth -= 1
            if depth == 0:
                end = i + 1
                break
        i += 1
    if end is None:
        raise SystemExit(f"ERROR: unterminated bracket literal for `{def_name}` in {lean_path}")
    block = cleaned[start:end]
    # Validate tokens inside the nested list literal (only brackets, commas, whitespace, and byte literals).
    inner_lists = re.findall(r'\[([^\[\]]*)\]', block)
    if not inner_lists:
        raise SystemExit(f"ERROR: `{def_name}` in {lean_path} contains no byte chunks")
    out = bytearray()
    for chunk in inner_lists:
        chunk_s = chunk.strip()
        if not chunk_s:
            continue
        for tok in chunk_s.split(','):
            t = tok.strip()
            if not t:
                continue
            val = int(t, 0)
            if not (0 <= val <= 255):
                raise SystemExit(f"ERROR: out-of-range UInt8 literal `{t}` in `{def_name}`")
            out.append(val)
    if not out:
        raise SystemExit(f"ERROR: parsed 0 bytes for `{def_name}` in {lean_path}")
    return bytes(out)

for rel_lean, def_name, bin_name in checks:
    lean_path = os.path.join(root, rel_lean)
    bin_path = os.path.join(work_dir, bin_name)
    lean_bytes = parse_chunks_bytes(lean_path, def_name)
    with open(bin_path, "rb") as f:
        bin_bytes = f.read()
    if lean_bytes != bin_bytes:
        raise SystemExit(
            f"ERROR: byte mismatch for {def_name} ({rel_lean}) vs {bin_name}: "
            f"lean={len(lean_bytes)}B ({hashlib.sha256(lean_bytes).hexdigest()[:16]}), "
            f"compiled={len(bin_bytes)}B ({hashlib.sha256(bin_bytes).hexdigest()[:16]})"
        )
    digest = hashlib.sha256(bin_bytes).hexdigest()
    print(f"  [OK] {def_name} == {bin_name} ({len(bin_bytes)}B exact match, sha256={digest[:16]}...)")
PY

  echo "PASS: PQC-CI hosted mode (9/9 store-world + 9/9 regalloc + 3/3 exact Lean byte equality)"
}

run_lean_triple_kernel() {
  local lean_bin="$LEAN_BIN_DIR/lean"
  local leanexport_bin="$LEAN_BIN_DIR/leanexport"
  local nanoda_bin="$LEAN_BIN_DIR/nanoda_bin"
  local con_ron_bin="$LEAN_BIN_DIR/con-ron"
  local paranoid_bin="$LEAN_BIN_DIR/leanchecker-paranoid"

  for tool in "$lean_bin" "$leanexport_bin" "$nanoda_bin" "$con_ron_bin" "$paranoid_bin"; do
    if [ ! -x "$tool" ]; then
      echo "ERROR: required pinned Lean/kernel tool not executable: $tool" >&2
      exit 1
    fi
  done

  local proofs_dir="$ROOT/verification/gpu-lower/proofs"
  local olean_dir="$WORK_DIR/oleans"
  mkdir -p "$olean_dir"

  local pqc_mods=(NoblePqcLmsSem NobleMlKem1024Sem NobleMlDsa87Sem)
  local distance=(NobleByteEdit NobleMyersWord NobleByteLevenshtein NoblePackedLevenshtein NobleBlocksLevenshtein)
  if [ "$MODE" = byte-levenshtein ]; then
    pqc_mods=("${distance[@]}")
  elif [ "$MODE" = blocks-native ]; then
    pqc_mods=(X86_64ScalarSuperoptSem NobleBlocksBytes NobleBlocksMachine
      NobleBlocksRow NobleBlocksSum NobleBlocksEffects NobleBlocksExecution
      NobleBlocksCuts NobleBlocksMemory NobleBlocksProfiles NobleBlocksEntry
      NobleBlocksBuild NobleBlocksTiny NobleBlocksShort NobleBlocksDouble
      NobleBlocksSeed NobleBlocksInterior NobleBlocksLong NobleBlocksFinish NobleBlocksComplete)
  elif [ "$MODE" = myers-native ]; then
    pqc_mods=(X86_64ScalarSuperoptSem NobleNativeMachine NobleNativeBlocksBridge NobleNativeMemory
      NobleMyersModel NobleMyersBytes NobleMyersSteps NobleMyersFrame NobleMyersEdges
      NobleMyersClear NobleMyersSingle NobleMyersTable NobleMyersDouble NobleMyersLong
      NobleMyersComplete)
  elif [ "$MODE" = regmyers-native ]; then
    pqc_mods=(X86_64ScalarSuperoptSem NobleNativeMachine NobleNativeMemory NobleRegionMachine
      NobleNativeSym NobleNativeRefineSound NobleNativeRefineMem NobleNativeRefinePath
      NobleNativeRefineWalk NobleNativeSrc NobleByteLevRegions NobleMyersModel NobleRegMyersBytes
      NobleRegMyersSrcBase NobleRegMyersSrcEdges NobleRegMyersSrcClear NobleRegMyersSrcSingle
      NobleRegMyersSrcTable NobleRegMyersSrcDouble NobleRegMyersSrcLong NobleRegMyersSrcComplete
      NobleRegMyersComplete NobleSupMyersBytes NobleSupMyersComplete NobleLitFindBytes
      NobleLitFindSrc NobleLitFindComplete NobleMemFillBytes NobleMemFillComplete)
  elif [ "$MODE" = proof-boundaries ]; then
    # NobleTransformInputs contains only definitions, imported by both runs.
    pqc_mods=(
      "${distance[@]}"
      NobleReflectiveParseByteProof Aarch64Blake3ByteProof
      NobleFullParserRefinement NobleFullParserExecution
      NobleWholeProtocolCryptoByteProof NobleProtocolSuccess NobleProtocolExecution NobleProtocolVectors
      NobleCtCfgEdge NobleCtNonCall NobleCtCallReturn NobleCtComposition
      NobleNttCheckpoints NobleProtocolPath NobleTransformCall
      NobleKemTransformRuns NobleDsaTransformRuns NobleProtocolCoefficients NobleProtocolComplete
    )
  fi

  # Propagate discovery failures instead of losing them to process substitution.
  python3 - "$proofs_dir" "${pqc_mods[@]}" > "$WORK_DIR/modules" <<'PY'
import os, re, sys

proofs_dir = sys.argv[1]
roots = sys.argv[2:]
visited = set()
visiting = set()
order = []

def strip_comments(src: str) -> str:
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    src = re.sub(r'--[^\n]*', '', src)
    return src

def visit(mod: str):
    if mod in visited:
        return
    if mod in visiting:
        raise SystemExit(f"ERROR: cyclic Lean import involving {mod}")
    path = os.path.join(proofs_dir, f"{mod}.lean")
    if not os.path.exists(path):
        # Stdlib / Init module
        return
    visiting.add(mod)
    with open(path, encoding="utf-8") as f:
        cleaned = strip_comments(f.read())
    for m in re.finditer(r'^\s*import\s+([A-Za-z0-9_.]+)', cleaned, re.M):
        visit(m.group(1))
    visiting.remove(mod)
    visited.add(mod)
    order.append(mod)

for r in roots:
    path = os.path.join(proofs_dir, f"{r}.lean")
    if not os.path.exists(path):
        raise SystemExit(f"ERROR: missing PQC Lean module: {path}")
    visit(r)

for mod in order:
    print(mod)
PY
  mapfile -t compile_order < "$WORK_DIR/modules"
  echo "=== [PQC-CI lean-triple-kernel] Compiling ${#compile_order[@]} Lean modules into out-of-tree temp dir ==="
  for mod in "${compile_order[@]}"; do
    echo "  [lean] compiling ${mod}.lean"
    PATH="$LEAN_BIN_DIR:$PATH" LEAN_PATH="$olean_dir" \
      "$lean_bin" -j 4 -s 65536 -R "$proofs_dir" -o "$olean_dir/${mod}.olean" "$proofs_dir/${mod}.lean"
  done

  for mod in "${pqc_mods[@]}"; do
    echo "=== [PQC-CI lean-triple-kernel] Auditing & triple-kernel verifying ${mod} ==="

    # 1. Extract all exported (non-private) theorem declarations in the module.
    python3 - "$proofs_dir/${mod}.lean" > "$WORK_DIR/roots" <<'PY'
import re, sys

lean_path = sys.argv[1]
with open(lean_path, encoding="utf-8") as f:
    src = f.read()

# Strip block and line comments while preserving line structure.
cleaned = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src, flags=re.S)
cleaned = re.sub(r'--[^\n]*', '', cleaned)

ns_stack = []
thms = []
for raw_line in cleaned.splitlines():
    line = raw_line.strip()
    if not line:
        continue
    m_ns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)\b', line)
    if m_ns:
        ns_stack.extend(m_ns.group(1).split('.'))
        continue
    m_end = re.match(r'^end\s+([A-Za-z0-9_.]+)\b', line)
    if m_end:
        parts = m_end.group(1).split('.')
        for part in reversed(parts):
            if ns_stack and ns_stack[-1] == part:
                ns_stack.pop()
        continue
    # Match exported (non-private) theorems only.
    m_thm = re.match(r'^(?:@\[[^\]]*\]\s*)*(?:protected\s+)?theorem\s+([A-Za-z0-9_\'\.]+)\b', line)
    if m_thm:
        name = m_thm.group(1)
        fq = '.'.join(ns_stack + [name]) if ns_stack else name
        thms.append(fq)

if not thms:
    raise SystemExit(f"ERROR: found 0 exported theorems in {lean_path}")

# Require these endpoints in the independent kernel export, not just the Lean
# import. A checked prefix, decoder or gate cannot substitute for a full run.
required = {
    'X86_64ScalarSuperoptSem.lean': ('X86_64ScalarSuperoptSem',
        ('scaled_sib_rejected', 'negative_rel8')),
    'NobleBlocksBytes.lean': ('NobleByteLev.Blocks.Native', ('decoded_image',)),
    'NobleBlocksMachine.lean': ('NobleByteLev.Blocks.Native',
        ('compact_preserves', 'advance_eq', 'seek_sound', 'reaches_return')),
    'NobleBlocksRow.lean': ('NobleByteLev.Blocks.Native', ('first_ok', 'lower_lane_congr')),
    'NobleBlocksSum.lean': ('NobleByteLev.Blocks.Native', ('swar_ok',)),
    'NobleBlocksEffects.lean': ('NobleByteLev.Blocks.Native',
        ('site_effect', 'native_update', 'native_edge', 'reduce_effect', 'finish_effect')),
    'NobleBlocksExecution.lean': ('NobleByteLev.Blocks.Native',
        ('rows_sound', 'execute_sound', 'check_sound', 'checked_run', 'empty_accepted', 'tiny_accepted',
         'compact_accepted', 'truncated_refused', 'carry_sensitive')),
    'NobleBlocksCuts.lean': ('NobleByteLev.Blocks.Native',
        ('Has.val', 'geom', 'column_len', 'lookup_write', 'stored_write', 'span_write',
         'finish_one', 'double_finish', 'profile_init', 'markBodyCompact', 'markBodyFull')),
    'NobleBlocksMemory.lean': ('NobleByteLev.Blocks.Native', ('memoryRules',)),
    'NobleBlocksProfiles.lean': ('NobleByteLev.Blocks.Native', ('profileRules',)),
    'NobleBlocksEntry.lean': ('NobleByteLev.Blocks.Native', ('enter', 'exitLaw', 'empty_complete')),
    'NobleBlocksBuild.lean': ('NobleByteLev.Blocks.Native', ('buildTables',)),
    'NobleBlocksTiny.lean': ('NobleByteLev.Blocks.Native', ('tinyRows',)),
    'NobleBlocksShort.lean': ('NobleByteLev.Blocks.Native', ('shortRows',)),
    'NobleBlocksDouble.lean': ('NobleByteLev.Blocks.Native', ('doubleRows',)),
    'NobleBlocksSeed.lean': ('NobleByteLev.Blocks.Native', ('seedRows',)),
    'NobleBlocksInterior.lean': ('NobleByteLev.Blocks.Native', ('longLine',)),
    'NobleBlocksLong.lean': ('NobleByteLev.Blocks.Native', ('longRows',)),
    'NobleBlocksFinish.lean': ('NobleByteLev.Blocks.Native', ('totalComplete',)),
    'NobleBlocksComplete.lean': ('NobleByteLev.Blocks.Native',
        ('batch_complete', 'trail_bound', 'check_complete', 'valid_run')),
    'NobleNativeMachine.lean': ('NobleByteLev.Native',
        ('compact_preserves', 'advance_some', 'advance_eq', 'path_run', 'run_done')),
    'NobleNativeBlocksBridge.lean': ('NobleByteLev.Native',
        ('valid_eq', 'entry_eq', 'step_eq', 'compact_eq', 'atPC_eq', 'tick_eq', 'runMachine_eq')),
    'NobleNativeMemory.lean': ('NobleByteLev.Native',
        ('roundtrip8', 'preserve', 'readX', 'readY', 'readScratch', 'storeScratch')),
    'NobleRegionMachine.lean': ('NobleNative',
        ('compact_preserves', 'path_run', 'run_done', 'locate_sub', 'locate_inj', 'locate_fit')),
    'NobleNativeSym.lean': ('NobleNative.Sym',
        ('symStep_sound', 'symFrag_sound', 'symRun_sound', 'run_sound')),
    'NobleMyersModel.lean': ('NobleByteLev.Myers',
        ('mask_snoc', 'score_step', 'tab_step', 'tab_step1', 'model_row', 'model2', 'planes_step',
         'model_end')),
    'NobleMyersBytes.lean': ('NobleByteLev.Myers.Native', ('decoded_image',)),
    'NobleMyersSteps.lean': ('NobleByteLev.Myers.Native', ('at000', 'tick000', 'tick58c', 'tick76a')),
    'NobleMyersFrame.lean': ('NobleByteLev.Myers.Native',
        ('Frame.carry', 'Frame.compact', 'step1', 'done_run')),
    'NobleMyersEdges.lean': ('NobleByteLev.Myers.Native',
        ('entry_zero', 'entry_one', 'entry_setup', 'exit_run')),
    'NobleMyersClear.lean': ('NobleByteLev.Myers.Native', ('clear_run',)),
    'NobleMyersSingle.lean': ('NobleByteLev.Myers.Native', ('single_run',)),
    'NobleMyersTable.lean': ('NobleByteLev.Myers.Native', ('multi_setup',)),
    'NobleMyersDouble.lean': ('NobleByteLev.Myers.Native', ('double_run',)),
    'NobleMyersLong.lean': ('NobleByteLev.Myers.Native', ('long_run',)),
    'NobleMyersComplete.lean': ('NobleByteLev.Myers.Native', ('valid_run',)),
    'NobleRegMyersBytes.lean': ('NobleByteLev.Myers.Reg', ('decoded_image',)),
    'NobleNativeRefineSound.lean': ('NobleNative.Refine', ('evalG_agree',)),
    'NobleNativeRefineMem.lean': ('NobleNative.Refine',
        ('memOf_callMem', 'loadAt_src', 'storeAt_src', 'MemRel.store')),
    'NobleNativeRefinePath.lean': ('NobleNative.Refine',
        ('discover_spec', 'runTo_spec', 'pushes_spec', 'pops_spec', 'pro_facts', 'epi_ops')),
    'NobleNativeRefineWalk.lean': ('NobleNative.Refine',
        ('evalG_ok', 'walk_loop_sound', 'validate_sound', 'validate_run')),
    'NobleNativeSrc.lean': ('NobleNative.Refine',
        ('el_pair', 'iter_inv', 'iter_brk', 'el_then', 'loop_inv', 'loop_brk', 'el_loop_inv',
         'el_loop_out', 'step_of_body')),
    'NobleByteLevRegions.lean': ('NobleByteLev.Native', ('LevMem.frame', 'toCall_valid', 'memOf_lev')),
    'NobleRegMyersSrcBase.lean': ('NobleByteLev.Myers.Reg', ('view_load', 'view_store', 'ld_step', 'st_step')),
    'NobleRegMyersSrcEdges.lean': ('NobleByteLev.Myers.Reg', ('branch2_run',)),
    'NobleRegMyersSrcClear.lean': ('NobleByteLev.Myers.Reg', ('branch4_run', 'branch5_run')),
    'NobleRegMyersSrcSingle.lean': ('NobleByteLev.Myers.Reg', ('branch6_run',)),
    'NobleRegMyersSrcTable.lean': ('NobleByteLev.Myers.Reg', ('table_run',)),
    'NobleRegMyersSrcDouble.lean': ('NobleByteLev.Myers.Reg', ('dbl_step', 'branch8_run')),
    'NobleRegMyersSrcLong.lean': ('NobleByteLev.Myers.Reg', ('inn_step', 'lng_step', 'branch9_run')),
    'NobleRegMyersSrcComplete.lean': ('NobleByteLev.Myers.Reg', ('branch3_spec', 'source_spec')),
    'NobleRegMyersComplete.lean': ('NobleByteLev.Myers.Reg', ('validated', 'distance_run', 'valid_run')),
    'NobleSupMyersBytes.lean': ('NobleByteLev.Myers.Sup', ('decoded_image',)),
    'NobleSupMyersComplete.lean': ('NobleByteLev.Myers.Sup', ('validated', 'same_source', 'valid_run')),
    'NobleLitFindBytes.lean': ('NobleSearch.LiteralFind', ('decoded_image',)),
    'NobleLitFindSrc.lean': ('NobleSearch.LiteralFind',
        ('fits_ctx', 'fits_hay', 'loop0_run', 'loop3_run', 'safe')),
    'NobleLitFindComplete.lean': ('NobleSearch.LiteralFind', ('validated', 'refines', 'find_run')),
    'NobleFullParserExecution.lean': ('NobleFullParserExecution',
        ('http_accept', 'http_reject', 'dns_accept', 'dns_reject', 'check_sound')),
    'NobleProtocolVectors.lean': ('NobleProtocolExecution', ('seal_sample', 'open_sample')),
    'NobleProtocolComplete.lean': ('NobleProtocolExecution.Checkpoints', ('kem_sample', 'dsa_sample')),
    'NobleCtComposition.lean': ('NobleWholeProtocolCryptoByteProof',
        ('checkCtCfg_sound', 'placed_protocol_checked', 'differing_child_trace_refuses_composition')),
    'NobleByteLevenshtein.lean': ('NobleByteLev',
        ('myers_optimal', 'scalar_optimal', 'all_pairs', 'pair_count', 'bounded_cell', 'scratch_budget')),
    'NoblePackedLevenshtein.lean': ('NobleByteLev.Packed',
        ('seed_lanes', 'carry_bit', 'word_cell', 'distance_eq', 'optimal', 'all_pairs')),
    'NobleBlocksLevenshtein.lean': ('NobleByteLev.Blocks',
        ('carry_bit', 'word_cell', 'distance_eq', 'optimal', 'all_pairs')),
}
module = lean_path.rsplit('/', 1)[-1]
if module in required:
    namespace, names = required[module]
    for name in names:
        root = f'{namespace}.{name}'
        if root not in thms:
            raise SystemExit(f"ERROR: missing required theorem in {module}: {root}")

for t in thms:
    print(t)
PY
    mapfile -t fq_thms < "$WORK_DIR/roots"
    echo "  [theorems] ${mod}: ${#fq_thms[@]} exported theorems"

    # 2. Verify `#print axioms` on EVERY exported theorem is strictly ⊆ {propext, Classical.choice, Quot.sound}.
    local ax_lean="$WORK_DIR/CheckAxioms_${mod}.lean"
    local ax_out="$WORK_DIR/CheckAxioms_${mod}.out"
    {
      echo "import ${mod}"
      # Typecheck the conclusions, not just the presence of the names.
      if [ "$mod" = NobleProtocolComplete ]; then
        echo 'open NobleProtocolExecution NobleProtocolExecution.Checkpoints'
        echo 'example : Complete kemZero 4669 := kem_sample'
        echo 'example : Complete dsaZero 3896 := dsa_sample'
      elif [ "$mod" = NobleProtocolVectors ]; then
        echo 'open NobleProtocolExecution'
        echo 'example : Complete (aeadVector false false) 1123 := seal_sample'
        echo 'example : Complete (aeadVector true false) 1141 := open_sample'
      elif [ "$mod" = NobleFullParserExecution ]; then
        cat <<'LEAN'
open NobleFullParserExecution NobleFullParserRefinement
example : ExampleRun .http http1NoHeaderBytes := http_accept
example : ExampleRun .http http1BadVersionBytes := http_reject
example : ExampleRun .dns dnsHeaderOnlyPkt := dns_accept
example : ExampleRun .dns NobleParseFastByteProof.dnsSelfLoopPkt := dns_reject
LEAN
      elif [ "$mod" = NobleCtComposition ]; then
        cat <<'LEAN'
open NobleWholeProtocolCryptoByteProof
example {c : CtSite} {bit h g a b x y tr ur n m}
    (checked : c.Checked) (contracts : c.Contracts)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false) (ag : CtTaintAgree c.entry a b)
    (ra : c.Run h n a x tr) (rb : c.Run g m b y ur)
    (hx : x.halted = true) (hy : y.halted = true) : n = m ∧ tr = ur :=
  checkCtCfg_sound checked contracts sa sb aa bb la lb ag ra rb hx hy
LEAN
      elif [ "$mod" = NobleByteLevenshtein ]; then
        cat <<'LEAN'
open NobleByteLev
example (x y : List UInt8) : Align x y (myers x y) ∧ ∀ c, Align x y c → myers x y ≤ c := myers_optimal x y
example (x y : List UInt8) : Align x y (scalar x y) ∧ ∀ c, Align x y c → scalar x y ≤ c := scalar_optimal x y
example (xs : List (List UInt8)) : pairs (shorterFirst myers) xs = pairs D xs ∧
    pairs (shorterFirst scalar) xs = pairs D xs := all_pairs xs
example (xs : List (List UInt8)) : (pairs D xs).length = xs.length * (xs.length - 1) / 2 := pair_count D xs
LEAN
      elif [ "$mod" = NoblePackedLevenshtein ]; then
        cat <<'LEAN'
open NobleByteLev
example (x y : List UInt8) : Packed.distance x y = D x y := Packed.distance_eq x y
example (x y : List UInt8) : Align x y (Packed.distance x y) ∧
    ∀ c, Align x y c → Packed.distance x y ≤ c := Packed.optimal x y
example (xs : List (List UInt8)) : pairs (shorterFirst Packed.distance) xs = pairs D xs := Packed.all_pairs xs
example (j : Fin 64) : Packed.Encodes 0 (j.val+1) (Packed.lane Packed.initial j.val) := Packed.seed_lanes j
LEAN
      elif [ "$mod" = NobleBlocksBytes ]; then
        echo 'example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Blocks.Native.image = some (3660, 978) := NobleByteLev.Blocks.Native.decoded_image'
      elif [ "$mod" = NobleMyersBytes ]; then
        echo 'example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Native.image = some (1917, 561) := NobleByteLev.Myers.Native.decoded_image'
      elif [ "$mod" = NobleRegMyersBytes ]; then
        echo 'example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Reg.image = some (2195, 613) := NobleByteLev.Myers.Reg.decoded_image'
      elif [ "$mod" = NobleLitFindBytes ]; then
        echo 'example : X86_64ScalarSuperoptSem.checkLayout NobleSearch.LiteralFind.image = some (1026, 263) := NobleSearch.LiteralFind.decoded_image'
      elif [ "$mod" = NobleSupMyersBytes ]; then
        echo 'example : X86_64ScalarSuperoptSem.checkLayout NobleByteLev.Myers.Sup.image = some (1917, 561) := NobleByteLev.Myers.Sup.decoded_image'
      elif [ "$mod" = NobleNativeSym ]; then
        cat <<'LEAN'
open NobleNative NobleNative.Sym
example {L : Layout} {a : Call} {c : Ctx} {codes : List Code} {known : List Nat}
    {loads stores : List (E × Nat)} {n : Nat} {dec : List Bool} {S : St}
    (env : Env L a c known loads stores) (hprog : program L = codes)
    (hok : c.s.ok = true) (hlive : c.s.returned = none)
    (hrun : symRun L codes known loads stores n (start c.s.pc dec) = .ok S)
    (hO : ∀ o ∈ S.obls, o.Holds c) : ∃ t, Path L a n c.s t ∧ Rel L a c S t :=
  run_sound env hprog hok hlive hrun hO
LEAN
      elif [ "$mod" = NobleNativeBlocksBridge ]; then
        cat <<'LEAN'
open NobleByteLev.Native
example : blocksLayout = ⟨NobleByteLev.Blocks.Native.image, 224, fun m => 8 * (m + 1)⟩ := rfl
example (a : NobleByteLev.Blocks.Native.Call) : valid blocksLayout (callOf a) = a.valid := valid_eq a
example (a : NobleByteLev.Blocks.Native.Call) (f : Nat) (s : NobleByteLev.Blocks.Native.Cpu) :
    runMachine blocksLayout (callOf a) f (cpuOf s) =
      (NobleByteLev.Blocks.Native.runMachine a f s).map cpuOf := runMachine_eq a f s
LEAN
      elif [ "$mod" = NobleMyersComplete ]; then
        cat <<'LEAN'
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Native
example : layout = ⟨image, 112, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) : words a = (a.m + 63) / 64 := rfl
example (a : Call) : fragmentBound a =
    (3 * a.n + 8) + 4 + (4 * (a.m + a.n) + 320 * words a + 16) + (4 * a.m + 6 * a.n + 16) +
      (4 * a.m + 5 * words a + 16) + (14 * a.n + 8) + ((10 * words a + 10) * a.n + 8) + 2 := rfl
example (a : Call) (t : Cpu) : restored a t =
    (t.ok && t.pc == 1917 && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
      t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
      t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
      t.r .r15 == a.regs .r15) := rfl
example (a : Call) (hv : valid layout a = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine layout a f (entry layout a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  valid_run hv
LEAN
      elif [ "$mod" = NobleRegMyersComplete ]; then
        cat <<'LEAN'
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Reg
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 128⟩ := rfl
example : contract = ⟨[], 0, fun m => 2048 + 40 * m⟩ := rfl
example : frameContract = ⟨[], 128, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) : (toCall (contract.space a.m) a).regions =
    [⟨a.ctx, 16, false⟩, ⟨a.base, 2048 + 40 * a.m, true⟩, ⟨a.io, a.input.size, false⟩] := rfl
example (a : Call) (t : NobleNative.Cpu) : restored a t =
    (t.ok && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
      t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
      t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
      t.r .r15 == a.regs .r15) := rfl
example (a : Call) (hv : valid frameContract a = true) :
    let rc := toCall (contract.space a.m) a
    let Smax := myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  valid_run hv
LEAN
      elif [ "$mod" = NobleLitFindComplete ]; then
        cat <<'LEAN'
open X86_64RegAllocSem NobleNative NobleNative.Refine NobleSearch.LiteralFind
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 96⟩ := rfl
example {a : Call} (hv : valid layout a = true)
    (hok : (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  refines hv hok
example (regs : RegFile) (stk : Mem) (ctx hay : Array UInt8) :
    call regs stk ctx hay = ⟨regs, stk, [⟨regs .rdi, ctx.size, false⟩, ⟨regs .rsi, hay.size, false⟩],
      ctx.map some ++ hay.map some⟩ := rfl
example {regs : RegFile} {stk : Mem} {ctx hay : Array UInt8}
    (hv : valid layout (call regs stk ctx hay) = true) (hctx : ctx.size = 72)
    (hrcx : (regs .rcx).toNat = hay.size) :
    let a := call regs stk ctx hay
    let S := sourceMeasure source (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    let res := NobleBoundedBreakSem.evalSWBreakProg source [] (a.regs .rdi) (a.regs .rsi)
      (a.regs .rdx) (a.regs .rcx) (memOf a)
    let init := (evalG a source.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩).2.2.2.init
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout S ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout S ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout S ∧
      Returned a res.1 (memOf a) res.2 init u :=
  find_run hv hctx hrcx
LEAN
      elif [ "$mod" = NobleSupMyersComplete ]; then
        cat <<'LEAN'
open X86_64RegAllocSem NobleByteLev NobleByteLev.Native NobleByteLev.Myers NobleByteLev.Myers.Sup
example : layout = ⟨image, [.rbx, .r12, .r13, .r14, .r15], 112⟩ := rfl
example : frameContract = ⟨[], 112, fun m => 2048 + 40 * m⟩ := rfl
example (a : Call) (hv : valid frameContract a = true) :
    let rc := toCall (Reg.contract.space a.m) a
    let Smax := Reg.myersSourceBound a.m a.n
    NobleNative.ImageBound layout (NobleNative.imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, NobleNative.fragBound layout Smax ≤ f →
        NobleNative.runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ NobleNative.insnBound layout Smax ∧
      Reg.restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        NobleNative.callerVisibleMem rc t.heap p = NobleNative.callerVisibleMem rc rc.heap0 p) :=
  valid_run hv
LEAN
      elif [ "$mod" = NobleMemFillComplete ]; then
        cat <<'LEAN'
open X86_64RegAllocSem NobleNative NobleNative.Refine NoblePilot.MemFill
example : layout = ⟨image, [], 0⟩ := rfl
example : layoutConstants layout = ⟨5, 6, 5, 13, 30, 6⟩ := layout_constants_eq
example {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid layout (memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := memFillCall regs stk ro out0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := memFillSourceBound len
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound layout Smax ≤ f → execRegionInsns layout a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound layout Smax ≤ f → runMachine layout a f (entry a) = some u) ∧
      insns ≤ insnBound layout Smax ∧
      u.ok = true ∧
      u.returned = some (readMem64Le stk (regs .rsp)) ∧
      u.r .rax = regs .rdx ∧
      u.r .rsp = regs .rsp + 8 ∧
      memFillSpec a (regs .rdi) (regs .rsi) ro.size out0.size len fillByte u.heap :=
  mem_fill_run hv hlen
LEAN
      elif [ "$mod" = NobleBlocksSum ]; then
        cat <<'LEAN'
open NobleByteLev NobleByteLev.Blocks NobleByteLev.Blocks.Native
example (z u : Word) : (swar z u).toNat = sumWord ⟨z,u⟩ 64 := swar_ok z u
LEAN
      elif [ "$mod" = NobleBlocksEffects ]; then
        cat <<'LEAN'
open NobleByteLev NobleByteLev.Blocks NobleByteLev.Blocks.Native
example (a : Call) (s : Cpu) (site : Site) (c : Packed.Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c) :
    result (tick a site.pc s) site = emit (scan (operands s site).prev (operands s site).mask c.hi) c.lo :=
  native_update a s site c h
example (a : Call) (s : Cpu) (site : Site) (c : Packed.Cell)
    (h : ((operands s site).edge, (operands s site).carry) = bits c)
    (e : Word × Word) (out : outgoing (tick a site.pc s) site = some e) :
    e = bits (Packed.lane (scan (operands s site).prev (operands s site).mask c.hi).r 63) :=
  native_edge a s site c h e out
example (a : Call) (s : Cpu) : (tick a 0xd2e s).r .rsi = s.r .rsi + swar (s.r .r10) (s.r .r11) :=
  reduce_effect a s
LEAN
      elif [ "$mod" = NobleBlocksExecution ]; then
        cat <<'LEAN'
open NobleByteLev NobleByteLev.Blocks.Native
example (a : Call) (f : Nat) (t : Cpu) (h : check a f = some t) :
    a.valid = true ∧ Reaches a (entry a) t ∧ restored a t = true ∧
    (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := check_sound h
example (a : Call) (f : Nat) (t : Cpu) (h : check a f = some t) :
    (∃ k, ∀ n, runMachine a (k+n) (entry a) = some t) ∧
    restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  checked_run h
example : (check (exampleCall [] [255]) 16).isSome = true := empty_accepted
example : (check (exampleCall [0] [255]) 16).isSome = true := tiny_accepted
example : (check (exampleCall [255,0,255,1] [255,1,255,0,1]) 64).isSome = true := compact_accepted
example : (check (exampleCall [0] [255]) 1).isSome = false := truncated_refused
example : carryProbe b6ef = some 1 ∧
    carryProbe {b6ef with bytes := b6ef.bytes.set 23 0xe8} = some 0 := carry_sensitive
LEAN
      elif [ "$mod" = NobleBlocksComplete ]; then
        cat <<'LEAN'
open NobleByteLev NobleByteLev.Blocks.Native
example (a : Call) : fragmentBound a =
    (if a.m = 0 then 4 else
      let b := (a.m - 1) / 64 + 1
      3 + 128 * (a.m+1) + 2 + 128 * (a.n+1) * (b+1) + 16 * (b+1)) := rfl
example (a : Call) (hv : a.valid = true) (f : Nat) (hf : fragmentBound a ≤ f) :
    ∃ t, check a f = some t ∧ runMachine a f (entry a) = some t := check_complete hv hf
example (a : Call) (hv : a.valid = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine a f (entry a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat :=
  valid_run hv
LEAN
      elif [ "$mod" = NobleBlocksLevenshtein ]; then
        cat <<'LEAN'
open NobleByteLev
example (x y : List UInt8) : Blocks.distance x y = D x y := Blocks.distance_eq x y
example (x y : List UInt8) : Align x y (Blocks.distance x y) ∧
    ∀ c, Align x y c → Blocks.distance x y ≤ c := Blocks.optimal x y
example (xs : List (List UInt8)) : pairs Blocks.distance xs = pairs D xs := Blocks.all_pairs xs
LEAN
      fi
      for thm in "${fq_thms[@]}"; do
        echo "#print axioms ${thm}"
      done
    } > "$ax_lean"
    PATH="$LEAN_BIN_DIR:$PATH" LEAN_PATH="$olean_dir" \
      "$lean_bin" -R "$WORK_DIR" "$ax_lean" > "$ax_out" 2>&1 || { cat "$ax_out" >&2; exit 1; }

    python3 - "$ax_out" "${fq_thms[@]}" <<'PY'
import re, sys

out_path = sys.argv[1]
expected = set(sys.argv[2:])
allowed = {"propext", "Classical.choice", "Quot.sound"}

with open(out_path, encoding="utf-8") as f:
    text = f.read()

# Lean 4.35 wraps long axiom lists. Consume each entire record, including
# continuations, rather than treating a line break as the end of the list.
record = re.compile(r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")
seen = set()
pos = 0
for match in record.finditer(text):
    thm, names = match.groups()
    if text[pos:match.start()].strip() or thm in seen or thm not in expected:
        raise SystemExit(f"ERROR: unexpected or duplicate axiom record: {text[pos:match.end()]}")
    pos = match.end()
    seen.add(thm)
    if names is not None:
        bad = set(a.strip() for a in names.split(',')) - allowed
        if bad:
            raise SystemExit(f"ERROR: theorem `{thm}` uses forbidden axiom(s): {sorted(bad)}")
if text[pos:].strip():
    raise SystemExit(f"ERROR: unexpected axiom output: {text[pos:]}")

missing = sorted(expected - seen)
if missing:
    raise SystemExit(f"ERROR: missing `#print axioms` output for theorem(s): {missing}\n--- output ---\n{text}")
print(f"  [axioms OK] all {len(expected)} exported theorems strictly ⊆ {sorted(allowed)}")
PY

    # 3. Export ONLY the module's top-level exported theorems via `leanexport <Mod> -- <thms>`.
    local export_file="$WORK_DIR/${mod}.export.ndjson"
    PATH="$LEAN_BIN_DIR:$PATH" LEAN_PATH="$olean_dir" \
      "$leanexport_bin" "$mod" -- "${fq_thms[@]}" > "$export_file"
    if [ ! -s "$export_file" ]; then
      echo "ERROR: leanexport produced empty output for ${mod}" >&2
      exit 1
    fi

    # 4. Kernel 1: `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack, hard axiom errors).
    local nanoda_cfg="$WORK_DIR/${mod}.nanoda.json"
    local nanoda_out="$WORK_DIR/${mod}.nanoda.out"
    cat > "$nanoda_cfg" <<EOF
{
  "export_file_path": "${export_file}",
  "use_stdin": false,
  "num_threads": 1,
  "stack_size_bytes": 8388608,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF
    (
      ulimit -s 8192
      "$nanoda_bin" "$nanoda_cfg"
    ) > "$nanoda_out" 2>&1 || { cat "$nanoda_out" >&2; exit 1; }
    if ! grep -qE 'Checked [1-9][0-9]* declarations with no errors' "$nanoda_out"; then
      echo "ERROR: nanoda_bin (8 MiB stack) did not report positive declaration check for ${mod}:" >&2
      cat "$nanoda_out" >&2
      exit 1
    fi
    echo "  [nanoda_bin 8 MiB OK] $(grep -E 'Checked [1-9][0-9]* declarations with no errors' "$nanoda_out" | tail -n 1)"

    # 5. Kernel 2: `con-ron --verified --jobs=1`.
    local con_ron_out="$WORK_DIR/${mod}.con_ron.out"
    local con_ron_err="$WORK_DIR/${mod}.con_ron.err"
    "$con_ron_bin" --verified --jobs=1 "$export_file" > "$con_ron_out" 2> "$con_ron_err" || { cat "$con_ron_err" >&2; exit 1; }
    if [ -s "$con_ron_err" ]; then
      # con-ron prints an informational stderr line when Nat.mul/Nat.add grounding declarations
      # are hoisted ahead of pinned Nat operations; reject ANY other stderr output fail-closed.
      local bad_err
      bad_err="$(grep -vE '^con-ron: [1-9][0-9]* declarations? hoisted ahead of the pinned Nat operations they ground: ' "$con_ron_err" || true)"
      if [ -n "$bad_err" ]; then
        echo "ERROR: con-ron --verified emitted unexpected stderr for ${mod}:" >&2
        cat "$con_ron_err" >&2
        exit 1
      fi
    fi
    local con_ron_lines
    con_ron_lines="$(wc -l < "$con_ron_out" | tr -d '[:space:]')"
    local con_ron_line
    con_ron_line="$(cat "$con_ron_out")"
    if [ "$con_ron_lines" -ne 1 ] || ! printf '%s\n' "$con_ron_line" | grep -qE '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$'; then
      echo "ERROR: unexpected con-ron --verified verdict for ${mod}: ${con_ron_line}" >&2
      exit 1
    fi
    echo "  [con-ron --verified OK] ${con_ron_line}"

    # 6. Kernel 3: `leanchecker-paranoid --fresh --verbose <Mod>`.
    local paranoid_out="$WORK_DIR/${mod}.paranoid.out"
    PATH="$LEAN_BIN_DIR:$PATH" LEAN_PATH="$olean_dir" \
      "$paranoid_bin" --fresh --verbose "$mod" > "$paranoid_out" 2>&1 || { cat "$paranoid_out" >&2; exit 1; }
    if ! grep -qF "replaying ${mod} with --fresh" "$paranoid_out"; then
      echo "ERROR: leanchecker-paranoid missing expected replay sentinel for ${mod}:" >&2
      cat "$paranoid_out" >&2
      exit 1
    fi
    echo "  [leanchecker-paranoid --fresh OK] ${mod} verified"
    if [ "$mod" = NobleBlocksComplete ]; then
      local image_path="$WORK_DIR/model.bin"
      if [ -n "${NOBLE_BLOCKS_OUT:-}" ]; then
        image_path="${NOBLE_BLOCKS_OUT}.lean/model.bin"
      fi
      LEAN_PATH="$olean_dir" "$lean_bin" -s 65536 --run \
        "$ROOT/verification/levenshtein/check-blocks.lean" "$image_path"
    fi
    if [ "$mod" = NobleMyersComplete ]; then
      local myers_image="$WORK_DIR/model.bin"
      if [ -n "${NOBLE_MYERS_OUT:-}" ]; then
        myers_image="${NOBLE_MYERS_OUT}.lean/model.bin"
      fi
      LEAN_PATH="$olean_dir" "$lean_bin" -s 65536 --run \
        "$ROOT/verification/levenshtein/check-myers.lean" "$myers_image"
      # The generator is untrusted; the committed modules must be its exact output
      # for the image the proofs decode.
      local generated="$WORK_DIR/generated"
      mkdir "$generated"
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/Generate.lean" \
        "$myers_image" NobleMyers NobleByteLev.Myers.Native 112 '2048 + 40 * m' 16 "$generated"
      cmp "$generated/NobleMyersBytes.lean" "$proofs_dir/NobleMyersBytes.lean"
      cmp "$generated/NobleMyersSteps.lean" "$proofs_dir/NobleMyersSteps.lean"
      echo '  [generator] NobleMyersBytes.lean and NobleMyersSteps.lean regenerate byte-identically'
    fi
    if [ "$mod" = NobleRegMyersComplete ]; then
      local regmyers_image="$WORK_DIR/regmodel.bin"
      if [ -n "${NOBLE_REGMYERS_OUT:-}" ]; then
        regmyers_image="${NOBLE_REGMYERS_OUT}.lean/model.bin"
      fi
      LEAN_PATH="$olean_dir" "$lean_bin" -s 65536 --run \
        "$ROOT/verification/levenshtein/check-regmyers.lean" "$regmyers_image"
      # The generator and the lowering's location report are untrusted; the
      # committed modules must be their exact output for the image the proofs
      # decode. The binding workflow checks the report against a fresh lowering.
      local reggenerated="$WORK_DIR/reggenerated"
      mkdir "$reggenerated"
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/Generate.lean" \
        "$regmyers_image" NobleRegMyers NobleByteLev.Myers.Reg 16 "$reggenerated" \
        "$ROOT/verification/levenshtein/regmyers.locations.json"
      cmp "$reggenerated/NobleRegMyersBytes.lean" "$proofs_dir/NobleRegMyersBytes.lean"
      cmp "$reggenerated/NobleRegMyersSource.lean" "$proofs_dir/NobleRegMyersSource.lean"
      echo '  [generator] NobleRegMyersBytes and NobleRegMyersSource regenerate byte-identically'
    fi
    if [ "$mod" = NobleLitFindComplete ]; then
      # The committed image is the regalloc lowering of kernels/search/literal_find.nssa; the
      # binding workflow checks it and the report against a fresh lowering.
      local litfind_image="$WORK_DIR/litfind.bin"
      if [ -n "${NOBLE_REGMYERS_OUT:-}" ]; then
        litfind_image="${NOBLE_REGMYERS_OUT}.lean/litfind.bin"
      fi
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/write-image.lean" \
        litfind "$litfind_image"
      local litgenerated="$WORK_DIR/litgenerated"
      mkdir "$litgenerated"
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/Generate.lean" \
        "$litfind_image" NobleLitFind NobleSearch.LiteralFind 16 "$litgenerated" \
        "$ROOT/verification/search/literal_find.locations.json"
      cmp "$litgenerated/NobleLitFindBytes.lean" "$proofs_dir/NobleLitFindBytes.lean"
      cmp "$litgenerated/NobleLitFindSource.lean" "$proofs_dir/NobleLitFindSource.lean"
      echo '  [generator] NobleLitFindBytes and NobleLitFindSource regenerate byte-identically'
    fi
    if [ "$mod" = NobleSupMyersComplete ]; then
      # The superoptimized Myers image and its location report; the binding workflow checks
      # both against a fresh superopt lowering.
      local supmyers_image="$WORK_DIR/supmyers.bin"
      if [ -n "${NOBLE_REGMYERS_OUT:-}" ]; then
        supmyers_image="${NOBLE_REGMYERS_OUT}.lean/supmyers.bin"
      fi
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/write-image.lean" \
        supmyers "$supmyers_image"
      local supgenerated="$WORK_DIR/supgenerated"
      mkdir "$supgenerated"
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$ROOT/verification/superopt/Generate.lean" \
        "$supmyers_image" NobleSupMyers NobleByteLev.Myers.Sup 16 "$supgenerated" \
        "$ROOT/verification/levenshtein/supmyers.locations.json"
      cmp "$supgenerated/NobleSupMyersBytes.lean" "$proofs_dir/NobleSupMyersBytes.lean"
      cmp "$supgenerated/NobleSupMyersSource.lean" "$proofs_dir/NobleSupMyersSource.lean"
      echo '  [generator] NobleSupMyersBytes and NobleSupMyersSource regenerate byte-identically'
    fi
    if [ "$mod" = NobleBlocksLevenshtein ]; then
      local bench="$ROOT/verification/levenshtein"
      LEAN_PATH="$olean_dir" "$lean_bin" --run "$bench/corpus.lean" > "$WORK_DIR/corpus.h"
      cmp "$WORK_DIR/corpus.h" "$bench/corpus.h"
      echo '  [distance] native fixture agrees with scalar, Myers, Pipeline and Blocks Lean models'
    fi
  done

  # Ensure ZERO `.olean` files touched the repo.
  local stray
  stray="$(find "$proofs_dir" -name '*.olean' -print)"
  if [ -n "$stray" ]; then
    echo "ERROR: stray .olean files detected in $proofs_dir: $stray" >&2
    exit 1
  fi

  echo "PASS: PQC-CI $MODE mode (${#pqc_mods[@]}/${#pqc_mods[@]} modules verified by Lean 4.35 + nanoda_bin 8 MiB + con-ron --verified + leanchecker-paranoid --fresh; 0 stray .olean)"
}

case "$MODE" in
  hosted)
    run_hosted
    ;;
  lean-triple-kernel|proof-boundaries|byte-levenshtein|blocks-native|myers-native|regmyers-native)
    run_lean_triple_kernel
    ;;
  *)
    echo "ERROR: invalid --mode '$MODE'" >&2
    usage
    ;;
esac
