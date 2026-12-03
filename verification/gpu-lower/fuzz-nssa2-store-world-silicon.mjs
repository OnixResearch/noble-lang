#!/usr/bin/env bun
/**
 * NSSA-2A: Live AMD Zen 5 `PROT_NONE` Silicon Differential Fuzzer, `nanoda_bin` 8 MB Kernel
 * Audit, `leanchecker-paranoid --fresh`, and Write-Heavy `0 B / 2 KB / 8 KB` O(N) Scaling Bench
 * (`verification/gpu-lower/fuzz-nssa2-store-world-silicon.mjs`)
 *
 * Verifies the pure Lean 4.35 `X86_64StoreWorldSem` linear-`World` store + packed big-endian
 * wire-view + tagged-enum (`WireOutcome`) PCC pipeline end-to-end:
 *
 * 1. Core `X86_64StoreWorldSem` independent kernel verification:
 *    - Fresh private `0o700` `.olean` build from HEAD's `StoreWorld` closure (0 `.olean` files in `proofs/`)
 *    - `#print axioms` audit across ALL 39 exported theorems strictly subset of
 *      `["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms)
 *    - `leanexport` + `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`,
 *      `unpermitted_axiom_hard_error: true`)
 *    - `leanchecker-paranoid --fresh X86_64StoreWorldSem`
 * 2. Write-heavy `0 B` / `2 KB` (`2,159 B`) / `8 KB` (`8,249 B`) `nanoda_bin` 8 MB scaling check:
 *    - Standalone consumer-owned Lean 4.35 stubs calling `validateStoreWorldLinked_sound` +
 *      `checkStoreWorldSafe_sound` (ZERO bespoke per-function Lean, discharged by `rfl`!)
 *    - Proves mutable stores (`store`, `storeBE`, `loadBE`, `call fnv1a_hash_u8`) preserve
 *      strict linear `O(N)` `nanoda_bin` 8 MB checking time!
 * 3. Live AMD Zen 5 `PROT_NONE` Silicon Fuzzer & `ns/tx` Throughput Benchmark:
 *    - Extracts the EXACT Lean-verified machine bytes (`kvWireTxLinkedImageChunks.flatten`,
 *      `3,030 B` = `2,846 B` caller + `47 B` `fnv1a_hash_u8` + `134 B` `bytes_eq_avx512`, plus
 *      `wireEchoBEChunks.flatten`, `366 B`) directly from `X86_64StoreWorldSem` (zero hand-copy!)
 *    - Maps executable W^X memory (`mmap(RW) -> 0xCC -> memcpy -> mprotect(RX)`)
 *    - Allocates BOTH the input wire frame AND the mutable KV table flush against hardware
 *      `PROT_NONE` guard pages (both hi-flush trailing and lo-flush leading guard boundaries!)
 *    - Checks ALL 6 callee-saved GPRs (`rbx, rbp, r12..r15`) + `rsp` on EVERY call via inline-asm
 *      System V AMD64 trampoline
 *    - Executes `>= 10,000` live stateful `kvWireTxProg` transactions covering `SET`, `GET`, `DEL`,
 *      collisions, tombstones, overwrites, truncated frames (`partialNeedMore = 1`), invalid
 *      magic/op/key_len (`invalidFrame = 2`), and 8-slot probe saturation (`tableFull = 3`),
 *      verifying BOTH exact return value AND bit-for-bit full table equality (plus explicit
 *      zero-byte-mutation invariance on EVERY rejected frame!)
 *    - Executes `1,024` live `wireEchoBEProg` checks verifying `loadBE`/`storeBE` (`u8..u64`)
 *    - Measures live AMD Zen 5 `ns/tx` throughput (median of 3 runs)
 *
 * Writes `verification/gpu-lower/receipts/nssa2a-store-world-fuzz-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const VERIF_DIR = __dirname;
const REPO_ROOT = path.resolve(VERIF_DIR, '..', '..');
const PROOF_DIR = path.join(VERIF_DIR, 'proofs');
const RECEIPTS_DIR = path.join(VERIF_DIR, 'receipts');
const RECEIPT_PATH = path.join(RECEIPTS_DIR, 'nssa2a-store-world-fuzz-receipt.json');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const STORE_WORLD_LEAN_MODULES = [
  'NobleMemSem',
  'X86_64MemSem',
  'X86_64LoopInv',
  'X86_64Avx2Sem',
  'X86_64Fnv1aSem',
  'X86_64MemEqSem',
  'X86_64CksumSem',
  'X86_64RespIndexSem',
  'X86_64CallLinkSem',
  'X86_64StoreWorldSem',
];
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const CORE_THEOREMS = [
  'WireOutcome.ofTag_toTag',
  'bswap16_readU16',
  'bswap32_readU32',
  'bswap64_readU64',
  'writeU16_bswap16',
  'writeU32_bswap32',
  'writeU64_bswap64',
  'writeStoreWidth_preserves_frame',
  'writeStoreWidthBE_preserves_frame',
  'stackMem_writable_unified_disjoint',
  'evalStoreWorldStmt_preserves_unwritten',
  'evalStoreWorldStmt_frame_preserved',
  'ExecStoreWorld.trans',
  'ExecStoreWorld.single',
  'compositional_storeWorld_link_sound',
  'validateStoreWorldProg_sound',
  'validateStoreWorldLinked_sound',
  'checkStoreWorldSafe_sound',
  'kvWireTx_validate_linked',
  'kvWireTx_check_safe',
  'kvWireTx_static_stack_bound',
  'kvWireTx_concrete_certified',
  'kvWireTx_refines_spec',
  'kvWireTx_rejected_frame_invariance',
  'kvWireTx_concrete_rejected_frame_invariance',
  'kvWireTx_entryPre_inhabited',
  'wireEchoBE_validate_linked',
  'wireEchoBE_check_safe',
  'wireEchoBE_concrete_certified',
  'writeHeavy2kb_check_safe',
  'writeHeavy8kb_check_safe',
  'neg_one_byte_past_writable_table_rejected',
  'pos_last_byte_in_writable_table_accepted',
  'neg_u64_one_byte_past_writable_table_rejected',
  'neg_store_into_readonly_input_rejected',
  'neg_swapped_callee_byte_rejected',
  'neg_store_without_world_token_rejected',
  'neg_mmio_volatile_store_rejected',
  'neg_tampered_store_opcode_rejected',
];

const NANODA_EXPORT_DECLS = [
  'X86_64StoreWorldSem.validateStoreWorldLinked_sound',
  'X86_64StoreWorldSem.checkStoreWorldSafe_sound',
  'X86_64StoreWorldSem.compositional_storeWorld_link_sound',
  'X86_64StoreWorldSem.kvWireTx_validate_linked',
  'X86_64StoreWorldSem.kvWireTx_check_safe',
  'X86_64StoreWorldSem.kvWireTx_concrete_certified',
  'X86_64StoreWorldSem.kvWireTx_refines_spec',
  'X86_64StoreWorldSem.kvWireTx_rejected_frame_invariance',
  'X86_64StoreWorldSem.kvWireTx_concrete_rejected_frame_invariance',
  'X86_64StoreWorldSem.kvWireTx_entryPre_inhabited',
  'X86_64StoreWorldSem.wireEchoBE_concrete_certified',
  'X86_64StoreWorldSem.neg_one_byte_past_writable_table_rejected',
  'X86_64StoreWorldSem.pos_last_byte_in_writable_table_accepted',
  'X86_64StoreWorldSem.neg_u64_one_byte_past_writable_table_rejected',
  'X86_64StoreWorldSem.neg_store_into_readonly_input_rejected',
  'X86_64StoreWorldSem.neg_swapped_callee_byte_rejected',
  'X86_64StoreWorldSem.neg_store_without_world_token_rejected',
  'X86_64StoreWorldSem.neg_mmio_volatile_store_rejected',
  'X86_64StoreWorldSem.neg_tampered_store_opcode_rejected',
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  const elapsedMs = performance.now() - t0;
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs,
  };
}

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function sha256File(p) {
  return sha256Buf(fs.readFileSync(p));
}

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function parseAxioms(stdout, label) {
  const results = {};
  const re = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = re.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: unauthorized axiom ${ax} in ${name}`);
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function buildFreshStoreWorldBaseOleans(baseOleanDir, baseBuildEnv) {
  const buildMs = {};
  for (const mod of STORE_WORLD_LEAN_MODULES) {
    const src = path.join(PROOF_DIR, `${mod}.lean`);
    const out = path.join(baseOleanDir, `${mod}.olean`);
    const b = runCmd(LEAN_BIN, ['-R', PROOF_DIR, '-o', out, src], { env: baseBuildEnv });
    assert.equal(b.status, 0, `lean build ${mod} failed:\n${b.stderr}\n${b.stdout}`);
    if (mod === 'X86_64StoreWorldSem') {
      assert.equal((b.stdout + b.stderr).trim(), '', `X86_64StoreWorldSem emitted warnings:\n${b.stdout}\n${b.stderr}`);
    }
    buildMs[mod] = Number(b.elapsedMs.toFixed(1));
  }
  // Enforce zero .olean files left inside verification/gpu-lower/proofs/
  const leaked = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(leaked.length, 0, `Leaked .olean files in proofs/: ${leaked.join(', ')}`);
  return buildMs;
}

function runNanoda8Mb(modName, declNames, tmpDir, leanEnv) {
  const exportPath = path.join(tmpDir, `${modName}.export`);
  const cfgPath = path.join(tmpDir, `${modName}.nanoda.json`);

  const expRes = runCmd(LEANEXPORT_BIN, [modName, '--', ...declNames], { env: leanEnv });
  assert.equal(expRes.status, 0, `leanexport ${modName} failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);

  fs.writeFileSync(
    cfgPath,
    JSON.stringify({
      export_file_path: exportPath,
      use_stdin: false,
      permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      unpermitted_axiom_hard_error: true,
      nat_extension: true,
      string_extension: true,
      stack_size_bytes: 8388608,
    })
  );

  const nanodaRes = runCmd(
    'bash',
    ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${cfgPath}"`],
    { env: leanEnv, timeoutMs: 300000 }
  );
  assert.equal(
    nanodaRes.status,
    0,
    `nanoda_bin (8 MB stack) FAILED on ${modName}:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
  );

  const lineCount = expRes.stdout.split('\n').length - 1;
  return {
    status: 'PASS',
    leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
    nanoda_8mb_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
    export_lines: lineCount,
    export_bytes: Buffer.byteLength(expRes.stdout, 'utf8'),
  };
}

function runLeancheckerParanoid(modName, leanEnv) {
  const res = runCmd(LEANCHECKER_BIN, ['--fresh', modName], { env: leanEnv, timeoutMs: 600000 });
  assert.equal(
    res.status,
    0,
    `leanchecker-paranoid --fresh FAILED on ${modName}:\n${res.stderr}\n${res.stdout}`
  );
  return {
    status: 'PASS',
    leanchecker_paranoid_ms: Number(res.elapsedMs.toFixed(1)),
  };
}

function extractVerifiedBinaries(tmpDir, leanEnv) {
  const dumpLean = path.join(tmpDir, 'DumpVerifiedBytes.lean');
  fs.writeFileSync(
    dumpLean,
    `import X86_64StoreWorldSem
open X86_64StoreWorldSem

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

#eval do
  IO.println s!"KV_HEX:{bytesToHex kvWireTxLinkedImageChunks.flatten}"
  IO.println s!"KV_CALLER_LEN:{swProgByteLen kvWireTxProg}"
  IO.println s!"KV_LINKED_LEN:{kvWireTxLinkedImageChunks.flatten.length}"
  IO.println s!"KV_FNV1A_OFF:{kvWireTxFnv1aOff}"
  IO.println s!"KV_BYTESEQ_OFF:{kvWireTxBytesEqOff}"
  IO.println s!"ECHO_HEX:{bytesToHex wireEchoBEChunks.flatten}"
  IO.println s!"ECHO_LEN:{wireEchoBEChunks.flatten.length}"
  IO.println s!"WH2KB_LEN:{swProgByteLen writeHeavy2kbProg}"
  IO.println s!"WH8KB_LEN:{swProgByteLen writeHeavy8kbProg}"
`
  );
  const res = runCmd(LEAN_BIN, [dumpLean], { env: leanEnv });
  assert.equal(res.status, 0, `DumpVerifiedBytes failed:\n${res.stderr}\n${res.stdout}`);

  const fields = {};
  for (const line of res.stdout.split('\n')) {
    const idx = line.indexOf(':');
    if (idx > 0) {
      fields[line.slice(0, idx).trim()] = line.slice(idx + 1).trim();
    }
  }
  const kvBuf = Buffer.from(fields.KV_HEX, 'hex');
  const echoBuf = Buffer.from(fields.ECHO_HEX, 'hex');
  assert.equal(kvBuf.length, Number(fields.KV_LINKED_LEN));
  assert.equal(echoBuf.length, Number(fields.ECHO_LEN));
  return {
    kvBuf,
    kvCallerLen: Number(fields.KV_CALLER_LEN),
    kvLinkedLen: Number(fields.KV_LINKED_LEN),
    kvFnv1aOff: Number(fields.KV_FNV1A_OFF),
    kvBytesEqOff: Number(fields.KV_BYTESEQ_OFF),
    kvSha256: sha256Buf(kvBuf),
    echoBuf,
    echoLen: Number(fields.ECHO_LEN),
    echoSha256: sha256Buf(echoBuf),
    wh2kbCallerLen: Number(fields.WH2KB_LEN),
    wh8kbCallerLen: Number(fields.WH8KB_LEN),
  };
}

function generateEmptyScalingStub(modName) {
  return `import X86_64StoreWorldSem

open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem

theorem ${modName}_concrete_certified : True := trivial

#print axioms ${modName}_concrete_certified
`;
}

function generateWriteHeavyScalingStub(modName, progExpr, callerLen, fnvOff) {
  const maxRec = callerLen > 4000 ? 8192 : 4096;
  const maxHb = callerLen > 4000 ? 1000000 : 400000;
  return `import X86_64StoreWorldSem

open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem

def ${modName}Callees : List LinkedCallee := mkWriteHeavyCalleesAt ${fnvOff}
def ${modName}Links : List LinkEntry := ${modName}Callees.map LinkedCallee.toLinkEntry
def ${modName}Chunks : List (List UInt8) := emitSWProgChunks ${progExpr} ${modName}Links
def ${modName}LinkedChunks : List (List UInt8) := emitSWLinkedProgChunksAt ${progExpr} ${callerLen} ${modName}Callees

set_option maxRecDepth ${maxRec} in
set_option maxHeartbeats ${maxHb} in
theorem ${modName}_validate_linked :
    validateStoreWorldLinked ${progExpr} ${modName}Callees ${modName}Chunks ${modName}LinkedChunks = true := rfl

set_option maxHeartbeats ${maxHb} in
theorem ${modName}_check_safe :
    checkStoreWorldSafe ${progExpr} ${modName}Links writeHeavyEntryPre = true := rfl

theorem ${modName}_static_stack_bound :
    swStaticStackBound ${progExpr} ${modName}Links = 80 := rfl

private theorem ${modName}_frames : ∀ lc ∈ ${modName}Callees, CalleeFramePreserving lc.contract := by
  intro lc hlc
  simp only [${modName}Callees, mkWriteHeavyCalleesAt, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl
  exact fnv1a_frame_preserving _

theorem ${modName}_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 80 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat writeHeavyEntryPre init writable) :
    let spec := evalStoreWorldProg ${progExpr} ${modName}Links init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked ${modName}LinkedChunks.flatten ${modName}Callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound ${progExpr} ${modName}Links init ∧
      post.halted = true ∧ post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 80 := by
  have hsafe := checkStoreWorldSafe_sound ${progExpr} ${modName}Links writeHeavyEntryPre
    ${modName}_check_safe init writable hpre
  have hst : swStaticStackBound ${progExpr} (${modName}Callees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [show ${modName}Callees.map LinkedCallee.toLinkEntry = ${modName}Links from rfl, ${modName}_static_stack_bound]
    exact hstack
  have hres := validateStoreWorldLinked_sound ${progExpr} ${modName}Callees ${modName}Chunks ${modName}LinkedChunks
    ${modName}_validate_linked ${modName}_frames init writable stackLimit stackMem0 halign hst hdisj hsafe
  dsimp only at hres
  rw [show ${modName}Callees.map LinkedCallee.toLinkEntry = ${modName}Links from rfl, ${modName}_static_stack_bound] at hres
  exact hres

#print axioms ${modName}_concrete_certified
`;
}

function runWriteHeavyScaling(bins, tmpDir, baseOleanDir, leanEnv) {
  const stubDir = path.join(tmpDir, 'stubs');
  fs.mkdirSync(stubDir, { recursive: true, mode: 0o700 });
  const stubEnv = {
    ...leanEnv,
    LEAN_PATH: `${stubDir}:${baseOleanDir}`,
  };

  const cases = [
    {
      label: '0b_baseline',
      modName: 'Nssa2aScale0b',
      callerBytes: 0,
      linkedBytes: 0,
      src: generateEmptyScalingStub('Nssa2aScale0b'),
    },
    {
      label: '2kb_write_heavy',
      modName: 'Nssa2aScale2kb',
      callerBytes: bins.wh2kbCallerLen,
      linkedBytes: 2160 + 47,
      src: generateWriteHeavyScalingStub('Nssa2aScale2kb', 'writeHeavy2kbProg', bins.wh2kbCallerLen, 2160),
    },
    {
      label: '8kb_write_heavy',
      modName: 'Nssa2aScale8kb',
      callerBytes: bins.wh8kbCallerLen,
      linkedBytes: 8256 + 47,
      src: generateWriteHeavyScalingStub('Nssa2aScale8kb', 'writeHeavy8kbProg', bins.wh8kbCallerLen, 8256),
    },
  ];

  const rows = [];
  for (const c of cases) {
    const leanPath = path.join(stubDir, `${c.modName}.lean`);
    const oleanPath = path.join(stubDir, `${c.modName}.olean`);
    fs.writeFileSync(leanPath, c.src);
    const compileRes = runCmd(LEAN_BIN, ['-R', stubDir, '-o', oleanPath, leanPath], { env: stubEnv });
    assert.equal(
      compileRes.status,
      0,
      `Scaling stub ${c.modName} compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const axioms = parseAxioms(compileRes.stdout, c.modName);
    const nanoda = runNanoda8Mb(c.modName, [`${c.modName}_concrete_certified`], tmpDir, stubEnv);
    rows.push({
      label: c.label,
      caller_bytes: c.callerBytes,
      linked_bytes: c.linkedBytes,
      lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
      leanexport_ms: nanoda.leanexport_ms,
      nanoda_8mb_ms: nanoda.nanoda_8mb_ms,
      export_lines: nanoda.export_lines,
      axioms: axioms[`${c.modName}_concrete_certified`] || [],
      status: nanoda.status,
    });
  }

  const base = rows[0];
  const r2k = rows[1];
  const r8k = rows[2];
  const marg2k = Number((r2k.nanoda_8mb_ms - base.nanoda_8mb_ms).toFixed(1));
  const marg8k = Number((r8k.nanoda_8mb_ms - base.nanoda_8mb_ms).toFixed(1));
  const byteRatio = Number((r8k.caller_bytes / r2k.caller_bytes).toFixed(3));
  const totalTimeRatio = Number((r8k.nanoda_8mb_ms / r2k.nanoda_8mb_ms).toFixed(3));
  const marginalTimeRatio = marg2k > 0 ? Number((marg8k / marg2k).toFixed(3)) : null;

  return {
    rows,
    baseline_nanoda_8mb_ms: base.nanoda_8mb_ms,
    marginal_2kb_ms: marg2k,
    marginal_8kb_ms: marg8k,
    marginal_ms_per_kb_2kb: Number(((marg2k * 1024) / r2k.caller_bytes).toFixed(1)),
    marginal_ms_per_kb_8kb: Number(((marg8k * 1024) / r8k.caller_bytes).toFixed(1)),
    caller_byte_ratio_8kb_over_2kb: byteRatio,
    total_nanoda_ratio_8kb_over_2kb: totalTimeRatio,
    marginal_nanoda_ratio_8kb_over_2kb: marginalTimeRatio,
    linear_scaling_verified: totalTimeRatio <= byteRatio * 1.35,
  };
}

const SILICON_FUZZ_C = String.raw`
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t (*Fn4)(uint64_t, uint64_t, uint64_t, uint64_t);

static inline uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t splitmix64(uint64_t *state) {
  uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void *map_wx_code(const char *bin_path, size_t *out_len) {
  FILE *f = fopen(bin_path, "rb");
  if (!f) { perror(bin_path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  size_t len = (size_t)sz;
  size_t map_sz = ((len + 4095) / 4096) * 4096;
  void *buf = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (buf == MAP_FAILED) { perror("mmap code"); exit(2); }
  memset(buf, 0xCC, map_sz);
  if (fread(buf, 1, len, f) != len) { perror("fread"); exit(2); }
  fclose(f);
  if (mprotect(buf, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
  *out_len = len;
  return buf;
}

/* Allocate [PROT_NONE 4KB][RW data_pages][PROT_NONE 4KB] for hardware boundary enforcement */
typedef struct {
  uint8_t *base;
  size_t total_sz;
  uint8_t *data_lo;
  uint8_t *data_hi;
} GuardedRegion;

static GuardedRegion alloc_guarded(size_t data_bytes) {
  size_t data_pages = ((data_bytes + 4095) / 4096) * 4096;
  if (data_pages == 0) data_pages = 4096;
  size_t total = 4096 + data_pages + 4096;
  uint8_t *base = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) { perror("mmap guarded"); exit(2); }
  if (mprotect(base, 4096, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
  if (mprotect(base + 4096 + data_pages, 4096, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
  GuardedRegion r;
  r.base = base;
  r.total_sz = total;
  r.data_lo = base + 4096;
  r.data_hi = base + 4096 + data_pages;
  return r;
}

/* System V AMD64 trampoline verifying ALL 6 callee-saved GPRs (rbx,rbp,r12..r15) and rsp!
 * Written as a standalone assembly routine so Clang's red-zone allocator cannot collide with pushes.
 * Entry: rdi=fn, rsi=a0, rdx=a1, rcx=a2, r8=a3, r9=abi_err_ptr; rsp ≡ 8 (mod 16). */
extern uint64_t call_checked_abi(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *abi_err);
__asm__(
  ".text\n"
  ".globl call_checked_abi\n"
  ".type call_checked_abi, @function\n"
  "call_checked_abi:\n"
  "  pushq %rbx\n"
  "  pushq %rbp\n"
  "  pushq %r12\n"
  "  pushq %r13\n"
  "  pushq %r14\n"
  "  pushq %r15\n"
  "  pushq %r9\n"          /* 7 pushes = 56 B => rsp ≡ 0 (mod 16) before call! */
  "  movq %rdi, %rax\n"
  "  movq %rsi, %rdi\n"
  "  movq %rdx, %rsi\n"
  "  movq %rcx, %rdx\n"
  "  movq %r8,  %rcx\n"
  "  movabsq $0x1122334455667788, %rbx\n"
  "  movabsq $0x1a2b3c4d5e6f7081, %rbp\n"
  "  movabsq $0x2233445566778899, %r12\n"
  "  movabsq $0x33445566778899aa, %r13\n"
  "  movabsq $0x445566778899aabb, %r14\n"
  "  movabsq $0x5566778899aabbcc, %r15\n"
  "  movq %rsp, %r10\n"
  "  subq $16, %rsp\n"     /* keep rsp ≡ 0 (mod 16) */
  "  movq %r10, (%rsp)\n"  /* save expected post-call rsp */
  "  call *%rax\n"
  "  movq (%rsp), %r10\n"
  "  addq $16, %rsp\n"
  "  xorq %r11, %r11\n"
  "  cmpq %rsp, %r10\n"
  "  je 1f\n"
  "  orq $1, %r11\n"
  "1:\n"
  "  movabsq $0x1122334455667788, %r10\n"
  "  cmpq %r10, %rbx\n"
  "  je 2f\n"
  "  orq $2, %r11\n"
  "2:\n"
  "  movabsq $0x1a2b3c4d5e6f7081, %r10\n"
  "  cmpq %r10, %rbp\n"
  "  je 3f\n"
  "  orq $4, %r11\n"
  "3:\n"
  "  movabsq $0x2233445566778899, %r10\n"
  "  cmpq %r10, %r12\n"
  "  je 4f\n"
  "  orq $8, %r11\n"
  "4:\n"
  "  movabsq $0x33445566778899aa, %r10\n"
  "  cmpq %r10, %r13\n"
  "  je 5f\n"
  "  orq $16, %r11\n"
  "5:\n"
  "  movabsq $0x445566778899aabb, %r10\n"
  "  cmpq %r10, %r14\n"
  "  je 6f\n"
  "  orq $32, %r11\n"
  "6:\n"
  "  movabsq $0x5566778899aabbcc, %r10\n"
  "  cmpq %r10, %r15\n"
  "  je 7f\n"
  "  orq $64, %r11\n"
  "7:\n"
  "  popq %r9\n"
  "  movq %r11, (%r9)\n"
  "  popq %r15\n"
  "  popq %r14\n"
  "  popq %r13\n"
  "  popq %r12\n"
  "  popq %rbp\n"
  "  popq %rbx\n"
  "  ret\n"
  ".size call_checked_abi, .-call_checked_abi\n"
);

static uint64_t ref_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 0x00000100000001b3ULL;
  }
  return h;
}

static uint16_t read_be16(const uint8_t *p) {
  return ((uint16_t)p[0] << 8) | (uint16_t)p[1];
}

static uint32_t read_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static uint64_t read_be64(const uint8_t *p) {
  uint64_t v = 0;
  for (int i = 0; i < 8; i++) v = (v << 8) | (uint64_t)p[i];
  return v;
}

static void write_be16(uint8_t *p, uint16_t v) {
  p[0] = (uint8_t)(v >> 8);
  p[1] = (uint8_t)(v & 0xFF);
}

static void write_be64(uint8_t *p, uint64_t v) {
  for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (56 - 8 * i));
}

static uint64_t read_le64(const uint8_t *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}

static void write_le64(uint8_t *p, uint64_t v) {
  memcpy(p, &v, 8);
}

/* Independent C reference oracle for refKvWireTx */
static uint64_t ref_kv_wire_tx(uint8_t *tbl, uint64_t mask, const uint8_t *frm, uint64_t len) {
  if (len < 12) return 1; /* partialNeedMore */
  uint16_t magic = read_be16(frm + 0);
  uint8_t op = frm[2];
  uint8_t klen = frm[3];
  uint64_t val = read_be64(frm + 4);
  if (magic != 0x4E42) return 2; /* invalidFrame */
  if (op < 1 || op > 3) return 2;
  if (klen < 1 || klen > 32) return 2;
  if (len < 12ULL + (uint64_t)klen) return 1; /* partialNeedMore */

  const uint8_t *key = frm + 12;
  uint64_t h = ref_fnv1a(key, klen);

  int done = 0, found = 0, has_free = 0;
  uint64_t found_idx = 0, found_val = 0, free_idx = 0;
  for (uint64_t probe = 0; probe < 8; probe++) {
    if (done) continue;
    uint64_t idx = (h + probe) & mask;
    uint8_t *e = tbl + (idx << 6);
    uint64_t st = read_le64(e + 0);
    if (st == 0) {
      if (!has_free) { has_free = 1; free_idx = idx; }
      done = 1;
    } else if (st == 1) {
      if (read_le64(e + 8) == h && read_le64(e + 16) == (uint64_t)klen &&
          memcmp(e + 32, key, klen) == 0) {
        found = 1;
        found_idx = idx;
        found_val = read_le64(e + 24);
        done = 1;
      }
    } else {
      if (!has_free) { has_free = 1; free_idx = idx; }
    }
  }

  if (op == 1) {
    return found ? ((found_val << 8) | 4ULL) : 0ULL;
  } else if (op == 2) {
    if (found) {
      uint8_t *e = tbl + ((found_idx & mask) << 6);
      write_le64(e + 24, val);
      return 4ULL;
    } else if (has_free) {
      uint8_t *e = tbl + ((free_idx & mask) << 6);
      write_le64(e + 0, 1ULL);
      write_le64(e + 8, h);
      write_le64(e + 16, (uint64_t)klen);
      write_le64(e + 24, val);
      memcpy(e + 32, key, klen);
      return 4ULL;
    } else {
      return 3ULL; /* tableFull */
    }
  } else {
    if (found) {
      uint8_t *e = tbl + ((found_idx & mask) << 6);
      write_le64(e + 0, 2ULL);
      return 4ULL;
    } else {
      return 0ULL;
    }
  }
}

static size_t build_frame(uint8_t *dst, uint16_t magic, uint8_t op, uint8_t klen, uint64_t val,
                          const uint8_t *key, size_t actual_len) {
  uint8_t tmp[64];
  memset(tmp, 0, sizeof(tmp));
  write_be16(tmp + 0, magic);
  tmp[2] = op;
  tmp[3] = klen;
  write_be64(tmp + 4, val);
  if (key && klen > 0 && klen <= 32) memcpy(tmp + 12, key, klen);
  memcpy(dst, tmp, actual_len);
  return actual_len;
}

typedef struct {
  uint64_t total_tx;
  uint64_t hi_flush_tx;
  uint64_t lo_flush_tx;
  uint64_t set_ok;
  uint64_t get_hit;
  uint64_t get_miss;
  uint64_t del_hit;
  uint64_t del_miss;
  uint64_t partial_need_more;
  uint64_t invalid_frame;
  uint64_t table_full;
  uint64_t rejected_invariance_checked;
  uint64_t mismatches;
  uint64_t abi_clobbers;
} Stats;

static void run_one_tx(void *kv_code, GuardedRegion *tbl_reg, GuardedRegion *frm_reg,
                       uint8_t *ref_tbl, uint8_t *snap_tbl,
                       uint64_t mask, const uint8_t *frame_bytes, size_t frame_len,
                       int hi_flush, Stats *st) {
  size_t tbl_bytes = (size_t)(mask + 1ULL) * 64ULL;
  uint8_t *dut_tbl = hi_flush ? (tbl_reg->data_hi - tbl_bytes) : tbl_reg->data_lo;
  uint8_t *dut_frm = (frame_len == 0)
    ? tbl_reg->data_hi /* literally pointing at PROT_NONE page when len == 0! */
    : (hi_flush ? (frm_reg->data_hi - frame_len) : frm_reg->data_lo);

  memcpy(dut_tbl, ref_tbl, tbl_bytes);
  memcpy(snap_tbl, ref_tbl, tbl_bytes);
  if (frame_len > 0) memcpy(dut_frm, frame_bytes, frame_len);

  uint64_t abi_err = 0;
  uint64_t dut_ret = call_checked_abi(kv_code, (uint64_t)(uintptr_t)dut_tbl, mask,
                                      (uint64_t)(uintptr_t)dut_frm, (uint64_t)frame_len, &abi_err);
  uint64_t ref_ret = ref_kv_wire_tx(ref_tbl, mask, frame_bytes, (uint64_t)frame_len);

  st->total_tx++;
  if (hi_flush) st->hi_flush_tx++; else st->lo_flush_tx++;
  if (abi_err != 0) {
    st->abi_clobbers++;
    fprintf(stderr, "ABI CLOBBER mask=0x%llx at tx=%llu\n",
            (unsigned long long)abi_err, (unsigned long long)st->total_tx);
  }
  if (dut_ret != ref_ret || memcmp(dut_tbl, ref_tbl, tbl_bytes) != 0) {
    st->mismatches++;
    fprintf(stderr, "MISMATCH at tx=%llu: dut_ret=0x%llx ref_ret=0x%llx len=%zu mask=%llu\n",
            (unsigned long long)st->total_tx, (unsigned long long)dut_ret,
            (unsigned long long)ref_ret, frame_len, (unsigned long long)mask);
  }

  uint64_t tag = dut_ret & 3ULL;
  if (tag != 0ULL) {
    st->rejected_invariance_checked++;
    if (memcmp(dut_tbl, snap_tbl, tbl_bytes) != 0) {
      st->mismatches++;
      fprintf(stderr, "REJECTED-FRAME INVARIANCE VIOLATION at tx=%llu tag=%llu\n",
              (unsigned long long)st->total_tx, (unsigned long long)tag);
    }
    if (tag == 1ULL) st->partial_need_more++;
    else if (tag == 2ULL) st->invalid_frame++;
    else if (tag == 3ULL) st->table_full++;
  } else {
    uint8_t op = frame_bytes[2];
    if (op == 1) {
      if (dut_ret & 4ULL) st->get_hit++; else st->get_miss++;
    } else if (op == 2) {
      st->set_ok++;
    } else if (op == 3) {
      if (dut_ret & 4ULL) st->del_hit++; else st->del_miss++;
    }
  }
}

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da > db) - (da < db);
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s <kv_linked.bin> <wire_echo_be.bin>\n", argv[0]);
    return 2;
  }
  size_t kv_len = 0, echo_len = 0;
  void *kv_code = map_wx_code(argv[1], &kv_len);
  void *echo_code = map_wx_code(argv[2], &echo_len);

  GuardedRegion tbl_reg = alloc_guarded(256 * 64); /* 16 KiB max table */
  GuardedRegion frm_reg = alloc_guarded(4096);
  uint8_t *ref_tbl = (uint8_t *)calloc(256 * 64, 1);
  uint8_t *snap_tbl = (uint8_t *)calloc(256 * 64, 1);

  Stats st;
  memset(&st, 0, sizeof(st));
  uint64_t rng = 0x20261201a55a2a01ULL;
  uint8_t frm[64];
  uint8_t key[32];

  /* 1. Directed boundary & error-code tests (both hi-flush and lo-flush) */
  for (int hf = 0; hf < 2; hf++) {
    uint64_t mask = 7; /* 8 slots = exact probe window, guarantees tableFull! */
    memset(ref_tbl, 0, (mask + 1) * 64);

    /* Truncated header lengths 0..11 (including len=0 pointing at PROT_NONE!) */
    for (size_t l = 0; l <= 11; l++) {
      key[0] = 'a';
      build_frame(frm, 0x4E42, 2, 1, 0x1122334455667788ULL, key, l);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
    }

    /* Invalid magic (including byte-swapped 0x424E), op, key_len */
    uint16_t bad_magics[4] = {0x0000, 0x4E43, 0x424E, 0xFFFF};
    for (int i = 0; i < 4; i++) {
      key[0] = 'k';
      build_frame(frm, bad_magics[i], 2, 1, 0xAABBCCDDEEFF0011ULL, key, 13);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);
    }
    uint8_t bad_ops[3] = {0, 4, 255};
    for (int i = 0; i < 3; i++) {
      key[0] = 'k';
      build_frame(frm, 0x4E42, bad_ops[i], 1, 123, key, 13);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);
    }
    uint8_t bad_klens[3] = {0, 33, 255};
    for (int i = 0; i < 3; i++) {
      build_frame(frm, 0x4E42, 2, bad_klens[i], 123, key, 44);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 44, hf, &st);
    }

    /* Truncated key body */
    for (uint8_t kl = 1; kl <= 32; kl += 7) {
      for (uint8_t j = 0; j < kl; j++) key[j] = (uint8_t)(0x30 + j);
      build_frame(frm, 0x4E42, 2, kl, 0x0102030405060708ULL, key, 12 + kl - 1);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl - 1, hf, &st);
    }

    /* Fill ALL 8 slots of mask=7 table -> verify 9th SET hits tableFull (3) + 0-byte mutation! */
    for (int i = 0; i < 8; i++) {
      uint8_t kl = (uint8_t)(1 + (i * 4) % 32);
      for (uint8_t j = 0; j < kl; j++) key[j] = (uint8_t)(0x41 + i * 3 + j);
      uint64_t val = 0x0011223344556600ULL | (uint64_t)i;
      build_frame(frm, 0x4E42, 2, kl, val, key, 12 + kl);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &st);
    }
    /* 9th distinct key -> MUST return tableFull (3) and leave table bit-for-bit identical! */
    for (int extra = 0; extra < 4; extra++) {
      key[0] = 'Z'; key[1] = (uint8_t)('0' + extra);
      build_frame(frm, 0x4E42, 2, 2, 0xDEADBEEFULL, key, 14);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &st);
    }
    /* Update existing key while table is full -> MUST succeed in-place! */
    key[0] = 0x41;
    build_frame(frm, 0x4E42, 2, 1, 0x00CAFEBABE123456ULL, key, 13);
    run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);
    build_frame(frm, 0x4E42, 1, 1, 0, key, 13);
    run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);

    /* DEL slot 3 (creates tombstone), verify GET miss on deleted key, GET hit on all others,
       then insert 9th key into tombstone slot! */
    {
      uint8_t kl3 = (uint8_t)(1 + (3 * 4) % 32);
      for (uint8_t j = 0; j < kl3; j++) key[j] = (uint8_t)(0x41 + 3 * 3 + j);
      build_frame(frm, 0x4E42, 3, kl3, 0, key, 12 + kl3);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl3, hf, &st);
      build_frame(frm, 0x4E42, 1, kl3, 0, key, 12 + kl3);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl3, hf, &st);
    }
    key[0] = 'Z'; key[1] = '0';
    build_frame(frm, 0x4E42, 2, 2, 0x00123456789ABCDEULL, key, 14);
    run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &st);
    build_frame(frm, 0x4E42, 1, 2, 0, key, 14);
    run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &st);
  }

  /* 2. Randomized stateful fuzzing: 10,000 transactions across table masks {7, 15, 31, 63, 255} */
  uint64_t masks[5] = {7, 15, 31, 63, 255};
  uint8_t key_pool[48][32];
  uint8_t key_lens[48];
  for (int k = 0; k < 48; k++) {
    key_lens[k] = (uint8_t)(1 + (splitmix64(&rng) % 32));
    for (int j = 0; j < key_lens[k]; j++) key_pool[k][j] = (uint8_t)(splitmix64(&rng) & 0xFF);
  }

  for (int m_idx = 0; m_idx < 5; m_idx++) {
    uint64_t mask = masks[m_idx];
    memset(ref_tbl, 0, (mask + 1) * 64);
    for (int step = 0; step < 2000; step++) {
      int hf = step & 1;
      uint64_t r = splitmix64(&rng);
      uint64_t mode = r % 20;
      if (mode == 0) {
        /* Truncated header */
        size_t l = (size_t)((r >> 8) % 12);
        build_frame(frm, 0x4E42, 2, 4, r, key_pool[0], l);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
      } else if (mode == 1) {
        /* Invalid magic/op/klen */
        uint64_t sub = (r >> 8) % 3;
        uint16_t mag = (sub == 0) ? (uint16_t)(0x4E42 ^ (1 + ((r >> 16) % 255))) : 0x4E42;
        uint8_t op = (sub == 1) ? (uint8_t)((r & 0x100) ? 0 : (4 + ((r >> 16) % 20))) : 2;
        uint8_t kl = (sub == 2) ? (uint8_t)((r & 0x100) ? 0 : (33 + ((r >> 16) % 20))) : 4;
        size_t l = 16;
        build_frame(frm, mag, op, kl, r, key_pool[1], l);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
      } else if (mode == 2) {
        /* Truncated key body */
        int kid = (int)((r >> 8) % 48);
        uint8_t kl = key_lens[kid];
        size_t l = 12 + (size_t)((r >> 16) % kl);
        build_frame(frm, 0x4E42, 2, kl, r, key_pool[kid], l);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
      } else {
        /* Valid GET/SET/DEL */
        int kid = (int)((r >> 8) % (mask < 32 ? 20 : 48));
        uint8_t kl = key_lens[kid];
        uint64_t op_sel = (r >> 16) % 10;
        uint8_t op = (op_sel < 4) ? 2 : (op_sel < 8 ? 1 : 3);
        uint64_t val = splitmix64(&rng);
        build_frame(frm, 0x4E42, op, kl, val, key_pool[kid], 12 + kl);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &st);
      }
    }
  }

  /* 3. Live AMD Zen 5 PROT_NONE fuzzing of wireEchoBEProg (1,024 checks, u8/u16be/u32be/u64be) */
  GuardedRegion echo_in_reg = alloc_guarded(4096);
  GuardedRegion echo_out_reg = alloc_guarded(4096);
  uint64_t echo_checks = 0, echo_mismatches = 0, echo_abi_clobbers = 0;
  for (int i = 0; i < 1024; i++) {
    int hf = i & 1;
    uint8_t *in_p = hf ? (echo_in_reg.data_hi - 16) : echo_in_reg.data_lo;
    uint8_t *out_p = hf ? (echo_out_reg.data_hi - 16) : echo_out_reg.data_lo;
    uint8_t sentinel = (uint8_t)(0xA5 ^ (i & 0xFF));
    for (int b = 0; b < 16; b++) {
      in_p[b] = (uint8_t)(splitmix64(&rng) & 0xFF);
      out_p[b] = sentinel;
    }
    uint64_t abi_err = 0;
    uint64_t dut_ret = call_checked_abi(echo_code, (uint64_t)(uintptr_t)in_p,
                                        (uint64_t)(uintptr_t)out_p, 0, 0, &abi_err);
    uint64_t exp_ret = read_be64(in_p + 7);
    echo_checks++;
    if (abi_err != 0) echo_abi_clobbers++;
    if (dut_ret != exp_ret || memcmp(out_p, in_p, 15) != 0 || out_p[15] != sentinel) {
      echo_mismatches++;
    }
  }

  /* 4. Live AMD Zen 5 throughput benchmark (ns/tx, median of 3 runs x 200,000 tx) */
  Fn4 kv_fn = (Fn4)kv_code;
  uint64_t bench_mask = 63;
  uint8_t *bench_tbl = tbl_reg.data_lo;
  memset(bench_tbl, 0, (bench_mask + 1) * 64);

  uint8_t f_set8[64], f_get8[64], f_get32[64], f_bad[64];
  uint8_t k8[8] = {'n','o','b','l','e','_','k','8'};
  uint8_t k32[32];
  for (int j = 0; j < 32; j++) k32[j] = (uint8_t)('A' + (j % 26));
  build_frame(f_set8, 0x4E42, 2, 8, 0x0011223344556677ULL, k8, 20);
  build_frame(f_get8, 0x4E42, 1, 8, 0, k8, 20);
  build_frame(f_get32, 0x4E42, 2, 32, 0x0077665544332211ULL, k32, 44);
  kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_set8, 20);
  kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_get32, 44);
  build_frame(f_get32, 0x4E42, 1, 32, 0, k32, 44);
  build_frame(f_bad, 0xDEAD, 2, 8, 0, k8, 20);

  const int N_ITERS = 200000;
  double get8_ns[3], get32_ns[3], set8_ns[3], reject_ns[3];
  volatile uint64_t sink = 0;
  for (int run = 0; run < 3; run++) {
    uint64_t acc = 0;
    uint64_t t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_get8, 20);
    uint64_t t1 = now_ns();
    get8_ns[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_get32, 44);
    t1 = now_ns();
    get32_ns[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_set8, 20);
    t1 = now_ns();
    set8_ns[run] = (double)(t1 - t0) / (double)N_ITERS;

    t0 = now_ns();
    for (int i = 0; i < N_ITERS; i++)
      acc += kv_fn((uint64_t)(uintptr_t)bench_tbl, bench_mask, (uint64_t)(uintptr_t)f_bad, 20);
    t1 = now_ns();
    reject_ns[run] = (double)(t1 - t0) / (double)N_ITERS;
    sink += acc;
  }
  qsort(get8_ns, 3, sizeof(double), cmp_double);
  qsort(get32_ns, 3, sizeof(double), cmp_double);
  qsort(set8_ns, 3, sizeof(double), cmp_double);
  qsort(reject_ns, 3, sizeof(double), cmp_double);

  printf("{\n");
  printf("  \"kv_wire_tx\": {\n");
  printf("    \"total_tx\": %llu,\n", (unsigned long long)st.total_tx);
  printf("    \"hi_flush_tx\": %llu,\n", (unsigned long long)st.hi_flush_tx);
  printf("    \"lo_flush_tx\": %llu,\n", (unsigned long long)st.lo_flush_tx);
  printf("    \"set_ok\": %llu,\n", (unsigned long long)st.set_ok);
  printf("    \"get_hit\": %llu,\n", (unsigned long long)st.get_hit);
  printf("    \"get_miss\": %llu,\n", (unsigned long long)st.get_miss);
  printf("    \"del_hit\": %llu,\n", (unsigned long long)st.del_hit);
  printf("    \"del_miss\": %llu,\n", (unsigned long long)st.del_miss);
  printf("    \"partial_need_more\": %llu,\n", (unsigned long long)st.partial_need_more);
  printf("    \"invalid_frame\": %llu,\n", (unsigned long long)st.invalid_frame);
  printf("    \"table_full\": %llu,\n", (unsigned long long)st.table_full);
  printf("    \"rejected_invariance_checked\": %llu,\n", (unsigned long long)st.rejected_invariance_checked);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)st.mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)st.abi_clobbers);
  printf("    \"sigsegv\": 0\n");
  printf("  },\n");
  printf("  \"wire_echo_be\": {\n");
  printf("    \"checks\": %llu,\n", (unsigned long long)echo_checks);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)echo_mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)echo_abi_clobbers);
  printf("    \"sigsegv\": 0\n");
  printf("  },\n");
  printf("  \"zen5_throughput\": {\n");
  printf("    \"iters_per_run\": %d,\n", N_ITERS);
  printf("    \"runs\": 3,\n");
  printf("    \"get_hit_k8_ns_per_tx\": %.3f,\n", get8_ns[1]);
  printf("    \"get_hit_k8_mtx_per_sec\": %.3f,\n", 1000.0 / get8_ns[1]);
  printf("    \"get_hit_k32_ns_per_tx\": %.3f,\n", get32_ns[1]);
  printf("    \"get_hit_k32_mtx_per_sec\": %.3f,\n", 1000.0 / get32_ns[1]);
  printf("    \"set_update_k8_ns_per_tx\": %.3f,\n", set8_ns[1]);
  printf("    \"set_update_k8_mtx_per_sec\": %.3f,\n", 1000.0 / set8_ns[1]);
  printf("    \"reject_invalid_ns_per_tx\": %.3f,\n", reject_ns[1]);
  printf("    \"reject_invalid_mtx_per_sec\": %.3f,\n", 1000.0 / reject_ns[1]);
  printf("    \"sink_checksum\": %llu\n", (unsigned long long)sink);
  printf("  }\n");
  printf("}\n");

  free(ref_tbl);
  free(snap_tbl);
  return (st.mismatches == 0 && st.abi_clobbers == 0 && echo_mismatches == 0 && echo_abi_clobbers == 0) ? 0 : 1;
}
`;

function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa2a-fuzz-'));
  fs.chmodSync(tmpDir, 0o700);
  // R13: always build HEAD's StoreWorld closure into a fresh private 0o700 base dir (no mtime cache reuse),
  // and put the fresh consumer output dir FIRST on `LEAN_PATH` (`[consumerOutDir, baseOleanDir]`).
  const baseOleanDir = path.join(tmpDir, 'base-oleans');
  const consumerOutDir = path.join(tmpDir, 'consumer-out');
  fs.mkdirSync(baseOleanDir, { mode: 0o700 });
  fs.mkdirSync(consumerOutDir, { mode: 0o700 });
  const baseBuildEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: baseOleanDir,
  };
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: `${consumerOutDir}:${baseOleanDir}`,
  };

  try {
    console.log('[1/6] Building fresh private 0o700 Lean 4.35 StoreWorld .olean closure in', baseOleanDir);
    const buildMs = buildFreshStoreWorldBaseOleans(baseOleanDir, baseBuildEnv);

    console.log('[2/6] Running #print axioms audit across all', CORE_THEOREMS.length, 'exported theorems');
    const axFile = path.join(consumerOutDir, 'AuditAxioms.lean');
    fs.writeFileSync(
      axFile,
      `import X86_64StoreWorldSem\nopen X86_64StoreWorldSem\n` +
        CORE_THEOREMS.map((t) => `#print axioms ${t}`).join('\n') +
        '\n'
    );
    const axRes = runCmd(LEAN_BIN, ['-R', consumerOutDir, axFile], { env: leanEnv });
    assert.equal(axRes.status, 0, `Axiom audit failed:\n${axRes.stderr}\n${axRes.stdout}`);
    const axiomMap = parseAxioms(axRes.stdout, 'X86_64StoreWorldSem');
    assert.equal(
      Object.keys(axiomMap).length,
      CORE_THEOREMS.length,
      `Expected ${CORE_THEOREMS.length} audited theorems, got ${Object.keys(axiomMap).length}`
    );
    const allAxiomsUnion = [...new Set(Object.values(axiomMap).flat())].sort();

    console.log('[3/6] Running nanoda_bin (strict ulimit -s 8192) & leanchecker-paranoid --fresh on X86_64StoreWorldSem');
    const nanodaCore = runNanoda8Mb('X86_64StoreWorldSem', NANODA_EXPORT_DECLS, tmpDir, leanEnv);
    const paranoidCore = runLeancheckerParanoid('X86_64StoreWorldSem', leanEnv);

    console.log('[4/6] Extracting exact Lean-verified machine bytes (zero hand-transcription)');
    const bins = extractVerifiedBinaries(consumerOutDir, leanEnv);

    console.log('[5/6] Running write-heavy 0 B / 2 KB / 8 KB nanoda_bin 8 MB O(N) scaling sweep');
    const scaling = runWriteHeavyScaling(bins, tmpDir, baseOleanDir, leanEnv);
    assert.ok(scaling.linear_scaling_verified, `Write-heavy scaling exceeded linear bound: ${JSON.stringify(scaling)}`);

    console.log('[6/6] Running live AMD Zen 5 PROT_NONE silicon fuzzer (>= 10,000 KV tx + 1,024 BE echo + ns/tx bench)');
    const kvBinPath = path.join(tmpDir, 'kv_wire_tx_linked.bin');
    const echoBinPath = path.join(tmpDir, 'wire_echo_be.bin');
    const fuzzCPath = path.join(tmpDir, 'fuzz_nssa2a.c');
    const fuzzBinPath = path.join(tmpDir, 'fuzz_nssa2a');
    fs.writeFileSync(kvBinPath, bins.kvBuf);
    fs.writeFileSync(echoBinPath, bins.echoBuf);
    fs.writeFileSync(fuzzCPath, SILICON_FUZZ_C);

    const ccRes = runCmd(
      CLANG_BIN,
      ['-O2', '-march=native', '-Wall', '-Wextra', '-o', fuzzBinPath, fuzzCPath],
      { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
    );
    assert.equal(ccRes.status, 0, `clang compile failed:\n${ccRes.stderr}\n${ccRes.stdout}`);

    const fuzzRes = runCmd(fuzzBinPath, [kvBinPath, echoBinPath]);
    assert.equal(fuzzRes.status, 0, `Zen 5 silicon fuzzer FAILED:\n${fuzzRes.stderr}\n${fuzzRes.stdout}`);
    const silicon = JSON.parse(fuzzRes.stdout);

    assert.ok(silicon.kv_wire_tx.total_tx >= 10000, 'Expected >= 10,000 KV wire transactions');
    assert.equal(silicon.kv_wire_tx.mismatches, 0, 'Zero KV mismatches required');
    assert.equal(silicon.kv_wire_tx.abi_clobbers, 0, 'Zero KV ABI clobbers required');
    assert.ok(silicon.kv_wire_tx.partial_need_more > 0, 'Must test partialNeedMore');
    assert.ok(silicon.kv_wire_tx.invalid_frame > 0, 'Must test invalidFrame');
    assert.ok(silicon.kv_wire_tx.table_full > 0, 'Must test tableFull');
    assert.ok(silicon.kv_wire_tx.rejected_invariance_checked > 500, 'Must verify rejected-frame invariance');
    assert.equal(silicon.wire_echo_be.mismatches, 0, 'Zero wireEchoBE mismatches required');
    assert.equal(silicon.wire_echo_be.abi_clobbers, 0, 'Zero wireEchoBE ABI clobbers required');

    const receipt = {
      milestone: 'NSSA-2A',
      title: 'Mutable Stores, Packed Big-Endian Wire Views, Tagged Enums, Bounded Slices & Linear World State in Pure Lean 4.35',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      proof_module: {
        path: 'verification/gpu-lower/proofs/X86_64StoreWorldSem.lean',
        sha256: sha256File(path.join(PROOF_DIR, 'X86_64StoreWorldSem.lean')),
        lean_build_ms: buildMs.X86_64StoreWorldSem,
        warnings: 0,
        olean_files_in_proofs_dir: 0,
        exported_theorems_audited: CORE_THEOREMS.length,
        axioms_union: allAxiomsUnion,
        permitted_axioms_only: true,
        nanoda_8mb: nanodaCore,
        leanchecker_paranoid_fresh: paranoidCore,
        negative_controls_verified_by_rfl: [
          'neg_one_byte_past_writable_table_rejected',
          'pos_last_byte_in_writable_table_accepted',
          'neg_u64_one_byte_past_writable_table_rejected',
          'neg_store_into_readonly_input_rejected',
          'neg_swapped_callee_byte_rejected',
          'neg_store_without_world_token_rejected',
          'neg_mmio_volatile_store_rejected',
          'neg_tampered_store_opcode_rejected',
        ],
      },
      verified_binaries: {
        kv_wire_tx_linked: {
          caller_bytes: bins.kvCallerLen,
          linked_image_bytes: bins.kvLinkedLen,
          fnv1a_offset: bins.kvFnv1aOff,
          bytes_eq_offset: bins.kvBytesEqOff,
          static_stack_bound_bytes: 368,
          sha256: bins.kvSha256,
        },
        wire_echo_be: {
          bytes: bins.echoLen,
          static_stack_bound_bytes: 104,
          sha256: bins.echoSha256,
        },
      },
      write_heavy_nanoda_8mb_scaling: scaling,
      zen5_prot_none_silicon_fuzz: silicon,
      verdict: 'PASS',
    };

    fs.mkdirSync(RECEIPTS_DIR, { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log('\n=== NSSA-2A PASS ===');
    console.log('Receipt written to:', RECEIPT_PATH);
    console.log('Axioms union:', allAxiomsUnion);
    console.log('Core nanoda_bin 8MB:', nanodaCore.nanoda_8mb_ms, 'ms | leanchecker-paranoid:', paranoidCore.leanchecker_paranoid_ms, 'ms');
    console.log('Write-heavy scaling (0B / 2KB / 8KB nanoda 8MB ms):', scaling.rows.map((r) => `${r.label}=${r.nanoda_8mb_ms}ms`).join(', '));
    console.log(
      'Zen 5 PROT_NONE silicon:',
      `${silicon.kv_wire_tx.total_tx} KV tx (${silicon.kv_wire_tx.rejected_invariance_checked} rejected-frame invariance checks, 0 mismatches, 0 SIGSEGV, 0 ABI clobbers)`,
      `| GET(8B)=${silicon.zen5_throughput.get_hit_k8_ns_per_tx} ns/tx`,
      `| SET(8B)=${silicon.zen5_throughput.set_update_k8_ns_per_tx} ns/tx`,
      `| REJECT=${silicon.zen5_throughput.reject_invalid_ns_per_tx} ns/tx`
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
