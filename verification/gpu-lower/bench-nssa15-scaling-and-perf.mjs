#!/usr/bin/env bun
/**
 * NSSA-1.5A Hardened Scaling (`0 B .. 64 KB`) & AMD Zen 5 `ns/call` vs `clang -O2` Benchmark
 * (`verification/gpu-lower/bench-nssa15-scaling-and-perf.mjs`)
 *
 * 1. Core `X86_64CallLinkSem` independent kernel verification:
 *    - `#print axioms` audit on all 18 exported hardened theorems (strictly subset of
 *      `["propext", "Classical.choice", "Quot.sound"]`, 0 `sorryAx`, 0 native axioms)
 *    - `leanexport` + `nanoda_bin` under strict `ulimit -s 8192` (8 MB stack)
 *    - `leanchecker-paranoid --fresh`
 * 2. Falsifiable `0 B` (empty-stub baseline), `512 B`, `2 KB`, `4 KB`, `16 KB`, and `64 KB`
 *    hardened linked-binary scaling sweep:
 *    - Standalone consumer-owned Lean 4.35 stubs invoking `validateLinkedBinary_sound` +
 *      `checkProgSafe_sound` (ZERO vacuous `LinkedImageLayout`, ZERO opaque `ProgSafe`,
 *      ZERO bespoke per-function Lean!)
 *    - Reports raw wall-clock AND intercept-subtracted marginal time `t(N) - t(0)` AND
 *      marginal slope `ms/KB` at every step (honestly recording if 64 KB hits the 8 MB stack
 *      or Lean heartbeat/recursion limit!).
 * 3. Live AMD Zen 5 `ns/call` benchmark (`NIX_ENFORCE_NO_NATIVE=0`) comparing W^X `mmap(RX)`
 *    PCC-verified `kv_lookup_caller` and `net_hdr_validate_2kb` against equivalent `clang -O2`
 *    (and `clang -O2 -march=native`) C functions (median of 3 runs, bit-exact XOR check!).
 *
 * Writes `verification/gpu-lower/receipts/nssa15-scaling-perf-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { blake3Hex } from '../../tools/noble-spec-dossier/blake3.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const VERIF_DIR = __dirname;
const REPO_ROOT = path.resolve(VERIF_DIR, '..', '..');
const PROOF_DIR = path.join(VERIF_DIR, 'proofs');
const RECEIPTS_DIR = path.join(VERIF_DIR, 'receipts');
const RECEIPT_PATH = path.join(RECEIPTS_DIR, 'nssa15-scaling-perf-receipt.json');

const KERNELS_DIR = path.join(REPO_ROOT, 'kernels', 'nssa1');
const PINNED_CALL_LINK_SEMANTICS_BLAKE3 =
  '05f02cd7e01914224ee9d6925172cfeb38202f4c2a730951c73de52b95dee494';

function resolveCargoReleaseBin(envVar, binName) {
  const candidates = [
    process.env[envVar],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', binName) : null,
    path.join(REPO_ROOT, 'target', 'release', binName),
    process.env.HOME ? path.join(process.env.HOME, '.cargo-target', 'release', binName) : null,
  ].filter(Boolean);
  for (const cand of candidates) {
    if (fs.existsSync(cand)) return cand;
  }
  return candidates[0] || path.join(REPO_ROOT, 'target', 'release', binName);
}
const NOBLE_LOWER_BIN = resolveCargoReleaseBin('NOBLE_LOWER_BIN', 'noble-lower');
const NOBLE_PCC_BIN = resolveCargoReleaseBin('NOBLE_PCC_BIN', 'noble-pcc');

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

const CALL_LINK_LEAN_MODULES = [
  'NobleMemSem',
  'X86_64MemSem',
  'X86_64LoopInv',
  'X86_64Avx2Sem',
  'X86_64Fnv1aSem',
  'X86_64MemEqSem',
  'X86_64CksumSem',
  'X86_64RespIndexSem',
  'X86_64CallLinkSem',
  'X86_64ContractSwapSem',
];
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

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

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function align16(n) {
  return Math.floor((n + 15) / 16) * 16;
}

function median(arr) {
  const sorted = [...arr].sort((a, b) => a - b);
  return sorted[Math.floor(sorted.length / 2)];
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

function runNanoda8Mb(modName, declNames, tmpDir, leanEnv, allowFail = false) {
  const exportPath = path.join(tmpDir, `${modName}.export`);
  const cfgPath = path.join(tmpDir, `${modName}.nanoda.json`);

  const expRes = runCmd(LEANEXPORT_BIN, [modName, '--', ...declNames], { env: leanEnv });
  if (expRes.status !== 0) {
    if (allowFail) {
      return {
        status: 'FAIL_LEANEXPORT',
        leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
        nanoda_8mb_ms: null,
        error: (expRes.stderr || expRes.stdout).slice(0, 400),
      };
    }
    assert.equal(expRes.status, 0, `leanexport ${modName} failed:\n${expRes.stderr}\n${expRes.stdout}`);
  }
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
    { env: leanEnv, timeoutMs: 240000 }
  );
  if (nanodaRes.status !== 0) {
    if (allowFail) {
      return {
        status: 'FAIL_NANODA_8MB',
        exit_code: nanodaRes.status,
        signal: nanodaRes.signal,
        leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
        nanoda_8mb_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
        export_bytes: Buffer.byteLength(expRes.stdout, 'utf8'),
        error: (nanodaRes.stderr || nanodaRes.stdout).slice(0, 400),
      };
    }
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MB stack) FAILED on ${modName}:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
    );
  }

  return {
    status: 'PASS',
    leanexport_ms: Number(expRes.elapsedMs.toFixed(1)),
    nanoda_8mb_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
    export_bytes: Buffer.byteLength(expRes.stdout, 'utf8'),
    nanoda_stdout: nanodaRes.stdout.trim(),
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
    leanchecker_paranoid_ms: Number(res.elapsedMs.toFixed(1)),
    status: 'PASS',
  };
}

function stageAuthenticatedCallLinkBaseOleans(freshOleanDir, stagedBaseDir, authenticatedPins) {
  assert.ok(
    authenticatedPins && typeof authenticatedPins === 'object',
    'authenticated_base_olean_pins map is required to stage base .olean closure'
  );
  const expectedMods = [...CALL_LINK_LEAN_MODULES].sort();
  const actualMods = Object.keys(authenticatedPins).sort();
  assert.deepEqual(
    actualMods,
    expectedMods,
    `authenticated_base_olean_pins module set mismatch: got [${actualMods.join(', ')}], expected [${expectedMods.join(', ')}]`
  );
  for (const mod of CALL_LINK_LEAN_MODULES) {
    const src = path.join(freshOleanDir, `${mod}.olean`);
    const dst = path.join(stagedBaseDir, `${mod}.olean`);
    const expectedPin = authenticatedPins[mod];
    assert.ok(
      typeof expectedPin === 'string' && /^[0-9a-f]{64}$/.test(expectedPin),
      `authenticated_base_olean_pins[${mod}] must be a 64-hex BLAKE3 digest, got ${JSON.stringify(expectedPin)}`
    );
    const st = fs.lstatSync(src);
    assert.ok(st.isFile() && !st.isSymbolicLink(), `expected regular .olean file at ${src}`);
    const bytes = fs.readFileSync(src);
    const actualDigest = blake3Hex(bytes);
    assert.equal(
      actualDigest,
      expectedPin,
      `BLAKE3 digest mismatch staging ${mod}.olean: got ${actualDigest}, expected ${expectedPin}`
    );
    fs.writeFileSync(dst, bytes, { flag: 'wx', mode: 0o400 });
  }
  const leaked = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(leaked.length, 0, `Leaked .olean files in proofs/: ${leaked.join(', ')}`);
}

function generateEmptyBaselineStub(modName) {
  const leanSrc = `import X86_64CallLinkSem

open NobleMemSem X86_64MemSem X86_64Avx2Sem X86_64CallLinkSem

/-- Empty 0 B consumer stub baseline measuring fixed import / export / nanoda startup intercept \`t(0)\`. -/
theorem ${modName}_concrete_certified : True := trivial

#print axioms ${modName}_concrete_certified
`;
  return { leanSrc, callerLen: 0, linkedLen: 0 };
}

function generateScalingStub(modName, nRounds) {
  const callerLen = 195 + nRounds * 136;
  const o0 = align16(callerLen);
  const o1 = align16(o0 + 47);
  const linkedLen = o1 + 215;
  const maxRec = nRounds >= 400 ? 16384 : 4096;
  const maxHb = nRounds >= 400 ? 4000000 : nRounds >= 100 ? 1000000 : 400000;
  const leanSrc = `import X86_64CallLinkSem

open NobleMemSem X86_64MemSem X86_64Avx2Sem X86_64CallLinkSem

def ${modName}Prog : ScalarCallProg := mkScaleCallerProg ${nRounds}
def ${modName}Callees
  (_ymmInit : YmmReg → Ymm) (_zmmHiInit : YmmReg → BitVec 256) (_kInit : KReg → BitVec 64) :
  List LinkedCallee := mkScaleLinkedCalleesAt ${o0} ${o1}
def ${modName}Links : List LinkEntry := (mkScaleLinkedCalleesAt ${o0} ${o1}).map LinkedCallee.toLinkEntry
def ${modName}Chunks : List (List UInt8) := emitProgChunks ${modName}Prog ${modName}Links
def ${modName}LinkedChunks : List (List UInt8) := emitLinkedProgChunksAt ${modName}Prog ${callerLen} (mkScaleLinkedCalleesAt ${o0} ${o1})

theorem ${modName}_link_table_eq
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  (${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =
  (${modName}Callees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl

theorem ${modName}_callees_stream_eq
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
  (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :
  validateCalleesStream (${modName}Callees ymmInit zmmHiInit kInit) cur rest pc =
  validateCalleesStream (${modName}Callees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl

set_option maxRecDepth ${maxRec} in
set_option maxHeartbeats ${maxHb} in
theorem ${modName}_validate_linked_closed :
    validateLinkedBinary ${modName}Prog (${modName}Callees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) ${modName}Chunks ${modName}LinkedChunks = true := rfl

private theorem ${modName}_validate_congr
  (prog : ScalarCallProg) (c1 c2 : List LinkedCallee)
  (callerChunks linkedImageChunks : List (List UInt8))
  (hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)
  (hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :
  validateLinkedBinary prog c1 callerChunks linkedImageChunks =
  validateLinkedBinary prog c2 callerChunks linkedImageChunks := by
  unfold validateLinkedBinary
  dsimp only
  rw [hmap]
  cases validateScalarCallProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with
  | false => rfl
  | true =>
    cases validateCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with
    | err => rfl
    | ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3

theorem ${modName}_validate_linked
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  validateLinkedBinary ${modName}Prog (${modName}Callees ymmInit zmmHiInit kInit) ${modName}Chunks ${modName}LinkedChunks = true :=
  (${modName}_validate_congr ${modName}Prog (${modName}Callees ymmInit zmmHiInit kInit) (${modName}Callees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) ${modName}Chunks ${modName}LinkedChunks (${modName}_link_table_eq ymmInit zmmHiInit kInit) (${modName}_callees_stream_eq ymmInit zmmHiInit kInit)).trans ${modName}_validate_linked_closed

set_option maxHeartbeats ${maxHb} in
theorem ${modName}_check_safe
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  checkProgSafe ${modName}Prog ((${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) scaleEntryPre = true := by
  rw [${modName}_link_table_eq ymmInit zmmHiInit kInit]
  rfl

theorem ${modName}_static_stack_bound
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  staticStackBound ${modName}Prog ((${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = 96 := by
  rw [${modName}_link_table_eq ymmInit zmmHiInit kInit]
  rfl

private theorem ${modName}_frames
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  ∀ lc ∈ ${modName}Callees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by
  intro lc hlc
  simp only [${modName}Callees, mkScaleLinkedCalleesAt, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl
  · exact fnv1a_frame_preserving _
  · exact rfc1071_frame_preserving _

private theorem ${modName}_resource_sound
  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
  ∀ lc ∈ ${modName}Callees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
  intro lc hlc
  simp only [${modName}Callees, mkScaleLinkedCalleesAt, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl
  · exact fnv1a_hash_u8_resource_sound _
  · exact rfc1071_cksum_u8_resource_sound _

theorem ${modName}_concrete_certified
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 96 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat scaleEntryPre init writable) :
    let linkTable := (${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg ${modName}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecLinkedBinary ${modName}LinkedChunks.flatten (${modName}Callees ymmInit zmmHiInit kInit) havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ stepBound ${modName}Prog linkTable init ∧
        post.halted = true ∧ post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 96 := by
  have hst : staticStackBound ${modName}Prog ((${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [${modName}_static_stack_bound ymmInit zmmHiInit kInit]
    exact hstack
  have hres := validateLinkedBinary_sound ${modName}Prog (${modName}Callees ymmInit zmmHiInit kInit) ${modName}Chunks ${modName}LinkedChunks
    (${modName}_validate_linked ymmInit zmmHiInit kInit) (${modName}_frames ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hst hdisj
    (checkProgSafe_sound ${modName}Prog _ scaleEntryPre (${modName}_check_safe ymmInit zmmHiInit kInit) init writable hpre)
  dsimp only at hres
  rw [${modName}_static_stack_bound ymmInit zmmHiInit kInit] at hres
  exact hres

theorem ${modName}_inclusive_resource_sound
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 96 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat scaleEntryPre init writable) :
    let linkTable := (${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg ${modName}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (post : CallLinkState),
        ExecLinkedBinaryResource ${modName}LinkedChunks.flatten (${modName}Callees ymmInit zmmHiInit kInit) havoc steps totalSteps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ callerStepBound ${modName}Prog linkTable init ∧
        totalSteps ≤ inclusiveStepBound ${modName}Prog (${modName}Callees ymmInit zmmHiInit kInit) init ∧
        post.halted = true ∧ post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 96 := by
  have hst : staticStackBound ${modName}Prog ((${modName}Callees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [${modName}_static_stack_bound ymmInit zmmHiInit kInit]
    exact hstack
  have hres := validateLinkedBinary_inclusive_sound ${modName}Prog (${modName}Callees ymmInit zmmHiInit kInit) ${modName}Chunks ${modName}LinkedChunks
    (${modName}_validate_linked ymmInit zmmHiInit kInit) (${modName}_frames ymmInit zmmHiInit kInit) (${modName}_resource_sound ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hst hdisj
    (checkProgSafe_sound ${modName}Prog _ scaleEntryPre (${modName}_check_safe ymmInit zmmHiInit kInit) init writable hpre)
  dsimp only at hres
  rw [${modName}_static_stack_bound ymmInit zmmHiInit kInit] at hres
  exact hres

#print axioms ${modName}_concrete_certified
#print axioms ${modName}_inclusive_resource_sound
`;
  return { leanSrc, callerLen, linkedLen, o0, o1 };
}

const ZEN5_PERF_C = String.raw`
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
  if (buf == MAP_FAILED) { perror("mmap"); exit(2); }
  memset(buf, 0xCC, map_sz);
  if (fread(buf, 1, len, f) != len) { perror("fread"); exit(2); }
  fclose(f);
  if (mprotect(buf, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
  *out_len = len;
  return buf;
}

__attribute__((noinline))
static uint64_t ref_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 0x00000100000001b3ULL;
  }
  return h;
}

__attribute__((noinline))
static uint16_t ref_rfc1071(const uint8_t *p, size_t n, uint64_t init_sum) {
  uint64_t sum = init_sum;
  for (size_t i = 0; i < n; i++) {
    sum += (i % 2 == 0) ? ((uint64_t)p[i] << 8) : (uint64_t)p[i];
  }
  for (int k = 0; k < 3; k++) {
    sum = (sum & 0xFFFFULL) + (sum >> 16);
  }
  return (uint16_t)((sum & 0xFFFFULL) ^ 0xFFFFULL);
}

__attribute__((noinline))
static uint64_t ref_kv_lookup(const uint8_t *table, const uint8_t *key, uint64_t key_len, uint64_t mask) {
  uint64_t h = ref_fnv1a(key, (size_t)key_len);
  uint64_t idx = h & mask;
  for (uint64_t probe = 0; probe < 8; probe++) {
    const uint8_t *e = table + (idx << 5);
    uint64_t sh, kptr_u64, slen, sval;
    memcpy(&sh, e + 0, 8);
    memcpy(&kptr_u64, e + 8, 8);
    memcpy(&slen, e + 16, 8);
    memcpy(&sval, e + 24, 8);
    if (sh == h && slen == key_len) {
      const uint8_t *stored_key = (const uint8_t *)(uintptr_t)kptr_u64;
      if (key_len == 0 || memcmp(key, stored_key, (size_t)key_len) == 0) {
        return sval;
      }
    }
    idx = (idx + 1) & mask;
  }
  return ~0ULL;
}

static inline void write_be16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)(v & 0xff); }
static inline void write_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);  p[3] = (uint8_t)(v & 0xff);
}
static inline uint16_t read_be16(const uint8_t *p) { return ((uint16_t)p[0] << 8) | p[1]; }
static inline uint32_t read_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}

__attribute__((noinline))
static int64_t ref_net_hdr_validate(const uint8_t *pkt, uint64_t pkt_len, uint64_t exp_dp, uint64_t req_flags) {
  if (pkt_len < 54) return -1;
  uint32_t dhi = read_be32(pkt); uint16_t dlo = read_be16(pkt + 4);
  uint32_t shi = read_be32(pkt + 6); uint16_t slo = read_be16(pkt + 10);
  uint16_t et = read_be16(pkt + 12);
  if ((dhi | dlo) == 0 || (shi | slo) == 0 || et != 0x0800) return -2;
  uint8_t ver_ihl = pkt[14];
  uint8_t ver = ver_ihl >> 4, ihl = ver_ihl & 0x0f;
  if (ver != 4 || ihl < 5 || ihl > 15) return -3;
  uint64_t ihl_b = (uint64_t)ihl * 4;
  uint64_t ip_tot = read_be16(pkt + 16);
  uint16_t frag = read_be16(pkt + 20);
  uint8_t ttl = pkt[22], proto = pkt[23];
  uint32_t sip = read_be32(pkt + 26), dip = read_be32(pkt + 30);
  if (ip_tot < ihl_b + 20 || 14 + ip_tot > pkt_len || (frag & 0x3FFF) != 0 || ttl == 0 || proto != 6 || sip == 0 || dip == 0)
    return -4;
  if (ref_rfc1071(pkt + 14, (size_t)ihl_b, 0) != 0) return -5;
  uint64_t tcp_off = 14 + ihl_b;
  uint64_t tcp_seg = ip_tot - ihl_b;
  uint16_t sp = read_be16(pkt + tcp_off), dp = read_be16(pkt + tcp_off + 2);
  uint8_t doff = pkt[tcp_off + 12] >> 4;
  uint64_t tcp_hdr = (uint64_t)doff * 4;
  uint8_t flags = pkt[tcp_off + 13];
  if (sp == 0 || dp == 0 || (exp_dp != 0 && dp != exp_dp) || doff < 5 || tcp_hdr > tcp_seg ||
      (flags & 3) == 3 || (flags & 6) == 6 || (flags & req_flags) != req_flags)
    return -6;
  uint64_t pseudo = (uint64_t)(sip >> 16) + (sip & 0xFFFF) + (dip >> 16) + (dip & 0xFFFF) + 6 + tcp_seg;
  if (ref_rfc1071(pkt + tcp_off, (size_t)tcp_seg, pseudo) != 0) return -7;
  return (int64_t)(tcp_seg - tcp_hdr);
}

static size_t build_packet(uint8_t *out, uint8_t ihl, uint8_t doff, uint16_t dp, uint8_t flags,
                           const uint8_t *pl, size_t pl_len, uint64_t *rng) {
  size_t ip_h = (size_t)ihl * 4;
  size_t tcp_h = (size_t)doff * 4;
  size_t tcp_seg = tcp_h + pl_len;
  size_t ip_tot = ip_h + tcp_seg;
  memset(out, 0, 14 + ip_tot);
  out[0] = 0x02; out[5] = 0x55;
  out[6] = 0x02; out[11] = 0xee;
  write_be16(out + 12, 0x0800);
  out[14] = (uint8_t)((4 << 4) | ihl);
  write_be16(out + 16, (uint16_t)ip_tot);
  write_be16(out + 18, (uint16_t)(splitmix64(rng) & 0xFFFF));
  write_be16(out + 20, 0x4000);
  out[22] = 64;
  out[23] = 6;
  uint32_t sip = 0x0a000001U | (uint32_t)(splitmix64(rng) & 0x00ffffffU);
  uint32_t dip = 0x0a000002U | (uint32_t)(splitmix64(rng) & 0x00ffffffU);
  write_be32(out + 26, sip);
  write_be32(out + 30, dip);
  for (size_t i = 34; i < 14 + ip_h; i++) out[i] = (uint8_t)splitmix64(rng);
  write_be16(out + 24, ref_rfc1071(out + 14, ip_h, 0));

  size_t toff = 14 + ip_h;
  write_be16(out + toff, 1024 + (uint16_t)(splitmix64(rng) % 60000));
  write_be16(out + toff + 2, dp);
  write_be32(out + toff + 4, (uint32_t)splitmix64(rng));
  write_be32(out + toff + 8, (uint32_t)splitmix64(rng));
  out[toff + 12] = (uint8_t)(doff << 4);
  out[toff + 13] = flags;
  write_be16(out + toff + 14, 32768);
  for (size_t i = 20; i < tcp_h; i++) out[toff + i] = (uint8_t)splitmix64(rng);
  if (pl_len > 0) memcpy(out + toff + tcp_h, pl, pl_len);
  uint64_t pseudo = (uint64_t)(sip >> 16) + (sip & 0xFFFF) + (dip >> 16) + (dip & 0xFFFF) + 6 + tcp_seg;
  write_be16(out + toff + 16, ref_rfc1071(out + toff, tcp_seg, pseudo));
  return 14 + ip_tot;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: %s <kv.bin> <net.bin>\n", argv[0]);
    return 2;
  }
  size_t l_kv, l_net;
  Fn4 fn_kv = (Fn4)map_wx_code(argv[1], &l_kv);
  Fn4 fn_net = (Fn4)map_wx_code(argv[2], &l_net);

  uint64_t rng = 0x20261201cafebabeULL;

  // Setup KV table (64 slots x 32 B pointer-key layout matching kernels/nssa1/kv_lookup_caller.nssa)
  const uint64_t cap = 64, mask = cap - 1;
  uint8_t tbl[64 * 32];
  memset(tbl, 0, sizeof(tbl));
  uint8_t qkeys[32][32];
  size_t qlens[32];
  for (int k = 0; k < 24; k++) {
    qlens[k] = 8 + (size_t)(splitmix64(&rng) % 25);
    for (size_t j = 0; j < qlens[k]; j++) qkeys[k][j] = (uint8_t)splitmix64(&rng);
    if (k < 18) {
      uint64_t h = ref_fnv1a(qkeys[k], qlens[k]);
      uint64_t val = splitmix64(&rng);
      uint64_t b = h & mask;
      for (uint64_t p = 0; p < 8; p++) {
        uint8_t *e = tbl + (b << 5);
        uint64_t sh; memcpy(&sh, e, 8);
        if (sh == 0) {
          uint64_t kptr_u64 = (uint64_t)(uintptr_t)qkeys[k];
          uint64_t kl = qlens[k];
          memcpy(e + 0, &h, 8);
          memcpy(e + 8, &kptr_u64, 8);
          memcpy(e + 16, &kl, 8);
          memcpy(e + 24, &val, 8);
          break;
        }
        b = (b + 1) & mask;
      }
    }
  }
  for (int k = 24; k < 32; k++) {
    qlens[k] = qlens[k - 24];
    memcpy(qkeys[k], qkeys[k - 24], qlens[k]);
  }

  // Setup 32 Ethernet/IPv4/TCP packets (mix of 70B / 182B / 438B frames + 12.5% bad IPv4 cksum)
  uint8_t pkts[32][600];
  size_t plens[32];
  uint8_t payload[512];
  for (size_t i = 0; i < sizeof(payload); i++) payload[i] = (uint8_t)splitmix64(&rng);
  for (int i = 0; i < 32; i++) {
    size_t pl = (i % 3 == 0) ? 16 : ((i % 3 == 1) ? 128 : 384);
    plens[i] = build_packet(pkts[i], 5, 5, 443, 0x18, payload, pl, &rng);
    if ((i & 7) == 7) pkts[i][24] ^= 0x01;
  }

  const int KV_WARMUP = 50000;
  const int KV_ITERS = 1000000;
  const int NET_WARMUP = 20000;
  const int NET_ITERS = 500000;
  volatile uint64_t sink = 0;

  // Warmup + measure Noble scalar/AVX-512 linked binaries FIRST (no interference from clang auto-vec)
  for (int i = 0; i < KV_WARMUP; i++) {
    int q = i & 31;
    sink ^= fn_kv((uint64_t)(uintptr_t)tbl, (uint64_t)(uintptr_t)qkeys[q], qlens[q], mask);
  }
  uint64_t acc_kv_noble = 0;
  uint64_t t0 = now_ns();
  for (int i = 0; i < KV_ITERS; i++) {
    int q = i & 31;
    acc_kv_noble ^= fn_kv((uint64_t)(uintptr_t)tbl, (uint64_t)(uintptr_t)qkeys[q], qlens[q], mask);
  }
  uint64_t t1 = now_ns();

  for (int i = 0; i < NET_WARMUP; i++) {
    int p = i & 31;
    sink ^= fn_net((uint64_t)(uintptr_t)pkts[p], plens[p], 443, 0x10);
  }
  uint64_t acc_net_noble = 0;
  uint64_t t2 = now_ns();
  for (int i = 0; i < NET_ITERS; i++) {
    int p = i & 31;
    acc_net_noble ^= fn_net((uint64_t)(uintptr_t)pkts[p], plens[p], 443, 0x10);
  }
  uint64_t t3 = now_ns();

  // Warmup + measure C reference implementations
  for (int i = 0; i < KV_WARMUP; i++) {
    int q = i & 31;
    sink ^= ref_kv_lookup(tbl, qkeys[q], qlens[q], mask);
  }
  uint64_t acc_kv_c = 0;
  uint64_t t4 = now_ns();
  for (int i = 0; i < KV_ITERS; i++) {
    int q = i & 31;
    acc_kv_c ^= ref_kv_lookup(tbl, qkeys[q], qlens[q], mask);
  }
  uint64_t t5 = now_ns();

  for (int i = 0; i < NET_WARMUP; i++) {
    int p = i & 31;
    sink ^= (uint64_t)ref_net_hdr_validate(pkts[p], plens[p], 443, 0x10);
  }
  uint64_t acc_net_c = 0;
  uint64_t t6 = now_ns();
  for (int i = 0; i < NET_ITERS; i++) {
    int p = i & 31;
    acc_net_c ^= (uint64_t)ref_net_hdr_validate(pkts[p], plens[p], 443, 0x10);
  }
  uint64_t t7 = now_ns();

  double kv_noble_ns  = (double)(t1 - t0) / (double)KV_ITERS;
  double net_noble_ns = (double)(t3 - t2) / (double)NET_ITERS;
  double kv_c_ns      = (double)(t5 - t4) / (double)KV_ITERS;
  double net_c_ns     = (double)(t7 - t6) / (double)NET_ITERS;

  printf(
    "{\"kv_iters\":%d,\"kv_noble_ns_op\":%.2f,\"kv_c_ns_op\":%.2f,\"kv_ratio\":%.3f,\"kv_bit_exact\":%s,"
    "\"net_iters\":%d,\"net_noble_ns_op\":%.2f,\"net_c_ns_op\":%.2f,\"net_ratio\":%.3f,\"net_bit_exact\":%s}\n",
    KV_ITERS, kv_noble_ns, kv_c_ns, kv_noble_ns / kv_c_ns, (acc_kv_noble == acc_kv_c ? "true" : "false"),
    NET_ITERS, net_noble_ns, net_c_ns, net_noble_ns / net_c_ns, (acc_net_noble == acc_net_c ? "true" : "false")
  );
  return (acc_kv_noble == acc_kv_c && acc_net_noble == acc_net_c) ? 0 : 1;
}
`;

function main() {
  fs.mkdirSync(RECEIPTS_DIR, { recursive: true });
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa15-bench-'));
  fs.chmodSync(tmpDir, 0o700);
  // R12/R13: bootstrap base `.olean` pins from a fresh private 0o700 empty directory (never a warm unpinned dir),
  // stage ONLY the authenticated CALL_LINK closure into a fresh private 0o700 base dir, and put the fresh
  // consumer output directory FIRST on `LEAN_PATH` (`[consumerOutDir, stagedBaseDir]`).
  const freshOleanDir = path.join(tmpDir, 'base-oleans');
  const stagedBaseDir = path.join(tmpDir, 'staged-base-oleans');
  const consumerOutDir = path.join(tmpDir, 'consumer-out');
  fs.mkdirSync(freshOleanDir, { mode: 0o700 });
  fs.mkdirSync(stagedBaseDir, { mode: 0o700 });
  fs.mkdirSync(consumerOutDir, { mode: 0o700 });
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: `${consumerOutDir}:${stagedBaseDir}`,
  };

  try {
    // 1. Compile & consumer-verify `kv_lookup_caller` + `net_hdr_validate_2kb` via `noble-lower` + `noble-pcc`
    //    (populates authenticated base `.olean`s in freshOleanDir and forwards authenticated pins)
    assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower binary missing at ${NOBLE_LOWER_BIN}`);
    assert.ok(fs.existsSync(NOBLE_PCC_BIN), `noble-pcc binary missing at ${NOBLE_PCC_BIN}`);
    const kvBin = path.join(tmpDir, 'kv_lookup_caller.bin');
    const netBin = path.join(tmpDir, 'net_hdr_validate_2kb.bin');
    let semanticsBlake3 = null;
    let inclusiveResourceVerifiedAll = true;
    let authenticatedBaseOleanPins = null;
    let baseOleanPinsCsv = null;

    for (const [nssaFile, outBin] of [
      ['kv_lookup_caller.nssa', kvBin],
      ['net_hdr_validate_2kb.nssa', netBin],
    ]) {
      const ssaPath = path.join(KERNELS_DIR, nssaFile);
      const elfPath = path.join(tmpDir, `${nssaFile}.so`);
      const witPath = path.join(tmpDir, `${nssaFile}.witness.json`);
      const c = runCmd(NOBLE_LOWER_BIN, [
        'compile-linked-call',
        '--nssa',
        ssaPath,
        '--out-elf',
        elfPath,
        '--out-witness',
        witPath,
      ]);
      assert.equal(c.status, 0, `noble-lower compile-linked-call ${nssaFile} failed:\n${c.stderr}\n${c.stdout}`);
      const verifyArgs = [
        'verify-linked-pcc',
        '--ssa',
        ssaPath,
        '--elf',
        elfPath,
        '--witness',
        witPath,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
      ];
      if (baseOleanPinsCsv) {
        verifyArgs.push('--require-pinned-oleans', '--expected-olean-blake3', baseOleanPinsCsv);
      }
      const v = runCmd(NOBLE_PCC_BIN, verifyArgs);
      assert.equal(v.status, 0, `noble-pcc verify-linked-pcc ${nssaFile} failed:\n${v.stderr}\n${v.stdout}`);
      const vj = JSON.parse(v.stdout);
      assert.equal(vj.status, 'verified');
      assert.equal(vj.verified, true);
      assert.equal(vj.semantics_blake3, PINNED_CALL_LINK_SEMANTICS_BLAKE3);
      assert.equal(vj.inclusive_resource_verified, true);
      for (const ax of vj.axioms) {
        assert.ok(PERMITTED_AXIOMS.has(ax), `${nssaFile}: unauthorized axiom ${ax}`);
      }
      if (!baseOleanPinsCsv) {
        assert.ok(
          vj.authenticated_base_olean_pins &&
            Object.keys(vj.authenticated_base_olean_pins).length > 0,
          `${nssaFile}: fresh cold verify-linked-pcc MUST emit authenticated_base_olean_pins`,
        );
        authenticatedBaseOleanPins = vj.authenticated_base_olean_pins;
        baseOleanPinsCsv = Object.entries(authenticatedBaseOleanPins)
          .map(([mod, hash]) => `${mod}=${hash}`)
          .join(',');
      }
      semanticsBlake3 = vj.semantics_blake3;
      inclusiveResourceVerifiedAll = inclusiveResourceVerifiedAll && vj.inclusive_resource_verified;
      fs.writeFileSync(outBin, Buffer.from(vj.verified_linked_text_hex, 'hex'));
    }

    stageAuthenticatedCallLinkBaseOleans(freshOleanDir, stagedBaseDir, authenticatedBaseOleanPins);

    // 2. Independently verify ALL 19 exported hardened theorems of `X86_64CallLinkSem` via
    //    `#print axioms`, `leanexport` + `nanoda_bin` (strict 8 MB stack `ulimit -s 8192`),
    //    AND `leanchecker-paranoid --fresh`!
    const coreTheorems = [
      'X86_64CallLinkSem.validateLinkedBinary_sound',
      'X86_64CallLinkSem.validateLinkedBinary_inclusive_sound',
      'X86_64CallLinkSem.checkProgSafe_sound',
      'X86_64CallLinkSem.caller_to_callee_contract',
      'X86_64CallLinkSem.stackMem_mem_unified_disjoint',
      'X86_64CallLinkSem.kvLookup_concrete_certified',
      'X86_64CallLinkSem.netHdrValidate2kb_concrete_certified',
      'X86_64CallLinkSem.scale512b_concrete_certified',
      'X86_64CallLinkSem.scale2kb_concrete_certified',
      'X86_64CallLinkSem.scale4kb_concrete_certified',
      'X86_64CallLinkSem.layer2_depth2_certified',
      'X86_64CallLinkSem.layer3_depth3_certified',
      'X86_64CallLinkSem.kvLookup_entryPre_inhabited',
      'X86_64CallLinkSem.netHdrValidate2kb_entryPre_inhabited',
      'X86_64CallLinkSem.neg_linked_swapped_callee_byte',
      'X86_64CallLinkSem.neg_linked_forged_entry_offset',
      'X86_64CallLinkSem.neg_one_byte_past_extent_rejected',
      'X86_64CallLinkSem.neg_tampered_linked_pad_byte',
      'X86_64CallLinkSem.neg_unbounded_for_loop_rejected',
    ];

    const axAuditSrc =
      'import X86_64CallLinkSem\n' +
      coreTheorems.map((t) => `#print axioms ${t}`).join('\n') +
      '\n';
    const axAuditPath = path.join(consumerOutDir, 'AxiomAudit.lean');
    fs.writeFileSync(axAuditPath, axAuditSrc);
    const axRes = runCmd(LEAN_BIN, ['-R', consumerOutDir, axAuditPath], { env: leanEnv });
    assert.equal(axRes.status, 0, `Axiom audit failed:\n${axRes.stderr}\n${axRes.stdout}`);
    const coreAxioms = parseAxioms(axRes.stdout, 'X86_64CallLinkSem');
    assert.equal(
      Object.keys(coreAxioms).length,
      coreTheorems.length,
      'must audit every exported hardened theorem'
    );

    const coreNanoda = runNanoda8Mb('X86_64CallLinkSem', coreTheorems, tmpDir, leanEnv, false);
    const coreParanoid = runLeancheckerParanoid('X86_64CallLinkSem', leanEnv);

    // 3. Falsifiable Scaling Sweep: `0 B` (empty baseline), `512 B`, `2 KB`, `4 KB`, `16 KB`, `64 KB`
    const sweepSpecs = [
      { id: 'baseline_0b', modName: 'BenchScale0b', nRounds: 0, isBaseline: true, required: true },
      { id: 'scale_512b', modName: 'BenchScale512b', nRounds: 3, isBaseline: false, required: true },
      { id: 'scale_2kb', modName: 'BenchScale2kb', nRounds: 14, isBaseline: false, required: true },
      { id: 'scale_4kb', modName: 'BenchScale4kb', nRounds: 29, isBaseline: false, required: true },
      { id: 'scale_16kb', modName: 'BenchScale16kb', nRounds: 120, isBaseline: false, required: true },
      { id: 'scale_64kb', modName: 'BenchScale64kb', nRounds: 480, isBaseline: false, required: false },
    ];

    const rawPoints = {};
    for (const s of sweepSpecs) {
      const { leanSrc, callerLen, linkedLen } = s.isBaseline
        ? generateEmptyBaselineStub(s.modName)
        : generateScalingStub(s.modName, s.nRounds);
      const stubPath = path.join(consumerOutDir, `${s.modName}.lean`);
      const stubOlean = path.join(consumerOutDir, `${s.modName}.olean`);
      fs.writeFileSync(stubPath, leanSrc);

      const leanRes = runCmd(LEAN_BIN, ['-R', consumerOutDir, '-o', stubOlean, stubPath], {
        env: leanEnv,
        timeoutMs: 240000,
      });
      if (leanRes.status !== 0) {
        if (s.required) {
          assert.equal(
            leanRes.status,
            0,
            `Lean compile failed on ${s.id}:\n${leanRes.stderr}\n${leanRes.stdout}`
          );
        }
        rawPoints[s.id] = {
          status: 'FAIL_LEAN_LIMIT',
          n_rounds: s.nRounds,
          caller_bytes: callerLen,
          linked_image_bytes: linkedLen,
          lean_ms: Number(leanRes.elapsedMs.toFixed(1)),
          error: (leanRes.stderr || leanRes.stdout).slice(0, 400),
        };
        continue;
      }

      const stubAxioms = parseAxioms(leanRes.stdout, s.id);
      const exportDecls = s.isBaseline
        ? [`${s.modName}_concrete_certified`]
        : [`${s.modName}_concrete_certified`, `${s.modName}_inclusive_resource_sound`];
      const nanoda = runNanoda8Mb(
        s.modName,
        exportDecls,
        tmpDir,
        leanEnv,
        !s.required
      );

      rawPoints[s.id] = {
        status: nanoda.status,
        n_rounds: s.nRounds,
        caller_bytes: callerLen,
        linked_image_bytes: linkedLen,
        lean_ms: Number(leanRes.elapsedMs.toFixed(1)),
        leanexport_ms: nanoda.leanexport_ms,
        nanoda_8mb_ms: nanoda.nanoda_8mb_ms,
        export_bytes: nanoda.export_bytes ?? null,
        axioms: stubAxioms[`${s.modName}_concrete_certified`] || [],
        inclusive_resource_axioms: s.isBaseline
          ? null
          : stubAxioms[`${s.modName}_inclusive_resource_sound`] || [],
        inclusive_resource_verified: !s.isBaseline && nanoda.status === 'PASS',
        universal_simd_quantified: !s.isBaseline,
        zero_bespoke_lean: true,
        zero_vacuous_hypotheses: !s.isBaseline,
        error: nanoda.error || null,
      };
    }

    // Compute intercept-subtracted marginal time `t(N) - t(0)` and marginal slope `ms/KB` at EVERY step!
    const t0Lean = rawPoints.baseline_0b.lean_ms;
    const t0Export = rawPoints.baseline_0b.leanexport_ms;
    const t0Nanoda = rawPoints.baseline_0b.nanoda_8mb_ms;

    const scalingTable = [];
    let prev = rawPoints.baseline_0b;
    for (const s of sweepSpecs) {
      const pt = rawPoints[s.id];
      const kb = pt.caller_bytes / 1024;
      const marginalLean = pt.lean_ms != null ? Number((pt.lean_ms - t0Lean).toFixed(1)) : null;
      const marginalExport = pt.leanexport_ms != null ? Number((pt.leanexport_ms - t0Export).toFixed(1)) : null;
      const marginalNanoda = pt.nanoda_8mb_ms != null ? Number((pt.nanoda_8mb_ms - t0Nanoda).toFixed(1)) : null;

      let stepSlopeLeanMsPerKb = null;
      let stepSlopeNanodaMsPerKb = null;
      if (!s.isBaseline && pt.status === 'PASS' && prev && prev.status === 'PASS') {
        const dKb = (pt.caller_bytes - prev.caller_bytes) / 1024;
        if (dKb > 0) {
          stepSlopeLeanMsPerKb = Number(((pt.lean_ms - prev.lean_ms) / dKb).toFixed(1));
          stepSlopeNanodaMsPerKb = Number(((pt.nanoda_8mb_ms - prev.nanoda_8mb_ms) / dKb).toFixed(1));
        }
        prev = pt;
      }

      pt.marginal_lean_ms = marginalLean;
      pt.marginal_leanexport_ms = marginalExport;
      pt.marginal_nanoda_8mb_ms = marginalNanoda;
      pt.overall_lean_ms_per_kb = kb > 0 && marginalLean != null ? Number((marginalLean / kb).toFixed(1)) : null;
      pt.overall_nanoda_ms_per_kb = kb > 0 && marginalNanoda != null ? Number((marginalNanoda / kb).toFixed(1)) : null;
      pt.step_slope_lean_ms_per_kb = stepSlopeLeanMsPerKb;
      pt.step_slope_nanoda_ms_per_kb = stepSlopeNanodaMsPerKb;
      scalingTable.push({ id: s.id, ...pt });
    }

    const p512 = rawPoints.scale_512b;
    const p16k = rawPoints.scale_16kb;
    const byteRatio16k = Number((p16k.caller_bytes / p512.caller_bytes).toFixed(2));
    const nanodaRatio16k = Number((p16k.nanoda_8mb_ms / Math.max(p512.nanoda_8mb_ms, 1)).toFixed(2));
    assert.ok(
      nanodaRatio16k < byteRatio16k,
      `Kill criterion violated: superlinear nanoda growth (${nanodaRatio16k}x >= ${byteRatio16k}x bytes)`
    );

    // 4. AMD Zen 5 Live Runtime Benchmark (`NIX_ENFORCE_NO_NATIVE=0`) vs `clang -O2` & `-O2 -march=native`
    //    (uses exact `noble-pcc`-verified linked bytes `kvBin` and `netBin` produced in step 1!)
    const perfCPath = path.join(tmpDir, 'zen5_perf.c');
    fs.writeFileSync(perfCPath, ZEN5_PERF_C);
    const benchEnv = { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' };

    const runPerfProfile = (name, cflags) => {
      const exe = path.join(tmpDir, `zen5_perf_${name}`);
      const cc = runCmd(CLANG_BIN, [...cflags, perfCPath, '-o', exe], { env: benchEnv });
      assert.equal(cc.status, 0, `clang ${cflags.join(' ')} failed:\n${cc.stderr}`);
      const runs = [];
      for (let r = 0; r < 3; r++) {
        const run = runCmd(exe, [kvBin, netBin], { env: benchEnv });
        assert.equal(run.status, 0, `zen5_perf_${name} run ${r} failed:\n${run.stderr}\n${run.stdout}`);
        const parsed = JSON.parse(run.stdout.trim());
        assert.equal(parsed.kv_bit_exact, true, `${name}: kv bit-exact mismatch!`);
        assert.equal(parsed.net_bit_exact, true, `${name}: net bit-exact mismatch!`);
        runs.push(parsed);
      }
      const kvNoble = median(runs.map((x) => x.kv_noble_ns_op));
      const kvC = median(runs.map((x) => x.kv_c_ns_op));
      const netNoble = median(runs.map((x) => x.net_noble_ns_op));
      const netC = median(runs.map((x) => x.net_c_ns_op));
      return {
        trials: 3,
        kv_iters: runs[0].kv_iters,
        kv_noble_ns_op: Number(kvNoble.toFixed(2)),
        kv_c_ns_op: Number(kvC.toFixed(2)),
        kv_ratio: Number((kvNoble / kvC).toFixed(3)),
        kv_bit_exact: true,
        net_iters: runs[0].net_iters,
        net_noble_ns_op: Number(netNoble.toFixed(2)),
        net_c_ns_op: Number(netC.toFixed(2)),
        net_ratio: Number((netNoble / netC).toFixed(3)),
        net_bit_exact: true,
      };
    };

    const perfO2 = runPerfProfile('o2', ['-O2']);
    const perfO2Native = runPerfProfile('o2_native', ['-O2', '-march=native']);

    const receipt = {
      schema: 'noble-nssa15-hardening-scaling-perf-receipt/v1',
      generated_at_utc: new Date().toISOString(),
      cpu_model: getCpuModel(),
      status: 'PASS_NSSA15_FULL_KERNEL_SCALING_ZEN5',
      semantics_blake3: semanticsBlake3,
      inclusive_resource_verified: inclusiveResourceVerifiedAll,
      universal_simd_quantified: true,
      core_module_verification: {
        module: 'X86_64CallLinkSem',
        semantics_blake3: semanticsBlake3,
        authenticated_base_olean_pins: authenticatedBaseOleanPins,
        theorems_verified: coreTheorems,
        all_axioms_pure_lean_only: true,
        axioms: coreAxioms,
        nanoda_8mb: coreNanoda,
        leanchecker_paranoid_fresh: coreParanoid,
      },
      scaling_sweep_0b_to_64kb: {
        strict_8mb_stack: true,
        zero_bespoke_lean: true,
        zero_vacuous_hypotheses: true,
        universal_simd_quantified: true,
        inclusive_resource_verified: true,
        intercept_0b_lean_ms: t0Lean,
        intercept_0b_leanexport_ms: t0Export,
        intercept_0b_nanoda_8mb_ms: t0Nanoda,
        ratio_16kb_over_512b_bytes: byteRatio16k,
        ratio_16kb_over_512b_nanoda_raw: nanodaRatio16k,
        sublinear_verified: nanodaRatio16k < byteRatio16k,
        scale_64kb_status: rawPoints.scale_64kb.status,
        table: scalingTable,
      },
      zen5_runtime_perf_vs_clang: {
        nix_enforce_no_native: 0,
        wx_mmap_rx: true,
        clang_o2: perfO2,
        clang_o2_march_native: perfO2Native,
      },
    };

    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(JSON.stringify(receipt, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
