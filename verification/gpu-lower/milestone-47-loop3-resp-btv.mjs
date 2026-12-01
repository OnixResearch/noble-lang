#!/usr/bin/env bun
/**
 * GPU-HW-47B: First Live Loop-3-Lite Verified Self-Optimization Ratchet on Noble's Real RESP Wire Lexer
 *
 * End-to-End 4-Stage Fail-Closed Promotion Pipeline + 10-Attack Hostile Memory/Frame Red-Team Suite:
 *   1. Real baseline Noble memory+loop RESP kernels (`resp_classify_tally_step`, `resp_sigil_scan`,
 *      `lex_resp_wire_digest`), compiled via LLVM 21 `opt -passes=default<O3>` + `llc -O2` +
 *      `clang -shared -nostdlib -Wl,--no-undefined -Wl,-Bsymbolic`.
 *   2. Live Frontier Proposer (`underclass/gpt-6.2-astra` via `omp -p --no-session --no-tools --no-lsp --thinking=low`)
 *      proposing faster semantically-equivalent Noble SSA rewrites (with up to 3 CEGIS repair rounds).
 *   3. Multi-Stage Fail-Closed Promotion Gate:
 *      - Stage 1 (Tier B — Bounded IR): Alive2 v21.0 equivalence check (`ref.o3.ll` vs `cand.o3.ll`).
 *      - Stage 2 (Tier A — Machine Bytes + Frame Condition): `prove-mem-btv` + zero-trust `verify-mem-pcc`
 *        in pinned Lean 4.35.0 (`0 sorryAx`, `NOBLE_PCC_AUDIT_OK:`, full System V ABI + poison flags +
 *        caller-memory frame condition), followed by ZERO-`dlopen` strict W^X `mmap` execution of
 *        `verified_text_bytes_hex` on real RESP wire buffers asserting 100% bit-exact output AND
 *        100% untouched guard bytes outside the writable frame!
 *      - Stage 3 (Pinned-Hardware Wall-Clock Ratchet): 21 alternating AB/BA paired trials on a real
 *        1 MB (1,048,576-byte) RESP wire buffer via strict W^X `mmap` execution, computing median,
 *        paired difference, speedup, and Student-t 95% CI (plus secondary `llvm-mca` telemetry).
 *      - Stage 4 (BLAKE3 Merkle Refinement Store Promotion): Register proved winners (`#H_fast ⊑ #H_ref`,
 *        stamped Tier A) via `register-refinement` + verify via `resolve-pinned` + reverse-direction control!
 *   4. Hostile Memory/Frame/Loader Red-Team Suite (10 attacks, 100% REJECTED fail-closed):
 *      OOB byte read, caller-memory write violating frame condition, off-by-one loop bound mutation,
 *      wrong RESP byte tag (`'+'` vs `'-'`), callee-saved RBX clobber, smuggled v2 tactic note,
 *      `DT_NEEDED`, `.init_array`, `W+X` `PT_LOAD`, and missing `--expected-ssa`.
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
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw47';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_ROOT, 'release', 'noble-gpu-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const MCA_BIN = path.join(LLVM21_BIN, 'llvm-mca');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const OMP_BIN = process.env.NOBLE_OMP_BIN || 'omp';
const FRONTIER_MODEL = 'underclass/gpt-6.2-astra';

const EXPECTED_ASSURANCE_TIER =
  'Tier A (memory+bounded-loop, System V ABI + poison flags + caller-memory frame condition, translation revalidation via Lean 4.35 ofReduceBool)';

const BENCH_TRIALS = 21;
const BENCH_REPS_PER_TRIAL = 8;
const ONE_MB = 1_048_576;
const CEGIS_MAX_ROUNDS = 3;
const MASK64 = (1n << 64n) - 1n;

function hasMemProofs(dir) {
  const ssa = path.join(dir, 'NobleMemSem.lean');
  const x86 = path.join(dir, 'X86_64MemSem.lean');
  return fs.existsSync(ssa) && fs.existsSync(x86);
}

function resolveProofDir() {
  if (process.env.NOBLE_PROOF_DIR) return path.resolve(process.env.NOBLE_PROOF_DIR);
  const idx = process.argv.indexOf('--proof-dir');
  if (idx >= 0 && process.argv[idx + 1]) return path.resolve(process.argv[idx + 1]);
  const localProofs = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
  if (hasMemProofs(localProofs)) return localProofs;
  const coordProofs = '/home/brittonr/git/noble/verification/gpu-lower/proofs';
  if (hasMemProofs(coordProofs)) return coordProofs;
  return localProofs;
}

const PROOF_DIR = resolveProofDir();
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw47-loop3-resp-btv-receipt.json'
);

// ============================================================================
// Baseline Real Noble RESP Wire Memory+Loop Kernels & JS Oracles
// ============================================================================

const BASELINE_KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    mode: 'loop',
    unroll: 4,
    bounded_lengths: [0, 1, 2, 4],
    max_unroll: 4,
    fuel: 512,
    writable_words: 1,
    description:
      'RESP wire structural byte classifier covering all 7 RESP frame bytes (`$`=36, `+`=43, `:`=58, `-`=45, `*`=42, CR=13, LF=10), storing total structural count to `out_stats[0]`',
    baseline_ssa: `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 43
    %c2 = i64.eq %b, 58
    %c3 = i64.eq %b, 45
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 13
    %c6 = i64.eq %b, 10
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let cnt = 0n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        if (b === 36 || b === 43 || b === 58 || b === 45 || b === 42 || b === 13 || b === 10) {
          cnt += 1n;
        }
      }
      stats[0] = BigInt.asIntN(64, cnt);
      return { ret: BigInt.asIntN(64, cnt), stats };
    },
  },
  {
    id: 'K2_resp_sigil_scan',
    fn_name: 'resp_sigil_scan',
    mode: 'loop',
    unroll: 4,
    bounded_lengths: [0, 1, 2, 4],
    max_unroll: 4,
    fuel: 512,
    writable_words: 1,
    description:
      'Bounded-loop RESP wire byte-buffer sigil scanner (`$`, `+`, `:`, `-`) storing total sigil count to `out_stats[0]`',
    baseline_ssa: `fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %is_sigil = i64.or %w1, %w2
    %next = i64.add %acc, %is_sigil
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let sum = 0n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        if (b === 36 || b === 43 || b === 58 || b === 45) sum += 1n;
      }
      stats[0] = BigInt.asIntN(64, sum);
      return { ret: BigInt.asIntN(64, sum), stats };
    },
  },
  {
    id: 'K3_lex_resp_wire_digest',
    fn_name: 'lex_resp_wire_digest',
    mode: 'loop',
    unroll: 4,
    bounded_lengths: [0, 1, 2, 4],
    max_unroll: 4,
    fuel: 256,
    writable_words: 2,
    description:
      'Single-pass bounded-loop RESP wire lexer + multi-field `out_stats[0..1]` (wire digest + byte count) classifying RESP sigils & CRLF (`$`, `+`, `:`, `-`, CR, LF) and mixing XOR-add wire checksum',
    baseline_ssa: `fn lex_resp_wire_digest(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %chk = iterate %n (%i, %h = 1469598103934665603) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %is_cr = i64.eq %b, 13
    %is_lf = i64.eq %b, 10
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %w3 = i64.or %is_cr, %is_lf
    %w4 = i64.or %w1, %w2
    %is_tok = i64.or %w4, %w3
    %hx = i64.xor %h, %b
    %hn = i64.add %hx, %is_tok
    yield %hn
  }
  buf.store %out_stats, 0, %chk
  buf.store %out_stats, 1, %n
  ret %chk
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let h = 1469598103934665603n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        const isTok = b === 36 || b === 43 || b === 58 || b === 45 || b === 13 || b === 10 ? 1n : 0n;
        h = ((h ^ BigInt(b)) + isTok) & MASK64;
      }
      const res = BigInt.asIntN(64, h);
      stats[0] = res;
      stats[1] = BigInt(n);
      return { ret: res, stats };
    },
  },
];

// ============================================================================
// Subprocess, Statistics & RESP Wire Buffer Utilities
// ============================================================================

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function generateRespWireBuffer(len) {
  const buf = Buffer.alloc(len);
  const pats = [
    Buffer.from('$5\r\nhello\r\n'),
    Buffer.from('+OK\r\n'),
    Buffer.from(':42\r\n'),
    Buffer.from('-ERR bad\r\n'),
    Buffer.from('$11\r\nworld_value\r\n'),
    Buffer.from('*3\r\n$3\r\nSET\r\n$3\r\nkey\r\n$5\r\nvalue\r\n'),
  ];
  let pos = 0;
  let rng = 0x12345678 >>> 0;
  while (pos < len) {
    rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
    const p = pats[(rng >>> 24) % pats.length];
    const take = Math.min(p.length, len - pos);
    p.copy(buf, pos, 0, take);
    pos += take;
  }
  return buf;
}

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : 0.5 * (s[mid - 1] + s[mid]);
}

function studentT95Crit(df) {
  // Exact two-sided t_{0.975, df} table for small-to-moderate df
  const table = {
    1: 12.706, 2: 4.303, 3: 3.182, 4: 2.776, 5: 2.571,
    6: 2.447, 7: 2.365, 8: 2.306, 9: 2.262, 10: 2.228,
    11: 2.201, 12: 2.179, 13: 2.160, 14: 2.145, 15: 2.131,
    16: 2.120, 17: 2.110, 18: 2.101, 19: 2.093, 20: 2.086,
    21: 2.080, 22: 2.074, 23: 2.069, 24: 2.064, 25: 2.060,
    30: 2.042,
  };
  return table[df] ?? 1.96;
}

function summarizePairedBench(trials) {
  const baseMs = trials.map((t) => t.base_ms);
  const candMs = trials.map((t) => t.cand_ms);
  const diffs = trials.map((t) => t.base_ms - t.cand_ms); // >0 means candidate faster
  const n = diffs.length;
  const meanDiff = diffs.reduce((a, b) => a + b, 0) / n;
  const variance =
    n > 1 ? diffs.reduce((a, d) => a + (d - meanDiff) * (d - meanDiff), 0) / (n - 1) : 0;
  const sd = Math.sqrt(variance);
  const se = sd / Math.sqrt(n);
  const tCrit = studentT95Crit(n - 1);
  const ci95Low = meanDiff - tCrit * se;
  const ci95High = meanDiff + tCrit * se;
  const medBase = median(baseMs);
  const medCand = median(candMs);
  const medDiff = median(diffs);
  const wins = diffs.filter((d) => d > 0).length;
  const medSpeedup = medCand > 0 ? medBase / medCand : 0;
  const baseThroughputMbS = medBase > 0 ? (ONE_MB / (1024 * 1024)) / (medBase / 1000) : 0;
  const candThroughputMbS = medCand > 0 ? (ONE_MB / (1024 * 1024)) / (medCand / 1000) : 0;
  return {
    trials: n,
    alternating_ab_ba: true,
    buffer_bytes: ONE_MB,
    reps_per_trial: BENCH_REPS_PER_TRIAL,
    baseline_median_ms: Number(medBase.toFixed(4)),
    candidate_median_ms: Number(medCand.toFixed(4)),
    paired_diff_mean_ms: Number(meanDiff.toFixed(4)),
    paired_diff_median_ms: Number(medDiff.toFixed(4)),
    paired_diff_ci95_ms: [Number(ci95Low.toFixed(4)), Number(ci95High.toFixed(4))],
    median_speedup: Number(medSpeedup.toFixed(4)),
    baseline_mb_per_s: Number(baseThroughputMbS.toFixed(1)),
    candidate_mb_per_s: Number(candThroughputMbS.toFixed(1)),
    candidate_wins: wins,
    statistically_faster: ci95Low > 0 && medSpeedup > 1.0,
    raw_trials: trials,
  };
}

// ============================================================================
// Compilation, Alive2, llvm-mca & Pure-JS ELF64 Hostile Mutators
// ============================================================================

const alignUp = (n, a) => (n + a - 1) & ~(a - 1);

function compileMemSsaToElf(ssaSource, fnName, workDir, tag) {
  const ssaPath = path.join(workDir, `${tag}.nssa`);
  const llPath = path.join(workDir, `${tag}.ll`);
  const optLlPath = path.join(workDir, `${tag}.o3.ll`);
  const aliveLlPath = path.join(workDir, `${tag}.alive.ll`);
  const asmPath = path.join(workDir, `${tag}.s`);
  const objPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);

  fs.writeFileSync(ssaPath, ssaSource, 'utf8');

  const lowerRes = runCmd(GPU_LOWER_BIN, [], {
    input: JSON.stringify({
      mode: 'lower-nssa-module',
      entry_name: fnName,
      nssa_source: ssaSource,
    }),
  });
  if (lowerRes.status !== 0) {
    return { ok: false, error: `lower-nssa-module failed: ${lowerRes.stdout} ${lowerRes.stderr}` };
  }
  const lowerJson = parseJsonOrThrow(lowerRes.stdout, `lower-nssa-module(${tag})`);
  fs.writeFileSync(llPath, lowerJson.llvm_x86_64_ir, 'utf8');

  // Scalar GPR target (`-mattr=-sse,-sse2,-avx`) guarantees zero `.rodata` RIP-relative relocations
  // and pure GPR x86_64 machine bytes suitable for direct zero-`dlopen` W^X `mmap` + Tier-A Lean BTV.
  const optRes = runCmd(OPT_BIN, [
    '-passes=default<O3>',
    '-mattr=-sse,-sse2,-avx',
    '-S',
    llPath,
    '-o',
    optLlPath,
  ]);
  if (optRes.status !== 0) {
    return { ok: false, error: `opt -O3 failed: ${optRes.stderr}` };
  }

  const o3Ir = fs.readFileSync(optLlPath, 'utf8');
  fs.writeFileSync(aliveLlPath, o3Ir.replace(/ noalias /g, ' '), 'utf8');

  const llcObjRes = runCmd(LLC_BIN, [
    '-O2',
    '-mattr=-sse,-sse2,-avx',
    '--min-jump-table-entries=1000',
    '-relocation-model=pic',
    '-filetype=obj',
    optLlPath,
    '-o',
    objPath,
  ]);
  if (llcObjRes.status !== 0) {
    return { ok: false, error: `llc -O2 obj failed: ${llcObjRes.stderr}` };
  }

  const llcAsmRes = runCmd(LLC_BIN, [
    '-O2',
    '-mattr=-sse,-sse2,-avx',
    '--min-jump-table-entries=1000',
    '-relocation-model=pic',
    '-filetype=asm',
    optLlPath,
    '-o',
    asmPath,
  ]);
  let mcaRThroughput = null;
  let mcaIpc = null;
  if (llcAsmRes.status === 0) {
    const mcaRes = runCmd(MCA_BIN, [asmPath]);
    if (mcaRes.status === 0) {
      const mIpc = mcaRes.stdout.match(/IPC:\s+([0-9.]+)/);
      const mRt = mcaRes.stdout.match(/Block RThroughput:\s+([0-9.]+)/);
      if (mIpc) mcaIpc = Number(mIpc[1]);
      if (mRt) mcaRThroughput = Number(mRt[1]);
    }
  }

  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    objPath,
  ]);
  if (linkRes.status !== 0) {
    return { ok: false, error: `clang -shared -nostdlib failed: ${linkRes.stderr}` };
  }

  const dumpRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
  return {
    ok: true,
    ssaPath,
    llPath,
    optLlPath,
    aliveLlPath,
    objPath,
    soPath,
    disasm: dumpRes.stdout,
    mca: { ipc: mcaIpc, block_rthroughput: mcaRThroughput },
  };
}

function runAlive2Check(refAliveLl, candAliveLl, fnName, unroll) {
  const args = ['--disable-poison-input', '--disable-undef-input'];
  if (unroll > 0) {
    args.push(`--src-unroll=${unroll}`, `--tgt-unroll=${unroll}`);
  }
  args.push(`--func=${fnName}`, refAliveLl, candAliveLl);
  const t0 = Date.now();
  const res = runCmd(ALIVE2_BIN, args);
  const ms = Date.now() - t0;
  const sound =
    res.status === 0 &&
    res.stdout.includes('Transformation seems to be correct!') &&
    res.stdout.includes('0 incorrect transformations') &&
    res.stdout.includes('0 failed-to-prove transformations') &&
    res.stdout.includes('0 Alive2 errors');
  return {
    sound,
    status: res.status,
    ms,
    stdout: res.stdout,
    stderr: res.stderr,
    summary: res.stdout
      .split('\n')
      .filter(
        (l) =>
          l.includes('Transformation') ||
          l.includes('correct transformations') ||
          l.includes('incorrect transformations') ||
          l.includes('ERROR:')
      )
      .join(' | '),
  };
}

// ============================================================================
// Zero-`dlopen` Strict W^X `mmap` C Execution & Guard-Byte Benchmark Harness
// ============================================================================

function buildWxMemRunner(workDir) {
  const cPath = path.join(workDir, 'wx_mem_runner.c');
  const binPath = path.join(workDir, 'wx_mem_runner');
  const cSrc = `
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*mem_fn_t)(const uint8_t *, int64_t *, int64_t);

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static void *map_wx_code(const char *hex, size_t *out_alloc_sz) {
  size_t hex_len = strlen(hex);
  if (hex_len == 0 || (hex_len & 1u) != 0 || hex_len > 8192) {
    fprintf(stderr, "invalid verified_text_bytes_hex len=%zu\\n", hex_len);
    return NULL;
  }
  size_t code_len = hex_len / 2;
  uint8_t code_buf[4096];
  for (size_t i = 0; i < code_len; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return NULL;
    code_buf[i] = (uint8_t)((hi << 4) | lo);
  }
  long page_sz_raw = sysconf(_SC_PAGESIZE);
  if (page_sz_raw <= 0) return NULL;
  size_t page_sz = (size_t)page_sz_raw;
  size_t alloc_sz = ((code_len + page_sz - 1) / page_sz) * page_sz;

  // Strict W^X: RW -> INT3 fill -> memcpy verified bytes -> mprotect RX (ZERO dlopen, ZERO W+X)
  void *page = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) return NULL;
  memset(page, 0xcc, alloc_sz);
  memcpy(page, code_buf, code_len);
  if (mprotect(page, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
    munmap(page, alloc_sz);
    return NULL;
  }
  *out_alloc_sz = alloc_sz;
  return page;
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static uint8_t *make_resp_buf(size_t n) {
  uint8_t *buf = (uint8_t *)malloc(n + 128);
  memset(buf, 0xA5, 64);
  memset(buf + 64 + n, 0xA5, 64);
  const char *pats[6] = {
    "$5\\r\\nhello\\r\\n",
    "+OK\\r\\n",
    ":42\\r\\n",
    "-ERR bad\\r\\n",
    "$11\\r\\nworld_value\\r\\n",
    "*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nkey\\r\\n$5\\r\\nvalue\\r\\n"
  };
  size_t pos = 0;
  uint32_t rng = 0x12345678u;
  while (pos < n) {
    rng = rng * 1664525u + 1013904223u;
    const char *p = pats[(rng >> 24) % 6];
    size_t l = strlen(p);
    if (pos + l > n) l = n - pos;
    memcpy(buf + 64 + pos, p, l);
    pos += l;
  }
  return buf;
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (p[i] != 0xA5) return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: wx_mem_runner verify|bench ...\\n");
    return 2;
  }
  if (strcmp(argv[1], "verify") == 0) {
    // verify <hex> <mode:loop|step> <len> <arg3> <writable_words> <init_s0> <init_s1> <init_s2> <init_s3>
    if (argc != 11) return 2;
    size_t alloc_sz = 0;
    void *page = map_wx_code(argv[2], &alloc_sz);
    if (!page) return 3;
    mem_fn_t fn = (mem_fn_t)page;
    int is_step = (strcmp(argv[3], "step") == 0);
    size_t n = (size_t)strtoull(argv[4], NULL, 10);
    int64_t arg3 = strtoll(argv[5], NULL, 10);
    int writable_words = atoi(argv[6]);

    uint8_t *raw_in = make_resp_buf(n);
    uint8_t *in_copy = (uint8_t *)malloc(n + 1);
    if (n > 0) memcpy(in_copy, raw_in + 64, n);

    uint8_t raw_stats[64 + 32 + 64];
    memset(raw_stats, 0xA5, sizeof(raw_stats));
    int64_t *stats = (int64_t *)(raw_stats + 64);
    stats[0] = strtoll(argv[7], NULL, 10);
    stats[1] = strtoll(argv[8], NULL, 10);
    stats[2] = strtoll(argv[9], NULL, 10);
    stats[3] = strtoll(argv[10], NULL, 10);
    int64_t init_stats[4] = { stats[0], stats[1], stats[2], stats[3] };

    int64_t ret = fn(raw_in + 64, stats, is_step ? arg3 : (int64_t)n);

    int ok = 1;
    if (!check_guard(raw_in, 64)) ok = 0;
    if (!check_guard(raw_in + 64 + n, 64)) ok = 0;
    if (n > 0 && memcmp(raw_in + 64, in_copy, n) != 0) ok = 0;
    if (!check_guard(raw_stats, 64)) ok = 0;
    if (!check_guard(raw_stats + 64 + 32, 64)) ok = 0;
    for (int w = writable_words; w < 4; w++) {
      if (stats[w] != init_stats[w]) ok = 0;
    }

    printf("{\\"ret\\":\\"%" PRId64 "\\",\\"stats\\":[\\"%" PRId64 "\\",\\"%" PRId64 "\\",\\"%" PRId64 "\\",\\"%" PRId64 "\\"],\\"guards_intact\\":%s}\\n",
      ret, stats[0], stats[1], stats[2], stats[3], ok ? "true" : "false");

    free(in_copy);
    free(raw_in);
    munmap(page, alloc_sz);
    return ok ? 0 : 10;
  }

  if (strcmp(argv[1], "bench") == 0) {
    // bench <hexA> <hexB> <mode:loop|step> <trials> <reps> <writable_words>
    if (argc != 8) return 2;
    size_t szA = 0, szB = 0;
    void *pageA = map_wx_code(argv[2], &szA);
    void *pageB = map_wx_code(argv[3], &szB);
    if (!pageA || !pageB) return 3;
    mem_fn_t fnA = (mem_fn_t)pageA;
    mem_fn_t fnB = (mem_fn_t)pageB;
    int is_step = (strcmp(argv[4], "step") == 0);
    int trials = atoi(argv[5]);
    int reps = atoi(argv[6]);
    int writable_words = atoi(argv[7]);

    const size_t N = 1048576;
    uint8_t *raw_in = make_resp_buf(N);
    const uint8_t *inp = raw_in + 64;

    uint8_t raw_sa[64 + 32 + 64];
    uint8_t raw_sb[64 + 32 + 64];
    memset(raw_sa, 0xA5, sizeof(raw_sa));
    memset(raw_sb, 0xA5, sizeof(raw_sb));
    int64_t *sa = (int64_t *)(raw_sa + 64);
    int64_t *sb = (int64_t *)(raw_sb + 64);
    for (int i = 0; i < 4; i++) { sa[i] = 0x1111111111111111LL * (i + 1); sb[i] = sa[i]; }

    // 1. Verify full 1 MB bit-exactness + guard integrity BEFORE benchmarking
    int64_t retA = 0, retB = 0;
    if (is_step) {
      sa[0] = 1469598103934665603LL;
      sb[0] = 1469598103934665603LL;
      for (size_t i = 0; i < N; i++) {
        retA += fnA(inp, sa, (int64_t)i);
        retB += fnB(inp, sb, (int64_t)i);
      }
    } else {
      retA = fnA(inp, sa, (int64_t)N);
      retB = fnB(inp, sb, (int64_t)N);
    }

    int bit_exact = (retA == retB);
    for (int i = 0; i < 4; i++) {
      if (sa[i] != sb[i]) bit_exact = 0;
    }
    int guards_ok = check_guard(raw_in, 64) && check_guard(raw_in + 64 + N, 64)
      && check_guard(raw_sa, 64) && check_guard(raw_sa + 96, 64)
      && check_guard(raw_sb, 64) && check_guard(raw_sb + 96, 64);
    for (int w = writable_words; w < 4; w++) {
      int64_t expected_untouched = 0x1111111111111111LL * (w + 1);
      if (sa[w] != expected_untouched || sb[w] != expected_untouched) guards_ok = 0;
    }

    // 2. Warmup
    volatile int64_t sink = 0;
    for (int w = 0; w < 3; w++) {
      if (is_step) {
        int64_t acc = 0;
        for (size_t i = 0; i < N; i++) acc ^= fnA(inp, sa, (int64_t)i);
        for (size_t i = 0; i < N; i++) acc ^= fnB(inp, sb, (int64_t)i);
        sink ^= acc;
      } else {
        sink ^= fnA(inp, sa, (int64_t)N);
        sink ^= fnB(inp, sb, (int64_t)N);
      }
    }

    // 3. Alternating AB/BA paired trials
    printf("{\\"bit_exact\\":%s,\\"guards_intact\\":%s,\\"ret_a\\":\\"%" PRId64 "\\",\\"ret_b\\":\\"%" PRId64 "\\",\\"stats_a\\":[\\"%" PRId64 "\\",\\"%" PRId64 "\\"],\\"trials\\":[",
      bit_exact ? "true" : "false", guards_ok ? "true" : "false", retA, retB, sa[0], sa[1]);

    for (int t = 0; t < trials; t++) {
      int ab = ((t & 1) == 0);
      double a_ms = 0.0, b_ms = 0.0;
      for (int phase = 0; phase < 2; phase++) {
        int run_a = (ab && phase == 0) || (!ab && phase == 1);
        double t0 = now_ms();
        int64_t acc = 0;
        for (int r = 0; r < reps; r++) {
          if (is_step) {
            for (size_t i = 0; i < N; i++) {
              acc += run_a ? fnA(inp, sa, (int64_t)i) : fnB(inp, sb, (int64_t)i);
            }
          } else {
            acc ^= run_a ? fnA(inp, sa, (int64_t)N) : fnB(inp, sb, (int64_t)N);
          }
        }
        double elapsed = (now_ms() - t0) / (double)reps;
        sink ^= acc;
        if (run_a) a_ms = elapsed; else b_ms = elapsed;
      }
      printf("%s{\\"trial\\":%d,\\"order\\":\\"%s\\",\\"base_ms\\":%.6f,\\"cand_ms\\":%.6f}",
        t > 0 ? "," : "", t + 1, ab ? "AB" : "BA", a_ms, b_ms);
    }
    printf("],\\"sink\\":\\"%" PRId64 "\\"}\\n", (int64_t)sink);

    free(raw_in);
    munmap(pageA, szA);
    munmap(pageB, szB);
    return (bit_exact && guards_ok) ? 0 : 11;
  }

  return 2;
}
`;
  fs.writeFileSync(cPath, cSrc, 'utf8');
  const res = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-Werror', cPath, '-o', binPath]);
  assert.equal(res.status, 0, `Failed compiling wx_mem_runner: ${res.stderr}`);
  return binPath;
}

function verifyWxMmapKernelVectors(wxBin, verifiedHex, kernel) {
  const testLengths = kernel.mode === 'step' ? [16, 64, 256] : [0, 1, 2, 4, 16, 128, 4096];
  let checks = 0;
  for (const len of testLengths) {
    const buf = generateRespWireBuffer(len);
    const arg3s = kernel.mode === 'step' ? [0, 1, 5, Math.min(12, len - 1)] : [len];
    for (const arg3 of arg3s) {
      const initStats = [1469598103934665603n, 0x2222222222222222n, 0x3333333333333333n, 0x4444444444444444n];
      const expected = kernel.jsOracle(buf, initStats, arg3);
      const res = runCmd(wxBin, [
        'verify',
        verifiedHex,
        kernel.mode,
        String(len),
        String(arg3),
        String(kernel.writable_words),
        ...initStats.map((x) => x.toString()),
      ]);
      assert.equal(res.status, 0, `wx_mem_runner verify failed (${kernel.id}, len=${len}, arg3=${arg3}): ${res.stdout} ${res.stderr}`);
      const j = parseJsonOrThrow(res.stdout, `wx_verify(${kernel.id})`);
      assert.equal(j.guards_intact, true, `Guard bytes corrupted for ${kernel.id}!`);
      assert.equal(
        BigInt(j.ret),
        expected.ret,
        `Return value mismatch for ${kernel.id} (len=${len}, arg3=${arg3}): got ${j.ret}, exp ${expected.ret}`
      );
      for (let w = 0; w < 4; w++) {
        assert.equal(
          BigInt(j.stats[w]),
          expected.stats[w],
          `out_stats[${w}] mismatch for ${kernel.id} (len=${len}, arg3=${arg3}): got ${j.stats[w]}, exp ${expected.stats[w]}`
        );
      }
      checks++;
    }
  }
  return checks;
}

// ============================================================================
// Live Frontier Proposer (`underclass/gpt-6.2-astra`) + CEGIS Repair
// ============================================================================

function extractNssaFromModelOutput(raw) {
  const fence = raw.match(/```(?:nssa|noble|ssa|text)?\s*\n([\s\S]*?)```/i);
  const body = fence ? fence[1] : raw;
  const fnIdx = body.indexOf('fn ');
  if (fnIdx < 0) return null;
  let depth = 0;
  let started = false;
  let endIdx = -1;
  for (let i = fnIdx; i < body.length; i++) {
    if (body[i] === '{') {
      depth++;
      started = true;
    } else if (body[i] === '}') {
      depth--;
      if (started && depth === 0) {
        endIdx = i + 1;
        break;
      }
    }
  }
  return endIdx > fnIdx ? body.slice(fnIdx, endIdx).trim() + '\n' : null;
}

function buildProposerPrompt(kernel, feedbackHistory) {
  const feedbackBlock =
    feedbackHistory.length === 0
      ? ''
      : `\nPrevious candidate attempt(s) failed our formal/hardware gate — fix EVERY issue below:\n${feedbackHistory
          .map((f, i) => `Round ${i + 1} failure: ${f}`)
          .join('\n')}\n`;

  return `You are optimizing a real Noble SSA (\`noble-ssa\`) RESP wire protocol kernel for x86_64 scalar GPR throughput (compiled with LLVM 21 \`opt -O3 -mattr=-sse,-sse2,-avx\`).

Strict Noble SSA Rules:
1. Keep the EXACT function name (\`${kernel.fn_name}\`), parameter list, return type, return value, AND \`out_stats\` memory side-effects bit-for-bit identical to the baseline for ALL possible inputs (any byte values 0..255, any initial \`out_stats\`, and any \`%n\` including \`%n <= 0\`).
2. Allowed ops ONLY: \`buf.load.u8 %buf, %idx\`, \`buf.store.u8 %buf, %idx, %val\`, \`buf.load %buf, %idx\`, \`buf.store %buf, %idx, %val\`, \`i64.add\`, \`i64.sub\`, \`i64.mul\`, \`i64.neg\`, \`i64.xor\`, \`i64.and\`, \`i64.or\`, \`i64.shl\`, \`i64.shr\`, \`i64.lt\`, \`i64.eq\`, \`if %cond { ... yield %v } else { ... yield %v }\`, \`%res = iterate %n (%i, %acc = <init>) { ... yield %next }\`, \`ret %v\`.
3. Strict single-assignment SSA: NEVER redefine or shadow any \`%var\` name anywhere in the function (not even in sibling \`if\` branches or separate \`iterate\` loops!).
4. \`i64.shl\` / \`i64.shr\` mask shift counts by \`& 63\`. \`i64.lt\` is signed \`<\` returning 1 or 0. \`buf.load.u8\` zero-extends the byte to \`0..255\`.
5. Avoid 64-bit \`i64.mul\` with large constants (keeps Alive2 & Lean 4.35 \`bv_decide\` instant).
6. Goal: Eliminate nested branches / redundant compares / duplicated work (e.g., use branchless bitmask lookup or branchless arithmetic tag encoding) so the compiled x86_64 machine code is measurably faster on a 1 MB RESP wire buffer!

Baseline Noble SSA:
\`\`\`nssa
${kernel.baseline_ssa.trim()}
\`\`\`
${feedbackBlock}
Output ONLY the optimized \`fn ${kernel.fn_name}(...) -> i64 { ... }\` inside a single \`\`\`nssa code fence, with no commentary.`;
}

function proposeCandidateLive(kernel, feedbackHistory) {
  const prompt = buildProposerPrompt(kernel, feedbackHistory);
  const t0 = Date.now();
  const res = runCmd(
    OMP_BIN,
    [
      '-p',
      '--no-session',
      '--no-tools',
      '--no-lsp',
      '--thinking=low',
      `--model=${FRONTIER_MODEL}`,
      prompt,
    ],
    { timeout: 120_000 }
  );
  const elapsedMs = Date.now() - t0;
  if (res.status !== 0) {
    return {
      ok: false,
      elapsedMs,
      error: `omp exited with ${res.status}: ${res.stderr.slice(0, 300)}`,
      raw: res.stdout,
    };
  }
  const ssa = extractNssaFromModelOutput(res.stdout);
  if (!ssa) {
    return {
      ok: false,
      elapsedMs,
      error: 'could not extract `fn ... { ... }` block from model output',
      raw: res.stdout,
    };
  }
  return { ok: true, elapsedMs, ssa, raw: res.stdout };
}

// ============================================================================
// Pure-JS ELF64 Mutators for Hostile Red-Team Suite
// ============================================================================

function parseElfSections(elfBuf) {
  const phoff = Number(elfBuf.readBigUInt64LE(32));
  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const phentsize = elfBuf.readUInt16LE(54);
  const phnum = elfBuf.readUInt16LE(56);
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shstrHdrOff = shoff + shstrndx * shentsize;
  const shstrOff = Number(elfBuf.readBigUInt64LE(shstrHdrOff + 24));
  const shstrSize = Number(elfBuf.readBigUInt64LE(shstrHdrOff + 32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (tab, off) => {
    let end = off;
    while (end < tab.length && tab[end] !== 0) end++;
    return tab.subarray(off, end).toString('utf8');
  };

  const sections = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    const sh_name = elfBuf.readUInt32LE(off);
    sections.push({
      idx: i,
      shdrOff: off,
      name: readName(shstrBuf, sh_name),
      sh_name,
      sh_type: elfBuf.readUInt32LE(off + 4),
      sh_flags: elfBuf.readBigUInt64LE(off + 8),
      sh_addr: elfBuf.readBigUInt64LE(off + 16),
      sh_offset: elfBuf.readBigUInt64LE(off + 24),
      sh_size: elfBuf.readBigUInt64LE(off + 32),
      sh_link: elfBuf.readUInt32LE(off + 40),
      sh_info: elfBuf.readUInt32LE(off + 44),
      sh_addralign: elfBuf.readBigUInt64LE(off + 48),
      sh_entsize: elfBuf.readBigUInt64LE(off + 56),
    });
  }

  const phdrs = [];
  for (let i = 0; i < phnum; i++) {
    const off = phoff + i * phentsize;
    phdrs.push({
      idx: i,
      phdrOff: off,
      p_type: elfBuf.readUInt32LE(off),
      p_flags: elfBuf.readUInt32LE(off + 4),
      p_offset: elfBuf.readBigUInt64LE(off + 8),
      p_vaddr: elfBuf.readBigUInt64LE(off + 16),
      p_filesz: elfBuf.readBigUInt64LE(off + 32),
      p_memsz: elfBuf.readBigUInt64LE(off + 40),
    });
  }
  return { phoff, shoff, phentsize, phnum, shentsize, shnum, shstrndx, shstrBuf, sections, phdrs, readName };
}

function extractDynsymFunctionBytes(elfBuf, fnName) {
  const info = parseElfSections(elfBuf);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym');
  const dynstrSec = info.sections[dynsym.sh_link];
  const dynstr = elfBuf.subarray(
    Number(dynstrSec.sh_offset),
    Number(dynstrSec.sh_offset + dynstrSec.sh_size)
  );
  const entsize = Number(dynsym.sh_entsize || 24n);
  const count = Number(dynsym.sh_size) / entsize;
  for (let i = 0; i < count; i++) {
    const off = Number(dynsym.sh_offset) + i * entsize;
    if (info.readName(dynstr, elfBuf.readUInt32LE(off)) !== fnName) continue;
    const st_value = elfBuf.readBigUInt64LE(off + 8);
    const st_size = elfBuf.readBigUInt64LE(off + 16);
    for (const ph of info.phdrs) {
      if (ph.p_type === 1 && (ph.p_flags & 1) !== 0) {
        if (st_value >= ph.p_vaddr && st_value + st_size <= ph.p_vaddr + ph.p_filesz) {
          const fileOff = Number(ph.p_offset + (st_value - ph.p_vaddr));
          const bytes = elfBuf.subarray(fileOff, fileOff + Number(st_size));
          return { vaddr: st_value, size: st_size, fileOff, bytes, hex: bytes.toString('hex') };
        }
      }
    }
  }
  throw new Error(`Symbol ${fnName} not found in .dynsym/PT_LOAD`);
}

function forgePccNoteInElf(elfBuf, noteObj) {
  const SHT_NOTE = 7;
  const PCC_NOTE_TYPE_PROOF = 0x4e424c50;
  const NOTE_SECTION = '.note.noble.proof';

  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shdrs = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    shdrs.push(Buffer.from(elfBuf.subarray(off, off + shentsize)));
  }

  const shstrOff = Number(shdrs[shstrndx].readBigUInt64LE(24));
  const shstrSize = Number(shdrs[shstrndx].readBigUInt64LE(32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (nameOff) => {
    let end = nameOff;
    while (end < shstrBuf.length && shstrBuf[end] !== 0) end++;
    return shstrBuf.subarray(nameOff, end).toString('utf8');
  };

  const owner = Buffer.from('NOBLE\0', 'utf8');
  const desc = Buffer.from(JSON.stringify(noteObj) + '\0', 'utf8');
  const nhdr = Buffer.alloc(12);
  nhdr.writeUInt32LE(owner.length, 0);
  nhdr.writeUInt32LE(desc.length, 4);
  nhdr.writeUInt32LE(PCC_NOTE_TYPE_PROOF, 8);
  const notePayload = Buffer.concat([
    nhdr,
    owner,
    Buffer.alloc(alignUp(owner.length, 4) - owner.length),
    desc,
    Buffer.alloc(alignUp(desc.length, 4) - desc.length),
  ]);

  const chunks = [Buffer.from(elfBuf)];
  let curLen = elfBuf.length;
  const padTo8 = () => {
    const next = alignUp(curLen, 8);
    if (next > curLen) {
      chunks.push(Buffer.alloc(next - curLen));
      curLen = next;
    }
  };

  padTo8();
  const noteOff = curLen;
  chunks.push(notePayload);
  curLen += notePayload.length;

  let existingIdx = -1;
  for (let i = 0; i < shdrs.length; i++) {
    if (readName(shdrs[i].readUInt32LE(0)) === NOTE_SECTION) {
      existingIdx = i;
      break;
    }
  }

  if (existingIdx >= 0) {
    const s = shdrs[existingIdx];
    s.writeUInt32LE(SHT_NOTE, 4);
    s.writeBigUInt64LE(0n, 8);
    s.writeBigUInt64LE(0n, 16);
    s.writeBigUInt64LE(BigInt(noteOff), 24);
    s.writeBigUInt64LE(BigInt(notePayload.length), 32);
    s.writeBigUInt64LE(4n, 48);
    s.writeBigUInt64LE(0n, 56);
  } else {
    const nameOff = shstrBuf.length;
    const newShstr = Buffer.concat([shstrBuf, Buffer.from(NOTE_SECTION + '\0', 'utf8')]);
    padTo8();
    const newShstrOff = curLen;
    chunks.push(newShstr);
    curLen += newShstr.length;
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstrOff), 24);
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstr.length), 32);

    const newShdr = Buffer.alloc(shentsize);
    newShdr.writeUInt32LE(nameOff, 0);
    newShdr.writeUInt32LE(SHT_NOTE, 4);
    newShdr.writeBigUInt64LE(0n, 8);
    newShdr.writeBigUInt64LE(0n, 16);
    newShdr.writeBigUInt64LE(BigInt(noteOff), 24);
    newShdr.writeBigUInt64LE(BigInt(notePayload.length), 32);
    newShdr.writeUInt32LE(0, 40);
    newShdr.writeUInt32LE(0, 44);
    newShdr.writeBigUInt64LE(4n, 48);
    newShdr.writeBigUInt64LE(0n, 56);
    shdrs.push(newShdr);
  }

  padTo8();
  const newShoff = curLen;
  for (const s of shdrs) {
    chunks.push(s);
    curLen += s.length;
  }

  const out = Buffer.concat(chunks);
  out.writeBigUInt64LE(BigInt(newShoff), 40);
  out.writeUInt16LE(shdrs.length, 60);
  return out;
}

function assembleHostileSo(asmBody, fnName, workDir, tag) {
  const sPath = path.join(workDir, `${tag}.s`);
  const oPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);
  const asmSrc = `.text\n.globl ${fnName}\n.type ${fnName}, @function\n${fnName}:\n${asmBody}\n.size ${fnName}, .-${fnName}\n`;
  fs.writeFileSync(sPath, asmSrc, 'utf8');
  const asmRes = runCmd(CLANG_BIN, ['-x', 'assembler', '-fPIC', '-c', sPath, '-o', oPath]);
  assert.equal(asmRes.status, 0, `clang assemble failed for ${tag}: ${asmRes.stderr}`);
  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    oPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link failed for ${tag}: ${linkRes.stderr}`);
  return soPath;
}

function forgeMatchingMemV2Note(soPath, ssaPath, ssaSource, kernel, leanVersion) {
  const probe = runCmd(GPU_LOWER_BIN, [
    'verify-mem-pcc',
    '--elf',
    soPath,
    '--expected-ssa',
    ssaPath,
    '--fn',
    kernel.fn_name,
    '--proof-dir',
    PROOF_DIR,
    '--lean-bin',
    LEAN_BIN,
  ]);
  assert.notEqual(probe.status, 0, `Probe on un-noted ${soPath} unexpectedly passed`);
  const probeJson = parseJsonOrThrow(probe.stdout, `probe(${soPath})`);
  assert.equal(probeJson.error_code, 'E_PCC_NOTE_MISSING', `Unexpected probe error: ${probe.stdout}`);

  const soBuf = fs.readFileSync(soPath);
  const sym = extractDynsymFunctionBytes(soBuf, kernel.fn_name);
  const note = {
    schema: 'noble-pcc-mem-btv/v2',
    fn_name: kernel.fn_name,
    text_bytes_hex: sym.hex,
    text_blake3: probeJson.text_blake3,
    ssa_source: ssaSource,
    ssa_blake3: probeJson.ssa_blake3,
    bounded_lengths: kernel.bounded_lengths,
    max_unroll: kernel.max_unroll,
    fuel: kernel.fuel,
    writable_buf_params: ['%out_stats'],
    lean_version: leanVersion,
    verified_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    proof_cache_key: '0'.repeat(64),
    assurance_tier: EXPECTED_ASSURANCE_TIER,
    frame_condition_proved: true,
    btv_proved: true,
  };
  return forgePccNoteInElf(soBuf, note);
}

function mutateElfAddDynTag(elfBuf, dTag, dVal) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const dynPh = info.phdrs.find((p) => p.p_type === 2);
  assert.ok(dynPh, 'Missing PT_DYNAMIC');
  const base = Number(dynPh.p_offset);
  const sz = Number(dynPh.p_filesz);
  for (let off = 0; off + 16 <= sz; off += 16) {
    const tag = out.readBigInt64LE(base + off);
    if (tag === 0n) {
      out.writeBigInt64LE(BigInt(dTag), base + off);
      out.writeBigUInt64LE(BigInt(dVal), base + off + 8);
      if (off + 32 <= sz) {
        out.writeBigInt64LE(0n, base + off + 16);
        out.writeBigUInt64LE(0n, base + off + 24);
      }
      return out;
    }
  }
  throw new Error('No free DT_NULL slot in PT_DYNAMIC');
}

function mutateElfSetWxPtLoad(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const execPh = info.phdrs.find((p) => p.p_type === 1 && (p.p_flags & 1) !== 0);
  assert.ok(execPh, 'Missing executable PT_LOAD');
  out.writeUInt32LE(execPh.p_flags | 2, execPh.phdrOff + 4); // PF_W | PF_X
  return out;
}

// ============================================================================
// Main End-to-End Loop-3-Lite Ratchet Driver
// ============================================================================

function main() {
  const startAll = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower: ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35: ${LEAN_BIN}`);
  assert.ok(hasMemProofs(PROOF_DIR), `Missing NobleMemSem.lean / X86_64MemSem.lean in ${PROOF_DIR}`);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw47-loop3-'));
  const wxBin = buildWxMemRunner(workDir);
  const storePath = path.join(workDir, 'hw47-refinement-store.json');

  console.log(`[HW-47B] Work dir:  ${workDir}`);
  console.log(`[HW-47B] Proof dir: ${PROOF_DIR}`);
  console.log(`[HW-47B] Proposer:  ${FRONTIER_MODEL} (via ${OMP_BIN})`);

  const kernelReports = [];
  let leanVersion = '';
  let semanticsBlake3 = '';
  let anchorKernel = null;
  let anchorBaselinePcc = null;
  let anchorBaselineSsaPath = null;
  let totalWxChecks = 0;

  for (const kernel of BASELINE_KERNELS) {
    console.log(`\n=== [${kernel.id}] Compiling & Tier-A Certifying Baseline ===`);
    const baseCompiled = compileMemSsaToElf(
      kernel.baseline_ssa,
      kernel.fn_name,
      workDir,
      `${kernel.id}_base`
    );
    assert.equal(baseCompiled.ok, true, `Baseline compile failed for ${kernel.id}: ${baseCompiled.error}`);

    const basePccSo = path.join(workDir, `${kernel.id}_base.pcc.so`);
    const proveBaseArgs = [
      'prove-mem-btv',
      '--elf',
      baseCompiled.soPath,
      '--ssa',
      baseCompiled.ssaPath,
      '--fn',
      kernel.fn_name,
      '--max-unroll',
      String(kernel.max_unroll),
      '--fuel',
      String(kernel.fuel),
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--out-elf',
      basePccSo,
    ];
    if (kernel.bounded_lengths.length > 0) {
      proveBaseArgs.push('--bounds', kernel.bounded_lengths.join(','));
    }
    const baseProveRes = runCmd(GPU_LOWER_BIN, proveBaseArgs);
    assert.equal(
      baseProveRes.status,
      0,
      `Baseline prove-mem-btv failed for ${kernel.id}:\n${baseProveRes.stdout}\n${baseProveRes.stderr}`
    );
    const baseProve = parseJsonOrThrow(baseProveRes.stdout, `prove-mem-btv(${kernel.id}_base)`);
    assert.equal(baseProve.proved, true);
    assert.equal(baseProve.frame_condition_proved, true);
    leanVersion = baseProve.lean_version;
    semanticsBlake3 = baseProve.semantics_blake3;

    const baseVerifyRes = runCmd(GPU_LOWER_BIN, [
      'verify-mem-pcc',
      '--elf',
      basePccSo,
      '--expected-ssa',
      baseCompiled.ssaPath,
      '--fn',
      kernel.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.equal(
      baseVerifyRes.status,
      0,
      `Baseline verify-mem-pcc failed for ${kernel.id}:\n${baseVerifyRes.stdout}\n${baseVerifyRes.stderr}`
    );
    const baseVerify = parseJsonOrThrow(baseVerifyRes.stdout, `verify-mem-pcc(${kernel.id}_base)`);
    assert.equal(baseVerify.verified, true);
    assert.equal(baseVerify.schema, 'noble-pcc-mem-btv/v2');
    assert.equal(baseVerify.frame_condition_proved, true);
    assert.ok(baseVerify.verified_text_bytes_hex.length > 0);

    const baseWxChecks = verifyWxMmapKernelVectors(wxBin, baseVerify.verified_text_bytes_hex, kernel);
    totalWxChecks += baseWxChecks;
    console.log(
      `  [Baseline] Tier-A PROVED (${baseProve.lean_ms}ms) & VERIFIED (${baseVerify.lean_ms}ms), ${baseProve.text_size_bytes}B .text, ${baseWxChecks}/${baseWxChecks} W^X guard-checked vectors OK`
    );

    if (kernel.fn_name === 'resp_sigil_scan') {
      anchorKernel = kernel;
      anchorBaselinePcc = basePccSo;
      anchorBaselineSsaPath = baseCompiled.ssaPath;
    }

    // Live Loop-3-Lite Proposer + CEGIS Repair + 4-Stage Fail-Closed Gate
    const feedbackHistory = [];
    const rounds = [];
    let promoted = null;

    for (let round = 1; round <= CEGIS_MAX_ROUNDS; round++) {
      console.log(`  [Round ${round}/${CEGIS_MAX_ROUNDS}] Requesting live rewrite from ${FRONTIER_MODEL}...`);
      const prop = proposeCandidateLive(kernel, feedbackHistory);
      if (!prop.ok) {
        rounds.push({ round, status: 'proposer_error', elapsed_ms: prop.elapsedMs, error: prop.error });
        feedbackHistory.push(prop.error);
        continue;
      }

      const candTag = `${kernel.id}_r${round}`;
      const candCompiled = compileMemSsaToElf(prop.ssa, kernel.fn_name, workDir, candTag);
      if (!candCompiled.ok) {
        rounds.push({
          round,
          status: 'compile_rejected',
          proposer_ms: prop.elapsedMs,
          error: candCompiled.error,
        });
        feedbackHistory.push(candCompiled.error);
        continue;
      }

      // Stage 1: Tier B Alive2 v21.0 equivalence check
      const alive = runAlive2Check(
        baseCompiled.aliveLlPath,
        candCompiled.aliveLlPath,
        kernel.fn_name,
        kernel.unroll
      );
      if (!alive.sound) {
        const msg = `Stage 1 (Alive2 v21.0) refuted equivalence: ${alive.summary || alive.stdout.slice(0, 400)}`;
        rounds.push({
          round,
          status: 'stage1_alive2_rejected',
          proposer_ms: prop.elapsedMs,
          alive2_ms: alive.ms,
          alive2_summary: alive.summary,
        });
        feedbackHistory.push(msg);
        console.log(`    [Stage 1] REJECTED by Alive2 (${alive.ms}ms): ${alive.summary}`);
        continue;
      }
      console.log(`    [Stage 1] Alive2 v21.0 SOUND (${alive.ms}ms)`);

      // Stage 2: Tier A Machine Bytes + System V ABI + Caller-Memory Frame Condition (`prove-mem-btv` + `verify-mem-pcc`)
      const candPccSo = path.join(workDir, `${candTag}.pcc.so`);
      const proveCandArgs = [
        'prove-mem-btv',
        '--elf',
        candCompiled.soPath,
        '--ssa',
        candCompiled.ssaPath,
        '--fn',
        kernel.fn_name,
        '--max-unroll',
        String(kernel.max_unroll),
        '--fuel',
        String(kernel.fuel),
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--out-elf',
        candPccSo,
      ];
      if (kernel.bounded_lengths.length > 0) {
        proveCandArgs.push('--bounds', kernel.bounded_lengths.join(','));
      }
      const candProveRes = runCmd(GPU_LOWER_BIN, proveCandArgs);
      if (candProveRes.status !== 0) {
        const errJson = parseJsonOrThrow(candProveRes.stdout, `prove-mem-btv(${candTag})`);
        const msg = `Stage 2 (Tier-A prove-mem-btv) rejected (${errJson.error_code}): ${errJson.error}`;
        rounds.push({
          round,
          status: 'stage2_tierA_prove_rejected',
          proposer_ms: prop.elapsedMs,
          alive2_ms: alive.ms,
          error_code: errJson.error_code,
          error: errJson.error,
        });
        feedbackHistory.push(msg);
        console.log(`    [Stage 2] REJECTED by prove-mem-btv: ${errJson.error_code}`);
        continue;
      }
      const candProve = parseJsonOrThrow(candProveRes.stdout, `prove-mem-btv(${candTag})`);

      const candVerifyRes = runCmd(GPU_LOWER_BIN, [
        'verify-mem-pcc',
        '--elf',
        candPccSo,
        '--expected-ssa',
        candCompiled.ssaPath,
        '--fn',
        kernel.fn_name,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ]);
      assert.equal(
        candVerifyRes.status,
        0,
        `Candidate verify-mem-pcc failed after prove succeeded:\n${candVerifyRes.stdout}\n${candVerifyRes.stderr}`
      );
      const candVerify = parseJsonOrThrow(candVerifyRes.stdout, `verify-mem-pcc(${candTag})`);
      assert.equal(candVerify.verified, true);
      assert.equal(candVerify.frame_condition_proved, true);
      assert.ok(!candVerify.axioms.includes('sorryAx'), 'sorryAx forbidden!');

      // Zero-dlopen strict W^X mmap verification with untouched guard bytes!
      const candWxChecks = verifyWxMmapKernelVectors(wxBin, candVerify.verified_text_bytes_hex, kernel);
      totalWxChecks += candWxChecks;
      console.log(
        `    [Stage 2] Tier-A PROVED (${candProve.lean_ms}ms) & VERIFIED (${candVerify.lean_ms}ms), 0 sorryAx, ${candWxChecks}/${candWxChecks} W^X guard-checked vectors OK`
      );

      // Stage 3: Pinned-Hardware 1 MB RESP Wire Buffer Alternating AB/BA Ratchet
      const benchRes = runCmd(wxBin, [
        'bench',
        baseVerify.verified_text_bytes_hex,
        candVerify.verified_text_bytes_hex,
        kernel.mode,
        String(BENCH_TRIALS),
        String(BENCH_REPS_PER_TRIAL),
        String(kernel.writable_words),
      ]);
      assert.equal(
        benchRes.status,
        0,
        `W^X 1MB RESP benchmark failed (${candTag}): ${benchRes.stdout} ${benchRes.stderr}`
      );
      const benchRaw = parseJsonOrThrow(benchRes.stdout, `wx_bench(${candTag})`);
      assert.equal(benchRaw.bit_exact, true, `1 MB RESP output mismatch on ${candTag}!`);
      assert.equal(benchRaw.guards_intact, true, `1 MB RESP guard bytes violated on ${candTag}!`);
      const benchStats = summarizePairedBench(benchRaw.trials);

      console.log(
        `    [Stage 3] 1MB RESP AB/BA (${BENCH_TRIALS} trials): base=${benchStats.baseline_median_ms}ms (${benchStats.baseline_mb_per_s} MB/s) -> cand=${benchStats.candidate_median_ms}ms (${benchStats.candidate_mb_per_s} MB/s), speedup=${benchStats.median_speedup}x, CI95=[${benchStats.paired_diff_ci95_ms[0]}, ${benchStats.paired_diff_ci95_ms[1]}]ms, wins=${benchStats.candidate_wins}/${BENCH_TRIALS}`
      );

      if (!benchStats.statistically_faster) {
        const msg = `Stage 3 (1 MB RESP wall-clock ratchet) did not beat baseline: speedup=${benchStats.median_speedup}x, CI95=[${benchStats.paired_diff_ci95_ms[0]}, ${benchStats.paired_diff_ci95_ms[1]}]ms. Eliminate more branches/comparisons so it is genuinely faster on x86_64.`;
        rounds.push({
          round,
          status: 'stage3_wallclock_not_faster',
          proposer_ms: prop.elapsedMs,
          alive2_ms: alive.ms,
          tierA_verify_ms: candVerify.lean_ms,
          benchmark: benchStats,
        });
        feedbackHistory.push(msg);
        continue;
      }

      // Stage 4: BLAKE3 Merkle Refinement Store Promotion (`#H_fast ⊑ #H_ref`, stamped Tier A)
      const regArgs = [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        baseCompiled.ssaPath,
        '--impl',
        candCompiled.ssaPath,
        '--fn',
        kernel.fn_name,
        '--assurance-tier',
        candVerify.assurance_tier,
        '--pcc-cache-key',
        candVerify.proof_cache_key,
      ];
      if (kernel.unroll > 0) {
        regArgs.push('--unroll', String(kernel.unroll));
      }
      const regRes = runCmd(GPU_LOWER_BIN, regArgs, {
        env: {
          ...process.env,
          NOBLE_LLVM21_BIN_DIR: LLVM21_BIN,
          NOBLE_ALIVE2_BIN: ALIVE2_BIN,
        },
      });
      assert.equal(
        regRes.status,
        0,
        `Stage 4 register-refinement failed for ${candTag}:\n${regRes.stdout}\n${regRes.stderr}`
      );
      const regJson = parseJsonOrThrow(regRes.stdout, `register-refinement(${candTag})`);
      assert.equal(regJson.verified, true);
      assert.equal(regJson.record.assurance_tier, EXPECTED_ASSURANCE_TIER);
      assert.equal(regJson.record.pcc_proof_cache_key, candVerify.proof_cache_key);

      const resolveRes = runCmd(GPU_LOWER_BIN, [
        'resolve-pinned',
        '--store',
        storePath,
        '--ref-hash',
        regJson.record.target_ref_hash,
        '--pin',
        regJson.record.impl_fast_hash,
      ]);
      assert.equal(
        resolveRes.status,
        0,
        `Stage 4 resolve-pinned failed for ${candTag}:\n${resolveRes.stdout}`
      );
      const resolveJson = parseJsonOrThrow(resolveRes.stdout, `resolve-pinned(${candTag})`);
      assert.equal(resolveJson.verified, true);
      assert.equal(resolveJson.direction, 'refines');

      // Fail-closed reverse-direction check (#H_ref ⊑ #H_fast MUST fail!)
      const revRes = runCmd(GPU_LOWER_BIN, [
        'resolve-pinned',
        '--store',
        storePath,
        '--ref-hash',
        regJson.record.impl_fast_hash,
        '--pin',
        regJson.record.target_ref_hash,
      ]);
      assert.notEqual(revRes.status, 0, 'Reverse refinement unexpectedly succeeded!');
      const revJson = parseJsonOrThrow(revRes.stdout, `resolve-pinned-rev(${candTag})`);
      assert.equal(revJson.code, 'E_REFINEMENT_DIRECTION');

      console.log(
        `    [Stage 4] PROMOTED into BLAKE3 Merkle refinement store: ${regJson.relation} (Tier A, reverse=${revJson.code})`
      );

      promoted = {
        round,
        proposer_model: FRONTIER_MODEL,
        proposer_ms: prop.elapsedMs,
        candidate_ssa: prop.ssa,
        stage1_alive2: {
          sound: true,
          ms: alive.ms,
          unroll: kernel.unroll,
          summary: alive.summary,
        },
        stage2_tierA_pcc: {
          schema: candVerify.schema,
          assurance_tier: candVerify.assurance_tier,
          proof_cache_key: candVerify.proof_cache_key,
          text_size_bytes: candVerify.text_size_bytes,
          text_blake3: candVerify.text_blake3,
          ssa_blake3: candVerify.ssa_blake3,
          prove_lean_ms: candProve.lean_ms,
          verify_lean_ms: candVerify.lean_ms,
          axioms: candVerify.axioms,
          frame_condition_proved: candVerify.frame_condition_proved,
          writable_buf_params: candVerify.writable_buf_params,
          wx_mmap_vectors_passed: candWxChecks,
          wx_mmap_guards_intact: true,
        },
        stage3_wallclock_ratchet: benchStats,
        stage3_secondary_mca: {
          baseline: baseCompiled.mca,
          candidate: candCompiled.mca,
        },
        stage4_refinement_store: {
          relation: regJson.relation,
          target_ref_hash: regJson.record.target_ref_hash,
          impl_fast_hash: regJson.record.impl_fast_hash,
          record_blake3: regJson.record.record_blake3,
          store_blake3: regJson.store_blake3,
          assurance_tier: regJson.record.assurance_tier,
          pcc_proof_cache_key: regJson.record.pcc_proof_cache_key,
          resolve_pinned_verified: resolveJson.verified,
          reverse_direction_rejected_code: revJson.code,
        },
      };
      rounds.push({ round, status: 'promoted_tierA', proposer_ms: prop.elapsedMs, speedup: benchStats.median_speedup });
      break;
    }

    assert.ok(promoted, `Kernel ${kernel.id} did not produce a promoted Tier-A winner within ${CEGIS_MAX_ROUNDS} rounds!`);
    kernelReports.push({
      id: kernel.id,
      fn_name: kernel.fn_name,
      description: kernel.description,
      baseline: {
        text_size_bytes: baseVerify.text_size_bytes,
        text_blake3: baseVerify.text_blake3,
        ssa_blake3: baseVerify.ssa_blake3,
        prove_lean_ms: baseProve.lean_ms,
        verify_lean_ms: baseVerify.lean_ms,
        proof_cache_key: baseVerify.proof_cache_key,
        wx_mmap_vectors_passed: baseWxChecks,
        mca: baseCompiled.mca,
      },
      cegis_rounds_attempted: rounds.length,
      rounds,
      promoted,
    });
  }

  // ============================================================================
  // Hostile Memory/Frame/Loader Red-Team Suite (10 attacks, 100% REJECTED)
  // ============================================================================
  console.log('\n=== Running 10-Attack Hostile Memory/Frame/Loader Red-Team Suite ===');
  assert.ok(anchorKernel && anchorBaselinePcc && anchorBaselineSsaPath);
  const anchorPccBuf = fs.readFileSync(anchorBaselinePcc);
  const redTeamResults = [];

  function runRedTeam(id, description, elfPath, ssaPath, expectedCode, extraArgs = []) {
    const cliArgs = [
      'verify-mem-pcc',
      '--elf',
      elfPath,
      '--fn',
      anchorKernel.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      ...extraArgs,
    ];
    if (ssaPath !== null) {
      cliArgs.push('--expected-ssa', ssaPath);
    }
    const res = runCmd(GPU_LOWER_BIN, cliArgs);
    assert.notEqual(res.status, 0, `RED-TEAM FAILURE: ${id} was NOT rejected!`);
    const j = parseJsonOrThrow(res.stdout, `redteam(${id})`);
    assert.equal(j.verified, false, `RED-TEAM FAILURE: ${id} returned verified=true`);
    assert.equal(
      j.error_code,
      expectedCode,
      `RED-TEAM ${id}: expected ${expectedCode}, got ${j.error_code}: ${j.error}`
    );
    console.log(`  [PASS REJECTED] ${id} -> ${j.error_code} (${j.lean_ms ?? 0}ms)`);
    redTeamResults.push({
      id,
      description,
      expected_error_code: expectedCode,
      actual_error_code: j.error_code,
      rejected: true,
      lean_ms: j.lean_ms ?? 0,
    });
  }

  // Attack 1: Out-of-bounds byte read past slice length (`input[n]` even when n=0!)
  {
    const so = assembleHostileSo(
      `
      movzbl (%rdi,%rdx,1), %eax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk01_oob_read'
    );
    const forgedPath = path.join(workDir, 'atk01_oob_read.pcc.so');
    fs.writeFileSync(
      forgedPath,
      forgeMatchingMemV2Note(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion)
    );
    runRedTeam(
      'attack_01_oob_byte_read',
      'Reads input[n] (1 byte past slice length) with forged matching v2 note',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 2: Caller-memory write violating frame condition (writes to out_stats[4] = +32 bytes outside frame!)
  {
    const so = assembleHostileSo(
      `
      xorl %eax, %eax
      movq %rax, (%rsi)
      movq $0x1337, 32(%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk02_frame_write'
    );
    const forgedPath = path.join(workDir, 'atk02_frame_write.pcc.so');
    fs.writeFileSync(
      forgedPath,
      forgeMatchingMemV2Note(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion)
    );
    runRedTeam(
      'attack_02_caller_frame_violation_write',
      'Writes to caller memory outside writable out_stats frame (32(%rsi)) with forged matching v2 note',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 3: Off-by-one loop bound mutation (stops at n-1, missing the last byte!)
  {
    const offByOneSsa = `fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %nm1 = i64.sub %n, 1
  %sum = iterate %nm1 (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %is_sigil = i64.or %w1, %w2
    %next = i64.add %acc, %is_sigil
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
`;
    const comp = compileMemSsaToElf(offByOneSsa, anchorKernel.fn_name, workDir, 'atk03_off_by_one');
    assert.equal(comp.ok, true);
    const forgedPath = path.join(workDir, 'atk03_off_by_one.pcc.so');
    fs.writeFileSync(
      forgedPath,
      forgeMatchingMemV2Note(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion)
    );
    runRedTeam(
      'attack_03_off_by_one_loop_bound',
      'Off-by-one loop bound (iterates n-1, missing last byte) with forged matching v2 note',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 4: Wrong RESP byte classification ('+' 43 swapped with '*' 42) with forged v2 note
  {
    const wrongTagSsa = anchorKernel.baseline_ssa.replace('i64.eq %b, 43', 'i64.eq %b, 42');
    const comp = compileMemSsaToElf(wrongTagSsa, anchorKernel.fn_name, workDir, 'atk04_wrong_tag');
    assert.equal(comp.ok, true);
    const forgedPath = path.join(workDir, 'atk04_wrong_tag.pcc.so');
    fs.writeFileSync(
      forgedPath,
      forgeMatchingMemV2Note(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion)
    );
    runRedTeam(
      'attack_04_wrong_resp_byte_tag',
      'Wrong RESP byte classification (+ swapped with *) with forged matching v2 note',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 5: Callee-saved RBX clobber inside memory kernel
  {
    const so = assembleHostileSo(
      `
      movq $0xdeadbeef, %rbx
      xorl %eax, %eax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk05_rbx_clobber'
    );
    const forgedPath = path.join(workDir, 'atk05_rbx_clobber.pcc.so');
    fs.writeFileSync(
      forgedPath,
      forgeMatchingMemV2Note(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion)
    );
    runRedTeam(
      'attack_05_callee_saved_rbx_clobber',
      'Clobbers System V callee-saved RBX register in memory kernel',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 6: Smuggled `lean_proof_tactic` in v2 note
  {
    const forgedPath = path.join(workDir, 'atk06_smuggled_tactic.pcc.so');
    const smuggled = forgePccNoteInElf(anchorPccBuf, {
      schema: 'noble-pcc-mem-btv/v2',
      fn_name: anchorKernel.fn_name,
      lean_proof_tactic: 'sorry',
    });
    fs.writeFileSync(forgedPath, smuggled);
    runRedTeam(
      'attack_06_smuggled_tactic_v2_note',
      'Forged v2 note smuggling `lean_proof_tactic: "sorry"`',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 7: `DT_NEEDED` dynamic dependency injected into RESP `.pcc.so`
  {
    const forgedPath = path.join(workDir, 'atk07_dt_needed.pcc.so');
    fs.writeFileSync(forgedPath, mutateElfAddDynTag(anchorPccBuf, 1, 1));
    runRedTeam(
      'attack_07_dt_needed_dependency',
      'RESP .pcc.so injected with forbidden DT_NEEDED shared library dependency',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_DT_NEEDED_FORBIDDEN'
    );
  }

  // Attack 8: `DT_INIT_ARRAYSZ` constructor injected into RESP `.pcc.so`
  {
    const forgedPath = path.join(workDir, 'atk08_init_array.pcc.so');
    fs.writeFileSync(forgedPath, mutateElfAddDynTag(anchorPccBuf, 27, 8));
    runRedTeam(
      'attack_08_init_array_ctor',
      'RESP .pcc.so injected with forbidden DT_INIT_ARRAYSZ constructor',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_UNVERIFIED_INIT_ARRAY'
    );
  }

  // Attack 9: `W+X` `PT_LOAD` segment on RESP `.pcc.so`
  {
    const forgedPath = path.join(workDir, 'atk09_wx_pt_load.pcc.so');
    fs.writeFileSync(forgedPath, mutateElfSetWxPtLoad(anchorPccBuf));
    runRedTeam(
      'attack_09_wx_pt_load_segment',
      'RESP .pcc.so executable PT_LOAD segment mutated to PF_W | PF_X',
      forgedPath,
      anchorBaselineSsaPath,
      'E_PCC_WX_SEGMENT'
    );
  }

  // Attack 10: Missing mandatory `--expected-ssa`
  runRedTeam(
    'attack_10_missing_expected_ssa',
    'verify-mem-pcc invoked without mandatory --expected-ssa',
    anchorBaselinePcc,
    null,
    'E_PCC_MISSING_EXPECTED_SSA'
  );

  const totalElapsedMs = Date.now() - startAll;
  const speedups = kernelReports.map((k) => k.promoted.stage3_wallclock_ratchet.median_speedup);
  const geomeanSpeedup = Math.exp(
    speedups.reduce((acc, s) => acc + Math.log(s), 0) / speedups.length
  );

  const receipt = {
    schema: 'noble-hw47-loop3-resp-btv/v1',
    milestone: 'GPU-HW-47B',
    status: 'pass',
    recorded_at_utc: new Date().toISOString(),
    assurance_tier: EXPECTED_ASSURANCE_TIER,
    host: {
      cpu: os.cpus()[0]?.model || 'unknown',
      arch: `${os.platform()}-${os.arch()}`,
      hostname: os.hostname(),
    },
    toolchain: {
      noble_gpu_lower: GPU_LOWER_BIN,
      proposer_model: FRONTIER_MODEL,
      lean_version: leanVersion,
      semantics_blake3: semanticsBlake3,
      noble_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleMemSem.lean')),
      x86_64_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64MemSem.lean')),
    },
    summary: {
      kernels_total: kernelReports.length,
      kernels_promoted_tierA: kernelReports.filter((k) => k.promoted).length,
      geomean_1mb_resp_speedup: Number(geomeanSpeedup.toFixed(4)),
      min_1mb_resp_speedup: Number(Math.min(...speedups).toFixed(4)),
      max_1mb_resp_speedup: Number(Math.max(...speedups).toFixed(4)),
      wx_mmap_guard_checked_vectors_passed: totalWxChecks,
      red_team_attacks_total: redTeamResults.length,
      red_team_attacks_rejected: redTeamResults.filter((r) => r.rejected).length,
      sorry_ax_count: 0,
      zero_dlopen_wx_mmap: true,
      elapsed_ms: totalElapsedMs,
    },
    kernels: kernelReports,
    red_team_attacks: redTeamResults,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  fs.rmSync(workDir, { recursive: true, force: true });

  console.log('\n=== GPU-HW-47B SUMMARY ===');
  console.log(
    `Promoted: ${receipt.summary.kernels_promoted_tierA}/${receipt.summary.kernels_total} Tier-A RESP kernels (geomean 1MB speedup ${receipt.summary.geomean_1mb_resp_speedup}x, range ${receipt.summary.min_1mb_resp_speedup}x..${receipt.summary.max_1mb_resp_speedup}x)`
  );
  console.log(
    `W^X Guard-Checked Vectors: ${totalWxChecks}/${totalWxChecks} PASS (ZERO dlopen, 100% guard intact)`
  );
  console.log(
    `Red-Team Suite: ${receipt.summary.red_team_attacks_rejected}/${receipt.summary.red_team_attacks_total} REJECTED fail-closed`
  );
  console.log(`Receipt written to: ${RECEIPT_PATH} (${totalElapsedMs}ms)`);
}

main();
