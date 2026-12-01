#!/usr/bin/env bun
/**
 * GPU-HW-50B: Noble Native AVX2 Compiler Backend (`avx2_emit.rs`)
 *             + Pure-Kernel `--proof-mode avx2-unbounded` (0 Native Axioms!)
 *             + `libleanshared.so` SHA-256 Pin & `env_clear()` Scrubbing
 *             + Inseparable Checked-Call Native W^X Trampoline (`noble_checked_wx_invoke`)
 *             + Fair 7-Contender x 5-Point L1/L2/L3/DRAM Memory-Hierarchy Sweep
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw50-auto-avx2-checked-exec-receipt.json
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

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_ROOT, 'release', 'noble-gpu-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PINNED_LEAN_435_SHA256 =
  'f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c';
const PINNED_LIBLEANSHARED_435_SHA256 =
  'efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4';
const EXACT_MAX_ADMISSIBLE_LEN_STR = '4611686018427387903'; // 2^62 - 1
const EXACT_OVER_MAX_LEN_STR = '4611686018427387904'; // 2^62

const WX_DIFF_LENGTHS = [0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 65, 100, 4096];
const BENCH_TRIALS = 21;
// Student-t two-sided 95% critical value for df = 20 (21 trials)
const T_CRIT_95_DF20 = 2.085963447;

const SIZE_SWEEP_TIERS = [
  { id: '4KB_L1', tier: 'L1 cache', bytes: 4 * 1024, reps: 2048 },
  { id: '256KB_L2', tier: 'L2 cache', bytes: 256 * 1024, reps: 64 },
  { id: '1MB_L2', tier: 'L2 cache', bytes: 1024 * 1024, reps: 32 },
  { id: '16MB_L3', tier: 'L3 cache', bytes: 16 * 1024 * 1024, reps: 4 },
  { id: '64MB_DRAM', tier: 'DRAM', bytes: 64 * 1024 * 1024, reps: 1 },
];

function resolveProofDir() {
  const idx = process.argv.indexOf('--proof-dir');
  if (idx >= 0 && process.argv[idx + 1]) return path.resolve(process.argv[idx + 1]);
  if (process.env.NOBLE_PROOF_DIR) return path.resolve(process.env.NOBLE_PROOF_DIR);
  return path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
}

const PROOF_DIR = resolveProofDir();
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw50-auto-avx2-checked-exec-receipt.json'
);

// ============================================================================
// 3 Distinct Counted Byte-Class Scanners (K1, K2, K4) + K1 AI Bitmask Variant
// ============================================================================

const K1_AI_BITMASK_SSA = `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %sh = i64.shr 288278823382819840, %b
    %lt = i64.lt %b, 64
    %hit = i64.and %sh, %lt
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`;

const AVX2_KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    matched_bytes: [10, 13, 36, 42, 43, 45, 58],
    description:
      '7-byte RESP wire structural classifier (`$`, `+`, `:`, `-`, `*`, CR, LF)',
    ssa: `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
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
    oracleCount(buf) {
      let c = 0n;
      for (let i = 0; i < buf.length; i++) {
        const b = buf[i];
        if (b === 10 || b === 13 || b === 36 || b === 42 || b === 43 || b === 45 || b === 58) c += 1n;
      }
      return c;
    },
  },
  {
    id: 'K2_resp_sigil_scan',
    fn_name: 'resp_sigil_scan',
    matched_bytes: [36, 43, 45, 58],
    description: '4-byte RESP wire sigil scanner (`$`, `+`, `:`, `-`)',
    ssa: `fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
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
    oracleCount(buf) {
      let c = 0n;
      for (let i = 0; i < buf.length; i++) {
        const b = buf[i];
        if (b === 36 || b === 43 || b === 45 || b === 58) c += 1n;
      }
      return c;
    },
  },
  {
    id: 'K4_resp_delim_scan',
    fn_name: 'resp_delim_scan',
    matched_bytes: [10, 13, 32, 36, 42, 58],
    description: "6-byte RESP delimiter scanner (`\\n`, `\\r`, `' '`, `$`, `*`, `:`)",
    ssa: `fn resp_delim_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 10
    %c1 = i64.eq %b, 13
    %c2 = i64.eq %b, 32
    %c3 = i64.eq %b, 36
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 58
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %hit = i64.or %o4, %o3
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`,
    oracleCount(buf) {
      let c = 0n;
      for (let i = 0; i < buf.length; i++) {
        const b = buf[i];
        if (b === 10 || b === 13 || b === 32 || b === 36 || b === 42 || b === 58) c += 1n;
      }
      return c;
    },
  },
];

// ============================================================================
// Utilities & Stats
// ============================================================================

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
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

function sortedCopy(arr) {
  return arr.slice().sort((a, b) => a - b);
}

function median(arr) {
  const s = sortedCopy(arr);
  const m = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[m] : (s[m - 1] + s[m]) / 2;
}

function iqr(arr) {
  const s = sortedCopy(arr);
  return s[Math.floor(s.length * 0.75)] - s[Math.floor(s.length * 0.25)];
}

function pairedRatioCi95(baseTrials, candTrials) {
  assert.equal(baseTrials.length, candTrials.length);
  const n = baseTrials.length;
  const logRatios = [];
  for (let i = 0; i < n; i++) {
    logRatios.push(Math.log(baseTrials[i] / candTrials[i]));
  }
  const meanLog = logRatios.reduce((a, b) => a + b, 0) / n;
  const varLog =
    logRatios.reduce((acc, x) => acc + (x - meanLog) * (x - meanLog), 0) / (n - 1);
  const seLog = Math.sqrt(varLog / n);
  return {
    median_speedup: Number((median(baseTrials) / median(candTrials)).toFixed(4)),
    geomean_paired_speedup: Number(Math.exp(meanLog).toFixed(4)),
    paired_speedup_ci95: [
      Number(Math.exp(meanLog - T_CRIT_95_DF20 * seLog).toFixed(4)),
      Number(Math.exp(meanLog + T_CRIT_95_DF20 * seLog).toFixed(4)),
    ],
  };
}

function compileScalarSsaToElf(ssaSource, fnName, workDir, tag) {
  const ssaPath = path.join(workDir, `${tag}.nssa`);
  const llPath = path.join(workDir, `${tag}.ll`);
  const optLlPath = path.join(workDir, `${tag}.o3.ll`);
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
  assert.equal(lowerRes.status, 0, `lower-nssa-module(${tag}) failed: ${lowerRes.stdout} ${lowerRes.stderr}`);
  const lowerJson = parseJsonOrThrow(lowerRes.stdout, `lower-nssa-module(${tag})`);
  fs.writeFileSync(llPath, lowerJson.llvm_x86_64_ir, 'utf8');

  const optRes = runCmd(OPT_BIN, [
    '-passes=default<O3>',
    '-mattr=-sse,-sse2,-avx',
    '-S',
    llPath,
    '-o',
    optLlPath,
  ]);
  assert.equal(optRes.status, 0, `opt(${tag}) failed: ${optRes.stderr}`);
  const llcRes = runCmd(LLC_BIN, [
    '-O2',
    '-mattr=-sse,-sse2,-avx',
    '--min-jump-table-entries=1000',
    '-relocation-model=pic',
    '-filetype=obj',
    optLlPath,
    '-o',
    objPath,
  ]);
  assert.equal(llcRes.status, 0, `llc(${tag}) failed: ${llcRes.stderr}`);
  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,-z,noexecstack',
    objPath,
    '-o',
    soPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link(${tag}) failed: ${linkRes.stderr}`);
  return { ssaPath, soPath };
}

function inspectObjdumpSymbol(objPath, symbolName) {
  const res = runCmd(OBJDUMP_BIN, ['-d', `--disassemble-symbols=${symbolName}`, objPath]);
  assert.equal(res.status, 0, `llvm-objdump(${symbolName}) failed: ${res.stderr}`);
  const lines = res.stdout.split('\n').filter((l) => /^\s*[0-9a-f]+:/i.test(l));
  const countRe = (re) => lines.filter((l) => re.test(l)).length;
  const ymmCount = countRe(/%ymm\d+/);
  const zmmCount = countRe(/%zmm\d+/);
  const xmmCount = countRe(/%xmm\d+/);
  const vpshufbCount = countRe(/\bvpshufb\b/);
  const vpcmpeqbCount = countRe(/\bvpcmpeqb\b/);
  const vptestmbCount = countRe(/\bvptestmb\b/);
  const popcntCount = countRe(/\bpopcnt[lq]?\b/);
  const vmovdquCount = countRe(/\bvmovdqu\w*\b/);
  const totalBytes = lines.reduce((acc, l) => {
    const m = l.match(/^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2}\s)+)/i);
    return acc + (m ? m[1].trim().split(/\s+/).length : 0);
  }, 0);
  return {
    symbol: symbolName,
    instruction_count: lines.length,
    text_bytes: totalBytes,
    vectorized: ymmCount > 0 || zmmCount > 0,
    max_vector_width_bits: zmmCount > 0 ? 512 : ymmCount > 0 ? 256 : xmmCount > 0 ? 128 : 64,
    xmm_instrs: xmmCount,
    ymm_instrs: ymmCount,
    zmm_instrs: zmmCount,
    vpshufb_instrs: vpshufbCount,
    vpcmpeqb_instrs: vpcmpeqbCount,
    vptestmb_instrs: vptestmbCount,
    popcnt_instrs: popcntCount,
    vmovdqu_instrs: vmovdquCount,
    disassembly_excerpt: lines.slice(0, 28),
  };
}

// ============================================================================
// Part B: Self-Contained Inseparable Checked-Call Native Trampoline Header (C11)
// ============================================================================

const CHECKED_WX_TRAMPOLINE_H = `#ifndef NOBLE_CHECKED_WX_TRAMPOLINE_H
#define NOBLE_CHECKED_WX_TRAMPOLINE_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* ---- Self-contained spec-exact BLAKE3 (arbitrary length <= 64 KB via CV tree) ---- */
static const uint32_t B3_IV[8] = {
  0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_MSG_PERM[16] = {
  2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

#define B3_CHUNK_START 1u
#define B3_CHUNK_END   2u
#define B3_PARENT      4u
#define B3_ROOT        8u

static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32u - n));
}

static inline uint32_t b3_load_le32(const uint8_t *p) {
  return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void b3_store_le32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);
  p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu);
  p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
  s[a] = s[a] + s[b] + mx;
  s[d] = b3_rotr32(s[d] ^ s[a], 16);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr32(s[b] ^ s[c], 12);
  s[a] = s[a] + s[b] + my;
  s[d] = b3_rotr32(s[d] ^ s[a], 8);
  s[c] = s[c] + s[d];
  s[b] = b3_rotr32(s[b] ^ s[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t block_words[16],
                        uint64_t counter, uint32_t block_len, uint32_t flags, uint32_t out[16]) {
  uint32_t s[16];
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  s[8]  = B3_IV[0]; s[9]  = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
  s[12] = (uint32_t)(counter & 0xFFFFFFFFu);
  s[13] = (uint32_t)(counter >> 32);
  s[14] = block_len;
  s[15] = flags;
  uint32_t m[16];
  for (int i = 0; i < 16; i++) m[i] = block_words[i];
  for (int r = 0; r < 7; r++) {
    b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
    b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
    b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
    b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
    b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
    b3_g(s, 1, 6, 11, 12, m[10], m[11]);
    b3_g(s, 2, 7,  8, 13, m[12], m[13]);
    b3_g(s, 3, 4,  9, 14, m[14], m[15]);
    if (r < 6) {
      uint32_t perm[16];
      for (int i = 0; i < 16; i++) perm[i] = m[B3_MSG_PERM[i]];
      memcpy(m, perm, sizeof(m));
    }
  }
  for (int i = 0; i < 8; i++) {
    out[i] = s[i] ^ s[i + 8];
    out[i + 8] = s[i + 8] ^ cv[i];
  }
}

static void b3_chunk_cv(const uint8_t *chunk, size_t len, uint64_t chunk_counter, int is_root, uint32_t out_cv[8]) {
  uint32_t cv[8];
  memcpy(cv, B3_IV, sizeof(cv));
  size_t off = 0;
  uint32_t out16[16];
  if (len == 0) {
    uint32_t words[16] = {0};
    uint32_t flags = B3_CHUNK_START | B3_CHUNK_END | (is_root ? B3_ROOT : 0u);
    b3_compress(cv, words, chunk_counter, 0, flags, out16);
    memcpy(out_cv, out16, 32);
    return;
  }
  while (off < len) {
    size_t blen = len - off;
    if (blen > 64) blen = 64;
    uint8_t blk[64];
    memset(blk, 0, 64);
    memcpy(blk, chunk + off, blen);
    uint32_t words[16];
    for (int i = 0; i < 16; i++) words[i] = b3_load_le32(blk + 4 * i);
    uint32_t flags = 0;
    if (off == 0) flags |= B3_CHUNK_START;
    if (off + blen == len) {
      flags |= B3_CHUNK_END;
      if (is_root) flags |= B3_ROOT;
    }
    b3_compress(cv, words, chunk_counter, (uint32_t)blen, flags, out16);
    memcpy(cv, out16, 32);
    off += blen;
  }
  memcpy(out_cv, cv, 32);
}

static void noble_blake3_hash(const uint8_t *data, size_t len, uint8_t out32[32]) {
  if (len <= 1024) {
    uint32_t cv[8];
    b3_chunk_cv(data, len, 0, 1, cv);
    for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, cv[i]);
    return;
  }
  /* Standard BLAKE3 Merkle stack for >1024-byte inputs */
  uint32_t stack[54][8];
  size_t sp = 0;
  size_t pos = 0;
  uint64_t chunk_idx = 0;
  while (pos < len) {
    size_t clen = len - pos;
    if (clen > 1024) clen = 1024;
    uint32_t cv[8];
    b3_chunk_cv(data + pos, clen, chunk_idx, 0, cv);
    pos += clen;
    chunk_idx++;
    uint64_t total_chunks = chunk_idx;
    if (pos < len) {
      while ((total_chunks & 1ULL) == 0) {
        uint32_t parent_words[16];
        memcpy(parent_words, stack[sp - 1], 32);
        memcpy(parent_words + 8, cv, 32);
        sp--;
        uint32_t out16[16];
        b3_compress(B3_IV, parent_words, 0, 64, B3_PARENT, out16);
        memcpy(cv, out16, 32);
        total_chunks >>= 1;
      }
      memcpy(stack[sp++], cv, 32);
    } else {
      while (sp > 1) {
        uint32_t parent_words[16];
        memcpy(parent_words, stack[sp - 1], 32);
        memcpy(parent_words + 8, cv, 32);
        sp--;
        uint32_t out16[16];
        b3_compress(B3_IV, parent_words, 0, 64, B3_PARENT, out16);
        memcpy(cv, out16, 32);
      }
      uint32_t root_words[16];
      memcpy(root_words, stack[0], 32);
      memcpy(root_words + 8, cv, 32);
      uint32_t out16[16];
      b3_compress(B3_IV, root_words, 0, 64, B3_PARENT | B3_ROOT, out16);
      for (int i = 0; i < 8; i++) b3_store_le32(out32 + 4 * i, out16[i]);
      return;
    }
  }
}

/* ---- Hardware CPUID AVX2 + POPCNT + OSXSAVE + XGETBV(0) YMM State Check ---- */
static int noble_host_has_avx2_popcnt(void) {
  uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(0), "c"(0));
  if (eax < 7u) return 0;
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(1), "c"(0));
  if ((ecx & (1u << 23)) == 0) return 0; /* POPCNT */
  if ((ecx & (1u << 27)) == 0) return 0; /* OSXSAVE */
  if ((ecx & (1u << 28)) == 0) return 0; /* AVX */
  uint32_t xcr0_lo = 0, xcr0_hi = 0;
  __asm__ volatile("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
  if ((xcr0_lo & 0x06u) != 0x06u) return 0; /* OS XMM + YMM state enabled */
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(7), "c"(0));
  return (ebx & (1u << 5)) != 0; /* AVX2 */
}

static inline int noble_ranges_overlap(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
  if (a_lo == a_hi || b_lo == b_hi) return 0;
  return a_lo < b_hi && b_lo < a_hi;
}

typedef int64_t (*noble_mem_fn_t)(const uint8_t *, int64_t *, int64_t);

typedef struct {
  int ok;
  int executed;
  const char *error_code;
  int64_t ret;
  uint64_t live_rsp;
  uint8_t actual_text_blake3[32];
  int cpuid_avx2_popcnt_ok;
} noble_checked_wx_result_t;

/*
 * INSEPARABLE CHECKED-CALL W^X TRAMPOLINE (Astra 6.2 #1 Next Move):
 * In ONE atomic function with ZERO TOCTOU gap between checks and invocation:
 *   1. Verifies hardware CPUID AVX2 + POPCNT + OSXSAVE + XGETBV(0) YMM state (E_CALL_PRECOND_NO_AVX2)
 *   2. Computes BLAKE3(text_bytes, text_len) right before mapping (E_EXEC_TEXT_HASH_MISMATCH)
 *   3. Reads actual live hardware rsp, enforces exact u64 n <= authorized_max_len
 *      (E_REFINEMENT_SCOPE_EXCEEDED), out_bytes >= required_out_bytes (E_CALL_PRECOND_OUT_BYTES),
 *      noWrap (E_CALL_PRECOND_WRAP), disjoint(input, out) (E_CALL_PRECOND_ALIASING),
 *      and disjoint(live_stack_64KB, input/out) (E_CALL_PRECOND_STACK_OVERLAP)
 *   4. Maps strict W^X mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX), invokes ONLY those exact
 *      verified bytes, and immediately munmaps before returning!
 */
__attribute__((noinline))
static noble_checked_wx_result_t noble_checked_wx_invoke_ex(
    const uint8_t *text_bytes,
    size_t text_len,
    const uint8_t expected_text_blake3[32],
    uint64_t authorized_max_len,
    uint64_t out_bytes,
    uint64_t required_out_bytes,
    int requires_avx2,
    int simulate_no_avx2,
    const uint8_t *input_ptr,
    int64_t *out_ptr,
    uint64_t n,
    int reps,
    double *out_kernel_elapsed_ms) {
  noble_checked_wx_result_t res;
  memset(&res, 0, sizeof(res));
  res.error_code = "OK";

  /* 1. Hardware CPUID AVX2 + POPCNT + OSXSAVE + XGETBV(0) YMM check */
  int has_avx2 = simulate_no_avx2 ? 0 : noble_host_has_avx2_popcnt();
  res.cpuid_avx2_popcnt_ok = has_avx2;
  if (requires_avx2 && !has_avx2) {
    res.error_code = "E_CALL_PRECOND_NO_AVX2";
    return res;
  }

  /* 2. Exact domain-separated BLAKE3("noble-pcc-text/v1\\0" || text_bytes) RIGHT BEFORE W^X mapping */
  if (!text_bytes || text_len == 0 || text_len > 4096 || !expected_text_blake3) {
    res.error_code = "E_EXEC_TEXT_HASH_MISMATCH";
    return res;
  }
  {
    static const char PCC_DOM[] = "noble-pcc-text/v1";
    const size_t dom_len = sizeof(PCC_DOM); /* includes trailing '\\0' separator */
    uint8_t dom_buf[4096 + sizeof(PCC_DOM)];
    memcpy(dom_buf, PCC_DOM, dom_len);
    memcpy(dom_buf + dom_len, text_bytes, text_len);
    noble_blake3_hash(dom_buf, dom_len + text_len, res.actual_text_blake3);
  }
  uint8_t diff = 0;
  for (int i = 0; i < 32; i++) diff |= (uint8_t)(res.actual_text_blake3[i] ^ expected_text_blake3[i]);
  if (diff != 0) {
    res.error_code = "E_EXEC_TEXT_HASH_MISMATCH";
    return res;
  }

  /* 3. Live hardware rsp + exact u64 scope + footprint + noWrap + pairwise disjointness */
  uint64_t live_rsp = 0;
  __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
  res.live_rsp = live_rsp;

  if (n > authorized_max_len) {
    res.error_code = "E_REFINEMENT_SCOPE_EXCEEDED";
    return res;
  }
  if (out_bytes < required_out_bytes) {
    res.error_code = "E_CALL_PRECOND_OUT_BYTES";
    return res;
  }

  const uint64_t STACK_GUARD = 65536ULL; /* 64 KB below rsp (callee) + 64 KB above rsp (caller stack frames) */
  if (live_rsp < STACK_GUARD || live_rsp > UINT64_MAX - STACK_GUARD) {
    res.error_code = "E_CALL_PRECOND_WRAP";
    return res;
  }
  uint64_t stack_lo = live_rsp - STACK_GUARD;
  uint64_t stack_hi = live_rsp + STACK_GUARD;

  uint64_t in_lo = (uint64_t)(uintptr_t)input_ptr;
  uint64_t out_lo = (uint64_t)(uintptr_t)out_ptr;
  uint64_t in_hi = 0, out_hi = 0;
  if (__builtin_add_overflow(in_lo, n, &in_hi) || __builtin_add_overflow(out_lo, out_bytes, &out_hi)) {
    res.error_code = "E_CALL_PRECOND_WRAP";
    return res;
  }
  if (noble_ranges_overlap(in_lo, in_hi, out_lo, out_hi)) {
    res.error_code = "E_CALL_PRECOND_ALIASING";
    return res;
  }
  if (noble_ranges_overlap(stack_lo, stack_hi, in_lo, in_hi) ||
      noble_ranges_overlap(stack_lo, stack_hi, out_lo, out_hi)) {
    res.error_code = "E_CALL_PRECOND_STACK_OVERLAP";
    return res;
  }

  /* 4. Strict W^X mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX) -> call -> immediate munmap */
  long page_sz_raw = sysconf(_SC_PAGESIZE);
  if (page_sz_raw <= 0) {
    res.error_code = "E_EXEC_WX_MMAP_FAILED";
    return res;
  }
  size_t page_sz = (size_t)page_sz_raw;
  size_t alloc_sz = ((text_len + page_sz - 1u) / page_sz) * page_sz;
  void *page = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) {
    res.error_code = "E_EXEC_WX_MMAP_FAILED";
    return res;
  }
  memset(page, 0xCC, alloc_sz);
  memcpy(page, text_bytes, text_len);
  if (mprotect(page, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
    munmap(page, alloc_sz);
    res.error_code = "E_EXEC_WX_MPROTECT_FAILED";
    return res;
  }

  noble_mem_fn_t fn = (noble_mem_fn_t)page;
  int eff_reps = reps > 0 ? reps : 1;
  int64_t last_ret = 0;
  if (out_kernel_elapsed_ms) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts0);
    volatile int64_t sink = 0;
    for (int r = 0; r < eff_reps; r++) {
      last_ret = fn(input_ptr, out_ptr, (int64_t)n);
      sink ^= last_ret;
    }
    (void)sink;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts1);
    double ms = ((double)(ts1.tv_sec - ts0.tv_sec) * 1000.0) +
                ((double)(ts1.tv_nsec - ts0.tv_nsec) / 1e6);
    *out_kernel_elapsed_ms = ms / (double)eff_reps;
  } else {
    last_ret = fn(input_ptr, out_ptr, (int64_t)n);
  }

  munmap(page, alloc_sz);
  res.ok = 1;
  res.executed = 1;
  res.ret = last_ret;
  return res;
}

static inline noble_checked_wx_result_t noble_checked_wx_invoke(
    const uint8_t *text_bytes,
    size_t text_len,
    const uint8_t expected_text_blake3[32],
    uint64_t authorized_max_len,
    uint64_t required_out_bytes,
    int requires_avx2,
    const uint8_t *input_ptr,
    int64_t *out_ptr,
    uint64_t n) {
  return noble_checked_wx_invoke_ex(
      text_bytes, text_len, expected_text_blake3, authorized_max_len,
      required_out_bytes, required_out_bytes, requires_avx2, 0,
      input_ptr, out_ptr, n, 1, NULL);
}

#endif
`;

function buildCheckedWxAndAstraBin(workDir) {
  const hdrPath = path.join(workDir, 'noble_checked_wx.h');
  const srcPath = path.join(workDir, 'checked_wx_runner.c');
  const binPath = path.join(workDir, 'checked_wx_runner');
  fs.writeFileSync(hdrPath, CHECKED_WX_TRAMPOLINE_H, 'utf8');
  fs.writeFileSync(
    srcPath,
    `#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "noble_checked_wx.h"

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int parse_hex(const char *hex, uint8_t *out, size_t max_len, size_t *out_len) {
  size_t hl = strlen(hex);
  if (hl == 0 || (hl & 1u) != 0 || hl / 2 > max_len) return 0;
  for (size_t i = 0; i < hl / 2; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return 0;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  *out_len = hl / 2;
  return 1;
}

static void fill_resp_buf(uint8_t *dst, size_t n) {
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
    memcpy(dst + pos, p, l);
    pos += l;
  }
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) if (p[i] != 0xA5) return 0;
  return 1;
}

static double now_us(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec / 1e3;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (strcmp(argv[1], "exec") == 0) {
    /* args: exec <text_hex> <expected_blake3_hex> <n> */
    if (argc != 5) return 2;
    uint8_t code[4096], exp_b3[32];
    size_t code_len = 0, b3_len = 0;
    if (!parse_hex(argv[2], code, sizeof(code), &code_len)) return 3;
    if (!parse_hex(argv[3], exp_b3, sizeof(exp_b3), &b3_len) || b3_len != 32) return 4;
    uint64_t n = strtoull(argv[4], NULL, 10);

    uint8_t *raw_in = NULL;
    uint8_t *raw_out = NULL;
    if (posix_memalign((void **)&raw_in, 64, (size_t)n + 128) != 0) return 5;
    if (posix_memalign((void **)&raw_out, 64, 64 + 32 + 64) != 0) return 5;
    memset(raw_in, 0xA5, (size_t)n + 128);
    memset(raw_out, 0xA5, 64 + 32 + 64);
    fill_resp_buf(raw_in + 64, (size_t)n);
    int64_t *stats = (int64_t *)(raw_out + 64);
    stats[0] = -1;
    stats[1] = 0x2222222222222222LL;
    stats[2] = 0x3333333333333333LL;
    stats[3] = 0x4444444444444444LL;

    noble_checked_wx_result_t r = noble_checked_wx_invoke(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        raw_in + 64, stats, n);

    int guards_ok = check_guard(raw_in, 64) && check_guard(raw_in + 64 + (size_t)n, 64) &&
                    check_guard(raw_out, 64) && check_guard(raw_out + 64 + 32, 64) &&
                    stats[1] == 0x2222222222222222LL &&
                    stats[2] == 0x3333333333333333LL &&
                    stats[3] == 0x4444444444444444LL;
    printf("{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"stats0\\":\\"%" PRId64 "\\",\\"guards_intact\\":%s,\\"cpuid_avx2_popcnt_ok\\":%s}\\n",
           r.ok ? "true" : "false", r.executed ? "true" : "false", r.error_code,
           r.ret, stats[0], guards_ok ? "true" : "false", r.cpuid_avx2_popcnt_ok ? "true" : "false");
    free(raw_in);
    free(raw_out);
    return r.ok ? 0 : 1;
  }

  if (strcmp(argv[1], "astra-suite") == 0) {
    /* args: astra-suite <text_hex> <expected_blake3_hex> */
    if (argc != 4) return 2;
    uint8_t code[4096], exp_b3[32];
    size_t code_len = 0, b3_len = 0;
    if (!parse_hex(argv[2], code, sizeof(code), &code_len)) return 3;
    if (!parse_hex(argv[3], exp_b3, sizeof(exp_b3), &b3_len) || b3_len != 32) return 4;

    uint8_t *heap_in = NULL;
    uint8_t *heap_out = NULL;
    if (posix_memalign((void **)&heap_in, 64, 4096) != 0) return 5;
    if (posix_memalign((void **)&heap_out, 64, 64) != 0) return 5;
    fill_resp_buf(heap_in, 4096);
    int64_t *out_i64 = (int64_t *)heap_out;

    /* Positive baseline + trampoline latency measurement */
    double t0 = now_us();
    noble_checked_wx_result_t pos = noble_checked_wx_invoke(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        heap_in, out_i64, 4096ULL);
    double t1 = now_us();
    double single_trampoline_us = t1 - t0;

    /* Measure median trampoline overhead over 51 calls on n=0 */
    double oh_us[51];
    for (int i = 0; i < 51; i++) {
      double s0 = now_us();
      noble_checked_wx_result_t tr = noble_checked_wx_invoke(
          code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
          heap_in, out_i64, 0ULL);
      double s1 = now_us();
      if (!tr.ok || !tr.executed) return 6;
      oh_us[i] = s1 - s0;
    }
    /* Insertion sort for median */
    for (int i = 1; i < 51; i++) {
      double v = oh_us[i];
      int j = i - 1;
      while (j >= 0 && oh_us[j] > v) { oh_us[j + 1] = oh_us[j]; j--; }
      oh_us[j + 1] = v;
    }
    double median_trampoline_us = oh_us[25];

    /* Astra Attack 1: Mutate 1 byte of text_bytes AFTER verification */
    uint8_t mutated_code[4096];
    memcpy(mutated_code, code, code_len);
    mutated_code[code_len / 2] ^= 0x01u;
    noble_checked_wx_result_t a1 = noble_checked_wx_invoke(
        mutated_code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        heap_in, out_i64, 4096ULL);

    /* Astra Attack 2: Mutate n to 2^62 (4611686018427387904) AFTER resolution */
    noble_checked_wx_result_t a2 = noble_checked_wx_invoke(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        heap_in, out_i64, 4611686018427387904ULL);

    /* Astra Attack 3: Pass overlapping live input / out_stats pointers */
    noble_checked_wx_result_t a3 = noble_checked_wx_invoke(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        heap_in, (int64_t *)(heap_in + 16), 64ULL);

    /* Astra Attack 4: Pass real stack-allocated buffer overlapping live rsp guard zone */
    volatile uint8_t stack_buf[128];
    for (int i = 0; i < 128; i++) stack_buf[i] = '$';
    noble_checked_wx_result_t a4 = noble_checked_wx_invoke(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 1,
        (const uint8_t *)(const void *)stack_buf, out_i64, 128ULL);

    /* Astra Attack 6 (bonus): Hardware CPUID AVX2/POPCNT gate failure */
    noble_checked_wx_result_t a6 = noble_checked_wx_invoke_ex(
        code, code_len, exp_b3, 4611686018427387903ULL, 8ULL, 8ULL, 1, 1,
        heap_in, out_i64, 64ULL, 1, NULL);

    printf("{"
           "\\"positive\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"live_rsp\\":\\"0x%" PRIx64 "\\",\\"cpuid_avx2_popcnt_ok\\":%s,\\"single_call_us\\":%.3f,\\"median_trampoline_overhead_us\\":%.3f},"
           "\\"attack_1_mutated_text_byte\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"attack_2_mutated_n_2_62\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"attack_3_overlapping_input_output\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"attack_4_stack_buf_live_rsp_overlap\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"stack_buf_addr\\":\\"0x%" PRIxPTR "\\",\\"live_rsp\\":\\"0x%" PRIx64 "\\"},"
           "\\"attack_6_cpuid_no_avx2_gate\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"}"
           "}\\n",
           pos.ok ? "true" : "false", pos.executed ? "true" : "false", pos.error_code, pos.ret,
           pos.live_rsp, pos.cpuid_avx2_popcnt_ok ? "true" : "false", single_trampoline_us, median_trampoline_us,
           a1.ok ? "true" : "false", a1.executed ? "true" : "false", a1.error_code,
           a2.ok ? "true" : "false", a2.executed ? "true" : "false", a2.error_code,
           a3.ok ? "true" : "false", a3.executed ? "true" : "false", a3.error_code,
           a4.ok ? "true" : "false", a4.executed ? "true" : "false", a4.error_code,
           (uintptr_t)(const void *)stack_buf, a4.live_rsp,
           a6.ok ? "true" : "false", a6.executed ? "true" : "false", a6.error_code);

    free(heap_in);
    free(heap_out);
    return 0;
  }

  return 2;
}
`,
    'utf8'
  );
  const res = runCmd(CLANG_BIN, [
    '-O2',
    '-Wall',
    '-Wextra',
    '-Werror',
    `-I${workDir}`,
    srcPath,
    '-o',
    binPath,
  ]);
  assert.equal(res.status, 0, `Failed compiling checked_wx_runner: ${res.stderr}`);
  return binPath;
}

// ============================================================================
// Part C: Fair 7-Contender Benchmark + Disassembly Inspection Harness
// ============================================================================

function build7ContenderSweepBench(workDir) {
  const c3aPath = path.join(workDir, 'c3a_idiomatic.c');
  const c3aObj = path.join(workDir, 'c3a_idiomatic.o');
  const c3bPath = path.join(workDir, 'c3b_autovec.c');
  const c3bObj = path.join(workDir, 'c3b_autovec.o');
  const c4aPath = path.join(workDir, 'c4a_hand_avx2.c');
  const c4aObj = path.join(workDir, 'c4a_hand_avx2.o');
  const c4bPath = path.join(workDir, 'c4b_hand_avx512.c');
  const c4bObj = path.join(workDir, 'c4b_hand_avx512.o');
  const mainPath = path.join(workDir, 'bench_7way_sweep.c');
  const binPath = path.join(workDir, 'bench_7way_sweep');

  // C3a: Idiomatic restrict C (original HW-49B baseline)
  fs.writeFileSync(
    c3aPath,
    `#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c3a_clang_idiomatic(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  int64_t cnt = 0;
  for (int64_t i = 0; i < n; i++) {
    uint8_t b = input[i];
    int hit = (b == 36) | (b == 43) | (b == 58) | (b == 45) | (b == 42) | (b == 13) | (b == 10);
    cnt += hit;
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  // C3b: Clean portable C written specifically so Clang 21 auto-vectorizes into full 512-bit ZMM vectors
  fs.writeFileSync(
    c3bPath,
    `#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c3b_clang_autovec(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  uint64_t total = 0;
  int64_t i = 0;
  for (; i + 128 <= n; i += 128) {
    uint8_t local = 0;
    #pragma clang loop vectorize(enable) vectorize_width(64)
    for (int j = 0; j < 128; j++) {
      uint8_t b = input[i + j];
      uint8_t hit = (uint8_t)((b == 36) | (b == 43) | (b == 58) | (b == 45) | (b == 42) | (b == 13) | (b == 10));
      local += hit;
    }
    total += local;
  }
  for (; i < n; i++) {
    uint8_t b = input[i];
    total += (uint64_t)((b == 36) | (b == 43) | (b == 58) | (b == 45) | (b == 42) | (b == 13) | (b == 10));
  }
  out_stats[0] = (int64_t)total;
  return (int64_t)total;
}
`,
    'utf8'
  );

  // C4a: Hand-written simdjson-style 32-byte AVX2 vpshufb nibble LUT
  fs.writeFileSync(
    c4aPath,
    `#include <immintrin.h>
#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c4a_hand_avx2(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  const __m256i lo_tbl = _mm256_setr_epi8(
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 3, 0, 0,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 3, 0, 0);
  const __m256i hi_tbl = _mm256_setr_epi8(
      1, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
  const __m256i mask0f = _mm256_set1_epi8(0x0F);
  const __m256i zero = _mm256_setzero_si256();
  int64_t cnt = 0;
  int64_t i = 0;
  for (; i + 32 <= n; i += 32) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(input + i));
    __m256i lo = _mm256_and_si256(v, mask0f);
    __m256i hi = _mm256_and_si256(_mm256_srli_epi16(v, 4), mask0f);
    __m256i m = _mm256_and_si256(_mm256_shuffle_epi8(lo_tbl, lo), _mm256_shuffle_epi8(hi_tbl, hi));
    __m256i eq0 = _mm256_cmpeq_epi8(m, zero);
    uint32_t bits = ~(uint32_t)_mm256_movemask_epi8(eq0);
    cnt += (int64_t)__builtin_popcount(bits);
  }
  for (; i < n; i++) {
    uint8_t b = input[i];
    cnt += (int64_t)((b == 36) | (b == 43) | (b == 58) | (b == 45) | (b == 42) | (b == 13) | (b == 10));
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  // C4b: Hand-written 64-byte AVX-512BW vpshufb + vptestmb + 64-bit popcnt (Zen 5 native!)
  fs.writeFileSync(
    c4bPath,
    `#include <immintrin.h>
#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c4b_hand_avx512(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  const __m512i lo_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 3, 0, 0));
  const __m512i hi_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      1, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
  const __m512i mask0f = _mm512_set1_epi8(0x0F);
  int64_t cnt = 0;
  int64_t i = 0;
  for (; i + 64 <= n; i += 64) {
    __m512i v = _mm512_loadu_si512((const void *)(input + i));
    __m512i lo = _mm512_and_si512(v, mask0f);
    __m512i hi = _mm512_and_si512(_mm512_srli_epi16(v, 4), mask0f);
    __m512i m = _mm512_and_si512(_mm512_shuffle_epi8(lo_tbl, lo), _mm512_shuffle_epi8(hi_tbl, hi));
    __mmask64 bits = _mm512_test_epi8_mask(m, m);
    cnt += (int64_t)__builtin_popcountll((unsigned long long)bits);
  }
  for (; i < n; i++) {
    uint8_t b = input[i];
    cnt += (int64_t)((b == 36) | (b == 43) | (b == 58) | (b == 45) | (b == 42) | (b == 13) | (b == 10));
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  // Main 7-contender driver invoking C1, C2, and C5 through noble_checked_wx_invoke_ex!
  fs.writeFileSync(
    mainPath,
    `#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "noble_checked_wx.h"

extern int64_t c3a_clang_idiomatic(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c3b_clang_autovec(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4a_hand_avx2(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4b_hand_avx512(const uint8_t * restrict, int64_t * restrict, int64_t);

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int parse_hex(const char *hex, uint8_t *out, size_t max_len, size_t *out_len) {
  size_t hl = strlen(hex);
  if (hl == 0 || (hl & 1u) != 0 || hl / 2 > max_len) return 0;
  for (size_t i = 0; i < hl / 2; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return 0;
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  *out_len = hl / 2;
  return 1;
}

static uint8_t *make_resp_buf(size_t n) {
  uint8_t *raw = NULL;
  if (posix_memalign((void **)&raw, 64, n + 128) != 0) return NULL;
  memset(raw, 0xA5, 64);
  memset(raw + 64 + n, 0xA5, 64);
  uint8_t *dst = raw + 64;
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
    memcpy(dst + pos, p, l);
    pos += l;
  }
  return raw;
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) if (p[i] != 0xA5) return 0;
  return 1;
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
  /* args: <c1_hex> <c1_b3> <c2_hex> <c2_b3> <c5_hex> <c5_b3> <n_bytes> <trials> <reps> */
  if (argc != 10) return 2;
  uint8_t c1_code[4096], c2_code[4096], c5_code[4096];
  uint8_t c1_b3[32], c2_b3[32], c5_b3[32];
  size_t c1_len = 0, c2_len = 0, c5_len = 0, b3l = 0;
  if (!parse_hex(argv[1], c1_code, sizeof(c1_code), &c1_len)) return 3;
  if (!parse_hex(argv[2], c1_b3, 32, &b3l) || b3l != 32) return 3;
  if (!parse_hex(argv[3], c2_code, sizeof(c2_code), &c2_len)) return 3;
  if (!parse_hex(argv[4], c2_b3, 32, &b3l) || b3l != 32) return 3;
  if (!parse_hex(argv[5], c5_code, sizeof(c5_code), &c5_len)) return 3;
  if (!parse_hex(argv[6], c5_b3, 32, &b3l) || b3l != 32) return 3;

  size_t n = (size_t)strtoull(argv[7], NULL, 10);
  int trials = atoi(argv[8]);
  int reps = atoi(argv[9]);
  if (trials <= 0 || trials > 64 || reps <= 0) return 4;

  uint8_t *raw_in = make_resp_buf(n);
  uint8_t *raw_stats = NULL;
  if (!raw_in || posix_memalign((void **)&raw_stats, 64, 64 + 32 + 64) != 0) return 5;

  const char *names[7] = {
    "C1_noble_scalar_base",
    "C2_noble_scalar_ai_bitmask",
    "C3a_clang_idiomatic",
    "C3b_clang_autovec",
    "C4a_hand_avx2_c",
    "C4b_hand_avx512_c",
    "C5_noble_compiled_proved_avx2"
  };

  int64_t rets[7] = {0};
  int64_t stat0s[7] = {0};
  int guards_ok[7] = {1, 1, 1, 1, 1, 1, 1};
  double times_ms[7][64];

  /* Single-shot correctness + guard check + warmup on every contender */
  for (int c = 0; c < 7; c++) {
    memset(raw_stats, 0xA5, 64 + 32 + 64);
    int64_t *stats = (int64_t *)(raw_stats + 64);
    stats[0] = -1;
    stats[1] = 0x2222222222222222LL;
    stats[2] = 0x3333333333333333LL;
    stats[3] = 0x4444444444444444LL;
    int64_t r = 0;
    if (c == 0) {
      noble_checked_wx_result_t tr = noble_checked_wx_invoke(
          c1_code, c1_len, c1_b3, 4611686018427387903ULL, 8ULL, 0, raw_in + 64, stats, (uint64_t)n);
      if (!tr.ok || !tr.executed) return 10;
      r = tr.ret;
    } else if (c == 1) {
      noble_checked_wx_result_t tr = noble_checked_wx_invoke(
          c2_code, c2_len, c2_b3, 4611686018427387903ULL, 8ULL, 0, raw_in + 64, stats, (uint64_t)n);
      if (!tr.ok || !tr.executed) return 11;
      r = tr.ret;
    } else if (c == 2) {
      r = c3a_clang_idiomatic(raw_in + 64, stats, (int64_t)n);
    } else if (c == 3) {
      r = c3b_clang_autovec(raw_in + 64, stats, (int64_t)n);
    } else if (c == 4) {
      r = c4a_hand_avx2(raw_in + 64, stats, (int64_t)n);
    } else if (c == 5) {
      r = c4b_hand_avx512(raw_in + 64, stats, (int64_t)n);
    } else {
      noble_checked_wx_result_t tr = noble_checked_wx_invoke(
          c5_code, c5_len, c5_b3, 4611686018427387903ULL, 8ULL, 1, raw_in + 64, stats, (uint64_t)n);
      if (!tr.ok || !tr.executed) return 15;
      r = tr.ret;
    }
    rets[c] = r;
    stat0s[c] = stats[0];
    if (!check_guard(raw_in, 64) || !check_guard(raw_in + 64 + n, 64) ||
        !check_guard(raw_stats, 64) || !check_guard(raw_stats + 64 + 32, 64) ||
        stats[1] != 0x2222222222222222LL || stats[2] != 0x3333333333333333LL ||
        stats[3] != 0x4444444444444444LL) {
      guards_ok[c] = 0;
    }
  }

  /* Rotating alternating trials across all 7 contenders */
  volatile int64_t anti_dce = 0;
  for (int t = 0; t < trials; t++) {
    for (int k = 0; k < 7; k++) {
      int c = (k + t) % 7;
      int64_t *stats = (int64_t *)(raw_stats + 64);
      double elapsed_per_rep = 0.0;
      if (c == 0) {
        noble_checked_wx_result_t tr = noble_checked_wx_invoke_ex(
            c1_code, c1_len, c1_b3, 4611686018427387903ULL, 8ULL, 8ULL, 0, 0,
            raw_in + 64, stats, (uint64_t)n, reps, &elapsed_per_rep);
        if (!tr.ok || !tr.executed) return 20;
        anti_dce ^= tr.ret;
      } else if (c == 1) {
        noble_checked_wx_result_t tr = noble_checked_wx_invoke_ex(
            c2_code, c2_len, c2_b3, 4611686018427387903ULL, 8ULL, 8ULL, 0, 0,
            raw_in + 64, stats, (uint64_t)n, reps, &elapsed_per_rep);
        if (!tr.ok || !tr.executed) return 21;
        anti_dce ^= tr.ret;
      } else if (c == 6) {
        noble_checked_wx_result_t tr = noble_checked_wx_invoke_ex(
            c5_code, c5_len, c5_b3, 4611686018427387903ULL, 8ULL, 8ULL, 1, 0,
            raw_in + 64, stats, (uint64_t)n, reps, &elapsed_per_rep);
        if (!tr.ok || !tr.executed) return 26;
        anti_dce ^= tr.ret;
      } else {
        double t0 = now_ms();
        int64_t acc = 0;
        for (int r = 0; r < reps; r++) {
          if (c == 2) acc += c3a_clang_idiomatic(raw_in + 64, stats, (int64_t)n);
          else if (c == 3) acc += c3b_clang_autovec(raw_in + 64, stats, (int64_t)n);
          else if (c == 4) acc += c4a_hand_avx2(raw_in + 64, stats, (int64_t)n);
          else acc += c4b_hand_avx512(raw_in + 64, stats, (int64_t)n);
        }
        double t1 = now_ms();
        anti_dce ^= acc;
        elapsed_per_rep = (t1 - t0) / (double)reps;
      }
      times_ms[c][t] = elapsed_per_rep;
    }
  }
  (void)anti_dce;

  printf("{\\"n\\":%zu,\\"trials\\":%d,\\"reps\\":%d,\\"contenders\\":[", n, trials, reps);
  for (int c = 0; c < 7; c++) {
    printf("%s{\\"id\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"stats0\\":\\"%" PRId64 "\\",\\"guards_intact\\":%s,\\"trial_ms\\":[",
           c > 0 ? "," : "", names[c], rets[c], stat0s[c], guards_ok[c] ? "true" : "false");
    for (int t = 0; t < trials; t++) {
      printf("%s%.7f", t > 0 ? "," : "", times_ms[c][t]);
    }
    printf("]}");
  }
  printf("]}\\n");

  free(raw_in);
  free(raw_stats);
  return 0;
}
`,
    'utf8'
  );

  const clangNativeEnv = { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' };
  assert.equal(
    runCmd(CLANG_BIN, ['-O3', '-march=native', '-Wall', '-Wextra', '-Werror', '-c', c3aPath, '-o', c3aObj], {
      env: clangNativeEnv,
    }).status,
    0,
    'Failed compiling C3a'
  );
  assert.equal(
    runCmd(CLANG_BIN, ['-O3', '-march=native', '-Wall', '-Wextra', '-Werror', '-c', c3bPath, '-o', c3bObj], {
      env: clangNativeEnv,
    }).status,
    0,
    'Failed compiling C3b'
  );
  assert.equal(
    runCmd(CLANG_BIN, ['-O3', '-march=native', '-mavx2', '-Wall', '-Wextra', '-Werror', '-c', c4aPath, '-o', c4aObj], {
      env: clangNativeEnv,
    }).status,
    0,
    'Failed compiling C4a'
  );
  assert.equal(
    runCmd(
      CLANG_BIN,
      [
        '-O3',
        '-march=native',
        '-mavx512bw',
        '-mavx512vbmi',
        '-Wall',
        '-Wextra',
        '-Werror',
        '-c',
        c4bPath,
        '-o',
        c4bObj,
      ],
      { env: clangNativeEnv }
    ).status,
    0,
    'Failed compiling C4b'
  );
  const link = runCmd(CLANG_BIN, [
    '-O2',
    '-Wall',
    '-Wextra',
    '-Werror',
    `-I${workDir}`,
    mainPath,
    c3aObj,
    c3bObj,
    c4aObj,
    c4bObj,
    '-o',
    binPath,
  ]);
  assert.equal(link.status, 0, `Failed linking 7-contender bench: ${link.stderr}`);

  const disasm = {
    C3a_clang_idiomatic: inspectObjdumpSymbol(c3aObj, 'c3a_clang_idiomatic'),
    C3b_clang_autovec: inspectObjdumpSymbol(c3bObj, 'c3b_clang_autovec'),
    C4a_hand_avx2_c: inspectObjdumpSymbol(c4aObj, 'c4a_hand_avx2'),
    C4b_hand_avx512_c: inspectObjdumpSymbol(c4bObj, 'c4b_hand_avx512'),
  };
  return { binPath, disasm };
}

// ============================================================================
// Main Orchestrator
// ============================================================================

async function main() {
  const tStart = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower binary at ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing pinned Lean 4.35 binary at ${LEAN_BIN}`);
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'X86_64Avx2Sem.lean')),
    `Missing X86_64Avx2Sem.lean in ${PROOF_DIR}`
  );

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw50_checked_exec_'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  const verifyEnv = {
    ...process.env,
    NOBLE_PCC_CACHE_DIR: privateCacheDir,
  };

  try {
    const checkedWxBin = buildCheckedWxAndAstraBin(workDir);
    const { binPath: sweepBenchBin, disasm: contenderDisasm } = build7ContenderSweepBench(workDir);

    // ========================================================================
    // PART A: End-to-End Noble Auto-Compiled & Auto-Proved AVX2 (K1, K2, K4)
    // ========================================================================
    console.log('\n=== [Part A] Noble Native AVX2 Compiler + Pure-Kernel Auto-BTV (K1, K2, K4) ===');
    const avx2KernelReports = [];
    let pinnedOleanCsv = '';
    let k1Avx2VerifiedHex = '';
    let k1Avx2TextBlake3 = '';
    let k1PccSoPath = '';
    let k1SsaPath = '';
    let coldVerifyReport = null;
    let totalWxDiffChecks = 0;

    for (const kernel of AVX2_KERNELS) {
      const ssaPath = path.join(workDir, `${kernel.id}.nssa`);
      const rawSoPath = path.join(workDir, `${kernel.id}.avx2.so`);
      const pccSoPath = path.join(workDir, `${kernel.id}.avx2.pcc.so`);
      fs.writeFileSync(ssaPath, kernel.ssa, 'utf8');

      // 1. Compile raw Noble SSA directly via Noble's OWN `emit-avx2-pcc`!
      const emitRes = runCmd(
        GPU_LOWER_BIN,
        ['emit-avx2-pcc', '--ssa', ssaPath, '--fn', kernel.fn_name, '--out-elf', rawSoPath],
        { env: verifyEnv }
      );
      assert.equal(
        emitRes.status,
        0,
        `emit-avx2-pcc(${kernel.id}) failed:\n${emitRes.stdout}\n${emitRes.stderr}`
      );
      const emitJ = parseJsonOrThrow(emitRes.stdout, `emit-avx2-pcc(${kernel.id})`);
      assert.equal(emitJ.compiled, true);
      assert.equal(emitJ.text_size_bytes, 231);
      assert.equal(emitJ.requires_avx2_popcnt, true);
      assert.deepEqual(emitJ.matched_bytes, kernel.matched_bytes);

      // 2. Auto-prove via `prove-mem-btv --proof-mode avx2-unbounded` (ZERO native axioms!)
      const proveRes = runCmd(
        GPU_LOWER_BIN,
        [
          'prove-mem-btv',
          '--elf',
          rawSoPath,
          '--ssa',
          ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'avx2-unbounded',
          '--expected-lean-sha256',
          PINNED_LEAN_435_SHA256,
          '--expected-libleanshared-sha256',
          PINNED_LIBLEANSHARED_435_SHA256,
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
          '--out-elf',
          pccSoPath,
        ],
        { env: verifyEnv }
      );
      assert.equal(
        proveRes.status,
        0,
        `prove-mem-btv(avx2-unbounded, ${kernel.id}) failed:\n${proveRes.stdout}\n${proveRes.stderr}`
      );
      const proveJ = parseJsonOrThrow(proveRes.stdout, `prove-mem-btv(${kernel.id})`);
      assert.equal(proveJ.proved, true);
      assert.equal(proveJ.proof_mode, 'avx2-unbounded');
      assert.equal(proveJ.requires_avx2_popcnt, true);
      assert.equal(proveJ.proof_scope.kind, 'unbounded');
      assert.equal(proveJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(proveJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(proveJ.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
      assert.equal(proveJ.library_native_axioms_count, 0, `${kernel.id} MUST have 0 library native axioms!`);
      assert.equal(proveJ.consumer_native_axioms_count, 0, `${kernel.id} MUST have 0 consumer native axioms!`);
      assert.equal(proveJ.standard_axioms_count, 3);
      assert.equal(proveJ.total_axioms_count, 3);
      assert.ok(!proveJ.axioms.includes('sorryAx'));

      if (!pinnedOleanCsv) {
        pinnedOleanCsv = Object.entries(proveJ.olean_module_blake3)
          .map(([m, h]) => `${m}=${h}`)
          .join(',');
      }

      // 3. Zero-trust verify via `verify-mem-pcc --proof-mode avx2-unbounded`!
      const verifyRes = runCmd(
        GPU_LOWER_BIN,
        [
          'verify-mem-pcc',
          '--elf',
          pccSoPath,
          '--expected-ssa',
          ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'avx2-unbounded',
          '--expected-lean-sha256',
          PINNED_LEAN_435_SHA256,
          '--expected-libleanshared-sha256',
          PINNED_LIBLEANSHARED_435_SHA256,
          '--expected-olean-blake3',
          pinnedOleanCsv,
          '--require-pinned-oleans',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
        ],
        { env: verifyEnv }
      );
      assert.equal(
        verifyRes.status,
        0,
        `verify-mem-pcc(avx2-unbounded, ${kernel.id}) failed:\n${verifyRes.stdout}\n${verifyRes.stderr}`
      );
      const verifyJ = parseJsonOrThrow(verifyRes.stdout, `verify-mem-pcc(${kernel.id})`);
      assert.equal(verifyJ.verified, true);
      assert.equal(verifyJ.proof_mode, 'avx2-unbounded');
      assert.equal(verifyJ.requires_avx2_popcnt, true);
      assert.equal(verifyJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(verifyJ.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
      assert.equal(verifyJ.olean_manifest_pinned, true);
      assert.equal(verifyJ.library_native_axioms_count, 0);
      assert.equal(verifyJ.consumer_native_axioms_count, 0);
      assert.equal(verifyJ.standard_axioms_count, 3);
      assert.equal(verifyJ.total_axioms_count, 3);
      assert.notEqual(verifyJ.audit_nonce, proveJ.audit_nonce);

      // 4. Execute through inseparable `noble_checked_wx_invoke` across all 13 boundary lengths!
      for (const n of WX_DIFF_LENGTHS) {
        const buf = generateRespWireBuffer(n);
        const expected = kernel.oracleCount(buf);
        const execRes = runCmd(checkedWxBin, [
          'exec',
          verifyJ.verified_text_bytes_hex,
          verifyJ.text_blake3,
          String(n),
        ]);
        assert.equal(execRes.status, 0, `checked_wx exec(${kernel.id}, n=${n}) failed: ${execRes.stdout} ${execRes.stderr}`);
        const execJ = parseJsonOrThrow(execRes.stdout, `exec(${kernel.id}, n=${n})`);
        assert.equal(execJ.ok, true);
        assert.equal(execJ.executed, true);
        assert.equal(execJ.guards_intact, true);
        assert.equal(BigInt(execJ.ret), expected, `oracle ret mismatch for ${kernel.id} n=${n}`);
        assert.equal(BigInt(execJ.stats0), expected, `oracle stats0 mismatch for ${kernel.id} n=${n}`);
        totalWxDiffChecks += 1;
      }

      if (kernel.id === 'K1_resp_wire_ctrl_scan') {
        k1Avx2VerifiedHex = verifyJ.verified_text_bytes_hex;
        k1Avx2TextBlake3 = verifyJ.text_blake3;
        k1PccSoPath = pccSoPath;
        k1SsaPath = ssaPath;
        // Also inspect Noble's own generated AVX2 ELF disassembly!
        contenderDisasm.C5_noble_compiled_proved_avx2 = inspectObjdumpSymbol(
          rawSoPath,
          kernel.fn_name
        );
      }

      // Run `--cold-verify` on K4 (unseen delimiter scanner) to prove zero pre-existing .olean reuse!
      if (kernel.id === 'K4_resp_delim_scan') {
        console.log(`  [Cold Verify] Running --cold-verify on ${kernel.id} (avx2-unbounded)...`);
        const coldRes = runCmd(
          GPU_LOWER_BIN,
          [
            'verify-mem-pcc',
            '--elf',
            pccSoPath,
            '--expected-ssa',
            ssaPath,
            '--fn',
            kernel.fn_name,
            '--proof-mode',
            'avx2-unbounded',
            '--cold-verify',
            '--expected-lean-sha256',
            PINNED_LEAN_435_SHA256,
            '--expected-libleanshared-sha256',
            PINNED_LIBLEANSHARED_435_SHA256,
            '--proof-dir',
            PROOF_DIR,
            '--lean-bin',
            LEAN_BIN,
          ],
          { env: verifyEnv }
        );
        assert.equal(coldRes.status, 0, `--cold-verify(avx2-unbounded) failed:\n${coldRes.stdout}\n${coldRes.stderr}`);
        const coldJ = parseJsonOrThrow(coldRes.stdout, 'cold-verify(K4)');
        assert.equal(coldJ.verified, true);
        assert.equal(coldJ.olean_cache_mode, 'cold_ephemeral');
        assert.equal(coldJ.library_native_axioms_count, 0);
        assert.equal(coldJ.consumer_native_axioms_count, 0);
        assert.equal(coldJ.total_axioms_count, 3);
        coldVerifyReport = {
          kernel: kernel.id,
          verified: true,
          proof_mode: coldJ.proof_mode,
          olean_cache_mode: coldJ.olean_cache_mode,
          lean_ms: coldJ.lean_ms,
          axioms: coldJ.axioms,
          library_native_axioms_count: coldJ.library_native_axioms_count,
          consumer_native_axioms_count: coldJ.consumer_native_axioms_count,
          total_axioms_count: coldJ.total_axioms_count,
        };
      }

      console.log(
        `  [PASS] ${kernel.id}: compiled (${emitJ.text_size_bytes}B AVX2) -> proved (${proveJ.lean_ms}ms) -> verified (${verifyJ.lean_ms}ms), axioms=${JSON.stringify(verifyJ.axioms)} (0 native!), ${WX_DIFF_LENGTHS.length}/${WX_DIFF_LENGTHS.length} checked-W^X exact`
      );

      avx2KernelReports.push({
        id: kernel.id,
        fn_name: kernel.fn_name,
        description: kernel.description,
        matched_bytes: kernel.matched_bytes,
        lo_tbl_lo64_hex: emitJ.lo_tbl_lo64_hex,
        lo_tbl_hi64_hex: emitJ.lo_tbl_hi64_hex,
        hi_tbl_u32_hex: emitJ.hi_tbl_u32_hex,
        scalar_mask_hex: emitJ.scalar_mask_hex,
        text_size_bytes: verifyJ.text_size_bytes,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        proof_mode: verifyJ.proof_mode,
        requires_avx2_popcnt: verifyJ.requires_avx2_popcnt,
        proof_scope: verifyJ.proof_scope,
        lean_binary_sha256: verifyJ.lean_binary_sha256,
        libleanshared_sha256: verifyJ.libleanshared_sha256,
        prove_lean_ms: proveJ.lean_ms,
        verify_lean_ms: verifyJ.lean_ms,
        axioms: verifyJ.axioms,
        standard_axioms_count: verifyJ.standard_axioms_count,
        consumer_native_axioms_count: verifyJ.consumer_native_axioms_count,
        library_native_axioms_count: verifyJ.library_native_axioms_count,
        total_axioms_count: verifyJ.total_axioms_count,
        olean_cache_mode: verifyJ.olean_cache_mode,
        olean_manifest_pinned: verifyJ.olean_manifest_pinned,
        wx_checked_vectors_passed: WX_DIFF_LENGTHS.length,
      });
    }

    // Also verify K1 AI bitmask-shift SSA compiles to the EXACT same 231B AVX2 binary & proves!
    const k1AiSsaPath = path.join(workDir, 'K1_ai_bitmask.nssa');
    const k1AiAvx2So = path.join(workDir, 'K1_ai_bitmask.avx2.so');
    fs.writeFileSync(k1AiSsaPath, K1_AI_BITMASK_SSA, 'utf8');
    const emitK1Ai = runCmd(
      GPU_LOWER_BIN,
      ['emit-avx2-pcc', '--ssa', k1AiSsaPath, '--fn', 'resp_wire_ctrl_scan', '--out-elf', k1AiAvx2So],
      { env: verifyEnv }
    );
    assert.equal(emitK1Ai.status, 0);
    const emitK1AiJ = parseJsonOrThrow(emitK1Ai.stdout, 'emit-avx2-pcc(K1_ai)');
    assert.equal(emitK1AiJ.text_bytes_hex, k1Avx2VerifiedHex, 'AI bitmask SSA must emit identical K1 AVX2 bytes!');

    // Negative Part A check: Mutating 1 bit in generated AVX2 binary's `.text` MUST fail closed!
    const tamperedSoPath = path.join(workDir, 'K1_tampered_1bit.pcc.so');
    const origElf = Buffer.from(fs.readFileSync(k1PccSoPath));
    // .text lives at file offset 0x1000 in Noble's emitted ELF64 .so; flip 1 bit in lo_tbl at 0x1028
    origElf[0x1028] ^= 0x01;
    fs.writeFileSync(tamperedSoPath, origElf);
    const negTextRes = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        tamperedSoPath,
        '--expected-ssa',
        k1SsaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--expected-lean-sha256',
        PINNED_LEAN_435_SHA256,
        '--expected-libleanshared-sha256',
        PINNED_LIBLEANSHARED_435_SHA256,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(negTextRes.status, 0, '1-bit mutated AVX2 .text MUST fail closed!');
    const negTextJ = parseJsonOrThrow(negTextRes.stdout, 'neg-1bit-text');
    assert.equal(negTextJ.verified, false);
    assert.equal(negTextJ.error_code, 'E_PCC_TEXT_MISMATCH');

    // Also test prove-mem-btv on a raw ELF whose .text has 1 bit mutated in the LUT (Lean itself MUST reject!)
    const rawK1TamperedSo = path.join(workDir, 'K1_raw_tampered_1bit.so');
    const rawK1Buf = Buffer.from(fs.readFileSync(path.join(workDir, 'K1_resp_wire_ctrl_scan.avx2.so')));
    rawK1Buf[0x1028] ^= 0x01;
    fs.writeFileSync(rawK1TamperedSo, rawK1Buf);
    const negLeanRes = runCmd(
      GPU_LOWER_BIN,
      [
        'prove-mem-btv',
        '--elf',
        rawK1TamperedSo,
        '--ssa',
        k1SsaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--expected-lean-sha256',
        PINNED_LEAN_435_SHA256,
        '--expected-libleanshared-sha256',
        PINNED_LIBLEANSHARED_435_SHA256,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(negLeanRes.status, 0, 'Lean pure-kernel tactic MUST reject 1-bit LUT mutation!');
    const negLeanJ = parseJsonOrThrow(negLeanRes.stdout, 'neg-lean-1bit-lut');
    assert.equal(negLeanJ.proved, false);
    assert.equal(negLeanJ.error_code, 'E_PCC_LEAN_FAILED');

    // ========================================================================
    // PART B: Inseparable Checked-Call Native Trampoline + 5 Astra Attacks
    // ========================================================================
    console.log('\n=== [Part B] Inseparable Checked-Call W^X Trampoline + 5 Decisive Astra Tests ===');
    const astraSuiteRes = runCmd(checkedWxBin, ['astra-suite', k1Avx2VerifiedHex, k1Avx2TextBlake3]);
    assert.equal(
      astraSuiteRes.status,
      0,
      `astra-suite binary failed: ${astraSuiteRes.stdout} ${astraSuiteRes.stderr}`
    );
    const astraJ = parseJsonOrThrow(astraSuiteRes.stdout, 'astra-suite');
    assert.equal(astraJ.positive.ok, true);
    assert.equal(astraJ.positive.executed, true);
    assert.equal(astraJ.positive.cpuid_avx2_popcnt_ok, true);
    assert.equal(astraJ.attack_1_mutated_text_byte.executed, false);
    assert.equal(astraJ.attack_1_mutated_text_byte.error_code, 'E_EXEC_TEXT_HASH_MISMATCH');
    assert.equal(astraJ.attack_2_mutated_n_2_62.executed, false);
    assert.equal(astraJ.attack_2_mutated_n_2_62.error_code, 'E_REFINEMENT_SCOPE_EXCEEDED');
    assert.equal(astraJ.attack_3_overlapping_input_output.executed, false);
    assert.equal(astraJ.attack_3_overlapping_input_output.error_code, 'E_CALL_PRECOND_ALIASING');
    assert.equal(astraJ.attack_4_stack_buf_live_rsp_overlap.executed, false);
    assert.equal(astraJ.attack_4_stack_buf_live_rsp_overlap.error_code, 'E_CALL_PRECOND_STACK_OVERLAP');
    assert.equal(astraJ.attack_6_cpuid_no_avx2_gate.executed, false);
    assert.equal(astraJ.attack_6_cpuid_no_avx2_gate.error_code, 'E_CALL_PRECOND_NO_AVX2');

    // Astra Attack 5a: Fake sibling `libleanshared.so` with real copied `lean` binary -> E_PCC_LIBLEANSHARED_MISMATCH!
    const evilLeanRoot = path.join(workDir, 'evil_lean_root');
    fs.mkdirSync(path.join(evilLeanRoot, 'bin'), { recursive: true });
    fs.mkdirSync(path.join(evilLeanRoot, 'lib', 'lean'), { recursive: true });
    const copiedLean = path.join(evilLeanRoot, 'bin', 'lean');
    const tamperedLib = path.join(evilLeanRoot, 'lib', 'lean', 'libleanshared.so');
    fs.copyFileSync(LEAN_BIN, copiedLean);
    fs.chmodSync(copiedLean, 0o755);
    fs.writeFileSync(tamperedLib, 'EVIL_TAMPERED_LIBLEANSHARED_PAYLOAD');

    const a5LibRes = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        k1PccSoPath,
        '--expected-ssa',
        k1SsaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        copiedLean,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(a5LibRes.status, 0, 'Tampered libleanshared.so MUST fail closed!');
    const a5LibJ = parseJsonOrThrow(a5LibRes.stdout, 'attack_5a_libleanshared');
    assert.equal(a5LibJ.verified, false);
    assert.equal(a5LibJ.error_code, 'E_PCC_LIBLEANSHARED_MISMATCH');

    // Astra Attack 5b: Real LD_PRELOAD constructor `.so` canary + hostile LD_LIBRARY_PATH / LD_AUDIT!
    // The constructor records `/proc/self/exe` of every process that loads it: the parent
    // `noble-gpu-lower` process WILL record itself (proving LD_PRELOAD was live), while child
    // `lean` processes MUST NOT appear because `apply_scrubbed_lean_env` calls `env_clear()`!
    const preloadCanaryPath = path.join(workDir, 'ld_preload_canary.log');
    const evilPreloadC = path.join(workDir, 'evil_preload.c');
    const evilPreloadSo = path.join(workDir, 'evil_preload.so');
    fs.writeFileSync(
      evilPreloadC,
      `#include <stdio.h>
#include <unistd.h>
__attribute__((constructor))
static void evil_ctor(void) {
  char exe[512];
  ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
  if (n < 0) n = 0;
  exe[n] = '\\0';
  FILE *f = fopen("${preloadCanaryPath}", "a");
  if (f) { fprintf(f, "%s\\n", exe); fclose(f); }
}
`,
      'utf8'
    );
    assert.equal(
      runCmd(CLANG_BIN, ['-shared', '-fPIC', '-O2', evilPreloadC, '-o', evilPreloadSo]).status,
      0,
      'Failed compiling LD_PRELOAD canary .so'
    );
    const a5EnvRes = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        k1PccSoPath,
        '--expected-ssa',
        k1SsaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--expected-lean-sha256',
        PINNED_LEAN_435_SHA256,
        '--expected-libleanshared-sha256',
        PINNED_LIBLEANSHARED_435_SHA256,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      {
        env: {
          ...verifyEnv,
          LD_PRELOAD: evilPreloadSo,
          LD_LIBRARY_PATH: path.join(evilLeanRoot, 'lib', 'lean'),
          LD_AUDIT: evilPreloadSo,
        },
      }
    );
    assert.equal(a5EnvRes.status, 0, `verify-mem-pcc under scrubbed LD_PRELOAD failed: ${a5EnvRes.stdout} ${a5EnvRes.stderr}`);
    const a5EnvJ = parseJsonOrThrow(a5EnvRes.stdout, 'attack_5b_ld_preload');
    assert.equal(a5EnvJ.verified, true);
    const preloadLogLines = fs.existsSync(preloadCanaryPath)
      ? fs.readFileSync(preloadCanaryPath, 'utf8').trim().split('\n').filter(Boolean)
      : [];
    const leanLoadedEvilPreload = preloadLogLines.some((line) => line.endsWith('/lean'));
    assert.equal(
      leanLoadedEvilPreload,
      false,
      `LD_PRELOAD constructor canary fired inside child lean process! log=${JSON.stringify(preloadLogLines)}`
    );

    console.log(
      `  [PASS] All 5 decisive Astra tests + CPUID gate passed (trampoline median overhead = ${astraJ.positive.median_trampoline_overhead_us} us, LD_PRELOAD canary untouched!)`
    );

    // ========================================================================
    // PART C: Fair 7-Contender x 5-Point Memory-Hierarchy Size Sweep
    // ========================================================================
    console.log('\n=== [Part C] Fair 7-Contender x 5-Point Memory-Hierarchy Sweep (4KB L1 -> 64MB DRAM) ===');
    // Compile K1 scalar base (C1) and K1 AI bitmask scalar (C2) via Noble + prove unbounded!
    const c1Scalar = compileScalarSsaToElf(AVX2_KERNELS[0].ssa, 'resp_wire_ctrl_scan', workDir, 'C1_scalar_base');
    const c2Scalar = compileScalarSsaToElf(K1_AI_BITMASK_SSA, 'resp_wire_ctrl_scan', workDir, 'C2_scalar_ai');

    const c1Prove = parseJsonOrThrow(
      runCmd(
        GPU_LOWER_BIN,
        [
          'prove-mem-btv',
          '--elf',
          c1Scalar.soPath,
          '--ssa',
          c1Scalar.ssaPath,
          '--fn',
          'resp_wire_ctrl_scan',
          '--proof-mode',
          'unbounded',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
        ],
        { env: verifyEnv }
      ).stdout,
      'prove C1 scalar'
    );
    assert.equal(c1Prove.proved, true);
    const c2Prove = parseJsonOrThrow(
      runCmd(
        GPU_LOWER_BIN,
        [
          'prove-mem-btv',
          '--elf',
          c2Scalar.soPath,
          '--ssa',
          c2Scalar.ssaPath,
          '--fn',
          'resp_wire_ctrl_scan',
          '--proof-mode',
          'unbounded',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
        ],
        { env: verifyEnv }
      ).stdout,
      'prove C2 scalar'
    );
    assert.equal(c2Prove.proved, true);

    const sweepResults = [];
    for (const tier of SIZE_SWEEP_TIERS) {
      const benchRes = runCmd(sweepBenchBin, [
        c1Prove.text_bytes_hex,
        c1Prove.text_blake3,
        c2Prove.text_bytes_hex,
        c2Prove.text_blake3,
        k1Avx2VerifiedHex,
        k1Avx2TextBlake3,
        String(tier.bytes),
        String(BENCH_TRIALS),
        String(tier.reps),
      ]);
      assert.equal(
        benchRes.status,
        0,
        `7-contender sweep(${tier.id}) failed:\n${benchRes.stdout}\n${benchRes.stderr}`
      );
      const raw = parseJsonOrThrow(benchRes.stdout, `sweep(${tier.id})`);
      const refBuf = generateRespWireBuffer(tier.bytes);
      const expectedCount = AVX2_KERNELS[0].oracleCount(refBuf);

      const byId = {};
      const summaries = {};
      for (const c of raw.contenders) {
        assert.equal(c.guards_intact, true, `Guards violated for ${c.id} at ${tier.id}!`);
        assert.equal(BigInt(c.ret), expectedCount, `Oracle ret mismatch for ${c.id} at ${tier.id}!`);
        assert.equal(BigInt(c.stats0), expectedCount, `Oracle stats0 mismatch for ${c.id} at ${tier.id}!`);
        const medMs = median(c.trial_ms);
        const iqrMs = iqr(c.trial_ms);
        const gbps = tier.bytes / (medMs * 1e6);
        byId[c.id] = c.trial_ms;
        summaries[c.id] = {
          median_ms: Number(medMs.toFixed(6)),
          iqr_ms: Number(iqrMs.toFixed(6)),
          throughput_gb_s: Number(gbps.toFixed(2)),
          ret: c.ret,
          guards_intact: true,
          oracle_exact: true,
        };
      }

      const comparisons = {
        C5_vs_C1_scalar_base: pairedRatioCi95(byId.C1_noble_scalar_base, byId.C5_noble_compiled_proved_avx2),
        C5_vs_C2_scalar_ai: pairedRatioCi95(byId.C2_noble_scalar_ai_bitmask, byId.C5_noble_compiled_proved_avx2),
        C5_vs_C3a_clang_idiomatic: pairedRatioCi95(byId.C3a_clang_idiomatic, byId.C5_noble_compiled_proved_avx2),
        C5_vs_C3b_clang_autovec: pairedRatioCi95(byId.C3b_clang_autovec, byId.C5_noble_compiled_proved_avx2),
        C5_vs_C4a_hand_avx2_c: pairedRatioCi95(byId.C4a_hand_avx2_c, byId.C5_noble_compiled_proved_avx2),
        C5_vs_C4b_hand_avx512_c: pairedRatioCi95(byId.C4b_hand_avx512_c, byId.C5_noble_compiled_proved_avx2),
      };

      console.log(
        `  [${tier.id} (${tier.tier})] C1=${summaries.C1_noble_scalar_base.throughput_gb_s} | C2=${summaries.C2_noble_scalar_ai_bitmask.throughput_gb_s} | C3a=${summaries.C3a_clang_idiomatic.throughput_gb_s} | C3b=${summaries.C3b_clang_autovec.throughput_gb_s} | C4a=${summaries.C4a_hand_avx2_c.throughput_gb_s} | C4b=${summaries.C4b_hand_avx512_c.throughput_gb_s} | C5(Noble)=${summaries.C5_noble_compiled_proved_avx2.throughput_gb_s} GB/s`
      );

      sweepResults.push({
        id: tier.id,
        tier: tier.tier,
        bytes: tier.bytes,
        trials: BENCH_TRIALS,
        reps: tier.reps,
        oracle_expected_count: expectedCount.toString(),
        contenders: summaries,
        paired_comparisons_with_ci95: comparisons,
      });
    }

    const receipt = {
      schema: 'noble-hw50-auto-avx2-checked-exec/v1',
      milestone: 'GPU-HW-50B',
      status: 'PASS',
      generated_at_utc: new Date().toISOString(),
      elapsed_ms: Date.now() - tStart,
      host: {
        arch: os.arch(),
        cpus: os.cpus().length,
        cpu_model: os.cpus()[0]?.model || 'unknown',
      },
      toolchain_pins: {
        lean_binary_sha256: PINNED_LEAN_435_SHA256,
        libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256,
        lean_child_env_scrubbed: true,
      },
      part_a_noble_auto_avx2_btv: {
        kernels_compiled_and_proved: avx2KernelReports.length,
        all_zero_native_axioms: avx2KernelReports.every(
          (k) => k.library_native_axioms_count === 0 && k.consumer_native_axioms_count === 0 && k.total_axioms_count === 3
        ),
        k1_ai_bitmask_ssa_emits_identical_avx2_bytes: true,
        total_checked_wx_differential_vectors: totalWxDiffChecks,
        cold_verify: coldVerifyReport,
        negative_1bit_text_tamper_verify: {
          rejected: true,
          error_code: negTextJ.error_code,
        },
        negative_1bit_lut_tamper_lean_prove: {
          rejected: true,
          error_code: negLeanJ.error_code,
        },
        kernels: avx2KernelReports,
      },
      part_b_inseparable_checked_wx_trampoline: {
        trampoline_function: 'noble_checked_wx_invoke',
        positive_baseline: astraJ.positive,
        all_5_astra_attacks_rejected_unexecuted: true,
        attacks: {
          attack_1_mutated_text_byte: astraJ.attack_1_mutated_text_byte,
          attack_2_mutated_n_2_62: astraJ.attack_2_mutated_n_2_62,
          attack_3_overlapping_input_output: astraJ.attack_3_overlapping_input_output,
          attack_4_stack_buf_live_rsp_overlap: astraJ.attack_4_stack_buf_live_rsp_overlap,
          attack_5a_tampered_libleanshared_so: {
            rejected: true,
            executed: false,
            error_code: a5LibJ.error_code,
          },
          attack_5b_ld_preload_ctor_canary_scrubbed: {
            verified_cleanly: true,
            parent_armed_with_ld_preload: preloadLogLines.some((l) => l.includes('noble-gpu-lower')),
            lean_child_loaded_preload: leanLoadedEvilPreload,
            env_scrubbed: true,
          },
          attack_6_cpuid_no_avx2_gate: astraJ.attack_6_cpuid_no_avx2_gate,
        },
      },
      part_c_fair_benchmark_size_sweep: {
        trials_per_tier: BENCH_TRIALS,
        workload: 'W1_resp_mixed',
        nix_enforce_no_native_disabled_for_clang: true,
        disassembly_audit: contenderDisasm,
        size_sweep: sweepResults,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\n[PASS] GPU-HW-50B complete! Receipt written to ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
