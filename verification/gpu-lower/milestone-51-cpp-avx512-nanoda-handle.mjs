#!/usr/bin/env bun
/**
 * GPU-HW-51B: Pure-Kernel AVX-512BW Full-u8 (0..255) 2nd Schedule
 *             + Independent Rust Lean Kernel Replay (`leanexport` -> `nanoda_bin` + `leanchecker-paranoid`)
 *             + Immutable `/nix/store/` Path Anchoring & Full Sibling Closure Pinning
 *             + Post-`mprotect(RX)` Reusable Opaque Checked Handle (`noble_verified_handle_*`)
 *             + Honest Checked-Handle 4 KB–64 MB Sweep (Median + IQR + 95% CI) on K1 & Full-u8 K5
 *
 * Generates:
 *   verification/gpu-lower/receipts/hw51-cpp-avx512-nanoda-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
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
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LEAN_STORE_DIR = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0';
const LEAN_BIN = process.env.NOBLE_LEAN_BIN || path.join(LEAN_STORE_DIR, 'bin', 'lean');
const LEANEXPORT_BIN = path.join(LEAN_STORE_DIR, 'bin', 'leanexport');

const PINNED_LEAN_435_SHA256 =
  'f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c';
const PINNED_LIBLEANSHARED_435_SHA256 =
  'efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4';
const PINNED_LIBINIT_SHARED_435_SHA256 =
  '7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350';
const PINNED_LEANEXPORT_435_SHA256 =
  'beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f';
const PINNED_NANODA_435_SHA256 =
  '42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770';
const PINNED_LEANCHECKER_PARANOID_435_SHA256 =
  'ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea';

const EXACT_MAX_ADMISSIBLE_LEN_STR = '4611686018427387903'; // 2^62 - 1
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
  'hw51-cpp-avx512-nanoda-receipt.json'
);

// ============================================================================
// 4 Byte-Class Scanners: K1, K2, K4 + Full-u8 K5 (bytes >= 64 AND >= 128!)
// ============================================================================

const AVX512_KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    matched_bytes: [10, 13, 36, 42, 43, 45, 58],
    workload: 'resp',
    description: '7-byte RESP wire structural classifier (`$`, `+`, `:`, `-`, `*`, CR, LF)',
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
    workload: 'resp',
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
    workload: 'resp',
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
  {
    id: 'K5_utf8_high_ascii_scan',
    fn_name: 'utf8_high_ascii_scan',
    matched_bytes: [36, 65, 90, 126, 194, 240, 255],
    workload: 'utf8',
    description:
      '7-byte full-u8 (0..255) UTF-8 lead + high-ASCII scanner (`$`, `A`, `Z`, `~`, 0xC2, 0xF0, 0xFF)',
    ssa: `fn utf8_high_ascii_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 65
    %c2 = i64.eq %b, 90
    %c3 = i64.eq %b, 126
    %c4 = i64.eq %b, 194
    %c5 = i64.eq %b, 240
    %c6 = i64.eq %b, 255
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
        if (b === 36 || b === 65 || b === 90 || b === 126 || b === 194 || b === 240 || b === 255) {
          c += 1n;
        }
      }
      return c;
    },
  },
];

// ============================================================================
// Utilities & Statistical Dispersion Helpers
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

function generateUtf8FullU8Buffer(len) {
  const buf = Buffer.alloc(len);
  const pats = [
    Buffer.from([0x24, 0x41, 0x5a, 0x7e, 0xc2, 0xa9, 0xf0, 0x9f, 0x98, 0x80, 0xff]),
    Buffer.from([0x00, 0x40, 0x5b, 0x7f, 0x80, 0xc3, 0xa9, 0xf1, 0x80, 0xfe, 0x61]),
    Buffer.from('AZ~hello$world'),
    Buffer.from([0xc2, 0xb5, 0xf0, 0x90, 0x80, 0x80, 0xff, 0xfe, 0x7e, 0x41, 0x5a, 0x20]),
    Buffer.from([0x10, 0x20, 0x30, 0x42, 0x59, 0x7d, 0x90, 0xa0, 0xb0, 0xd0, 0xe0, 0xef]),
    Buffer.from([0x24, 0x39, 0x41, 0x62, 0x5a, 0x7e, 0xc2, 0x80, 0xf0, 0x9f, 0xff, 0x0a]),
  ];
  let pos = 0;
  let rng = 0x87654321 >>> 0;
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

function summarizeTrials(trialMs, bytes) {
  const s = sortedCopy(trialMs);
  const n = s.length;
  const med = median(s);
  const p25 = s[Math.floor(n * 0.25)];
  const p75 = s[Math.floor(n * 0.75)];
  const iqrVal = p75 - p25;
  const mean = s.reduce((a, b) => a + b, 0) / n;
  const variance = s.reduce((acc, x) => acc + (x - mean) * (x - mean), 0) / (n - 1);
  const se = Math.sqrt(variance / n);
  const ciLo = Math.max(1e-9, mean - T_CRIT_95_DF20 * se);
  const ciHi = mean + T_CRIT_95_DF20 * se;
  const gbPerSec = (ms) => Number(((bytes / 1e9) / (ms / 1e3)).toFixed(2));
  return {
    median_ms: Number(med.toFixed(6)),
    p25_ms: Number(p25.toFixed(6)),
    p75_ms: Number(p75.toFixed(6)),
    iqr_ms: Number(iqrVal.toFixed(6)),
    mean_ms: Number(mean.toFixed(6)),
    ci95_ms: [Number(ciLo.toFixed(6)), Number(ciHi.toFixed(6))],
    throughput_gb_s: gbPerSec(med),
    throughput_iqr_gb_s: [gbPerSec(p75), gbPerSec(p25)],
    throughput_ci95_gb_s: [gbPerSec(ciHi), gbPerSec(ciLo)],
  };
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
  const kmovCount = countRe(/\bkmov[dq]\b/);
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
    kmov_instrs: kmovCount,
    popcnt_instrs: popcntCount,
    vmovdqu_instrs: vmovdquCount,
    disassembly_excerpt: lines.slice(0, 34),
  };
}

// ============================================================================
// Part B: Post-`mprotect(RX)` Opaque Reusable Checked Handle Header (C11)
// ============================================================================

const NOBLE_VERIFIED_HANDLE_H = `#ifndef NOBLE_VERIFIED_HANDLE_H
#define NOBLE_VERIFIED_HANDLE_H

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define NOBLE_ISA_SCALAR   0u
#define NOBLE_ISA_AVX2     1u
#define NOBLE_ISA_AVX512BW 2u

#define NOBLE_HANDLE_MAGIC 0x4E424C4857353156ULL

/* ---- Self-contained spec-exact BLAKE3 (domain-separated "noble-pcc-text/v1\\0") ---- */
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

static void noble_pcc_text_blake3(const uint8_t *rx_bytes, size_t len, uint8_t out32[32]) {
  static const char PCC_DOM[] = "noble-pcc-text/v1";
  const size_t dom_len = sizeof(PCC_DOM); /* includes trailing '\\0' separator */
  uint8_t dom_buf[4096 + sizeof(PCC_DOM)];
  memcpy(dom_buf, PCC_DOM, dom_len);
  memcpy(dom_buf + dom_len, rx_bytes, len);
  noble_blake3_hash(dom_buf, dom_len + len, out32);
}

/* ---- Live Hardware CPUID + XGETBV(0) ISA Gates ---- */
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
  if ((xcr0_lo & 0x06u) != 0x06u) return 0; /* XMM + YMM */
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(7), "c"(0));
  return (ebx & (1u << 5)) != 0; /* AVX2 */
}

static int noble_host_has_avx512bw_popcnt(void) {
  uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(0), "c"(0));
  if (eax < 7u) return 0;
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(1), "c"(0));
  if ((ecx & (1u << 23)) == 0) return 0; /* POPCNT */
  if ((ecx & (1u << 27)) == 0) return 0; /* OSXSAVE */
  if ((ecx & (1u << 28)) == 0) return 0; /* AVX */
  uint32_t xcr0_lo = 0, xcr0_hi = 0;
  __asm__ volatile("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
  /* XMM (bit 1), YMM (bit 2), opmask k0-k7 (bit 5), ZMM_Hi256 (bit 6), Hi16_ZMM (bit 7) */
  if ((xcr0_lo & 0xE6u) != 0xE6u) return 0;
  __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(7), "c"(0));
  return ((ebx & (1u << 16)) != 0) && ((ebx & (1u << 30)) != 0); /* AVX512F + AVX512BW */
}

static inline int noble_ranges_overlap(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
  if (a_lo == a_hi || b_lo == b_hi) return 0;
  return a_lo < b_hi && b_lo < a_hi;
}

typedef int64_t (*noble_mem_fn_t)(const uint8_t *, int64_t *, int64_t);

/* Opaque handle owning a finalized read-only RX mapping verified POST-mprotect(RX)! */
typedef struct noble_verified_handle_s {
  uint64_t magic;
  void *rx_page;
  size_t alloc_sz;
  size_t text_len;
  uint8_t verified_text_blake3[32];
  uint8_t stmt_blake3[32];
  uint64_t max_admissible_len;
  uint64_t required_out_bytes;
  uint32_t isa_flags;
} noble_verified_handle_t;

typedef struct {
  int ok;
  int executed;
  const char *error_code;
  int64_t ret;
  uint64_t live_rsp;
  int cpuid_ok;
} noble_handle_result_t;

/*
 * POST-mprotect(RX) OPAQUE REUSABLE CHECKED HANDLE CREATION (GPU-HW-51B):
 *   1. Checks live CPUID + XGETBV(0) for required ISA (AVX2+POPCNT or AVX512F+AVX512BW+POPCNT+ZMM)
 *   2. mmap(RW) private page -> INT3-fill -> memcpy(.text) -> mprotect(RX) FIRST!
 *   3. Computes BLAKE3("noble-pcc-text/v1\\0" || rx_page[0..text_len]) DIRECTLY ON THE FINALIZED
 *      READ-ONLY RX MAPPING (ZERO double-fetch / TOCTOU window possible!).
 *   4. On hash mismatch, immediately munmap(rx_page) and fails closed (E_EXEC_TEXT_HASH_MISMATCH).
 *   5. Returns opaque noble_verified_handle_t* reusable across calls until destroy!
 */
__attribute__((noinline))
static noble_handle_result_t noble_verified_handle_create(
    const uint8_t *text_bytes,
    size_t text_len,
    const uint8_t expected_text_blake3[32],
    const uint8_t stmt_blake3[32],
    uint64_t max_admissible_len,
    uint64_t required_out_bytes,
    uint32_t isa_flags,
    int simulate_missing_isa,
    noble_verified_handle_t **out_handle) {
  noble_handle_result_t res;
  memset(&res, 0, sizeof(res));
  res.error_code = "OK";
  if (out_handle) *out_handle = NULL;

  /* 1. Live CPUID + XGETBV ISA gate */
  if (isa_flags == NOBLE_ISA_AVX512BW) {
    int ok = simulate_missing_isa ? 0 : noble_host_has_avx512bw_popcnt();
    res.cpuid_ok = ok;
    if (!ok) {
      res.error_code = "E_CALL_PRECOND_NO_AVX512BW";
      return res;
    }
  } else if (isa_flags == NOBLE_ISA_AVX2) {
    int ok = simulate_missing_isa ? 0 : noble_host_has_avx2_popcnt();
    res.cpuid_ok = ok;
    if (!ok) {
      res.error_code = "E_CALL_PRECOND_NO_AVX2";
      return res;
    }
  } else {
    res.cpuid_ok = 1;
  }

  if (!text_bytes || text_len == 0 || text_len > 4096 || !expected_text_blake3 || !out_handle) {
    res.error_code = "E_EXEC_TEXT_HASH_MISMATCH";
    return res;
  }

  /* 2. Strict W^X mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX) FIRST */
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

  /* 3. POST-RX HASH: compute BLAKE3 directly on the finalized read-only RX mapping! */
  uint8_t post_rx_blake3[32];
  noble_pcc_text_blake3((const uint8_t *)page, text_len, post_rx_blake3);
  uint8_t diff = 0;
  for (int i = 0; i < 32; i++) diff |= (uint8_t)(post_rx_blake3[i] ^ expected_text_blake3[i]);
  if (diff != 0) {
    munmap(page, alloc_sz);
    res.error_code = "E_EXEC_TEXT_HASH_MISMATCH";
    return res;
  }

  noble_verified_handle_t *h = (noble_verified_handle_t *)calloc(1, sizeof(noble_verified_handle_t));
  if (!h) {
    munmap(page, alloc_sz);
    res.error_code = "E_EXEC_HANDLE_OOM";
    return res;
  }
  h->magic = NOBLE_HANDLE_MAGIC;
  h->rx_page = page;
  h->alloc_sz = alloc_sz;
  h->text_len = text_len;
  memcpy(h->verified_text_blake3, post_rx_blake3, 32);
  if (stmt_blake3) memcpy(h->stmt_blake3, stmt_blake3, 32);
  h->max_admissible_len = max_admissible_len;
  h->required_out_bytes = required_out_bytes;
  h->isa_flags = isa_flags;

  *out_handle = h;
  res.ok = 1;
  return res;
}

/*
 * CHECKED HANDLE INVOKE (fast ~10-30 ns per call; ZERO mmap/mprotect/hash per call!):
 * Checks live hardware rsp, exact u64 n <= max_admissible_len, out_bytes >= required_out_bytes,
 * noWrap, disjoint(input, out_stats), and disjoint(live_stack_64KB, input/out_stats), then
 * calls handle->rx_page directly!
 */
__attribute__((noinline))
static noble_handle_result_t noble_verified_handle_invoke(
    const noble_verified_handle_t *h,
    const uint8_t *input_ptr,
    int64_t *out_ptr,
    uint64_t out_bytes,
    uint64_t n) {
  noble_handle_result_t res;
  res.ok = 0;
  res.executed = 0;
  res.error_code = "OK";
  res.ret = 0;
  res.live_rsp = 0;
  res.cpuid_ok = 1;

  if (!h || h->magic != NOBLE_HANDLE_MAGIC || !h->rx_page) {
    res.error_code = "E_EXEC_INVALID_HANDLE";
    return res;
  }

  uint64_t live_rsp = 0;
  __asm__ volatile("mov %%rsp, %0" : "=r"(live_rsp));
  res.live_rsp = live_rsp;

  if (n > h->max_admissible_len) {
    res.error_code = "E_REFINEMENT_SCOPE_EXCEEDED";
    return res;
  }
  if (out_bytes < h->required_out_bytes) {
    res.error_code = "E_CALL_PRECOND_OUT_BYTES";
    return res;
  }

  const uint64_t STACK_GUARD = 65536ULL;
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

  noble_mem_fn_t fn = (noble_mem_fn_t)h->rx_page;
  res.ret = fn(input_ptr, out_ptr, (int64_t)n);
  res.ok = 1;
  res.executed = 1;
  return res;
}

static void noble_verified_handle_destroy(noble_verified_handle_t *h) {
  if (!h) return;
  h->magic = 0;
  if (h->rx_page) {
    munmap(h->rx_page, h->alloc_sz);
    h->rx_page = NULL;
  }
  free(h);
}

#endif
`;

function buildHandleRunnerBin(workDir) {
  const hdrPath = path.join(workDir, 'noble_verified_handle.h');
  const srcPath = path.join(workDir, 'handle_runner.c');
  const binPath = path.join(workDir, 'handle_runner');
  fs.writeFileSync(hdrPath, NOBLE_VERIFIED_HANDLE_H, 'utf8');
  fs.writeFileSync(
    srcPath,
    `#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "noble_verified_handle.h"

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

static void fill_utf8_buf(uint8_t *dst, size_t n) {
  static const uint8_t p0[] = {0x24, 0x41, 0x5a, 0x7e, 0xc2, 0xa9, 0xf0, 0x9f, 0x98, 0x80, 0xff};
  static const uint8_t p1[] = {0x00, 0x40, 0x5b, 0x7f, 0x80, 0xc3, 0xa9, 0xf1, 0x80, 0xfe, 0x61};
  static const uint8_t p2[] = "AZ~hello$world";
  static const uint8_t p3[] = {0xc2, 0xb5, 0xf0, 0x90, 0x80, 0x80, 0xff, 0xfe, 0x7e, 0x41, 0x5a, 0x20};
  static const uint8_t p4[] = {0x10, 0x20, 0x30, 0x42, 0x59, 0x7d, 0x90, 0xa0, 0xb0, 0xd0, 0xe0, 0xef};
  static const uint8_t p5[] = {0x24, 0x39, 0x41, 0x62, 0x5a, 0x7e, 0xc2, 0x80, 0xf0, 0x9f, 0xff, 0x0a};
  const uint8_t *pats[6] = {p0, p1, p2, p3, p4, p5};
  const size_t lens[6] = {sizeof(p0), sizeof(p1), sizeof(p2) - 1, sizeof(p3), sizeof(p4), sizeof(p5)};
  size_t pos = 0;
  uint32_t rng = 0x87654321u;
  while (pos < n) {
    rng = rng * 1664525u + 1013904223u;
    size_t idx = (rng >> 24) % 6;
    size_t l = lens[idx];
    if (pos + l > n) l = n - pos;
    memcpy(dst + pos, pats[idx], l);
    pos += l;
  }
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) if (p[i] != 0xA5) return 0;
  return 1;
}

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (strcmp(argv[1], "exec") == 0) {
    /* args: exec <text_hex> <expected_blake3_hex> <stmt_blake3_hex> <isa_flags> <workload:resp|utf8> <n> */
    if (argc != 8) return 2;
    uint8_t code[4096], exp_b3[32], stmt_b3[32];
    size_t code_len = 0, b3_len = 0, st_len = 0;
    if (!parse_hex(argv[2], code, sizeof(code), &code_len)) return 3;
    if (!parse_hex(argv[3], exp_b3, sizeof(exp_b3), &b3_len) || b3_len != 32) return 4;
    if (!parse_hex(argv[4], stmt_b3, sizeof(stmt_b3), &st_len) || st_len != 32) return 4;
    uint32_t isa_flags = (uint32_t)strtoul(argv[5], NULL, 10);
    int is_utf8 = strcmp(argv[6], "utf8") == 0;
    uint64_t n = strtoull(argv[7], NULL, 10);

    uint8_t *raw_in = NULL;
    uint8_t *raw_out = NULL;
    if (posix_memalign((void **)&raw_in, 64, (size_t)n + 128) != 0) return 5;
    if (posix_memalign((void **)&raw_out, 64, 64 + 32 + 64) != 0) return 5;
    memset(raw_in, 0xA5, (size_t)n + 128);
    memset(raw_out, 0xA5, 64 + 32 + 64);
    if (is_utf8) fill_utf8_buf(raw_in + 64, (size_t)n);
    else fill_resp_buf(raw_in + 64, (size_t)n);
    int64_t *stats = (int64_t *)(raw_out + 64);
    stats[0] = -1;
    stats[1] = 0x2222222222222222LL;
    stats[2] = 0x3333333333333333LL;
    stats[3] = 0x4444444444444444LL;

    noble_verified_handle_t *h = NULL;
    noble_handle_result_t cr = noble_verified_handle_create(
        code, code_len, exp_b3, stmt_b3, 4611686018427387903ULL, 8ULL, isa_flags, 0, &h);
    if (!cr.ok || !h) {
      printf("{\\"ok\\":false,\\"executed\\":false,\\"error_code\\":\\"%s\\"}\\n", cr.error_code);
      free(raw_in);
      free(raw_out);
      return 1;
    }

    noble_handle_result_t r = noble_verified_handle_invoke(h, raw_in + 64, stats, 8ULL, n);
    noble_verified_handle_destroy(h);

    int guards_ok = check_guard(raw_in, 64) && check_guard(raw_in + 64 + (size_t)n, 64) &&
                    check_guard(raw_out, 64) && check_guard(raw_out + 64 + 32, 64) &&
                    stats[1] == 0x2222222222222222LL &&
                    stats[2] == 0x3333333333333333LL &&
                    stats[3] == 0x4444444444444444LL;
    printf("{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"stats0\\":\\"%" PRId64 "\\",\\"guards_intact\\":%s,\\"cpuid_ok\\":%s}\\n",
           r.ok ? "true" : "false", r.executed ? "true" : "false", r.error_code,
           r.ret, stats[0], guards_ok ? "true" : "false", cr.cpuid_ok ? "true" : "false");
    free(raw_in);
    free(raw_out);
    return r.ok ? 0 : 1;
  }

  if (strcmp(argv[1], "redteam-suite") == 0) {
    /* args: redteam-suite <avx512_hex> <avx512_b3> <stmt_b3> */
    if (argc != 5) return 2;
    uint8_t code[4096], exp_b3[32], stmt_b3[32];
    size_t code_len = 0, b3_len = 0, st_len = 0;
    if (!parse_hex(argv[2], code, sizeof(code), &code_len)) return 3;
    if (!parse_hex(argv[3], exp_b3, sizeof(exp_b3), &b3_len) || b3_len != 32) return 4;
    if (!parse_hex(argv[4], stmt_b3, sizeof(stmt_b3), &st_len) || st_len != 32) return 4;

    uint8_t *heap_in = NULL;
    uint8_t *heap_out = NULL;
    if (posix_memalign((void **)&heap_in, 64, 4096) != 0) return 5;
    if (posix_memalign((void **)&heap_out, 64, 64) != 0) return 5;
    fill_utf8_buf(heap_in, 4096);
    int64_t *out_i64 = (int64_t *)heap_out;

    /* Create handle ONCE (post-mprotect(RX) BLAKE3 verified!) and measure create latency */
    double c0 = now_ns();
    noble_verified_handle_t *h = NULL;
    noble_handle_result_t cr = noble_verified_handle_create(
        code, code_len, exp_b3, stmt_b3, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX512BW, 0, &h);
    double c1 = now_ns();
    if (!cr.ok || !h) return 6;
    double create_us = (c1 - c0) / 1000.0;

    noble_handle_result_t pos = noble_verified_handle_invoke(h, heap_in, out_i64, 8ULL, 4096ULL);
    if (!pos.ok || !pos.executed) return 7;

    /* Measure per-call handle_invoke overhead on n=0 (21 batches x 1000 calls) */
    double batch_ns[21];
    volatile int64_t sink = 0;
    for (int t = 0; t < 21; t++) {
      double s0 = now_ns();
      for (int r = 0; r < 1000; r++) {
        noble_handle_result_t ir = noble_verified_handle_invoke(h, heap_in, out_i64, 8ULL, 0ULL);
        if (!ir.ok || !ir.executed) return 8;
        sink ^= ir.ret;
      }
      double s1 = now_ns();
      batch_ns[t] = (s1 - s0) / 1000.0;
    }
    (void)sink;
    for (int i = 1; i < 21; i++) {
      double v = batch_ns[i];
      int j = i - 1;
      while (j >= 0 && batch_ns[j] > v) { batch_ns[j + 1] = batch_ns[j]; j--; }
      batch_ns[j + 1] = v;
    }
    double median_invoke_ns = batch_ns[10];
    double iqr_invoke_ns = batch_ns[15] - batch_ns[5];

    /* Control 3: Post-RX hash mismatch (1-bit flipped before create) -> E_EXEC_TEXT_HASH_MISMATCH */
    uint8_t mutated_code[4096];
    memcpy(mutated_code, code, code_len);
    mutated_code[code_len / 2] ^= 0x01u;
    noble_verified_handle_t *bad_h = NULL;
    noble_handle_result_t ctrl3 = noble_verified_handle_create(
        mutated_code, code_len, exp_b3, stmt_b3, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX512BW, 0, &bad_h);

    /* Control 4: Mutated n = 2^62 on handle_invoke -> E_REFINEMENT_SCOPE_EXCEEDED */
    noble_handle_result_t ctrl4 = noble_verified_handle_invoke(
        h, heap_in, out_i64, 8ULL, 4611686018427387904ULL);

    /* Control 5: Overlapping live input/out_stats on handle_invoke -> E_CALL_PRECOND_ALIASING */
    noble_handle_result_t ctrl5 = noble_verified_handle_invoke(
        h, heap_in, (int64_t *)(heap_in + 16), 8ULL, 64ULL);

    /* Control 6: Real stack buffer overlapping live rsp on handle_invoke -> E_CALL_PRECOND_STACK_OVERLAP */
    volatile uint8_t stack_buf[128];
    for (int i = 0; i < 128; i++) stack_buf[i] = '$';
    noble_handle_result_t ctrl6 = noble_verified_handle_invoke(
        h, (const uint8_t *)(const void *)stack_buf, out_i64, 8ULL, 128ULL);

    /* Bonus Control: CPUID AVX-512BW missing gate -> E_CALL_PRECOND_NO_AVX512BW */
    noble_verified_handle_t *no_isa_h = NULL;
    noble_handle_result_t ctrl_isa = noble_verified_handle_create(
        code, code_len, exp_b3, stmt_b3, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX512BW, 1, &no_isa_h);

    noble_verified_handle_destroy(h);

    printf("{"
           "\\"positive\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"live_rsp\\":\\"0x%" PRIx64 "\\",\\"cpuid_avx512bw_ok\\":%s,\\"handle_create_us\\":%.3f,\\"median_invoke_overhead_ns\\":%.2f,\\"iqr_invoke_overhead_ns\\":%.2f},"
           "\\"control_3_post_rx_hash_mismatch\\":{\\"ok\\":%s,\\"executed\\":%s,\\"handle_null\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"control_4_mutated_n_2_62\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"control_5_overlapping_input_output\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\"},"
           "\\"control_6_stack_buf_live_rsp_overlap\\":{\\"ok\\":%s,\\"executed\\":%s,\\"error_code\\":\\"%s\\",\\"stack_buf_addr\\":\\"0x%" PRIxPTR "\\",\\"live_rsp\\":\\"0x%" PRIx64 "\\"},"
           "\\"bonus_cpuid_no_avx512bw\\":{\\"ok\\":%s,\\"executed\\":%s,\\"handle_null\\":%s,\\"error_code\\":\\"%s\\"}"
           "}\\n",
           pos.ok ? "true" : "false", pos.executed ? "true" : "false", pos.error_code, pos.ret,
           pos.live_rsp, cr.cpuid_ok ? "true" : "false", create_us, median_invoke_ns, iqr_invoke_ns,
           ctrl3.ok ? "true" : "false", ctrl3.executed ? "true" : "false", bad_h == NULL ? "true" : "false", ctrl3.error_code,
           ctrl4.ok ? "true" : "false", ctrl4.executed ? "true" : "false", ctrl4.error_code,
           ctrl5.ok ? "true" : "false", ctrl5.executed ? "true" : "false", ctrl5.error_code,
           ctrl6.ok ? "true" : "false", ctrl6.executed ? "true" : "false", ctrl6.error_code,
           (uintptr_t)(const void *)stack_buf, ctrl6.live_rsp,
           ctrl_isa.ok ? "true" : "false", ctrl_isa.executed ? "true" : "false", no_isa_h == NULL ? "true" : "false", ctrl_isa.error_code);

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
  assert.equal(res.status, 0, `Failed compiling handle_runner: ${res.stderr}`);
  return binPath;
}

// ============================================================================
// Part C: Honest Checked-Handle Benchmark Harness (K1 & Full-u8 K5)
// ============================================================================

function buildCheckedHandleSweepBench(workDir) {
  const c3aK1Path = path.join(workDir, 'c3a_k1.c');
  const c3aK1Obj = path.join(workDir, 'c3a_k1.o');
  const c3bK1Path = path.join(workDir, 'c3b_k1.c');
  const c3bK1Obj = path.join(workDir, 'c3b_k1.o');
  const c4aK1Path = path.join(workDir, 'c4a_k1.c');
  const c4aK1Obj = path.join(workDir, 'c4a_k1.o');
  const c4aK1OldObj = path.join(workDir, 'c4a_k1_hw50_old.o');
  const c4aK1OldPath = path.join(workDir, 'c4a_k1_hw50_old.c');
  const c4bK1Path = path.join(workDir, 'c4b_k1.c');
  const c4bK1Obj = path.join(workDir, 'c4b_k1.o');

  const c3aK5Path = path.join(workDir, 'c3a_k5.c');
  const c3aK5Obj = path.join(workDir, 'c3a_k5.o');
  const c3bK5Path = path.join(workDir, 'c3b_k5.c');
  const c3bK5Obj = path.join(workDir, 'c3b_k5.o');
  const c4aK5Path = path.join(workDir, 'c4a_k5.c');
  const c4aK5Obj = path.join(workDir, 'c4a_k5.o');
  const c4bK5Path = path.join(workDir, 'c4b_k5.c');
  const c4bK5Obj = path.join(workDir, 'c4b_k5.o');

  const mainPath = path.join(workDir, 'bench_hw51_sweep.c');
  const binPath = path.join(workDir, 'bench_hw51_sweep');

  // --- K1 Contenders ---
  fs.writeFileSync(
    c3aK1Path,
    `#include <stdint.h>
__attribute__((noinline))
int64_t c3a_k1(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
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

  fs.writeFileSync(
    c3bK1Path,
    `#include <stdint.h>
__attribute__((noinline))
int64_t c3b_k1(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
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

  // Non-strawman C4a: clean loop bound `end = n & ~31LL` compiled with `-mno-avx512f` so Clang
  // emits pure AVX2 (`vpcmpeqb` + `vpmovmskb` + `not` + `popcnt`, ~79 GB/s) instead of regressing
  // to EVEX `vptestmb + kmovd` + 4-instruction IV stall (~49 GB/s)!
  fs.writeFileSync(
    c4aK1Path,
    `#include <immintrin.h>
#include <stdint.h>
__attribute__((noinline))
int64_t c4a_k1(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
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
  int64_t end = n & ~31LL;
  for (; i < end; i += 32) {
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

  // Old HW-50 C4a for disassembly audit explanation only (compiled with -march=native -mavx2)
  fs.writeFileSync(
    c4aK1OldPath,
    `#include <immintrin.h>
#include <stdint.h>
__attribute__((noinline))
int64_t c4a_k1_hw50_old(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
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

  // Non-strawman C4b: clean `end = n & ~63LL` hand AVX-512BW 64B/iter
  fs.writeFileSync(
    c4bK1Path,
    `#include <immintrin.h>
#include <stdint.h>
__attribute__((noinline))
int64_t c4b_k1(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  const __m512i lo_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 7, 2, 0, 3, 0, 0));
  const __m512i hi_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      1, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
  const __m512i mask0f = _mm512_set1_epi8(0x0F);
  int64_t cnt = 0;
  int64_t i = 0;
  int64_t end = n & ~63LL;
  for (; i < end; i += 64) {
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

  // --- Full-u8 K5 ({36, 65, 90, 126, 194, 240, 255}) Contenders ---
  // High nibbles: {2->0x01, 4->0x02, 5->0x04, 7->0x08, 12->0x10, 15->0x20}
  // lo_tbl: [0]=0x20(240), [1]=0x02(65), [2]=0x10(194), [4]=0x01(36), [10]=0x04(90), [14]=0x08(126), [15]=0x20(255)
  fs.writeFileSync(
    c3aK5Path,
    `#include <stdint.h>
__attribute__((noinline))
int64_t c3a_k5(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  int64_t cnt = 0;
  for (int64_t i = 0; i < n; i++) {
    uint8_t b = input[i];
    int hit = (b == 36) | (b == 65) | (b == 90) | (b == 126) | (b == 194) | (b == 240) | (b == 255);
    cnt += hit;
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  fs.writeFileSync(
    c3bK5Path,
    `#include <stdint.h>
__attribute__((noinline))
int64_t c3b_k5(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  uint64_t total = 0;
  int64_t i = 0;
  for (; i + 128 <= n; i += 128) {
    uint8_t local = 0;
    #pragma clang loop vectorize(enable) vectorize_width(64)
    for (int j = 0; j < 128; j++) {
      uint8_t b = input[i + j];
      uint8_t hit = (uint8_t)((b == 36) | (b == 65) | (b == 90) | (b == 126) | (b == 194) | (b == 240) | (b == 255));
      local += hit;
    }
    total += local;
  }
  for (; i < n; i++) {
    uint8_t b = input[i];
    total += (uint64_t)((b == 36) | (b == 65) | (b == 90) | (b == 126) | (b == 194) | (b == 240) | (b == 255));
  }
  out_stats[0] = (int64_t)total;
  return (int64_t)total;
}
`,
    'utf8'
  );

  fs.writeFileSync(
    c4aK5Path,
    `#include <immintrin.h>
#include <stdint.h>
__attribute__((noinline))
int64_t c4a_k5(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  const __m256i lo_tbl = _mm256_setr_epi8(
      0x20, 0x02, 0x10, 0, 0x01, 0, 0, 0, 0, 0, 0x04, 0, 0, 0, 0x08, 0x20,
      0x20, 0x02, 0x10, 0, 0x01, 0, 0, 0, 0, 0, 0x04, 0, 0, 0, 0x08, 0x20);
  const __m256i hi_tbl = _mm256_setr_epi8(
      0, 0, 0x01, 0, 0x02, 0x04, 0, 0x08, 0, 0, 0, 0, 0x10, 0, 0, 0x20,
      0, 0, 0x01, 0, 0x02, 0x04, 0, 0x08, 0, 0, 0, 0, 0x10, 0, 0, 0x20);
  const __m256i mask0f = _mm256_set1_epi8(0x0F);
  const __m256i zero = _mm256_setzero_si256();
  int64_t cnt = 0;
  int64_t i = 0;
  int64_t end = n & ~31LL;
  for (; i < end; i += 32) {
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
    cnt += (int64_t)((b == 36) | (b == 65) | (b == 90) | (b == 126) | (b == 194) | (b == 240) | (b == 255));
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  fs.writeFileSync(
    c4bK5Path,
    `#include <immintrin.h>
#include <stdint.h>
__attribute__((noinline))
int64_t c4b_k5(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  const __m512i lo_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      0x20, 0x02, 0x10, 0, 0x01, 0, 0, 0, 0, 0, 0x04, 0, 0, 0, 0x08, 0x20));
  const __m512i hi_tbl = _mm512_broadcast_i32x4(_mm_setr_epi8(
      0, 0, 0x01, 0, 0x02, 0x04, 0, 0x08, 0, 0, 0, 0, 0x10, 0, 0, 0x20));
  const __m512i mask0f = _mm512_set1_epi8(0x0F);
  int64_t cnt = 0;
  int64_t i = 0;
  int64_t end = n & ~63LL;
  for (; i < end; i += 64) {
    __m512i v = _mm512_loadu_si512((const void *)(input + i));
    __m512i lo = _mm512_and_si512(v, mask0f);
    __m512i hi = _mm512_and_si512(_mm512_srli_epi16(v, 4), mask0f);
    __m512i m = _mm512_and_si512(_mm512_shuffle_epi8(lo_tbl, lo), _mm512_shuffle_epi8(hi_tbl, hi));
    __mmask64 bits = _mm512_test_epi8_mask(m, m);
    cnt += (int64_t)__builtin_popcountll((unsigned long long)bits);
  }
  for (; i < n; i++) {
    uint8_t b = input[i];
    cnt += (int64_t)((b == 36) | (b == 65) | (b == 90) | (b == 126) | (b == 194) | (b == 240) | (b == 255));
  }
  out_stats[0] = cnt;
  return cnt;
}
`,
    'utf8'
  );

  // Main benchmark driver: invokes C5 & C6 THROUGH `noble_verified_handle_invoke` on EVERY call!
  fs.writeFileSync(
    mainPath,
    `#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "noble_verified_handle.h"

extern int64_t c3a_k1(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c3b_k1(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4a_k1(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4b_k1(const uint8_t * restrict, int64_t * restrict, int64_t);

extern int64_t c3a_k5(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c3b_k5(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4a_k5(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4b_k5(const uint8_t * restrict, int64_t * restrict, int64_t);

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

static uint8_t *make_buf(size_t n, int is_utf8) {
  uint8_t *raw = NULL;
  if (posix_memalign((void **)&raw, 64, n + 128) != 0) return NULL;
  memset(raw, 0xA5, 64);
  memset(raw + 64 + n, 0xA5, 64);
  uint8_t *dst = raw + 64;
  if (!is_utf8) {
    const char *pats[6] = {
      "$5\\r\\nhello\\r\\n", "+OK\\r\\n", ":42\\r\\n", "-ERR bad\\r\\n",
      "$11\\r\\nworld_value\\r\\n", "*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nkey\\r\\n$5\\r\\nvalue\\r\\n"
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
  } else {
    static const uint8_t p0[] = {0x24, 0x41, 0x5a, 0x7e, 0xc2, 0xa9, 0xf0, 0x9f, 0x98, 0x80, 0xff};
    static const uint8_t p1[] = {0x00, 0x40, 0x5b, 0x7f, 0x80, 0xc3, 0xa9, 0xf1, 0x80, 0xfe, 0x61};
    static const uint8_t p2[] = "AZ~hello$world";
    static const uint8_t p3[] = {0xc2, 0xb5, 0xf0, 0x90, 0x80, 0x80, 0xff, 0xfe, 0x7e, 0x41, 0x5a, 0x20};
    static const uint8_t p4[] = {0x10, 0x20, 0x30, 0x42, 0x59, 0x7d, 0x90, 0xa0, 0xb0, 0xd0, 0xe0, 0xef};
    static const uint8_t p5[] = {0x24, 0x39, 0x41, 0x62, 0x5a, 0x7e, 0xc2, 0x80, 0xf0, 0x9f, 0xff, 0x0a};
    const uint8_t *pats[6] = {p0, p1, p2, p3, p4, p5};
    const size_t lens[6] = {sizeof(p0), sizeof(p1), sizeof(p2) - 1, sizeof(p3), sizeof(p4), sizeof(p5)};
    size_t pos = 0;
    uint32_t rng = 0x87654321u;
    while (pos < n) {
      rng = rng * 1664525u + 1013904223u;
      size_t idx = (rng >> 24) % 6;
      size_t l = lens[idx];
      if (pos + l > n) l = n - pos;
      memcpy(dst + pos, pats[idx], l);
      pos += l;
    }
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
  /*
   * mode "k1": k1 <c5_hex> <c5_b3> <c5_stmt> <c6_hex> <c6_b3> <c6_stmt> <n> <trials> <reps>
   * mode "k5": k5 <c6_hex> <c6_b3> <c6_stmt> <n> <trials> <reps>
   */
  if (argc < 2) return 2;
  int is_k5 = strcmp(argv[1], "k5") == 0;
  if (!is_k5 && strcmp(argv[1], "k1") != 0) return 2;

  noble_verified_handle_t *h_avx2 = NULL;
  noble_verified_handle_t *h_avx512 = NULL;
  size_t n = 0;
  int trials = 0, reps = 0;

  if (!is_k5) {
    if (argc != 11) return 2;
    uint8_t c5_code[4096], c5_b3[32], c5_stmt[32];
    uint8_t c6_code[4096], c6_b3[32], c6_stmt[32];
    size_t c5_len = 0, c6_len = 0, l = 0;
    if (!parse_hex(argv[2], c5_code, sizeof(c5_code), &c5_len)) return 3;
    if (!parse_hex(argv[3], c5_b3, 32, &l) || l != 32) return 3;
    if (!parse_hex(argv[4], c5_stmt, 32, &l) || l != 32) return 3;
    if (!parse_hex(argv[5], c6_code, sizeof(c6_code), &c6_len)) return 3;
    if (!parse_hex(argv[6], c6_b3, 32, &l) || l != 32) return 3;
    if (!parse_hex(argv[7], c6_stmt, 32, &l) || l != 32) return 3;
    n = (size_t)strtoull(argv[8], NULL, 10);
    trials = atoi(argv[9]);
    reps = atoi(argv[10]);

    noble_handle_result_t r5 = noble_verified_handle_create(
        c5_code, c5_len, c5_b3, c5_stmt, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX2, 0, &h_avx2);
    if (!r5.ok || !h_avx2) return 10;
    noble_handle_result_t r6 = noble_verified_handle_create(
        c6_code, c6_len, c6_b3, c6_stmt, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX512BW, 0, &h_avx512);
    if (!r6.ok || !h_avx512) return 11;
  } else {
    if (argc != 8) return 2;
    uint8_t c6_code[4096], c6_b3[32], c6_stmt[32];
    size_t c6_len = 0, l = 0;
    if (!parse_hex(argv[2], c6_code, sizeof(c6_code), &c6_len)) return 3;
    if (!parse_hex(argv[3], c6_b3, 32, &l) || l != 32) return 3;
    if (!parse_hex(argv[4], c6_stmt, 32, &l) || l != 32) return 3;
    n = (size_t)strtoull(argv[5], NULL, 10);
    trials = atoi(argv[6]);
    reps = atoi(argv[7]);

    noble_handle_result_t r6 = noble_verified_handle_create(
        c6_code, c6_len, c6_b3, c6_stmt, 4611686018427387903ULL, 8ULL, NOBLE_ISA_AVX512BW, 0, &h_avx512);
    if (!r6.ok || !h_avx512) return 11;
  }

  if (trials <= 0 || trials > 64 || reps <= 0) return 4;
  uint8_t *raw_in = make_buf(n, is_k5);
  uint8_t *raw_stats = NULL;
  if (!raw_in || posix_memalign((void **)&raw_stats, 64, 64 + 32 + 64) != 0) return 5;

  const int num_c = is_k5 ? 5 : 6;
  const char *names_k1[6] = {
    "C3a_clang_idiomatic",
    "C3b_clang_autovec",
    "C4a_hand_avx2_c",
    "C4b_hand_avx512_c",
    "C5_noble_avx2_checked",
    "C6_noble_avx512_checked"
  };
  const char *names_k5[5] = {
    "C3a_clang_idiomatic",
    "C3b_clang_autovec",
    "C4a_hand_avx2_c",
    "C4b_hand_avx512_c",
    "C6_noble_avx512_checked"
  };
  const char **names = is_k5 ? names_k5 : names_k1;

  int64_t rets[6] = {0};
  int64_t stat0s[6] = {0};
  int guards_ok[6] = {1, 1, 1, 1, 1, 1};
  double times_ms[6][64];

  /* Warmup + single-shot correctness + guard check on every contender */
  for (int c = 0; c < num_c; c++) {
    memset(raw_stats, 0xA5, 64 + 32 + 64);
    int64_t *stats = (int64_t *)(raw_stats + 64);
    stats[0] = -1;
    stats[1] = 0x2222222222222222LL;
    stats[2] = 0x3333333333333333LL;
    stats[3] = 0x4444444444444444LL;
    int64_t r = 0;
    if (!is_k5) {
      if (c == 0) r = c3a_k1(raw_in + 64, stats, (int64_t)n);
      else if (c == 1) r = c3b_k1(raw_in + 64, stats, (int64_t)n);
      else if (c == 2) r = c4a_k1(raw_in + 64, stats, (int64_t)n);
      else if (c == 3) r = c4b_k1(raw_in + 64, stats, (int64_t)n);
      else if (c == 4) {
        noble_handle_result_t hr = noble_verified_handle_invoke(h_avx2, raw_in + 64, stats, 8ULL, (uint64_t)n);
        if (!hr.ok || !hr.executed) return 20;
        r = hr.ret;
      } else {
        noble_handle_result_t hr = noble_verified_handle_invoke(h_avx512, raw_in + 64, stats, 8ULL, (uint64_t)n);
        if (!hr.ok || !hr.executed) return 21;
        r = hr.ret;
      }
    } else {
      if (c == 0) r = c3a_k5(raw_in + 64, stats, (int64_t)n);
      else if (c == 1) r = c3b_k5(raw_in + 64, stats, (int64_t)n);
      else if (c == 2) r = c4a_k5(raw_in + 64, stats, (int64_t)n);
      else if (c == 3) r = c4b_k5(raw_in + 64, stats, (int64_t)n);
      else {
        noble_handle_result_t hr = noble_verified_handle_invoke(h_avx512, raw_in + 64, stats, 8ULL, (uint64_t)n);
        if (!hr.ok || !hr.executed) return 22;
        r = hr.ret;
      }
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

  /* Rotating alternating trials — C5 & C6 execute THROUGH noble_verified_handle_invoke EVERY rep! */
  volatile int64_t anti_dce = 0;
  for (int t = 0; t < trials; t++) {
    for (int k = 0; k < num_c; k++) {
      int c = (k + t) % num_c;
      int64_t *stats = (int64_t *)(raw_stats + 64);
      double t0 = now_ms();
      int64_t acc = 0;
      for (int r = 0; r < reps; r++) {
        if (!is_k5) {
          if (c == 0) acc += c3a_k1(raw_in + 64, stats, (int64_t)n);
          else if (c == 1) acc += c3b_k1(raw_in + 64, stats, (int64_t)n);
          else if (c == 2) acc += c4a_k1(raw_in + 64, stats, (int64_t)n);
          else if (c == 3) acc += c4b_k1(raw_in + 64, stats, (int64_t)n);
          else if (c == 4) {
            noble_handle_result_t hr = noble_verified_handle_invoke(h_avx2, raw_in + 64, stats, 8ULL, (uint64_t)n);
            if (!hr.ok || !hr.executed) return 30;
            acc += hr.ret;
          } else {
            noble_handle_result_t hr = noble_verified_handle_invoke(h_avx512, raw_in + 64, stats, 8ULL, (uint64_t)n);
            if (!hr.ok || !hr.executed) return 31;
            acc += hr.ret;
          }
        } else {
          if (c == 0) acc += c3a_k5(raw_in + 64, stats, (int64_t)n);
          else if (c == 1) acc += c3b_k5(raw_in + 64, stats, (int64_t)n);
          else if (c == 2) acc += c4a_k5(raw_in + 64, stats, (int64_t)n);
          else if (c == 3) acc += c4b_k5(raw_in + 64, stats, (int64_t)n);
          else {
            noble_handle_result_t hr = noble_verified_handle_invoke(h_avx512, raw_in + 64, stats, 8ULL, (uint64_t)n);
            if (!hr.ok || !hr.executed) return 32;
            acc += hr.ret;
          }
        }
      }
      double t1 = now_ms();
      anti_dce ^= acc;
      times_ms[c][t] = (t1 - t0) / (double)reps;
    }
  }
  (void)anti_dce;

  printf("{\\"kernel\\":\\"%s\\",\\"n\\":%zu,\\"trials\\":%d,\\"reps\\":%d,\\"contenders\\":[",
         is_k5 ? "K5" : "K1", n, trials, reps);
  for (int c = 0; c < num_c; c++) {
    printf("%s{\\"id\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"stats0\\":\\"%" PRId64 "\\",\\"guards_intact\\":%s,\\"trial_ms\\":[",
           c > 0 ? "," : "", names[c], rets[c], stat0s[c], guards_ok[c] ? "true" : "false");
    for (int t = 0; t < trials; t++) {
      printf("%s%.7f", t > 0 ? "," : "", times_ms[c][t]);
    }
    printf("]}");
  }
  printf("]}\\n");

  noble_verified_handle_destroy(h_avx2);
  noble_verified_handle_destroy(h_avx512);
  free(raw_in);
  free(raw_stats);
  return 0;
}
`,
    'utf8'
  );

  const clangNativeEnv = { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' };
  const compileObj = (src, obj, flags, label) => {
    const r = runCmd(CLANG_BIN, [...flags, '-Wall', '-Wextra', '-Werror', '-c', src, '-o', obj], {
      env: clangNativeEnv,
    });
    assert.equal(r.status, 0, `Failed compiling ${label}: ${r.stderr}`);
  };

  compileObj(c3aK1Path, c3aK1Obj, ['-O3', '-march=native'], 'C3a K1');
  compileObj(c3bK1Path, c3bK1Obj, ['-O3', '-march=native'], 'C3b K1');
  // Pure AVX2 (-mno-avx512f) + clean loop bound so C4a is 100% non-strawman (~79 GB/s!)
  compileObj(c4aK1Path, c4aK1Obj, ['-O3', '-march=native', '-mno-avx512f'], 'C4a K1 pure AVX2');
  compileObj(c4aK1OldPath, c4aK1OldObj, ['-O3', '-march=native', '-mavx2'], 'C4a K1 HW50 EVEX regression');
  compileObj(c4bK1Path, c4bK1Obj, ['-O3', '-march=native', '-mavx512bw'], 'C4b K1 AVX-512BW');

  compileObj(c3aK5Path, c3aK5Obj, ['-O3', '-march=native'], 'C3a K5');
  compileObj(c3bK5Path, c3bK5Obj, ['-O3', '-march=native'], 'C3b K5');
  compileObj(c4aK5Path, c4aK5Obj, ['-O3', '-march=native', '-mno-avx512f'], 'C4a K5 pure AVX2');
  compileObj(c4bK5Path, c4bK5Obj, ['-O3', '-march=native', '-mavx512bw'], 'C4b K5 AVX-512BW');

  const link = runCmd(CLANG_BIN, [
    '-O2',
    '-Wall',
    '-Wextra',
    '-Werror',
    `-I${workDir}`,
    mainPath,
    c3aK1Obj,
    c3bK1Obj,
    c4aK1Obj,
    c4bK1Obj,
    c3aK5Obj,
    c3bK5Obj,
    c4aK5Obj,
    c4bK5Obj,
    '-o',
    binPath,
  ]);
  assert.equal(link.status, 0, `Failed linking bench_hw51_sweep: ${link.stderr}`);

  const disasm = {
    K1_C3a_clang_idiomatic: inspectObjdumpSymbol(c3aK1Obj, 'c3a_k1'),
    K1_C3b_clang_autovec: inspectObjdumpSymbol(c3bK1Obj, 'c3b_k1'),
    K1_C4a_hand_avx2_fixed_pure_avx2: inspectObjdumpSymbol(c4aK1Obj, 'c4a_k1'),
    K1_C4a_hw50_evex_regression_audit: inspectObjdumpSymbol(c4aK1OldObj, 'c4a_k1_hw50_old'),
    K1_C4b_hand_avx512_c: inspectObjdumpSymbol(c4bK1Obj, 'c4b_k1'),
    K5_C3a_clang_idiomatic: inspectObjdumpSymbol(c3aK5Obj, 'c3a_k5'),
    K5_C3b_clang_autovec: inspectObjdumpSymbol(c3bK5Obj, 'c3b_k5'),
    K5_C4a_hand_avx2_c: inspectObjdumpSymbol(c4aK5Obj, 'c4a_k5'),
    K5_C4b_hand_avx512_c: inspectObjdumpSymbol(c4bK5Obj, 'c4b_k5'),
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

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw51_avx512_nanoda_'));
  const privateCacheDir = path.join(workDir, 'private_olean_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  const verifyEnv = {
    ...process.env,
    NOBLE_PCC_CACHE_DIR: privateCacheDir,
  };

  try {
    const handleRunnerBin = buildHandleRunnerBin(workDir);
    const { binPath: sweepBenchBin, disasm: contenderDisasm } =
      buildCheckedHandleSweepBench(workDir);

    // ========================================================================
    // PART A: 2nd Schedule (AVX-512BW Full-u8) + Independent nanoda_bin + leanchecker-paranoid
    // ========================================================================
    console.log(
      '\n=== [Part A] Noble AVX-512BW Full-u8 Backend + Pure-Kernel BTV + nanoda_bin & leanchecker-paranoid ==='
    );
    const avx512KernelReports = [];
    let pinnedAvx512OleanCsv = '';
    let k1Avx512 = null;
    let k5Avx512 = null;
    let totalHandleDiffChecks = 0;

    for (const kernel of AVX512_KERNELS) {
      const ssaPath = path.join(workDir, `${kernel.id}.nssa`);
      const rawSoPath = path.join(workDir, `${kernel.id}.avx512.so`);
      const pccSoPath = path.join(workDir, `${kernel.id}.avx512.pcc.so`);
      fs.writeFileSync(ssaPath, kernel.ssa, 'utf8');

      // 1. Emit standalone PIC AVX-512BW full-u8 ELF via Noble's `emit-avx512-pcc`
      const emitRes = runCmd(
        GPU_LOWER_BIN,
        ['emit-avx512-pcc', '--ssa', ssaPath, '--fn', kernel.fn_name, '--out-elf', rawSoPath],
        { env: verifyEnv }
      );
      assert.equal(
        emitRes.status,
        0,
        `emit-avx512-pcc(${kernel.id}) failed:\n${emitRes.stdout}\n${emitRes.stderr}`
      );
      const emitJ = parseJsonOrThrow(emitRes.stdout, `emit-avx512-pcc(${kernel.id})`);
      assert.equal(emitJ.compiled, true);
      assert.equal(emitJ.requires_avx512bw, true);
      assert.equal(emitJ.full_u8_range, true);
      assert.deepEqual(emitJ.matched_bytes, kernel.matched_bytes);

      // 2. Auto-prove via `prove-mem-btv --proof-mode avx512-unbounded` (0 native axioms!)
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
          'avx512-unbounded',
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
        `prove-mem-btv(avx512-unbounded, ${kernel.id}) failed:\n${proveRes.stdout}\n${proveRes.stderr}`
      );
      const proveJ = parseJsonOrThrow(proveRes.stdout, `prove-mem-btv(${kernel.id})`);
      assert.equal(proveJ.proved, true);
      assert.equal(proveJ.proof_mode, 'avx512-unbounded');
      assert.equal(proveJ.requires_avx512bw, true);
      assert.equal(proveJ.nix_store_anchored, true);
      assert.equal(proveJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(proveJ.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
      assert.equal(proveJ.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
      assert.equal(proveJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(proveJ.library_native_axioms_count, 0);
      assert.equal(proveJ.consumer_native_axioms_count, 0);
      assert.equal(proveJ.standard_axioms_count, 3);
      assert.equal(proveJ.total_axioms_count, 3);
      assert.ok(!proveJ.axioms.includes('sorryAx'));

      if (!pinnedAvx512OleanCsv) {
        pinnedAvx512OleanCsv = Object.entries(proveJ.olean_module_blake3)
          .map(([m, h]) => `${m}=${h}`)
          .join(',');
      }

      // 3. Zero-trust verify WITH `--independent-kernel` (`leanexport` -> `nanoda_bin` + `leanchecker-paranoid`)!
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
          'avx512-unbounded',
          '--independent-kernel',
          '--expected-olean-blake3',
          pinnedAvx512OleanCsv,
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
        `verify-mem-pcc(avx512-unbounded --independent-kernel, ${kernel.id}) failed:\n${verifyRes.stdout}\n${verifyRes.stderr}`
      );
      const verifyJ = parseJsonOrThrow(verifyRes.stdout, `verify-mem-pcc(${kernel.id})`);
      assert.equal(verifyJ.verified, true);
      assert.equal(verifyJ.proof_mode, 'avx512-unbounded');
      assert.equal(verifyJ.requires_avx512bw, true);
      assert.equal(verifyJ.nix_store_anchored, true);
      assert.equal(verifyJ.source_closure_anchored, true);
      assert.equal(verifyJ.olean_manifest_pinned, true);
      assert.equal(verifyJ.library_native_axioms_count, 0);
      assert.equal(verifyJ.consumer_native_axioms_count, 0);
      assert.equal(verifyJ.standard_axioms_count, 3);
      assert.equal(verifyJ.total_axioms_count, 3);
      assert.ok(!verifyJ.axioms.includes('sorryAx'));
      assert.notEqual(verifyJ.audit_nonce, proveJ.audit_nonce);

      const ind = verifyJ.independent_kernel_recheck;
      assert.ok(ind, `${kernel.id} missing independent_kernel_recheck`);
      assert.equal(ind.nanoda_passed, true);
      assert.equal(ind.leanchecker_paranoid_passed, true);
      assert.ok(ind.nanoda_declarations_checked > 0);
      assert.ok(ind.exported_bytes > 0);
      assert.deepEqual(ind.axioms, ['propext', 'Classical.choice', 'Quot.sound']);
      assert.equal(ind.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
      assert.equal(ind.nanoda_sha256, PINNED_NANODA_435_SHA256);
      assert.equal(ind.leanchecker_paranoid_sha256, PINNED_LEANCHECKER_PARANOID_435_SHA256);

      // 4. Execute through Post-mprotect(RX) Opaque Reusable Checked Handle across all 13 boundary lengths!
      for (const n of WX_DIFF_LENGTHS) {
        const buf =
          kernel.workload === 'utf8' ? generateUtf8FullU8Buffer(n) : generateRespWireBuffer(n);
        const expected = kernel.oracleCount(buf);
        const execRes = runCmd(handleRunnerBin, [
          'exec',
          verifyJ.verified_text_bytes_hex,
          verifyJ.text_blake3,
          verifyJ.stmt_blake3,
          '2',
          kernel.workload,
          String(n),
        ]);
        assert.equal(
          execRes.status,
          0,
          `handle_runner exec(${kernel.id}, n=${n}) failed: ${execRes.stdout} ${execRes.stderr}`
        );
        const execJ = parseJsonOrThrow(execRes.stdout, `exec(${kernel.id}, n=${n})`);
        assert.equal(execJ.ok, true);
        assert.equal(execJ.executed, true);
        assert.equal(execJ.guards_intact, true);
        assert.equal(BigInt(execJ.ret), expected, `oracle ret mismatch for ${kernel.id} n=${n}`);
        assert.equal(
          BigInt(execJ.stats0),
          expected,
          `oracle stats0 mismatch for ${kernel.id} n=${n}`
        );
        totalHandleDiffChecks += 1;
      }

      if (kernel.id === 'K1_resp_wire_ctrl_scan') {
        k1Avx512 = { ssaPath, rawSoPath, pccSoPath, verifyJ };
        contenderDisasm.K1_C6_noble_avx512_checked = inspectObjdumpSymbol(
          rawSoPath,
          kernel.fn_name
        );
      }
      if (kernel.id === 'K5_utf8_high_ascii_scan') {
        k5Avx512 = { ssaPath, rawSoPath, pccSoPath, verifyJ };
        contenderDisasm.K5_C6_noble_avx512_checked = inspectObjdumpSymbol(
          rawSoPath,
          kernel.fn_name
        );
      }

      console.log(
        `  [OK] ${kernel.id}: text=${emitJ.text_size_bytes}B, prove=${proveJ.lean_ms}ms, verify=${verifyJ.lean_ms}ms, nanoda=${ind.nanoda_ms}ms (${ind.nanoda_declarations_checked} decls), leanchecker-paranoid=${ind.leanchecker_paranoid_ms}ms, axioms=${JSON.stringify(ind.axioms)}`
      );

      avx512KernelReports.push({
        id: kernel.id,
        fn_name: kernel.fn_name,
        description: kernel.description,
        matched_bytes: emitJ.matched_bytes,
        has_bytes_ge_64: emitJ.matched_bytes.some((b) => b >= 64),
        has_bytes_ge_128: emitJ.matched_bytes.some((b) => b >= 128),
        text_size_bytes: emitJ.text_size_bytes,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        stmt_blake3: verifyJ.stmt_blake3,
        proof_mode: verifyJ.proof_mode,
        requires_avx512bw: verifyJ.requires_avx512bw,
        nix_store_anchored: verifyJ.nix_store_anchored,
        prove_lean_ms: proveJ.lean_ms,
        verify_lean_ms: verifyJ.lean_ms,
        axioms: verifyJ.axioms,
        standard_axioms_count: verifyJ.standard_axioms_count,
        consumer_native_axioms_count: verifyJ.consumer_native_axioms_count,
        library_native_axioms_count: verifyJ.library_native_axioms_count,
        total_axioms_count: verifyJ.total_axioms_count,
        olean_cache_mode: verifyJ.olean_cache_mode,
        nix_store_anchored: verifyJ.nix_store_anchored,
        source_closure_anchored: verifyJ.source_closure_anchored,
        olean_manifest_pinned: verifyJ.olean_manifest_pinned,
        independent_kernel_recheck: ind,
        handle_checked_vectors_passed: WX_DIFF_LENGTHS.length,
      });
    }

    // Also run `--independent-kernel` on K1 in `avx2-unbounded` mode!
    console.log('  [AVX2 + Independent Kernel] Running K1 avx2-unbounded --independent-kernel...');
    const k1Avx2RawSo = path.join(workDir, 'K1.avx2.so');
    const k1Avx2PccSo = path.join(workDir, 'K1.avx2.pcc.so');
    const k1Avx2Emit = runCmd(
      GPU_LOWER_BIN,
      ['emit-avx2-pcc', '--ssa', k1Avx512.ssaPath, '--fn', 'resp_wire_ctrl_scan', '--out-elf', k1Avx2RawSo],
      { env: verifyEnv }
    );
    assert.equal(k1Avx2Emit.status, 0, `emit-avx2-pcc K1 failed: ${k1Avx2Emit.stdout}`);
    const k1Avx2Prove = runCmd(
      GPU_LOWER_BIN,
      [
        'prove-mem-btv',
        '--elf',
        k1Avx2RawSo,
        '--ssa',
        k1Avx512.ssaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--out-elf',
        k1Avx2PccSo,
      ],
      { env: verifyEnv }
    );
    assert.equal(k1Avx2Prove.status, 0, `prove-mem-btv(avx2) K1 failed: ${k1Avx2Prove.stdout}`);
    const k1Avx2Verify = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        k1Avx2PccSo,
        '--expected-ssa',
        k1Avx512.ssaPath,
        '--fn',
        'resp_wire_ctrl_scan',
        '--proof-mode',
        'avx2-unbounded',
        '--independent-kernel',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.equal(
      k1Avx2Verify.status,
      0,
      `verify-mem-pcc(avx2 --independent-kernel) K1 failed: ${k1Avx2Verify.stdout}`
    );
    const k1Avx2VerifyJ = parseJsonOrThrow(k1Avx2Verify.stdout, 'verify-mem-pcc K1 avx2');
    assert.equal(k1Avx2VerifyJ.verified, true);
    assert.equal(k1Avx2VerifyJ.nix_store_anchored, true);
    assert.equal(k1Avx2VerifyJ.source_closure_anchored, true);
    assert.equal(k1Avx2VerifyJ.olean_manifest_pinned, true);
    assert.equal(k1Avx2VerifyJ.total_axioms_count, 3);
    assert.equal(k1Avx2VerifyJ.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(k1Avx2VerifyJ.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    contenderDisasm.K1_C5_noble_avx2_checked = inspectObjdumpSymbol(
      k1Avx2RawSo,
      'resp_wire_ctrl_scan'
    );
    console.log(
      `  [OK] K1 avx2-unbounded: nanoda=${k1Avx2VerifyJ.independent_kernel_recheck.nanoda_ms}ms, leanchecker-paranoid=${k1Avx2VerifyJ.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // Also run `--cold-verify --independent-kernel` on K5!
    console.log(
      '  [Cold Verify + Independent Kernel] Running K5 avx512-unbounded --cold-verify --independent-kernel...'
    );
    const k5ColdRes = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        k5Avx512.pccSoPath,
        '--expected-ssa',
        k5Avx512.ssaPath,
        '--fn',
        'utf8_high_ascii_scan',
        '--proof-mode',
        'avx512-unbounded',
        '--cold-verify',
        '--independent-kernel',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.equal(
      k5ColdRes.status,
      0,
      `K5 --cold-verify --independent-kernel failed:\n${k5ColdRes.stdout}\n${k5ColdRes.stderr}`
    );
    const k5ColdJ = parseJsonOrThrow(k5ColdRes.stdout, 'K5 cold-verify');
    assert.equal(k5ColdJ.verified, true);
    assert.equal(k5ColdJ.olean_cache_mode, 'cold_ephemeral');
    assert.equal(k5ColdJ.total_axioms_count, 3);
    assert.equal(k5ColdJ.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(k5ColdJ.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    console.log(
      `  [OK] K5 --cold-verify --independent-kernel: lean=${k5ColdJ.lean_ms}ms, nanoda=${k5ColdJ.independent_kernel_recheck.nanoda_ms}ms, leanchecker-paranoid=${k5ColdJ.independent_kernel_recheck.leanchecker_paranoid_ms}ms`
    );

    // ========================================================================
    // PART B: Post-mprotect(RX) Opaque Handle + All 7 Fail-Closed Red-Team Controls
    // ========================================================================
    console.log('\n=== [Part B] Post-mprotect(RX) Opaque Checked Handle + 7 Red-Team Controls ===');

    // Controls 3, 4, 5, 6 + positive handle overhead via `handle_runner redteam-suite`
    const rtRes = runCmd(handleRunnerBin, [
      'redteam-suite',
      k5Avx512.verifyJ.verified_text_bytes_hex,
      k5Avx512.verifyJ.text_blake3,
      k5Avx512.verifyJ.stmt_blake3,
    ]);
    assert.equal(rtRes.status, 0, `redteam-suite failed: ${rtRes.stdout} ${rtRes.stderr}`);
    const rtJ = parseJsonOrThrow(rtRes.stdout, 'redteam-suite');
    assert.equal(rtJ.positive.ok, true);
    assert.equal(rtJ.positive.executed, true);
    assert.equal(rtJ.positive.cpuid_avx512bw_ok, true);
    assert.equal(rtJ.control_3_post_rx_hash_mismatch.ok, false);
    assert.equal(rtJ.control_3_post_rx_hash_mismatch.executed, false);
    assert.equal(rtJ.control_3_post_rx_hash_mismatch.handle_null, true);
    assert.equal(rtJ.control_3_post_rx_hash_mismatch.error_code, 'E_EXEC_TEXT_HASH_MISMATCH');
    assert.equal(rtJ.control_4_mutated_n_2_62.ok, false);
    assert.equal(rtJ.control_4_mutated_n_2_62.executed, false);
    assert.equal(rtJ.control_4_mutated_n_2_62.error_code, 'E_REFINEMENT_SCOPE_EXCEEDED');
    assert.equal(rtJ.control_5_overlapping_input_output.ok, false);
    assert.equal(rtJ.control_5_overlapping_input_output.executed, false);
    assert.equal(rtJ.control_5_overlapping_input_output.error_code, 'E_CALL_PRECOND_ALIASING');
    assert.equal(rtJ.control_6_stack_buf_live_rsp_overlap.ok, false);
    assert.equal(rtJ.control_6_stack_buf_live_rsp_overlap.executed, false);
    assert.equal(rtJ.control_6_stack_buf_live_rsp_overlap.error_code, 'E_CALL_PRECOND_STACK_OVERLAP');
    assert.equal(rtJ.bonus_cpuid_no_avx512bw.ok, false);
    assert.equal(rtJ.bonus_cpuid_no_avx512bw.handle_null, true);
    assert.equal(rtJ.bonus_cpuid_no_avx512bw.error_code, 'E_CALL_PRECOND_NO_AVX512BW');

    // Control 1: Fable Relocation Attack — copy REAL pinned `lean` + `libleanshared.so` into /tmp beside forged prelude!
    const relocRoot = path.join(workDir, 'reloc_lean_attack');
    const relocBinDir = path.join(relocRoot, 'bin');
    const relocLibDir = path.join(relocRoot, 'lib', 'lean');
    fs.mkdirSync(relocBinDir, { recursive: true });
    fs.mkdirSync(relocLibDir, { recursive: true });
    const relocLean = path.join(relocBinDir, 'lean');
    const relocLib = path.join(relocLibDir, 'libleanshared.so');
    const forgedPrelude = path.join(relocLibDir, 'Init.olean');
    fs.copyFileSync(LEAN_BIN, relocLean);
    fs.chmodSync(relocLean, 0o755);
    fs.symlinkSync(path.join(LEAN_STORE_DIR, 'lib', 'lean', 'libleanshared.so'), relocLib);
    fs.writeFileSync(forgedPrelude, 'FORGED_PRELUDE_PAYLOAD');
    const ctrl1Res = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        k5Avx512.pccSoPath,
        '--expected-ssa',
        k5Avx512.ssaPath,
        '--fn',
        'utf8_high_ascii_scan',
        '--proof-mode',
        'avx512-unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        relocLean,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(ctrl1Res.status, 0, 'Relocated lean attack MUST fail closed!');
    const ctrl1J = parseJsonOrThrow(ctrl1Res.stdout, 'control 1 relocated lean');
    assert.equal(ctrl1J.verified, false);
    assert.equal(ctrl1J.error_code, 'E_PCC_LEAN_UNANCHORED_PATH');

    // Control 2: Planted invalid-proof export fed to `nanoda_bin` via `noble-gpu-lower verify-nanoda-export`!
    const forgedDir = path.join(workDir, 'nanoda_planted_control');
    fs.mkdirSync(forgedDir, { recursive: true });
    const miniLean = path.join(forgedDir, 'MiniExport.lean');
    const miniOlean = path.join(forgedDir, 'MiniExport.olean');
    fs.writeFileSync(
      miniLean,
      'theorem noble_mem_btv_sound (a b : Nat) : a + b = b + a := Nat.add_comm a b\n',
      'utf8'
    );
    const leanEnv = {
      ...process.env,
      PATH: `${path.join(LEAN_STORE_DIR, 'bin')}:${process.env.PATH || ''}`,
      LEAN_SYSROOT: LEAN_STORE_DIR,
      LEAN_PATH: forgedDir,
    };
    const compMini = runCmd(LEAN_BIN, ['-R', forgedDir, '-o', miniOlean, miniLean], {
      env: leanEnv,
    });
    assert.equal(compMini.status, 0, `mini lean compile failed: ${compMini.stderr}`);
    const expMini = runCmd(LEANEXPORT_BIN, ['MiniExport', '--', 'noble_mem_btv_sound'], {
      env: leanEnv,
    });
    assert.equal(expMini.status, 0, `mini leanexport failed: ${expMini.stderr}`);
    const forgedNdjson = path.join(forgedDir, 'corrupted.ndjson');
    // Corrupt the exported theorem term by mutating `Nat` -> `NatFORGED`!
    const corruptedContent = expMini.stdout.replace(/"Nat"/g, '"NatFORGED"');
    assert.notEqual(corruptedContent, expMini.stdout, 'expected to mutate export NDJSON');
    fs.writeFileSync(forgedNdjson, corruptedContent, 'utf8');
    const ctrl2Res = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-nanoda-export',
        '--export',
        forgedNdjson,
        '--theorem',
        'noble_mem_btv_sound',
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(ctrl2Res.status, 0, 'Corrupted export MUST be rejected by nanoda_bin!');
    const ctrl2J = parseJsonOrThrow(ctrl2Res.stdout, 'control 2 corrupted nanoda export');
    assert.equal(ctrl2J.verified, false);
    assert.equal(ctrl2J.error_code, 'E_PCC_INDEPENDENT_KERNEL_FAILED');

    // Control 7: 1-bit mutated AVX-512 `.text` LUT fed to `prove-mem-btv --proof-mode avx512-unbounded` -> `E_PCC_LEAN_FAILED`!
    const mutLutElf = Buffer.from(fs.readFileSync(k5Avx512.rawSoPath));
    // Flip 1 bit inside the `.text` segment at file offset 0x1000 + 24 (loTblLo64 LUT byte!)
    const textOff = Number(k5Avx512.verifyJ.text_file_offset);
    mutLutElf[textOff + 24] ^= 0x01;
    const mutLutSoPath = path.join(workDir, 'K5.mutated_lut.so');
    fs.writeFileSync(mutLutSoPath, mutLutElf);
    const ctrl7Res = runCmd(
      GPU_LOWER_BIN,
      [
        'prove-mem-btv',
        '--elf',
        mutLutSoPath,
        '--ssa',
        k5Avx512.ssaPath,
        '--fn',
        'utf8_high_ascii_scan',
        '--proof-mode',
        'avx512-unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(ctrl7Res.status, 0, '1-bit mutated AVX-512 LUT MUST be rejected by Lean!');
    const ctrl7J = parseJsonOrThrow(ctrl7Res.stdout, 'control 7 mutated AVX-512 LUT');
    assert.equal(ctrl7J.proved, false);
    assert.equal(ctrl7J.error_code, 'E_PCC_LEAN_FAILED');

    console.log(
      `  [OK] Post-RX handle create=${rtJ.positive.handle_create_us} us, invoke overhead=${rtJ.positive.median_invoke_overhead_ns} ns (IQR ${rtJ.positive.iqr_invoke_overhead_ns} ns); ALL 7 red-team controls REJECTED fail-closed!`
    );

    // ========================================================================
    // PART C: Honest Checked-Handle 4 KB–64 MB Sweep WITH Dispersion (K1 & Full-u8 K5)
    // ========================================================================
    console.log(
      '\n=== [Part C] Honest Checked-Handle 4 KB–64 MB Sweep (21 Alternating Trials, Median + IQR + 95% CI) ==='
    );

    function runSweepForKernel(kernelTag, benchArgsPrefix, oracleFn, genBufFn) {
      const tiersOut = [];
      for (const tier of SIZE_SWEEP_TIERS) {
        const expectedCount = oracleFn(genBufFn(tier.bytes));
        const bRes = runCmd(sweepBenchBin, [
          ...benchArgsPrefix,
          String(tier.bytes),
          String(BENCH_TRIALS),
          String(tier.reps),
        ]);
        assert.equal(
          bRes.status,
          0,
          `bench_hw51_sweep(${kernelTag}, ${tier.id}) failed: ${bRes.stdout} ${bRes.stderr}`
        );
        const bJson = parseJsonOrThrow(bRes.stdout, `bench(${kernelTag}, ${tier.id})`);
        const byId = {};
        const rawTrials = {};
        for (const c of bJson.contenders) {
          assert.equal(c.guards_intact, true, `Guard corrupted for ${kernelTag} ${c.id} ${tier.id}`);
          assert.equal(
            BigInt(c.ret),
            expectedCount,
            `Oracle ret mismatch for ${kernelTag} ${c.id} ${tier.id}`
          );
          assert.equal(
            BigInt(c.stats0),
            expectedCount,
            `Oracle stats0 mismatch for ${kernelTag} ${c.id} ${tier.id}`
          );
          rawTrials[c.id] = c.trial_ms;
          byId[c.id] = {
            ...summarizeTrials(c.trial_ms, tier.bytes),
            ret: c.ret,
            guards_intact: c.guards_intact,
            oracle_exact: true,
          };
        }
        const paired = {
          C6_vs_C3a_clang_idiomatic: pairedRatioCi95(
            rawTrials.C3a_clang_idiomatic,
            rawTrials.C6_noble_avx512_checked
          ),
          C6_vs_C3b_clang_autovec: pairedRatioCi95(
            rawTrials.C3b_clang_autovec,
            rawTrials.C6_noble_avx512_checked
          ),
          C6_vs_C4a_hand_avx2_c: pairedRatioCi95(
            rawTrials.C4a_hand_avx2_c,
            rawTrials.C6_noble_avx512_checked
          ),
          C6_vs_C4b_hand_avx512_c: pairedRatioCi95(
            rawTrials.C4b_hand_avx512_c,
            rawTrials.C6_noble_avx512_checked
          ),
        };
        if (rawTrials.C5_noble_avx2_checked) {
          paired.C6_vs_C5_noble_avx2_checked = pairedRatioCi95(
            rawTrials.C5_noble_avx2_checked,
            rawTrials.C6_noble_avx512_checked
          );
          paired.C5_vs_C4a_hand_avx2_c = pairedRatioCi95(
            rawTrials.C4a_hand_avx2_c,
            rawTrials.C5_noble_avx2_checked
          );
        }
        const c6Gb = byId.C6_noble_avx512_checked.throughput_gb_s;
        const c4bGb = byId.C4b_hand_avx512_c.throughput_gb_s;
        const c4aGb = byId.C4a_hand_avx2_c.throughput_gb_s;
        const c5Str = byId.C5_noble_avx2_checked
          ? `, C5_noble_avx2_checked=${byId.C5_noble_avx2_checked.throughput_gb_s} GB/s`
          : '';
        console.log(
          `  [${kernelTag} ${tier.id}] C3a=${byId.C3a_clang_idiomatic.throughput_gb_s}, C3b=${byId.C3b_clang_autovec.throughput_gb_s}, C4a=${c4aGb}, C4b=${c4bGb}${c5Str}, C6_noble_avx512_checked=${c6Gb} GB/s (IQR [${byId.C6_noble_avx512_checked.throughput_iqr_gb_s.join('..')}])`
        );
        tiersOut.push({
          id: tier.id,
          tier: tier.tier,
          bytes: tier.bytes,
          trials: BENCH_TRIALS,
          reps: tier.reps,
          oracle_expected_count: expectedCount.toString(),
          contenders: byId,
          paired_comparisons_with_ci95: paired,
        });
      }
      return tiersOut;
    }

    const k1Sweep = runSweepForKernel(
      'K1',
      [
        'k1',
        k1Avx2VerifyJ.verified_text_bytes_hex,
        k1Avx2VerifyJ.text_blake3,
        k1Avx2VerifyJ.stmt_blake3,
        k1Avx512.verifyJ.verified_text_bytes_hex,
        k1Avx512.verifyJ.text_blake3,
        k1Avx512.verifyJ.stmt_blake3,
      ],
      AVX512_KERNELS[0].oracleCount,
      generateRespWireBuffer
    );

    const k5Sweep = runSweepForKernel(
      'K5',
      [
        'k5',
        k5Avx512.verifyJ.verified_text_bytes_hex,
        k5Avx512.verifyJ.text_blake3,
        k5Avx512.verifyJ.stmt_blake3,
      ],
      AVX512_KERNELS[3].oracleCount,
      generateUtf8FullU8Buffer
    );

    const receipt = {
      schema: 'noble-hw51-cpp-avx512-nanoda/v1',
      milestone: 'GPU-HW-51B',
      status: 'PASS',
      generated_at_utc: new Date().toISOString(),
      elapsed_ms: Date.now() - tStart,
      host: {
        arch: os.arch(),
        cpus: os.cpus().length,
        cpu_model: os.cpus()[0]?.model || 'unknown',
      },
      toolchain_pins: {
        nix_store_prefix: `${LEAN_STORE_DIR}/`,
        nix_store_anchored: true,
        lean_binary_sha256: PINNED_LEAN_435_SHA256,
        libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256,
        libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256,
        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256,
        nanoda_sha256: PINNED_NANODA_435_SHA256,
        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256,
        unified_pcc_text_hash_domain: 'BLAKE3("noble-pcc-text/v1\\0" || text_bytes)',
        lean_child_env_scrubbed: true,
      },
      part_a_avx512_full_u8_and_independent_kernel: {
        kernels_compiled_and_proved: avx512KernelReports.length,
        all_zero_native_axioms: true,
        all_nanoda_passed: true,
        all_leanchecker_paranoid_passed: true,
        total_handle_checked_differential_vectors: totalHandleDiffChecks,
        kernels: avx512KernelReports,
        k1_avx2_independent_kernel: {
          verified: k1Avx2VerifyJ.verified,
          proof_mode: k1Avx2VerifyJ.proof_mode,
          lean_ms: k1Avx2VerifyJ.lean_ms,
          axioms: k1Avx2VerifyJ.axioms,
          total_axioms_count: k1Avx2VerifyJ.total_axioms_count,
          independent_kernel_recheck: k1Avx2VerifyJ.independent_kernel_recheck,
        },
        k5_cold_verify_independent_kernel: {
          verified: k5ColdJ.verified,
          proof_mode: k5ColdJ.proof_mode,
          olean_cache_mode: k5ColdJ.olean_cache_mode,
          lean_ms: k5ColdJ.lean_ms,
          axioms: k5ColdJ.axioms,
          total_axioms_count: k5ColdJ.total_axioms_count,
          independent_kernel_recheck: k5ColdJ.independent_kernel_recheck,
        },
      },
      part_b_post_rx_opaque_handle_and_redteam: {
        handle_api: [
          'noble_verified_handle_create (post-mprotect(RX) BLAKE3 directly on finalized RX page)',
          'noble_verified_handle_invoke (live rsp + u64 scope + noWrap + aliasing + stack disjointness)',
          'noble_verified_handle_destroy',
        ],
        positive_baseline: rtJ.positive,
        all_7_redteam_controls_rejected: true,
        controls: {
          control_1_relocated_lean_and_libleanshared_in_tmp: {
            rejected: true,
            error_code: ctrl1J.error_code,
          },
          control_2_planted_corrupted_export_to_nanoda: {
            rejected: true,
            error_code: ctrl2J.error_code,
          },
          control_3_post_rx_hash_mismatch: rtJ.control_3_post_rx_hash_mismatch,
          control_4_mutated_n_2_62_handle_invoke: rtJ.control_4_mutated_n_2_62,
          control_5_overlapping_input_output_handle_invoke: rtJ.control_5_overlapping_input_output,
          control_6_stack_buf_live_rsp_overlap_handle_invoke:
            rtJ.control_6_stack_buf_live_rsp_overlap,
          control_7_mutated_avx512_lut_lean_prove: {
            rejected: true,
            error_code: ctrl7J.error_code,
          },
          bonus_cpuid_no_avx512bw: rtJ.bonus_cpuid_no_avx512bw,
        },
      },
      part_c_honest_checked_handle_sweep: {
        trials_per_tier: BENCH_TRIALS,
        nix_enforce_no_native_disabled_for_clang: true,
        c5_and_c6_timed_through_noble_verified_handle_invoke: true,
        c4a_hw50_49gbs_root_cause_fix: {
          explanation:
            'In HW-50, C4a was compiled with `-march=native -mavx2` and `for (; i + 32 <= n; i += 32)`. On Zen 5 (AVX-512VL+BW), Clang lowered `_mm256_cmpeq_epi8 + _mm256_movemask_epi8` to EVEX `vptestmb %ymm,%ymm,%k0 + kmovd %k0,%r8d` (mask-register domain crossing) AND emitted a 4-instruction loop-IV dependency (`lea + add + cmp + mov`), throttling C4a to ~49 GB/s. Fixing C4a to `end = n & ~31LL` + `-mno-avx512f` emits genuine pure AVX2 (`vpcmpeqb + vpmovmskb + not + popcnt`) reaching ~79 GB/s parity with C5!',
          old_c4a_vptestmb_instrs: contenderDisasm.K1_C4a_hw50_evex_regression_audit.vptestmb_instrs,
          old_c4a_kmov_instrs: contenderDisasm.K1_C4a_hw50_evex_regression_audit.kmov_instrs,
          fixed_c4a_vptestmb_instrs: contenderDisasm.K1_C4a_hand_avx2_fixed_pure_avx2.vptestmb_instrs,
          fixed_c4a_kmov_instrs: contenderDisasm.K1_C4a_hand_avx2_fixed_pure_avx2.kmov_instrs,
        },
        disassembly_audit: contenderDisasm,
        k1_sweep: k1Sweep,
        k5_full_u8_sweep: k5Sweep,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
    console.log(`\n[PASS] GPU-HW-51B complete! Receipt written to ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('[FAIL] GPU-HW-51B:', err);
  process.exit(1);
});
