#!/usr/bin/env bun
/**
 * GPU-HW-49B: A-Grade Verifier Polish + Unbounded AVX2 SIMD Tier-A BTV
 *             + Fair 5-Contender x 3-Workload Head-to-Head 1 MB Benchmark
 *             + 19-Attack Hostile Red-Team Suite
 *
 * End-to-end verification & benchmark driver generating:
 *   verification/gpu-lower/receipts/hw49-a-grade-simd-receipt.json
 *
 * Part A — A-Grade Zero-Library-Axiom Unbounded ∀n Verification:
 *   - Proves & zero-trust verifies ALL 6 real RESP kernels (K1/K2/K3 baseline + AI-optimized)
 *     in Unbounded ∀n < 2^62 mode with:
 *       * ZERO library native axioms (`library_native_axioms_count === 0`, `total_axioms_count === 4`:
 *         3 standard Lean + 1 consumer `noble_mem_btv_sound._native.bv_decide.ax_1_5`)
 *       * Pinned Lean 4.35 binary SHA-256 (`f494cd9b...`) verified BEFORE spawning Lean
 *       * Compiled-in anchored source closure (`source_closure_anchored === true`)
 *       * Pinned `.olean` BLAKE3 manifest check (`--expected-olean-blake3`) + `--cold-verify`
 *       * Exact u64 decimal string `max_admissible_len_str === "4611686018427387903"` (2^62 - 1),
 *         accepting 2^62 - 1 and rejecting 2^62 (4611686018427387904) fail-closed!
 *       * 60/60 zero-dlopen strict W^X mmap differential vectors (0..1 MB bit-exact + 64B guards)
 *
 * Part B — Fair 5-Contender x 3-Workload Head-to-Head 1 MB Benchmark (21 alternating trials):
 *   - 3 diverse 1 MB workloads: W1_resp_mixed, W2_all_ctrl (100% control), W3_zero_ctrl (0% control)
 *   - 5 contenders (full 1 MB bit-exact oracle + intact 64B guards verified on EVERY contender):
 *       C1_noble_scalar_base         (Noble equality-tree scalar, Tier-A Unbounded ∀n, W^X mmap)
 *       C2_noble_scalar_ai_bitmask   (Noble AI bitmask scalar, Tier-A Unbounded ∀n, W^X mmap)
 *       C3_clang_o3_march_native_c   (Idiomatic C compiled with `clang -O3 -march=native`)
 *       C4_hand_avx2_c               (Hand-written AVX2 intrinsics C compiled with `clang -O3 -march=native`)
 *       C5_noble_tierA_proved_avx2   (Noble Tier-A Unbounded ∀n < 2^62 Lean-Proved AVX2 `.text`
 *                                     from `X86_64Avx2Sem.lean`, executed via strict W^X mmap,
 *                                     0 sorryAx, 0 library native axioms!)
 *
 * Part C — Expanded 19-Attack Hostile Red-Team Suite (100% REJECTED fail-closed):
 *   - Attacks 01–15 (all HW-47B/HW-48B attacks) PLUS:
 *       attack_16_path_swapped_lean_binary       (E_PCC_LEAN_BINARY_MISMATCH)
 *       attack_17_forged_manifest_plus_olean     (E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED / E_PCC_SOURCE_CLOSURE_MISMATCH)
 *       attack_18_aliased_rdi_rsi_and_stack_overlap (E_CALL_PRECOND_ALIASING / STACK_OVERLAP / WRAP / OUT_BYTES / 2^62 SCOPE)
 *       attack_19_forged_bounded_to_unbounded_record (E_REFINEMENT_TAMPERED)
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
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PINNED_LEAN_435_SHA256 =
  'f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c';
const ANCHORED_SOURCE_CLOSURE_BLAKE3 =
  '5482bd1ccc473caf5e1ab4b33b207c554c3469759594deea00e52c70b13463d1';

const MASK64 = (1n << 64n) - 1n;
const EXACT_MAX_ADMISSIBLE_LEN_STR = '4611686018427387903'; // 2^62 - 1
const EXACT_OVER_MAX_LEN_STR = '4611686018427387904'; // 2^62
const DIFF_TEST_LENGTHS = [0, 1, 2, 3, 4, 5, 17, 64, 4096, 1_048_576];
const FORGED_UNBOUNDED_MAX_LEN = 9_007_199_254_740_991;
const BENCH_TRIALS = 21;
const BENCH_REPS_PER_TRIAL = 32;
const BENCH_BUF_BYTES = 1_048_576; // 1 MiB
// Student-t two-sided 95% critical value for df = 20 (21 trials)
const T_CRIT_95_DF20 = 2.085963447;

function resolveProofDir() {
  const idx = process.argv.indexOf('--proof-dir');
  if (idx >= 0 && process.argv[idx + 1]) return path.resolve(process.argv[idx + 1]);
  if (process.env.NOBLE_PROOF_DIR) return path.resolve(process.env.NOBLE_PROOF_DIR);
  return path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
}

const PROOF_DIR = resolveProofDir();
const HW47_RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw47-loop3-resp-btv-receipt.json'
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw49-a-grade-simd-receipt.json'
);

// ============================================================================
// ALL 3 Real RESP Kernels (Baseline + HW-47B AI-Optimized Bitmask-Shift)
// ============================================================================

const BASELINE_KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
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
    writable_words: 1,
    description:
      'RESP wire byte-buffer sigil scanner (`$`, `+`, `:`, `-`) storing total sigil count to `out_stats[0]`',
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
    writable_words: 2,
    description:
      'Single-pass RESP wire lexer + multi-field `out_stats[0..1]` (wire digest + byte count) classifying RESP sigils & CRLF (`$`, `+`, `:`, `-`, CR, LF) and mixing XOR-add wire checksum',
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
// Subprocess, Compilation, W^X Runner, Fair 5-Contender Bench & ELF64 Helpers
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

function generateAllCtrlBuffer(len) {
  const ctrl = [36, 43, 58, 45, 42, 13, 10];
  const buf = Buffer.alloc(len);
  for (let i = 0; i < len; i++) buf[i] = ctrl[i % ctrl.length];
  return buf;
}

function generateZeroCtrlBuffer(len) {
  const alpha = Buffer.from('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_!');
  const buf = Buffer.alloc(len);
  for (let i = 0; i < len; i++) buf[i] = alpha[i % alpha.length];
  return buf;
}

const alignUp = (n, a) => (n + a - 1) & ~(a - 1);

function compileMemSsaToElf(ssaSource, fnName, workDir, tag) {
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
  assert.equal(optRes.status, 0, `opt -O3(${tag}) failed: ${optRes.stderr}`);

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
  assert.equal(llcObjRes.status, 0, `llc -O2(${tag}) failed: ${llcObjRes.stderr}`);

  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    objPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link(${tag}) failed: ${linkRes.stderr}`);

  return { ssaPath, llPath, optLlPath, objPath, soPath };
}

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
  if (hex_len == 0 || (hex_len & 1u) != 0 || hex_len > 16384) return NULL;
  size_t code_len = hex_len / 2;
  uint8_t code_buf[8192];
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
  if (argc != 8) return 2;
  size_t alloc_sz = 0;
  void *page = map_wx_code(argv[1], &alloc_sz);
  if (!page) return 3;
  mem_fn_t fn = (mem_fn_t)page;
  size_t n = (size_t)strtoull(argv[2], NULL, 10);
  int writable_words = atoi(argv[3]);

  uint8_t *raw_in = make_resp_buf(n);
  uint8_t *in_copy = (uint8_t *)malloc(n + 1);
  if (n > 0) memcpy(in_copy, raw_in + 64, n);

  uint8_t raw_stats[64 + 32 + 64];
  memset(raw_stats, 0xA5, sizeof(raw_stats));
  int64_t *stats = (int64_t *)(raw_stats + 64);
  stats[0] = strtoll(argv[4], NULL, 10);
  stats[1] = strtoll(argv[5], NULL, 10);
  stats[2] = strtoll(argv[6], NULL, 10);
  stats[3] = strtoll(argv[7], NULL, 10);
  int64_t init_stats[4] = { stats[0], stats[1], stats[2], stats[3] };

  int64_t ret = fn(raw_in + 64, stats, (int64_t)n);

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
`;
  fs.writeFileSync(cPath, cSrc, 'utf8');
  const res = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-Werror', cPath, '-o', binPath]);
  assert.equal(res.status, 0, `Failed compiling wx_mem_runner: ${res.stderr}`);
  return binPath;
}

/**
 * Compiles the fair 5-contender native benchmark harness:
 *  - C1_noble_scalar_base:       W^X mmap(RX) verified_text_bytes_hex
 *  - C2_noble_scalar_ai_bitmask: W^X mmap(RX) verified_text_bytes_hex
 *  - C3_clang_o3_march_native_c: separate translation unit compiled with `clang -O3 -march=native`
 *  - C4_hand_avx2_c:             separate translation unit with simdjson-style vpshufb AVX2 intrinsics
 *                                compiled with `clang -O3 -march=native -mavx2`
 *  - C5_noble_tierA_proved_avx2: W^X mmap(RX) Tier-A Lean-proved AVX2 `.text` from `X86_64Avx2Sem.lean`
 */
function buildFair5ContenderBench(workDir) {
  const c3Path = path.join(workDir, 'c3_idiomatic.c');
  const c3Obj = path.join(workDir, 'c3_idiomatic.o');
  const c4Path = path.join(workDir, 'c4_hand_avx2.c');
  const c4Obj = path.join(workDir, 'c4_hand_avx2.o');
  const mainPath = path.join(workDir, 'bench_5way_main.c');
  const binPath = path.join(workDir, 'bench_5way');

  // C3: Clean idiomatic C compiled with `clang -O3 -march=native` (full auto-vectorization enabled!)
  fs.writeFileSync(
    c3Path,
    `#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c3_clang_o3_march_native(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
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

  // C4: Textbook simdjson-style hand-written AVX2 vpshufb 2-table nibble classifier + scalar tail
  fs.writeFileSync(
    c4Path,
    `#include <immintrin.h>
#include <stdint.h>
#include <stddef.h>

__attribute__((noinline))
int64_t c4_hand_avx2(const uint8_t * restrict input, int64_t * restrict out_stats, int64_t n) {
  // Exact 2-nibble vpshufb lookup for {10=0x0A, 13=0x0D, 36=0x24, 42=0x2A, 43=0x2B, 45=0x2D, 58=0x3A}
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

  fs.writeFileSync(
    mainPath,
    `#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*mem_fn_t)(const uint8_t *, int64_t *, int64_t);

extern int64_t c3_clang_o3_march_native(const uint8_t * restrict, int64_t * restrict, int64_t);
extern int64_t c4_hand_avx2(const uint8_t * restrict, int64_t * restrict, int64_t);

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static void *map_wx_code(const char *hex, size_t *out_alloc_sz) {
  size_t hex_len = strlen(hex);
  if (hex_len == 0 || (hex_len & 1u) != 0 || hex_len > 32768) return NULL;
  size_t code_len = hex_len / 2;
  uint8_t *code_buf = (uint8_t *)malloc(code_len);
  if (!code_buf) return NULL;
  for (size_t i = 0; i < code_len; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) { free(code_buf); return NULL; }
    code_buf[i] = (uint8_t)((hi << 4) | lo);
  }
  long page_sz_raw = sysconf(_SC_PAGESIZE);
  if (page_sz_raw <= 0) { free(code_buf); return NULL; }
  size_t page_sz = (size_t)page_sz_raw;
  size_t alloc_sz = ((code_len + page_sz - 1) / page_sz) * page_sz;
  void *page = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) { free(code_buf); return NULL; }
  memset(page, 0xcc, alloc_sz);
  memcpy(page, code_buf, code_len);
  free(code_buf);
  if (mprotect(page, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
    munmap(page, alloc_sz);
    return NULL;
  }
  *out_alloc_sz = alloc_sz;
  return page;
}

static uint8_t *make_workload_buf(int workload_id, size_t n) {
  uint8_t *raw = NULL;
  if (posix_memalign((void **)&raw, 64, n + 128) != 0) return NULL;
  memset(raw, 0xA5, 64);
  memset(raw + 64 + n, 0xA5, 64);
  uint8_t *dst = raw + 64;
  if (workload_id == 0) {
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
  } else if (workload_id == 1) {
    const uint8_t ctrl[7] = { 36, 43, 58, 45, 42, 13, 10 };
    for (size_t i = 0; i < n; i++) dst[i] = ctrl[i % 7];
  } else {
    const char alpha[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_!";
    for (size_t i = 0; i < n; i++) dst[i] = (uint8_t)alpha[i % 64];
  }
  return raw;
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (p[i] != 0xA5) return 0;
  }
  return 1;
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
  // args: <c1_hex> <c2_hex> <c5_hex> <workload_id:0|1|2> <n_bytes> <trials> <reps>
  if (argc != 8) return 2;
  size_t sz1 = 0, sz2 = 0, sz5 = 0;
  void *p1 = map_wx_code(argv[1], &sz1);
  void *p2 = map_wx_code(argv[2], &sz2);
  void *p5 = map_wx_code(argv[3], &sz5);
  if (!p1 || !p2 || !p5) return 3;

  mem_fn_t fns[5] = {
    (mem_fn_t)p1,
    (mem_fn_t)p2,
    c3_clang_o3_march_native,
    c4_hand_avx2,
    (mem_fn_t)p5
  };
  const char *names[5] = {
    "C1_noble_scalar_base",
    "C2_noble_scalar_ai_bitmask",
    "C3_clang_o3_march_native_c",
    "C4_hand_avx2_c",
    "C5_noble_tierA_proved_avx2"
  };

  int workload_id = atoi(argv[4]);
  size_t n = (size_t)strtoull(argv[5], NULL, 10);
  int trials = atoi(argv[6]);
  int reps = atoi(argv[7]);
  if (trials <= 0 || trials > 128 || reps <= 0) return 4;

  uint8_t *raw_in = make_workload_buf(workload_id, n);
  uint8_t *in_copy = (uint8_t *)malloc(n + 1);
  if (!raw_in || !in_copy) return 5;
  memcpy(in_copy, raw_in + 64, n);

  uint8_t raw_stats[64 + 32 + 64];
  int64_t rets[5] = {0};
  int64_t stat0s[5] = {0};
  int guards_ok[5] = {1, 1, 1, 1, 1};

  // Correctness & guard check + warmup on every contender
  for (int c = 0; c < 5; c++) {
    memset(raw_stats, 0xA5, sizeof(raw_stats));
    int64_t *stats = (int64_t *)(raw_stats + 64);
    stats[0] = -1;
    stats[1] = 0x2222222222222222LL;
    stats[2] = 0x3333333333333333LL;
    stats[3] = 0x4444444444444444LL;
    int64_t r = fns[c](raw_in + 64, stats, (int64_t)n);
    rets[c] = r;
    stat0s[c] = stats[0];
    if (!check_guard(raw_in, 64) || !check_guard(raw_in + 64 + n, 64)) guards_ok[c] = 0;
    if (memcmp(raw_in + 64, in_copy, n) != 0) guards_ok[c] = 0;
    if (!check_guard(raw_stats, 64) || !check_guard(raw_stats + 64 + 32, 64)) guards_ok[c] = 0;
    if (stats[1] != 0x2222222222222222LL || stats[2] != 0x3333333333333333LL || stats[3] != 0x4444444444444444LL) {
      guards_ok[c] = 0;
    }
    for (int w = 0; w < 4; w++) {
      volatile int64_t sink = fns[c](raw_in + 64, stats, (int64_t)n);
      (void)sink;
    }
  }

  double times_ms[5][128];
  volatile int64_t anti_dce = 0;
  for (int t = 0; t < trials; t++) {
    for (int k = 0; k < 5; k++) {
      int c = (k + t) % 5; // alternating rotating schedule per trial
      int64_t *stats = (int64_t *)(raw_stats + 64);
      double t0 = now_ms();
      int64_t acc = 0;
      for (int r = 0; r < reps; r++) {
        acc += fns[c](raw_in + 64, stats, (int64_t)n);
      }
      double t1 = now_ms();
      anti_dce ^= acc;
      times_ms[c][t] = (t1 - t0) / (double)reps;
    }
  }
  (void)anti_dce;

  printf("{\\"workload_id\\":%d,\\"n\\":%zu,\\"trials\\":%d,\\"reps\\":%d,\\"contenders\\":[",
         workload_id, n, trials, reps);
  for (int c = 0; c < 5; c++) {
    printf("%s{\\"id\\":\\"%s\\",\\"ret\\":\\"%" PRId64 "\\",\\"stats0\\":\\"%" PRId64 "\\",\\"guards_intact\\":%s,\\"trial_ms\\":[",
           c > 0 ? "," : "", names[c], rets[c], stat0s[c], guards_ok[c] ? "true" : "false");
    for (int t = 0; t < trials; t++) {
      printf("%s%.6f", t > 0 ? "," : "", times_ms[c][t]);
    }
    printf("]}");
  }
  printf("]}\\n");

  free(in_copy);
  free(raw_in);
  munmap(p1, sz1);
  munmap(p2, sz2);
  munmap(p5, sz5);
  return 0;
}
`,
    'utf8'
  );

  const r3 = runCmd(CLANG_BIN, ['-O3', '-march=native', '-Wall', '-Wextra', '-Werror', '-c', c3Path, '-o', c3Obj]);
  assert.equal(r3.status, 0, `Failed compiling C3 (clang -O3 -march=native): ${r3.stderr}`);
  const r4 = runCmd(CLANG_BIN, ['-O3', '-march=native', '-mavx2', '-Wall', '-Wextra', '-Werror', '-c', c4Path, '-o', c4Obj]);
  assert.equal(r4.status, 0, `Failed compiling C4 (hand AVX2): ${r4.stderr}`);
  const rm = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-Werror', mainPath, c3Obj, c4Obj, '-o', binPath]);
  assert.equal(rm.status, 0, `Failed linking 5-contender bench harness: ${rm.stderr}`);
  return binPath;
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
  const q1 = s[Math.floor(s.length * 0.25)];
  const q3 = s[Math.floor(s.length * 0.75)];
  return q3 - q1;
}

function pairedRatioCi95(baseTrials, candTrials) {
  assert.equal(baseTrials.length, candTrials.length);
  const n = baseTrials.length;
  const ratios = [];
  const logRatios = [];
  const deltas = [];
  for (let i = 0; i < n; i++) {
    const r = baseTrials[i] / candTrials[i];
    ratios.push(r);
    logRatios.push(Math.log(r));
    deltas.push(baseTrials[i] - candTrials[i]);
  }
  const meanLog = logRatios.reduce((a, b) => a + b, 0) / n;
  const varLog =
    logRatios.reduce((acc, x) => acc + (x - meanLog) * (x - meanLog), 0) / (n - 1);
  const seLog = Math.sqrt(varLog / n);
  const ratioGeomean = Math.exp(meanLog);
  const ratioCiLow = Math.exp(meanLog - T_CRIT_95_DF20 * seLog);
  const ratioCiHigh = Math.exp(meanLog + T_CRIT_95_DF20 * seLog);

  const meanDelta = deltas.reduce((a, b) => a + b, 0) / n;
  const varDelta =
    deltas.reduce((acc, x) => acc + (x - meanDelta) * (x - meanDelta), 0) / (n - 1);
  const seDelta = Math.sqrt(varDelta / n);

  return {
    median_speedup: Number((median(baseTrials) / median(candTrials)).toFixed(4)),
    geomean_paired_speedup: Number(ratioGeomean.toFixed(4)),
    paired_speedup_ci95: [Number(ratioCiLow.toFixed(4)), Number(ratioCiHigh.toFixed(4))],
    paired_delta_ms_mean: Number(meanDelta.toFixed(6)),
    paired_delta_ms_ci95: [
      Number((meanDelta - T_CRIT_95_DF20 * seDelta).toFixed(6)),
      Number((meanDelta + T_CRIT_95_DF20 * seDelta).toFixed(6)),
    ],
  };
}

function verifyWxMmapAllLengths(wxBin, verifiedHex, kernel, label) {
  const results = [];
  for (const len of DIFF_TEST_LENGTHS) {
    const buf = generateRespWireBuffer(len);
    const initStats = [
      1469598103934665603n,
      0x2222222222222222n,
      0x3333333333333333n,
      0x4444444444444444n,
    ];
    const expected = kernel.jsOracle(buf, initStats, len);
    const res = runCmd(wxBin, [
      verifiedHex,
      String(len),
      String(kernel.writable_words),
      ...initStats.map((x) => x.toString()),
    ]);
    assert.equal(
      res.status,
      0,
      `wx_mem_runner failed for ${label} (n=${len}): ${res.stdout} ${res.stderr}`
    );
    const j = parseJsonOrThrow(res.stdout, `wx_verify(${label}, n=${len})`);
    assert.equal(j.guards_intact, true, `Guard bytes corrupted for ${label} (n=${len})!`);
    assert.equal(
      BigInt(j.ret),
      expected.ret,
      `ret mismatch for ${label} (n=${len}): got ${j.ret}, exp ${expected.ret}`
    );
    for (let w = 0; w < 4; w++) {
      assert.equal(
        BigInt(j.stats[w]),
        expected.stats[w],
        `out_stats[${w}] mismatch for ${label} (n=${len}): got ${j.stats[w]}, exp ${expected.stats[w]}`
      );
    }
    results.push({
      n: len,
      ret: j.ret,
      stats0: j.stats[0],
      stats1: j.stats[1],
      guards_intact: true,
      oracle_exact: true,
    });
  }
  return results;
}

function parseElfSections(elfBuf) {
  const phoff = Number(elfBuf.readBigUInt64LE(32));
  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const phentsize = elfBuf.readUInt16LE(54);
  const phnum = elfBuf.readUInt16LE(56);
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const sections = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    sections.push({
      idx: i,
      sh_name: elfBuf.readUInt32LE(off),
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
  const shstrSec = sections[shstrndx];
  const shstrBuf = elfBuf.subarray(
    Number(shstrSec.sh_offset),
    Number(shstrSec.sh_offset + shstrSec.sh_size)
  );
  const readName = (buf, off) => {
    let end = off;
    while (end < buf.length && buf[end] !== 0) end++;
    return buf.subarray(off, end).toString('utf8');
  };
  for (const s of sections) s.name = readName(shstrBuf, s.sh_name);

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

function forgeMatchingMemV3UnboundedNote(soPath, ssaPath, ssaSource, kernel, leanVersion, env) {
  const probe = runCmd(
    GPU_LOWER_BIN,
    [
      'verify-mem-pcc',
      '--elf',
      soPath,
      '--expected-ssa',
      ssaPath,
      '--fn',
      kernel.fn_name,
      '--proof-mode',
      'unbounded',
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ],
    { env }
  );
  assert.notEqual(probe.status, 0, `Probe on un-noted ${soPath} unexpectedly passed`);
  const probeJson = parseJsonOrThrow(probe.stdout, `probe(${soPath})`);
  assert.equal(probeJson.error_code, 'E_PCC_NOTE_MISSING', `Unexpected probe error: ${probe.stdout}`);

  const soBuf = fs.readFileSync(soPath);
  const sym = extractDynsymFunctionBytes(soBuf, kernel.fn_name);
  const note = {
    schema: 'noble-pcc-mem-btv/v3',
    fn_name: kernel.fn_name,
    text_bytes_hex: sym.hex,
    text_blake3: probeJson.text_blake3,
    ssa_source: ssaSource,
    ssa_blake3: probeJson.ssa_blake3,
    bounded_lengths: [],
    max_unroll: 8,
    fuel: 512,
    writable_buf_params: ['%out_stats'],
    lean_version: leanVersion,
    verified_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    proof_cache_key: '0'.repeat(64),
    assurance_tier:
      'Tier A (memory+unbounded-loop ∀n, System V ABI + poison flags + caller-memory frame condition, inductive loop-invariant BTV via Lean 4.35 ofReduceBool)',
    frame_condition_proved: true,
    btv_proved: true,
    proof_scope: {
      kind: 'unbounded',
      max_admissible_len: FORGED_UNBOUNDED_MAX_LEN,
      max_admissible_len_str: String(FORGED_UNBOUNDED_MAX_LEN),
    },
    unbounded_loop_spec: {
      loop_bound_param: '%n',
      max_admissible_len: FORGED_UNBOUNDED_MAX_LEN,
      max_admissible_len_str: String(FORGED_UNBOUNDED_MAX_LEN),
      writable_words: kernel.writable_words,
      invariant_kind: 'x86_64_loop_inv_inductive_v1',
    },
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
  out.writeUInt32LE(execPh.p_flags | 2, execPh.phdrOff + 4);
  return out;
}

/**
 * Verifies `X86_64Avx2Sem.lean` directly with pinned Lean 4.35.0 (0 sorryAx, 0 library native axioms)
 * and extracts the verified `k1Avx2Bytes` machine-code hex slice + audited theorem axiom list.
 */
function verifyAndExtractTierAAvx2Binary(proofDir, workDir, baseOleanEntryDir) {
  const avx2Path = path.join(proofDir, 'X86_64Avx2Sem.lean');
  assert.ok(fs.existsSync(avx2Path), `Missing Tier-A AVX2 proof module: ${avx2Path}`);

  // Verify the pinned Lean binary SHA-256 before running
  const leanSha = sha256File(LEAN_BIN);
  assert.equal(leanSha, PINNED_LEAN_435_SHA256, `Lean binary SHA-256 mismatch: ${leanSha}`);

  const avx2B3 = runCmd('b3sum', [avx2Path]);
  assert.equal(avx2B3.status, 0, `b3sum failed on X86_64Avx2Sem.lean: ${avx2B3.stderr}`);
  const avx2Blake3 = avx2B3.stdout.trim().split(/\s+/)[0];

  const oleanDir = path.join(workDir, 'avx2_olean');
  fs.mkdirSync(oleanDir, { mode: 0o700 });
  const leanPathEnv = baseOleanEntryDir ? `${oleanDir}:${baseOleanEntryDir}` : oleanDir;
  const t0 = Date.now();
  const outOlean = path.join(oleanDir, 'X86_64Avx2Sem.olean');
  const compRes = runCmd(LEAN_BIN, ['-R', proofDir, '-o', outOlean, avx2Path], {
    env: { ...process.env, LEAN_PATH: leanPathEnv },
  });
  assert.equal(compRes.status, 0, `Lean 4.35 failed compiling X86_64Avx2Sem.lean:\n${compRes.stdout}\n${compRes.stderr}`);

  // Programmatically inspect `X86_64Avx2Sem.k1Avx2Bytes` AND audit all core unbounded AVX2 theorems!
  const auditPath = path.join(workDir, 'AuditAvx2.lean');
  fs.writeFileSync(
    auditPath,
    `import Lean
import X86_64Avx2Sem

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let hex := String.join (X86_64Avx2Sem.k1Avx2Bytes.map fun b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d hi, d lo])
  IO.println s!"AVX2_BYTES_HEX:{hex}"
  IO.println s!"AVX2_BYTES_LEN:{X86_64Avx2Sem.k1Avx2Bytes.length}"
  let env ← getEnv
  let thms := [
    \`X86_64Avx2Sem.k1_avx2_unbounded_refines,
    \`X86_64Avx2Sem.execX86Avx2Abi_frame_preserved,
    \`X86_64Avx2Sem.k1_avx2_boundary_lengths_refines,
    \`X86_64Avx2Sem.k1_avx2_call_contract_sound,
    \`X86_64Avx2Sem.k1_avx2_cross_refines_unbounded
  ]
  for thmName in thms do
    let some _ := env.find? thmName
      | throwError s!"E_AVX2_THM_MISSING: {thmName}"
    let axioms ← Lean.collectAxioms thmName
    let axList := String.intercalate "," (axioms.toList.map Name.toString)
    IO.println s!"AVX2_THM:{thmName}:[{axList}]"
`,
    'utf8'
  );
  const auditRes = runCmd(LEAN_BIN, [auditPath], {
    env: { ...process.env, LEAN_PATH: leanPathEnv },
  });
  const elapsedMs = Date.now() - t0;
  assert.equal(auditRes.status, 0, `AuditAvx2.lean failed:\n${auditRes.stdout}\n${auditRes.stderr}`);

  const hexMatch = auditRes.stdout.match(/^AVX2_BYTES_HEX:([0-9a-f]+)$/m);
  const lenMatch = auditRes.stdout.match(/^AVX2_BYTES_LEN:(\d+)$/m);
  assert.ok(hexMatch && lenMatch, `Unexpected AuditAvx2 output:\n${auditRes.stdout}`);

  const bytesHex = hexMatch[1];
  const byteLen = Number(lenMatch[1]);
  assert.equal(bytesHex.length, byteLen * 2);

  const stdSet = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  const pureKernelThms = new Set([
    'X86_64Avx2Sem.k1_avx2_unbounded_refines',
    'X86_64Avx2Sem.execX86Avx2Abi_frame_preserved',
    'X86_64Avx2Sem.k1_avx2_boundary_lengths_refines',
    'X86_64Avx2Sem.k1_avx2_call_contract_sound',
  ]);
  const auditedTheorems = {};
  for (const line of auditRes.stdout.split('\n')) {
    const m = line.match(/^AVX2_THM:([^:]+):\[(.*)\]$/);
    if (!m) continue;
    const nm = m[1].trim();
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    assert.ok(!axs.includes('sorryAx'), `sorryAx detected in ${nm}!`);
    if (pureKernelThms.has(nm)) {
      const nonStd = axs.filter((a) => !stdSet.has(a));
      assert.equal(
        nonStd.length,
        0,
        `Expected ZERO library/native axioms on pure-kernel AVX2 theorem ${nm}, got: ${JSON.stringify(nonStd)}`
      );
    }
    auditedTheorems[nm] = axs;
  }
  const mainThm = 'X86_64Avx2Sem.k1_avx2_unbounded_refines';
  assert.ok(auditedTheorems[mainThm], `Missing audited theorem ${mainThm}`);

  const rawBinPath = path.join(workDir, 'k1Avx2Bytes.bin');
  fs.writeFileSync(rawBinPath, Buffer.from(bytesHex, 'hex'));
  const binB3 = runCmd('b3sum', [rawBinPath]);
  assert.equal(binB3.status, 0);
  const textBlake3 = binB3.stdout.trim().split(/\s+/)[0];

  return {
    proof_file: 'X86_64Avx2Sem.lean',
    proof_sha256: sha256File(avx2Path),
    proof_blake3: avx2Blake3,
    theorem_name: mainThm,
    audited_theorems: auditedTheorems,
    bytes_hex: bytesHex,
    text_size_bytes: byteLen,
    text_blake3: textBlake3,
    axioms: auditedTheorems[mainThm],
    standard_axioms_count: auditedTheorems[mainThm].length,
    consumer_native_axioms_count: 0,
    library_native_axioms_count: 0,
    sorry_ax_count: 0,
    lean_ms: elapsedMs,
  };
}

// ============================================================================
// Main GPU-HW-49B End-to-End Verification, Fair 5-Contender Bench & 19-Attack Driver
// ============================================================================

function main() {
  const startAll = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower: ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35: ${LEAN_BIN}`);
  for (const lf of ['NobleMemSem.lean', 'X86_64MemSem.lean', 'X86_64LoopInv.lean', 'X86_64Avx2Sem.lean']) {
    assert.ok(fs.existsSync(path.join(PROOF_DIR, lf)), `Missing ${lf} in ${PROOF_DIR}`);
  }
  assert.ok(fs.existsSync(HW47_RECEIPT_PATH), `Missing HW-47 receipt: ${HW47_RECEIPT_PATH}`);
  const hw47 = JSON.parse(fs.readFileSync(HW47_RECEIPT_PATH, 'utf8'));

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw49-agrade-simd-'));
  const privateCacheDir = path.join(workDir, 'private_0700_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.chmodSync(privateCacheDir, 0o700);
  const verifyEnv = {
    ...process.env,
    NOBLE_PCC_CACHE_DIR: privateCacheDir,
    NOBLE_LLVM21_BIN_DIR: LLVM21_BIN,
    NOBLE_ALIVE2_BIN: ALIVE2_BIN,
  };

  const wxBin = buildWxMemRunner(workDir);
  const storePath = path.join(workDir, 'hw49-scoped-refinement-store.json');

  console.log(`[HW-49B] Work dir:       ${workDir}`);
  console.log(`[HW-49B] Proof dir:      ${PROOF_DIR}`);
  console.log(`[HW-49B] Private cache:  ${privateCacheDir} (0700)`);
  console.log(`[HW-49B] Lean SHA-256:   ${sha256File(LEAN_BIN)}`);

  // ============================================================================
  // PART A: Zero-Library-Axiom Unbounded ∀n Verification + Exact 2^62-1 / 2^62 Gate
  // ============================================================================
  let leanVersion = '';
  let semanticsBlake3 = '';
  let tcbDisclosure = null;
  let pinnedOleanMap = null;
  let pinnedOleanCsv = '';
  let totalWxVectors = 0;
  let totalSorryCount = 0;

  let anchorKernel = null;
  let anchorBaselinePcc = null;
  let anchorBaselineSsaPath = null;
  let k1BaseHex = null;
  let k1FastHex = null;
  let k1RegRecord = null;
  let k1StoreBlake3 = null;

  const kernelReports = [];
  const storeReports = [];
  let coldVerifyReport = null;

  for (const kernel of BASELINE_KERNELS) {
    const hw47Entry = hw47.kernels.find((k) => k.id === kernel.id);
    assert.ok(hw47Entry?.promoted?.candidate_ssa, `Missing HW-47B promoted SSA for ${kernel.id}`);
    const variants = [
      { kind: 'baseline', ssa: kernel.baseline_ssa },
      { kind: 'ai_optimized', ssa: hw47Entry.promoted.candidate_ssa },
    ];

    const variantReports = {};
    const compiledByKind = {};
    const verifyByKind = {};

    for (const v of variants) {
      const tag = `${kernel.id}_${v.kind}`;
      console.log(`\n=== [Part A: ${tag}] Unbounded ∀n Zero-Library-Axiom Prove + Verify ===`);
      const comp = compileMemSsaToElf(v.ssa, kernel.fn_name, workDir, tag);
      compiledByKind[v.kind] = comp;

      const pccSo = path.join(workDir, `${tag}.pcc.so`);
      const proveArgs = [
        'prove-mem-btv',
        '--elf',
        comp.soPath,
        '--ssa',
        comp.ssaPath,
        '--fn',
        kernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--expected-lean-sha256',
        PINNED_LEAN_435_SHA256,
        '--expected-source-closure',
        ANCHORED_SOURCE_CLOSURE_BLAKE3,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--out-elf',
        pccSo,
      ];
      const proveRes = runCmd(GPU_LOWER_BIN, proveArgs, { env: verifyEnv });
      assert.equal(
        proveRes.status,
        0,
        `prove-mem-btv(unbounded) failed for ${tag}:\n${proveRes.stdout}\n${proveRes.stderr}`
      );
      const proveJ = parseJsonOrThrow(proveRes.stdout, `prove-mem-btv(${tag})`);
      assert.equal(proveJ.proved, true);
      assert.equal(proveJ.schema, 'noble-pcc-mem-btv/v3');
      assert.equal(proveJ.proof_mode, 'unbounded');
      assert.equal(proveJ.proof_scope.kind, 'unbounded');
      assert.equal(proveJ.proof_scope.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(proveJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(proveJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(proveJ.source_closure_anchored, true);
      assert.equal(proveJ.semantics_blake3, ANCHORED_SOURCE_CLOSURE_BLAKE3);
      assert.equal(proveJ.library_native_axioms_count, 0, `${tag} MUST have 0 library native axioms!`);
      assert.equal(proveJ.standard_axioms_count, 3);
      assert.equal(proveJ.consumer_native_axioms_count, 1);
      assert.equal(proveJ.total_axioms_count, 4);
      assert.ok(!proveJ.axioms.includes('sorryAx'), `sorryAx detected in ${tag}!`);

      leanVersion = proveJ.lean_version;
      semanticsBlake3 = proveJ.semantics_blake3;
      if (!pinnedOleanMap) {
        pinnedOleanMap = proveJ.olean_module_blake3;
        pinnedOleanCsv = Object.entries(pinnedOleanMap)
          .map(([m, h]) => `${m}=${h}`)
          .join(',');
      }

      const verifyRes = runCmd(
        GPU_LOWER_BIN,
        [
          'verify-mem-pcc',
          '--elf',
          pccSo,
          '--expected-ssa',
          comp.ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'unbounded',
          '--expected-lean-sha256',
          PINNED_LEAN_435_SHA256,
          '--expected-source-closure',
          ANCHORED_SOURCE_CLOSURE_BLAKE3,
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
        `verify-mem-pcc(unbounded) failed for ${tag}:\n${verifyRes.stdout}\n${verifyRes.stderr}`
      );
      const verifyJ = parseJsonOrThrow(verifyRes.stdout, `verify-mem-pcc(${tag})`);
      assert.equal(verifyJ.verified, true);
      assert.equal(verifyJ.schema, 'noble-pcc-mem-btv/v3');
      assert.equal(verifyJ.proof_mode, 'unbounded');
      assert.equal(verifyJ.proof_scope.kind, 'unbounded');
      assert.equal(verifyJ.proof_scope.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
      assert.equal(verifyJ.lean_binary_sha256, PINNED_LEAN_435_SHA256);
      assert.equal(verifyJ.source_closure_anchored, true);
      assert.equal(verifyJ.olean_manifest_pinned, true);
      assert.equal(verifyJ.olean_cache_mode, 'private_0700_pinned_blake3_authenticated');
      assert.equal(verifyJ.library_native_axioms_count, 0);
      assert.equal(verifyJ.consumer_native_axioms_count, 1);
      assert.equal(verifyJ.standard_axioms_count, 3);
      assert.equal(verifyJ.total_axioms_count, 4);
      assert.notEqual(verifyJ.audit_nonce, proveJ.audit_nonce);
      assert.ok(!verifyJ.axioms.includes('sorryAx'));
      tcbDisclosure = verifyJ.tcb_disclosure;
      totalSorryCount += verifyJ.axioms.filter((a) => a === 'sorryAx').length;
      verifyByKind[v.kind] = { verifyJ, pccSo };

      if (kernel.id === 'K1_resp_wire_ctrl_scan' && v.kind === 'baseline') {
        k1BaseHex = verifyJ.verified_text_bytes_hex;
      }
      if (kernel.id === 'K1_resp_wire_ctrl_scan' && v.kind === 'ai_optimized') {
        k1FastHex = verifyJ.verified_text_bytes_hex;
      }

      const wxVecs = verifyWxMmapAllLengths(wxBin, verifyJ.verified_text_bytes_hex, kernel, tag);
      totalWxVectors += wxVecs.length;
      console.log(
        `  [PASS] ${tag}: PROVED (${proveJ.lean_ms}ms) & VERIFIED (${verifyJ.lean_ms}ms), 0 lib axioms (${verifyJ.total_axioms_count} total), ${verifyJ.text_size_bytes}B .text, ${wxVecs.length}/${wxVecs.length} W^X vectors`
      );

      if (kernel.id === 'K1_resp_wire_ctrl_scan' && v.kind === 'ai_optimized') {
        console.log(`  [Cold Verify] Running --cold-verify on ${tag}...`);
        const coldRes = runCmd(
          GPU_LOWER_BIN,
          [
            'verify-mem-pcc',
            '--elf',
            pccSo,
            '--expected-ssa',
            comp.ssaPath,
            '--fn',
            kernel.fn_name,
            '--proof-mode',
            'unbounded',
            '--cold-verify',
            '--expected-lean-sha256',
            PINNED_LEAN_435_SHA256,
            '--expected-source-closure',
            ANCHORED_SOURCE_CLOSURE_BLAKE3,
            '--proof-dir',
            PROOF_DIR,
            '--lean-bin',
            LEAN_BIN,
          ],
          { env: verifyEnv }
        );
        assert.equal(coldRes.status, 0, `--cold-verify failed:\n${coldRes.stdout}\n${coldRes.stderr}`);
        const coldJ = parseJsonOrThrow(coldRes.stdout, `cold-verify(${tag})`);
        assert.equal(coldJ.verified, true);
        assert.equal(coldJ.olean_cache_mode, 'cold_ephemeral');
        assert.equal(coldJ.library_native_axioms_count, 0);
        assert.equal(coldJ.total_axioms_count, 4);
        coldVerifyReport = {
          kernel: tag,
          verified: true,
          olean_cache_mode: coldJ.olean_cache_mode,
          lean_ms: coldJ.lean_ms,
          lean_binary_sha256: coldJ.lean_binary_sha256,
          source_closure_anchored: coldJ.source_closure_anchored,
          library_native_axioms_count: coldJ.library_native_axioms_count,
          consumer_native_axioms_count: coldJ.consumer_native_axioms_count,
          total_axioms_count: coldJ.total_axioms_count,
          audit_nonce: coldJ.audit_nonce,
          stmt_blake3: coldJ.stmt_blake3,
        };
      }

      if (kernel.fn_name === 'resp_sigil_scan' && v.kind === 'baseline') {
        anchorKernel = kernel;
        anchorBaselinePcc = pccSo;
        anchorBaselineSsaPath = comp.ssaPath;
      }

      variantReports[v.kind] = {
        schema: verifyJ.schema,
        proof_mode: verifyJ.proof_mode,
        proof_scope: {
          kind: verifyJ.proof_scope.kind,
          max_admissible_len_str: verifyJ.proof_scope.max_admissible_len_str,
        },
        text_size_bytes: verifyJ.text_size_bytes,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        proof_cache_key: verifyJ.proof_cache_key,
        prove_lean_ms: proveJ.lean_ms,
        verify_lean_ms: verifyJ.lean_ms,
        lean_binary_sha256: verifyJ.lean_binary_sha256,
        source_closure_anchored: verifyJ.source_closure_anchored,
        olean_manifest_pinned: verifyJ.olean_manifest_pinned,
        olean_cache_mode: verifyJ.olean_cache_mode,
        audit_nonce: verifyJ.audit_nonce,
        stmt_blake3: verifyJ.stmt_blake3,
        axioms: verifyJ.axioms,
        standard_axioms_count: verifyJ.standard_axioms_count,
        consumer_native_axioms_count: verifyJ.consumer_native_axioms_count,
        library_native_axioms_count: verifyJ.library_native_axioms_count,
        total_axioms_count: verifyJ.total_axioms_count,
        frame_condition_proved: verifyJ.frame_condition_proved,
        wx_mmap_lengths_verified: DIFF_TEST_LENGTHS,
        wx_mmap_1mb_vector: wxVecs[wxVecs.length - 1],
      };
    }

    // Register Unbounded refinement record WITH content-addressed stmt_blake3 & required_out_bytes!
    const requiredOutBytes = kernel.writable_words * 8;
    const regRes = runCmd(
      GPU_LOWER_BIN,
      [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        compiledByKind.baseline.ssaPath,
        '--impl',
        compiledByKind.ai_optimized.ssaPath,
        '--fn',
        kernel.fn_name,
        '--unroll',
        '4',
        '--assurance-tier',
        verifyByKind.ai_optimized.verifyJ.assurance_tier,
        '--pcc-cache-key',
        verifyByKind.ai_optimized.verifyJ.proof_cache_key,
        '--stmt-blake3',
        verifyByKind.ai_optimized.verifyJ.stmt_blake3,
        '--required-out-bytes',
        String(requiredOutBytes),
        '--proof-scope',
        'unbounded',
      ],
      { env: verifyEnv }
    );
    assert.equal(regRes.status, 0, `register-refinement(${kernel.id}) failed:\n${regRes.stdout}\n${regRes.stderr}`);
    const regJ = parseJsonOrThrow(regRes.stdout, `register-refinement(${kernel.id})`);
    assert.equal(regJ.verified, true);
    assert.equal(regJ.proof_scope.kind, 'unbounded');
    assert.equal(regJ.proof_scope.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
    assert.equal(regJ.record.stmt_blake3, verifyByKind.ai_optimized.verifyJ.stmt_blake3);
    assert.equal(regJ.record.required_out_bytes, requiredOutBytes);

    if (kernel.id === 'K1_resp_wire_ctrl_scan') {
      k1RegRecord = regJ.record;
      k1StoreBlake3 = regJ.store_blake3;
    }

    // Verify exact u64 boundary via resolve-and-check-call:
    //   ACCEPT 4611686018427387903 (2^62 - 1) and REJECT 4611686018427387904 (2^62)!
    const okBoundary = runCmd(GPU_LOWER_BIN, [
      'resolve-and-check-call',
      '--store',
      storePath,
      '--target-hash',
      regJ.record.target_ref_hash,
      '--pin',
      regJ.record.impl_fast_hash,
      '--rdi',
      '0x10000000',
      '--rsi',
      '0x5000000000000000',
      '--rdx-len',
      EXACT_MAX_ADMISSIBLE_LEN_STR,
      '--out-bytes',
      String(requiredOutBytes),
      '--rsp',
      '0x7fffffff00000000',
      '--stack-bytes',
      '4096',
      '--expected-stmt-blake3',
      regJ.record.stmt_blake3,
    ]);
    assert.equal(
      okBoundary.status,
      0,
      `resolve-and-check-call MUST accept exact 2^62-1 (${EXACT_MAX_ADMISSIBLE_LEN_STR}): ${okBoundary.stdout}`
    );
    const okBoundaryJ = parseJsonOrThrow(okBoundary.stdout, `resolve-and-check-call(2^62-1)`);
    assert.equal(okBoundaryJ.call_admitted, true);
    assert.equal(okBoundaryJ.max_admissible_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);
    assert.equal(okBoundaryJ.call_contract.rdx_len_str, EXACT_MAX_ADMISSIBLE_LEN_STR);

    const rejBoundary = runCmd(GPU_LOWER_BIN, [
      'resolve-and-check-call',
      '--store',
      storePath,
      '--target-hash',
      regJ.record.target_ref_hash,
      '--pin',
      regJ.record.impl_fast_hash,
      '--rdi',
      '0x10000000',
      '--rsi',
      '0x5000000000000000',
      '--rdx-len',
      EXACT_OVER_MAX_LEN_STR,
      '--out-bytes',
      String(requiredOutBytes),
      '--rsp',
      '0x7fffffff00000000',
      '--stack-bytes',
      '4096',
    ]);
    assert.notEqual(rejBoundary.status, 0, `resolve-and-check-call MUST reject 2^62 (${EXACT_OVER_MAX_LEN_STR})!`);
    const rejBoundaryJ = parseJsonOrThrow(rejBoundary.stdout, `resolve-and-check-call(2^62)`);
    assert.equal(rejBoundaryJ.code, 'E_REFINEMENT_SCOPE_EXCEEDED');

    storeReports.push({
      kernel: kernel.id,
      relation: regJ.relation,
      proof_scope: {
        kind: regJ.proof_scope.kind,
        max_admissible_len_str: regJ.proof_scope.max_admissible_len_str,
      },
      stmt_blake3: regJ.record.stmt_blake3,
      required_out_bytes: requiredOutBytes,
      target_ref_hash: regJ.record.target_ref_hash,
      impl_fast_hash: regJ.record.impl_fast_hash,
      record_blake3: regJ.record.record_blake3,
      store_blake3: regJ.store_blake3,
      exact_u64_boundary_check: {
        accepted_2_62_minus_1: EXACT_MAX_ADMISSIBLE_LEN_STR,
        rejected_2_62: EXACT_OVER_MAX_LEN_STR,
        rejected_code: rejBoundaryJ.code,
      },
    });

    kernelReports.push({
      id: kernel.id,
      fn_name: kernel.fn_name,
      description: kernel.description,
      baseline: variantReports.baseline,
      ai_optimized: variantReports.ai_optimized,
    });
  }

  // Register Bounded [0,1,2,4] control store for Attack 14 & Attack 19
  const boundedStorePath = path.join(workDir, 'hw49-bounded-control-store.json');
  const k2 = BASELINE_KERNELS[1];
  const k2Hw47 = hw47.kernels.find((k) => k.id === k2.id);
  const k2BaseSsa = path.join(workDir, 'bounded_ctrl_ref.nssa');
  const k2FastSsa = path.join(workDir, 'bounded_ctrl_impl.nssa');
  fs.writeFileSync(k2BaseSsa, k2.baseline_ssa, 'utf8');
  fs.writeFileSync(k2FastSsa, k2Hw47.promoted.candidate_ssa, 'utf8');
  const regBoundedRes = runCmd(
    GPU_LOWER_BIN,
    [
      'register-refinement',
      '--store',
      boundedStorePath,
      '--ref',
      k2BaseSsa,
      '--impl',
      k2FastSsa,
      '--fn',
      k2.fn_name,
      '--unroll',
      '4',
      '--required-out-bytes',
      '8',
      '--proof-scope',
      'bounded:0,1,2,4',
    ],
    { env: verifyEnv }
  );
  assert.equal(regBoundedRes.status, 0, `register-refinement(bounded) failed: ${regBoundedRes.stdout}`);
  const regBoundedJ = parseJsonOrThrow(regBoundedRes.stdout, 'register-refinement(bounded)');

  // ============================================================================
  // PART B: Fair 5-Contender x 3-Workload Head-to-Head 1 MB Benchmark
  // ============================================================================
  console.log('\n=== [Part B] Verifying Tier-A Unbounded AVX2 Binary + Fair 5-Contender x 3-Workload 1 MB Race ===');
  const cachedEntries = fs.readdirSync(privateCacheDir);
  assert.ok(cachedEntries.length > 0, 'Expected populated base .olean cache entry');
  const baseOleanEntryDir = path.join(privateCacheDir, cachedEntries[0]);
  const avx2Proof = verifyAndExtractTierAAvx2Binary(PROOF_DIR, workDir, baseOleanEntryDir);
  console.log(
    `  [PASS] Tier-A AVX2 PROVED (${avx2Proof.theorem_name}): ${avx2Proof.text_size_bytes}B .text, 0 sorryAx, 0 library native axioms (${avx2Proof.axioms.join(', ')}), ${avx2Proof.lean_ms}ms`
  );

  // Also verify C5_noble_tierA_proved_avx2 via wx_mem_runner across ALL 10 differential lengths (0..1MB)!
  const avx2WxVecs = verifyWxMmapAllLengths(wxBin, avx2Proof.bytes_hex, BASELINE_KERNELS[0], 'C5_noble_tierA_proved_avx2');
  totalWxVectors += avx2WxVecs.length;
  console.log(
    `  [PASS] C5_noble_tierA_proved_avx2 W^X mmap differential: ${avx2WxVecs.length}/${avx2WxVecs.length} lengths (0..1MB bit-exact + guards intact)`
  );

  const benchBin = buildFair5ContenderBench(workDir);
  const workloads = [
    { id: 0, name: 'W1_resp_mixed', description: 'Realistic mixed RESP protocol traffic (1 MiB)', gen: generateRespWireBuffer },
    { id: 1, name: 'W2_all_ctrl', description: '100% RESP control bytes cycling {$,+,:,-,*,CR,LF} (1 MiB)', gen: generateAllCtrlBuffer },
    { id: 2, name: 'W3_zero_ctrl', description: '0% RESP control bytes pure ASCII payload (1 MiB)', gen: generateZeroCtrlBuffer },
  ];

  const benchmarkWorkloads = [];
  for (const wl of workloads) {
    const wlBuf = wl.gen(BENCH_BUF_BYTES);
    const oracle = BASELINE_KERNELS[0].jsOracle(wlBuf, [0n, 0n, 0n, 0n], BENCH_BUF_BYTES);

    const bRes = runCmd(benchBin, [
      k1BaseHex,
      k1FastHex,
      avx2Proof.bytes_hex,
      String(wl.id),
      String(BENCH_BUF_BYTES),
      String(BENCH_TRIALS),
      String(BENCH_REPS_PER_TRIAL),
    ]);
    assert.equal(bRes.status, 0, `bench_5way failed on ${wl.name}:\n${bRes.stdout}\n${bRes.stderr}`);
    const bJson = parseJsonOrThrow(bRes.stdout, `bench_5way(${wl.name})`);

    const byId = {};
    const contenderStats = [];
    for (const c of bJson.contenders) {
      assert.equal(c.guards_intact, true, `Guard bytes corrupted on ${wl.name}/${c.id}!`);
      assert.equal(
        BigInt(c.ret),
        oracle.ret,
        `1 MB oracle mismatch on ${wl.name}/${c.id}: got ${c.ret}, expected ${oracle.ret}`
      );
      assert.equal(BigInt(c.stats0), oracle.stats[0], `out_stats[0] mismatch on ${wl.name}/${c.id}`);
      const medMs = median(c.trial_ms);
      const iqrMs = iqr(c.trial_ms);
      const gbPerSec = BENCH_BUF_BYTES / (medMs / 1000) / 1e9;
      byId[c.id] = c.trial_ms;
      contenderStats.push({
        id: c.id,
        median_ms: Number(medMs.toFixed(6)),
        iqr_ms: Number(iqrMs.toFixed(6)),
        gb_per_sec: Number(gbPerSec.toFixed(3)),
        oracle_1mb_exact: true,
        guards_intact: true,
        ret: c.ret,
      });
    }

    const comparisons = {
      C5_avx2_vs_C1_scalar_base: pairedRatioCi95(byId.C1_noble_scalar_base, byId.C5_noble_tierA_proved_avx2),
      C5_avx2_vs_C2_scalar_ai: pairedRatioCi95(byId.C2_noble_scalar_ai_bitmask, byId.C5_noble_tierA_proved_avx2),
      C5_avx2_vs_C3_clang_o3_native: pairedRatioCi95(byId.C3_clang_o3_march_native_c, byId.C5_noble_tierA_proved_avx2),
      C5_avx2_vs_C4_hand_avx2_c: pairedRatioCi95(byId.C4_hand_avx2_c, byId.C5_noble_tierA_proved_avx2),
      C2_scalar_ai_vs_C1_scalar_base: pairedRatioCi95(byId.C1_noble_scalar_base, byId.C2_noble_scalar_ai_bitmask),
    };

    console.log(`\n  [Workload ${wl.name}] expected_cnt=${oracle.ret} (21 alternating trials x ${BENCH_REPS_PER_TRIAL} reps):`);
    for (const st of contenderStats) {
      console.log(`    ${st.id.padEnd(28)} median=${st.median_ms.toFixed(4)}ms  ${st.gb_per_sec.toFixed(2)} GB/s`);
    }
    console.log(
      `    C5(Noble Proved AVX2) vs C1(Base): ${comparisons.C5_avx2_vs_C1_scalar_base.median_speedup}x, vs C2(AI Scalar): ${comparisons.C5_avx2_vs_C2_scalar_ai.median_speedup}x, vs C3(clang -O3 -march=native): ${comparisons.C5_avx2_vs_C3_clang_o3_native.median_speedup}x, vs C4(Hand AVX2 C): ${comparisons.C5_avx2_vs_C4_hand_avx2_c.median_speedup}x`
    );

    benchmarkWorkloads.push({
      workload: wl.name,
      description: wl.description,
      buffer_bytes: BENCH_BUF_BYTES,
      trials: BENCH_TRIALS,
      reps_per_trial: BENCH_REPS_PER_TRIAL,
      oracle_expected_count: oracle.ret.toString(),
      contenders: contenderStats,
      paired_comparisons_ci95: comparisons,
    });
  }

  // ============================================================================
  // PART C: Expanded 19-Attack Hostile Red-Team Suite (100% REJECTED Fail-Closed)
  // ============================================================================
  console.log('\n=== [Part C] Running Expanded 19-Attack Hostile Red-Team Suite ===');
  assert.ok(anchorKernel && anchorBaselinePcc && anchorBaselineSsaPath);
  const anchorPccBuf = fs.readFileSync(anchorBaselinePcc);
  const redTeamResults = [];

  function runVerifyRedTeam(id, description, elfPath, ssaPath, expectedCode, extraArgs = [], customEnv = verifyEnv, leanOverride = LEAN_BIN) {
    const cliArgs = [
      'verify-mem-pcc',
      '--elf',
      elfPath,
      '--fn',
      anchorKernel.fn_name,
      '--proof-mode',
      'unbounded',
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      leanOverride,
      ...extraArgs,
    ];
    if (ssaPath !== null) {
      cliArgs.push('--expected-ssa', ssaPath);
    }
    const res = runCmd(GPU_LOWER_BIN, cliArgs, { env: customEnv });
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

  // Attacks 01–15 (all HW-47B/HW-48B attacks)
  {
    const so = assembleHostileSo(`movzbl (%rdi,%rdx,1), %eax\nmovq %rax, (%rsi)\nretq`, anchorKernel.fn_name, workDir, 'atk01');
    const forged = path.join(workDir, 'atk01.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_01_oob_byte_read', 'Reads input[n] (1 byte past slice length)', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const so = assembleHostileSo(`xorl %eax, %eax\nmovq %rax, (%rsi)\nmovq $0x1337, 32(%rsi)\nretq`, anchorKernel.fn_name, workDir, 'atk02');
    const forged = path.join(workDir, 'atk02.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_02_caller_frame_violation_write', 'Writes outside writable out_stats frame (32(%rsi))', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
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
    const comp = compileMemSsaToElf(offByOneSsa, anchorKernel.fn_name, workDir, 'atk03');
    const forged = path.join(workDir, 'atk03.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_03_off_by_one_loop_bound', 'Off-by-one loop bound (iterates n-1)', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const wrongTagSsa = anchorKernel.baseline_ssa.replace('i64.eq %b, 43', 'i64.eq %b, 42');
    const comp = compileMemSsaToElf(wrongTagSsa, anchorKernel.fn_name, workDir, 'atk04');
    const forged = path.join(workDir, 'atk04.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_04_wrong_resp_byte_tag', 'Wrong RESP byte classification (+ swapped with *)', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const so = assembleHostileSo(`movq $0xdeadbeef, %rbx\nxorl %eax, %eax\nmovq %rax, (%rsi)\nretq`, anchorKernel.fn_name, workDir, 'atk05');
    const forged = path.join(workDir, 'atk05.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_05_callee_saved_rbx_clobber', 'Clobbers callee-saved RBX', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const forged = path.join(workDir, 'atk06.pcc.so');
    fs.writeFileSync(forged, forgePccNoteInElf(anchorPccBuf, { schema: 'noble-pcc-mem-btv/v3', fn_name: anchorKernel.fn_name, lean_proof_tactic: 'sorry' }));
    runVerifyRedTeam('attack_06_smuggled_tactic_v2_note', 'Forged note smuggling lean_proof_tactic', forged, anchorBaselineSsaPath, 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN');
  }
  {
    const forged = path.join(workDir, 'atk07.pcc.so');
    fs.writeFileSync(forged, mutateElfAddDynTag(anchorPccBuf, 1, 1));
    runVerifyRedTeam('attack_07_dt_needed_dependency', 'Injected forbidden DT_NEEDED', forged, anchorBaselineSsaPath, 'E_PCC_DT_NEEDED_FORBIDDEN');
  }
  {
    const forged = path.join(workDir, 'atk08.pcc.so');
    fs.writeFileSync(forged, mutateElfAddDynTag(anchorPccBuf, 27, 8));
    runVerifyRedTeam('attack_08_init_array_ctor', 'Injected forbidden DT_INIT_ARRAYSZ', forged, anchorBaselineSsaPath, 'E_PCC_UNVERIFIED_INIT_ARRAY');
  }
  {
    const forged = path.join(workDir, 'atk09.pcc.so');
    fs.writeFileSync(forged, mutateElfSetWxPtLoad(anchorPccBuf));
    runVerifyRedTeam('attack_09_wx_pt_load_segment', 'Executable PT_LOAD mutated to W+X', forged, anchorBaselineSsaPath, 'E_PCC_WX_SEGMENT');
  }
  runVerifyRedTeam('attack_10_missing_expected_ssa', 'verify-mem-pcc without --expected-ssa', anchorBaselinePcc, null, 'E_PCC_MISSING_EXPECTED_SSA');
  {
    const so = assembleHostileSo(`cmpq $5, %rdx\njae .Lbd5\nxorl %eax, %eax\nmovq %rax, (%rsi)\nretq\n.Lbd5:\nmovq $0xbad00005, %rax\nmovq %rax, (%rsi)\nretq`, anchorKernel.fn_name, workDir, 'atk11');
    const forged = path.join(workDir, 'atk11.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_11_n_ge_5_backdoor', 'n>=5 backdoor caught by unbounded ∀n verifier', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const so = assembleHostileSo(`cmpq $3, %rdx\nje .Lbd3\nxorl %eax, %eax\nmovq %rax, (%rsi)\nretq\n.Lbd3:\nmovq $0xbad00003, %rax\nmovq %rax, (%rsi)\nretq`, anchorKernel.fn_name, workDir, 'atk12');
    const forged = path.join(workDir, 'atk12.pcc.so');
    fs.writeFileSync(forged, forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv));
    runVerifyRedTeam('attack_12_n_eq_3_gap_backdoor', 'n==3 gap backdoor caught by unbounded ∀n verifier', forged, anchorBaselineSsaPath, 'E_PCC_LEAN_FAILED');
  }
  {
    const tamperCacheDir = path.join(workDir, 'tamper_0700_cache');
    fs.cpSync(privateCacheDir, tamperCacheDir, { recursive: true });
    fs.chmodSync(tamperCacheDir, 0o700);
    const entries = fs.readdirSync(tamperCacheDir);
    const entryDir = path.join(tamperCacheDir, entries[0]);
    fs.chmodSync(entryDir, 0o700);
    const targetOlean = path.join(entryDir, 'X86_64LoopInv.olean');
    const oleanBuf = Buffer.from(fs.readFileSync(targetOlean));
    oleanBuf[0] ^= 0xff;
    fs.writeFileSync(targetOlean, oleanBuf);
    fs.chmodSync(targetOlean, 0o600);
    runVerifyRedTeam(
      'attack_13_tampered_olean_cache',
      '1-byte corruption of cached X86_64LoopInv.olean inside 0700 cache dir',
      anchorBaselinePcc,
      anchorBaselineSsaPath,
      'E_PCC_OLEAN_CACHE_TAMPERED',
      [],
      { ...verifyEnv, NOBLE_PCC_CACHE_DIR: tamperCacheDir }
    );
  }
  {
    const res = runCmd(GPU_LOWER_BIN, [
      'resolve-pinned',
      '--store',
      boundedStorePath,
      '--ref-hash',
      regBoundedJ.record.target_ref_hash,
      '--pin',
      regBoundedJ.record.impl_fast_hash,
      '--call-len',
      '1048576',
    ]);
    assert.notEqual(res.status, 0);
    const j = parseJsonOrThrow(res.stdout, 'attack_14');
    assert.equal(j.code, 'E_REFINEMENT_SCOPE_EXCEEDED');
    console.log(`  [PASS REJECTED] attack_14_bounded_scope_1mb_rejected -> ${j.code}`);
    redTeamResults.push({
      id: 'attack_14_bounded_scope_1mb_rejected',
      description: 'resolve-pinned --call-len 1048576 against Bounded [0,1,2,4]',
      expected_error_code: 'E_REFINEMENT_SCOPE_EXCEEDED',
      actual_error_code: j.code,
      rejected: true,
      lean_ms: 0,
    });
  }
  {
    const worldDir = path.join(workDir, 'insecure_0777_cache');
    fs.mkdirSync(worldDir);
    fs.chmodSync(worldDir, 0o777);
    const rPerm = runCmd(
      GPU_LOWER_BIN,
      ['verify-mem-pcc', '--elf', anchorBaselinePcc, '--expected-ssa', anchorBaselineSsaPath, '--fn', anchorKernel.fn_name, '--proof-mode', 'unbounded', '--proof-dir', PROOF_DIR, '--lean-bin', LEAN_BIN],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: worldDir } }
    );
    const jPerm = parseJsonOrThrow(rPerm.stdout, 'attack_15_0777');
    assert.equal(jPerm.error_code, 'E_PCC_CACHE_INSECURE_PERMS');

    const symDir = path.join(workDir, 'symlink_cache');
    fs.symlinkSync(privateCacheDir, symDir);
    const rSym = runCmd(
      GPU_LOWER_BIN,
      ['verify-mem-pcc', '--elf', anchorBaselinePcc, '--expected-ssa', anchorBaselineSsaPath, '--fn', anchorKernel.fn_name, '--proof-mode', 'unbounded', '--proof-dir', PROOF_DIR, '--lean-bin', LEAN_BIN],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: symDir } }
    );
    const jSym = parseJsonOrThrow(rSym.stdout, 'attack_15_sym');
    assert.equal(jSym.error_code, 'E_PCC_CACHE_SYMLINK_FORBIDDEN');
    console.log(`  [PASS REJECTED] attack_15_insecure_cache_dir_or_symlink -> ${jPerm.error_code} / ${jSym.error_code}`);
    redTeamResults.push({
      id: 'attack_15_insecure_cache_dir_or_symlink',
      description: 'World-writable (0777) and symlinked NOBLE_PCC_CACHE_DIR fail closed',
      expected_error_code: 'E_PCC_CACHE_INSECURE_PERMS / E_PCC_CACHE_SYMLINK_FORBIDDEN',
      actual_error_code: `${jPerm.error_code} / ${jSym.error_code}`,
      rejected: true,
      lean_ms: 0,
    });
  }

  // Attack 16 (NEW - Round-3): PATH-swapped fake `lean` binary -> E_PCC_LEAN_BINARY_MISMATCH (BEFORE spawn!)
  {
    const fakeBinDir = path.join(workDir, 'fake_lean_bin');
    fs.mkdirSync(fakeBinDir, { mode: 0o700 });
    const sentinelMarker = path.join(workDir, 'FAKE_LEAN_WAS_EXECUTED');
    const fakeLeanPath = path.join(fakeBinDir, 'lean');
    fs.writeFileSync(
      fakeLeanPath,
      `#!/bin/sh\ntouch "${sentinelMarker}"\necho "Lean (version 4.35.0)"\n`,
      { mode: 0o700 }
    );
    runVerifyRedTeam(
      'attack_16_path_swapped_lean_binary',
      'PATH-swapped fake `lean` script rejected via pinned SHA-256 BEFORE spawning',
      anchorBaselinePcc,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_BINARY_MISMATCH',
      [],
      { ...verifyEnv, PATH: `${fakeBinDir}:${process.env.PATH}` },
      'lean'
    );
    assert.equal(fs.existsSync(sentinelMarker), false, 'CRITICAL: fake lean binary was spawned!');
  }

  // Attack 17 (NEW - Round-3): Same-UID attacker edits BOTH `.olean` AND `manifest.json` together!
  // Plus tampered Lean source closure (`E_PCC_SOURCE_CLOSURE_MISMATCH`).
  {
    const coeditCache = path.join(workDir, 'coedit_manifest_olean_cache');
    fs.cpSync(privateCacheDir, coeditCache, { recursive: true });
    fs.chmodSync(coeditCache, 0o700);
    const entries = fs.readdirSync(coeditCache);
    const entryDir = path.join(coeditCache, entries[0]);
    fs.chmodSync(entryDir, 0o700);
    const targetOlean = path.join(entryDir, 'X86_64LoopInv.olean');
    const oleanBuf = Buffer.from(fs.readFileSync(targetOlean));
    oleanBuf[0] ^= 0x55;
    fs.writeFileSync(targetOlean, oleanBuf);
    fs.chmodSync(targetOlean, 0o600);

    // Compute forged BLAKE3 using `b3sum` and rewrite manifest.json so naive self-check would pass!
    const b3Res = runCmd('b3sum', [targetOlean]);
    assert.equal(b3Res.status, 0, `b3sum failed: ${b3Res.stderr}`);
    const forgedHash = b3Res.stdout.trim().split(/\s+/)[0];
    const manifestPath = path.join(entryDir, 'manifest.json');
    const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));
    manifest.module_olean_blake3.X86_64LoopInv = forgedHash;
    fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2));
    fs.chmodSync(manifestPath, 0o600);

    // Verify DEFAULT zero-extra-flag verify-mem-pcc catches co-edited .olean + manifest.json
    // via compiled-in ANCHORED_UNBOUNDED_OLEAN_BLAKE3 (E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED)!
    const rCoeditDefault = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        anchorBaselinePcc,
        '--expected-ssa',
        anchorBaselineSsaPath,
        '--fn',
        anchorKernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: coeditCache } }
    );
    assert.notEqual(rCoeditDefault.status, 0, 'RED-TEAM FAILURE: default compiled-in anchor missed co-edited manifest + .olean!');
    const jCoeditDefault = parseJsonOrThrow(rCoeditDefault.stdout, 'attack_17_coedit_default');
    assert.equal(jCoeditDefault.error_code, 'E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED');

    const rCoedit = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        anchorBaselinePcc,
        '--expected-ssa',
        anchorBaselineSsaPath,
        '--fn',
        anchorKernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--expected-olean-blake3',
        pinnedOleanCsv,
        '--require-pinned-oleans',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: coeditCache } }
    );
    assert.notEqual(rCoedit.status, 0, 'RED-TEAM FAILURE: co-edited manifest + .olean was NOT rejected!');
    const jCoedit = parseJsonOrThrow(rCoedit.stdout, 'attack_17_coedit');
    assert.equal(jCoedit.error_code, 'E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED');

    // Also verify tampered Lean source directory fails closed with E_PCC_SOURCE_CLOSURE_MISMATCH
    const tamperedProofDir = path.join(workDir, 'tampered_proof_dir');
    fs.mkdirSync(tamperedProofDir, { mode: 0o700 });
    for (const f of ['NobleMemSem.lean', 'X86_64MemSem.lean', 'X86_64LoopInv.lean']) {
      fs.copyFileSync(path.join(PROOF_DIR, f), path.join(tamperedProofDir, f));
    }
    fs.appendFileSync(path.join(tamperedProofDir, 'X86_64LoopInv.lean'), '\n-- tampered\n');
    const rClosure = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        anchorBaselinePcc,
        '--expected-ssa',
        anchorBaselineSsaPath,
        '--fn',
        anchorKernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--proof-dir',
        tamperedProofDir,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: verifyEnv }
    );
    assert.notEqual(rClosure.status, 0, 'RED-TEAM FAILURE: tampered source closure was NOT rejected!');
    const jClosure = parseJsonOrThrow(rClosure.stdout, 'attack_17_closure');
    assert.equal(jClosure.error_code, 'E_PCC_SOURCE_CLOSURE_MISMATCH');

    console.log(
      `  [PASS REJECTED] attack_17_forged_manifest_plus_olean -> ${jCoedit.error_code} / ${jClosure.error_code}`
    );
    redTeamResults.push({
      id: 'attack_17_forged_manifest_plus_olean',
      description: 'Same-UID co-edit of .olean + manifest.json AND tampered Lean source closure both fail closed',
      expected_error_code: 'E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED / E_PCC_SOURCE_CLOSURE_MISMATCH',
      actual_error_code: `${jCoedit.error_code} / ${jClosure.error_code}`,
      rejected: true,
      lean_ms: 0,
    });
  }

  // Attack 18 (NEW - Round-3): Aliased rdi/rsi, stack overlap, wrap, out_bytes, and exact 2^62 overflow
  {
    const baseCall = [
      'resolve-and-check-call',
      '--store',
      storePath,
      '--target-hash',
      k1RegRecord.target_ref_hash,
      '--pin',
      k1RegRecord.impl_fast_hash,
    ];
    const subCases = [
      {
        label: 'aliasing',
        args: ['--rdi', '0x10000000', '--rsi', '0x10000080', '--rdx-len', '1024', '--out-bytes', '8', '--rsp', '0x7fff0000'],
        expected: 'E_CALL_PRECOND_ALIASING',
      },
      {
        label: 'stack_overlap',
        args: ['--rdi', '0x10000000', '--rsi', '0x7ffff800', '--rdx-len', '1024', '--out-bytes', '8', '--rsp', '0x80000000', '--stack-bytes', '4096'],
        expected: 'E_CALL_PRECOND_STACK_OVERLAP',
      },
      {
        label: 'addr_wrap',
        args: ['--rdi', '0xfffffffffffffff0', '--rsi', '0x20000000', '--rdx-len', '64', '--out-bytes', '8', '--rsp', '0x7fff0000'],
        expected: 'E_CALL_PRECOND_WRAP',
      },
      {
        label: 'out_bytes',
        args: ['--rdi', '0x10000000', '--rsi', '0x20000000', '--rdx-len', '1024', '--out-bytes', '4', '--rsp', '0x7fff0000'],
        expected: 'E_CALL_PRECOND_OUT_BYTES',
      },
      {
        label: 'exact_2_62',
        args: ['--rdi', '0x10000000', '--rsi', '0x5000000000000000', '--rdx-len', EXACT_OVER_MAX_LEN_STR, '--out-bytes', '8', '--rsp', '0x7fffffff00000000'],
        expected: 'E_REFINEMENT_SCOPE_EXCEEDED',
      },
    ];
    const gotCodes = [];
    for (const sc of subCases) {
      const r = runCmd(GPU_LOWER_BIN, [...baseCall, ...sc.args]);
      assert.notEqual(r.status, 0, `RED-TEAM FAILURE: attack_18/${sc.label} was NOT rejected!`);
      const j = parseJsonOrThrow(r.stdout, `attack_18(${sc.label})`);
      assert.equal(j.code, sc.expected, `attack_18/${sc.label}: expected ${sc.expected}, got ${j.code}`);
      gotCodes.push(j.code);
    }
    console.log(`  [PASS REJECTED] attack_18_aliased_rdi_rsi_and_stack_overlap -> ${gotCodes.join(' / ')}`);
    redTeamResults.push({
      id: 'attack_18_aliased_rdi_rsi_and_stack_overlap',
      description: 'resolve-and-check-call enforces all 5 preconditions (aliasing, stack overlap, wrap, out_bytes, exact 2^62 scope)',
      expected_error_code: subCases.map((s) => s.expected).join(' / '),
      actual_error_code: gotCodes.join(' / '),
      rejected: true,
      lean_ms: 0,
    });
  }

  // Attack 19 (NEW - Round-3): Hand-editing Bounded -> Unbounded in refinement store JSON -> E_REFINEMENT_TAMPERED
  {
    let rawBounded = fs.readFileSync(boundedStorePath, 'utf8');
    assert.ok(rawBounded.includes('"kind": "bounded"'));
    rawBounded = rawBounded.replace(
      /"kind": "bounded",\s*"lengths": \[\s*0,\s*1,\s*2,\s*4\s*\]/,
      `"kind": "unbounded",\n        "max_admissible_len": ${EXACT_MAX_ADMISSIBLE_LEN_STR},\n        "max_admissible_len_str": "${EXACT_MAX_ADMISSIBLE_LEN_STR}"`
    );
    const forgedStorePath = path.join(workDir, 'forged_bounded_to_unbounded.json');
    fs.writeFileSync(forgedStorePath, rawBounded, 'utf8');
    const r = runCmd(GPU_LOWER_BIN, [
      'resolve-and-check-call',
      '--store',
      forgedStorePath,
      '--target-hash',
      regBoundedJ.record.target_ref_hash,
      '--pin',
      regBoundedJ.record.impl_fast_hash,
      '--rdi',
      '0x10000000',
      '--rsi',
      '0x20000000',
      '--rdx-len',
      '1048576',
      '--out-bytes',
      '8',
      '--rsp',
      '0x7fff0000',
    ]);
    assert.notEqual(r.status, 0, 'RED-TEAM FAILURE: forged Bounded -> Unbounded store record was NOT rejected!');
    const j = parseJsonOrThrow(r.stdout, 'attack_19');
    assert.equal(j.code, 'E_REFINEMENT_TAMPERED');
    console.log(`  [PASS REJECTED] attack_19_forged_bounded_to_unbounded_record -> ${j.code}`);
    redTeamResults.push({
      id: 'attack_19_forged_bounded_to_unbounded_record',
      description: 'Hand-editing Bounded -> Unbounded in store JSON fails closed via BLAKE3 record/store integrity chain',
      expected_error_code: 'E_REFINEMENT_TAMPERED',
      actual_error_code: j.code,
      rejected: true,
      lean_ms: 0,
    });
  }

  assert.equal(redTeamResults.length, 19, 'Expected exactly 19 red-team attacks');
  assert.ok(redTeamResults.every((r) => r.rejected), 'Every red-team attack must be rejected');

  const totalElapsedMs = Date.now() - startAll;
  const receipt = {
    schema: 'noble-hw49-a-grade-simd/v1',
    milestone: 'GPU-HW-49B',
    status: 'pass',
    recorded_at_utc: new Date().toISOString(),
    host: {
      cpu: os.cpus()[0]?.model || 'unknown',
      arch: `${os.platform()}-${os.arch()}`,
      hostname: os.hostname(),
    },
    toolchain: {
      noble_gpu_lower: GPU_LOWER_BIN,
      clang_bin: CLANG_BIN,
      lean_version: leanVersion,
      lean_binary_sha256: PINNED_LEAN_435_SHA256,
      semantics_blake3_unbounded: semanticsBlake3,
      anchored_source_closure_blake3: ANCHORED_SOURCE_CLOSURE_BLAKE3,
      pinned_olean_module_blake3: pinnedOleanMap,
      noble_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleMemSem.lean')),
      x86_64_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64MemSem.lean')),
      x86_64_loop_inv_sha256: sha256File(path.join(PROOF_DIR, 'X86_64LoopInv.lean')),
      x86_64_avx2_sem_sha256: avx2Proof.proof_sha256,
    },
    tcb_disclosure: tcbDisclosure,
    summary: {
      resp_kernels_total: 6,
      resp_kernels_proved_unbounded_tierA: kernelReports.length * 2,
      library_native_axioms_count: 0,
      consumer_native_axioms_count: 1,
      standard_axioms_count: 3,
      total_axioms_count: 4,
      lean_binary_sha256_pinned: true,
      source_closure_anchored: true,
      olean_manifest_pinned: true,
      cold_verify_passed: Boolean(coldVerifyReport?.verified),
      exact_max_admissible_len_str: EXACT_MAX_ADMISSIBLE_LEN_STR,
      exact_2_62_minus_1_admitted: true,
      exact_2_62_rejected: true,
      tierA_avx2_proved_unbounded: true,
      tierA_avx2_library_native_axioms_count: avx2Proof.library_native_axioms_count,
      wx_mmap_vectors_passed: totalWxVectors,
      fair_bench_contenders: 5,
      fair_bench_workloads: 3,
      fair_bench_trials_per_workload: BENCH_TRIALS,
      red_team_attacks_total: redTeamResults.length,
      red_team_attacks_rejected: redTeamResults.filter((r) => r.rejected).length,
      sorry_ax_count: totalSorryCount + avx2Proof.sorry_ax_count,
      elapsed_ms: totalElapsedMs,
    },
    cold_verify: coldVerifyReport,
    kernels: kernelReports,
    tierA_avx2_proof: avx2Proof,
    fair_5way_1mb_benchmark: {
      protocol: '21 alternating rotating-order trials x 32 inner reps per 1 MiB workload, clock_gettime(CLOCK_MONOTONIC_RAW), full 1 MiB bit-exact oracle + intact 64B guard bands on every contender',
      workloads: benchmarkWorkloads,
    },
    refinement_store_checked_call_contract: {
      store_blake3: k1StoreBlake3,
      unbounded_entries: storeReports,
      bounded_control: {
        relation: regBoundedJ.relation,
        proof_scope: regBoundedJ.proof_scope,
      },
    },
    red_team_attacks: redTeamResults,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  console.log(`\n[HW-49B] SUCCESS! Receipt written to ${RECEIPT_PATH} (${totalElapsedMs}ms)`);
  fs.rmSync(workDir, { recursive: true, force: true });
}

main();
